"""Optional regression test for the standalone Spanish explorer. Uses Node.js."""
import json
from pathlib import Path
import re
import subprocess

import witness


def run_node(source):
    return subprocess.check_output(["node", "-"], input=source, text=True)


def check_results(logic):
    ranks = [*range(2, 440), 465, 481, 499, 500, 515, 517, 901, 17009, 17010,
             17111, 20000, 33480, 100000, 10**9, 10**18, 10**25]
    multipliers = [*range(1, 421), 550, 900, 983, 2500, 10**20]
    sample = f"""
    for (const r of {json.dumps(list(map(str, ranks)))}) {{
        let line = "";
        for (const t of {json.dumps(list(map(str, multipliers)))}) {{
            line += verdict(BigInt(r), BigInt(t))[0];
        }}
        console.log(line);
    }}
    """
    rows = run_node(logic + sample).splitlines()
    for r, row in zip(ranks, rows, strict=True):
        for t, actual in zip(multipliers, row, strict=True):
            if r == 2 or (t <= witness.LAST_TRUE.get(r, 2) and (r, t) not in witness.GAPS):
                expected = "t"
            else:
                expected = "p" if witness.needs_search(r, t) else "f"
            assert actual == expected, (r, t, actual, expected)
    print("Calculator and Python agree on", len(ranks)*len(multipliers), "pairs.")


def check_controls(scripts):
    # Exercise event handlers without opening a browser.
    stub = """
    const assert = require("node:assert/strict");
    const buttons = [];
    function make(type) {
        const x = {value:"", textContent:"", style:{},
            setAttribute(k,v){ this[k]=v; }, insertRow(){ return make("tr"); },
            insertCell(){ return make("td"); }, appendChild(y){ return y; },
            querySelectorAll(tag){ return buttons; }};
        if (type==="button") buttons.push(x);
        return x;
    }
    const data = {};
    const document = {createElement:make, getElementById(id){ return data[id]??=make(id); }};
    document.getElementById("rank").value="10";
    document.getElementById("mult").value="10";
    """
    checks = """
    assert.equal(buttons.length,242);
    assert.equal(data.result.textContent,"Falsa");
    buttons.find(b=>b.id==="b10t11").onclick();
    assert.equal(data.result.textContent,"Verdadera");
    data.rank.value="13";
    data.mult.value="3";
    data.form.onsubmit({preventDefault(){}});
    assert.equal(data.result.textContent,"Pendiente de evaluación explícita");
    assert(data.ranges.textContent.endsWith("3–113"));
    data.rank.value="1";
    show();
    assert.equal(data.result.textContent, "Introduce r ≥ 2 y t ≥ 1.");
    """
    run_node(stub + "\n".join(scripts) + checks)
    print("DOM stub checks passed for cell selection, form, inventory and invalid input.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable checks.")
    html = Path(__file__).with_name("explorar.html").read_text(encoding="utf-8")
    scripts = re.findall(r"<script[^>]*>(.*?)</script>", html, re.S)
    assert len(scripts) == 2
    check_results(scripts[0])
    check_controls(scripts)
