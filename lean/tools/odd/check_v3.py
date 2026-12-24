"""Check the offline v3 calculator and its controls. Needs Python and Node.js."""
import json
from pathlib import Path
import re

import infinite
import strokes
import witness
from check_explorer import run_node


def check_results(logic):
    ranks = [*range(2,1026), 3261,3262,3263,infinite.EIGHT-1,infinite.EIGHT,infinite.EIGHT+1,infinite.NINE-1,infinite.NINE,infinite.NINE+1,17009,17010,17011,50000,10**12,10**25]
    multipliers = [*range(1,421),550,900,2500,10**20]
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
    for r,row in zip(ranks,rows,strict=True):
        pending = set(infinite.pending(r))
        for t,actual in zip(multipliers,row,strict=True):
            if (r==2 or infinite.extra(r,t) or strokes.positive(r,t)
                    or t<=witness.LAST_TRUE.get(r,2) and (r,t) not in witness.GAPS):
                expected = 't'
            else:
                expected = 'p' if t in pending else 'f'
            assert actual == expected, (r,t,actual,expected)
    print("Offline calculator and Python agree on",len(ranks)*len(multipliers),"pairs.")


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
    assert.equal(data.result.textContent,"Verdadera");
    assert(data.ranges.textContent.endsWith("10–113"));
    for(const [r,t,expected] of [[13,4,"Verdadera"],[15,9,"Verdadera"],[16,6,"Pendiente de evaluación explícita"],
      [379,6,"Pendiente de evaluación explícita"],[380,6,"Verdadera"],
      [3261,7,"Pendiente de evaluación explícita"],[3262,7,"Verdadera"],
      [22746249319416,8,"Pendiente de evaluación explícita"],[22746249319417,8,"Verdadera"],[64,4,"Verdadera"],
      [553313207425536,9,"Pendiente de evaluación explícita"],[553313207425537,9,"Verdadera"],
      [553313207425537,10,"Falsa"],
      [506,5,"Pendiente de evaluación explícita"],[507,5,"Verdadera"],
      [330,108,"Falsa"],[1024,10,"Falsa"],[1024,9,"Pendiente de evaluación explícita"]]){
      data.rank.value=String(r);
      data.mult.value=String(t);
      show();
      assert.equal(data.result.textContent,expected);
      assert(data.cmd.textContent.startsWith("lake env lean --run ExportInfinite.lean "+r+" "+t));
    }
    assert(data.ranges.textContent.endsWith("7–9"));
    data.rank.value="1";
    show();
    assert.equal(data.result.textContent, "Introduce r ≥ 2 y t ≥ 1.");
    """
    run_node(stub + "\n".join(scripts) + checks)
    print("DOM stub checks passed for cell selection, form, inventory and invalid input.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable checks.")
    html = Path(__file__).with_name("explorar-v3.html").read_text(encoding="utf-8")
    scripts = re.findall(r"<script[^>]*>(.*?)</script>", html, re.S)
    assert len(scripts) == 2
    check_results(scripts[0])
    check_controls(scripts)
