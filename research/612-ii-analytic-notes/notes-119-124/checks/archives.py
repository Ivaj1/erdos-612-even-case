"""Optional provenance check for holders of both cumulative archives."""
from hashlib import sha256
from io import BytesIO
from pathlib import Path
import sys
from zipfile import ZipFile

if not __debug__ or len(sys.argv) != 3:
    raise SystemExit("Expected two archive paths, XI-CXVIII then XI-CXXIV, with assertions enabled")


def contents(raw):
    with ZipFile(BytesIO(raw)) as z:
        names = z.namelist()
        assert len(names) == len(set(names)) and z.testzip() is None
        records = z.read("SHA256SUMS").decode().splitlines()
        members = {name: z.read(name) for name in names if name != "SHA256SUMS"}
        assert len(records) == len(members)
        assert set(records) == {sha256(v).hexdigest()+"  "+k for k,v in members.items()}
        return members


a, b = [Path(p).read_bytes() for p in sys.argv[1:]]
assert sha256(a).hexdigest() == "d8ef97cd05e256ae4b95c28c7b9976eaf1b9179d7cd54fc352f000e0bd689044"
assert sha256(b).hexdigest() == "4dba57d72a0c1aa3b9340b29321bafaa87fc3e062dfc0a64c6df825d32977913"
old, new = contents(a), contents(b)
prior = set(old)-{"verify.py", "Erdos612-ii-XI-CXVIII.md"}
assert len(prior) == 112 and all(old[k] == new[k] for k in prior)
print("Earlier manuscripts and ZIP files byte-identical", len(prior))
files = set(new)-{"verify.py", "Erdos612-ii-XI-CXXIV.md"}
archives = [k for k in files if k.endswith(".zip")]
assert len(files) == 124 and len(archives) == 62
for k in archives:
    doc = k[:-4].removesuffix("-Lean")+".md"
    assert doc in files and contents(new[k])[doc] == new[doc]
for num, stem in enumerate([
        'transporte-en-franjas',
        'dos-centros-en-doce',
        'giro-central-doce-catorce',
        'nueve-franja-ancha-y-balance-global',
        'ocho-reserva-por-tramo',
        'reservas-de-ocho-y-nueve'], 126):
    package = contents(new["Erdos612-ii-"+stem+"-Lean.zip"])
    hashes = {sha256(v).hexdigest()+"  "+k for k,v in package.items() if not k.endswith(".md")}
    pin = Path(__file__).with_name(f"inputs{num}.sha256")
    assert hashes == set(pin.read_text().splitlines())
    print(num, "pinned non-manuscript inputs", len(hashes))
print("All 62 inner manifests, CRCs and manuscript copies match.")
