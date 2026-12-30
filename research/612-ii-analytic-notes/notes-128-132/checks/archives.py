"""Optional provenance check for holders of both cumulative archives."""
from hashlib import sha256
from io import BytesIO
from pathlib import Path
import sys
from zipfile import ZipFile

if not __debug__ or len(sys.argv) != 3:
    raise SystemExit("Expected two archive paths, XI-CXXVII then XI-CXXXII, with assertions enabled")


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
assert sha256(a).hexdigest() == "816648906f32c573bb55696985ddae9c45259611c5167e452e64a2c096aeb5c8"
assert sha256(b).hexdigest() == "374c68ad6981f5342da634df4791e2e013a4a3510ac6f2e6e67ff8af96a45b16"
old, new = contents(a), contents(b)
prior = set(old)-{"verify.py", "Erdos612-ii-XI-CXXVII.md"}
assert len(prior) == 130 and all(old[k] == new[k] for k in prior)
print("Earlier manuscripts and ZIP files byte-identical", len(prior))
files = set(new)-{"verify.py", "Erdos612-ii-XI-CXXXII.md"}
archives = [k for k in files if k.endswith(".zip")]
assert len(files) == 140 and len(archives) == 70
for k in archives:
    doc = k[:-4].removesuffix("-Lean")+".md"
    assert doc in files and contents(new[k])[doc] == new[doc]
for num, stem in enumerate(['perfiles-nueve-390','ocho-115','negativos-360','clasificacion-360','siete-40'], 135):
    package = contents(new["Erdos612-ii-"+stem+"-Lean.zip"])
    hashes = {sha256(v).hexdigest()+"  "+k for k,v in package.items() if not k.endswith(".md")}
    pin = Path(__file__).with_name(f"inputs{num}.sha256")
    assert hashes == set(pin.read_text().splitlines())
    print(num, "pinned non-manuscript inputs", len(hashes))
print("All 70 inner manifests, CRCs and manuscript copies match.")
