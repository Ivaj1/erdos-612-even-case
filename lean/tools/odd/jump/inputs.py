"""Ensure the sole new target reads exactly the v23 binary manifest."""
import csv, re, sys
from pathlib import Path
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent/'gully'))
from inputs import LEAN,MANIFEST,check

def verify():
    seen=set();pending=['Odd.JumpFinish'];consumers=set();readers=set()
    while pending:
        name=pending.pop()
        if name in seen:continue
        seen.add(name)
        source=(LEAN/(name.replace('.','/')+'.lean')).read_text()
        if 'IO.FS.readBinFile' in source:readers.add(name)
        for other in re.findall(r'^(?:public\s+)?import\s+([\w.]+)',source,re.M):
            if (LEAN/(other.replace('.','/')+'.lean')).is_file():pending.append(other)
        for file in re.findall(r'(?:creditCertificate%|weaveData%|slabInput%|gullyInput%|sparseInput%)[^"\n]*"([^"\n]+)"',source):
            consumers.add(('lean/'+file,name))
    with MANIFEST.open() as f:
        previous={(r['path'],r['consumer']) for r in csv.DictReader(f) if r['group']!='reserve'}
    if readers!={'Odd.WeaveLoad','Odd.CreditLoad','Odd.SlabLoad','Odd.GullyLoad','Odd.GullyCredit'}:
        raise ValueError(readers)
    if consumers!=previous:raise ValueError(consumers^previous)
    print('Odd.JumpFinish uses the same',len(consumers),'binary inputs as v23.')
    check()

if __name__=='__main__':verify()
