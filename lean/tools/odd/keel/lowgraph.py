"""The same proof bodies as Lake, with the graph sources grouped for memory."""
from grouped import *
def group(name,imps,lst):
    ls=['import '+x for x in imps]+['set_option Elab.async false','set_option linter.all false']
    for mod in lst:
        txt=(LEAN/stem(mod)).read_text()
        ls+=['','section','-- '+mod,re.sub(r'^import [\w.]+\s*$', '',txt,flags=re.M).strip(),'end']
    run(name,'\n'.join(ls)+'\n')
if __name__=='__main__':
    group('Odd.KeelLowGraph',['Odd.KeelGeneric','Odd.KeelLow','Odd.KeelTerminal'],
      ['Odd.KeelEnd','Odd.KeelCycle','Odd.KeelTransfer'])
    alias('Odd.KeelLowBridge',[('Odd.KeelTransfer','Odd.KeelLowGraph')])
