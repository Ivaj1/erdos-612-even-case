"""Optional type-level integration test when earlier oleans are absent.
It checks the map from the exact published v28 theorem type to the global rule
and its instantiations. It does not import or stand in for Fan.exact_reduction.
Only the normal Lake target checks the entire proof in a single environment.
"""
from grouped import run,LEAN
import re
def render():
    old=(LEAN/'Odd/FanFinish.lean').read_text()
    front=(LEAN/'Odd/ExplicitRule.lean').read_text()
    body=(LEAN/'Odd/KeelFinish.lean').read_text().split('namespace E612.Odd.Keel\n')[1].split('end E612.Odd.Keel')[0]
    cases=(LEAN/'OddKeelTests.lean').read_text().split('namespace E612.Odd.Keel\n')[1].split('end E612.Odd.Keel')[0]
    cases=re.sub(r'^#(?:print|check).*','',cases,flags=re.M)
    # Original definitions and type, with the Iff proof abstracted as the
    # argument to the tested composition. No constants are postulated.
    rule=front.split('namespace E612.Odd.Progress\n')[1].split('theorem initial')[0]
    ty=old.split('theorem exact_reduction :')[1].split(' := by')[0]
    header='import Odd.KeelProof\nset_option Elab.async false\nnamespace E612.Odd.Progress\n'+rule+'\nend E612.Odd.Progress\n'
    header+='namespace E612.Odd.Keel.LinkTest\nopen Progress (rule)\nvariable (input : '+ty+')\ninclude input\n'
    body=body.replace('Fan.exact_reduction.mpr','input.mpr').replace('classification r t d','classification input r t d')
    cases=cases.replace('rw [classification ','rw [classification input ')
    return header+body+cases+'\n#check @original\n#print axioms original\nend E612.Odd.Keel.LinkTest\n'
if __name__=='__main__':run('Odd.KeelLinkTest',render())
