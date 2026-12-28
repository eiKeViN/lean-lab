import QProof
import LaydenSpec
theorem onQ : Target.Layden := by
  intro D A B hA hB t ht r hr
  exact LaydenQatlib.layden hA hB ht hr
#print axioms onQ
