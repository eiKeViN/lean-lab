import FProof
import LaydenSpec
theorem onF : Target.Layden := by
  intro D A B hA hB t ht r hr
  exact LaydenF.matrix A B hA hB t ht r hr
#print axioms onF
