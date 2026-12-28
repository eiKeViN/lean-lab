import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! A single, library-neutral target for Layden (2022), Eqs. (12)–(14).
The rightmost exponential acts first. No restrictions on the commutator norms. -/
open scoped Matrix.Norms.L2Operator
open NormedSpace
namespace Target

def Layden : Prop :=
  ∀ {D : ℕ} (A B : Matrix (Fin D) (Fin D) ℂ), A.IsHermitian → B.IsHermitian →
    ∀ (t : ℝ), 0 ≤ t → ∀ (r : ℕ), 0 < r →
    let E := fun (H : Matrix (Fin D) (Fin D) ℂ) (u : ℝ) =>
      exp ((-Complex.I * (u : ℂ)) • H)
    let comm := fun X Y : Matrix (Fin D) (Fin D) ℂ => X * Y - Y * X
    let DA := ‖comm A (comm A B)‖
    let DB := ‖comm B (comm B A)‖
    let C₁ := min ‖A‖ ‖B‖
    let C₂ := ‖comm A B‖ / 2
    let C₃ := (min DA DB + max DA DB / 2) / 12
    ‖(E B (t/r) * E A (t/r)) ^ r - E (A + B) t‖ ≤
      min (C₂ * t^2 / r) (min (C₁ * t / r + C₃ * t^3 / (r : ℝ)^2) 2)
end Target
