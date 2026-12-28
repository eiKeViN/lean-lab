import LaydenSpec
import FSlice
import Mathlib.Analysis.CStarAlgebra.Matrix

/-! Layden (2022), equations (12)–(14). The product is in execution order A then B. -/
noncomputable section
namespace LaydenF
open NormedSpace TrotterError
open scoped RealScalar
set_option maxHeartbeats 1500000

variable {E : Type*} [NormedRing E] [StarRing E] [CStarRing E]

def comm (A B : E) : E := A * B - B * A
def nested (A B : E) : ℝ := ‖comm A (comm A B)‖

/-- An intertwiner leaves one endpoint error, independent of the number of slices. -/
private lemma shift (P X Y U : E) (r : ℕ) (hP : P ∈ unitary E)
    (h : SemiconjBy P X Y ∨ SemiconjBy P Y X) :
    ‖X ^ r - U‖ ≤ ‖Y ^ r - U‖ + ‖comm P U‖ := by
  rcases h with h | h
  · calc
      _ = ‖P * (X ^ r - U)‖ := (CStarRing.norm_mem_unitary_mul _ hP).symm
      _ = ‖(Y ^ r - U) * P - comm P U‖ := by
        rw [mul_sub, (h.pow_right r).eq, sub_mul, comm]
        congr 1
        abel
      _ ≤ _ := (norm_sub_le _ _).trans_eq (by rw [CStarRing.norm_mul_mem_unitary _ hP])
  · calc
      _ = ‖(X ^ r - U) * P‖ := (CStarRing.norm_mul_mem_unitary _ hP).symm
      _ = ‖P * (Y ^ r - U) + comm P U‖ := by
        rw [sub_mul, ← (h.pow_right r).eq, mul_sub, comm]
        congr 1
        abel
      _ ≤ _ := (norm_add_le _ _).trans_eq (by rw [CStarRing.norm_mem_unitary_mul _ hP])

variable [NormedAlgebra ℝ E] [CompleteSpace E] [StarModule ℝ E]

/-- The first-order conjugation integral, measured as an ordinary commutator. -/
private lemma kubo (A U : E) (hA : star A = -A) (x : ℝ) (hx : 0 ≤ x) :
    ‖comm (exp (x • A)) U‖ ≤ ‖comm A U‖ * x := by
  cases ‹NormedAlgebra ℝ E› using NormedAlgebra.real_induction
  have hid : comm (exp (x • A)) U = (expSMulConj A U x - U) * exp (x • A) := by
    rw [comm, expSMulConj, sub_mul, mul_assoc (exp (x • A) * U), neg_smul,
      TrotterError.exp_neg_mul_self, mul_one]
  rw [hid, CStarRing.norm_mul_mem_unitary _ (exp_smul_mem_unitary_of_skewAdjoint hA x),
    expSMulConj_sub_eq_integral]
  simpa only [sub_zero, abs_of_nonneg hx] using!
    intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := x)
      (fun s _ => (norm_expSMulConj_eq_of_skewAdjoint A (comm A U) hA s).le)

/-- Since the exact evolution commutes with A+B, either summand can pay for the endpoint. -/
private lemma endpoint (A B : E) (hA : star A = -A) (hB : star B = -B)
    (t s : ℝ) (hs : 0 ≤ s) :
    ‖comm (exp ((s / 2) • A)) (exp (t • (A + B)))‖ ≤ min ‖A‖ ‖B‖ * s := by
  cases ‹NormedAlgebra ℝ E› using NormedAlgebra.real_induction
  let U := exp (t • (A + B))
  have hu : U ∈ unitary E :=
    exp_smul_mem_unitary_of_skewAdjoint ((skewAdjoint E).add_mem hA hB) t
  have hcomm : (A + B) * U = U * (A + B) :=
    ((Commute.refl (A + B)).smul_right t).exp_right.eq
  have hsum : comm A U = -comm B U := by
    rw [add_mul, mul_add] at hcomm
    unfold comm
    exact eq_neg_of_add_eq_zero_left (by rw [sub_add_sub_comm, hcomm, sub_self])
  have hnorm (Z : E) : ‖comm Z U‖ ≤ 2 * ‖Z‖ := by
    refine (norm_sub_le (Z * U) (U * Z)).trans_eq ?_
    rw [CStarRing.norm_mul_mem_unitary _ hu, CStarRing.norm_mem_unitary_mul _ hu, two_mul]
  have hmin : ‖comm A U‖ ≤ 2 * min ‖A‖ ‖B‖ := by
    rcases le_total ‖A‖ ‖B‖ with h | h
    · rw [min_eq_left h]
      exact hnorm A
    · rw [min_eq_right h, hsum, norm_neg]
      exact hnorm B
  refine (kubo A U hA (s / 2) (by positivity)).trans ?_
  exact (mul_le_mul_of_nonneg_right hmin (show 0 ≤ s / 2 by positivity)).trans_eq (by ring)

/-- Convert FQFP's two-term Strang bound into a bound for the executed Lie word. -/
private lemma shiftedStrang (A B X : E) (hA : star A = -A) (hB : star B = -B)
    (t : ℝ) (ht : 0 ≤ t) (r : ℕ) (hr : 0 < r)
    (hX : X = exp ((t / r) • B) * exp ((t / r) • A) ∨
          X = exp ((t / r) • A) * exp ((t / r) • B)) :
    ‖X ^ r - exp (t • (A + B))‖ ≤ min ‖A‖ ‖B‖ * t / r +
      (nested B A + nested A B / 2) / 12 * t ^ 3 / (r : ℝ) ^ 2 := by
  cases ‹NormedAlgebra ℝ E› using NormedAlgebra.real_induction
  let s := t / (r : ℝ)
  let P := exp ((s / 2) • A)
  let Q := exp (s • B)
  have hs : 0 ≤ s := div_nonneg ht (Nat.cast_nonneg _)
  have hp : P ∈ unitary E := exp_smul_mem_unitary_of_skewAdjoint hA _
  have hq : Q ∈ unitary E := exp_smul_mem_unitary_of_skewAdjoint hB _
  have hi : exp (s • A) = P * P := by
    unfold P
    rw [← exp_add_of_commute (Commute.refl _), ← add_smul, add_halves]
  have hx : SemiconjBy P X (P * Q * P) ∨ SemiconjBy P (P * Q * P) X := by
    change X = Q * exp (s • A) ∨ X = exp (s • A) * Q at hX
    rw [hi] at hX
    rcases hX with h | h
    · left
      change P * X = P * Q * P * P
      simp only [h, mul_assoc]
    · right
      change P * (P * Q * P) = X * P
      simp only [h, mul_assoc]
  have hab : star (A + B) = -(A + B) := (skewAdjoint E).add_mem hA hB
  have hpq : P * Q * P ∈ unitary E := mul_mem (mul_mem hp hq) hp
  have hstep : ‖(P * Q * P) ^ r - exp (t • (A + B))‖ ≤
      r * (s ^ 3 / 12 * nested B A + s ^ 3 / 24 * nested A B) := by
    rw [exp_smul_eq_pow_of_div (A + B) t hr]
    refine (CStarRing.norm_pow_sub_pow_le ⟨_, hpq⟩
      ⟨_, exp_smul_mem_unitary_of_skewAdjoint hab s⟩ r).trans ?_
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg r)
    have h := secondOrder_twoTerm A B hA hB s hs
    rw [adPow, adPow, pow_two, pow_two] at h
    exact h
  refine (shift P X (P * Q * P) _ r hp hx).trans
    ((add_le_add hstep (endpoint A B hA hB t s hs)).trans_eq ?_)
  unfold s
  have hr' : (r : ℝ) ≠ 0 := by positivity
  field_simp
  ring

/-- Skew-generator version of Layden's bound. -/
theorem skew (A B : E) (hA : star A = -A) (hB : star B = -B)
    (t : ℝ) (ht : 0 ≤ t) (r : ℕ) (hr : 0 < r) :
    ‖(exp ((t / r) • B) * exp ((t / r) • A)) ^ r - exp (t • (A + B))‖ ≤
      min (‖comm A B‖ / 2 * t ^ 2 / r)
        (min (min ‖A‖ ‖B‖ * t / r +
          (min (nested A B) (nested B A) + max (nested A B) (nested B A) / 2) / 12 *
            t ^ 3 / (r : ℝ) ^ 2) 2) := by
  cases ‹NormedAlgebra ℝ E› using NormedAlgebra.real_induction
  let s := t / (r : ℝ)
  let X := exp (s • B) * exp (s • A)
  have hx : X ∈ unitary E := mul_mem (exp_smul_mem_unitary_of_skewAdjoint hB s)
    (exp_smul_mem_unitary_of_skewAdjoint hA s)
  have hab : star (A + B) = -(A + B) := (skewAdjoint E).add_mem hA hB
  refine le_min ?_ (le_min ?_ ?_)
  · rw [exp_smul_eq_pow_of_div (A + B) t hr]
    refine (CStarRing.norm_pow_sub_pow_le ⟨_, hx⟩
      ⟨_, exp_smul_mem_unitary_of_skewAdjoint hab s⟩ r).trans ?_
    refine (mul_le_mul_of_nonneg_left (firstOrder_twoTerm A B hA hB s (by
      exact div_nonneg ht (Nat.cast_nonneg _))) (Nat.cast_nonneg r)).trans_eq ?_
    change (r : ℝ) * (s ^ 2 / 2 * ‖B * A - A * B‖) = _
    rw [norm_sub_rev, comm]
    unfold s
    have hr' : (r : ℝ) ≠ 0 := by positivity
    field_simp
  · rcases le_total (nested A B) (nested B A) with h | h
    · rw [min_eq_left h, max_eq_right h]
      have hb := shiftedStrang B A X hB hA t ht r hr (Or.inr rfl)
      rw [add_comm B A, min_comm ‖B‖ ‖A‖] at hb
      exact hb
    · rw [min_eq_right h, max_eq_left h]
      exact shiftedStrang A B X hA hB t ht r hr (Or.inl rfl)
  · refine (norm_sub_le _ _).trans ?_
    have hu := norm_exp_smul_le_one_of_skewAdjoint hab t
    have hv : ‖X ^ r‖ ≤ 1 := by
      rw [← mul_one (X ^ r), CStarRing.norm_mem_unitary_mul _ (pow_mem hx r)]
      simpa using (norm_exp_smul_le_one_of_skewAdjoint hA 0)
    exact (add_le_add hv hu).trans_eq (by norm_num)

open scoped Matrix.Norms.L2Operator
open Complex (I)

/-- Layden (2022), full finite-dimensional operator-norm bound for fixed time and step count. -/
theorem matrix {D : ℕ} (A B : Matrix (Fin D) (Fin D) ℂ)
    (hA : A.IsHermitian) (hB : B.IsHermitian)
    (t : ℝ) (ht : 0 ≤ t) (r : ℕ) (hr : 0 < r) :
    ‖(exp ((-I * ((t / r : ℝ) : ℂ)) • B) * exp ((-I * ((t / r : ℝ) : ℂ)) • A)) ^ r -
      exp ((-I * (t : ℂ)) • (A + B))‖ ≤
      min (‖comm A B‖ / 2 * t ^ 2 / r)
        (min (min ‖A‖ ‖B‖ * t / r +
          (min (nested A B) (nested B A) + max (nested A B) (nested B A) / 2) / 12 *
            t ^ 3 / (r : ℝ) ^ 2) 2) := by
  let c := -I
  have hc : ‖c‖ = 1 := by simp [c]
  have hgen (Z : Matrix (Fin D) (Fin D) ℂ) (hz : Z.IsHermitian) :
      star (c • Z) = -(c • Z) := by
    rw [StarModule.star_smul, show star Z = Z from hz.eq,
      show star c = -c by simp [c], neg_smul]
  have he (u : ℝ) (Z : Matrix (Fin D) (Fin D) ℂ) :
      u • (c • Z) = (-I * (u : ℂ)) • Z := by
    rw [← smul_assoc, Complex.real_smul, mul_comm]
  have hc₁ (Z W : Matrix (Fin D) (Fin D) ℂ) :
      comm (c • Z) (c • W) = c • (c • comm Z W) := by
    simp only [comm, smul_mul_assoc, mul_smul_comm, smul_sub]
  have hc₂ (Z W : Matrix (Fin D) (Fin D) ℂ) :
      nested (c • Z) (c • W) = nested Z W := by
    rw [nested, hc₁]
    have h (X Y : Matrix (Fin D) (Fin D) ℂ) :
        comm (c • X) (c • (c • Y)) = c • (c • (c • comm X Y)) := by
      simp only [comm, smul_mul_assoc, mul_smul_comm, smul_sub]
    rw [h, norm_smul, norm_smul, norm_smul, hc, one_mul, one_mul, one_mul, nested]
  have h := skew (c • A) (c • B) (hgen A hA) (hgen B hB) t ht r hr
  rw [← smul_add, he, he, he, hc₂, hc₂, hc₁] at h
  simpa only [norm_smul, hc, one_mul] using h

end LaydenF

#print axioms LaydenF.matrix
theorem onF : Target.Layden := by
  intro D A B hA hB t ht r hr
  exact LaydenF.matrix A B hA hB t ht r hr
#print axioms onF
