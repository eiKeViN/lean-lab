import LaydenSpec

import QSlice

section

/-! # Layden (2022), equations (12)–(14), on Qatlib

The Lie step applies A first. Both Strang orientations are proof devices.
No extra elementary evolutions are inserted in the output word.
-/

open Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.TrotterFormula.LieStrang
open Matrix
open scoped Classical Matrix.Norms.L2Operator

namespace LaydenQatlib
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {D : ℕ} {A B : Operator D} {t : ℝ} {r : ℕ}

local notation "E" => HamiltonianEvolution

/-- The double-commutator norm with X on the outside. -/
noncomputable def doubleNorm (X Y : Operator D) : ℝ := ‖pfComm X (pfComm X Y)‖

/-- [A,U] = -[B,U] lets either orientation use the smaller block norm. -/
private theorem comm_exact (hA : A.IsHermitian) (hB : B.IsHermitian) (t : ℝ) :
    ‖pfComm A (E (A+B) t)‖ ≤ 2 * min ‖A‖ ‖B‖ := by
  let U := E (A+B) t
  have hU : ‖U‖ ≤ 1 := l2_norm_unitary_le_one (hamiltonianEvolution_unitary (hA.add hB) t)
  have hc : Commute (A + B) U :=
    ((Commute.refl (A+B)).smul_right (-Complex.I * (t : ℂ))).exp_right
  have he : pfComm A U = -pfComm B U := by
    rw [eq_neg_iff_add_eq_zero, pfComm, pfComm, sub_add_sub_comm, ← add_mul, ← mul_add,
      hc.eq, sub_self]
  have bound (X : Operator D) : ‖pfComm X U‖ ≤ 2 * ‖X‖ := by
    calc
      _ ≤ ‖X * U‖ + ‖U * X‖ := norm_sub_le _ _
      _ ≤ ‖X‖ * ‖U‖ + ‖U‖ * ‖X‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
      _ ≤ ‖X‖ * 1 + 1 * ‖X‖ :=
        add_le_add (mul_le_mul_of_nonneg_left hU (norm_nonneg _))
          (mul_le_mul_of_nonneg_right hU (norm_nonneg _))
      _ = _ := by ring
  change ‖pfComm A U‖ ≤ _
  rcases le_total ‖A‖ ‖B‖ with h | h
  · rw [min_eq_left h]
    exact bound A
  · rw [min_eq_right h, he, norm_neg]
    exact bound B

/-- A fixed conjugator cancels at all internal interfaces of a repeated product. -/
private theorem transport (G L S U : Operator D) (hG : G.IsHermitian) (u : ℝ) (n : ℕ)
    (h : L = E G u * S * E G (-u)) :
    ‖L ^ n - U‖ ≤ |u| * ‖pfComm G U‖ + ‖S ^ n - U‖ := by
  have power (k : ℕ) : L ^ k = E G u * S ^ k * E G (-u) := by
    induction k with
    | zero =>
      rw [pow_zero, pow_zero, mul_one, ← hamiltonianEvolution_add, add_neg_cancel,
        hamiltonianEvolution_zero]
    | succ k ih =>
      rw [pow_succ, ih, h, pow_succ]
      have cancel (X : Operator D) : E G (-u) * (E G u * X) = X := by
        rw [← mul_assoc, hamiltonianEvolution_neg, one_mul]
      simp only [mul_assoc, cancel]
  have hadj : (E G u)ᴴ = E G (-u) := by
    simp [HamiltonianEvolution, ← Matrix.exp_conjTranspose,
      Matrix.conjTranspose_smul, hG.eq, RCLike.star_def]
  have hu (x : ℝ) : ‖E G x‖ ≤ 1 :=
    l2_norm_unitary_le_one (hamiltonianEvolution_unitary hG x)
  have hconj := product_formula_conjugation_commutator D G U u hG
  rw [hadj] at hconj
  rw [power, add_comm]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (E G u * U * E G (-u)) _).trans
    (add_le_add ?_ hconj)
  rw [← sub_mul, ← mul_sub]
  exact l2_norm_sandwich_le _ _ _ (hu _) (hu _)

/-- Common bound for either orientation, expressed using the exact two-block coefficients. -/
private theorem via_strang (hA : A.IsHermitian) (hB : B.IsHermitian)
    (ht : 0 ≤ t) (hr : 0 < r) (L : Operator D) (u : ℝ)
    (hu : |u| = t / r / 2)
    (h : L = E A u * pfStrang A B (t / r) * E A (-u)) :
    ‖L ^ r - E (A+B) t‖ ≤ min ‖A‖ ‖B‖ * t / r +
      (doubleNorm B A + doubleNorm A B / 2) / 12 * t ^ 3 / (r : ℝ) ^ 2 := by
  have hb := (product_formula_strang_paid_precision D r A B t
    (|t|^3 / (r : ℝ)^2 * (doubleNorm B A / 12 + doubleNorm A B / 24)) hA hB hr
    (by unfold doubleNorm; positivity) le_rfl).1
  refine (transport _ _ _ _ hA u r h).trans
    ((add_le_add (mul_le_mul_of_nonneg_left (comm_exact hA hB t) (abs_nonneg _)) hb).trans_eq ?_)
  rw [hu, abs_of_nonneg ht]
  ring

/-- Layden's first-order error estimate, including the two independent minima. -/
theorem layden (hA : A.IsHermitian) (hB : B.IsHermitian) (ht : 0 ≤ t) (hr : 0 < r) :
    ‖(pfLie A B (t/r)) ^ r - E (A+B) t‖ ≤
      min (‖pfComm A B‖ / 2 * t^2 / r)
        (min (min ‖A‖ ‖B‖ * t / r +
          (min (doubleNorm A B) (doubleNorm B A) +
            max (doubleNorm A B) (doubleNorm B A) / 2) / 12 * t^3 / (r : ℝ)^2) 2) := by
  have hr' : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hL : pfLie A B (t/r) ∈ Matrix.unitaryGroup (Fin D) ℂ :=
    (Matrix.unitaryGroup _ _).mul_mem (hamiltonianEvolution_unitary hB _)
      (hamiltonianEvolution_unitary hA _)
  refine le_min ?_ (le_min ?_ ?_)
  · have hp := pf_unitary_power_error _ _ hL (hamiltonianEvolution_unitary (hA.add hB) (t/r)) r
    have he : E (A+B) (t/r) ^ r = E (A+B) t := by
      rw [pf_evolution_pow, mul_div_cancel₀ _ hr'.ne']
    rw [he] at hp
    refine (hp.trans (mul_le_mul_of_nonneg_left
      (product_formula_lie_two_term D A B (t/r) hA hB) hr'.le)).trans_eq ?_
    rw [pfComm, norm_sub_rev (B * A), pfComm]
    field_simp
  · let s := t / r
    have hs : 0 ≤ s / 2 := by unfold s; positivity
    rcases le_total (doubleNorm A B) (doubleNorm B A) with hab | hba
    · rw [min_eq_left hab, max_eq_right hab, min_comm ‖A‖ ‖B‖, add_comm A B]
      apply via_strang hB hA ht hr _ (s / 2) (abs_of_nonneg hs)
      change E B s * E A s = E B (s/2) * (E B (s/2) * E A s * E B (s/2)) * E B (-(s/2))
      rw [mul_assoc (E B (s/2)) _ (E B (-(s/2))), mul_assoc (E B (s/2) * E A s),
        ← hamiltonianEvolution_add, add_neg_cancel,
        hamiltonianEvolution_zero, mul_one, ← mul_assoc, ← hamiltonianEvolution_add,
        add_halves]
    · rw [min_eq_right hba, max_eq_left hba]
      apply via_strang hA hB ht hr _ (-(s / 2)) (by rw [abs_neg]; exact abs_of_nonneg hs)
      change E B s * E A s = E A (-(s/2)) * (E A (s/2) * E B s * E A (s/2)) * E A (- -(s/2))
      rw [neg_neg, ← mul_assoc (E A (-(s/2))) (E A (s/2) * E B s),
        ← mul_assoc (E A (-(s/2))) (E A (s/2)), hamiltonianEvolution_neg, one_mul,
        mul_assoc, ← hamiltonianEvolution_add, add_halves]
  · refine (norm_sub_le _ _).trans ?_
    have hx := l2_norm_unitary_le_one ((Matrix.unitaryGroup _ _).pow_mem hL r)
    have hy := l2_norm_unitary_le_one (hamiltonianEvolution_unitary (hA.add hB) t)
    exact (add_le_add hx hy).trans_eq (by norm_num)

end LaydenQatlib
theorem onQ : Target.Layden := by
  intro D A B hA hB t ht r hr
  exact LaydenQatlib.layden hA hB ht hr
#print axioms onQ
