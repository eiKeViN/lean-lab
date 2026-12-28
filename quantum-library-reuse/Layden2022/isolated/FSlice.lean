/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors

A source slice from FQFP commit 9261b7066fcbab7132fb50ab1afe7b8da51c67c4.
Original declarations except the proof of exp_duhamel, replaced by direct FTC.
The import list, module boundaries and namespace openings have been adapted.
-/
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Order.Lattice
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.CStarAlgebra.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

noncomputable section
set_option maxHeartbeats 2000000


-- FQFP/Analysis/Normed/Algebra/RealScalar.lean 32–46

namespace RealScalar

attribute [scoped instance 100] normedAlgebraReal

end RealScalar

/-- To prove a property of a real Banach algebra structure, it suffices to prove it for
the unique real structure extending each rational Banach algebra structure. -/
@[elab_as_elim]
theorem NormedAlgebra.real_induction {A : Type*} [NormedRing A] [CompleteSpace A]
    (N : NormedAlgebra ℝ A) {motive : NormedAlgebra ℝ A → Prop}
    (rat : ∀ [NormedAlgebra ℚ A], motive (normedAlgebraReal A)) : motive N := by
  let := N
  let : NormedAlgebra ℚ A := .restrictScalars ℚ ℝ A
  exact Subsingleton.elim (normedAlgebraReal A) N ▸ rat

-- FQFP/Analysis/CStarAlgebra/UnitaryError.lean 20–55

variable {A : Type*} [NormedRing A] [StarRing A] [CStarRing A]

/-- The errors of two successive unitary factors add in operator norm. -/
theorem TrotterError.unitary_mul_error (a b c d : unitary A) :
    ‖((a * b : unitary A) : A) - (c * d : unitary A)‖ ≤ ‖(a : A) - c‖ + ‖(b : A) - d‖ := by
  change ‖(a : A) * b - (c : A) * d‖ ≤ _
  refine (norm_sub_le_norm_sub_add_norm_sub _ ((a : A) * d) _).trans_eq ?_
  rw [← mul_sub, ← sub_mul, CStarRing.norm_coe_unitary_mul, CStarRing.norm_mul_coe_unitary,
    add_comm]

namespace CStarRing

/-- Error measured after right multiplication by an invariant input operator accumulates
at most linearly under repeated unitary steps. Only the exact step needs to commute with it. -/
theorem norm_pow_sub_pow_mul_le (V U : unitary A) {P : A} (h : Commute (U : A) P) (r : ℕ) :
    ‖((V : A) ^ r - (U : A) ^ r) * P‖ ≤ r * ‖((V : A) - U) * P‖ := by
  induction r with
  | zero => simp
  | succ r ih =>
    have he : ((V : A) ^ (r + 1) - (U : A) ^ (r + 1)) * P =
        (V : A) * (((V : A) ^ r - (U : A) ^ r) * P) +
          (((V : A) - U) * P) * (U : A) ^ r := by
      rw [mul_assoc ((V : A) - U), ← (h.pow_left r).eq, ← mul_assoc,
        ← mul_assoc ((V : A) - U), ← add_mul, mul_sub, sub_mul (V : A), sub_add_sub_cancel,
        pow_succ', pow_succ']
    rw [he, Nat.cast_succ, add_mul, one_mul]
    refine (norm_add_le ..).trans ?_
    rw [norm_coe_unitary_mul, norm_mul_mem_unitary _ (pow_mem U.property r)]
    exact add_le_add_left ih _

/-- Repeating unitary steps increases the norm error by at most the step count. -/
theorem norm_pow_sub_pow_le (V U : unitary A) (r : ℕ) :
    ‖(V : A) ^ r - (U : A) ^ r‖ ≤ r * ‖(V : A) - U‖ := by
  simpa only [mul_one] using norm_pow_sub_pow_mul_le V U (Commute.one_right _) r

end CStarRing

-- FQFP/Algebra/Algebra/ScalarIdentities.lean 27–48

namespace TrotterError

open scoped algebraMap

/-- Scalar multiplication is right multiplication by the image of the scalar. -/
lemma smul_eq_mul_right {𝔸 R : Type*} [CommSemiring R] [Semiring 𝔸] [Algebra R 𝔸] (r : R) (a : 𝔸) :
    r • a = a * algebraMap R 𝔸 r := by
  rw [Algebra.smul_def, Algebra.commutes]

/-- The Taylor coefficient `(j! : ℝ)⁻¹ * τ^j` acting by `•` equals the paper's form
`(j! : ℝ)⁻¹ • x * (τ : 𝔸)^j`. -/
lemma pow_smul_eq_smul_mul {𝔸 : Type*} [Semiring 𝔸] [Algebra ℝ 𝔸] (j : ℕ) (x : 𝔸) (τ : ℝ) :
    ((Nat.factorial j : ℝ)⁻¹ * τ ^ j) • x = (Nat.factorial j : ℝ)⁻¹ • x * (τ : 𝔸) ^ j := by
  rw [mul_smul, smul_eq_mul_right (τ ^ j) x]
  simp

/-- Right multiplication by a scalar combines the two scalar factors. -/
lemma smul_mul_cast {𝔸 R : Type*} [CommSemiring R] [Semiring 𝔸] [Algebra R 𝔸]
    (r c : R) (a : 𝔸) : (r • a) * algebraMap R 𝔸 c = (r * c) • a := by
  rw [smul_eq_mul_right r a, smul_eq_mul_right (r * c) a, map_mul, mul_assoc]

end TrotterError

-- FQFP/Analysis/Normed/Algebra/Exponential.lean 34–55

open Finset NormedSpace

namespace TrotterError

/-- `exp (-x) * exp x = 1`. -/
lemma exp_neg_mul_self {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℚ 𝔸] [CompleteSpace 𝔸] (x : 𝔸) :
    exp (-x) * exp x = 1 :=
  (invertibleExp x).invOf_mul_self

/-- `exp x * exp (-x) = 1`. -/
lemma exp_mul_neg_self {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℚ 𝔸] [CompleteSpace 𝔸] (x : 𝔸) :
    exp x * exp (-x) = 1 :=
  (invertibleExp x).mul_invOf_self

/-- `exp (t • x) = exp ((t / (r : ℝ)) • x) ^ r` for `r > 0`. -/
lemma exp_smul_eq_pow_of_div {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℚ 𝔸] [CompleteSpace 𝔸]
    [NormedSpace ℝ 𝔸] (x : 𝔸) (t : ℝ) {r : ℕ} (hr : 0 < r) :
    exp (t • x) = exp ((t / (r : ℝ)) • x) ^ r := by
  rw [← NormedSpace.exp_nsmul, ← Nat.cast_smul_eq_nsmul (R := ℝ), smul_smul,
    mul_div_cancel₀ _ (by positivity)]

end TrotterError

namespace TrotterError
open NormedSpace MeasureTheory Finset LieAlgebra
open scoped BigOperators ContDiff algebraMap Topology Interval RealScalar
attribute [local instance] LieRing.ofAssociativeRing

-- FQFP/Algebra/Lie/IteratedCommutator.lean 39–44

@[simp] lemma ad_pow_succ {R 𝔸 : Type*} [CommRing R] [Ring 𝔸] [LieAlgebra R 𝔸] (A : 𝔸) (q : ℕ)
    (B : 𝔸) : ((ad R 𝔸 A) ^ (q + 1)) B = ⁅A, ((ad R 𝔸 A) ^ q) B⁆ := by simp [pow_succ']

/-- The `q`-fold iterated adjoint `ad_A^q = (ad A)^q`, as an ℝ-linear endomorphism of `𝔸`. -/
abbrev adPow {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] (A : 𝔸) (q : ℕ) : Module.End ℝ 𝔸 :=
  (ad ℝ 𝔸 A) ^ q

-- FQFP/Analysis/Calculus/Taylor.lean 134–153

/-- Taylor's integral remainder for a smooth curve, using ordinary derivatives throughout.
The oriented formula also holds when the endpoints coincide. -/
theorem taylor_integral_remainder_iteratedDeriv
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : ℝ → E} {n : ℕ} (hf : ContDiff ℝ (n + 1 : ℕ) f) (a b : ℝ) :
    f b - ∑ k ∈ range (n + 1), ((k.factorial : ℝ)⁻¹ * (b - a) ^ k) • iteratedDeriv k f a =
      ∫ s in a..b, ((b - s) ^ n / (n.factorial : ℝ)) • iteratedDeriv (n + 1) f s := by
  rcases eq_or_ne a b with rfl | hab
  · simp [zero_pow_eq, Finset.sum_ite_eq']
  have hu := uniqueDiffOn_uIcc hab
  have he (k : ℕ) (hk : k ≤ n + 1) {s : ℝ} (hs : s ∈ Set.uIcc a b) :
      iteratedDerivWithin k f (Set.uIcc a b) s = iteratedDeriv k f s :=
    iteratedDerivWithin_eq_iteratedDeriv hu (hf.contDiffAt.of_le (mod_cast hk)) hs
  have ht := taylor_integral_remainder (x₀ := a) (x := b) (n := n) hf.contDiffOn
  rw [taylor_within_apply] at ht
  refine Eq.trans ?_ (ht.trans ?_)
  · congr 1
    exact sum_congr rfl fun k hk =>
      congrArg (_ • ·) (he k (mem_range.mp hk).le Set.left_mem_uIcc).symm
  · exact intervalIntegral.integral_congr fun s hs => congrArg (_ • ·) (he _ le_rfl hs)

-- FQFP/Analysis/SpecialFunctions/Integrals/Monomial.lean 36–41

/-- The absolute value of an oriented integral of a nonnegative function is its integral
over the unordered interval. -/
lemma abs_integral_eq_integral_uIoc {f : ℝ → ℝ} (hf : ∀ t, 0 ≤ f t) (a b : ℝ) :
    |∫ t in a..b, f t| = ∫ t in Set.uIoc a b, f t :=
  (intervalIntegral.abs_integral_eq_abs_integral_uIoc f).trans
    (abs_of_nonneg (MeasureTheory.integral_nonneg hf))

-- FQFP/Analysis/SpecialFunctions/Integrals/IteratedBounds.lean 121–162, 200–221

/-- The beta-type integral `∫ u in uIoc 0 τ, |τ - u|^(q-1) du = |τ|^q / q`, for `1 ≤ q`. -/
lemma integral_abs_sub_pow_uIoc (q : ℕ) (τ : ℝ) (hq : 1 ≤ q) :
    (∫ u in Set.uIoc (0 : ℝ) τ, |τ - u| ^ (q - 1)) = |τ| ^ q / (q : ℝ) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by lia : q ≠ 0)
  rw [Set.uIoc_comm]
  simpa only [Nat.add_one_sub_one, abs_sub_comm τ, zero_sub, abs_neg, Nat.cast_succ] using
    integral_pow_abs_sub_uIoc (a := τ) (b := 0) n

/-- A pointwise power bound centered at the terminal endpoint bounds the integral for either
orientation of the interval. -/
lemma norm_intervalIntegral_le_of_le_abs_sub_pow {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : ℝ → E) {C τ : ℝ} {q : ℕ} (hC : 0 ≤ C) (hq : 1 ≤ q)
    (h : ∀ u ∈ Set.uIoc (0 : ℝ) τ, ‖f u‖ ≤ C * |τ - u| ^ (q - 1)) :
    ‖∫ u in 0..τ, f u‖ ≤ C * (|τ| ^ q / q) := by
  calc
    _ ≤ |∫ u in 0..τ, C * |τ - u| ^ (q - 1)| := by
      apply intervalIntegral.norm_integral_le_abs_of_norm_le
      · rw [ae_restrict_iff' measurableSet_uIoc]
        filter_upwards with u hu
        exact h u hu
      · exact (by fun_prop : Continuous fun u : ℝ ↦ C * |τ - u| ^ (q - 1)).intervalIntegrable 0 τ
    _ = _ := by
      rw [abs_integral_eq_integral_uIoc (f := fun u => C * |τ - u| ^ (q - 1))
        (fun _ => by positivity), integral_const_mul, integral_abs_sub_pow_uIoc q τ hq]

/-- A power weight on an oriented interval integrates a uniform norm bound.
The additional factor `τ ^ m / D` allows for lower-order Taylor coefficients. -/
lemma norm_integral_sub_pow_mul_pow_smul_le {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (q m : ℕ) {D τ C : ℝ} (hq : 1 ≤ q) (hD : 0 < D) (hC : 0 ≤ C)
    (hf : ∀ u ∈ Set.uIoc (0 : ℝ) τ, ‖f u‖ ≤ C) :
    ‖∫ u in 0..τ, ((τ - u) ^ (q - 1) * τ ^ m / D) • f u‖ ≤
      C * |τ| ^ (q + m) / ((q : ℝ) * D) := by
  calc
    _ ≤ (C * (|τ| ^ m / D)) * (|τ| ^ q / (q : ℝ)) := by
      apply norm_intervalIntegral_le_of_le_abs_sub_pow _ (by positivity) hq
      intro u hu
      rw [norm_smul, Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_pow, abs_of_pos hD]
      exact (mul_le_mul_of_nonneg_left (hf u hu) (by positivity)).trans_eq (by ring)
    _ = _ := by
      rw [pow_add]
      ring

/-- The standard Taylor remainder integral equals the paper's substituted form:
`∫₀^τ (τ-s)^n/n! • F s = ∫₀^τ F (τ-s) * (s^n/n!)`. -/
lemma integral_smul_eq_integral_mul_sub {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    (F : ℝ → 𝔸) (n : ℕ) (τ : ℝ) :
    (∫ s in 0..τ, ((τ - s) ^ n / (Nat.factorial n : ℝ)) • F s) =
      ∫ s in 0..τ, F (τ - s) * ((s ^ n / (Nat.factorial n : ℝ)) : 𝔸) := by
  simpa only [sub_sub_cancel, sub_self, sub_zero, Algebra.smul_def, Algebra.commutes] using
    intervalIntegral.integral_comp_sub_left (a := 0) (b := τ) (d := τ)
      (f := fun u => F (τ - u) * ((u ^ n / (Nat.factorial n : ℝ)) : 𝔸))

/-- The substituted Taylor integral of a uniformly bounded function has the sharp
factorial bound for either sign of the endpoint. -/
lemma norm_integral_taylor_remainder_le {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    (f : ℝ → A) {p : ℕ} (hp : 1 ≤ p) {τ C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ u ∈ Set.uIoc 0 τ, ‖f u‖ ≤ C) :
    ‖∫ s in 0..τ, f (τ - s) * ((s ^ (p - 1) / ((p - 1).factorial : ℝ)) : A)‖ ≤
      C * |τ| ^ p / p.factorial := by
  rw [← integral_smul_eq_integral_mul_sub]
  simpa only [pow_zero, mul_one, Nat.add_zero, ← Nat.cast_mul,
    Nat.mul_factorial_pred (Nat.one_le_iff_ne_zero.mp hp)] using
    norm_integral_sub_pow_mul_pow_smul_le f p 0 (D := (p - 1).factorial) hp
      (by positivity) hC hf

-- FQFP/Analysis/Normed/Algebra/ExponentialCalculus.lean 71–78, 82–108

/-- `u ↦ exp (u • A)` is smooth. -/
lemma contDiff_exp_smul_const {𝔸 : Type*} [NormedRing 𝔸]
    [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] (A : 𝔸) :
    ContDiff ℝ ∞ (fun t : ℝ => exp (t • A)) := by
  rw [contDiff_iff_contDiffAt]
  intro t
  have g : ContDiff ℝ ∞ (fun x : ℝ => x • A) := contDiff_id.smul contDiff_const
  exact ((NormedSpace.exp_analytic (t • A)).contDiffAt).comp t (g.contDiffAt)

/-- The exponential of a real multiple of a skew-adjoint element is unitary. -/
lemma exp_smul_mem_unitary_of_skewAdjoint {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℚ 𝔸]
    [NormedSpace ℝ 𝔸] [CompleteSpace 𝔸] [StarRing 𝔸] [ContinuousStar 𝔸]
    [StarModule ℝ 𝔸] {a : 𝔸} (ha : star a = -a) (t : ℝ) :
    exp (t • a) ∈ unitary 𝔸 := by
  have hta : star (t • a) = -(t • a) := by
    rw [StarModule.star_smul, ha, smul_neg, star_trivial]
  exact exp_mem_unitary_of_mem_skewAdjoint (skewAdjoint.mem_iff.mpr hta)

/-- In a C*-algebra, the exponential of an anti-Hermitian (`star a = -a`) multiple is unitary,
hence has norm `1`: `‖exp (t • a)‖ = 1`. -/
lemma norm_exp_smul_of_skewAdjoint {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℚ 𝔸]
    [NormedSpace ℝ 𝔸] [CompleteSpace 𝔸] [StarRing 𝔸] [CStarRing 𝔸] [Nontrivial 𝔸]
    [StarModule ℝ 𝔸] {a : 𝔸} (ha : star a = -a) (t : ℝ) :
    ‖exp (t • a)‖ = 1 :=
  CStarRing.norm_of_mem_unitary (exp_smul_mem_unitary_of_skewAdjoint ha t)

/-- A skew-adjoint exponential is a contraction, including in the zero algebra. -/
lemma norm_exp_smul_le_one_of_skewAdjoint {𝔸 : Type*} [NormedRing 𝔸]
    [NormedAlgebra ℚ 𝔸] [NormedSpace ℝ 𝔸] [CompleteSpace 𝔸]
    [StarRing 𝔸] [CStarRing 𝔸] [StarModule ℝ 𝔸]
    {a : 𝔸} (ha : star a = -a) (t : ℝ) : ‖exp (t • a)‖ ≤ 1 := by
  rcases subsingleton_or_nontrivial 𝔸 with h | h
  · have := h
    simp [Subsingleton.elim (exp (t • a)) 0]
  · have := h
    exact (norm_exp_smul_of_skewAdjoint ha t).le

-- FQFP/Analysis/Normed/Algebra/ExponentialConjugation.lean 51–122, 133–161, 190–198

/-- Single conjugation `e^{τA} X e^{-τA} = exp (τ • A) * X * exp ((-τ) • A)`. -/
noncomputable def expSMulConj {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    (A X : 𝔸) (τ : ℝ) : 𝔸 :=
  exp (τ • A) * X * exp ((-τ) • A)

/-- The conjugation `t ↦ expSMulConj A Y t` is smooth. -/
lemma contDiff_expSMulConj {𝔸 : Type*} [NormedRing 𝔸]
    [NormedAlgebra ℚ 𝔸] [CompleteSpace 𝔸] (A Y : 𝔸) :
    ContDiff ℝ ∞ (fun t : ℝ => expSMulConj A Y t) := by
  unfold expSMulConj
  exact ((contDiff_exp_smul_const A).mul contDiff_const).mul
    ((contDiff_exp_smul_const A).comp contDiff_neg)

/-- The conjugation `t ↦ expSMulConj A Y t` is continuous. -/
@[fun_prop]
lemma continuous_expSMulConj {𝔸 : Type*} [NormedRing 𝔸]
    [NormedAlgebra ℚ 𝔸] [CompleteSpace 𝔸] (A Y : 𝔸) :
    Continuous (fun t : ℝ => expSMulConj A Y t) :=
  (contDiff_expSMulConj A Y).continuous

/-- Derivative of the conjugation:
`d/dτ expSMulConj A X τ = expSMulConj A ⁅A, X⁆ τ`
(i.e. `e^{τA} [A, X] e^{-τA}`). -/
theorem expSMulConj_hasDerivAt {𝔸 : Type*} [NormedRing 𝔸]
    [NormedAlgebra ℚ 𝔸] [CompleteSpace 𝔸] (A X : 𝔸) (τ : ℝ) :
    HasDerivAt (fun s => expSMulConj A X s) (expSMulConj A ⁅A, X⁆ τ) τ := by
  have hneg : HasDerivAt (fun s : ℝ => exp ((-s) • A)) (-A * exp ((-τ) • A)) τ := by
    have h := hasDerivAt_exp_smul_const' (-A) τ
    convert h using 2 <;> simp
  have hmain : HasDerivAt (fun s : ℝ => exp (s • A) * X * exp ((-s) • A))
      (exp (τ • A) * (A * X - X * A) * exp ((-τ) • A)) τ := by
    have h' : HasDerivAt (fun s : ℝ => exp (s • A) * X * exp ((-s) • A))
        (((A * exp (τ • A)) * X) * exp ((-τ) • A) +
          (exp (τ • A) * X) * (-A * exp ((-τ) • A))) τ :=
      (hasDerivAt_exp_smul_const' A τ).mul_const X |>.mul hneg
    convert h' using 1
    noncomm_ring [((Commute.refl A).smul_right τ).exp_right.eq,
      ((Commute.refl A).smul_right (-τ)).exp_right.eq]
  simpa [expSMulConj, Ring.lie_def] using hmain

/-- Fundamental theorem of calculus for the conjugation:
`expSMulConj A X τ - X = ∫ s in 0..τ, expSMulConj A ⁅A, X⁆ s`. -/
theorem expSMulConj_sub_eq_integral {𝔸 : Type*} [NormedRing 𝔸]
    [NormedAlgebra ℚ 𝔸] [CompleteSpace 𝔸] (A X : 𝔸) (τ : ℝ) :
    expSMulConj A X τ - X = ∫ s in 0..τ, expSMulConj A ⁅A, X⁆ s := by
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) τ,
      HasDerivAt (fun s => expSMulConj A X s) (expSMulConj A ⁅A, X⁆ x) x :=
    fun x _ => expSMulConj_hasDerivAt A X x
  have hint : IntervalIntegrable (fun s => expSMulConj A ⁅A, X⁆ s) volume 0 τ :=
    (continuous_expSMulConj A ⁅A, X⁆).intervalIntegrable 0 τ
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun s => expSMulConj A X s) (f' := fun s => expSMulConj A ⁅A, X⁆ s)
    (a := 0) (b := τ) hderiv hint
  rw [h]; simp [expSMulConj]

/-- The `j`-th iterated derivative of `τ ↦ expSMulConj A X τ` is
`τ ↦ expSMulConj A (adPow A j X) τ`. -/
lemma iteratedDeriv_expSMulConj {𝔸 : Type*} [NormedRing 𝔸]
    [NormedAlgebra ℚ 𝔸] [CompleteSpace 𝔸] (A X : 𝔸) (j : ℕ) :
    iteratedDeriv j (fun τ => expSMulConj A X τ) = fun τ => expSMulConj A (adPow A j X) τ := by
  induction j with
  | zero => simp [iteratedDeriv_zero]
  | succ j ih =>
      rw [iteratedDeriv_succ, ih]
      funext t
      rw [(expSMulConj_hasDerivAt A (adPow A j X) t).deriv, ad_pow_succ]

/-- The `j`-th iterated derivative of `τ ↦ expSMulConj A X τ` at `0` is `adPow A j X`. -/
theorem iteratedDeriv_expSMulConj_zero {𝔸 : Type*} [NormedRing 𝔸]
    [NormedAlgebra ℚ 𝔸] [CompleteSpace 𝔸] (A X : 𝔸) (j : ℕ) :
    iteratedDeriv j (fun τ => expSMulConj A X τ) 0 = adPow A j X := by
  rw [iteratedDeriv_expSMulConj]; simp [expSMulConj]

/-- Single-layer Taylor expansion (theory.tex:137-150):
`expSMulConj A X τ = Σ_{j<p} adPow A j X τ^j/j! +
  ∫₀^τ expSMulConj A (adPow A p X) (τ-s) s^{p-1}/(p-1)!`. -/
theorem expSMulConj_taylor {𝔸 : Type*} [NormedRing 𝔸]
    [NormedAlgebra ℚ 𝔸] [CompleteSpace 𝔸] (A X : 𝔸) (p : ℕ) (τ : ℝ) (hp : 1 ≤ p) :
    expSMulConj A X τ =
      (∑ j ∈ Finset.range p, (Nat.factorial j : ℝ)⁻¹ • (adPow A j X) * (τ ^ j : 𝔸))
      + ∫ s in 0..τ, expSMulConj A (adPow A p X) (τ - s) *
          ((s ^ (p - 1) / (Nat.factorial (p - 1) : ℝ)) : 𝔸) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hp)
  have ht := taylor_integral_remainder_iteratedDeriv (n := n)
    (contDiff_infty.mp (contDiff_expSMulConj A X) (n + 1)) 0 τ
  rw [← sub_eq_iff_eq_add', Nat.add_one_sub_one, ← integral_smul_eq_integral_mul_sub]
  simp only [sub_zero, iteratedDeriv_expSMulConj_zero, pow_smul_eq_smul_mul] at ht
  simpa only [iteratedDeriv_expSMulConj] using ht

/-- The `p = 2` specialization of the single-layer Taylor expansion:
`expSMulConj A X τ = X + ⁅A, X⁆ * τ + ∫₀^τ expSMulConj A (adPow A 2 X) (τ-s) * s`. -/
lemma expSMulConj_taylor_two {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℚ 𝔸] [CompleteSpace 𝔸]
    (A X : 𝔸) (τ : ℝ) :
    expSMulConj A X τ = X + ⁅A, X⁆ * (τ : 𝔸) +
      ∫ s in 0..τ, expSMulConj A (adPow A 2 X) (τ - s) * (s : 𝔸) := by
  rw [expSMulConj_taylor A X 2 τ (by norm_num)]
  congr 1
  · rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
    simp [adPow, Nat.factorial, pow_succ, pow_zero]
  · apply intervalIntegral.integral_congr_uIoo
    intro s _
    norm_num

/-- Conjugation by the exponential of a skew-adjoint element preserves the norm. -/
lemma norm_expSMulConj_eq_of_skewAdjoint {𝔸 : Type*} [NormedRing 𝔸]
    [NormedAlgebra ℚ 𝔸] [CompleteSpace 𝔸]
    [StarRing 𝔸] [CStarRing 𝔸] [StarModule ℝ 𝔸]
    (A X : 𝔸) (hskew : star A = -A) (u : ℝ) :
    ‖expSMulConj A X u‖ = ‖X‖ := by
  unfold expSMulConj
  rw [CStarRing.norm_mul_mem_unitary _ (exp_smul_mem_unitary_of_skewAdjoint hskew (-u)),
    CStarRing.norm_mem_unitary_mul _ (exp_smul_mem_unitary_of_skewAdjoint hskew u)]

section
variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]

-- The statement is from Analysis/ODE/TimeOrderedExp.lean 380–382.
-- Direct FTC replaces timeOrderedExp_duhamel to avoid the Dyson-series dependencies.

-- FQFP/Analysis/ODE/TimeOrderedExp.lean 380–382

lemma exp_duhamel (H : 𝔸) {R U : ℝ → 𝔸} {U₀ : 𝔸} (hR : Continuous R)
    (hU : ∀ t, HasDerivAt U (H * U t + R t) t) (hU0 : U 0 = U₀) (t : ℝ) :
    U t = exp (t • H) * U₀ + ∫ τ in 0..t, exp ((t - τ) • H) * R τ := by

  letI : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℝ 𝔸
  have hderiv (x : ℝ) : HasDerivAt (fun y => exp ((t - y) • H) * U y)
      (exp ((t - x) • H) * R x) x := by
    have hd := HasDerivAt.comp_const_sub t x (hasDerivAt_exp_smul_const H (t - x))
    convert hd.mul (hU x) using 1
    noncomm_ring
  have hcont : Continuous (fun y : ℝ => exp ((t - y) • H) * R y) := by
    exact ((contDiff_exp_smul_const H).continuous.comp
      (continuous_const.sub continuous_id)).mul hR
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun y => exp ((t - y) • H) * U y)
    (f' := fun y => exp ((t - y) • H) * R y)
    (a := 0) (b := t) (fun x _ => hderiv x) (hcont.intervalIntegrable 0 t)
  rw [h, sub_self, zero_smul, exp_zero, one_mul, sub_zero, hU0, add_comm, sub_add_cancel]
end

-- FQFP/Analysis/Normed/Algebra/ProductFormula/Prefactor.lean 46–133, 204–413

/-! ### Two-summand Duhamel identity -/

/-- The two-summand additive error identity (`prefactor.tex:16`, in anti-Hermitian-generator
form): for `S₁(t) = e^{tB} e^{tA}` and `H = A + B`,
`S₁(t) - e^{tH} = ∫₀ᵗ e^{(t-τ)H} (e^{τB} A e^{-τB} - A) e^{τB} e^{τA} dτ`. -/
lemma exp_mul_exp_sub_exp_add_eq_integral {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℚ 𝔸]
    [CompleteSpace 𝔸] (A B : 𝔸) (t : ℝ) :
    exp (t • B) * exp (t • A) - exp (t • (A + B)) =
      ∫ τ in 0..t,
        exp ((t - τ) • (A + B)) * (expSMulConj B A τ - A) * exp (τ • B) * exp (τ • A) := by
  have hR : Continuous (fun τ : ℝ => (expSMulConj B A τ - A) * exp (τ • B) * exp (τ • A)) := by
    unfold expSMulConj
    fun_prop
  have hU : ∀ s : ℝ, HasDerivAt (fun r : ℝ => exp (r • B) * exp (r • A))
      ((A + B) * (exp (s • B) * exp (s • A)) +
        (expSMulConj B A s - A) * exp (s • B) * exp (s • A)) s := by
    intro s
    have hderiv : HasDerivAt (fun r : ℝ => exp (r • B) * exp (r • A))
        ((B * exp (s • B)) * exp (s • A) + exp (s • B) * (A * exp (s • A))) s :=
      (hasDerivAt_exp_smul_const' B s).mul (hasDerivAt_exp_smul_const' A s)
    have hexp : exp ((-s) • B) * exp (s • B) = 1 := by
      simpa [neg_smul] using (exp_neg_mul_self (s • B) : exp (-(s • B)) * exp (s • B) = 1)
    have hkey : (B * exp (s • B)) * exp (s • A) + exp (s • B) * (A * exp (s • A)) =
        (A + B) * (exp (s • B) * exp (s • A)) +
          (expSMulConj B A s - A) * exp (s • B) * exp (s • A) := by
      unfold expSMulConj
      have hmid : exp (s • B) * A * exp ((-s) • B) * exp (s • B) * exp (s • A) =
          exp (s • B) * A * exp (s • A) := by
        calc
          exp (s • B) * A * exp ((-s) • B) * exp (s • B) * exp (s • A)
              = exp (s • B) * A * (exp ((-s) • B) * exp (s • B)) * exp (s • A) := by noncomm_ring
          _ = exp (s • B) * A * exp (s • A) := by rw [hexp, mul_one]
      calc
        (B * exp (s • B)) * exp (s • A) + exp (s • B) * (A * exp (s • A))
            = (A + B) * (exp (s • B) * exp (s • A)) +
                exp (s • B) * A * exp (s • A) - A * exp (s • B) * exp (s • A) := by noncomm_ring
        _ = (A + B) * (exp (s • B) * exp (s • A)) +
              exp (s • B) * A * exp ((-s) • B) * exp (s • B) * exp (s • A)
                - A * exp (s • B) * exp (s • A) := by rw [← hmid]
        _ = (A + B) * (exp (s • B) * exp (s • A)) +
              (exp (s • B) * A * exp ((-s) • B) - A) *
                exp (s • B) * exp (s • A) := by noncomm_ring
    simpa [hkey] using hderiv
  have hU0 : exp ((0 : ℝ) • B) * exp ((0 : ℝ) • A) = 1 := by simp
  rw [sub_eq_iff_eq_add']
  simpa only [mul_one, mul_assoc] using exp_duhamel (A + B) hR hU hU0 t

/-! ### First-order two-summand bound -/

/-- The two-summand first-order Lie-Trotter bound (`prefactor.tex:29`, anti-Hermitian-generator
form): for anti-Hermitian `A, B`, `‖e^{tB} e^{tA} - e^{t(A+B)}‖ ≤ (t²/2) · ‖⁅B, A⁆‖`. -/
theorem firstOrder_twoTerm {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    [CompleteSpace 𝔸] [StarRing 𝔸] [CStarRing 𝔸]
    [StarModule ℝ 𝔸] (A B : 𝔸) (hA : star A = -A) (hB : star B = -B) :
    ∀ t : ℝ, 0 ≤ t →
      ‖exp (t • B) * exp (t • A) - exp (t • (A + B))‖ ≤ (t ^ 2 / 2) * ‖⁅B, A⁆‖ := by
  cases ‹NormedAlgebra ℝ 𝔸› using NormedAlgebra.real_induction
  have hAB : star (A + B) = -(A + B) := (skewAdjoint 𝔸).add_mem hA hB
  intro t ht
  calc
    ‖exp (t • B) * exp (t • A) - exp (t • (A + B))‖
        = ‖∫ τ in 0..t,
            exp ((t - τ) • (A + B)) * (expSMulConj B A τ - A) * exp (τ • B) * exp (τ • A)‖ := by
            rw [exp_mul_exp_sub_exp_add_eq_integral A B t]
    _ ≤ ∫ τ in 0..t, ‖⁅B, A⁆‖ * τ := by
        have hpoint : ∀ τ ∈ Set.Ioc (0 : ℝ) t,
            ‖exp ((t - τ) • (A + B)) * (expSMulConj B A τ - A) * exp (τ • B) * exp (τ • A)‖ ≤
              ‖⁅B, A⁆‖ * τ := by
          intro τ hτ
          have hunitAB := exp_smul_mem_unitary_of_skewAdjoint hAB (t - τ)
          have hunitB := exp_smul_mem_unitary_of_skewAdjoint hB τ
          have hunitA := exp_smul_mem_unitary_of_skewAdjoint hA τ
          have hconj : ‖expSMulConj B A τ - A‖ ≤ ‖⁅B, A⁆‖ * τ := by
            rw [expSMulConj_sub_eq_integral]
            simpa only [sub_zero, abs_of_nonneg hτ.1.le] using
              intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := τ)
                (fun s _ => (norm_expSMulConj_eq_of_skewAdjoint B ⁅B, A⁆ hB s).le)
          rw [CStarRing.norm_mul_mem_unitary _ hunitA, CStarRing.norm_mul_mem_unitary _ hunitB,
            CStarRing.norm_mem_unitary_mul _ hunitAB]
          exact hconj
        have hcont_g : Continuous (fun τ : ℝ => ‖⁅B, A⁆‖ * τ) :=
          continuous_const.mul continuous_id
        exact intervalIntegral.norm_integral_le_of_norm_le ht
          (by filter_upwards with τ hτ; exact hpoint τ hτ)
          (hcont_g.intervalIntegrable (μ := MeasureTheory.volume) 0 t)
    _ = (t ^ 2 / 2) * ‖⁅B, A⁆‖ := by
        rw [intervalIntegral.integral_const_mul, integral_id, zero_pow (by decide : (2 : ℕ) ≠ 0),
          sub_zero, mul_comm]

/-! ### Second-order two-summand bound -/

/-- The second-order kernel `𝒯₂(τ)` of prefactor.tex:60, anti-Hermitian-generator form:
`e^{τB} (A/2) e^{-τB} - A/2 - e^{-(τ/2)A} B e^{(τ/2)A} + B`. -/
noncomputable def secondOrderKernel {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    (A B : 𝔸) (τ : ℝ) : 𝔸 :=
  expSMulConj B ((1 / 2 : ℝ) • A) τ - (1 / 2 : ℝ) • A -
    expSMulConj A B (-(τ / 2)) + B

/-- The second-order Duhamel identity (prefactor.tex:52–57, anti-Hermitian-generator form). -/
lemma secondOrder_sub_eq_integral {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℚ 𝔸]
    [CompleteSpace 𝔸] (A B : 𝔸) (t : ℝ) :
    exp ((t / 2) • A) * exp (t • B) * exp ((t / 2) • A) - exp (t • (A + B)) =
      ∫ τ in 0..t, exp ((t - τ) • (A + B)) * exp ((τ / 2) • A) * secondOrderKernel A B τ *
        exp (τ • B) * exp ((τ / 2) • A) := by
  let Aₕ : 𝔸 := (1 / 2 : ℝ) • A
  have hhalf : ∀ τ : ℝ, exp ((τ / 2) • A) = exp (τ • Aₕ) := by
    intro τ
    apply congrArg exp
    dsimp [Aₕ]
    rw [← mul_smul]
    congr 1
    ring
  have hR : Continuous (fun τ : ℝ =>
      exp (τ • Aₕ) * secondOrderKernel A B τ * exp (τ • B) * exp (τ • Aₕ)) := by
    unfold secondOrderKernel expSMulConj
    fun_prop
  have hU : ∀ s : ℝ, HasDerivAt (fun r : ℝ => exp (r • Aₕ) * exp (r • B) * exp (r • Aₕ))
      ((A + B) * (exp (s • Aₕ) * exp (s • B) * exp (s • Aₕ)) +
        exp (s • Aₕ) * secondOrderKernel A B s * exp (s • B) * exp (s • Aₕ)) s := by
    intro s
    have hderiv : HasDerivAt (fun r : ℝ => exp (r • Aₕ) * exp (r • B) * exp (r • Aₕ))
        (((Aₕ * exp (s • Aₕ)) * exp (s • B) + exp (s • Aₕ) * (B * exp (s • B))) * exp (s • Aₕ) +
          (exp (s • Aₕ) * exp (s • B)) * (Aₕ * exp (s • Aₕ))) s :=
      (hasDerivAt_exp_smul_const' Aₕ s).mul (hasDerivAt_exp_smul_const' B s) |>.mul
        (hasDerivAt_exp_smul_const' Aₕ s)
    have hcA : Commute (exp (s • Aₕ)) Aₕ :=
      ((Commute.refl Aₕ).smul_right s).exp_right.symm
    have hBneg : exp ((-s) • B) * exp (s • B) = 1 := by
      simpa [neg_smul] using (exp_neg_mul_self (s • B) : exp (-(s • B)) * exp (s • B) = 1)
    have hApos : exp (s • Aₕ) * exp ((-s) • Aₕ) = 1 := by
      simpa [neg_smul] using (exp_mul_neg_self (s • Aₕ) : exp (s • Aₕ) * exp (-(s • Aₕ)) = 1)
    have hT₂ : exp (s • Aₕ) * secondOrderKernel A B s * exp (s • B) * exp (s • Aₕ) =
        exp (s • Aₕ) * exp (s • B) * exp (s • Aₕ) * Aₕ
          - Aₕ * exp (s • Aₕ) * exp (s • B) * exp (s • Aₕ)
          - B * exp (s • Aₕ) * exp (s • B) * exp (s • Aₕ)
          + exp (s • Aₕ) * B * exp (s • B) * exp (s • Aₕ) := by
      dsimp [secondOrderKernel, expSMulConj]
      have hAₕ : (1 / 2 : ℝ) • A = Aₕ := rfl
      have hpos : (s / 2) • A = s • Aₕ := by
        dsimp [Aₕ]
        rw [← mul_smul]
        congr 1
        ring
      have hneg : (-(s / 2)) • A = (-s) • Aₕ := by
        dsimp [Aₕ]
        rw [← mul_smul]
        congr 1
        ring
      rw [neg_neg, hAₕ, hpos, hneg]
      calc
        exp (s • Aₕ) * (exp (s • B) * Aₕ * exp ((-s) • B) - Aₕ -
            exp ((-s) • Aₕ) * B * exp (s • Aₕ) + B) * exp (s • B) * exp (s • Aₕ)
            = exp (s • Aₕ) * exp (s • B) * Aₕ * (exp ((-s) • B) * exp (s • B)) * exp (s • Aₕ)
              - exp (s • Aₕ) * Aₕ * exp (s • B) * exp (s • Aₕ)
              - (exp (s • Aₕ) * exp ((-s) • Aₕ)) * B * exp (s • Aₕ) * exp (s • B) * exp (s • Aₕ)
              + exp (s • Aₕ) * B * exp (s • B) * exp (s • Aₕ) := by noncomm_ring
        _ = exp (s • Aₕ) * exp (s • B) * exp (s • Aₕ) * Aₕ
              - Aₕ * exp (s • Aₕ) * exp (s • B) * exp (s • Aₕ)
              - B * exp (s • Aₕ) * exp (s • B) * exp (s • Aₕ)
              + exp (s • Aₕ) * B * exp (s • B) * exp (s • Aₕ) := by
            rw [hBneg, hApos]
            noncomm_ring [hcA.eq]
    have hkey : ((Aₕ * exp (s • Aₕ)) * exp (s • B) + exp (s • Aₕ) * (B * exp (s • B))) *
          exp (s • Aₕ) + (exp (s • Aₕ) * exp (s • B)) * (Aₕ * exp (s • Aₕ)) =
        (A + B) * (exp (s • Aₕ) * exp (s • B) * exp (s • Aₕ)) +
          exp (s • Aₕ) * secondOrderKernel A B s * exp (s • B) * exp (s • Aₕ) := by
      rw [hT₂]
      have hAeq : A = (2 : ℝ) • Aₕ := by
        apply Eq.symm
        rw [show Aₕ = (1 / 2 : ℝ) • A by rfl, smul_smul]
        norm_num
      noncomm_ring [hcA.eq, hAeq]
      rw [two_smul]
      abel
    simpa [hkey] using hderiv
  have hU0 : exp ((0 : ℝ) • Aₕ) * exp ((0 : ℝ) • B) * exp ((0 : ℝ) • Aₕ) = 1 := by simp
  rw [sub_eq_iff_eq_add']
  simpa only [hhalf, mul_one, mul_assoc] using exp_duhamel (A + B) hR hU hU0 t

/-! ### Taylor expansion of the second-order kernel -/

/-- The linear term of the first conjugation: `⁅B, (1/2)•A⁆ * τ = (τ/2) • ⁅B, A⁆`. -/
private lemma lie_smul_half_mul_coe {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    (A B : 𝔸) (τ : ℝ) :
    ⁅B, (1 / 2 : ℝ) • A⁆ * (τ : 𝔸) = (τ / 2) • ⁅B, A⁆ := by
  rw [lie_smul, smul_mul_cast (1 / 2 : ℝ) τ ⁅B, A⁆]
  congr 1
  ring

/-- The linear term of the second conjugation: `⁅A, B⁆ * (-(τ/2)) = (τ/2) • ⁅B, A⁆`. -/
private lemma lie_mul_neg_half_coe {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    (A B : 𝔸) (τ : ℝ) :
    ⁅A, B⁆ * ((-(τ / 2) : ℝ) : 𝔸) = (τ / 2) • ⁅B, A⁆ := by
  calc
    ⁅A, B⁆ * ((-(τ / 2) : ℝ) : 𝔸) = (-(τ / 2)) • ⁅A, B⁆ :=
      (smul_eq_mul_right (-(τ / 2)) ⁅A, B⁆).symm
    _ = (-(τ / 2)) • (-⁅B, A⁆) := by
        rw [(lie_skew A B).symm]
    _ = (τ / 2) • ⁅B, A⁆ := by
        rw [smul_neg, neg_smul, neg_neg]

/-- The second-order kernel is the difference of two `p = 2` Taylor remainders
(prefactor.tex:63–68, anti-Hermitian-generator form). -/
lemma secondOrderKernel_eq_remainder {𝔸 : Type*} [NormedRing 𝔸]
    [NormedAlgebra ℚ 𝔸] [CompleteSpace 𝔸] (A B : 𝔸) (τ : ℝ) :
    secondOrderKernel A B τ =
      (∫ s in 0..τ, expSMulConj B ((1 / 2 : ℝ) • adPow B 2 A) (τ - s) * (s : 𝔸))
      - (∫ s in 0..-(τ / 2), expSMulConj A (adPow A 2 B) ((-(τ / 2)) - s) * (s : 𝔸)) := by
  dsimp [secondOrderKernel]
  rw [expSMulConj_taylor_two B ((1 / 2 : ℝ) • A) τ, expSMulConj_taylor_two A B (-(τ / 2)),
    lie_smul_half_mul_coe A B τ, lie_mul_neg_half_coe A B τ, (adPow B 2).map_smul (1 / 2 : ℝ) A]
  noncomm_ring

/-! ### Norm bound of the second-order kernel -/

/-- Norm bound for a single-layer `p = 2` Taylor remainder under an anti-Hermitian generator:
`‖∫₀^τ expSMulConj A Y (τ-s) * s‖ ≤ ‖Y‖ · |τ|²/2`. -/
lemma norm_expSMulConj_taylor_remainder_le_of_skew {𝔸 : Type*} [NormedRing 𝔸]
    [NormedAlgebra ℚ 𝔸] [CompleteSpace 𝔸] [StarRing 𝔸] [CStarRing 𝔸]
    [StarModule ℝ 𝔸] (A Y : 𝔸) (hA : star A = -A) (τ : ℝ) :
    ‖∫ s in 0..τ, expSMulConj A Y (τ - s) * (s : 𝔸)‖ ≤ ‖Y‖ * (|τ| ^ 2 / 2) := by
  simpa [mul_div_assoc] using
    norm_integral_taylor_remainder_le (expSMulConj A Y) (p := 2) (by decide) (τ := τ)
      (norm_nonneg Y) (fun u _ => (norm_expSMulConj_eq_of_skewAdjoint A Y hA u).le)

/-- The second-order kernel bound (prefactor.tex:82–85, anti-Hermitian-generator form):
`‖𝒯₂(τ)‖ ≤ (τ²/4) ‖adPow B 2 A‖ + (τ²/8) ‖adPow A 2 B‖`. -/
lemma norm_secondOrderKernel_le {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℚ 𝔸]
    [CompleteSpace 𝔸] [StarRing 𝔸] [CStarRing 𝔸]
    [StarModule ℝ 𝔸] (A B : 𝔸) (hA : star A = -A) (hB : star B = -B) (τ : ℝ) :
    ‖secondOrderKernel A B τ‖ ≤ (τ ^ 2 / 4) * ‖adPow B 2 A‖ + (τ ^ 2 / 8) * ‖adPow A 2 B‖ := by
  rw [secondOrderKernel_eq_remainder A B τ]
  calc
    ‖(∫ s in 0..τ, expSMulConj B ((1 / 2 : ℝ) • adPow B 2 A) (τ - s) * (s : 𝔸))
      - (∫ s in 0..-(τ / 2), expSMulConj A (adPow A 2 B) ((-(τ / 2)) - s) * (s : 𝔸))‖
        ≤ ‖∫ s in 0..τ, expSMulConj B ((1 / 2 : ℝ) • adPow B 2 A) (τ - s) * (s : 𝔸)‖
          + ‖∫ s in 0..-(τ / 2), expSMulConj A (adPow A 2 B) ((-(τ / 2)) - s) * (s : 𝔸)‖ :=
            norm_sub_le _ _
    _ ≤ ‖(1 / 2 : ℝ) • adPow B 2 A‖ * (|τ| ^ 2 / 2) + ‖adPow A 2 B‖ * (|-(τ / 2)| ^ 2 / 2) :=
            add_le_add
              (norm_expSMulConj_taylor_remainder_le_of_skew B ((1 / 2 : ℝ) • adPow B 2 A) hB τ)
              (norm_expSMulConj_taylor_remainder_le_of_skew A (adPow A 2 B) hA (-(τ / 2)))
    _ = (τ ^ 2 / 4) * ‖adPow B 2 A‖ + (τ ^ 2 / 8) * ‖adPow A 2 B‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ (1 / 2 : ℝ) by norm_num)]
        have hneg : |-(τ / 2)| ^ 2 = τ ^ 2 / 4 := by
          rw [abs_neg, abs_div, abs_of_nonneg (show 0 ≤ (2 : ℝ) by norm_num), div_pow, sq_abs]
          norm_num
        rw [hneg, sq_abs]
        ring

/-! ### Second-order two-summand bound -/

/-- The two-summand second-order Suzuki bound (prefactor.tex:82–85, anti-Hermitian-generator
form): `‖e^{(t/2)A} e^{tB} e^{(t/2)A} - e^{t(A+B)}‖ ≤ (t³/12)‖⁅B,⁅B,A⁆⁆‖ + (t³/24)‖⁅A,⁅A,B⁆⁆‖`. -/
theorem secondOrder_twoTerm {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    [CompleteSpace 𝔸] [StarRing 𝔸] [CStarRing 𝔸] [StarModule ℝ 𝔸]
    (A B : 𝔸) (hA : star A = -A) (hB : star B = -B) :
    ∀ t : ℝ, 0 ≤ t →
      ‖exp ((t / 2) • A) * exp (t • B) * exp ((t / 2) • A) - exp (t • (A + B))‖ ≤
        (t ^ 3 / 12) * ‖adPow B 2 A‖ + (t ^ 3 / 24) * ‖adPow A 2 B‖ := by
  cases ‹NormedAlgebra ℝ 𝔸› using NormedAlgebra.real_induction
  have hAB : star (A + B) = -(A + B) := (skewAdjoint 𝔸).add_mem hA hB
  intro t ht
  have hpoint : ∀ τ ∈ Set.Ioc (0 : ℝ) t,
      ‖exp ((t - τ) • (A + B)) * exp ((τ / 2) • A) * secondOrderKernel A B τ *
          exp (τ • B) * exp ((τ / 2) • A)‖
        ≤ (τ ^ 2 / 4) * ‖adPow B 2 A‖ + (τ ^ 2 / 8) * ‖adPow A 2 B‖ := by
    intro τ _
    have hunitAB := exp_smul_mem_unitary_of_skewAdjoint hAB (t - τ)
    have hunitA := exp_smul_mem_unitary_of_skewAdjoint hA (τ / 2)
    have hunitB := exp_smul_mem_unitary_of_skewAdjoint hB τ
    rw [CStarRing.norm_mul_mem_unitary _ hunitA, CStarRing.norm_mul_mem_unitary _ hunitB,
      CStarRing.norm_mem_unitary_mul _ (mul_mem hunitAB hunitA)]
    exact norm_secondOrderKernel_le A B hA hB τ
  have hcont_g : Continuous
      (fun τ : ℝ => (τ ^ 2 / 4) * ‖adPow B 2 A‖ + (τ ^ 2 / 8) * ‖adPow A 2 B‖) := by
    fun_prop
  calc
    ‖exp ((t / 2) • A) * exp (t • B) * exp ((t / 2) • A) - exp (t • (A + B))‖
        = ‖∫ τ in 0..t, exp ((t - τ) • (A + B)) * exp ((τ / 2) • A) * secondOrderKernel A B τ *
            exp (τ • B) * exp ((τ / 2) • A)‖ := by
            rw [secondOrder_sub_eq_integral A B t]
    _ ≤ ∫ τ in 0..t, (τ ^ 2 / 4) * ‖adPow B 2 A‖ + (τ ^ 2 / 8) * ‖adPow A 2 B‖ := by
        exact intervalIntegral.norm_integral_le_of_norm_le ht
          (by filter_upwards with τ hτ; exact hpoint τ hτ)
          (hcont_g.intervalIntegrable (μ := MeasureTheory.volume) 0 t)
    _ = (t ^ 3 / 12) * ‖adPow B 2 A‖ + (t ^ 3 / 24) * ‖adPow A 2 B‖ := by
        have hf : IntervalIntegrable (fun τ : ℝ => τ ^ 2 / 4 * ‖adPow B 2 A‖)
            MeasureTheory.volume 0 t :=
          (by fun_prop : Continuous (fun τ : ℝ => τ ^ 2 / 4 * ‖adPow B 2 A‖)).intervalIntegrable
            0 t
        have hg : IntervalIntegrable (fun τ : ℝ => τ ^ 2 / 8 * ‖adPow A 2 B‖)
            MeasureTheory.volume 0 t :=
          (by fun_prop : Continuous (fun τ : ℝ => τ ^ 2 / 8 * ‖adPow A 2 B‖)).intervalIntegrable
            0 t
        rw [intervalIntegral.integral_add hf hg]
        simp only [intervalIntegral.integral_mul_const, intervalIntegral.integral_div, integral_pow]
        norm_num
        ring

end TrotterError
end
