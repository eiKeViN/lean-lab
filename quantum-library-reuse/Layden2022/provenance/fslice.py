#!/usr/bin/env python3
"""Extract the finite two-term FQFP dependencies. No declaration stubs.

Uses FQFP at 9261b7066fcbab7132fb50ab1afe7b8da51c67c4. Run next to fqfp/
or specify its path as the first argument. The generated file is FSlice.lean.
The one adapted proof is exp_duhamel, by the fundamental theorem of calculus.
No TauCeti-only declaration is required after replacing that proof.
"""
import sys
from pathlib import Path
root = Path(sys.argv[1] if len(sys.argv)>1 else 'fqfp') / 'FQFP'
A = 'Analysis/Normed/Algebra/'
parts = ['''/-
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
''']
def extract(file, *ranges):
    lines = (root/(file+'.lean')).read_text().splitlines()
    parts.append('-- FQFP/' + file + '.lean ' + ', '.join(str(i)+'–'+str(j) for i,j in ranges))
    for a,b in ranges:
        parts.append('\n'.join(lines[a-1:b]))
extract(A+'RealScalar',(32,46))
extract('Analysis/CStarAlgebra/UnitaryError',(20,55))
extract('Algebra/Algebra/ScalarIdentities',(27,48))
extract(A+'Exponential',(34,55))
parts.append('''namespace TrotterError
open NormedSpace MeasureTheory Finset LieAlgebra
open scoped BigOperators ContDiff algebraMap Topology Interval RealScalar
attribute [local instance] LieRing.ofAssociativeRing''')
extract('Algebra/Lie/IteratedCommutator',(39,44))
extract('Analysis/Calculus/Taylor',(134,153))
extract('Analysis/SpecialFunctions/Integrals/Monomial',(36,41))
extract('Analysis/SpecialFunctions/Integrals/IteratedBounds',(121,162),(200,221))
extract(A+'ExponentialCalculus',(71,78),(82,108))
extract(A+'ExponentialConjugation',(51,122),(133,161),(190,198))
parts.append('''section
variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]

-- The statement is from Analysis/ODE/TimeOrderedExp.lean 380–382.
-- Direct FTC replaces timeOrderedExp_duhamel to avoid the Dyson-series dependencies.''')
extract('Analysis/ODE/TimeOrderedExp',(380,382))
parts.append('''  letI : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℝ 𝔸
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
end''')
extract(A+'ProductFormula/Prefactor',(46,133),(204,413))
parts.append('end TrotterError\nend')
Path('FSlice.lean').write_text('\n\n'.join(parts)+'\n')
