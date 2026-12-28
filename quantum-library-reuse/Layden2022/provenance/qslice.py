"""Extract the exact dependency chain of the Layden Qatlib proof from 98d8f86."""
from pathlib import Path
import sys
q = Path(sys.argv[1] if len(sys.argv)>1 else 'qatlib')/'Qatlib'
qubit='Foundations/Information/States/PureStateMath/Qubit.lean'
mixed='Foundations/Information/States/PureStateMath/MixedState.lean'
error='Foundations/Operator/Norms/OperatorErrors/OperatorError.lean'
framework='Concepts/Dynamics/Products/TrotterFormula/LieStrang/'
comm=framework+'CommutatorProductFormula.lean'
consumer=framework+'ProductFormulaConsumers.lean'
def read(f):
    return (q/f).read_text().splitlines(keepends=True)
def part(f,lo,hi):
    block=''.join(read(f)[lo-1:hi])
    assert block.count('/-') == block.count('-/'), (f,lo,hi,block[:100],block[-120:])
    return f'\n-- Qatlib/{f} L{lo}–{hi}\n'+block+'\n'
def between(f,begin,end):
    lines=read(f)
    lo=next(i for i,l in enumerate(lines) if l.startswith(begin))
    hi=next(i for i,l in enumerate(lines[lo+1:],lo+1) if l.startswith(end))
    return part(f,lo+1,hi)
s=''.join(read(qubit)[:7])+"""
-- Source snapshot 98d8f86bce8b759e9e52c4977b960bd1d5bbf19a
-- Selected unchanged Qatlib declarations. Imports and section boundaries consolidated.
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.ZPow
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.NoncommRing
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

"""
s+=part(qubit,43,48)+part(qubit,592,631)
s+=part(mixed,48,48)+'end Qatlib.Foundations.PureStateMath\n'
s+=part(error,37,126)+part(error,138,148)+'end Qatlib.Foundations.OperatorErrors.OperatorError\n'
s+=between(comm,'set_option backward.', '/-- The labelled finite-family')
s+=between(comm,'/-- The real-parameter matrix exponential', '/-- Interpreting a word')
s+=between(comm,'/-- The distance between the', '/-- The segmented family operator')
s+=between(consumer,'/-- If the nested-commutator budget', '/-- The complex algebra homomorphism tensoring')
s+='end Qatlib.Concepts.TrotterFormula.LieStrang\n'
assert 'sorry' not in s and 'axiom ' not in s
Path('QSlice.lean').write_text(s)
print(len(s.splitlines()),'lines')
