module
public import FQCNative.Exec2
meta import FQCNative.Exec2

/-!
Native evaluation policy for the two coverage decoders.

The logical definitions below remain the original upstream checkers. Their
runtime implementations are the executable ports, whose whole correspondence
is deliberately trusted, not proved. `native_decide` therefore trusts these
registered replacements as well as Lean's compiler and runtime.
-/
@[expose] public section
open QuantumComputation.Specs.PhotochemistrySolution.TopHad.Synth
namespace FQCNative

@[implemented_by checkBatch]
noncomputable def stage1 (b : CellList) (words : BTree Nat) (stream : BitChain) : Bool :=
  evalS1Batch b words stream

@[implemented_by Stage2.checkBatch]
noncomputable def stage2 (b : CellList) (words : BTree Nat) (stream : BitChain) : Bool :=
  evalS2Batch460 b words stream

theorem stage1_sound (b : CellList) (words : BTree Nat) (stream : BitChain)
    (h : stage1 b words stream = true) : Stage1BatchCov b :=
  evalS1Batch_sound b words stream h

theorem stage2_sound (b : CellList) (words : BTree Nat) (stream : BitChain)
    (h : stage2 b words stream = true) : Stage2BatchCov b :=
  evalS2Batch460_sound b words stream h

end FQCNative
