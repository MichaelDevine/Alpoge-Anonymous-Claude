import Proofs.IntermediateField.IntermediateFieldDerivationFinrankNe
import Proofs.Submodule.SubmoduleLocalRingAlgHomEqZero2

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxStruct29

open Module AuxNs6291 IntermediateField aux_sym_170 AuxNs96 Filter AuxNs5946 Val
open scoped Classical NNReal

theorem aux_lem_23006 (cl : AuxNs2638) (or : AuxNs6470) {k K : Type} [Field k] [Field K] [Algebra k K] [AuxNs699 k K]
    {X : Frame k K} {s : ℕ} {b : Fin s → k} (hb : AuxNs364 X b) (L : ℕ) : (aux_sym_7090 X b L).Finite := by
  obtain ⟨-, -, -, h, -⟩ := or k K X s b hb
  refine (Set.finite_iUnion fun t : Fin s × Fin s × Fin (L + 1) => h (b t.1 + (t.2.2 : ℕ) * (b t.2.1 - b t.1))).subset ?_
  rintro y ⟨h1, -, i, j, l, hl, h2⟩
  exact Set.mem_iUnion.mpr ⟨(i, j, ⟨l, by omega⟩), h2 ▸ cl.aux_sym_7926 k K y _ h1⟩

theorem aux_lem_11596 : auxDef_8423 := by
  intro cl or k K _ _ _ _ X s b hb L
  obtain ⟨M, Q, -, hQ⟩ := (aux_lem_23006 cl or hb L).fin_param
  exact ⟨M, Q, hQ⟩

end aux_sym_5167.AuxNs6225.AuxStruct29
