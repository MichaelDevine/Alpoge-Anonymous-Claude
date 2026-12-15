import Proofs.ArtinGalois.Data2ArtinGaloisNe
import Proofs.MatrixLinear.CoreArithmeticNs3662ArtinGaloisEq

noncomputable section

namespace Arithmetic2.Parshin.Data2

open Module CoreArithmeticNs3662 IntermediateField LinearRecurrenceNs8 CoreArithmeticNs48 Filter DynamicalSetting Val
open scoped Classical NNReal

theorem tensor_liouville_eq_lem_676 (cl : LinearRecurrenceNs64) (or : WittSubspaceNs1140) {k K : Type} [Field k] [Field K] [Algebra k K] [MatrixLinearNs232 k K]
    {X : Frame k K} {s : ℕ} {b : Fin s → k} (hb : MatrixLinearNs118 X b) (L : ℕ) : (measurableDef_6 X b L).Finite := by
  obtain ⟨-, -, -, h, -⟩ := or k K X s b hb
  refine (Set.finite_iUnion fun t : Fin s × Fin s × Fin (L + 1) => h (b t.1 + (t.2.2 : ℕ) * (b t.2.1 - b t.1))).subset ?_
  rintro y ⟨h1, -, i, j, l, hl, h2⟩
  exact Set.mem_iUnion.mpr ⟨(i, j, ⟨l, by omega⟩), h2 ▸ cl.val_fld_4816 k K y _ h1⟩

theorem artin_galois_eq_lem_3558 : IsArtinGaloisEqPred1294 := by
  intro cl or k K _ _ _ _ X s b hb L
  obtain ⟨M, Q, -, hQ⟩ := (tensor_liouville_eq_lem_676 cl or hb L).fin_param
  exact ⟨M, Q, hQ⟩

end Arithmetic2.Parshin.Data2
