module
public import Proofs.ArtinGalois.GeneratedCotangentSpecialise
public import Mathlib.Computability.Partrec

@[expose] public section

namespace Corollaries.GeneratedCotangent

theorem computable_prop_lem_100 (matrix_eq_zero_lem_168 : Arithmetic2.V.EffectiveForm.IsComputableEqPred2) {G : ℕ → ℕ} (hG : Computable G)
    (i : ℕ) : Computable (Arithmetic2.V.EffectiveForm.jump^[i] G) := by
  induction i with
  | zero => exact hG
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact matrix_eq_zero_lem_168 _ ih

theorem computable_eq_lem_654 {G : ℕ → ℕ} (hG : Computable G) : Computable₂ (Arithmetic2.V.EffectiveForm.wittSubspaceDef_390 G) :=
  hG.comp Primrec.nat_add.to_comp

end Corollaries.GeneratedCotangent
