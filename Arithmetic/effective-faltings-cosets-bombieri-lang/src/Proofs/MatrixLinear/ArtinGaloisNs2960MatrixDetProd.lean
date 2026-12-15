module
public import Proofs.ArtinGalois.ArtinGaloisNs2960GaloisCardStruct

@[expose] public section

noncomputable section
namespace Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960
open Arithmetic2.WittSubspaceWeightNs10.Core

theorem matrix_det_prod_eq_lem_6 {L : Type} [Field L] {s : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (u : Fin s → ι → Fin s → L) :
    (Matrix.of fun a => ∑ k, u a k).det = ∑ κ : Fin s → ι, (Matrix.of fun a => u a (κ a)).det :=
  (Matrix.detRowAlternating : (Fin s → L) [⋀^Fin s]→ₗ[L] L).toMultilinearMap.map_sum fun a k => u a k

theorem matrix_linear_eq_lem_10166 : MatrixDetValStruct := by
  intro L _ _ w s ι _ u diff_det_eq_of_matrix_lem_6
  classical
  have hsum := matrix_det_prod_eq_lem_6 u
  obtain ⟨h_ne_zero_hyp_520, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by rw [← hsum]; exact diff_det_eq_of_matrix_lem_6)
  obtain ⟨κ, -, hκ⟩ := Finset.exists_max_image Finset.univ
    (fun κ : Fin s → ι => w.valuation L (Matrix.of fun a => u a (κ a)).det) ⟨h_ne_zero_hyp_520, Finset.mem_univ _⟩
  have hle : w.valuation L (Matrix.of fun a => ∑ k, u a k).det ≤
      w.valuation L (Matrix.of fun a => u a (κ a)).det := by
    rw [hsum]
    exact (w.valuation L).map_sum_le fun κ' _ => hκ κ' (Finset.mem_univ _)
  refine ⟨κ, fun h0 => diff_det_eq_of_matrix_lem_6 ?_, hle⟩
  rw [h0, map_zero] at hle
  exact (Valuation.zero_iff _).1 (le_antisymm hle zero_le)

end Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960
