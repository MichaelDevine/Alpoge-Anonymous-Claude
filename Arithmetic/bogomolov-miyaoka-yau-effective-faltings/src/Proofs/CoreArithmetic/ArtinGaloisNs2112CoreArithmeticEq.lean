import Proofs.ArtinGalois.ArtinGaloisNs2112PolynomialRingsMem
import Proofs.ArtinGalois.ArtinGaloisNs2112ArtinGaloisEqPart4

noncomputable section

namespace Arithmetic2.ArtinGaloisNs2112

open Arithmetic2.V.SchemeSetting

theorem core_arithmetic_eq_lem_24532 : IsArtinGaloisEqPred1676 := by
  intro centre matrix_linear_eq_of_submodule_lem_42 val_fld_4340 val_fld_2418 val_fld_6322 baseField
    L K _ _ _ _ X Δ n p m τ f hΔ
  constructor
  · rintro ⟨hp, hr, ht⟩
    refine ⟨hp, hr, fun i O hO => ?_⟩
    obtain ⟨b, q, hq, hsub⟩ := centre L K X O hO
    obtain ⟨z, ι, matrix_det_le_of_cont_lem, h_le_hyp_1552⟩ := ht i b q hq
    exact val_fld_2418 L K X Δ n p m b q z ι _ O hΔ.2.2.1 matrix_det_le_of_cont_lem h_le_hyp_1552 hsub
  · intro hF
    obtain ⟨E, τ₀, f₀, hE, -, h_step_hyp_15398, hτ, hf⟩ := baseField L K X Δ p m τ f hF
    obtain rfl : (fun a => (τ₀ a : K)) = τ := funext hτ
    obtain rfl : (fun i => (f₀ i : K)) = f := funext hf
    obtain ⟨Y, -, hY⟩ := matrix_linear_eq_of_submodule_lem_42 L K X E hΔ.2.1 hE
    refine ⟨hF.1, hF.2.1, fun i b q hq => ?_⟩
    obtain ⟨z, ι, matrix_det_le_of_cont_lem⟩ := hΔ.2.2.2 b q hq
    exact ⟨z, ι, matrix_det_le_of_cont_lem, val_fld_4340 L K X Δ n p m E Y τ₀ (f₀ i) b q z ι hΔ hY h_step_hyp_15398
      (val_fld_6322 L K X Δ p m E Y τ₀ f₀ ⟨τ₀, h_step_hyp_15398⟩ hF i) hq matrix_det_le_of_cont_lem⟩

end Arithmetic2.ArtinGaloisNs2112
