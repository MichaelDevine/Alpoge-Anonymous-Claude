module
public import Proofs.WittSubspace.WittSubspaceNs50WittSubspaceNs184

@[expose] public section

noncomputable section
namespace Arithmetic2.Variants.WittSubspaceNs612.WittSubspaceNs50
open Arithmetic2.V.WittSubspaceNs60 NumberField Module AbcStatement
open Arithmetic2.WittSubspaceNs70 (logHeightFinrankDef_2 discrLogAbsDef_6)

namespace WittSubspaceNs1004

theorem card_sum_le_lem_154 {F ζ : Type} [Field F] [NumberField F] [Fintype ζ] (z : ζ → F) (H : ℝ)
    (hz : ∀ i, ht (z i) ≤ H) : ∑ i, ht (z i) ≤ (Fintype.card ζ : ℝ) * H := by
  calc ∑ i, ht (z i) ≤ ∑ _i : ζ, H := Finset.sum_le_sum fun i _ => hz i
    _ = (Fintype.card ζ : ℝ) * H := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end WittSubspaceNs1004

theorem card_eq_lem_660 : WittSubspaceNs1004 := by
  intro finrank_lt_lem_48 ideal d ζ _
  refine ⟨(d : ℝ) ^ 2 * Fintype.card ζ, ?_⟩
  intro F _ _ hd z H _ hz t h_sum_hyp_276
  obtain ⟨I, hI, hden, hnorm, -⟩ := ideal F ζ z
  have hle : Real.log (Ideal.absNorm I) ≤ ∑ w : InfinitePlace F, w.mult * t w := by
    calc Real.log (Ideal.absNorm I) ≤ (finrank ℚ F : ℝ) ^ 2 * ∑ i, ht (z i) := hnorm
      _ ≤ (finrank ℚ F : ℝ) ^ 2 * ((Fintype.card ζ : ℝ) * H) :=
        mul_le_mul_of_nonneg_left (WittSubspaceNs1004.card_sum_le_lem_154 z H hz) (by positivity)
      _ = (d : ℝ) ^ 2 * Fintype.card ζ * H := by rw [hd]; ring
      _ ≤ _ := h_sum_hyp_276
  obtain ⟨u, hu, hu0, hsize⟩ := finrank_lt_lem_48 F I hI t hle
  refine ⟨u, hu0, hden u hu, fun v => ?_⟩
  have h := hsize v
  rwa [hd] at h

end Arithmetic2.Variants.WittSubspaceNs612.WittSubspaceNs50
