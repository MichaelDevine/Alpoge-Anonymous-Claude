module
public import Proofs.NumberField.NumberFieldPlaceFinrank13

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs105.aux_sym_5681.AuxNs278
open aux_sym_5167.V.aux_sym_309 NumberField Module aux_sym_4157
open aux_sym_5167.aux_sym_349 (aux_sym_2211 aux_sym_7133)

namespace AuxNs5732

theorem sum_le_lem_378 {F ζ : Type} [Field F] [NumberField F] [Fintype ζ] (z : ζ → F) (H : ℝ)
    (hz : ∀ i, ht (z i) ≤ H) : ∑ i, ht (z i) ≤ (Fintype.card ζ : ℝ) * H := by
  calc ∑ i, ht (z i) ≤ ∑ _i : ζ, H := Finset.sum_le_sum fun i _ => hz i
    _ = (Fintype.card ζ : ℝ) * H := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end AuxNs5732

theorem aux_lem_32840 : AuxNs5732 := by
  intro aux_sym_4647 ideal d ζ _
  refine ⟨(d : ℝ) ^ 2 * Fintype.card ζ, ?_⟩
  intro F _ _ hd z H _ hz t h_step_44274
  obtain ⟨I, hI, hden, hnorm, -⟩ := ideal F ζ z
  have hle : Real.log (Ideal.absNorm I) ≤ ∑ w : InfinitePlace F, w.mult * t w := by
    calc Real.log (Ideal.absNorm I) ≤ (finrank ℚ F : ℝ) ^ 2 * ∑ i, ht (z i) := hnorm
      _ ≤ (finrank ℚ F : ℝ) ^ 2 * ((Fintype.card ζ : ℝ) * H) :=
        mul_le_mul_of_nonneg_left (AuxNs5732.sum_le_lem_378 z H hz) (by positivity)
      _ = (d : ℝ) ^ 2 * Fintype.card ζ * H := by rw [hd]; ring
      _ ≤ _ := h_step_44274
  obtain ⟨u, hu, hu0, hsize⟩ := aux_sym_4647 F I hI t hle
  refine ⟨u, hu0, hden u hu, fun v => ?_⟩
  have h := hsize v
  rwa [hd] at h

end aux_sym_5167.AuxNs105.aux_sym_5681.AuxNs278
