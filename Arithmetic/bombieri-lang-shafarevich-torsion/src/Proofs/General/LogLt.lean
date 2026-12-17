module
public import Proofs.Weierstrass.WeierstrassNumberFieldFinrank2

namespace AuxNs3019

open aux_sym_4157 Real

private lemma aux_lt_lem_23 {δ : ℝ} (hδ : 0 < δ) : 0 < δ / (36 + 5 * δ) := by
  positivity

private lemma aux_lem_22634 {δ : ℝ} (hδ : 0 < δ) : δ / (36 + 5 * δ) < 1 / 5 := by
  rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
  linarith

private lemma aux_le_lem_10144 {δ M Z c : ℝ} (hδ : 0 < δ)
    (h : (1 - 5 * (δ / (36 + 5 * δ))) / 6 * M ≤ (1 + δ / (36 + 5 * δ)) * Z + c) :
    M ≤ (6 + δ) * Z + (36 + 5 * δ) / 6 * c := by
  have ht : 0 < 36 + 5 * δ := by positivity
  have hl : (1 - 5 * (δ / (36 + 5 * δ))) / 6 * M = 6 * M / (36 + 5 * δ) := by
    field_simp
    ring
  have hr : (1 + δ / (36 + 5 * δ)) * Z = (36 + 6 * δ) * Z / (36 + 5 * δ) := by
    field_simp
    ring
  rw [hl, hr, div_le_iff₀ ht] at h
  · rw [add_mul, div_mul_cancel₀ _ ht.ne'] at h
    nlinarith

public theorem aux_lem_23531 : auxDef_1374 := by
  intro h
  constructor
  · intro δ hδ d
    obtain ⟨C, hC⟩ := h _ (aux_lt_lem_23 hδ) (aux_lem_22634 hδ) d
    refine ⟨(6 + δ) * 8 + (36 + 5 * δ) / 6 * C, fun F _ _ hF W hW => ?_⟩
    have hb := aux_le_lem_10144 hδ (hC F hF W hW)
    have hm := le_max_left (logMinDisc_2 W) (ht (aux_sym_4971 W) - log 1728)
    linarith
  · intro δ hδ d
    obtain ⟨C, hC⟩ := h _ (aux_lt_lem_23 hδ) (aux_lem_22634 hδ) d
    refine ⟨(6 + δ) * 8 + (36 + 5 * δ) / 6 * C + log 1728, fun F _ _ hF W hW => ?_⟩
    have hb := aux_le_lem_10144 hδ (hC F hF W hW)
    have hm := le_max_right (logMinDisc_2 W) (ht (aux_sym_4971 W) - log 1728)
    linarith

end AuxNs3019
