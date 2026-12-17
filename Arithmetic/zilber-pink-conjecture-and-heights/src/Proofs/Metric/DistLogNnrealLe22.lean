module
public import Proofs.Metric.DistLogNnrealLe23
import Proofs.Metric.DistLogNnrealEq6

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open scoped NNReal BigOperators
namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_10020

variable (w : AuxNs1686)

theorem log_le_of_dist_lem {aux_sym_10926 aux_sym_2552 aux_sym_2443 pB Φ yh : w.A.M.F} {R₁ aux_sym_4949 aux_sym_5487 B₁ δ E E' aux_sym_3568 aux_sym_9017 : ℝ}
    (ν : aux_sym_279.AuxNs3 w.A) (hA : IsRat w.d aux_sym_10926 R₁ aux_sym_4949) (hB : IsRat w.d aux_sym_2552 R₁ aux_sym_5487) (hR : 1 ≤ R₁)
    (h_step_43301 : w.d.aux_sym_7532 ν aux_sym_10926 ≤ aux_sym_3568) (h_step_6070 : w.d.aux_sym_7532 ν aux_sym_2552 ≤ aux_sym_9017) (h_step_8017 : dist aux_sym_10926 aux_sym_2443 ≤ E) (h_step_33835 : dist aux_sym_2552 pB ≤ E)
    (h_step_6692 : Φ.aux_sym_181 = 0) (hΦ : w.aux_sym_49 Φ R₁ B₁ δ) (hd : dist ((aux_sym_2443 ⊞₂ Φ) ⊞₂ (pB ⊞₂ Φ)) yh ≤ E')
    (hy0 : yh.aux_sym_181 = 0) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    0 ≤ aux_sym_3568 + aux_sym_9017 + 2 * B₁ - 2 * aux_sym_2836 ν Φ + aux_sym_2836 ν yh + 10 ^ 6 * R₁ * Real.log (100 * R₁ / δ) +
      (2 * E + E' + 60 * δ) * distSumDef ν := by
  have ht := aux_le_lem_9430 ν
  obtain ⟨v₁, hv₁, h_step_26599, h_step_39337⟩ := dist_log_le_lem_46 w hA h_step_6692 hΦ hδ hδ1 hR hR rfl rfl
  obtain ⟨v₂, hv₂, h_step_19801, h_step_700⟩ := dist_log_le_lem_46 w hB h_step_6692 hΦ hδ hδ1 hR hR rfl rfl
  have h_step_38791 : w.aux_sym_49 v₂ (2 * (R₁ + R₁ + 4)) (w.d.D v₂) 0 :=
    ⟨v₂, ⟨hv₂.fin, hv₂.mean, hv₂.range, le_rfl⟩, (dist_self v₂).le⟩
  have hS₁ : (1 : ℝ) ≤ 2 * (R₁ + R₁ + 4) := by linarith
  obtain ⟨v₃, aux_sym_8314, h_step_10410, h_step_35686⟩ := dist_log_le_lem_46 w hv₁ hv₂.mean h_step_38791 hδ hδ1 hS₁ hS₁ rfl rfl
  have h₁ := h_step_39337 ν
  have h₂ := h_step_700 ν
  have h₃ := h_step_35686 ν
  rw [aux_eq_lem_11219 w.d ν v₃] at h₃
  rw [aux_eq_lem_11219 w.d ν v₂] at h₂
  have h_step_2732 : 0 ≤ w.d.D v₃ := w.d.aux_sym_3481 aux_sym_8314.fin
  have hd₁ : dist v₁ (aux_sym_2443 ⊞₂ Φ) ≤ δ + 8 * δ + E := by
    have := aux_sym_10020.dist_lem_19 aux_sym_10926 Φ aux_sym_2443 Φ
    rw [dist_self, add_zero] at this
    linarith [dist_triangle v₁ (aux_sym_10926 ⊞₂ Φ) (aux_sym_2443 ⊞₂ Φ)]
  have hd₂ : dist v₂ (pB ⊞₂ Φ) ≤ δ + 8 * δ + E := by
    have := aux_sym_10020.dist_lem_19 aux_sym_2552 Φ pB Φ
    rw [dist_self, add_zero] at this
    linarith [dist_triangle v₂ (aux_sym_2552 ⊞₂ Φ) (pB ⊞₂ Φ)]
  have hd₃ : dist v₃ yh ≤ 2 * E + E' + 26 * δ := by
    have h12 := aux_sym_10020.dist_lem_19 v₁ v₂ (aux_sym_2443 ⊞₂ Φ) (pB ⊞₂ Φ)
    linarith [dist_triangle v₃ (v₁ ⊞₂ v₂) ((aux_sym_2443 ⊞₂ Φ) ⊞₂ (pB ⊞₂ Φ)),
      dist_triangle v₃ ((aux_sym_2443 ⊞₂ Φ) ⊞₂ (pB ⊞₂ Φ)) yh]
  have hb : aux_sym_2836 ν v₃ ≤ aux_sym_2836 ν yh + dist v₃ yh * distSumDef ν := by
    have := dist_le_lem_314 ν v₃ yh
    linarith [le_abs_self (aux_sym_2836 ν v₃ - aux_sym_2836 ν yh)]
  have hb' : dist v₃ yh * distSumDef ν ≤ (2 * E + E' + 26 * δ) * distSumDef ν :=
    mul_le_mul_of_nonneg_right hd₃ ht
  set aux_sym_5128 := Real.log (100 * R₁ / δ) with h_step_48459
  have hR₀ : 0 ≤ R₁ := by linarith
  have h_step_7159 : ∀ S : ℝ, 1 ≤ S → S ≤ 28 * R₁ → 2 * S / δ ≤ 100 * R₁ / δ →
      2000 * S * Real.log (2 * S / δ) ≤ 2000 * (28 * R₁) * aux_sym_5128 := by
    intro S hS1 hS h_step_42263
    have hpos : 0 < 2 * S / δ := by positivity
    have h_step_46413 : 0 ≤ Real.log (2 * S / δ) := Real.log_nonneg (by
      rw [le_div_iff₀ hδ]; linarith)
    have aux_sym_5417 : Real.log (2 * S / δ) ≤ aux_sym_5128 := Real.log_le_log hpos h_step_42263
    have := mul_le_mul hS aux_sym_5417 h_step_46413 (by linarith)
    nlinarith
  have hK₁ := h_step_7159 (R₁ + R₁ + 4) (by linarith) (by linarith)
    (div_le_div_of_nonneg_right (by linarith) hδ.le)
  have h_step_33277 : (2 * (R₁ + R₁ + 4) + 2 * (R₁ + R₁ + 4) + 4 : ℝ) ≤ 28 * R₁ := by linarith
  have hK₃ := h_step_7159 (2 * (R₁ + R₁ + 4) + 2 * (R₁ + R₁ + 4) + 4) (by linarith) h_step_33277
    (div_le_div_of_nonneg_right (by linarith) hδ.le)
  have h_step_425 : 0 ≤ aux_sym_5128 := Real.log_nonneg (by rw [le_div_iff₀ hδ]; nlinarith)
  have h_step_18731 : 0 ≤ R₁ * aux_sym_5128 := mul_nonneg hR₀ h_step_425
  have h_step_29547 : 0 ≤ δ * distSumDef ν := mul_nonneg hδ.le ht
  nlinarith [h₁, h₂, h₃, h_step_2732, hb, hb', hK₁, hK₃, h_step_18731, h_step_29547]

end aux_sym_9833
