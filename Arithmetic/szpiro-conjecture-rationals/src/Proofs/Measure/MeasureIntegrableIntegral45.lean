module

public import Proofs.Measure.MeasureIntegralFilterIff
public import Proofs.Measure.MeasurableMeasureIntegrableEq11

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
open aux_sym_10020 AuxNs355

namespace AuxNs3783
variable {L : Type} [aux_sym_7861 L] {y : aux_sym_6440 L} {δ R R' : ℝ}

theorem aux_sym_7862 (hy : AuxNs3783 y δ R) : y.AuxNs381 R :=
  ⟨fun _ ha => top_le_iff.1 (hy.2.1 ▸ y.anti ha), hy.2.2⟩

theorem aux_lem_33218 (h : ∀ a, y.step a = y.step (δ * ⌈a / δ⌉)) (hR : y.AuxNs381 R) : AuxNs3783 y δ R :=
  ⟨h, hR.low _ le_rfl, hR.high⟩

theorem aux_lem_11740 (hy : AuxNs3783 y δ R) (h : R ≤ R') : AuxNs3783 y δ R' :=
  ⟨hy.1, hy.aux_sym_7862.low _ (neg_le_neg h), fun a ha => hy.2.2 a (h.trans_lt ha)⟩

theorem aux_lem_26789 (hδ : 0 < δ) (hy : AuxNs3783 y δ R) : AuxNs3783 y δ (⌊R / δ⌋₊ * δ) := by
  rcases le_or_gt 0 R with hR | hR
  · refine ⟨hy.1, ?_, fun a ha => ?_⟩
    · rw [← hy.2.1, hy.1 (-R), neg_div, Int.ceil_neg, ← Int.natCast_floor_eq_floor (div_nonneg hR hδ.le)]
      simp [mul_comm]
    · rw [hy.1 a]
      refine hy.2.2 _ ?_
      have h₁ : ((⌊R / δ⌋₊ : ℤ) : ℝ) < a / δ := by rwa [lt_div_iff₀ hδ]
      have h₂ : ((⌊R / δ⌋₊ : ℤ) : ℝ) + 1 ≤ ⌈a / δ⌉ := by exact_mod_cast Int.lt_ceil.2 h₁
      have h₃ := Nat.lt_floor_add_one (R / δ)
      rw [gt_iff_lt, ← div_lt_iff₀' hδ]
      exact h₃.trans_le h₂
  · exact hy.aux_lem_11740 (hR.le.trans (by positivity))

theorem aux_lem_204 (hδ : 0 < δ) (hy : AuxNs3783 y δ R) : (range y.step).Finite := by
  refine (((finite_Icc ⌈-R / δ⌉ ⌈R / δ⌉).image fun k : ℤ => y.step (δ * k)).insert ⊥ |>.insert ⊤).subset ?_
  rintro _ ⟨a, rfl⟩
  rcases le_or_gt a (-R) with h₁ | h₁
  · simp [hy.aux_sym_7862.low a h₁]
  rcases le_or_gt a R with h₂ | h₂
  · refine .inr (.inr ⟨⌈a / δ⌉, ⟨Int.ceil_mono ?_, Int.ceil_mono ?_⟩, (hy.1 a).symm⟩) <;> gcongr
  · simp [hy.2.2 a h₂]

theorem aux_decl_211 {L' : Type} [aux_sym_7861 L'] (f : L →o L') (aux_sym_6589) (ht) (hy : AuxNs3783 y δ R) :
    AuxNs3783 (aux_sym_6440.aux_decl_211 f aux_sym_6589 ht y) δ R := by
  refine ⟨fun a => congrArg f (hy.1 a), (congrArg f hy.2.1).trans ht, fun a ha => ?_⟩
  rw [aux_sym_6440.aux_sym_824, hy.2.2 a ha]
  exact aux_sym_7861.aux_eq_lem_8696 (by rw [aux_sym_6589, aux_sym_7861.val_bot])
end AuxNs3783

namespace aux_sym_6440
variable {L : Type} [aux_sym_7861 L] {y : aux_sym_6440 L} {δ R : ℝ}

theorem aux_lem_19094 (hδ : 0 < δ) (hR : y.AuxNs381 R) {θ : ℝ} (hθ : θ ∈ Ico 0 δ) :
    AuxNs3783 ((y.aux_decl_82 δ θ hδ).aux_sym_366 (-θ)) δ (R + 2 * δ) := by
  have step : ∀ a, ((y.aux_decl_82 δ θ hδ).aux_sym_366 (-θ)).step a = y.step (θ + δ * ⌈a / δ⌉) := fun a => by simp
  refine .aux_lem_33218 (fun a => ?_) ⟨fun a ha => ?_, fun a ha => ?_⟩
  · rw [step, step, mul_div_cancel_left₀ _ hδ.ne', Int.ceil_intCast]
  · have := Int.ceil_lt_add_one (a / δ)
    rw [← sub_lt_iff_lt_add, lt_div_iff₀ hδ] at this
    exact (step a).trans (hR.low _ (by linarith [hθ.2]))
  · have := Int.le_ceil (a / δ)
    rw [div_le_iff₀ hδ] at this
    exact (step a).trans (hR.high _ (by linarith [hθ.1]))

theorem integral_le_lem_40 (hy : (range y.step).Finite) (hδ : 0 < δ) (χ : L → ℝ) (h₀ : χ ⊥ = 0) (h₁ : χ ⊤ = 0)
    (hχ : ∀ a, 0 ≤ χ (y.step a)) :
    ∃ θ ∈ Ico 0 δ, ∫ a, χ ((y.aux_decl_82 δ θ hδ).step a) ≤ ∫ a, χ (y.step a) := by
  obtain ⟨R, hR⟩ := nnreal_exists_lem_5 hy
  obtain ⟨r, hr⟩ := exists_nat_ge ((R + 2 * δ) / δ)
  rw [div_le_iff₀ hδ] at hr
  set g : ℝ → ℝ := fun u => χ (y.step (δ * u)) with hg
  have int : Integrable g := (integrable_lem_55 hy χ h₀ h₁).comp_mul_left' hδ.ne'
  set G : ℝ → ℝ := fun u => ∑ i ∈ Finset.Ioc (-(r : ℤ)) r, g (u + i) with hG
  have h_step_14562 : ∀ i : ℤ, IntegrableOn (fun u => g (u + i)) (Ico 0 1) := fun i => (int.comp_add_right i).integrableOn
  have mean : ∫ u in Ico 0 1, G u ≤ ∫ u, g u := by
    rw [hG, integral_finsetSum _ fun i _ => h_step_14562 i]
    simp only [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    exact sum_le_hasSum _ (fun i _ => intervalIntegral.integral_nonneg zero_le_one fun u _ => hχ _)
      int.hasSum_intervalIntegral_comp_add_int
  obtain ⟨u, hu, le⟩ := exists_le_setAverage (μ := volume) (s := Ico (0 : ℝ) 1) (f := G) (by simp) (by simp)
    (integrable_finsetSum _ fun i _ => h_step_14562 i)
  have hθ : δ * u ∈ Ico 0 δ := ⟨mul_nonneg hδ.le hu.1, mul_lt_of_lt_one_right hδ hu.2⟩
  refine ⟨δ * u, hθ, ?_⟩
  have sum := (aux_lem_19094 hδ hR hθ).integral_lem_8 hδ χ h₀ h₁ hr
  have aux_sym_545 : δ * ∫ u, g u = ∫ a, χ (y.step a) := by
    rw [hg, Measure.integral_comp_mul_left (fun a => χ (y.step a)), abs_of_pos (inv_pos.2 hδ), smul_eq_mul,
      mul_inv_cancel_left₀ hδ.ne']
  simp only [aux_sym_3903] at sum
  rw [integral_sub_right_eq_self (fun a => χ ((y.aux_decl_82 δ (δ * u) hδ).step a))] at sum
  rw [setAverage_eq] at le
  rw [sum, ← aux_sym_545]
  refine mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_) (le.trans (by simpa using mean))) hδ.le
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [hg, hδ.ne', mul_add]
end aux_sym_6440

namespace AuxNs273
variable {A : aux_sym_279} (d : AuxNs273 A) {y z : A.M.F} {δ R : ℝ}
include d

theorem integral_log_le_lem_6 (hδ : 0 < δ) (hR : δ ≤ R) (aux_sym_10730 : A.AuxNs1526 y) (aux_sym_403 : A.AuxNs1526 z) (hy : AuxNs3783 y δ R)
    (hz : AuxNs3783 z δ R) (χ : A.M.Sub Unit → ℝ) (h₀ : χ ⊥ = 0) (h₁ : χ ⊤ = 0) (w : Nat.Primes → ℝ) (c : ℝ)
    (hw : ∀ ℓ, |w ℓ| ≤ c * Real.log ℓ) (e : ℝ) (he : 0 ≤ e) (hχ : ∀ S S', A.AuxNs457 S → A.AuxNs457 S' →
      χ S + χ S' + ∑' ℓ, w ℓ * A.auxDef_9267 ℓ S S' - e ≤ χ (S ⊔ S') + χ (S ⊓ S')) :
    (∫ a, χ (y.step a)) + (∫ a, χ (z.step a)) + ∑' ℓ, w ℓ * A.aux_sym_139 ℓ y z - 24 * R * Real.log (2 * R / δ) * e ≤
      ∫ a, χ ((y ⊞₂ z).step a) := by
  have h := d.aux_decl_418 hδ hR aux_sym_10730 aux_sym_403 hy hz χ h₀ w c hw e he hχ
  have hy' := hy.aux_lem_26789 hδ
  have hz' := hz.aux_lem_26789 hδ
  rw [hy'.integral_lem_8 hδ χ h₀ h₁ le_rfl, hz'.integral_lem_8 hδ χ h₀ h₁ le_rfl,
    (hy'.box hδ hz').integral_lem_8 hδ χ h₀ h₁ (r := 2 * ⌊R / δ⌋₊) (by push_cast; linarith), ← mul_add,
    ← Finset.sum_add_distrib]
  exact_mod_cast h

end AuxNs273
end aux_sym_4249
