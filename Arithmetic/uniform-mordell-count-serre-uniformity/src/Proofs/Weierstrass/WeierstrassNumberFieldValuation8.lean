module

public import Proofs.Weierstrass.WeierstrassNumberFieldPowerSeries3

@[expose] public section

namespace AuxNs3019

open IsDedekindDomain NumberField PowerSeries WeierstrassCurve

section Integral

variable {K : Type} [Field K] [NumberField K] (w : HeightOneSpectrum (𝓞 K))

private noncomputable def auxDef_12637 :
    (w.valuation K).integer⟦X⟧ →+* LaurentSeries K :=
  (HahnSeries.ofPowerSeries ℤ K).comp (PowerSeries.map (w.valuation K).integer.subtype)

private lemma laurent_mem_of_power_series_coeff_lem (y : K⟦X⟧) (hy : ∀ n, w.valuation K (coeff n y) ≤ 1) :
    HahnSeries.ofPowerSeries ℤ K y ∈ (auxDef_12637 w).range := by
  refine ⟨PowerSeries.mk fun n => ⟨coeff n y, hy n⟩, ?_⟩
  simp only [auxDef_12637, RingHom.coe_comp, Function.comp_apply]
  congr 1
  ext n
  simp

private lemma power_series_laurent_le_lem_2 {f : LaurentSeries K}
    (hf : f ∈ (auxDef_12637 w).range) :
    ∃ G : K⟦X⟧, f = HahnSeries.ofPowerSeries ℤ K G ∧ ∀ n, w.valuation K (coeff n G) ≤ 1 := by
  obtain ⟨g, rfl⟩ := hf
  refine ⟨PowerSeries.map (w.valuation K).integer.subtype g, rfl, fun n => ?_⟩
  rw [coeff_map]
  exact (coeff n g).2

private lemma mem_of_power_series_lem_4 {g : (w.valuation K).integer⟦X⟧} (hg : IsUnit g) :
    (auxDef_12637 w g)⁻¹ ∈ (auxDef_12637 w).range := by
  obtain ⟨u, rfl⟩ := hg
  refine ⟨(u⁻¹ : (w.valuation K).integer⟦X⟧ˣ), ?_⟩
  symm
  apply inv_eq_of_mul_eq_one_right
  rw [← map_mul, Units.mul_inv, map_one]

private lemma aux_lem_22997 (aux_sym_10106 : w.valuation K (6 : K) = 1) :
    IsUnit (1259712 : (w.valuation K).integer) := by
  have h : IsUnit (6 : (w.valuation K).integer) := by
    by_contra hn
    have e : ((6 : (w.valuation K).integer) : K) = 6 :=
      map_ofNat (w.valuation K).integer.subtype 6
    have := Valuation.Integer.not_isUnit_iff_valuation_lt_one.1 hn
    rw [e, aux_sym_10106] at this
    exact lt_irrefl _ this
  have h23 : (6 : (w.valuation K).integer) = 2 * 3 := by norm_num
  rw [h23, IsUnit.mul_iff] at h
  have : (1259712 : (w.valuation K).integer) = 2 ^ 6 * 3 ^ 9 := by norm_num
  rw [this]
  exact (h.1.pow 6).mul (h.2.pow 9)

private lemma laurent_mem_lem (j₀ : ℤ) (aux_sym_10106 : w.valuation K (6 : K) = 1) :
    (aux_sym_4300 j₀ (HahnSeries.single 1 1 : LaurentSeries K)).Δ⁻¹ ∈ (auxDef_12637 w).range := by
  have ht : (HahnSeries.single 1 1 : LaurentSeries K) = auxDef_12637 w X := by
    simp [auxDef_12637, HahnSeries.ofPowerSeries_X]
  have hc := aux_lem_22997 w aux_sym_10106
  by_cases hj : j₀ = 1728
  · have hΔ : (aux_sym_4300 j₀ (HahnSeries.single 1 1 : LaurentSeries K)).Δ =
        auxDef_12637 w (1259712 * (1 - X ^ 2)) := by
      simp only [aux_sym_4300, hj, ↓reduceIte, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
        WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈, ht, map_mul, map_sub,
        map_pow, map_one, map_ofNat]
      ring
    rw [hΔ]
    refine mem_of_power_series_lem_4 w ?_
    rw [isUnit_iff_constantCoeff, map_mul, map_ofNat]
    simpa using hc
  · have hΔ : (aux_sym_4300 j₀ (HahnSeries.single 1 1 : LaurentSeries K)).Δ =
        auxDef_12637 w (1259712 * (X ^ 3 - 1)) := by
      simp only [aux_sym_4300, hj, ↓reduceIte, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
        WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈, ht, map_mul, map_sub,
        map_pow, map_one, map_ofNat]
      ring
    rw [hΔ]
    refine mem_of_power_series_lem_4 w ?_
    rw [isUnit_iff_constantCoeff, map_mul, map_ofNat]
    simpa using hc.neg

private lemma laurent_mem_lem_3 (j₀ : ℤ) :
    (aux_sym_4300 j₀ (HahnSeries.single 1 1 : LaurentSeries K)).c₄ ∈ (auxDef_12637 w).range ∧
    (aux_sym_4300 j₀ (HahnSeries.single 1 1 : LaurentSeries K)).b₂ ∈ (auxDef_12637 w).range ∧
    (aux_sym_4300 j₀ (HahnSeries.single 1 1 : LaurentSeries K)).b₄ ∈ (auxDef_12637 w).range ∧
    (aux_sym_4300 j₀ (HahnSeries.single 1 1 : LaurentSeries K)).b₆ ∈ (auxDef_12637 w).range := by
  have ht : (HahnSeries.single 1 1 : LaurentSeries K) ∈ (auxDef_12637 w).range :=
    ⟨X, by simp [auxDef_12637, HahnSeries.ofPowerSeries_X]⟩
  have h₄ :
      (aux_sym_4300 j₀ (HahnSeries.single 1 1 : LaurentSeries K)).a₄ ∈ (auxDef_12637 w).range := by
    unfold aux_sym_4300; split_ifs <;> simp only <;>
      first | exact neg_mem (ofNat_mem _ _) | exact mul_mem (neg_mem (ofNat_mem _ _)) ht
  have h₆ :
      (aux_sym_4300 j₀ (HahnSeries.single 1 1 : LaurentSeries K)).a₆ ∈ (auxDef_12637 w).range := by
    unfold aux_sym_4300; split_ifs <;> simp only <;>
      first | exact neg_mem (ofNat_mem _ _) | exact mul_mem (neg_mem (ofNat_mem _ _)) ht
  have h₁ : (aux_sym_4300 j₀ (HahnSeries.single 1 1 : LaurentSeries K)).a₁ = 0 := by
    unfold aux_sym_4300; split_ifs <;> rfl
  have h₂ : (aux_sym_4300 j₀ (HahnSeries.single 1 1 : LaurentSeries K)).a₂ = 0 := by
    unfold aux_sym_4300; split_ifs <;> rfl
  have h₃ : (aux_sym_4300 j₀ (HahnSeries.single 1 1 : LaurentSeries K)).a₃ = 0 := by
    unfold aux_sym_4300; split_ifs <;> rfl
  have hb₂ :
      (aux_sym_4300 j₀ (HahnSeries.single 1 1 : LaurentSeries K)).b₂ ∈ (auxDef_12637 w).range := by
    rw [WeierstrassCurve.b₂, h₁, h₂]; simp
  have h_step_11590 :
      (aux_sym_4300 j₀ (HahnSeries.single 1 1 : LaurentSeries K)).b₄ ∈ (auxDef_12637 w).range := by
    rw [WeierstrassCurve.b₄, h₁, h₃]
    exact add_mem (mul_mem (ofNat_mem _ _) h₄) (by simp)
  have h_step_44475 :
      (aux_sym_4300 j₀ (HahnSeries.single 1 1 : LaurentSeries K)).b₆ ∈ (auxDef_12637 w).range := by
    rw [WeierstrassCurve.b₆, h₃]
    exact add_mem (by simp) (mul_mem (ofNat_mem _ _) h₆)
  refine ⟨?_, hb₂, h_step_11590, h_step_44475⟩
  rw [WeierstrassCurve.c₄]
  exact sub_mem (pow_mem hb₂ 2) (mul_mem (ofNat_mem _ _) h_step_11590)

end Integral

theorem aux_lem_28656 : numberFieldPowerSeriesLaurentDef_2 := by
  classical
  intro K _ _ w j₀ p T _ _ aux_sym_10106 hx
  have h_step_34887 := laurent_mem_lem w j₀ aux_sym_10106
  obtain ⟨hc₄, hb₂, h_step_11590, h_step_44475⟩ := laurent_mem_lem_3 w j₀
  generalize aux_sym_4300 j₀ (HahnSeries.single 1 1 : LaurentSeries K) = W at *
  have hk : ∀ k ∈ Finset.Ico 1 p, (k • T).xRep 0 ∈ (auxDef_12637 w).range := by
    intro k hk
    rw [Finset.mem_Ico] at hk
    obtain ⟨y, hy, hyw⟩ := hx k (by omega) hk.2
    rw [hy]
    exact laurent_mem_of_power_series_coeff_lem w y hyw
  apply power_series_laurent_le_lem_2
  have hN : W.c₄ + 120 * ∑ k ∈ Finset.Ico 1 p,
      (6 * (k • T).xRep 0 ^ 2 + W.b₂ * (k • T).xRep 0 + W.b₄) ∈ (auxDef_12637 w).range := by
    refine add_mem hc₄ (mul_mem (ofNat_mem _ _) (sum_mem fun k hk' => ?_))
    have := hk k hk'
    exact add_mem (add_mem (mul_mem (ofNat_mem _ _) (pow_mem this 2)) (mul_mem hb₂ this)) h_step_11590
  have hP : ∏ k ∈ Finset.Ico 1 p, aux_sym_6085 W ((k • T).xRep 0) ∈ (auxDef_12637 w).range := by
    refine prod_mem fun k hk' => ?_
    have := hk k hk'
    unfold aux_sym_6085
    exact add_mem (add_mem (add_mem (mul_mem (ofNat_mem _ _) (pow_mem this 3))
      (mul_mem hb₂ (pow_mem this 2))) (mul_mem (mul_mem (ofNat_mem _ _) h_step_11590) this)) h_step_44475
  rw [weierstrassFinsetSumDef_2, weierstrassFinsetProdDef, div_eq_mul_inv, div_eq_mul_inv, ← inv_pow]
  exact mul_mem (mul_mem (pow_mem hN 3) (mul_mem (pow_mem hP 2) (pow_mem h_step_34887 _))) h_step_34887

end AuxNs3019
