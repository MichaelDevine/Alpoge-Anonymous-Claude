module

public import Proofs.AbelianHeights.CorollariesPrimeSpectrumPrimePart5

@[expose] public section

namespace Corollaries

open IsDedekindDomain NumberField PowerSeries WeierstrassCurve

section Integral

variable {K : Type} [Field K] [NumberField K] (w : HeightOneSpectrum (𝓞 K))

private noncomputable def coreArithmeticDef_2590 :
    (w.valuation K).integer⟦X⟧ →+* LaurentSeries K :=
  (HahnSeries.ofPowerSeries ℤ K).comp (PowerSeries.map (w.valuation K).integer.subtype)

private lemma abelian_heights_mem_of_coeff_val_lem (y : K⟦X⟧) (hy : ∀ n, w.valuation K (coeff n y) ≤ 1) :
    HahnSeries.ofPowerSeries ℤ K y ∈ (coreArithmeticDef_2590 w).range := by
  refine ⟨PowerSeries.mk fun n => ⟨coeff n y, hy n⟩, ?_⟩
  simp only [coreArithmeticDef_2590, RingHom.coe_comp, Function.comp_apply]
  congr 1
  ext n
  simp

private lemma coeff_val_le_lem_6 {f : LaurentSeries K}
    (hf : f ∈ (coreArithmeticDef_2590 w).range) :
    ∃ G : K⟦X⟧, f = HahnSeries.ofPowerSeries ℤ K G ∧ ∀ n, w.valuation K (coeff n G) ≤ 1 := by
  obtain ⟨g, rfl⟩ := hf
  refine ⟨PowerSeries.map (w.valuation K).integer.subtype g, rfl, fun n => ?_⟩
  rw [coeff_map]
  exact (coeff n g).2

private lemma abelian_heights_mem_of_val_lem_4 {g : (w.valuation K).integer⟦X⟧} (hg : IsUnit g) :
    (coreArithmeticDef_2590 w g)⁻¹ ∈ (coreArithmeticDef_2590 w).range := by
  obtain ⟨u, rfl⟩ := hg
  refine ⟨(u⁻¹ : (w.valuation K).integer⟦X⟧ˣ), ?_⟩
  symm
  apply inv_eq_of_mul_eq_one_right
  rw [← map_mul, Units.mul_inv, map_one]

private lemma val_prop_lem_14 (core_arithmetic_eq_lem_23628 : w.valuation K (6 : K) = 1) :
    IsUnit (1259712 : (w.valuation K).integer) := by
  have h : IsUnit (6 : (w.valuation K).integer) := by
    by_contra hn
    have e : ((6 : (w.valuation K).integer) : K) = 6 :=
      map_ofNat (w.valuation K).integer.subtype 6
    have := Valuation.Integer.not_isUnit_iff_valuation_lt_one.1 hn
    rw [e, core_arithmetic_eq_lem_23628] at this
    exact lt_irrefl _ this
  have h23 : (6 : (w.valuation K).integer) = 2 * 3 := by norm_num
  rw [h23, IsUnit.mul_iff] at h
  have : (1259712 : (w.valuation K).integer) = 2 ^ 6 * 3 ^ 9 := by norm_num
  rw [this]
  exact (h.1.pow 6).mul (h.2.pow 9)

private lemma abelian_heights_mem_of_val_lem (j₀ : ℤ) (core_arithmetic_eq_lem_23628 : w.valuation K (6 : K) = 1) :
    (abelianHeightsDef_358 j₀ (HahnSeries.single 1 1 : LaurentSeries K)).Δ⁻¹ ∈ (coreArithmeticDef_2590 w).range := by
  have ht : (HahnSeries.single 1 1 : LaurentSeries K) = coreArithmeticDef_2590 w X := by
    simp [coreArithmeticDef_2590, HahnSeries.ofPowerSeries_X]
  have hc := val_prop_lem_14 w core_arithmetic_eq_lem_23628
  by_cases hj : j₀ = 1728
  · have hΔ : (abelianHeightsDef_358 j₀ (HahnSeries.single 1 1 : LaurentSeries K)).Δ =
        coreArithmeticDef_2590 w (1259712 * (1 - X ^ 2)) := by
      simp only [abelianHeightsDef_358, hj, ↓reduceIte, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
        WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈, ht, map_mul, map_sub,
        map_pow, map_one, map_ofNat]
      ring
    rw [hΔ]
    refine abelian_heights_mem_of_val_lem_4 w ?_
    rw [isUnit_iff_constantCoeff, map_mul, map_ofNat]
    simpa using hc
  · have hΔ : (abelianHeightsDef_358 j₀ (HahnSeries.single 1 1 : LaurentSeries K)).Δ =
        coreArithmeticDef_2590 w (1259712 * (X ^ 3 - 1)) := by
      simp only [abelianHeightsDef_358, hj, ↓reduceIte, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
        WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈, ht, map_mul, map_sub,
        map_pow, map_one, map_ofNat]
      ring
    rw [hΔ]
    refine abelian_heights_mem_of_val_lem_4 w ?_
    rw [isUnit_iff_constantCoeff, map_mul, map_ofNat]
    simpa using hc.neg

private lemma abelian_heights_mem_lem_76 (j₀ : ℤ) :
    (abelianHeightsDef_358 j₀ (HahnSeries.single 1 1 : LaurentSeries K)).c₄ ∈ (coreArithmeticDef_2590 w).range ∧
    (abelianHeightsDef_358 j₀ (HahnSeries.single 1 1 : LaurentSeries K)).b₂ ∈ (coreArithmeticDef_2590 w).range ∧
    (abelianHeightsDef_358 j₀ (HahnSeries.single 1 1 : LaurentSeries K)).b₄ ∈ (coreArithmeticDef_2590 w).range ∧
    (abelianHeightsDef_358 j₀ (HahnSeries.single 1 1 : LaurentSeries K)).b₆ ∈ (coreArithmeticDef_2590 w).range := by
  have ht : (HahnSeries.single 1 1 : LaurentSeries K) ∈ (coreArithmeticDef_2590 w).range :=
    ⟨X, by simp [coreArithmeticDef_2590, HahnSeries.ofPowerSeries_X]⟩
  have h₄ :
      (abelianHeightsDef_358 j₀ (HahnSeries.single 1 1 : LaurentSeries K)).a₄ ∈ (coreArithmeticDef_2590 w).range := by
    unfold abelianHeightsDef_358; split_ifs <;> simp only <;>
      first | exact neg_mem (ofNat_mem _ _) | exact mul_mem (neg_mem (ofNat_mem _ _)) ht
  have h₆ :
      (abelianHeightsDef_358 j₀ (HahnSeries.single 1 1 : LaurentSeries K)).a₆ ∈ (coreArithmeticDef_2590 w).range := by
    unfold abelianHeightsDef_358; split_ifs <;> simp only <;>
      first | exact neg_mem (ofNat_mem _ _) | exact mul_mem (neg_mem (ofNat_mem _ _)) ht
  have h₁ : (abelianHeightsDef_358 j₀ (HahnSeries.single 1 1 : LaurentSeries K)).a₁ = 0 := by
    unfold abelianHeightsDef_358; split_ifs <;> rfl
  have h₂ : (abelianHeightsDef_358 j₀ (HahnSeries.single 1 1 : LaurentSeries K)).a₂ = 0 := by
    unfold abelianHeightsDef_358; split_ifs <;> rfl
  have h₃ : (abelianHeightsDef_358 j₀ (HahnSeries.single 1 1 : LaurentSeries K)).a₃ = 0 := by
    unfold abelianHeightsDef_358; split_ifs <;> rfl
  have hb₂ :
      (abelianHeightsDef_358 j₀ (HahnSeries.single 1 1 : LaurentSeries K)).b₂ ∈ (coreArithmeticDef_2590 w).range := by
    rw [WeierstrassCurve.b₂, h₁, h₂]; simp
  have h_ne_zero_hyp_388 :
      (abelianHeightsDef_358 j₀ (HahnSeries.single 1 1 : LaurentSeries K)).b₄ ∈ (coreArithmeticDef_2590 w).range := by
    rw [WeierstrassCurve.b₄, h₁, h₃]
    exact add_mem (mul_mem (ofNat_mem _ _) h₄) (by simp)
  have h_eq_hyp_7738 :
      (abelianHeightsDef_358 j₀ (HahnSeries.single 1 1 : LaurentSeries K)).b₆ ∈ (coreArithmeticDef_2590 w).range := by
    rw [WeierstrassCurve.b₆, h₃]
    exact add_mem (by simp) (mul_mem (ofNat_mem _ _) h₆)
  refine ⟨?_, hb₂, h_ne_zero_hyp_388, h_eq_hyp_7738⟩
  rw [WeierstrassCurve.c₄]
  exact sub_mem (pow_mem hb₂ 2) (mul_mem (ofNat_mem _ _) h_ne_zero_hyp_388)

end Integral

theorem abelian_heights_eq_lem_2774 : PrimeSpectrumPrimeCoeffStruct2 := by
  classical
  intro K _ _ w j₀ p T _ _ core_arithmetic_eq_lem_23628 hx
  have h_eq_hyp_6068 := abelian_heights_mem_of_val_lem w j₀ core_arithmetic_eq_lem_23628
  obtain ⟨hc₄, hb₂, h_ne_zero_hyp_388, h_eq_hyp_7738⟩ := abelian_heights_mem_lem_76 w j₀
  generalize abelianHeightsDef_358 j₀ (HahnSeries.single 1 1 : LaurentSeries K) = W at *
  have hk : ∀ k ∈ Finset.Ico 1 p, (k • T).xRep 0 ∈ (coreArithmeticDef_2590 w).range := by
    intro k hk
    rw [Finset.mem_Ico] at hk
    obtain ⟨y, hy, hyw⟩ := hx k (by omega) hk.2
    rw [hy]
    exact abelian_heights_mem_of_coeff_val_lem w y hyw
  apply coeff_val_le_lem_6
  have hN : W.c₄ + 120 * ∑ k ∈ Finset.Ico 1 p,
      (6 * (k • T).xRep 0 ^ 2 + W.b₂ * (k • T).xRep 0 + W.b₄) ∈ (coreArithmeticDef_2590 w).range := by
    refine add_mem hc₄ (mul_mem (ofNat_mem _ _) (sum_mem fun k hk' => ?_))
    have := hk k hk'
    exact add_mem (add_mem (mul_mem (ofNat_mem _ _) (pow_mem this 2)) (mul_mem hb₂ this)) h_ne_zero_hyp_388
  have hP : ∏ k ∈ Finset.Ico 1 p, twoCubic W ((k • T).xRep 0) ∈ (coreArithmeticDef_2590 w).range := by
    refine prod_mem fun k hk' => ?_
    have := hk k hk'
    unfold twoCubic
    exact add_mem (add_mem (add_mem (mul_mem (ofNat_mem _ _) (pow_mem this 3))
      (mul_mem hb₂ (pow_mem this 2))) (mul_mem (mul_mem (ofNat_mem _ _) h_ne_zero_hyp_388) this)) h_eq_hyp_7738
  rw [abelianHeightsDef_226, abelianHeightsDef_502, div_eq_mul_inv, div_eq_mul_inv, ← inv_pow]
  exact mul_mem (mul_mem (pow_mem hN 3) (mul_mem (pow_mem hP 2) (pow_mem h_eq_hyp_6068 _))) h_eq_hyp_6068

end Corollaries
