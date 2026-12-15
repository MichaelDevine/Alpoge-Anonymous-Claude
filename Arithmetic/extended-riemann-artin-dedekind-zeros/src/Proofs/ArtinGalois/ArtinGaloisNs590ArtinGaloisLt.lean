module
public import Proofs.ArtinGalois.SchemesCurvesNs564ArtinGaloisEqPart2
public import Proofs.ConvexMeasure.ArtinGaloisNs2494ConvexMeasureLt

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs968.ArtinGaloisNs590
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable {E : SchemesCurvesNs564 L}

theorem artin_galois_lt_lem_890 (x : (L ≃ₐ[ℚ] L) × ℕ) : E.IsLogExpLePred8 (E.IsLogExpLePred8 x) = E.IsLogExpLePred8 x := by
  have hm : 0 < E.m₁ := E.prop_fld_324
  have hq : (E.CoreArithmeticNs2718 - 1 - (E.IsLogExpLePred8 x).2) / E.m₁ = 0 := by
    show (E.CoreArithmeticNs2718 - 1 - (x.2 + (E.CoreArithmeticNs2718 - 1 - x.2) / E.m₁ * E.m₁)) / E.m₁ = 0
    rw [← Nat.sub_sub]
    generalize E.CoreArithmeticNs2718 - 1 - x.2 = a
    apply Nat.div_eq_of_lt
    have h1 := Nat.div_add_mod a E.m₁
    have h2 := Nat.mod_lt a hm
    rw [mul_comm] at h1
    generalize a / E.m₁ * E.m₁ = t at h1 ⊢
    omega
  rw [show E.IsLogExpLePred8 (E.IsLogExpLePred8 x) = (E.MatrixLinearNs718⁻¹ ^ ((E.CoreArithmeticNs2718 - 1 - (E.IsLogExpLePred8 x).2) / E.m₁) * (E.IsLogExpLePred8 x).1,
    (E.IsLogExpLePred8 x).2 + (E.CoreArithmeticNs2718 - 1 - (E.IsLogExpLePred8 x).2) / E.m₁ * E.m₁) from rfl, hq]
  simp

theorem artin_galois_le_lem_440 (F : E.ArtinGaloisNs3050) (τ : L ≃ₐ[ℚ] L) (j k : ℕ) :
    E.IsArtinGaloisLtPred86 F.σ F.r F.V τ j k ≤ 1 := by
  unfold SchemesCurvesNs564.IsArtinGaloisLtPred86
  split_ifs
  · have h1 : F.σ k / (E.A : ℝ) ≤ 1 := div_le_one_of_le₀ (F.prop_fld_866 k) E.A.coe_nonneg
    exact (Real.toNNReal_le_toNNReal h1).trans_eq Real.toNNReal_one
  · exact zero_le_one

theorem artin_galois_le_lem_2416 (F : E.ArtinGaloisNs3050) : ∀ τ k μ, F.y τ k μ ≤ F.s τ k μ := by
  intro τ k μ
  simp only [ArtinGaloisNs3050.y, ArtinGaloisNs3050.s, SchemesCurvesNs564.IsSubmoduleIffPred, Pi.add_apply]
  refine Finset.sum_le_sum fun j _ => ?_
  split_ifs with h1 h2 h2
  · exact le_rfl
  · exfalso
    omega
  · exact zero_le
  · exact le_rfl

theorem artin_galois_le_lem_2908 (F : E.ArtinGaloisNs3050) : ∀ τ k μ, F.mvpolyPolyDef_720 τ k μ ≤ F.s τ k μ := by
  intro τ k μ
  simp only [ArtinGaloisNs3050.mvpolyPolyDef_720, ArtinGaloisNs3050.s, SchemesCurvesNs564.convex_measure_ne_zero_lem_166, SchemesCurvesNs564.IsSubmoduleIffPred]
  refine Finset.sum_le_sum fun j _ => ?_
  by_cases hc : (τ, j) = F.V ∧ k < F.r
  · have h_le_hyp_5810 := hc.2
    have hV : artinGaloisDef_1080 F.V.1 F.V.2 F.r τ j = F.r := by
      unfold artinGaloisDef_1080
      rw [if_pos ⟨congrArg Prod.fst hc.1, congrArg Prod.snd hc.1⟩]
    have h1 := artin_galois_le_lem_440 F τ j k
    split_ifs with hk
    · calc E.IsArtinGaloisLtPred86 F.σ F.r F.V τ j k * (E.artinGaloisDef_566 j).indicator 1 μ
          ≤ 1 * (E.artinGaloisDef_566 j).indicator 1 μ := mul_le_mul_of_nonneg_right h1 (zero_le)
        _ = _ := one_mul _
    · exfalso
      apply hk
      simp only [Pi.add_apply, hV]
      omega
  · have h0 : E.IsArtinGaloisLtPred86 F.σ F.r F.V τ j k = 0 := by
      unfold SchemesCurvesNs564.IsArtinGaloisLtPred86
      rw [if_neg hc]
    rw [h0, zero_mul]
    exact zero_le

theorem abs_eq_lem_1152 (F : E.ArtinGaloisNs3050) : F.deriv_coeff_abs_mem_lem = F.mvpolyPolyDef_720 + F.c := by
  funext τ k μ
  simp only [ArtinGaloisNs3050.deriv_coeff_abs_mem_lem, ArtinGaloisNs3050.mvpolyPolyDef_720, ArtinGaloisNs3050.c, SchemesCurvesNs564.convex_measure_ne_zero_lem_166, Pi.add_apply,
    ← Finset.sum_add_distrib, ← add_mul]
  refine Finset.sum_congr rfl fun j hj => ?_
  congr 1
  by_cases h : (τ, j) = F.V
  · have hj' := Finset.mem_range.mp hj
    have hV : E.IsLogExpLePred8 (τ, j) = (τ, j) := by
      rw [h]
      exact artin_galois_lt_lem_890 (F.τ, F.i)
    rw [if_pos h, add_zero, ArtinGaloisNs2494.ConvexMeasureNs1238.convex_measure_lt_lem_130]
    simp only [SchemesCurvesNs564.IsArtinGaloisLtPred86]
    by_cases hk : k < F.r
    · rw [if_pos ⟨hj', hV, hk⟩, if_pos ⟨h, hk⟩]
    · rw [if_neg (fun hc => hk hc.2.2), if_neg (fun hc => hk hc.2)]
  · have h0 : E.IsArtinGaloisLtPred86 F.σ F.r F.V τ j k = 0 := by
      simp only [SchemesCurvesNs564.IsArtinGaloisLtPred86]
      rw [if_neg (fun hc => h hc.1)]
    rw [if_neg h, h0, zero_add]

theorem order (F : E.ArtinGaloisNs3050) :
    (∀ τ j μ, F.y τ j μ ≤ F.s τ j μ) ∧ (∀ τ j μ, F.mvpolyPolyDef_720 τ j μ ≤ F.s τ j μ) ∧ F.deriv_coeff_abs_mem_lem = F.mvpolyPolyDef_720 + F.c :=
  ⟨artin_galois_le_lem_2416 F, artin_galois_le_lem_2908 F, abs_eq_lem_1152 F⟩

end ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs968.ArtinGaloisNs590

end
