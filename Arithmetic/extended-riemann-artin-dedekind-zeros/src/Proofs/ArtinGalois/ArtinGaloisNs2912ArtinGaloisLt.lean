module

public import Proofs.ArtinGalois.ArtinGaloisNs1414ArtinGalois458
public import Proofs.ConvexMeasure.ArtinGaloisNs2494ConvexMeasureLt
public import Proofs.ConvexMeasure.ArtinGaloisNs1624ConvexMeasureLt

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs1414.ArtinGaloisNs2912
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

theorem artin_galois_lt_lem_422 (F : E.ArtinGaloisNs3050) : F.i < F.V.2 := by
  have hm : 0 < E.m₁ := E.prop_fld_324
  have hq : 0 < (E.CoreArithmeticNs2718 - 1 - F.i) / E.m₁ := Nat.div_pos (by have := F.finrank_lt_of_prime_lem_2; omega) hm
  show F.i < F.i + (E.CoreArithmeticNs2718 - 1 - F.i) / E.m₁ * E.m₁
  have h := Nat.mul_pos hq hm
  generalize (E.CoreArithmeticNs2718 - 1 - F.i) / E.m₁ * E.m₁ = t at h ⊢
  omega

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

theorem artin_galois_lt_lem_172 (F : E.ArtinGaloisNs3050) : ConvexMeasureNs884.ArtinGaloisNs2186 E.g F.m F.mvpolyPolyDef_720 := by
  unfold ArtinGaloisNs3050.mvpolyPolyDef_720
  refine ArtinGaloisNs2494.ConvexMeasureNs1238.convex_measure_prop_lem_1750 E (fun τ j k => ?_) (fun τ j k => ?_) (fun τ j k hk => ?_)
  · simp only [SchemesCurvesNs564.IsArtinGaloisLtPred86]
    split_ifs
    · exact (Real.toNNReal_le_toNNReal (div_le_one_of_le₀ (F.prop_fld_866 k) E.A.coe_nonneg)).trans_eq
        Real.toNNReal_one
    · exact zero_le_one
  · simp only [SchemesCurvesNs564.IsArtinGaloisLtPred86]
    by_cases hc : (τ, j) = F.V ∧ k + 1 < F.r
    · rw [if_pos hc, if_pos ⟨hc.1, by have := hc.2; omega⟩]
      exact Real.toNNReal_le_toNNReal
        (div_le_div_of_nonneg_right (F.val_fld_1466 (Nat.le_succ k)) E.A.coe_nonneg)
    · rw [if_neg hc]
      exact zero_le
  · simp only [SchemesCurvesNs564.IsArtinGaloisLtPred86]
    rw [if_neg]
    rintro ⟨_, h⟩
    have := F.r_le
    omega

theorem artin_galois_eq_lem_3780 (F : E.ArtinGaloisNs3050) : ConvexMeasureNs884.ArtinGaloisNs2186 E.g F.m F.c := by
  unfold ArtinGaloisNs3050.c
  refine ArtinGaloisNs2494.ConvexMeasureNs1238.convex_measure_prop_lem_1750 E (fun τ j k => ?_) (fun τ j k => ?_) (fun τ j k hk => ?_)
  · split_ifs
    · exact zero_le_one
    · exact ArtinGaloisNs2494.ConvexMeasureNs1238.convex_measure_le_lem_1258 E F.r (fun _ _ k => F.prop_fld_866 k) τ j k
  · split_ifs
    · exact le_rfl
    · exact ArtinGaloisNs2494.ConvexMeasureNs1238.convex_measure_le_lem_1038 E F.r (fun _ _ => F.val_fld_1466) τ j k
  · split_ifs
    · rfl
    · exact ArtinGaloisNs2494.ConvexMeasureNs1238.convex_measure_eq_zero_lem_206 E _ (F.r_le.trans hk) τ j

theorem artin_galois_eq_lem_1854 (F : E.ArtinGaloisNs3050) : ConvexMeasureNs884.ArtinGaloisNs2186 E.g F.m F.y := by
  refine ArtinGaloisNs1624.convex_measure_le_lem_3034 E (fun τ j => ?_)
  simp only [artinGaloisDef_1080]
  split_ifs
  · exact F.val_le_lem_24.trans F.r_le
  · exact Nat.zero_le _

theorem artin_galois_le_lem_3778 (F : E.ArtinGaloisNs3050) : ConvexMeasureNs884.ArtinGaloisNs2186 E.g F.m F.s := by
  refine ArtinGaloisNs1624.convex_measure_le_lem_3034 E (fun τ j => ?_)
  have hV := artin_galois_lt_lem_422 F
  have hf := F.val_le_lem_24
  have hr := F.r_le
  simp only [Pi.add_apply, artinGaloisDef_1080]
  split_ifs with h1 h2 <;> omega

end ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs1414.ArtinGaloisNs2912

end
