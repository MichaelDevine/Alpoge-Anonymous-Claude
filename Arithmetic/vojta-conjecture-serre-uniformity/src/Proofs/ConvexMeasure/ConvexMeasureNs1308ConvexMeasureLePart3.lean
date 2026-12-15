module

public import Proofs.ConvexMeasure.ConvexMeasureNs1308ConvexMeasureLePart2
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureEqPart4
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureLePart2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1308
open CoreArithmeticNs3666

theorem convex_measure_le_lem_1508 {X : Type*} [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X] (x y : X) : norm_integral_eq_of_measurable_lem (x ⊞₂ y) ≤ norm_integral_eq_of_measurable_lem x + norm_integral_eq_of_measurable_lem y := by
  simpa [norm_integral_eq_of_measurable_lem] using convex_measure_eq_lem_7224 x y 0 0

theorem convex_measure_le_lem_3882 {X : Type*} [MetricSpace X] [CoreArithmeticNs3666 X] (x y : X) : norm_integral_eq_of_measurable_lem x ≤ dist x y + norm_integral_eq_of_measurable_lem y := dist_triangle x y 0

variable {K : Type} [Field K] [Infinite K] {M : ConvexMeasureNs826.{0} K} {hM : M.mass_2 = 1} {L : ConvexMeasureNs832 M hM}
variable {ι : Type} [Fintype ι] [Nonempty ι] {ν : ι → K} {ϑ π R m ε : ℝ} {z : ι → M.F} {ξ ζ : FilteredRingGrading L.S}

abbrev abelian_heights_eq_lem_3072 (L : ConvexMeasureNs832 M hM) (ν : ι → K) (z : ι → M.F) (ξ : FilteredRingGrading L.S) : ℝ :=
  IsConvexMeasureLePred54 fun i => dist (z i) (L.artin_galois_eventually_lem_124 (ν i) ξ)

omit [Nonempty ι] in
theorem convex_measure_eq_lem_1218 (z : ι → M.F) (ξ : FilteredRingGrading L.S) : L.InjTypeclass ν ϑ z ξ = abelian_heights_eq_lem_3072 L ν z ξ ^ 2 / 2 + ϑ * (L.integralDef_50 ξ).toReal := by
  rw [convex_measure_le_lem_76, ConvexMeasureNs832.InjTypeclass]

theorem convex_measure_le_lem_22 (h : L.ConvexMeasureNs24 ν ϑ z ξ) (val_fld_2606 : 0 ≤ ϑ) (hz : ∀ i, norm_integral_eq_of_measurable_lem (z i) ≤ m) :
    abelian_heights_eq_lem_3072 L ν z ξ ≤ m ∧ ϑ * (L.integralDef_50 ξ).toReal ≤ m ^ 2 / 2 := by
  have hm : 0 ≤ m := (convex_measure_eq_zero_lem_728 _).trans (hz (Classical.arbitrary ι))
  have mean : (𝔼 i, norm_integral_eq_of_measurable_lem (z i) ^ 2) ≤ m ^ 2 :=
    Finset.expect_le Finset.univ_nonempty fun i _ => pow_le_pow_left₀ (convex_measure_eq_zero_lem_728 _) (hz i) 2
  have en := h.convex_measure_le_lem_474
  rw [convex_measure_eq_lem_1218] at en
  have dg : 0 ≤ ϑ * (L.integralDef_50 ξ).toReal := by positivity
  exact ⟨(abs_le_of_sq_le_sq' (by linarith) hm).2, by linarith [sq_nonneg (abelian_heights_eq_lem_3072 L ν z ξ)]⟩

theorem convex_measure_le_lem_3566 (h : L.ConvexMeasureNs24 ν ϑ z ξ) (val_fld_2606 : 0 ≤ ϑ) (hz : ∀ i, norm_integral_eq_of_measurable_lem (z i) ≤ m) : norm_integral_eq_of_measurable_lem ξ ≤ m := by
  have hm : 0 ≤ m := (convex_measure_eq_zero_lem_728 _).trans (hz (Classical.arbitrary ι))
  have mean : (𝔼 i, tensorLiouvilleDef_126 (z i) (L.artin_galois_eventually_lem_124 (ν i) ξ)) ≤ m * norm_integral_eq_of_measurable_lem ξ :=
    Finset.expect_le Finset.univ_nonempty fun i _ => (le_abs_self _).trans <| (abs_le_lem_606 _ _).trans <| by
      rw [L.convex_measure_le_lem_2888]
      exact mul_le_mul_of_nonneg_right (hz i) (convex_measure_eq_zero_lem_728 _)
  have self := h.convex_measure_eq_lem_2430
  have dg : 0 ≤ ϑ * (L.integralDef_50 ξ).toReal := by positivity
  rw [ConvexMeasureNs832.convexMeasureDef_340] at self
  nlinarith [convex_measure_eq_zero_lem_728 ξ]

theorem convex_measure_le_lem_3436 (hν : CoreArithmeticNs48 ν π) (hR : 0 ≤ R) (hξ : ConvexMeasureExactNs ξ R) (hζ : ConvexMeasureExactNs ζ R) (h₁ : L.integralDef_50 ξ ≠ ∞)
    (h₂ : L.integralDef_50 ζ ≠ ∞) (hε₀ : 0 ≤ ε) (hε : 2 * (π * (2 * R * ((L.integralDef_50 ξ).toReal + (L.integralDef_50 ζ).toReal))) ≤ ε ^ 2) :
    IsConvexMeasureLePred54 (fun i => dist (L.artin_galois_eventually_lem_124 (ν i) (ξ ⊞₂ ζ)) (L.artin_galois_eventually_lem_124 (ν i) ξ ⊞₂ L.artin_galois_eventually_lem_124 (ν i) ζ)) ≤ ε := by
  refine sqrt_le_lem_68 hε₀ ((Finset.expect_le_expect fun i _ => L.convex_measure_le_lem_974 (ν i) ξ ζ).trans ?_)
  rw [← Finset.mul_expect]
  linarith [L.convex_measure_le_lem_4274 hν hR hξ hζ h₁ h₂]

theorem convex_measure_ne_lem_132 (hξ : ConvexMeasureExactNs ξ R) (hζ : ConvexMeasureExactNs ζ R) (h₁ : L.integralDef_50 ξ ≠ ∞) (h₂ : L.integralDef_50 ζ ≠ ∞) :
    L.integralDef_50 (ξ ⊞₂ ζ) ≠ ∞ ∧ (L.integralDef_50 (ξ ⊞₂ ζ)).toReal ≤ (L.integralDef_50 ξ).toReal + (L.integralDef_50 ζ).toReal := by
  have fin := ENNReal.add_ne_top.2 ⟨h₁, h₂⟩
  refine ⟨ne_top_of_le_ne_top fin (L.sum_ne_lem_10 hξ hζ), ?_⟩
  rw [← ENNReal.toReal_add h₁ h₂]
  exact ENNReal.toReal_mono fin (L.sum_ne_lem_10 hξ hζ)

theorem InjSurjStruct {x : ι → M.F} {χ h_poly_hyp_58 : FilteredRingGrading L.S} {β : ℝ} (hν : CoreArithmeticNs48 ν π) (val_fld_2606 : 0 ≤ ϑ) (hR : 0 ≤ R) (hβ : 0 ≤ β)
    (hz : ∀ i, norm_integral_eq_of_measurable_lem (z i) ≤ m) (hχ : ConvexMeasureExactNs χ R) (fin : L.integralDef_50 χ ≠ ∞) (hx : ∀ i, dist (x i) (L.artin_galois_eventually_lem_124 (ν i) χ) ≤ β)
    (h₀ : L.ConvexMeasureNs24 ν ϑ z h_poly_hyp_58) (h_step_hyp_19986 : ConvexMeasureExactNs h_poly_hyp_58 R) (hε₀ : 0 ≤ ε)
    (hε : 2 * (π * (2 * R * ((L.integralDef_50 χ).toReal + (L.integralDef_50 h_poly_hyp_58).toReal))) ≤ ε ^ 2) :
    L.InjTypeclass ν ϑ (fun i => x i ⊞₂ z i) (χ ⊞₂ h_poly_hyp_58) ≤
      L.InjTypeclass ν ϑ z h_poly_hyp_58 + m * (β + ε) + (β + ε) ^ 2 / 2 + ϑ * (L.integralDef_50 χ).toReal := by
  have det_eq_lem_342 : abelian_heights_eq_lem_3072 L ν (fun i => x i ⊞₂ z i) (χ ⊞₂ h_poly_hyp_58) ≤ abelian_heights_eq_lem_3072 L ν z h_poly_hyp_58 + (β + ε) := by
    refine (convex_measure_le_lem_4290 hβ (fun _ => dist_nonneg) fun i => ?_).trans
      (add_le_add_right (add_le_add_right (convex_measure_le_lem_3436 hν hR hχ h_step_hyp_19986 fin h₀.1 hε₀ hε) _) _)
    linarith [dist_triangle_right (x i ⊞₂ z i) (L.artin_galois_eventually_lem_124 (ν i) (χ ⊞₂ h_poly_hyp_58)) (L.artin_galois_eventually_lem_124 (ν i) χ ⊞₂ L.artin_galois_eventually_lem_124 (ν i) h_poly_hyp_58),
      convex_measure_eq_lem_7224 (x i) (z i) (L.artin_galois_eventually_lem_124 (ν i) χ) (L.artin_galois_eventually_lem_124 (ν i) h_poly_hyp_58), hx i]
  have sq := pow_le_pow_left₀ (sqrt_le_lem_132 _) det_eq_lem_342 2
  have cross := mul_le_mul_of_nonneg_right (convex_measure_le_lem_22 h₀ val_fld_2606 hz).1 (add_nonneg hβ hε₀)
  have dg := mul_le_mul_of_nonneg_left (convex_measure_ne_lem_132 hχ h_step_hyp_19986 fin h₀.1).2 val_fld_2606
  rw [convex_measure_eq_lem_1218, convex_measure_eq_lem_1218]
  linarith

theorem convex_measure_prop_lem_360 {x : ι → M.F} {x₀ : M.F} {c₀ : K} {χ h_poly_hyp_58 : FilteredRingGrading L.S} {β : ℝ} (hν : CoreArithmeticNs48 ν π) (hR : 0 ≤ R)
    (hχ : ConvexMeasureExactNs χ R) (fin : L.integralDef_50 χ ≠ ∞) (h_step_hyp_19986 : ConvexMeasureExactNs h_poly_hyp_58 R) (h_ne_hyp_48 : L.integralDef_50 h_poly_hyp_58 ≠ ∞) (hm : norm_integral_eq_of_measurable_lem h_poly_hyp_58 ≤ m)
    (hx : ∀ i, dist (L.artin_galois_eventually_lem_124 (ν i) χ) (x i) ≤ β) (hx₀ : dist (L.artin_galois_eventually_lem_124 c₀ χ) x₀ ≤ β)
    (matrix_linear_eq_zero_lem_1342 : ∀ i, tensorLiouvilleDef_126 (L.artin_galois_eventually_lem_124 (ν i) h_poly_hyp_58) (x i) = 0) (h_step_hyp_53382 : tensorLiouvilleDef_126 (L.artin_galois_eventually_lem_124 c₀ h_poly_hyp_58) x₀ = 0)
    (hε : 2 * (π * (2 * R * ((L.integralDef_50 χ).toReal + (L.integralDef_50 h_poly_hyp_58).toReal))) ≤ ε ^ 2) :
    dist (L.artin_galois_eventually_lem_124 c₀ (χ ⊞₂ h_poly_hyp_58)) (L.artin_galois_eventually_lem_124 c₀ χ ⊞₂ L.artin_galois_eventually_lem_124 c₀ h_poly_hyp_58) ^ 2 ≤ 4 * m * β + ε ^ 2 := by
  have small : ∀ (c : K) (y : M.F), dist (L.artin_galois_eventually_lem_124 c χ) y ≤ β → tensorLiouvilleDef_126 (L.artin_galois_eventually_lem_124 c h_poly_hyp_58) y = 0 →
      |tensorLiouvilleDef_126 (L.artin_galois_eventually_lem_124 c χ) (L.artin_galois_eventually_lem_124 c h_poly_hyp_58)| ≤ m * β := fun c y hy h0 => by
    have := abs_le_lem_896 (L.artin_galois_eventually_lem_124 c h_poly_hyp_58) (L.artin_galois_eventually_lem_124 c χ) y
    rw [h0, sub_zero, convex_measure_eq_lem_500, L.convex_measure_le_lem_2888] at this
    exact this.trans (mul_le_mul hm hy dist_nonneg ((convex_measure_eq_zero_lem_728 _).trans hm))
  have drop := L.convex_measure_le_lem_4274 hν hR hχ h_step_hyp_19986 fin h_ne_hyp_48
  have low : -(m * β) - tensorLiouvilleDef_126 χ h_poly_hyp_58 ≤ 𝔼 i, (tensorLiouvilleDef_126 (L.artin_galois_eventually_lem_124 (ν i) χ) (L.artin_galois_eventually_lem_124 (ν i) h_poly_hyp_58) - tensorLiouvilleDef_126 χ h_poly_hyp_58) :=
    Finset.le_expect Finset.univ_nonempty fun i _ => by linarith [(abs_le.1 (small _ _ (hx i) (matrix_linear_eq_zero_lem_1342 i))).1]
  linarith [L.convex_measure_le_lem_974 c₀ χ h_poly_hyp_58, (abs_le.1 (small _ _ hx₀ h_step_hyp_53382)).2]

end PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1308
