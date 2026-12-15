module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618CoreArithmeticEqPart3
public import Proofs.ArtinGalois.CombinatoricsGraphNs618SumLeLog
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureNs250Part2
public import Proofs.ArtinGalois.CombinatoricsGraphNs618CoreArithmeticPrimePart2
public import Proofs.ConvexMeasure.ConvexMeasureNs878ConeAbelianHeightsMem
public import Proofs.ConvexMeasure.MatrixLinearNs370OrderConvexMeasureLePart2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace AnalyticZeroFree.Field.Quantitative
open PlacedTensorLiouville CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs370 AnalyticZeroFree.Field


namespace ArtinGaloisNs224

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem artin_galois_prop_lem_740 {R : Type} [CommRing R] {M : CoreArithmeticNs170 R} {𝒰 𝒱 : Set (M.Sub Unit)} (h𝒰 : 𝒰 ⊆ 𝒱) {ι : Type}
    [Fintype ι] {S : M.Sub ι} (hS : CoreArithmeticNs170.ConvexMeasureNs104 𝒰 ι S) : CoreArithmeticNs170.ConvexMeasureNs104 𝒱 ι S := by
  induction hS with
  | gen hU => exact .gen (h𝒰 hU)
  | bot ι => exact .bot ι
  | inf _ _ ih1 ih2 => exact .inf ih1 ih2
  | sup _ _ ih1 ih2 => exact .sup ih1 ih2
  | map t _ ih => exact .map t ih
  | comap t _ ih => exact .comap t ih

theorem artin_galois_eq_lem_2236 (h : Ext L) {y : h.W.M.F} (hy : h.ConvexMeasureReductionNs2 y) : ∃ I : Finset CombinatoricsGraphNs16, ConvexMeasureConeNs26 I y := by
  classical
  let f : h.W.M.Sub Unit → Finset CombinatoricsGraphNs16 := fun S =>
    if hS : h.W.ConvexMeasureNs104 S then (convex_measure_exists_lem_498 (W := h.W) hS).choose else ∅
  refine ⟨hy.1.toFinset.biUnion f, convex_measure_prop_lem_890 fun t => ConvexMeasureNs826.convex_measure_mem_lem_376 ?_⟩
  have hw : h.W.ConvexMeasureNs104 (y.step t) := hy.2 t
  have hf : CoreArithmeticNs170.ConvexMeasureNs104 (convexMeasureDef_138 ConvexMeasureNs406.CombinatoricsGraphNs34 h.W.F (f (y.step t))) Unit (y.step t) := by
    simp only [f, hw, ↓reduceDIte]; exact (convex_measure_exists_lem_498 (W := h.W) hw).choose_spec
  exact artin_galois_prop_lem_740 (disjoint_mem_lem_4 (W := h.W) (Finset.subset_biUnion_of_mem f
    (hy.1.mem_toFinset.mpr ⟨t, rfl⟩))) hf

theorem log_exists_lem_30 (w : CombinatoricsGraphNs232 L) {x : w.W.M.F} (hx : ConvexMeasureConeNs14 x) {R D ε' δ : ℝ}
    (hy : ∃ y₀, w.IsRat y₀ R D ∧ dist y₀ x ≤ ε') (hR : 1 ≤ R) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ y₁, w.IsRat y₁ (w.artinGaloisDef_1328 * R) (D + w.artinGaloisDef_1328 * R * Real.log (2 * R / δ)) ∧
      dist y₁ x ≤ (w.artinGaloisDef_1328 + 1) * ε' + δ ∧ norm_integral_eq_of_measurable_lem (absDef_564 y₁) ≤ δ := by
  obtain ⟨y₀, hyR, h_step_hyp_37684⟩ := hy
  obtain ⟨I, hI⟩ := artin_galois_eq_lem_2236 w.toExt hyR.fin
  obtain ⟨y₁, J, -, -, h_le_hyp_15392, h_step_hyp_30480, h_ne_hyp_374, -⟩ := w.val_fld_6436.val_fld_1874 y₀ R D δ I ∅ hyR hI hR hδ hδ1
  refine ⟨y₁, h_le_hyp_15392, ?_, h_ne_hyp_374⟩
  have hc : (0 : ℝ) ≤ w.artinGaloisDef_1328 := by linarith [w.val_fld_6436.hundred]
  have hx0 : absDef_564 x = 0 := (PlacedTensorLiouville.MatrixLinearNs370.convex_measure_iff_lem_368 x).1 hx
  have hp : norm_integral_eq_of_measurable_lem (absDef_564 y₀) ≤ ε' := by
    have h0 := ConvexMeasureNs1908.convex_measure_le_lem_900 y₀ x
    rw [hx0, convex_measure_iff_lem_362, zero_add] at h0
    exact h0.trans h_step_hyp_37684
  calc dist y₁ x ≤ dist y₁ y₀ + dist y₀ x := dist_triangle _ _ _
    _ ≤ (w.artinGaloisDef_1328 * norm_integral_eq_of_measurable_lem (absDef_564 y₀) + δ) + ε' := add_le_add h_step_hyp_30480 h_step_hyp_37684
    _ ≤ (w.artinGaloisDef_1328 + 1) * ε' + δ := by nlinarith [mul_le_mul_of_nonneg_left hp hc]

def artinGaloisDef_642 (h : ConvexMeasureReductionNs L) (ν : h.ConvexMeasureNs) (g : SchemesCurvesNs400 CombinatoricsGraphNs16) : h.ConvexMeasureNs :=
  ⟨ν.supp, fun p => (h.polynomial_rings_eq_of_mvpoly_poly_lem_238 p).convexMeasureDef_598 g (ν.n p), fun p => ((h.polynomial_rings_eq_of_mvpoly_poly_lem_238 p).convex_measure_eq_lem_7024 g (ν.n p).pt.2).trans (ν.convex_measure_eq_lem_7024 p)⟩

theorem artin_galois_eq_lem_4448 (h : ConvexMeasureReductionNs L) (ν : h.ConvexMeasureNs) (g : SchemesCurvesNs400 CombinatoricsGraphNs16) {y : h.W.M.F} (hy : h.ConvexMeasureReductionNs2 y) :
    h.logSumDef_14 (artinGaloisDef_642 h ν g) (h.W.matrix_linear_eq_lem_120 g y) = h.logSumDef_14 ν y := by
  unfold ConvexMeasureReductionNs.logSumDef_14
  rw [Ext.convex_measure_eq_lem_6412 h.toExt g hy]
  refine congrArg (h.height_2 y - ·) (Finset.sum_congr rfl fun p _ => ?_)
  exact congrArg (h.galoisLogCardDef p * ·) (ConvexMeasureReductionNs.core_arithmetic_eq_lem_3396 h p g y (ν.n p))

end ArtinGaloisNs224

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : CombinatoricsGraphNs232 L)

theorem tendstoCardNcardDef (hI : IsArtinGaloisEqPred1330 w.toConvexMeasureReductionNs) {Γ h_step_hyp_2262 : Type} [Fintype Γ] [Fintype h_step_hyp_2262] (Θ : CoreArithmeticNs226 L → Type)
    [∀ p, Fintype (Θ p)] [∀ p, Nonempty (Θ p)] (Ps : Finset (CoreArithmeticNs226 L))
    (IsAbelianHeightsLtPred32 : (towerBound → Γ) → w.W.M.F) (h_coeff_hyp_82 : Eqv IsAbelianHeightsLtPred32) (h_ne_zero_hyp_1232 : ∀ X, MatrixLinearNs1134 X → ConvexMeasureConeNs14 (IsAbelianHeightsLtPred32 X))
    {R D ε' ζ δ : ℝ} (hR : 1 ≤ R) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hy₀ : ∀ X, MatrixLinearNs1134 X → ∃ y₀, w.IsRat y₀ R D ∧ dist y₀ (IsAbelianHeightsLtPred32 X) ≤ ε') (hζ : ∀ X, MatrixLinearNs1134 X → norm_integral_eq_of_measurable_lem (IsAbelianHeightsLtPred32 X) ≤ ζ)
    (t : CoreArithmeticNs226 L → (towerBound → Γ × h_step_hyp_2262) → w.W.M.F) (ht : ∀ p, ConvexMeasureStruct116 (t p))
    (htp : ∀ p E, MatrixLinearNs1134 E → CoreArithmeticNs3832 w.toConvexMeasureReductionNs (t p E))
    (r : (p : CoreArithmeticNs226 L) → (towerBound → Θ p) → w.W.M.F) (hr : ∀ p, Eqv (r p))
    (hr0 : ∀ p G, MatrixLinearNs1134 G → ConvexMeasureConeNs14 (r p G)) (γ ϱ : CoreArithmeticNs226 L → ℝ)
    (hγ : ∀ p ∈ Ps, ∀ (X : towerBound → Γ) (Rx : towerBound → h_step_hyp_2262) (G : towerBound → Θ p), MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 X Rx) G) →
      γ p ≤ (w.norm_iff_lem p).b (IsAbelianHeightsLtPred32 X) ((w.norm_iff_lem p).nu_2 (t p (mvpoly_poly_eq_lem_28 X Rx) ⊞₂ r p G)))
    (h_lt_hyp_82 : ∀ p ∈ Ps, ∀ (X : towerBound → Γ) (Rx : towerBound → h_step_hyp_2262) (G : towerBound → Θ p), MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 X Rx) G) →
      norm_integral_eq_of_measurable_lem (t p (mvpoly_poly_eq_lem_28 X Rx) ⊞₂ r p G) ≤ ϱ p ∧ norm_integral_eq_of_measurable_lem (r p G) ≤ ϱ p)
    {N : ℕ} (hN : 1 ≤ N) (CombinatoricsGraphNs270 : Fin N → towerBound → Γ) (h_step_hyp_18274 : Fin N → towerBound → h_step_hyp_2262)
    (hU : MatrixLinearNs1134 fun ω i => (CombinatoricsGraphNs270 i ω, h_step_hyp_18274 i ω)) (ν : w.ConvexMeasureNs) (hν : ν.supp = Ps)
    (h_lt_hyp_1986 : ∀ p ∈ Ps, ν.n p = (w.norm_iff_lem p).nu_2 (core_arithmetic_prop_lem_1546 Finset.univ fun i => t p (mvpoly_poly_eq_lem_28 (CombinatoricsGraphNs270 i) (h_step_hyp_18274 i)))) :
    let ε'' : ℝ := (w.artinGaloisDef_1328 + 1) * ε' + δ
    let S : ℝ := N * (w.artinGaloisDef_1328 * R + 2)
    let matrix_linear_le_lem_536 : ℝ := 2 * N * w.artinGaloisDef_1328 * S * Real.log (2 * S / δ)
    ∃ y : w.W.M.F, w.IsRat y (2 * S) (N * D + matrix_linear_le_lem_536) ∧
      dist y (core_arithmetic_prop_lem_1546 Finset.univ fun i => IsAbelianHeightsLtPred32 (CombinatoricsGraphNs270 i)) ≤ √N * ε'' + 5 * N * δ ∧
      w.logSumDef_14 ν y ≤ N * D - ∑ p ∈ Ps, w.galoisLogCardDef p *
        (N * (γ p - ε'' * ϱ p) - (√N * (ζ + ε'') + 32 * N ^ 2 * δ) * ϱ p) + matrix_linear_le_lem_536 := by
  intro ε'' S matrix_linear_le_lem_536
  have hc : (100 : ℝ) ≤ w.artinGaloisDef_1328 := w.val_fld_6436.hundred
  have hR₁ : 1 ≤ w.artinGaloisDef_1328 * R := by nlinarith
  have hy₁ : ∀ X, MatrixLinearNs1134 X → ∃ y₁, w.IsRat y₁ (w.artinGaloisDef_1328 * R) (D + w.artinGaloisDef_1328 * R * Real.log (2 * R / δ)) ∧
      dist y₁ (IsAbelianHeightsLtPred32 X) ≤ ε'' ∧ norm_integral_eq_of_measurable_lem (absDef_564 y₁) ≤ δ :=
    fun X hX => ArtinGaloisNs224.log_exists_lem_30 w (h_ne_zero_hyp_1232 X hX) (hy₀ X hX) hR hδ hδ1
  obtain ⟨h_step_hyp_61630, h_finite_hyp_74⟩ := (convex_measure_iff_lem_316 (E := fun i => mvpoly_poly_eq_lem_28 (CombinatoricsGraphNs270 i) (h_step_hyp_18274 i))).mp hU
  obtain ⟨g, I, hId, hIn⟩ := h_finite_hyp_74.disjoint_exists_lem_48
  have hU' : MatrixLinearNs1134 fun ω i => (convex_measure_eq_lem_1760 g (CombinatoricsGraphNs270 i) ω, convex_measure_eq_lem_1760 g (h_step_hyp_18274 i) ω) := hU.convex_measure_eq_lem_1760 g
  have h_mem_hyp_4140 : ∀ p ∈ Ps, (ArtinGaloisNs224.artinGaloisDef_642 w.toConvexMeasureReductionNs ν g).n p =
      (w.norm_iff_lem p).nu_2 (core_arithmetic_prop_lem_1546 Finset.univ fun i => t p (mvpoly_poly_eq_lem_28 (convex_measure_eq_lem_1760 g (CombinatoricsGraphNs270 i)) (convex_measure_eq_lem_1760 g (h_step_hyp_18274 i)))) := by
    intro p hp
    show (w.polynomial_rings_eq_of_mvpoly_poly_lem_238 p).convexMeasureDef_598 g (ν.n p) = _
    rw [h_lt_hyp_1986 p hp, ← ConvexMeasureReductionNs.artin_galois_eq_lem_2948, ← ConvexMeasureNs210.convex_measure_eq_lem_14, abs_eq_lem_178]
    congr 2
    funext i
    exact (ht p).eqv g _ (h_step_hyp_61630 i)
  obtain ⟨y', h_step_hyp_57738, h_step_hyp_39178, h_step_hyp_46788⟩ := core_arithmetic_prop_of_prime_lem_50 w hI Θ Ps IsAbelianHeightsLtPred32 h_coeff_hyp_82 h_ne_zero_hyp_1232 hR₁ hδ hδ1 hy₁ hζ t ht htp r hr hr0 γ ϱ
    hγ h_lt_hyp_82 hN (fun i => convex_measure_eq_lem_1760 g (CombinatoricsGraphNs270 i)) (fun i => convex_measure_eq_lem_1760 g (h_step_hyp_18274 i)) hU' I hIn hId (ArtinGaloisNs224.artinGaloisDef_642 w.toConvexMeasureReductionNs ν g) hν h_mem_hyp_4140
  have val_fld_4070 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hS : S = N * (w.artinGaloisDef_1328 * R + 2) := rfl
  have hRS : R ≤ S := by rw [hS]; nlinarith
  have h_log_le_hyp_998 : 0 ≤ Real.log (2 * R / δ) := Real.log_nonneg (by rw [le_div_iff₀ hδ]; linarith)
  have diff_on_diff_exists_lem_8 : Real.log (2 * R / δ) ≤ Real.log (2 * S / δ) :=
    Real.log_le_log (by positivity) (div_le_div_of_nonneg_right (by linarith) hδ.le)
  have matrix_linear_mem_of_ideal_lem_42 : N * (w.artinGaloisDef_1328 * R * Real.log (2 * R / δ)) ≤ N * w.artinGaloisDef_1328 * S * Real.log (2 * S / δ) := by
    have h1 : w.artinGaloisDef_1328 * R * Real.log (2 * R / δ) ≤ w.artinGaloisDef_1328 * S * Real.log (2 * S / δ) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hRS (by linarith)) diff_on_diff_exists_lem_8 h_log_le_hyp_998 (by nlinarith)
    nlinarith
  have ideal_iff_lem_88 : matrix_linear_le_lem_536 = 2 * (N * w.artinGaloisDef_1328 * S * Real.log (2 * S / δ)) := by
    show 2 * N * w.artinGaloisDef_1328 * S * Real.log (2 * S / δ) = _; ring
  rw [hS] at matrix_linear_mem_of_ideal_lem_42 ideal_iff_lem_88
  have h_step_hyp_13528 : w.IsRat y' (2 * S) (N * D + matrix_linear_le_lem_536) := h_step_hyp_57738.mono le_rfl (by rw [ideal_iff_lem_88]; linarith)
  refine ⟨g⁻¹ • y', by rw [ConvexMeasureNs210.convex_measure_eq_lem_14]; exact h_step_hyp_13528.matrix_linear_eq_lem_120 g⁻¹, ?_, ?_⟩
  · have hB : g • core_arithmetic_prop_lem_1546 Finset.univ (fun i => IsAbelianHeightsLtPred32 (CombinatoricsGraphNs270 i)) = core_arithmetic_prop_lem_1546 Finset.univ fun i => IsAbelianHeightsLtPred32 (convex_measure_eq_lem_1760 g (CombinatoricsGraphNs270 i)) := by
      rw [abs_eq_lem_178]
      congr 1
      funext i
      exact h_coeff_hyp_82 g (CombinatoricsGraphNs270 i) (convex_measure_iff_lem_102.mp (h_step_hyp_61630 i)).1
    rw [← dist_smul g, smul_inv_smul, hB]
    exact h_step_hyp_39178
  · have hfin : w.ConvexMeasureReductionNs2 (g⁻¹ • y') := by rw [ConvexMeasureNs210.convex_measure_eq_lem_14]; exact (h_step_hyp_57738.matrix_linear_eq_lem_120 g⁻¹).fin
    have he := ArtinGaloisNs224.artin_galois_eq_lem_4448              w.toConvexMeasureReductionNs ν g hfin
    rw [← ConvexMeasureNs210.convex_measure_eq_lem_14, smul_inv_smul]   at he
    change w.toConvexMeasureReductionNs.logSumDef_14 ν (g⁻¹ • y') ≤ _
    rw [← he]
    rw [ideal_iff_lem_88]
    linarith

end AnalyticZeroFree.Field.Quantitative
