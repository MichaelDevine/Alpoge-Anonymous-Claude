module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618Zmod96
public import Proofs.ArtinGalois.CombinatoricsGraphNs618CoreArithmeticNs3832
public import Proofs.ArtinGalois.CombinatoricsGraphNs618MatrixLinearEqPart8
public import Proofs.ConvexMeasure.MatrixLinearNs370ConeConvexMeasureConePart3
public import Proofs.ConvexMeasure.MatrixLinearNs370DefsTowerBound
public import Proofs.TensorLiouville.PlacedTensorLiouvilleCoreArithmetic2634
public import Proofs.CoreArithmetic.MatrixLinearNs1402CoreArithmeticLe
public import Proofs.ArtinGalois.CombinatoricsGraphNs618Ne10
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisLePart50
public import Proofs.ArtinGalois.CombinatoricsGraphNs618LogLe656
public import Proofs.ArtinGalois.CombinatoricsGraphNs618LogCardSum
public import Proofs.CoreArithmetic.MatrixLinearNs1402LogLe1558
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart82
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisLePart47
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618IntegrableLe2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleAbelianHeightsMemPart2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleMetricConvexMeasureEqPart2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleSumIntegralMemPart2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureIffPart5

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace AnalyticZeroFree.Field.Quantitative.MatrixLinearNs1402
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.CoreArithmeticNs3666 AnalyticZeroFree.Field

namespace ArtinGaloisNs1832
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : ConvexMeasureReductionNs L)

theorem mono_abs_le_lem_24 {𝔏 : Type} [CoreArithmeticExtendNs4 𝔏] {y : FilteredRingGrading 𝔏} {δ R S : ℝ} (hy : ConvexMeasureNs1194 y δ R) (hRS : R ≤ S) :
    ConvexMeasureNs1194 y δ S := by
  obtain ⟨h1, h2, h3⟩ := hy
  refine ⟨h1, top_unique ?_, fun a ha => h3 a (lt_of_le_of_lt hRS ha)⟩
  rw [← h2]
  exact y.anti (neg_le_neg hRS)

theorem log_le_lem_656 (p : CoreArithmeticNs226 L) : 0 ≤ h.galoisLogCardDef p :=
  div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)

theorem galois_exists_lem_4 {u v : h.W.M.F} (core_arithmetic_eq_lem_15176 : ConvexMeasureConeNs14 v) : norm_integral_eq_of_measurable_lem (absDef_564 u) ≤ dist u v := by
  have hl := (CoreArithmeticNs176.convex_measure_exists_lem_332 ((closed_abs_eq_lem (X := h.W.M.F)).1.convex_measure_eq_of_closed_lem (closed_abs_eq_lem (X := h.W.M.F)).2)).dist_le_mul u v
  have h0 : absDef_564 v = 0 := (convex_measure_iff_lem_368 v).mp core_arithmetic_eq_lem_15176
  unfold norm_integral_eq_of_measurable_lem
  rw [← h0]
  simpa [absDef_564] using hl

theorem convex_measure_le_lem_1508 (x y : h.W.M.F) : norm_integral_eq_of_measurable_lem (x ⊞₂ y) ≤ norm_integral_eq_of_measurable_lem x + norm_integral_eq_of_measurable_lem y := by
  have := convex_measure_eq_lem_7224 x y (0 : h.W.M.F) 0
  simpa only [norm_integral_eq_of_measurable_lem, convex_measure_eq_lem_2852] using this

open Classical in
theorem sum_le_lem_1016 (ν : h.ConvexMeasureNs) (s : Finset (CoreArithmeticNs226 L)) (u u' : h.W.M.F) {D : ℝ} (hD : dist u u' ≤ D) :
    ∑ p ∈ s, h.galoisLogCardDef p * (h.norm_iff_lem p).b u (ν.n p) ≤
      ∑ p ∈ s, h.galoisLogCardDef p * (h.norm_iff_lem p).b u' (ν.n p) + D * ∑ p ∈ s, h.galoisLogCardDef p * dist (ν.n p) Chain2.o := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun p _ => ?_
  have h1 := le_abs_self ((h.norm_iff_lem p).b u (ν.n p) - (h.norm_iff_lem p).b u' (ν.n p))
  have h2 := abs_le_lem_290 h p u u' (ν.convex_measure_eq_lem_7024 p)
  have h3 : dist u u' * dist (ν.n p) Chain2.o ≤ D * dist (ν.n p) Chain2.o :=
    mul_le_mul_of_nonneg_right hD dist_nonneg
  have h4 : (h.norm_iff_lem p).b u (ν.n p) ≤ (h.norm_iff_lem p).b u' (ν.n p) + D * dist (ν.n p) Chain2.o := by linarith
  calc h.galoisLogCardDef p * (h.norm_iff_lem p).b u (ν.n p)
      ≤ h.galoisLogCardDef p * ((h.norm_iff_lem p).b u' (ν.n p) + D * dist (ν.n p) Chain2.o) :=
        mul_le_mul_of_nonneg_left h4 (log_le_lem_656 h p)
    _ = h.galoisLogCardDef p * (h.norm_iff_lem p).b u' (ν.n p) + D * (h.galoisLogCardDef p * dist (ν.n p) Chain2.o) := by ring

end ArtinGaloisNs1832

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : ConvexMeasureReductionNs L)

set_option maxHeartbeats 800000 in
open Classical in
theorem artin_galois_prop_of_disjoint_lem_6 {artinGaloisDef_1328 : ℝ} {m0 : ℕ} (hL : CoreArithmeticNs134 h artinGaloisDef_1328 m0) {Γ Δ : Type} {W₀ : towerBound → Γ} {Z : towerBound → Δ}
    (hW : Loc W₀) (IsConvexMeasureExistsPred82 : Loc Z) (val_fld_454 : Indep W₀ Z) {I₀ J₀ : Finset CombinatoricsGraphNs16}
    (h_step_hyp_44304 : DependsOn W₀ (I₀ : Set CombinatoricsGraphNs16)) (h_step_hyp_49800 : DependsOn Z (J₀ : Set CombinatoricsGraphNs16)) (hIJ : Disjoint I₀ J₀) (ν : h.ConvexMeasureNs) {P₁ P₂ : Finset (CoreArithmeticNs226 L)}
    (hdisj : Disjoint P₁ P₂) (hsupp : ν.supp = P₁ ∪ P₂) (t : CoreArithmeticNs226 L → h.W.M.F)
    (hn : ∀ p ∈ ν.supp, ν.n p = (h.norm_iff_lem p).nu_2 (t p))
    (ht : ∀ p ∈ ν.supp, ConvexMeasureConeNs14 (t p) ∧ CoreArithmeticNs3832 h (t p) ∧ ConvexMeasureConeNs2 W₀ (t p))
    {F' : h.W.M.F} {a ρ : ℝ≥0} (hP₂ : ∀ p ∈ P₂, t p = a • F') (h_mvpoly_poly_hyp_30 : F'.integrable_integral_eq_of_tendsto_lem = 0) (h_step_hyp_52812 : ConvexMeasureConeNs14 F')
    (h_step_hyp_48832 : ConvexMeasureConeNs2 W₀ F') {Λ : ℝ} (hΛ : norm_integral_eq_of_measurable_lem F' ≤ Λ)
    {y ŷ S : h.W.M.F} {R B B₁ E U κ : ℝ} (hy : h.IsRat y R B) (hyf : IsConvexMeasureExistsPred128 y) (h_le_hyp_14102 : dist y ŷ ≤ E)
    (h_step_hyp_40512 : ConvexMeasureConeNs14 ŷ) (h_step_hyp_25140 : ŷ.integrable_integral_eq_of_tendsto_lem = 0) (h_step_hyp_60402 : ConvexMeasureConeNs2 W₀ ŷ) (hU : h.logSumDef_14 ν y ≤ U)
    (h_le_hyp_9800 : ConvexMeasureConeNs14 S) (hS0 : S.integrable_integral_eq_of_tendsto_lem = 0) (h_le_hyp_5150 : ConvexMeasureConeNs2 Z S)
    (h_sum_hyp_320 : ∃ S₁ : h.W.M.F, h.IsRat S₁ R B ∧ IsConvexMeasureExistsPred128 S₁ ∧ dist S₁ S ≤ κ)
    (hFa : ∃ f : h.W.M.F, h.IsRat f R B₁ ∧ IsConvexMeasureExistsPred128 f ∧ dist f (ρ • F') ≤ κ)
    (hR : 1 ≤ R) (hB : 0 ≤ B) (hB₁ : 0 ≤ B₁) (hE : 0 ≤ E) (hκ : 0 < κ) (h_le_hyp_2576 : κ ≤ 1) (hρ : 0 < ρ) :
    0 ≤ U + B₁ + ∑ p ∈ P₁, h.galoisLogCardDef p * (h.norm_iff_lem p).b (ŷ ⊞₂ S) (ν.n p) +
      ∑ p ∈ P₂, h.galoisLogCardDef p * (a * (tensorLiouvilleDef_126 (ŷ ⊞₂ S) F' + norm_integral_eq_of_measurable_lem (ŷ ⊞₂ S) ^ 2 / (2 * ρ))) +
      100 * artinGaloisDef_1328 ^ 3 * R * Real.log (100 * artinGaloisDef_1328 * R * (B + B₁ + 3) / κ) ^ 2 +
      10 * artinGaloisDef_1328 * (E + κ) * h.logSumDef_12 ν := by
  obtain ⟨S₁, hS₁, h_step_hyp_7980, h_eq_hyp_6340⟩ := h_sum_hyp_320
  obtain ⟨f, hf, hff, h_mem_hyp_1680⟩ := hFa
  have hc : 100 ≤ artinGaloisDef_1328 := hL.hundred
  have hc0 : 0 ≤ artinGaloisDef_1328 := by linarith
  obtain ⟨δ, h_step_hyp_59250⟩ : ∃ δ : ℝ, δ = κ / (10 * (B + B₁ + 3)) := ⟨_, rfl⟩
  have hX : 0 < 10 * (B + B₁ + 3) := by linarith
  have hδ : 0 < δ := h_step_hyp_59250 ▸ div_pos hκ hX
  have h_step_hyp_6622 : δ * (10 * (B + B₁ + 3)) = κ := by rw [h_step_hyp_59250]; field_simp
  have h_step_hyp_25952 : 30 * δ ≤ κ := by nlinarith
  have hδ1 : δ ≤ 1 := by linarith
  have h_step_hyp_56482 : δ ≤ κ / (B + 3) := by rw [le_div_iff₀ (by linarith)]; nlinarith
  have h_mem_hyp_1182 : 6 * δ ≤ κ / (B + 3) := by rw [le_div_iff₀ (by linarith)]; nlinarith
  have hcR : R ≤ artinGaloisDef_1328 * R := by nlinarith
  obtain ⟨g, g', I, J, hIJ', h_mem_hyp_906, h_lt_hyp_1028, h_step_hyp_15764, hIf, h_step_hyp_21432⟩ := val_ne_lem_10 h h_step_hyp_44304 h_step_hyp_49800 hIJ hyf hff h_step_hyp_7980
  have hy' := artin_galois_mem_lem_1204 h hy g
  have hf' := artin_galois_mem_lem_1204 h hf g
  have h_le_hyp_9340 := artin_galois_mem_lem_1204 h hS₁ g'
  obtain ⟨y₁, matrixDef_326, h_mvpoly_poly_le_hyp_6, polynomial_rings_eq_lem_7266, my, h_step_hyp_26154, polynomial_rings_eq_of_mvpoly_poly_lem_1356, matrix_exists_lem_224, -, h_step_hyp_62104⟩ := artin_galois_le_of_log_disjoint_lem h hL (I₀ := J) hy' h_step_hyp_15764 hδ hδ1 hR
  obtain ⟨f₁, matrixLinearDef_602, h_ne_zero_hyp_1870, artin_galois_prop_of_ideal_lem_22, supp_coeff_eq_lem_2, h_step_hyp_31062, pf, polynomial_rings_prop_lem_664, htf, -⟩ := artin_galois_le_of_log_disjoint_lem h hL (I₀ := J) hf' hIf hδ hδ1 hR
  obtain ⟨S₀, h_step_hyp_50798, h_step_hyp_2312, h_step_hyp_31880, h_step_hyp_30344, h_step_hyp_48570⟩ :=
    ArtinGaloisNs1232.artin_galois_le_lem_700 h.toExt (R' := R + 2) hδ h_le_hyp_9340.fin h_le_hyp_9340.range (by linarith) h_step_hyp_21432
  have h_disjoint_hyp_20 : Disjoint (I ∪ matrixDef_326 ∪ matrixLinearDef_602) J :=
    Finset.disjoint_union_left.2 ⟨Finset.disjoint_union_left.2 ⟨hIJ', h_mvpoly_poly_le_hyp_6⟩, h_ne_zero_hyp_1870⟩
  obtain ⟨MatrixLinearNs1282, h_step_hyp_52978, h_step_hyp_40782, ⟨val_fld_1388, h_step_hyp_19952, h_step_hyp_40812⟩, h_step_hyp_15944, -, h_le_hyp_12408⟩ :=
    hL.val_fld_2278 S₀ (2 * artinGaloisDef_1328 * R + 4) B κ δ J (I ∪ matrixDef_326 ∪ matrixLinearDef_602) h_step_hyp_50798 (ArtinGaloisNs1832.mono_abs_le_lem_24 h_step_hyp_2312 (by linarith))
      h_step_hyp_31880 (h_step_hyp_30344.trans h_le_hyp_9340.ht) h_disjoint_hyp_20 (by linarith) hB hκ h_le_hyp_2576 hδ h_step_hyp_56482
  have h_step_hyp_19712 : ConvexMeasureConeNs26 (I ∪ matrixDef_326 ∪ matrixLinearDef_602) y₁ :=
    h_step_hyp_26154.mono (by intro a ha; simp only [Finset.mem_union] at ha ⊢; tauto)
  have h_step_hyp_17140 : ConvexMeasureConeNs26 (I ∪ matrixDef_326 ∪ matrixLinearDef_602) f₁ :=
    h_step_hyp_31062.mono (by intro a ha; simp only [Finset.mem_union] at ha ⊢; tauto)
  have hxI : ConvexMeasureConeNs26 (I ∪ matrixDef_326 ∪ matrixLinearDef_602) (y₁ ⊞₂ f₁) := (closed_disjoint_abs_exists_lem _).1.box _ h_step_hyp_19712 _ h_step_hyp_17140
  have fx : h.ConvexMeasureReductionNs2 (y₁ ⊞₂ f₁) := h.toExt.abs_le_lem_2318 polynomial_rings_eq_lem_7266 artin_galois_prop_of_ideal_lem_22
  have IsMatrixLinearLePred76 : ConvexMeasureNs1194 (y₁ ⊞₂ f₁) δ (2 * artinGaloisDef_1328 * R + 4) := by
    have := ConvexMeasureNs1194.box hδ my supp_coeff_eq_lem_2
    rwa [show artinGaloisDef_1328 * R + 2 + (artinGaloisDef_1328 * R + 2) = 2 * artinGaloisDef_1328 * R + 4 by ring] at this
  have polynomialRingsDef_452 : norm_integral_eq_of_measurable_lem (absDef_564 (y₁ ⊞₂ f₁)) ≤ κ / (B + 3) := by
    rw [(h.toExt.artin_galois_eq_lem_348 y₁ f₁ 0 1).2.1]
    linarith [ArtinGaloisNs1832.convex_measure_le_lem_1508 h (absDef_564 y₁) (absDef_564 f₁)]
  have h_eq_hyp_2590 := h_le_hyp_12408 (y₁ ⊞₂ f₁) fx IsMatrixLinearLePred76 hxI polynomialRingsDef_452
  have mvpoly_poly_tot_deg_le_lem_206 : (MatrixLinearNs1282 ⊞₂ y₁) ⊞₂ f₁ = MatrixLinearNs1282 ⊞₂ (y₁ ⊞₂ f₁) := by
    have h0 : ConvexMeasureConeNs26 val_fld_1388 (0 : h.W.M.F) := fun g _ _ _ => convex_measure_eq_zero_lem_972 g
    have := (h.toExt.artin_galois_prop_lem_18 val_fld_1388 (I ∪ matrixDef_326 ∪ matrixLinearDef_602) h_step_hyp_40812 MatrixLinearNs1282 0 y₁ f₁ h_step_hyp_19952 h0 h_step_hyp_19712 h_step_hyp_17140).1
    simpa only [convex_measure_eq_lem_2438, convex_measure_eq_lem_2852] using this
  have hchain := log_card_sum_le_lem h hL ν hdisj hsupp
    (m := artinGaloisDef_1328 + artinGaloisDef_1328 * (2 * artinGaloisDef_1328 * R + 4) * Real.log (2 * (2 * artinGaloisDef_1328 * R + 4) / δ) ^ 2)
    (R₁ := 4 * artinGaloisDef_1328 * R + 10) hδ (by linarith) h_step_hyp_52978 polynomial_rings_eq_lem_7266 artin_galois_prop_of_ideal_lem_22 (h.toExt.abs_le_lem_2318 h_step_hyp_52978 polynomial_rings_eq_lem_7266)
    (ArtinGaloisNs1832.mono_abs_le_lem_24 h_step_hyp_40782 (by linarith)) (ArtinGaloisNs1832.mono_abs_le_lem_24 my (by linarith))
    (ArtinGaloisNs1832.mono_abs_le_lem_24 supp_coeff_eq_lem_2 (by linarith))
    (ArtinGaloisNs1832.mono_abs_le_lem_24 (ConvexMeasureNs1194.box hδ h_step_hyp_40782 my) (by linarith)) (by rw [mvpoly_poly_tot_deg_le_lem_206]; linarith)
  have h_step_hyp_10018 : g • ŷ = ŷ := h_step_hyp_60402 g h_mem_hyp_906
  have h_step_hyp_2866 : g' • S = S := h_le_hyp_5150 g' h_lt_hyp_1028
  have constantH : g • (ρ • F') = ρ • F' := by rw [smul_comm, h_step_hyp_48832 g h_mem_hyp_906]
  have h_step_hyp_49146 : norm_integral_eq_of_measurable_lem (absDef_564 y) ≤ E := (ArtinGaloisNs1832.galois_exists_lem_4 h h_step_hyp_40512).trans h_le_hyp_14102
  have h_step_hyp_29366 : norm_integral_eq_of_measurable_lem (absDef_564 (g • y)) ≤ E := by rw [(convex_measure_eq_lem_3160 g y).1]; exact h_step_hyp_49146
  have h_le_hyp_12874 : ConvexMeasureConeNs14 (ρ • F') := h_step_hyp_52812.smul ρ
  have mvpoly_poly_tot_deg_exists_lem_6 : norm_integral_eq_of_measurable_lem (absDef_564 f) ≤ κ := (ArtinGaloisNs1832.galois_exists_lem_4 h h_le_hyp_12874).trans h_mem_hyp_1680
  have h_step_hyp_28040 : norm_integral_eq_of_measurable_lem (absDef_564 (g • f)) ≤ κ := by rw [(convex_measure_eq_lem_3160 g f).1]; exact mvpoly_poly_tot_deg_exists_lem_6
  have h_le_hyp_8018 : dist MatrixLinearNs1282 S ≤ 2 * κ + 2 * δ := by
    have e : dist (g' • S₁) S = dist S₁ S := by
      calc dist (g' • S₁) S = dist (g' • S₁) (g' • S) := by rw [h_step_hyp_2866]
        _ = dist S₁ S := dist_smul _ _ _
    linarith [dist_triangle MatrixLinearNs1282 S₀ S, dist_triangle S₀ (g' • S₁) S]
  have h_le_hyp_13110 : dist y₁ ŷ ≤ (artinGaloisDef_1328 + 1) * E + 3 * δ := by
    have e : dist (g • y) ŷ = dist y ŷ := by
      calc dist (g • y) ŷ = dist (g • y) (g • ŷ) := by rw [h_step_hyp_10018]
        _ = dist y ŷ := dist_smul _ _ _
    linarith [dist_triangle y₁ (g • y) ŷ, mul_le_mul_of_nonneg_left h_step_hyp_29366 hc0]
  have h_step_hyp_43396 : dist f₁ (ρ • F') ≤ (artinGaloisDef_1328 + 1) * κ + 3 * δ := by
    have e : dist (g • f) (ρ • F') = dist f (ρ • F') := by
      calc dist (g • f) (ρ • F') = dist (g • f) (g • (ρ • F')) := by rw [constantH]
        _ = dist f (ρ • F') := dist_smul _ _ _
    linarith [dist_triangle f₁ (g • f) (ρ • F'), mul_le_mul_of_nonneg_left h_step_hyp_28040 hc0]
  have h_step_hyp_27918 : dist (MatrixLinearNs1282 ⊞₂ y₁) (ŷ ⊞₂ S) ≤ (2 * κ + 2 * δ) + ((artinGaloisDef_1328 + 1) * E + 3 * δ) := by
    rw [convex_measure_eq_lem_5090 ŷ S]; linarith [convex_measure_eq_lem_7224 MatrixLinearNs1282 y₁ S ŷ]
  have h_step_hyp_6134 : dist ((MatrixLinearNs1282 ⊞₂ y₁) ⊞₂ f₁) ((ŷ ⊞₂ S) ⊞₂ ρ • F') ≤
      ((2 * κ + 2 * δ) + ((artinGaloisDef_1328 + 1) * E + 3 * δ)) + ((artinGaloisDef_1328 + 1) * κ + 3 * δ) := by
    linarith [convex_measure_eq_lem_7224 (MatrixLinearNs1282 ⊞₂ y₁) f₁ (ŷ ⊞₂ S) (ρ • F')]
  have val_fld_2864 : 0 ≤ h.logSumDef_12 ν := artin_galois_le_lem_3294 h ν
  have hT : h.logSumDef_12 ν = (∑ p ∈ P₁, h.galoisLogCardDef p * dist (ν.n p) Chain2.o) +
      ∑ p ∈ P₂, h.galoisLogCardDef p * dist (ν.n p) Chain2.o := by
    rw [ConvexMeasureReductionNs.logSumDef_12, hsupp, Finset.sum_union hdisj]
  have h_lt_hyp_1774 : 0 ≤ ∑ p ∈ P₁, h.galoisLogCardDef p * dist (ν.n p) Chain2.o :=
    Finset.sum_nonneg fun p _ => mul_nonneg (ArtinGaloisNs1832.log_le_lem_656 h p) dist_nonneg
  have h_lt_hyp_1614 : 0 ≤ ∑ p ∈ P₂, h.galoisLogCardDef p * dist (ν.n p) Chain2.o :=
    Finset.sum_nonneg fun p _ => mul_nonneg (ArtinGaloisNs1832.log_le_lem_656 h p) dist_nonneg
  have matrix_linear_eq_lem_5466 : h.logSumDef_14 ν (g • y) = h.logSumDef_14 ν y :=
    artin_galois_eq_lem_9502 h ν t hn g (fun p hp => (ht p hp).2.2 g h_mem_hyp_906) hy.fin
  have h_log_le_hyp_88 : h.logSumDef_14 ν y₁ ≤ U + artinGaloisDef_1328 * R * Real.log (2 * R / δ) + (artinGaloisDef_1328 * E + 3 * δ) * h.logSumDef_12 ν := by
    have h1 := h_step_hyp_62104 ν
    have h2 : (artinGaloisDef_1328 * norm_integral_eq_of_measurable_lem (absDef_564 (g • y)) + 3 * δ) * h.logSumDef_12 ν ≤ (artinGaloisDef_1328 * E + 3 * δ) * h.logSumDef_12 ν :=
      mul_le_mul_of_nonneg_right (by linarith [mul_le_mul_of_nonneg_left h_step_hyp_29366 hc0]) val_fld_2864
    linarith
  have h_le_hyp_6578 : 0 ≤ zmodDef_96 ν S := by
    unfold zmodDef_96
    refine Finset.sum_nonneg fun p hp => mul_nonneg (ArtinGaloisNs1832.log_le_lem_656 h p) ?_
    rw [hn p hp]
    exact artin_galois_le_lem_3052 h hW IsConvexMeasureExistsPred82 val_fld_454 h_le_hyp_9800 h_le_hyp_5150 (ht p hp).1 (ht p hp).2.2 (ht p hp).2.1 p
  have h_step_hyp_30274 : zmodDef_96 ν S - (2 * κ + 2 * δ) * h.logSumDef_12 ν ≤ zmodDef_96 ν MatrixLinearNs1282 := by
    have h1 := abs_le_lem_2020 h ν MatrixLinearNs1282 S
    have h2 := neg_abs_le (zmodDef_96 ν MatrixLinearNs1282 - zmodDef_96 ν S)
    have h3 : dist MatrixLinearNs1282 S * h.logSumDef_12 ν ≤ (2 * κ + 2 * δ) * h.logSumDef_12 ν :=
      mul_le_mul_of_nonneg_right h_le_hyp_8018 val_fld_2864
    linarith
  have hP1 := ArtinGaloisNs1832.sum_le_lem_1016 h ν P₁ (MatrixLinearNs1282 ⊞₂ y₁) (ŷ ⊞₂ S) h_step_hyp_27918
  have hP2 := ArtinGaloisNs1832.sum_le_lem_1016 h ν P₂ ((MatrixLinearNs1282 ⊞₂ y₁) ⊞₂ f₁) ((ŷ ⊞₂ S) ⊞₂ ρ • F') h_step_hyp_6134
  have h_eq_hyp_1636 := ArtinGaloisNs1832.sum_le_lem_1016 h ν P₂ (ρ • F') f₁ (D := (artinGaloisDef_1328 + 1) * κ + 3 * δ)
    (by rw [dist_comm]; exact h_step_hyp_43396)
  have h_eq_hyp_8354 : (ŷ ⊞₂ S).integrable_integral_eq_of_tendsto_lem = 0 := by rw [FilteredRingGrading.convex_measure_eq_lem_1062, h_step_hyp_25140, hS0, add_zero]
  have h_le_hyp_10786 : ∀ p ∈ P₂, ν.n p = (h.norm_iff_lem p).nu_2 (a • F') := by
    intro p hp
    have hp' : p ∈ ν.supp := by rw [hsupp]; exact Finset.mem_union_right _ hp
    rw [hn p hp', hP₂ p hp]
  have h_sum_mem_hyp_48 : ∑ p ∈ P₂, h.galoisLogCardDef p * (h.norm_iff_lem p).b ((ŷ ⊞₂ S) ⊞₂ ρ • F') (ν.n p) ≤
      ∑ p ∈ P₂, h.galoisLogCardDef p * (a * (ρ * norm_integral_eq_of_measurable_lem F' ^ 2 + tensorLiouvilleDef_126 (ŷ ⊞₂ S) F' + norm_integral_eq_of_measurable_lem (ŷ ⊞₂ S) ^ 2 / (2 * ρ))) := by
    refine Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_left ?_ (ArtinGaloisNs1832.log_le_lem_656 h p)
    rw [h_le_hyp_10786 p hp]
    exact core_arithmetic_le_lem_2636 (h.norm_iff_lem p) h_eq_hyp_8354 h_mvpoly_poly_hyp_30 hρ a
  have h_sum_mem_hyp_142 : ∑ p ∈ P₂, h.galoisLogCardDef p * (a * ρ * norm_integral_eq_of_measurable_lem F' ^ 2) ≤
      ∑ p ∈ P₂, h.galoisLogCardDef p * (h.norm_iff_lem p).b (ρ • F') (ν.n p) := by
    refine Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_left ?_ (ArtinGaloisNs1832.log_le_lem_656 h p)
    rw [h_le_hyp_10786 p hp]
    exact core_arithmetic_le_lem_5424 (h.norm_iff_lem p) h_mvpoly_poly_hyp_30 ρ a
  have hsub : ∑ p ∈ P₂, h.galoisLogCardDef p * (a * (ρ * norm_integral_eq_of_measurable_lem F' ^ 2 + tensorLiouvilleDef_126 (ŷ ⊞₂ S) F' + norm_integral_eq_of_measurable_lem (ŷ ⊞₂ S) ^ 2 / (2 * ρ))) -
      ∑ p ∈ P₂, h.galoisLogCardDef p * (a * ρ * norm_integral_eq_of_measurable_lem F' ^ 2) =
      ∑ p ∈ P₂, h.galoisLogCardDef p * (a * (tensorLiouvilleDef_126 (ŷ ⊞₂ S) F' + norm_integral_eq_of_measurable_lem (ŷ ⊞₂ S) ^ 2 / (2 * ρ))) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun p _ => by ring
  have h_step_hyp_4630 := log_le_lem_1558 hc hR hB hB₁ hκ h_le_hyp_2576
  rw [← h_step_hyp_59250] at h_step_hyp_4630
  have h_step_hyp_40776 := core_arithmetic_le_lem_402 hc hE hκ hδ.le h_step_hyp_25952
  have h_abs_le_hyp_20 := mul_le_mul_of_nonneg_right h_step_hyp_40776 val_fld_2864
  have val_fld_3162 : 0 ≤ ((artinGaloisDef_1328 + 1) * κ + 3 * δ) * ∑ p ∈ P₁, h.galoisLogCardDef p * dist (ν.n p) Chain2.o :=
    mul_nonneg (by positivity) h_lt_hyp_1774
  rw [hT] at h_abs_le_hyp_20 h_step_hyp_30274 h_log_le_hyp_88 ⊢
  linarith

end AnalyticZeroFree.Field.Quantitative.MatrixLinearNs1402
