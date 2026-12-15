module

public import Proofs.ConvexMeasure.ConePrimeZmodLt
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureNs250Part2
import Proofs.ConvexMeasure.ConeConvexMeasureEq
import Proofs.ConvexMeasure.ConeConvexMeasureEqPart8
import Proofs.ConvexMeasure.ConeSubmoduleLe94
import Proofs.ConvexMeasure.PlacedTensorLiouvilleMetricConvexMeasureEqPart2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart36
import Proofs.CoreArithmetic.CoreArithmeticNs2318FlatAbelianHeightsIffPart2
import Proofs.CoreArithmetic.MatrixLinearNs370ArtinGaloisEq
import Proofs.ConvexMeasure.MatrixLinearNs1650CombinatoricsGraphLtPart2
import Proofs.ConvexMeasure.MatrixLinearNs370FramesSurjectivePart2
import Proofs.ConvexMeasure.MatrixLinearNs370DiscrMeasurableEqPart2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.IsSaturated.ConvexMeasureGeometryNs
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 CoreArithmeticNs176

section Geometry
variable {X : Type} [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X]

private theorem convex_measure_eq_lem_3564 (g : X) : LipschitzWith 1 fun x : X => x ⊞₂ g := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  have := convex_measure_eq_lem_7224 x g y g
  simp only [dist_self, add_zero] at this
  simpa using this

private theorem convex_measure_eq_lem_4088 {𝒦 : Set X} (h_step_hyp_13302 : CoreArithmeticNs488 𝒦) {e f f' g : X} (he : e ∈ 𝒦) (hf' : f' ∈ 𝒦)
    (hg : g ∈ 𝒦) (hfg : f ⊞₂ g = f' ⊞₂ g) (hn : norm_integral_eq_of_measurable_lem f = norm_integral_eq_of_measurable_lem f') (hef : tensorLiouvilleDef_126 e f = tensorLiouvilleDef_126 e f') :
    e ⊞₂ f ⊞₂ g = e ⊞₂ (f' ⊞₂ g) := by
  have a1 : tensorLiouvilleDef_126 (e ⊞₂ g) (f' ⊞₂ g) = tensorLiouvilleDef_126 e f' + tensorLiouvilleDef_126 e g + tensorLiouvilleDef_126 f' g + tensorLiouvilleDef_126 g g := by
    rw [h_step_hyp_13302.add _ hf' _ hg _ (h_step_hyp_13302.box _ he _ hg), convex_measure_eq_lem_500 _ f', convex_measure_eq_lem_500 _ g, h_step_hyp_13302.add _ he _ hg _ hf',
      h_step_hyp_13302.add _ he _ hg _ hg, convex_measure_eq_lem_500 f' e, convex_measure_eq_lem_500 f' g, convex_measure_eq_lem_500 g e]
    ring
  have a2 : tensorLiouvilleDef_126 e (f' ⊞₂ g) = tensorLiouvilleDef_126 e f' + tensorLiouvilleDef_126 e g := h_step_hyp_13302.add _ hf' _ hg _ he
  have h_step_hyp_6230 : tensorLiouvilleDef_126 f g = tensorLiouvilleDef_126 f' g := by
    have h1 := convex_measure_le_lem_3988 f g
    rw [hfg, convex_measure_le_lem_3988, hn] at h1
    linarith
  have hd : dist (e ⊞₂ g) (f ⊞₂ g) = dist e f := by
    rw [hfg]
    have s1 := abs_le_lem_16 (e ⊞₂ g) (f' ⊞₂ g)
    have s2 := abs_le_lem_16 e f
    rw [convex_measure_le_lem_3988, convex_measure_le_lem_3988, a1, ← convex_measure_eq_zero_lem_266 g] at s1
    rw [hn, hef] at s2
    have : dist (e ⊞₂ g) (f' ⊞₂ g) ^ 2 = dist e f ^ 2 := by rw [s1, s2]; ring
    exact (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1 this
  have hm := convex_measure_eq_lem_4986 (convex_measure_eq_lem_3564 g) hd (t := 1 / 2) (by norm_num)
  have hm' : ((1 / 2 : ℝ≥0) • (e ⊞₂ f)) ⊞₂ g = (1 / 2 : ℝ≥0) • ((e ⊞₂ g) ⊞₂ (f' ⊞₂ g)) := by
    have m1 : polynomial_rings_eq_lem_2166 e f (1 / 2) = (1 / 2 : ℝ≥0) • (e ⊞₂ f) := by rw [← convex_measure_le_lem_1232]; rfl
    have log_sum_prod_exists_lem : polynomial_rings_eq_lem_2166 (e ⊞₂ g) (f ⊞₂ g) (1 / 2) = (1 / 2 : ℝ≥0) • ((e ⊞₂ g) ⊞₂ (f ⊞₂ g)) := by
      rw [← convex_measure_le_lem_1232]; rfl
    rw [m1, log_sum_prod_exists_lem, hfg] at hm
    exact hm
  have hq : tensorLiouvilleDef_126 (e ⊞₂ f) g = tensorLiouvilleDef_126 e g + tensorLiouvilleDef_126 f g := by
    have h1 := congrArg (fun x => norm_integral_eq_of_measurable_lem x ^ 2) hm'
    simp only [convex_measure_le_lem_3988, convex_measure_eq_lem_6884, convex_measure_eq_lem_1146, mul_pow] at h1
    rw [a1, convex_measure_eq_zero_lem_266 g] at h1
    have hn2 : norm_integral_eq_of_measurable_lem f ^ 2 = norm_integral_eq_of_measurable_lem f' ^ 2 := by rw [hn]
    push_cast at h1
    rw [h_step_hyp_6230]
    linarith
  refine convex_measure_eq_lem_7478 ?_ ?_
  · refine le_of_eq ((pow_left_inj₀ (convex_measure_eq_zero_lem_728 _) (convex_measure_eq_zero_lem_728 _) two_ne_zero).1 ?_)
    rw [convex_measure_le_lem_3988, convex_measure_le_lem_3988, convex_measure_le_lem_3988, convex_measure_le_lem_3988, a2, hq, hn, hef, h_step_hyp_6230]
    ring
  · have mvpoly_poly_eq_lem_1986 : tensorLiouvilleDef_126 e (e ⊞₂ f) + tensorLiouvilleDef_126 e g ≤ tensorLiouvilleDef_126 (e ⊞₂ f ⊞₂ g) e := by
      rw [convex_measure_eq_lem_500 _ e]; exact convex_measure_le_lem_3684 e _ g
    have polynomial_rings_eq_lem_4406 : tensorLiouvilleDef_126 (f' ⊞₂ g) (e ⊞₂ f) + tensorLiouvilleDef_126 (f' ⊞₂ g) g ≤ tensorLiouvilleDef_126 (e ⊞₂ f ⊞₂ g) (f' ⊞₂ g) := by
      rw [convex_measure_eq_lem_500 _ (f' ⊞₂ g)]; exact convex_measure_le_lem_3684 _ _ g
    have polynomial_rings_eq_lem_3516 : tensorLiouvilleDef_126 (e ⊞₂ f) f + tensorLiouvilleDef_126 (e ⊞₂ f) g ≤ tensorLiouvilleDef_126 (f' ⊞₂ g) (e ⊞₂ f) := by
      rw [← hfg, convex_measure_eq_lem_500 (f ⊞₂ g)]; exact convex_measure_le_lem_3684 _ f g
    have c1 : tensorLiouvilleDef_126 e (e ⊞₂ f) = norm_integral_eq_of_measurable_lem e ^ 2 + tensorLiouvilleDef_126 e f := CoreArithmeticNs2318.convex_measure_eq_lem_2582 e f
    have c2 : tensorLiouvilleDef_126 (e ⊞₂ f) f = norm_integral_eq_of_measurable_lem f ^ 2 + tensorLiouvilleDef_126 f e := by
      rw [convex_measure_eq_lem_500, convex_measure_eq_lem_5090]; exact CoreArithmeticNs2318.convex_measure_eq_lem_2582 f e
    have matrix_linear_eq_lem_12938 : tensorLiouvilleDef_126 (f' ⊞₂ g) g = norm_integral_eq_of_measurable_lem g ^ 2 + tensorLiouvilleDef_126 g f := by
      rw [← hfg, convex_measure_eq_lem_500, convex_measure_eq_lem_5090]; exact CoreArithmeticNs2318.convex_measure_eq_lem_2582 g f
    rw [convex_measure_le_lem_3988, convex_measure_le_lem_3988, a2]
    rw [hq] at polynomial_rings_eq_lem_3516
    have hn2 : norm_integral_eq_of_measurable_lem f ^ 2 = norm_integral_eq_of_measurable_lem f' ^ 2 := by rw [hn]
    have core_arithmetic_le_lem_4728 := convex_measure_eq_lem_500 f e
    have core_arithmetic_le_lem_2850 := convex_measure_eq_lem_500 g f
    linarith

end Geometry

section ConvexMeasureShapesNs

private theorem artin_galois_eq_lem_208 {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : AnalyticZeroFree.ConvexMeasureNs1910 n a) {c : ℝ → ℝ≥0}
    (hc : Measurable c) : AnalyticZeroFree.ConvexMeasureNs1910 n fun i μ => a i μ - c μ := by
  obtain ⟨m, ⟨B, hB⟩, d, z⟩ := ha
  refine ⟨fun i => (m i).sub hc, ⟨B, fun i μ => tsub_le_self.trans (hB i μ)⟩,
    fun i μ => tsub_le_tsub_right (d i μ) _, fun i hi => ?_⟩
  funext μ
  simp [z i hi]

private theorem convex_measure_eq_of_measurable_lem_86 {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : AnalyticZeroFree.ConvexMeasureNs1910 n a) {c : ℝ → ℝ≥0}
    (hc : Measurable c) : AnalyticZeroFree.ConvexMeasureNs1910 n fun i μ => min (a i μ) (c μ) := by
  obtain ⟨m, ⟨B, hB⟩, d, z⟩ := ha
  refine ⟨fun i => (m i).min hc, ⟨B, fun i μ => (min_le_left _ _).trans (hB i μ)⟩,
    fun i μ => min_le_min_right _ (d i μ), fun i hi => ?_⟩
  funext μ
  simp [z i hi]

variable {a b c : ℝ≥0}

private theorem convex_measure_eq_lem_4792 (mvpoly_poly_ideal_exists_lem_42 : b - c ≤ a - c) (h_step_hyp_8128 : min a c ≤ min b c) :
    max a b = a - c + min b c ∧ min a b = b - c + min a c ∧ (a - c) * min a c = (a - c) * min b c ∧
      (b - c) * min b c = (b - c) * min a c := by
  rcases le_total c a with h | h
  · have hcb : c ≤ b := by rw [min_eq_right h] at h_step_hyp_8128; exact (le_min_iff.1 h_step_hyp_8128).1
    have hba : b ≤ a := (tsub_le_tsub_iff_right h).1 mvpoly_poly_ideal_exists_lem_42
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [max_eq_left hba, min_eq_right hba, min_eq_right hcb, min_eq_right h,
      tsub_add_cancel_of_le h, tsub_add_cancel_of_le hcb]
  · have hbc : b ≤ c := by rw [tsub_eq_zero_of_le h] at mvpoly_poly_ideal_exists_lem_42; exact tsub_eq_zero_iff_le.1 (le_zero_iff.1 mvpoly_poly_ideal_exists_lem_42)
    have hab : a ≤ b := by rw [min_eq_left h, min_eq_left hbc] at h_step_hyp_8128; exact h_step_hyp_8128
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [max_eq_right hab, min_eq_left hab, min_eq_left hbc, min_eq_left h,
      tsub_eq_zero_of_le h, tsub_eq_zero_of_le hbc]

end ConvexMeasureShapesNs

section Cones
variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (S : WittSubspaceNs1120 D) {n : ℕ}
  {σ : Type} [Fintype σ] [DecidableEq σ]

private theorem convex_measure_prop_of_surj_lem_2 {Γ₀ Γ₁ : Type} [Fintype Γ₀] [Fintype Γ₁] [AddCommGroup Γ₀] [AddCommGroup Γ₁]
    {X : towerBound → Γ₀} (hX : MatrixLinearNs1134 X) (f : Γ₀ →+ Γ₁) (hf : Function.Surjective f) {Y : towerBound → Γ₁}
    (hY : ∀ ω, Y ω = f (X ω)) : MatrixLinearNs1134 Y := by
  have h_finite_hyp_36 : Y = f ∘ X := funext hY
  rw [h_finite_hyp_36]
  exact hX.comp (convex_measure_prop_of_surj_lem_8 f hf)

private theorem convex_measure_eq_of_zmod_lem_446 {X Y : towerBound → σ → ZMod (p ^ n)} (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 X Y)) (α : σ) :
    MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun ω => X ω α) fun ω => Y ω α) :=
  h.comp (convex_measure_prop_of_surj_lem_8 ((Pi.evalAddMonoidHom (fun _ : σ => ZMod (p ^ n)) α).prodMap
    (Pi.evalAddMonoidHom (fun _ : σ => ZMod (p ^ n)) α)) fun q => ⟨(fun _ => q.1, fun _ => q.2), rfl⟩)

private theorem convex_measure_eq_of_zmod_lem_194 {X Y : towerBound → σ → ZMod (p ^ n)} (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 X Y)) :
    MatrixLinearNs1134 fun ω (x : σ ⊕ σ) => Sum.elim (X ω) (Y ω) x :=
  h.comp (convex_measure_eq_lem_4216 (Equiv.sumArrowEquivProdArrow σ σ (ZMod (p ^ n))).symm)

private theorem convex_measure_eq_lem_6298 {X Y : towerBound → σ → ZMod (p ^ n)} (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 X Y)) : MatrixLinearNs1134 X :=
  convex_measure_prop_of_surj_lem_2 h (AddMonoidHom.fst (σ → ZMod (p ^ n)) (σ → ZMod (p ^ n))) (fun x => ⟨(x, 0), rfl⟩)
    fun _ => rfl

private theorem core_arithmetic_mem_lem_1000 {X Y : towerBound → σ → ZMod (p ^ n)} (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 X Y)) :
    ∃ ℒ : Set W.M.F, CoreArithmeticNs488 ℒ ∧
      (∀ α (a : ℕ → ℝ → ℝ≥0), AnalyticZeroFree.ConvexMeasureNs1910 n a → AnalyticZeroFree.primeZmodDef_20 S n a (fun ω => X ω α) ∈ ℒ) ∧
      (∀ α (a : ℕ → ℝ → ℝ≥0), AnalyticZeroFree.ConvexMeasureNs1910 n a → AnalyticZeroFree.primeZmodDef_20 S n a (fun ω => Y ω α) ∈ ℒ) ∧
      IsMvpolyPolyIdealEqZeroPred12 W X ∈ ℒ ∧ IsMvpolyPolyIdealEqZeroPred12 W Y ∈ ℒ := by
  obtain ⟨ℒ, h_step_hyp_57356, hmem, -, -⟩ := S.convex_measure_eq_zero_of_zmod_lem_32 (E := fun x ω => Sum.elim (X ω) (Y ω) x) (convex_measure_eq_of_zmod_lem_194 h)
  have hX : MatrixLinearNs1134 X := convex_measure_eq_lem_6298 h
  have hY : MatrixLinearNs1134 Y := convex_measure_prop_of_surj_lem_2 h (AddMonoidHom.snd (σ → ZMod (p ^ n)) (σ → ZMod (p ^ n)))
    (fun x => ⟨(0, x), rfl⟩) fun _ => rfl
  refine ⟨ℒ, h_step_hyp_57356, fun α a ha => hmem (Sum.inl α) _ (AnalyticZeroFree.Cone.abs_mem_lem_258 S ha),
    fun α a ha => hmem (Sum.inr α) _ (AnalyticZeroFree.Cone.abs_mem_lem_258 S ha), ?_, ?_⟩
  · rw [convex_measure_eq_lem_6542 (e := fun α ω => X ω α) hX Finset.univ fun ω ω' => by simp [funext_iff]]
    exact h_step_hyp_57356.core_arithmetic_mem_lem_430 fun α _ => hmem (Sum.inl α) _ (Cone.gen (Or.inr (Or.inr rfl)))
  · rw [convex_measure_eq_lem_6542 (e := fun α ω => Y ω α) hY Finset.univ fun ω ω' => by simp [funext_iff]]
    exact h_step_hyp_57356.core_arithmetic_mem_lem_430 fun α _ => hmem (Sum.inr α) _ (Cone.gen (Or.inr (Or.inr rfl)))

omit [W.IsDense] [DecidableEq σ] in
private theorem convex_measure_mem_of_zmod_lem_12 {ℒ : Set W.M.F} (h_step_hyp_57356 : CoreArithmeticNs488 ℒ) {X : towerBound → σ → ZMod (p ^ n)}
    (hm : ∀ α (a : ℕ → ℝ → ℝ≥0), AnalyticZeroFree.ConvexMeasureNs1910 n a → AnalyticZeroFree.primeZmodDef_20 S n a (fun ω => X ω α) ∈ ℒ)
    {a : σ → ℕ → ℝ → ℝ≥0} (ha : ∀ α, AnalyticZeroFree.ConvexMeasureNs1910 n (a α)) : AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n a X ∈ ℒ :=
  h_step_hyp_57356.core_arithmetic_mem_lem_430 fun α _ => hm α _ (ha α)

private theorem convex_measure_eq_of_zmod_lem_126 {a b : σ → ℕ → ℝ → ℝ≥0} (ha : ∀ α, AnalyticZeroFree.ConvexMeasureNs1910 n (a α))
    (hb : ∀ α, AnalyticZeroFree.ConvexMeasureNs1910 n (b α)) (hab : ∀ α m, ∀ μ ∈ matrix_linear_eq_lem_80 p, a α m μ ≤ b α m μ)
    {X Y Z : towerBound → σ → ZMod (p ^ n)} (β : (ZMod (p ^ n))ˣ) (χ : ZMod (p ^ n))
    (IsConvexMeasureExistsPred82 : ∀ ω α, Z ω α = β * X ω α + χ * Y ω α) (hXY : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 X Y)) (h_le_hyp_10358 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 Z Y)) :
    AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n a Z ⊞₂ AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n b Y = AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n a X ⊞₂ AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n b Y := by
  obtain ⟨ℒ, h_step_hyp_57356, hX, hY, -⟩ := core_arithmetic_mem_lem_1000 S hXY
  obtain ⟨ℒ', h_step_hyp_19714, hZ', hY', -⟩ := core_arithmetic_mem_lem_1000 S h_le_hyp_10358
  simp only [AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem]
  rw [← h_step_hyp_19714.convex_measure_eq_lem_5844 (fun α _ => hZ' α _ (ha α)) (fun α _ => hY' α _ (hb α)),
    ← h_step_hyp_57356.convex_measure_eq_lem_5844 (fun α _ => hX α _ (ha α)) (fun α _ => hY α _ (hb α))]
  refine convex_measure_eq_lem_5068 fun α _ => ?_
  have hle : ∀ m, ∀ μ ∈ matrix_linear_eq_lem_80 p, a α (m + ((0 : Fin 2) : ℕ)) μ ≤ b α m μ := fun m μ hμ => by
    simpa using hab α m μ hμ
  have key := AnalyticZeroFree.Cone.zmod_eq_lem_432 S (ha α) (hb α) 0 hle β χ (convex_measure_eq_of_zmod_lem_446 hXY α)
  have hz : (fun ω => Z ω α) = fun ω => β * X ω α + (p : ZMod (p ^ n)) ^ ((0 : Fin 2) : ℕ) * χ * Y ω α := by
    funext ω
    simp [IsConvexMeasureExistsPred82]
  rw [hz]
  exact key

private theorem convex_measure_eq_of_zmod_lem_130 {a b : σ → ℕ → ℝ → ℝ≥0} (ha : ∀ α, AnalyticZeroFree.ConvexMeasureNs1910 n (a α))
    (hb : ∀ α, AnalyticZeroFree.ConvexMeasureNs1910 n (b α)) {X Y : towerBound → σ → ZMod (p ^ n)} (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 X Y)) :
    AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n (Sum.elim a b) (fun ω => Sum.elim (X ω) (Y ω)) =
      AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n a X ⊞₂ AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n b Y :=
  AnalyticZeroFree.Cone.convex_measure_eq_of_zmod_lem_238 S (by rintro (α | α); exacts [ha α, hb α]) (convex_measure_eq_of_zmod_lem_194 h)

private theorem sum_eq_of_zmod_lem_28 {a b a' b' : σ → ℕ → ℝ → ℝ≥0} (ha : ∀ α, AnalyticZeroFree.ConvexMeasureNs1910 n (a α))
    (hb : ∀ α, AnalyticZeroFree.ConvexMeasureNs1910 n (b α)) (ha' : ∀ α, AnalyticZeroFree.ConvexMeasureNs1910 n (a' α)) (hb' : ∀ α, AnalyticZeroFree.ConvexMeasureNs1910 n (b' α))
    {X Y : towerBound → σ → ZMod (p ^ n)} (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 X Y)) :
    tensorLiouvilleDef_126 (AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n a X ⊞₂ AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n b Y) (AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n a' X ⊞₂ AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n b' Y) =
      ∑ α, AnalyticZeroFree.Cone.matrixMatrixDef_4 p n (a α) (a' α) + ∑ α, AnalyticZeroFree.Cone.matrixMatrixDef_4 p n (b α) (b' α) := by
  have hs : ∀ x, AnalyticZeroFree.ConvexMeasureNs1910 n (Sum.elim a b x) := by rintro (α | α); exacts [ha α, hb α]
  have hs' : ∀ x, AnalyticZeroFree.ConvexMeasureNs1910 n (Sum.elim a' b' x) := by rintro (α | α); exacts [ha' α, hb' α]
  rw [← convex_measure_eq_of_zmod_lem_130 S ha hb h, ← convex_measure_eq_of_zmod_lem_130 S ha' hb' h,
    AnalyticZeroFree.Cone.sum_eq_lem_664 S (A := Sum.elim a b) (B := Sum.elim a' b') hs hs' (convex_measure_eq_of_zmod_lem_194 h), Fintype.sum_sum_type]
  rfl

omit [W.IsDense] [DecidableEq σ] in
private theorem convex_measure_eq_of_zmod_lem_538 {a b : σ → ℕ → ℝ → ℝ≥0} (h : ∀ α m, ∀ μ ∈ matrix_linear_eq_lem_80 p, a α m μ = b α m μ)
    (X : towerBound → σ → ZMod (p ^ n)) : AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n a X = AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n b X := by
  unfold AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem AnalyticZeroFree.primeZmodDef_20
  refine convex_measure_eq_lem_5068 fun α _ => convex_measure_eq_lem_5068 fun m _ => ?_
  congr 1
  funext μ
  simp only [AnalyticZeroFree.core_arithmetic_prop_lem_2, Set.indicator]
  split_ifs with hμ
  · simp [h α m μ hμ, h α (m + 1) μ hμ]
  · rfl

omit [W.IsDense] [DecidableEq σ] in
private theorem convex_measure_eq_lem_5894 {a b b' : ℕ → ℝ → ℝ≥0} (h : ∀ i, ∀ μ ∈ matrix_linear_eq_lem_80 p, a i μ * b i μ = a i μ * b' i μ) :
    AnalyticZeroFree.Cone.matrixMatrixDef_4 p n a b = AnalyticZeroFree.Cone.matrixMatrixDef_4 p n a b' := by
  unfold AnalyticZeroFree.Cone.matrixMatrixDef_4
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold primeIntegralPrimeDef
  congr 1
  funext μ
  simp only [AnalyticZeroFree.core_arithmetic_prop_lem_2, Set.indicator]
  split_ifs with hμ
  · exact_mod_cast h i μ hμ
  · simp

end Cones

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (S : WittSubspaceNs1120 D) {n : ℕ}
  {σ : Type} [Fintype σ] [DecidableEq σ]

theorem convex_measure_prop_of_measurable_zmod_lem_4 (hW : AnalyticZeroFree.IsConvexMeasureIffPred8) {ξ₁ ξ₂ : σ → ℕ → ℝ → ℝ≥0} (h₁ : ∀ α, AnalyticZeroFree.ConvexMeasureNs1910 n (ξ₁ α))
    (h₂ : ∀ α, AnalyticZeroFree.ConvexMeasureNs1910 n (ξ₂ α)) {K : ℝ≥0} (hK₁ : ∀ α i, ∀ μ ∈ matrix_linear_eq_lem_80 p, ξ₁ α i μ ≤ K)
    (hK₂ : ∀ α i, ∀ μ ∈ matrix_linear_eq_lem_80 p, ξ₂ α i μ ≤ K) {c : σ → ℝ → ℝ≥0} (hc : ∀ α, Measurable (c α))
    (mvpoly_poly_ideal_exists_lem_42 : ∀ α i, ∀ μ ∈ matrix_linear_eq_lem_80 p, ξ₂ α i μ - c α μ ≤ ξ₁ α i μ - c α μ)
    (h_step_hyp_8128 : ∀ α i, ∀ μ ∈ matrix_linear_eq_lem_80 p, min (ξ₁ α i μ) (c α μ) ≤ min (ξ₂ α i μ) (c α μ))
    {A Δ : towerBound → σ → ZMod (p ^ n)} (h_step_hyp_34914 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 A Δ)) :
    (AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n ξ₁ A ⊞₂ AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n ξ₂ (fun ω => A ω - Δ ω)) ⊞₂ K • IsMvpolyPolyIdealEqZeroPred12 W Δ =
      AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n (fun α i μ => max (ξ₁ α i μ) (ξ₂ α i μ)) A ⊞₂
        (AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n (fun α i μ => min (ξ₁ α i μ) (ξ₂ α i μ)) Δ ⊞₂ K • IsMvpolyPolyIdealEqZeroPred12 W Δ) := by
  classical
  obtain ⟨e₁, he₁⟩ : ∃ e : σ → ℕ → ℝ → ℝ≥0, e = fun α i μ => ξ₁ α i μ - c α μ := ⟨_, rfl⟩
  obtain ⟨f₁, hf₁⟩ : ∃ f : σ → ℕ → ℝ → ℝ≥0, f = fun α i μ => min (ξ₁ α i μ) (c α μ) := ⟨_, rfl⟩
  obtain ⟨e₂, he₂⟩ : ∃ e : σ → ℕ → ℝ → ℝ≥0, e = fun α i μ => ξ₂ α i μ - c α μ := ⟨_, rfl⟩
  obtain ⟨f₂, hf₂⟩ : ∃ f : σ → ℕ → ℝ → ℝ≥0, f = fun α i μ => min (ξ₂ α i μ) (c α μ) := ⟨_, rfl⟩
  have h_step_hyp_15104 : ∀ α, AnalyticZeroFree.ConvexMeasureNs1910 n (e₁ α) := by rw [he₁]; exact fun α => artin_galois_eq_lem_208 (h₁ α) (hc α)
  have h_step_hyp_11316 : ∀ α, AnalyticZeroFree.ConvexMeasureNs1910 n (f₁ α) := by rw [hf₁]; exact fun α => convex_measure_eq_of_measurable_lem_86 (h₁ α) (hc α)
  have h_step_hyp_27272 : ∀ α, AnalyticZeroFree.ConvexMeasureNs1910 n (e₂ α) := by rw [he₂]; exact fun α => artin_galois_eq_lem_208 (h₂ α) (hc α)
  have h_step_hyp_6316 : ∀ α, AnalyticZeroFree.ConvexMeasureNs1910 n (f₂ α) := by rw [hf₂]; exact fun α => convex_measure_eq_of_measurable_lem_86 (h₂ α) (hc α)
  set B : towerBound → σ → ZMod (p ^ n) := fun ω => A ω - Δ ω with hB
  let h_zmod_eq_hyp_28 := AddMonoidHom.fst (σ → ZMod (p ^ n)) (σ → ZMod (p ^ n))
  let h_zmod_eq_hyp_22 := AddMonoidHom.snd (σ → ZMod (p ^ n)) (σ → ZMod (p ^ n))
  have h_step_hyp_62322 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 A B) := convex_measure_prop_of_surj_lem_2 h_step_hyp_34914 (h_zmod_eq_hyp_28.prod (h_zmod_eq_hyp_28 - h_zmod_eq_hyp_22))
    (by rintro ⟨u, v⟩; exact ⟨(u, u - v), by simp [h_zmod_eq_hyp_28, h_zmod_eq_hyp_22]⟩) fun ω => by simp [mvpoly_poly_eq_lem_28, h_zmod_eq_hyp_28, h_zmod_eq_hyp_22, hB]
  have h_step_hyp_48376 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 B A) := convex_measure_prop_of_surj_lem_2 h_step_hyp_34914 ((h_zmod_eq_hyp_28 - h_zmod_eq_hyp_22).prod h_zmod_eq_hyp_28)
    (by rintro ⟨u, v⟩; exact ⟨(v, v - u), by simp [h_zmod_eq_hyp_28, h_zmod_eq_hyp_22]⟩) fun ω => by simp [mvpoly_poly_eq_lem_28, h_zmod_eq_hyp_28, h_zmod_eq_hyp_22, hB]
  have h_step_hyp_27292 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 Δ A) := convex_measure_prop_of_surj_lem_2 h_step_hyp_34914 (h_zmod_eq_hyp_22.prod h_zmod_eq_hyp_28)
    (by rintro ⟨u, v⟩; exact ⟨(v, u), by simp [h_zmod_eq_hyp_28, h_zmod_eq_hyp_22]⟩) fun ω => by simp [mvpoly_poly_eq_lem_28, h_zmod_eq_hyp_28, h_zmod_eq_hyp_22]
  have h_step_hyp_28754 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 Δ B) := convex_measure_prop_of_surj_lem_2 h_step_hyp_34914 (h_zmod_eq_hyp_22.prod (h_zmod_eq_hyp_28 - h_zmod_eq_hyp_22))
    (by rintro ⟨u, v⟩; exact ⟨(u + v, u), by simp [h_zmod_eq_hyp_28, h_zmod_eq_hyp_22]⟩) fun ω => by simp [mvpoly_poly_eq_lem_28, h_zmod_eq_hyp_28, h_zmod_eq_hyp_22, hB]
  have h_step_hyp_11056 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 B Δ) := convex_measure_prop_of_surj_lem_2 h_step_hyp_34914 ((h_zmod_eq_hyp_28 - h_zmod_eq_hyp_22).prod h_zmod_eq_hyp_22)
    (by rintro ⟨u, v⟩; exact ⟨(u + v, v), by simp [h_zmod_eq_hyp_28, h_zmod_eq_hyp_22]⟩) fun ω => by simp [mvpoly_poly_eq_lem_28, h_zmod_eq_hyp_28, h_zmod_eq_hyp_22, hB]
  have core_arithmetic_mem_lem_1174 : MatrixLinearNs1134 A := convex_measure_eq_lem_6298 h_step_hyp_34914
  have h_eq_hyp_9048 : MatrixLinearNs1134 B := convex_measure_eq_lem_6298 h_step_hyp_48376
  have uD : MatrixLinearNs1134 Δ := convex_measure_eq_lem_6298 h_step_hyp_27292
  obtain ⟨h_step_hyp_37408, h_step_hyp_15682, h_step_hyp_30778, h_step_hyp_49372, -, -⟩ := core_arithmetic_mem_lem_1000 S h_step_hyp_62322
  obtain ⟨h_step_hyp_1436, h_step_hyp_30272, h_step_hyp_59528, h_step_hyp_2842, -, h_step_hyp_53588⟩ := core_arithmetic_mem_lem_1000 S h_step_hyp_34914
  obtain ⟨h_step_hyp_20082, h_step_hyp_14678, h_step_hyp_17562, h_step_hyp_58486, h_step_hyp_49552, -⟩ := core_arithmetic_mem_lem_1000 S h_step_hyp_28754
  have hG₂ : K • IsMvpolyPolyIdealEqZeroPred12 W Δ ∈ h_step_hyp_1436 := h_step_hyp_30272.smul K _ h_step_hyp_53588
  have h_le_hyp_9182 : K • IsMvpolyPolyIdealEqZeroPred12 W Δ ∈ h_step_hyp_20082 := h_step_hyp_14678.smul K _ h_step_hyp_49552
  have h_step_hyp_42484 : AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n ξ₁ A = AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n e₁ A ⊞₂ AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n f₁ A := by
    rw [← AnalyticZeroFree.Cone.convex_measure_eq_lem_3290 S h_step_hyp_15104 h_step_hyp_11316 core_arithmetic_mem_lem_1174]
    congr 1
    funext α i μ
    simp [he₁, hf₁, tsub_add_min]
  have h_step_hyp_55156 : AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n ξ₂ B = AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n e₂ B ⊞₂ AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n f₂ B := by
    rw [← AnalyticZeroFree.Cone.convex_measure_eq_lem_3290 S h_step_hyp_27272 h_step_hyp_6316 h_eq_hyp_9048]
    congr 1
    funext α i μ
    simp [he₂, hf₂, tsub_add_min]
  have hq : AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n ξ₁ A ⊞₂ AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n ξ₂ B =
      (AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n e₁ A ⊞₂ AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n e₂ B) ⊞₂
        (AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n f₁ A ⊞₂ AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n f₂ B) := by
    rw [h_step_hyp_42484, h_step_hyp_55156]
    exact h_step_hyp_15682.convex_measure_eq_lem_4540 (convex_measure_mem_of_zmod_lem_12 S h_step_hyp_15682 h_step_hyp_30778 h_step_hyp_15104) (convex_measure_mem_of_zmod_lem_12 S h_step_hyp_15682 h_step_hyp_30778 h_step_hyp_11316) (convex_measure_mem_of_zmod_lem_12 S h_step_hyp_15682 h_step_hyp_49372 h_step_hyp_27272)
      (convex_measure_mem_of_zmod_lem_12 S h_step_hyp_15682 h_step_hyp_49372 h_step_hyp_6316)
  have artin_galois_eq_lem_10008 : AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n e₁ A ⊞₂ AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n e₂ B =
      AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n e₁ A ⊞₂ AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n e₂ Δ := by
    have h := convex_measure_eq_of_zmod_lem_126 S h_step_hyp_27272 h_step_hyp_15104 (fun α m μ hμ => by simp only [he₁, he₂]; exact mvpoly_poly_ideal_exists_lem_42 α m μ hμ)
      (X := B) (Y := A) (Z := Δ) (-1) 1 (fun ω α => by simp only [hB, Pi.sub_apply, Units.val_neg, Units.val_one]; ring)
      h_step_hyp_48376 h_step_hyp_27292
    rw [convex_measure_eq_lem_5090, ← h, convex_measure_eq_lem_5090]
  have artin_galois_exists_lem_314 : AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n f₁ A ⊞₂ AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n f₂ B =
      AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n f₁ Δ ⊞₂ AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n f₂ B :=
    (convex_measure_eq_of_zmod_lem_126 S h_step_hyp_11316 h_step_hyp_6316 (fun α m μ hμ => by simp only [hf₁, hf₂]; exact h_step_hyp_8128 α m μ hμ)
      (X := A) (Y := B) (Z := Δ) 1 (-1) (fun ω α => by simp only [hB, Pi.sub_apply, Units.val_one]; ring) h_step_hyp_62322 h_step_hyp_28754).symm
  have hff : (AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n f₁ Δ ⊞₂ AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n f₂ B) ⊞₂ K • IsMvpolyPolyIdealEqZeroPred12 W Δ =
      (AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n f₂ A ⊞₂ AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n f₁ Δ) ⊞₂ K • IsMvpolyPolyIdealEqZeroPred12 W Δ := by
    have hle := AnalyticZeroFree.Cone.convex_measure_eq_lem_5502 S h_step_hyp_6316 (ϱ := K)
      (fun α μ hμ => by simp only [hf₂]; exact (min_le_left _ _).trans (hK₂ α 0 μ hμ)) B Δ h_step_hyp_11056
    have hBD : (fun ω => B ω + Δ ω) = A := funext fun ω => by simp [hB]
    beta_reduce at hle
    rw [hBD] at hle
    rw [h_step_hyp_14678.convex_measure_eq_lem_18 (convex_measure_mem_of_zmod_lem_12 S h_step_hyp_14678 h_step_hyp_17562 h_step_hyp_11316) (convex_measure_mem_of_zmod_lem_12 S h_step_hyp_14678 h_step_hyp_58486 h_step_hyp_6316) h_le_hyp_9182, ← hle,
      ← h_step_hyp_30272.convex_measure_eq_lem_18 (convex_measure_mem_of_zmod_lem_12 S h_step_hyp_30272 h_step_hyp_2842 h_step_hyp_11316) (convex_measure_mem_of_zmod_lem_12 S h_step_hyp_30272 h_step_hyp_59528 h_step_hyp_6316) hG₂,
      convex_measure_eq_lem_5090 (AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n f₁ Δ)]
  have hn : norm_integral_eq_of_measurable_lem (AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n f₁ Δ ⊞₂ AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n f₂ B) =
      norm_integral_eq_of_measurable_lem (AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n f₂ A ⊞₂ AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n f₁ Δ) := by
    have core_arithmetic_le_lem_4728 := sum_eq_of_zmod_lem_28 S h_step_hyp_11316 h_step_hyp_6316 h_step_hyp_11316 h_step_hyp_6316 h_step_hyp_28754
    have core_arithmetic_le_lem_2850 := sum_eq_of_zmod_lem_28 S h_step_hyp_6316 h_step_hyp_11316 h_step_hyp_6316 h_step_hyp_11316 h_step_hyp_34914
    rw [convex_measure_eq_zero_lem_266] at core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850
    exact (pow_left_inj₀ (convex_measure_eq_zero_lem_728 _) (convex_measure_eq_zero_lem_728 _) two_ne_zero).1 (by rw [core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850]; ring)
  have hef : tensorLiouvilleDef_126 (AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n e₁ A ⊞₂ AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n e₂ Δ)
      (AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n f₁ Δ ⊞₂ AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n f₂ B) =
      tensorLiouvilleDef_126 (AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n e₁ A ⊞₂ AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n e₂ Δ)
        (AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n f₂ A ⊞₂ AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n f₁ Δ) := by
    conv_lhs => rw [← artin_galois_eq_lem_10008, ← artin_galois_exists_lem_314]
    rw [sum_eq_of_zmod_lem_28 S h_step_hyp_15104 h_step_hyp_27272 h_step_hyp_11316 h_step_hyp_6316 h_step_hyp_62322, sum_eq_of_zmod_lem_28 S h_step_hyp_15104 h_step_hyp_27272 h_step_hyp_6316 h_step_hyp_11316 h_step_hyp_34914]
    congr 1 <;> refine Finset.sum_congr rfl fun α _ => convex_measure_eq_lem_5894 fun i μ hμ => ?_
    · simp only [he₁, hf₁, hf₂]
      exact (convex_measure_eq_lem_4792 (mvpoly_poly_ideal_exists_lem_42 α i μ hμ) (h_step_hyp_8128 α i μ hμ)).2.2.1
    · simp only [he₂, hf₁, hf₂]
      exact (convex_measure_eq_lem_4792 (mvpoly_poly_ideal_exists_lem_42 α i μ hμ) (h_step_hyp_8128 α i μ hμ)).2.2.2
  have he : AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n e₁ A ⊞₂ AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n e₂ Δ ∈ h_step_hyp_1436 :=
    h_step_hyp_30272.box _ (convex_measure_mem_of_zmod_lem_12 S h_step_hyp_30272 h_step_hyp_59528 h_step_hyp_15104) _ (convex_measure_mem_of_zmod_lem_12 S h_step_hyp_30272 h_step_hyp_2842 h_step_hyp_27272)
  have hf' : AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n f₂ A ⊞₂ AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n f₁ Δ ∈ h_step_hyp_1436 :=
    h_step_hyp_30272.box _ (convex_measure_mem_of_zmod_lem_12 S h_step_hyp_30272 h_step_hyp_59528 h_step_hyp_6316) _ (convex_measure_mem_of_zmod_lem_12 S h_step_hyp_30272 h_step_hyp_2842 h_step_hyp_11316)
  have h_norm_lt_hyp_26 := convex_measure_eq_lem_4088 h_step_hyp_30272 he hf' hG₂ hff hn hef
  have hmax : AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n (fun α i μ => max (ξ₁ α i μ) (ξ₂ α i μ)) A =
      AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n e₁ A ⊞₂ AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n f₂ A := by
    rw [← AnalyticZeroFree.Cone.convex_measure_eq_lem_3290 S h_step_hyp_15104 h_step_hyp_6316 core_arithmetic_mem_lem_1174]
    refine convex_measure_eq_of_zmod_lem_538 S (fun α m μ hμ => ?_) A
    simp only [he₁, hf₂, Pi.add_apply]
    exact (convex_measure_eq_lem_4792 (mvpoly_poly_ideal_exists_lem_42 α m μ hμ) (h_step_hyp_8128 α m μ hμ)).1
  have artin_galois_exists_of_submodule_matrix_lem : AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n (fun α i μ => min (ξ₁ α i μ) (ξ₂ α i μ)) Δ =
      AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n e₂ Δ ⊞₂ AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n f₁ Δ := by
    rw [← AnalyticZeroFree.Cone.convex_measure_eq_lem_3290 S h_step_hyp_27272 h_step_hyp_11316 uD]
    refine convex_measure_eq_of_zmod_lem_538 S (fun α m μ hμ => ?_) Δ
    simp only [he₂, hf₁, Pi.add_apply]
    exact (convex_measure_eq_lem_4792 (mvpoly_poly_ideal_exists_lem_42 α m μ hμ) (h_step_hyp_8128 α m μ hμ)).2.1
  rw [hq, artin_galois_eq_lem_10008, artin_galois_exists_lem_314, h_norm_lt_hyp_26, hmax, artin_galois_exists_of_submodule_matrix_lem, ← h_step_hyp_30272.convex_measure_eq_lem_18 he hf' hG₂,
    ← h_step_hyp_30272.convex_measure_eq_lem_18 (h_step_hyp_30272.box _ (convex_measure_mem_of_zmod_lem_12 S h_step_hyp_30272 h_step_hyp_59528 h_step_hyp_15104) _ (convex_measure_mem_of_zmod_lem_12 S h_step_hyp_30272 h_step_hyp_59528 h_step_hyp_6316))
      (h_step_hyp_30272.box _ (convex_measure_mem_of_zmod_lem_12 S h_step_hyp_30272 h_step_hyp_2842 h_step_hyp_27272) _ (convex_measure_mem_of_zmod_lem_12 S h_step_hyp_30272 h_step_hyp_2842 h_step_hyp_11316)) hG₂,
    h_step_hyp_30272.convex_measure_eq_lem_4540 (convex_measure_mem_of_zmod_lem_12 S h_step_hyp_30272 h_step_hyp_59528 h_step_hyp_15104) (convex_measure_mem_of_zmod_lem_12 S h_step_hyp_30272 h_step_hyp_2842 h_step_hyp_27272) (convex_measure_mem_of_zmod_lem_12 S h_step_hyp_30272 h_step_hyp_59528 h_step_hyp_6316)
      (convex_measure_mem_of_zmod_lem_12 S h_step_hyp_30272 h_step_hyp_2842 h_step_hyp_11316)]

end ArtinDedekindLSeries.IsSaturated.ConvexMeasureGeometryNs
