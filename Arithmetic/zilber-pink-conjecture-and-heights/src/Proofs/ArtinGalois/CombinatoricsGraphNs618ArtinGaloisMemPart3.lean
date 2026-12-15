module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisStruct598
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisLePart58
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart52
public import Proofs.ArtinGalois.CombinatoricsGraphNs618Exp36
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ConvexMeasureEqPart8
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisLePart26
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618MeasurableExpEq
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureExistsPart16
public import Proofs.ConvexMeasure.MatrixLinearNs370DisjointEq52
public import Proofs.ConvexMeasure.MatrixLinearNs370DiscrMeasurableEqPart2
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureIffPart4
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleShiftConvexMeasureLePart2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs760
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104 CoreArithmeticNs3666 AnalyticZeroFree AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace ArtinGaloisNs680

theorem artin_galois_mem_lem_116 (g : CoreArithmeticNs2422) {i₀ i₁ : ℕ} (h : i₁ ≤ g.K) : g.CoreArithmeticNs2604 (g.sumDef_520 i₀ i₁) := by
  classical
  have hind : ∀ {i : ℕ} {μ : ℝ}, μ ∈ g.absDef_114 i →
      ∀ i', (g.absDef_114 i').indicator (1 : ℝ → ℝ≥0) μ = if i' = i then 1 else 0 := by
    intro i μ hμ i'
    by_cases hi : i' = i
    · subst hi
      simp [Set.indicator_of_mem hμ]
    · simp only [hi, ↓reduceIte]
      exact Set.indicator_of_notMem (fun h' => Set.disjoint_left.mp (g.disjoint_le_lem_14 hi) h' hμ) _
  refine ⟨fun m i _ μ hμ μ' hμ' => ?_, fun m μ hμ => ?_⟩
  · unfold CoreArithmeticNs2422.sumDef_520
    split_ifs
    · rw [Finset.sum_congr rfl (fun i' _ => hind hμ i'), Finset.sum_congr rfl (fun i' _ => hind hμ' i')]
    · rfl
  · unfold CoreArithmeticNs2422.sumDef_520
    split_ifs
    · apply Finset.sum_eq_zero
      intro i hi
      exact Set.indicator_of_notMem (hμ i (lt_of_lt_of_le (Finset.mem_Ico.mp hi).2 h)) _
    · rfl

theorem convex_measure_eq_lem_1114 {D ν κ : Type} [Fintype D] [DecidableEq D] [Fintype ν] [DecidableEq ν] [Fintype κ]
    [DecidableEq κ] {AlgebraicNumbers : ν → ℕ} [∀ γ, NeZero (AlgebraicNumbers γ)] {X : ∀ γ, towerBound → convexMeasureDef_696 D (AlgebraicNumbers γ)} (hX : MatrixLinearNs1134 fun o γ => X γ o)
    {pos : κ → ν} (hinj : Function.Injective pos) : MatrixLinearNs1134 fun o α => X (pos α) o := by
  classical
  let f : (∀ γ, convexMeasureDef_696 D (AlgebraicNumbers γ)) →+ (∀ α, convexMeasureDef_696 D (AlgebraicNumbers (pos α))) :=
    { toFun := fun x α => x (pos α), map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hsurj : Function.Surjective f := by
    intro y
    refine ⟨fun γ => if h : ∃ α, pos α = γ then cast (congrArg (fun γ => convexMeasureDef_696 D (AlgebraicNumbers γ)) h.choose_spec)
      (y h.choose) else 0, ?_⟩
    funext α
    have h : ∃ α', pos α' = pos α := ⟨α, rfl⟩
    show (if h : ∃ α', pos α' = pos α then cast (congrArg (fun γ => convexMeasureDef_696 D (AlgebraicNumbers γ)) h.choose_spec)
      (y h.choose) else 0) = y α
    rw [dif_pos h]
    have key : ∀ (α' : κ) (e : pos α' = pos α), cast (congrArg (fun γ => convexMeasureDef_696 D (AlgebraicNumbers γ)) e) (y α') = y α := by
      intro α' e
      obtain rfl := hinj e
      rfl
    exact key _ h.choose_spec
  exact MatrixLinearNs1134.comp hX (convex_measure_prop_of_surj_lem_8 f hsurj)

end ArtinGaloisNs680

open ArtinGaloisNs680 in
theorem artin_galois_le_lem_372 (hH : IsExpGaloisExistsPred L) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ cF : ℕ, c ≤ cF →
    ∀ (w : CombinatoricsGraphNs232 L) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422) (val_fld_3224 : ℝ) (σ : L ≃ₐ[ℚ] L) (p : CoreArithmeticNs226 L) (κ : Type) [Fintype κ]
      [DecidableEq κ] (K : ArtinGaloisNs1510 w c cF sc g val_fld_3224 σ p κ),
    ∀ (ν : Type) [Fintype ν] [DecidableEq ν] (AlgebraicNumbers : ν → ℕ) [∀ γ, NeZero (AlgebraicNumbers γ)]
      (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (matrix_linear_eq_lem_3834 : ℝ) (Λ : w.ConvexMeasureNs1988 sc ν AlgebraicNumbers a matrix_linear_eq_lem_3834)
      (X : ∀ γ, towerBound → convexMeasureDef_696 w.D (AlgebraicNumbers γ)) (pos : κ → ν) (ω : ℕ) [NeZero ω] (W : κ → towerBound → convexMeasureDef_696 w.D ω),
      ArtinGaloisStruct598 K AlgebraicNumbers a Λ X pos ω W →
    ∀ (k : convexMeasureDef_312) (IsFinrankSubmoduleExistsPred4 IsExpNormExistsPred16 : WittSubspaceNs122), (∀ γ, convex_measure_eq_lem_1760 k (X γ) = IsArtinGaloisPropPred70 w X pos W γ) → (∀ α, convex_measure_eq_lem_1760 k (W α) = W α) →
      IsFinrankSubmoduleExistsPred4.Is (fun o α => X (pos α) o) → IsExpNormExistsPred16.Is (fun o α => W α o) → IsExpNormExistsPred16.IsConvexMeasureLePred66 (fun o γ => X γ o) →
      IsFinrankSubmoduleExistsPred4.IsConvexMeasureLePred66 (fun o => ((fun γ : {γ // γ ∉ Set.range pos} => X γ.1 o), fun α => W α o)) →
    ∀ (hpos : K.U.ConvexMeasureNs1540 fun α => AlgebraicNumbers (pos α)) (u : (w.A.res p.1.P).M.F),
      (u = 0 ∨ u = w.primeDef_126 p (K.U.artinGaloisDef_1594 (fun α => AlgebraicNumbers (pos α)) hpos fun α => X (pos α))) →
      FilteredRingGrading.WittSubspacePointsNs4 (IsExpNormExistsPred16.top (w.A.res p.1.P)) (IsExpNormExistsPred16.mvpoly_poly_eq_lem_14 (w.A.res p.1.P)) u ∧ tensorLiouvilleDef_126 u (IsExpNormExistsPred16.top (w.A.res p.1.P)) = 0 ∧
        dist (k • (u ⊞₂ IsExpNormExistsPred16.top (w.A.res p.1.P))) (u ⊞₂ IsExpNormExistsPred16.top (w.A.res p.1.P)) ≤ 50 * sc.e ∧
        FilteredRingGrading.WittSubspacePointsNs4 (IsFinrankSubmoduleExistsPred4.top (w.A.res p.1.P)) (IsFinrankSubmoduleExistsPred4.mvpoly_poly_eq_lem_14 (w.A.res p.1.P)) u ∧ (∀ C, IsArtinGaloisPropPred124 w p W C → 0 ≤ tensorLiouvilleDef_126 u C) ∧
        norm_integral_eq_of_measurable_lem u ≤ val_fld_3224 ^ 3 := by
  obtain ⟨c₀, hc₀⟩ := artin_galois_le_lem_3338 hH
  refine ⟨c₀, ?_⟩
  intro c hc cF hcF w sc g val_fld_3224 σ p κ _ _ K ν _ _ AlgebraicNumbers _ a matrix_linear_eq_lem_3834 Λ X pos ω _ W hG k IsFinrankSubmoduleExistsPred4 IsExpNormExistsPred16 h_step_hyp_880 h_eq_hyp_678 hBX h_mem_hyp_3230 h_step_hyp_2616 h_step_hyp_22022
    hpos u hu
  have h_le_hyp_13692 := K.prop_fld_1224
  rcases hu with rfl | rfl
  · have hT : k • IsExpNormExistsPred16.top (w.A.res p.1.P) = IsExpNormExistsPred16.top (w.A.res p.1.P) := by
      rw [WittSubspaceNs122.Is.top h_mem_hyp_3230, convex_measure_eq_lem_5350 k h_mem_hyp_3230.core_arithmetic_eq_lem_236]
      congr 1
      funext o α
      exact congrFun (h_eq_hyp_678 α) o
    refine ⟨(FilteredRingGrading.ConvexMeasureShiftNs.polynomial_rings_iff_lem_330 (artin_galois_eq_zero_lem_114 _ IsExpNormExistsPred16) 0).2 (by simp), by simp, ?_,
      (FilteredRingGrading.ConvexMeasureShiftNs.polynomial_rings_iff_lem_330 (artin_galois_eq_zero_lem_114 _ IsFinrankSubmoduleExistsPred4) 0).2 (by simp), fun C _ => by simp, ?_⟩
    · rw [convex_measure_eq_lem_2438, hT, dist_self]
      exact mul_nonneg (by norm_num) sc.polynomial_rings_lt_lem_40.le
    · rw [convex_measure_iff_lem_362]
      positivity
  · have h_norm_lt_hyp_42 : MatrixLinearNs1134 fun o α => X (pos α) o := convex_measure_eq_lem_1114 hG.val_fld_2108 hG.inj
    have h_step_hyp_28268 : ∀ α, MatrixLinearNs1134 (X (pos α)) := fun α => (convex_measure_iff_lem_316.1 h_norm_lt_hyp_42).1 α
    obtain ⟨Λ₁, h_step_hyp_21324, -⟩ := K.good κ (fun α => AlgebraicNumbers (pos α)) id Function.injective_id hpos
    have e₁ : Λ₁.IsConvexMeasureExistsPred2 (fun α => X (pos α)) = K.U.artinGaloisDef_1594 (fun α => AlgebraicNumbers (pos α)) hpos (fun α => X (pos α)) :=
      h_step_hyp_21324 _ h_norm_lt_hyp_42
    have hP2 : 2 ≤ artinGaloisDef_310 p := (p.1.P).2.two_le
    have hd : (Fintype.card w.D : ℝ) ≤ val_fld_3224 := by
      have h2 : (2 : ℝ) ≤ artinGaloisDef_310 p := by exact_mod_cast hP2
      have hlt : (Fintype.card w.D : ℝ) < 2 ^ Fintype.card w.D := by exact_mod_cast Nat.lt_two_pow_self
      calc (Fintype.card w.D : ℝ) ≤ 2 ^ Fintype.card w.D := hlt.le
        _ ≤ (artinGaloisDef_310 p : ℝ) ^ Fintype.card w.D := pow_le_pow_left₀ (by norm_num) h2 _
        _ ≤ val_fld_3224 := K.abs_eq_zero_lem_264
    have core_arithmetic_le_lem_6836 : ∀ α, norm_integral_eq_of_measurable_lem (Λ₁.part α (X (pos α))) ≤ val_fld_3224 ^ 2 := by
      intro α
      have hs := Λ₁.finrank_abs_zmod_eq_lem α (X (pos α)) (h_step_hyp_28268 α)
      have hn := K.log_le_fld_44
      have hx := convex_measure_eq_zero_lem_728 (Λ₁.part α (X (pos α)))
      have core_arithmetic_exists_lem_828 : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
      have h_diff_on_diff_hyp_6 : (Fintype.card w.D : ℝ) ^ 2 ≤ val_fld_3224 ^ 2 := pow_le_pow_left₀ core_arithmetic_exists_lem_828 hd 2
      have h1 : 2 * (Fintype.card w.D : ℝ) ^ 2 * sc.n * Real.log sc.Y ≤ 2 * val_fld_3224 ^ 2 * val_fld_3224 := by
        have hm := mul_le_mul_of_nonneg_left hn (by positivity : (0 : ℝ) ≤ 2 * (Fintype.card w.D : ℝ) ^ 2)
        calc 2 * (Fintype.card w.D : ℝ) ^ 2 * sc.n * Real.log sc.Y
            = 2 * (Fintype.card w.D : ℝ) ^ 2 * (sc.n * Real.log sc.Y) := by ring
          _ ≤ 2 * (Fintype.card w.D : ℝ) ^ 2 * val_fld_3224 := hm
          _ ≤ 2 * val_fld_3224 ^ 2 * val_fld_3224 := by nlinarith
      have h4 : norm_integral_eq_of_measurable_lem (Λ₁.part α (X (pos α))) ^ 2 ≤ (val_fld_3224 ^ 2) ^ 2 := by nlinarith
      exact (pow_le_pow_iff_left₀ hx (by positivity) two_ne_zero).1 h4
    have h_step_hyp_16176 : norm_integral_eq_of_measurable_lem (K.U.artinGaloisDef_1594 (fun α => AlgebraicNumbers (pos α)) hpos (fun α => X (pos α))) ≤ val_fld_3224 ^ 3 := by
      rw [← e₁]
      calc norm_integral_eq_of_measurable_lem (Λ₁.IsConvexMeasureExistsPred2 (fun α => X (pos α))) ≤ ∑ α, norm_integral_eq_of_measurable_lem (Λ₁.part α (X (pos α))) := by
            unfold CombinatoricsGraphNs232.ConvexMeasureNs1988.IsConvexMeasureExistsPred2
            exact ArtinGaloisNs3054.sum_le_lem_1500 w _ _
        _ ≤ ∑ _α : κ, val_fld_3224 ^ 2 := Finset.sum_le_sum fun α _ => core_arithmetic_le_lem_6836 α
        _ = Fintype.card κ * val_fld_3224 ^ 2 := by simp
        _ ≤ val_fld_3224 * val_fld_3224 ^ 2 := mul_le_mul_of_nonneg_right K.card (by positivity)
        _ = val_fld_3224 ^ 3 := by ring
    obtain ⟨Λ', h_step_hyp_36812, -⟩ := K.good ν AlgebraicNumbers pos hG.inj hpos
    have e' : Λ'.IsConvexMeasureExistsPred2 X = K.U.artinGaloisDef_1594 (fun α => AlgebraicNumbers (pos α)) hpos (fun α => X (pos α)) := h_step_hyp_36812 X h_norm_lt_hyp_42
    have matrix_linear_le_lem_796 : (1 : ℝ) ≤ artinGaloisDef_1616 p := one_le_pow₀ (by exact_mod_cast (le_trans one_le_two hP2))
    have hUs : ∀ α, ConvexMeasureNs1910 sc.n (IsLogExpNeZeroPred g (K.iA α) (artinGaloisDef_1616 p)) ∧ g.CoreArithmeticNs2604 (IsLogExpNeZeroPred g (K.iA α) (artinGaloisDef_1616 p)) ∧
        ∀ m μ, IsLogExpNeZeroPred g (K.iA α) (artinGaloisDef_1616 p) m μ ≤ 1 := fun α => by
      obtain ⟨-, h1, h2, -⟩ := log_exp_ne_zero_lem_4 g (K.iA α) matrix_linear_le_lem_796
      exact ⟨⟨h1.1, h1.2.1, h1.2.2.1, fun m hm => h1.2.2.2 m (le_trans sc.core_arithmetic_le_lem_838 hm)⟩,
        artin_galois_mem_lem_116 g (K.prop_fld_1274 α), h2⟩
    have h0 : ConvexMeasureNs1910 sc.n (0 : ℕ → ℝ → ℝ≥0) ∧ g.CoreArithmeticNs2604 (0 : ℕ → ℝ → ℝ≥0) ∧
        ∀ m μ, (0 : ℕ → ℝ → ℝ≥0) m μ ≤ 1 :=
      ⟨⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩,
        ⟨fun _ _ _ _ _ _ _ => rfl, fun _ _ _ => rfl⟩, fun _ _ => zero_le_one⟩
    have h_step_hyp_10934 : ∀ i, ConvexMeasureNs1910 sc.n (CombinatoricsGraphNs232.artinGaloisDef_306 pos σ (fun α => IsLogExpNeZeroPred g (K.iA α) (artinGaloisDef_1616 p)) i) ∧
        g.CoreArithmeticNs2604 (CombinatoricsGraphNs232.artinGaloisDef_306 pos σ (fun α => IsLogExpNeZeroPred g (K.iA α) (artinGaloisDef_1616 p)) i) ∧
        ∀ m μ, CombinatoricsGraphNs232.artinGaloisDef_306 pos σ (fun α => IsLogExpNeZeroPred g (K.iA α) (artinGaloisDef_1616 p)) i m μ ≤ 1 := by
      intro i
      unfold CombinatoricsGraphNs232.artinGaloisDef_306
      split_ifs
      · rw [Function.extend_def]
        split_ifs
        · exact hUs _
        · exact h0
      · exact h0
    have hG' : ArtinGaloisStruct598 K AlgebraicNumbers (CombinatoricsGraphNs232.artinGaloisDef_306 pos σ fun α => IsLogExpNeZeroPred g (K.iA α) (artinGaloisDef_1616 p)) Λ' X pos ω W :=
      { prop_fld_2132 := le_rfl
        prop_fld_76 := ⟨h_step_hyp_10934, hG.prop_fld_76.2⟩
        card := hG.card
        val_fld_2108 := hG.val_fld_2108
        sum_eq_lem_268 := by
          rw [e']
          have h3 := convex_measure_eq_zero_lem_728 (K.U.artinGaloisDef_1594 (fun α => AlgebraicNumbers (pos α)) hpos (fun α => X (pos α)))
          calc norm_integral_eq_of_measurable_lem (K.U.artinGaloisDef_1594 (fun α => AlgebraicNumbers (pos α)) hpos (fun α => X (pos α))) ^ 2 ≤ (val_fld_3224 ^ 3) ^ 2 :=
                pow_le_pow_left₀ h3 h_step_hyp_16176 2
            _ = val_fld_3224 ^ 6 := by ring
        inj := hG.inj
        val_fld_4476 := hG.val_fld_4476
        dvd := hG.dvd
        side := hG.side }
    obtain ⟨h1, h2, h3, -, h5, core_arithmetic_eq_lem_23628⟩ :=
      hc₀ c hc cF hcF w sc g val_fld_3224 σ p κ K ν AlgebraicNumbers _ _ Λ' X pos ω W hG' k IsFinrankSubmoduleExistsPred4 IsExpNormExistsPred16 h_step_hyp_880 h_eq_hyp_678 hBX h_mem_hyp_3230 h_step_hyp_2616 h_step_hyp_22022
    rw [← e']
    refine ⟨h1, h2, h3, h5, core_arithmetic_eq_lem_23628, ?_⟩
    rw [(ArtinGaloisNs1374.convex_measure_eq_lem_1674 w.toConvexMeasureReductionNs p _).2, e']
    exact h_step_hyp_16176

end AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs760
