module

public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs618ConvexMeasureEq
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618ConvexMeasureLePart3
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618AbsLeZmodPart2
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureLePart14
public import Proofs.ConvexMeasure.ConvexMeasureNs72ConvexMeasureLePart2
public import Proofs.ConvexMeasure.MatrixLinearNs370ResConvexMeasureLe
public import Proofs.ConvexMeasure.ConvexMeasureNs878ConeAbelianHeightsMem
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618CoreArithmeticAbs
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs618AbsZmodStruct
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs618CombinatoricsGraphEqPart2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace AnalyticZeroFree
open PlacedTensorLiouville CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs370

variable (w : CombinatoricsGraphNs232) {sc : CoreArithmeticNs3364} {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ} [∀ α, NeZero (q α)]

private theorem artin_galois_le_lem_704 {A : MatrixLinearNs110} {ι : Type} (l : List ι) (u v : ι → A.M.F) :
    dist ((l.map u).foldr (· ⊞₂ ·) 0) ((l.map v).foldr (· ⊞₂ ·) 0) ≤
      (l.map fun i => dist (u i) (v i)).sum := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (convex_measure_eq_lem_7224 _ _ _ _).trans (add_le_add le_rfl ih)

private theorem sum_le_lem_600 {A : MatrixLinearNs110} {ι : Type} (s : Finset ι) (u v : ι → A.M.F) :
    dist (core_arithmetic_prop_lem_1546 s u) (core_arithmetic_prop_lem_1546 s v) ≤ ∑ i ∈ s, dist (u i) (v i) := by
  unfold core_arithmetic_prop_lem_1546
  rw [← Finset.sum_map_toList]
  exact artin_galois_le_lem_704 _ _ _

private theorem artin_galois_le_lem_2566 {A : MatrixLinearNs110} {ι : Type} (l : List ι) (z : A.M.F) (u : ι → A.M.F) :
    (l.map fun i => tensorLiouvilleDef_126 z (u i)).sum ≤ tensorLiouvilleDef_126 z ((l.map u).foldr (· ⊞₂ ·) 0) := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (add_le_add le_rfl ih).trans (convex_measure_le_lem_3684 _ _ _)

private theorem sum_le_lem_618 {A : MatrixLinearNs110} {ι : Type} (s : Finset ι) (u : ι → A.M.F) (z : A.M.F) :
    ∑ i ∈ s, tensorLiouvilleDef_126 (u i) z ≤ tensorLiouvilleDef_126 (core_arithmetic_prop_lem_1546 s u) z := by
  rw [convex_measure_eq_lem_500]
  simp_rw [convex_measure_eq_lem_500 (u _) z]
  unfold core_arithmetic_prop_lem_1546
  rw [← Finset.sum_map_toList]
  exact artin_galois_le_lem_2566 _ _ _

private theorem combinatorics_graph_ne_of_zmod_lem {m : ℕ} (X X' : towerBound → ZMod m) :
    card_abs_prod_le_lem (fun ω => core_arithmetic_iff_lem_206 X ω ≠ core_arithmetic_iff_lem_206 X' ω) ≤ card_abs_prod_le_lem (fun ω => X ω ≠ X' ω) :=
  PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs72.convex_measure_iff_lem_124 fun ω h heq => h (by unfold core_arithmetic_iff_lem_206; rw [heq])

private theorem log_card_le_lem_100 {A : MatrixLinearNs110} {Γ : Type} (Z : towerBound → Γ) : ConvexMeasureConeNs2 Z (0 : A.M.F) := fun g _ => convex_measure_eq_zero_lem_972 g

theorem CombinatoricsGraphNs232.artin_galois_prop_of_log_card_lem_28 {a : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.ConvexMeasureNs1206 sc (q α) (a α)) (X X' : ∀ α, towerBound → ZMod (q α))
    {Δ : σ → Type} [∀ α, Fintype (Δ α)] (W : ∀ α, towerBound → Δ α)
    (hΔ : ∀ α, Real.log (Fintype.card (Δ α)) ≤ sc.T) (hU : MatrixLinearNs1134 fun ω α => (X α ω, W α ω))
    (hX' : ∀ α, MatrixLinearNs1134 (X' α)) (κ : ∀ α, Δ α → ℤ) {τ₀ : ℝ} (h_step_hyp_15398 : τ₀ ≤ 1 / 4)
    (hκ : ∀ α d, |(κ α d : ℝ)| ≤ τ₀ * q α)
    (hpr : ∀ α, card_abs_prod_le_lem (fun ω => X' α ω ≠ mvpolyPolyDef_12 (X α) (fun ω => κ α (W α ω)) ω) ≤ τ₀) :
    dist (w.IsZmodEqPred2 J X' ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun ω α => W α ω))
        (w.IsZmodEqPred2 J X ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun ω α => W α ω)) ≤
      Fintype.card σ * (70 * sc.e + 40 * coreArithmeticDef_620 (2 * τ₀ + 2 * sc.τ) sc.T) := by
  obtain ⟨hV1, h_step_hyp_58730⟩ := convex_measure_iff_lem_316.1 hU
  have h_det_hyp_82 : ∀ α, MatrixLinearNs1134 (X α) := fun α => (convex_measure_iff_lem_102.1 (hV1 α)).1
  have h_le_hyp_8298 : ∀ α, MatrixLinearNs1134 (W α) := fun α => (convex_measure_iff_lem_102.1 (hV1 α)).2.1
  have h_le_hyp_4652 : ∀ α, Indep (X α) (W α) := fun α => (convex_measure_iff_lem_102.1 (hV1 α)).2.2
  have h_step_hyp_32896 : ∀ α, MatrixLinearNs1134 (mvpolyPolyDef_12 (X α) (fun ω => κ α (W α ω))) := fun α =>
    (Indep.wittSubspaceDef_454 (h_det_hyp_82 α) (h_le_hyp_4652 α) fun d => Equiv.addRight ((κ α d : ℤ) : ZMod (q α))).1
  have hΦ : 0 ≤ coreArithmeticDef_620 (2 * τ₀ + 2 * sc.τ) sc.T := by unfold coreArithmeticDef_620; positivity
  have h_step_hyp_44304 : CombinatoricsGraphNs454 W := core_arithmetic_eq_lem_23552 h_step_hyp_58730 fun α => Prod.snd
  have h_le_hyp_1532 : IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun ω α => W α ω) = core_arithmetic_prop_lem_1546 Finset.univ fun α => IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (W α) := by
    have h := sum_eq_of_inj_lem_16 w.A.toConvexMeasureNs210 ⟨(2 : ℚ), by norm_num, by norm_num⟩ h_step_hyp_44304 (fun α => (h_le_hyp_8298 α).1)
      (e := id) Function.injective_id
    refine h.trans ?_
    unfold coreArithmeticDef_1216
    refine convex_measure_eq_lem_5068 fun α _ => ?_
    simp [Finset.sum_apply, Pi.single_apply]
  have hF : ∀ α, (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (W α)).integrable_integral_eq_of_tendsto_lem = 0 ∧
      ConvexMeasureConeNs2 (fun ω => (X α ω, W α ω)) (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (W α)) := fun α =>
    ⟨combinatorics_graph_eq_zero_lem_344 _ (h_le_hyp_8298 α).1, (convex_measure_eq_lem_6708 (h_le_hyp_8298 α).1).mono fun ω ω' h => congrArg Prod.snd h⟩
  have matrix_eq_zero_lem_168 : ∀ α, ((J α).Y (X α)).integrable_integral_eq_of_tendsto_lem = 0 ∧ ConvexMeasureConeNs2 (fun ω => (X α ω, W α ω)) ((J α).Y (X α)) := fun α =>
    ⟨(J α).toArtinGaloisNs814.mean _ (h_det_hyp_82 α), ((J α).toArtinGaloisNs814.fix _ (h_det_hyp_82 α)).mono fun ω ω' h => congrArg Prod.fst h⟩
  have h_step_hyp_40812 : ∀ α, ((J α).Y (mvpolyPolyDef_12 (X α) (fun ω => κ α (W α ω)))).integrable_integral_eq_of_tendsto_lem = 0 ∧
      ConvexMeasureConeNs2 (fun ω => (X α ω, W α ω)) ((J α).Y (mvpolyPolyDef_12 (X α) (fun ω => κ α (W α ω)))) := fun α =>
    ⟨(J α).toArtinGaloisNs814.mean _ (h_step_hyp_32896 α), ((J α).toArtinGaloisNs814.fix _ (h_step_hyp_32896 α)).mono fun ω ω' h => by
      have h1 : X α ω = X α ω' := congrArg Prod.fst h
      have h2 : W α ω = W α ω' := congrArg Prod.snd h
      simp only [mvpolyPolyDef_12, h1, h2]⟩
  have abelianHeightsDef_526 := IsMvpolyPolyEqPred34 h_step_hyp_58730 matrix_eq_zero_lem_168 hF
  have r1 := IsMvpolyPolyEqPred34 h_step_hyp_58730 h_step_hyp_40812 hF
  calc dist (w.IsZmodEqPred2 J X' ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun ω α => W α ω))
        (w.IsZmodEqPred2 J X ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun ω α => W α ω))
      ≤ dist (w.IsZmodEqPred2 J X' ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun ω α => W α ω))
          (w.IsZmodEqPred2 J (fun α => mvpolyPolyDef_12 (X α) (fun ω => κ α (W α ω))) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun ω α => W α ω)) +
        dist (w.IsZmodEqPred2 J (fun α => mvpolyPolyDef_12 (X α) (fun ω => κ α (W α ω))) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun ω α => W α ω))
          (w.IsZmodEqPred2 J X ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun ω α => W α ω)) := dist_triangle _ _ _
    _ ≤ ∑ _α : σ, (20 * sc.e + 20 * coreArithmeticDef_620 (2 * τ₀ + 2 * sc.τ) sc.T) +
        ∑ _α : σ, (50 * sc.e + 20 * coreArithmeticDef_620 (2 * τ₀ + 2 * sc.τ) sc.T) := by
      gcongr
      · refine (convex_measure_eq_lem_7224 _ _ _ _).trans ?_
        rw [dist_self, add_zero]
        unfold CombinatoricsGraphNs232.IsZmodEqPred2
        refine (sum_le_lem_600 _ _ _).trans (Finset.sum_le_sum fun α _ => ?_)
        exact CombinatoricsGraphNs232.ConvexMeasureNs1206.convex_measure_le_of_zmod_lem_176 w (J α) (J α) (hX' α) (h_step_hyp_32896 α) h_step_hyp_15398
          ((combinatorics_graph_ne_of_zmod_lem _ _).trans (hpr α))
      · rw [h_le_hyp_1532]
        unfold CombinatoricsGraphNs232.IsZmodEqPred2
        rw [abelianHeightsDef_526.1, r1.1]
        refine (sum_le_lem_600 _ _ _).trans (Finset.sum_le_sum fun α _ => ?_)
        have hH : H (W α) ≤ sc.G := ((log_card_sum_le_lem_20 (h_le_hyp_8298 α).1).trans (hΔ α)).trans sc.polynomial_rings_le_lem_1844
        exact CombinatoricsGraphNs232.ConvexMeasureNs1206.convex_measure_le_of_abs_zmod_lem_6 w (J α) (h_det_hyp_82 α) (h_le_hyp_8298 α).1 (h_le_hyp_4652 α) hH (κ α) h_step_hyp_15398 (hκ α)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring

theorem CombinatoricsGraphNs232.card_le_lem_378 {a : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.ConvexMeasureNs1206 sc (q α) (a α)) {s : σ → ℝ≥0} {s₀ : ℝ≥0}
    (hs : ∀ α, s α ≤ s₀) (X X' : ∀ α, towerBound → ZMod (q α)) (hX : ∀ α, MatrixLinearNs1134 (X α)) (hX' : ∀ α, MatrixLinearNs1134 (X' α))
    {τ₀ : ℝ} (h_step_hyp_15398 : τ₀ ≤ 1 / 4) (hpr : ∀ α, card_abs_prod_le_lem (fun ω => X α ω ≠ X' α ω) ≤ τ₀) :
    dist (w.IsZmodZmodEqPred12 J s X) (w.IsZmodZmodEqPred12 J s X') ≤ Fintype.card σ * s₀ * (20 * sc.e + 20 * coreArithmeticDef_620 (2 * τ₀ + 2 * sc.τ) sc.T) := by
  unfold CombinatoricsGraphNs232.IsZmodZmodEqPred12
  refine (sum_le_lem_600 _ _ _).trans ?_
  have hE : 0 ≤ 20 * sc.e + 20 * coreArithmeticDef_620 (2 * τ₀ + 2 * sc.τ) sc.T := by
    have := sc.polynomial_rings_lt_lem_40
    unfold coreArithmeticDef_620
    positivity
  calc ∑ α, dist (s α • (J α).Y (X α)) (s α • (J α).Y (X' α))
      ≤ ∑ _α : σ, (s₀ : ℝ) * (20 * sc.e + 20 * coreArithmeticDef_620 (2 * τ₀ + 2 * sc.τ) sc.T) := by
        refine Finset.sum_le_sum fun α _ => ?_
        rw [CoreArithmeticNs3666.convex_measure_eq_zero_lem]
        have h1 := CombinatoricsGraphNs232.ConvexMeasureNs1206.convex_measure_le_of_zmod_lem_176 w (J α) (J α) (hX α) (hX' α) h_step_hyp_15398
          ((combinatorics_graph_ne_of_zmod_lem _ _).trans (hpr α))
        exact mul_le_mul (NNReal.coe_le_coe.2 (hs α)) h1 dist_nonneg s₀.coe_nonneg
    _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring

theorem CombinatoricsGraphNs232.card_sum_le_lem_88 {a : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.ConvexMeasureNs1206 sc (q α) (a α)) {s : σ → ℝ≥0} {s₀ : ℝ≥0}
    (hs : ∀ α, s α ≤ s₀) (X : ∀ α, towerBound → ZMod (q α)) (hX : ∀ α, MatrixLinearNs1134 (X α)) (B : WittSubspaceNs122)
    (hB : norm_integral_eq_of_measurable_lem (B.top w.A.toConvexMeasureNs210) ^ 2 ≤ sc.T ^ 2) :
    -(∑ α, (s α : ℝ) * IsPrimeSumIntegralNeZeroPred sc.n (a α)) - Fintype.card σ * s₀ * (100 * sc.e * sc.T ^ 2) ≤
      tensorLiouvilleDef_126 (w.IsZmodZmodEqPred12 J s X) (B.mvpoly_poly_eq_lem_14 w.A.toConvexMeasureNs210) := by
  unfold CombinatoricsGraphNs232.IsZmodZmodEqPred12
  refine le_trans ?_ (sum_le_lem_618 _ _ _)
  have hK : 0 ≤ 100 * sc.e * sc.T ^ 2 := by
    have := sc.polynomial_rings_lt_lem_40
    positivity
  calc -(∑ α, (s α : ℝ) * IsPrimeSumIntegralNeZeroPred sc.n (a α)) - Fintype.card σ * s₀ * (100 * sc.e * sc.T ^ 2)
      = ∑ α, ((s α : ℝ) * (-IsPrimeSumIntegralNeZeroPred sc.n (a α) - 100 * sc.e * sc.T ^ 2) +
          ((s α : ℝ) - s₀) * (100 * sc.e * sc.T ^ 2)) := by
        simp only [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_sub_distrib, mul_sub, mul_neg,
          Finset.sum_neg_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring
    _ ≤ ∑ α, tensorLiouvilleDef_126 (s α • (J α).Y (X α)) (B.mvpoly_poly_eq_lem_14 w.A.toConvexMeasureNs210) := by
        refine Finset.sum_le_sum fun α _ => ?_
        rw [convex_measure_eq_lem_1146]
        have h1 := CombinatoricsGraphNs232.ConvexMeasureNs1206.convex_measure_le_of_zmod_lem_84 w (J α) (hX α) B hB
        have h2 : ((s α : ℝ) - s₀) * (100 * sc.e * sc.T ^ 2) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (NNReal.coe_le_coe.2 (hs α))) hK
        have h3 := mul_le_mul_of_nonneg_left h1 (s α).coe_nonneg
        linarith

theorem CombinatoricsGraphNs232.card_le_lem_298 {a : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.ConvexMeasureNs1206 sc (q α) (a α)) (X : ∀ α, towerBound → ZMod (q α))
    (hX : ∀ α, MatrixLinearNs1134 (X α)) {Δ : Type} (Z : towerBound → Δ) (IsConvexMeasureExistsPred82 : Loc Z) (hH : H Z ≤ sc.T) :
    -(100 * Fintype.card σ * sc.e * sc.T) ≤ tensorLiouvilleDef_126 (w.IsZmodEqPred2 J X) (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 Z) := by
  unfold CombinatoricsGraphNs232.IsZmodEqPred2
  refine le_trans ?_ (sum_le_lem_618 _ _ _)
  calc -(100 * Fintype.card σ * sc.e * sc.T) = ∑ _α : σ, -(100 * sc.e * sc.T) := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring
    _ ≤ _ := Finset.sum_le_sum fun α _ => CombinatoricsGraphNs232.ConvexMeasureNs1206.convex_measure_le_of_zmod_lem_148 w (J α) (hX α) IsConvexMeasureExistsPred82 hH

theorem CombinatoricsGraphNs232.artin_galois_prop_lem_858 {b a c : σ → ℕ → ℝ → ℝ≥0} {val_fld_1148 mvpolyPolyMvpolyDef_40 : σ → ℕ} [∀ α, NeZero (val_fld_1148 α)] [∀ α, NeZero (mvpolyPolyMvpolyDef_40 α)]
    (J : ∀ α, w.ConvexMeasureNs1206 sc (q α) (b α)) (CoreArithmeticNs896 : ∀ α, w.ConvexMeasureNs1206 sc (val_fld_1148 α) (a α)) (CoreArithmeticNs684 : ∀ α, w.ConvexMeasureNs1206 sc (mvpolyPolyMvpolyDef_40 α) (c α))
    {s : σ → ℝ≥0} {s₀ : ℝ≥0} (hs : ∀ α, s α ≤ s₀) (X Z : ∀ α, towerBound → ZMod (q α))
    (U₀ : ∀ α, towerBound → ZMod (val_fld_1148 α)) (IsArtinGaloisLtPred22 : ∀ α, towerBound → ZMod (mvpolyPolyMvpolyDef_40 α))
    (hU : MatrixLinearNs1134 fun ω α => (Z α ω, U₀ α ω, IsArtinGaloisLtPred22 α ω))
    (h_fin_place_prod_eq_hyp_2 : ∀ α, IsConvexMeasureEqPred184 (X α) (fun ω => (Z α ω, U₀ α ω, IsArtinGaloisLtPred22 α ω))) (hXY : ∀ α, MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (X α) (IsArtinGaloisLtPred22 α)))
    {τ₀ : ℝ} (h_step_hyp_15398 : τ₀ ≤ 1 / 4) (hpr : ∀ α, card_abs_prod_le_lem (fun ω => core_arithmetic_iff_lem_206 (X α) ω ≠ core_arithmetic_iff_lem_206 (Z α) ω + core_arithmetic_iff_lem_206 (U₀ α) ω) ≤ τ₀) :
    ∑ α, (s α : ℝ) * sumIntegralDef sc.n (b α) (a α) -
        Fintype.card σ * s₀ * (10000 * √sc.T * (sc.e + coreArithmeticDef_620 (2 * τ₀ + 2 * sc.τ) sc.T)) ≤
      tensorLiouvilleDef_126 (w.IsZmodEqPred2 J X) ((w.IsZmodZmodEqPred12 CoreArithmeticNs896 s U₀ ⊞₂ w.IsZmodZmodEqPred12 CoreArithmeticNs684 s IsArtinGaloisLtPred22) ⊞₂ coreArithmeticDef_1216 w.A.toConvexMeasureNs210 Z s) := by
  obtain ⟨val_fld_5822, h_step_hyp_51326⟩ := convex_measure_iff_lem_316.1 hU
  have hE : 0 ≤ 10000 * √sc.T * (sc.e + coreArithmeticDef_620 (2 * τ₀ + 2 * sc.τ) sc.T) := by
    have := sc.polynomial_rings_lt_lem_40
    unfold coreArithmeticDef_620
    positivity
  have h_det_hyp_82 : ∀ α, MatrixLinearNs1134 (X α) := fun α => (convex_measure_iff_lem_102.1 (hXY α)).1
  have h_step_hyp_21332 : ∀ α, MatrixLinearNs1134 (Z α) := fun α => (convex_measure_iff_lem_102.1 (val_fld_5822 α)).1
  have h_step_hyp_45856 : ∀ α, MatrixLinearNs1134 (U₀ α) := fun α => (convex_measure_iff_lem_102.1 (convex_measure_iff_lem_102.1 (val_fld_5822 α)).2.1).1
  have h_step_hyp_43900 : ∀ α, MatrixLinearNs1134 (IsArtinGaloisLtPred22 α) := fun α => (convex_measure_iff_lem_102.1 (convex_measure_iff_lem_102.1 (val_fld_5822 α)).2.1).2.1
  have hA : ∀ α, (s α • (CoreArithmeticNs896 α).Y (U₀ α)).integrable_integral_eq_of_tendsto_lem = 0 ∧
      ConvexMeasureConeNs2 (fun ω => (Z α ω, U₀ α ω, IsArtinGaloisLtPred22 α ω)) (s α • (CoreArithmeticNs896 α).Y (U₀ α)) := fun α =>
    ⟨by rw [FilteredRingGrading.integral_le_lem_12, (CoreArithmeticNs896 α).toArtinGaloisNs814.mean _ (h_step_hyp_45856 α), mul_zero],
      (ConvexMeasureNs506.convex_measure_eq_lem_7566 ((CoreArithmeticNs896 α).toArtinGaloisNs814.fix _ (h_step_hyp_45856 α)) _).mono fun ω ω' h => congrArg (fun t => t.2.1) h⟩
  have hC : ∀ α, (s α • (CoreArithmeticNs684 α).Y (IsArtinGaloisLtPred22 α)).integrable_integral_eq_of_tendsto_lem = 0 ∧
      ConvexMeasureConeNs2 (fun ω => (Z α ω, U₀ α ω, IsArtinGaloisLtPred22 α ω)) (s α • (CoreArithmeticNs684 α).Y (IsArtinGaloisLtPred22 α)) := fun α =>
    ⟨by rw [FilteredRingGrading.integral_le_lem_12, (CoreArithmeticNs684 α).toArtinGaloisNs814.mean _ (h_step_hyp_43900 α), mul_zero],
      (ConvexMeasureNs506.convex_measure_eq_lem_7566 ((CoreArithmeticNs684 α).toArtinGaloisNs814.fix _ (h_step_hyp_43900 α)) _).mono fun ω ω' h => congrArg (fun t => t.2.2) h⟩
  have hF : ∀ α, (s α • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (Z α)).integrable_integral_eq_of_tendsto_lem = 0 ∧
      ConvexMeasureConeNs2 (fun ω => (Z α ω, U₀ α ω, IsArtinGaloisLtPred22 α ω)) (s α • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (Z α)) := fun α =>
    ⟨by rw [FilteredRingGrading.integral_le_lem_12, combinatorics_graph_eq_zero_lem_344 _ (h_step_hyp_21332 α).1, mul_zero],
      (ConvexMeasureNs506.convex_measure_eq_lem_7566 (convex_measure_eq_lem_6708 (h_step_hyp_21332 α).1) _).mono fun ω ω' h => congrArg (fun t => t.1) h⟩
  have hAC : ∀ α, (s α • (CoreArithmeticNs896 α).Y (U₀ α) ⊞₂ s α • (CoreArithmeticNs684 α).Y (IsArtinGaloisLtPred22 α)).integrable_integral_eq_of_tendsto_lem = 0 ∧
      ConvexMeasureConeNs2 (fun ω => (Z α ω, U₀ α ω, IsArtinGaloisLtPred22 α ω)) (s α • (CoreArithmeticNs896 α).Y (U₀ α) ⊞₂ s α • (CoreArithmeticNs684 α).Y (IsArtinGaloisLtPred22 α)) := fun α =>
    ⟨by rw [FilteredRingGrading.convex_measure_eq_lem_1062, (hA α).1, (hC α).1, add_zero], ConvexMeasureNs506.convex_measure_eq_lem_178 (hA α).2 (hC α).2⟩
  have h_step_hyp_962 : ∀ α, ((s α • (CoreArithmeticNs896 α).Y (U₀ α) ⊞₂ s α • (CoreArithmeticNs684 α).Y (IsArtinGaloisLtPred22 α)) ⊞₂ s α • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (Z α)).integrable_integral_eq_of_tendsto_lem = 0 ∧
      ConvexMeasureConeNs2 (fun ω => (Z α ω, U₀ α ω, IsArtinGaloisLtPred22 α ω))
        ((s α • (CoreArithmeticNs896 α).Y (U₀ α) ⊞₂ s α • (CoreArithmeticNs684 α).Y (IsArtinGaloisLtPred22 α)) ⊞₂ s α • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (Z α)) := fun α =>
    ⟨by rw [FilteredRingGrading.convex_measure_eq_lem_1062, (hAC α).1, (hF α).1, add_zero], ConvexMeasureNs506.convex_measure_eq_lem_178 (hAC α).2 (hF α).2⟩
  have matrix_eq_zero_lem_168 : ∀ α, ((J α).Y (X α)).integrable_integral_eq_of_tendsto_lem = 0 ∧ ConvexMeasureConeNs2 (fun ω => (Z α ω, U₀ α ω, IsArtinGaloisLtPred22 α ω)) ((J α).Y (X α)) :=
    fun α => ⟨(J α).toArtinGaloisNs814.mean _ (h_det_hyp_82 α), ((J α).toArtinGaloisNs814.fix _ (h_det_hyp_82 α)).mono (h_fin_place_prod_eq_hyp_2 α)⟩
  have r1 := IsMvpolyPolyEqPred34 h_step_hyp_51326 hA hC
  have r2 := IsMvpolyPolyEqPred34 h_step_hyp_51326 hAC hF
  have matrix_linear_le_lem_238 := IsMvpolyPolyEqPred34 h_step_hyp_51326 matrix_eq_zero_lem_168 h_step_hyp_962
  have key : ∀ α, (s α : ℝ) * sumIntegralDef sc.n (b α) (a α) -
      s₀ * (10000 * √sc.T * (sc.e + coreArithmeticDef_620 (2 * τ₀ + 2 * sc.τ) sc.T)) ≤
      tensorLiouvilleDef_126 ((J α).Y (X α)) ((s α • (CoreArithmeticNs896 α).Y (U₀ α) ⊞₂ s α • (CoreArithmeticNs684 α).Y (IsArtinGaloisLtPred22 α)) ⊞₂ s α • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (Z α)) := by
    intro α
    obtain ⟨val_fld_588, hUY, h_step_hyp_47868⟩ := convex_measure_iff_lem_102.1 (val_fld_5822 α)
    have h_step_hyp_26734 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (Z α) (U₀ α)) :=
      convex_measure_iff_lem_102.2 ⟨val_fld_588, h_step_hyp_45856 α, h_step_hyp_47868.mono (fun _ _ h => h) fun ω ω' h => congrArg Prod.fst h⟩
    have hg := convex_measure_le_lem_3644 w (J α) (CoreArithmeticNs896 α) (s α) h_step_hyp_26734 (h_det_hyp_82 α) h_step_hyp_15398 (hpr α)
    have h_eq_hyp_7876 : ConvexMeasureConeNs14 (s α • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (Z α)) := (convex_measure_eq_lem_3042 (h_step_hyp_21332 α).1).smul _
    have h_step_hyp_352 : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 (U₀ α) (IsArtinGaloisLtPred22 α)) (s α • (CoreArithmeticNs896 α).Y (U₀ α)) :=
      (ConvexMeasureNs506.convex_measure_eq_lem_7566 ((CoreArithmeticNs896 α).toArtinGaloisNs814.fix _ (h_step_hyp_45856 α)) _).mono fun ω ω' h => congrArg Prod.fst h
    have hCf : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 (U₀ α) (IsArtinGaloisLtPred22 α)) (s α • (CoreArithmeticNs684 α).Y (IsArtinGaloisLtPred22 α)) :=
      (ConvexMeasureNs506.convex_measure_eq_lem_7566 ((CoreArithmeticNs684 α).toArtinGaloisNs814.fix _ (h_step_hyp_43900 α)) _).mono fun ω ω' h => congrArg Prod.snd h
    have core_arithmetic_eq_of_has_deriv_lem_2 : (s α • (CoreArithmeticNs896 α).Y (U₀ α) ⊞₂ s α • (CoreArithmeticNs684 α).Y (IsArtinGaloisLtPred22 α)) ⊞₂ s α • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (Z α) =
        s α • (CoreArithmeticNs684 α).Y (IsArtinGaloisLtPred22 α) ⊞₂ (s α • (CoreArithmeticNs896 α).Y (U₀ α) ⊞₂ s α • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (Z α)) := by
      rw [convex_measure_eq_lem_5090 _ (s α • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (Z α)), convex_measure_eq_lem_5090 (s α • (CoreArithmeticNs896 α).Y (U₀ α)),
        ConvexMeasureNs506.convex_measure_eq_lem_6716 h_step_hyp_47868 h_eq_hyp_7876 (ConvexMeasureNs506.convex_measure_eq_lem_7566 (convex_measure_eq_lem_6708 (h_step_hyp_21332 α).1) _) hCf h_step_hyp_352,
        convex_measure_eq_lem_5090 (s α • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (Z α))]
    have h_det_le_hyp : ConvexMeasureConeNs14 (s α • (CoreArithmeticNs684 α).Y (IsArtinGaloisLtPred22 α)) := (convex_measure_eq_lem_3976 ((CoreArithmeticNs684 α).toArtinGaloisNs814.mean _ (h_step_hyp_43900 α))).smul _
    have val_fld_5594 : tensorLiouvilleDef_126 (s α • (CoreArithmeticNs684 α).Y (IsArtinGaloisLtPred22 α)) ((J α).Y (X α)) = 0 := by
      have hi := ConvexMeasureNs878.convex_measure_eq_lem_3396 (W := w.A.toConvexMeasureNs210) (convex_measure_iff_lem_102.1 (hXY α)).2.2.symm (y := 0) h_det_le_hyp
        (ConvexMeasureNs506.convex_measure_eq_lem_7566 ((CoreArithmeticNs684 α).toArtinGaloisNs814.fix _ (h_step_hyp_43900 α)) _) (log_card_le_lem_100 _) ((J α).toArtinGaloisNs814.fix _ (h_det_hyp_82 α))
      rwa [convex_measure_eq_lem_2852, convex_measure_eq_zero_lem_578] at hi
    rw [core_arithmetic_eq_of_has_deriv_lem_2]
    have h1 := convex_measure_le_lem_3684 ((J α).Y (X α)) (s α • (CoreArithmeticNs684 α).Y (IsArtinGaloisLtPred22 α))
      (s α • (CoreArithmeticNs896 α).Y (U₀ α) ⊞₂ s α • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (Z α))
    rw [convex_measure_eq_lem_500 _ (s α • (CoreArithmeticNs684 α).Y (IsArtinGaloisLtPred22 α)), val_fld_5594, zero_add] at h1
    have h3 : (s α : ℝ) * (10000 * √sc.T * (sc.e + coreArithmeticDef_620 (2 * τ₀ + 2 * sc.τ) sc.T)) ≤
        s₀ * (10000 * √sc.T * (sc.e + coreArithmeticDef_620 (2 * τ₀ + 2 * sc.τ) sc.T)) :=
      mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.2 (hs α)) hE
    have h4 : (s α : ℝ) * sumIntegralDef sc.n (b α) (a α) -
        10000 * (s α : ℝ) * √sc.T * (sc.e + coreArithmeticDef_620 (2 * τ₀ + 2 * sc.τ) sc.T) =
        (s α : ℝ) * sumIntegralDef sc.n (b α) (a α) -
          (s α : ℝ) * (10000 * √sc.T * (sc.e + coreArithmeticDef_620 (2 * τ₀ + 2 * sc.τ) sc.T)) := by ring
    linarith
  unfold CombinatoricsGraphNs232.IsZmodEqPred2 CombinatoricsGraphNs232.IsZmodZmodEqPred12 coreArithmeticDef_1216
  rw [r1.1, r2.1, matrix_linear_le_lem_238.2.2]
  have hsum := Finset.sum_le_sum fun α (_ : α ∈ Finset.univ) => key α
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  linarith

end AnalyticZeroFree
