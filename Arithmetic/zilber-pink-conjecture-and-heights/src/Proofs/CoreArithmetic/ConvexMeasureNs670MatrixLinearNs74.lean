import Proofs.ConvexMeasure.CoreArithmeticNs3740Deriv10
import Proofs.ConvexMeasure.ConvexMeasureNs670ContMeasurableMatrix
import Proofs.CoreArithmetic.KCoreArithmeticEqPart12
import Proofs.CoreArithmetic.LCoreArithmeticEqPart4
import Proofs.CoreArithmetic.LPolyCoeffNat

set_option autoImplicit false
noncomputable section
namespace PureShimura.ConvexMeasureNs670
open Matrix Complex Metric Filter Topology
open W (CoreArithmeticNs4008 norm_integral_eq_of_measurable_lem ConvexMeasureGenNs SchemesCurvesNs450 ArtinGaloisNs2082 MvpolyPolyAbsStruct20 IsMvpolyPolyIdealMemPred8)
open CoreArithmeticNs3740 (euclid_norm_eq_lem_8 derivDef_10 rho IsCardProdExistsPred12 ArtinGaloisNs3102 ArtinGaloisStruct496 IsPolynomialRingsIffPred CoreArithmeticNs938 CoreArithmeticNs812 IsPolynomialRingsNeZeroPred40 zmodDef_386 IsSumEventuallyPred12)
open CombinatoricsGraphNs1064 (CoreArithmeticNs1730 matrixMatrixDef_4 tensorKronecker IsDiffAbsExistsPred)
open CombinatoricsGraphNs1064.P (det_norm_ne_zero_lem core_arithmetic_eq_lem_21562)
variable {D : PolynomialRingsNs280}

def MatrixLinearNs74 (gp : IsPolynomialRingsIffPred) (D : PolynomialRingsNs280) : Submonoid (CoreArithmeticNs1920 D.n ℝ) where
  carrier := CoreArithmeticNs4008 D
  mul_mem' ha hb := ((gp D).2.2.1 _ ha).2.2 _ hb
  one_mem' := by simpa [L.sum_eq_zero_lem_176] using (gp D).2.1 0
theorem mvpoly_poly_tot_deg_exists_lem_18 {gp : IsPolynomialRingsIffPred} (g : MatrixLinearNs74 gp D) : CoreArithmeticNs1730 D g.1 := ((gp D).2.2.1 _ g.2).1
instance (gp : IsPolynomialRingsIffPred) : Group (MatrixLinearNs74 gp D) := { (inferInstance : Monoid (MatrixLinearNs74 gp D)) with
  inv g := ⟨g.1⁻¹, ((gp D).2.2.1 _ g.2).2.1⟩
  inv_mul_cancel g := Subtype.ext (nonsing_inv_mul _ (mvpoly_poly_tot_deg_exists_lem_18 g).1.1) }
instance (gp : IsPolynomialRingsIffPred) : MulAction (MatrixLinearNs74 gp D) D.X where
  smul g x := ⟨g.1 *ᵥ x.1, (mvpoly_poly_tot_deg_exists_lem_18 g).2 _ x.2⟩
  one_smul _ := Subtype.ext (one_mulVec _)
  mul_smul g h x := Subtype.ext (mulVec_mulVec x.1 g.1 h.1).symm
def sumDef_200 (D : PolynomialRingsNs280) : D.X := ⟨D.y₀, mem_connectedComponentIn D.mem⟩

theorem core_arithmetic_le_lem_3336 (x : D.X) {v : IsPolynomialRingsEqPred490 D.n ℝ} (h : v ≠ 0) : 0 < euclid_norm_eq_lem_8 D x v :=
  (connectedComponentIn_subset _ _ x.2).2.dotProduct_mulVec_pos h
theorem core_arithmetic_eq_zero_lem_926 (x : D.X) (v : IsPolynomialRingsEqPred490 D.n ℝ) : 0 ≤ euclid_norm_eq_lem_8 D x v := by
  by_cases h : v = 0
  · simp [h, euclid_norm_eq_lem_8]
  · exact (core_arithmetic_le_lem_3336 x h).le
theorem matrix_linear_eq_of_matrix_lem_4 (y a b : IsPolynomialRingsEqPred490 D.n ℝ) : euclid_norm_eq_lem_8 D y (a + b) + euclid_norm_eq_lem_8 D y (a - b) = 2 * euclid_norm_eq_lem_8 D y a + 2 * euclid_norm_eq_lem_8 D y b := by
  simp only [euclid_norm_eq_lem_8, mulVec_add, mulVec_sub, add_dotProduct, sub_dotProduct, dotProduct_add, dotProduct_sub]
  ring
theorem sum_le_lem_556 {g : CoreArithmeticNs1920 D.n ℝ} (h : CoreArithmeticNs1730 D g) : IsMvpolyPolyIdealMemPred8 D D g :=
  ⟨(rank_of_isUnit g ((isUnit_iff_isUnit_det g).2 h.1.1)).trans (Fintype.card_fin _), rfl, h.1.2, h.2 _ (sumDef_200 D).2⟩
theorem convex_measure_mem_lem_216 {x z : D.X} (h : D.co D.y₀ x = D.co D.y₀ z) : x = z := by
  obtain ⟨a, b, -⟩ := ((L.core_arithmetic_eq_lem_4782 D).1 D.y₀ (sumDef_200 D).2).2 _ x.2
  obtain ⟨-, c, -⟩ := ((L.core_arithmetic_eq_lem_4782 D).1 D.y₀ (sumDef_200 D).2).2 _ z.2
  obtain ⟨-, u, -, v⟩ := (L.core_arithmetic_mem_lem_478 D).2.2 D.y₀ (sumDef_200 D).2
  rw [← h] at c
  exact Subtype.ext ((v (D.e2 (D.co D.y₀ x)) z ((L.core_arithmetic_mem_lem_478 D).1 _ (u _ a)) ⟨c.1, c.2⟩).1 x ⟨b.1, b.2⟩)
theorem abs_exists_lem {gp : IsPolynomialRingsIffPred} (g : MatrixLinearNs74 gp D) {l t : CoreArithmeticNs1920 D.n ℝ} (h : l * g.1 = g.1 * t) (x : D.X) : (g • x).1 ∈ SchemesCurvesNs450 D l ↔ x.1 ∈ SchemesCurvesNs450 D t := by
  refine and_congr (iff_of_true (g • x).2 x.2) ?_
  change l *ᵥ g.1 *ᵥ x.1 = g.1 *ᵥ x.1 ↔ _
  rw [mulVec_mulVec, h, ← mulVec_mulVec]
  exact (mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 (mvpoly_poly_tot_deg_exists_lem_18 g).1.1)).eq_iff

theorem artin_galois_eq_lem_7100 {c d : ℕ} {t : CoreArithmeticNs1920 D.n ℝ} {β χ} (h : CoreArithmeticNs812 c D t D.y₀ (d := d) β χ) {C : ℝ} (h1 : 1 ≤ C) (hc : c ≤ C) :
    ∃ ψ : (Fin d → ℂ) → D.X, ψ 0 = sumDef_200 D ∧ (∀ a ∈ ball 0 1, (ψ a).1 ∈ SchemesCurvesNs450 D t ∧ D.co D.y₀ (ψ a) = β a ∧ ∀ b ∈ ball 0 1,
      ‖a - b‖ ≤ C * √(derivDef_10 D (ψ a) (ψ b)) ∧ √(derivDef_10 D (ψ a) (ψ b)) ≤ ‖a - b‖) ∧
      (∀ x : D.X, x.1 ∈ SchemesCurvesNs450 D t → C * √(derivDef_10 D D.y₀ x) < 1 → x ∈ ψ '' ball 0 1) ∧
      ∀ f, D.ComplexAnalyticNs154 f → DifferentiableOn ℂ (fun a => f (ψ a)) (ball 0 1) := by
  have : ∀ a, ∃ x : D.X, a ∈ ball 0 1 → x.1 = χ a := fun a => by
    by_cases ha : a ∈ ball 0 1
    exacts [⟨⟨_, (h.pt a ha).1.1⟩, fun _ => rfl⟩, ⟨sumDef_200 D, fun n => (ha n).elim⟩]
  choose ψ e using this
  have sq : ∀ x z : D.X, c * derivDef_10 D x z ≤ (C * √(derivDef_10 D x z)) ^ 2 := fun x z => by
    have : 0 ≤ derivDef_10 D x z := core_arithmetic_eq_zero_lem_926 x _
    rw [mul_pow, Real.sq_sqrt this]
    exact mul_le_mul_of_nonneg_right (by nlinarith) this
  refine ⟨ψ, Subtype.ext ((e 0 (mem_ball_self one_pos)).trans h.combinatorics_graph_eq_lem_462.1), fun a ha => ?_, fun x hx l => ?_,
    fun f ⟨φ, p, q⟩ => ?_⟩
  · obtain ⟨p1, p2, core_arithmetic_ne_zero_lem_70⟩ := h.pt a ha
    rw [← e a ha] at p1 p2 core_arithmetic_ne_zero_lem_70
    refine ⟨p1, p2, fun b hb => ?_⟩
    have matrix_linear_le_lem_512 := core_arithmetic_ne_zero_lem_70 b hb
    rw [← e b hb] at matrix_linear_le_lem_512
    exact ⟨(abs_le_of_sq_le_sq' (matrix_linear_le_lem_512.1.trans (sq _ _)) (by positivity)).2, Real.sqrt_le_iff.2 ⟨norm_nonneg _, matrix_linear_le_lem_512.2⟩⟩
  · obtain ⟨a, ha, q⟩ := h.combinatorics_graph_eq_lem_462.2 x hx ((sq (sumDef_200 D) x).trans_lt (pow_lt_one₀ (by positivity) l two_ne_zero))
    exact ⟨a, ha, Subtype.ext ((e a ha).trans q)⟩
  · refine (p.comp β.differentiableOn fun a ha => ⟨_, (h.pt a ha).1.1, (h.pt a ha).2.1⟩).congr fun a ha => ?_
    rw [q _ (ψ a).2, e a ha, (h.pt a ha).2.1]; rfl

theorem coreArithmeticDef_62 (tr : ArtinGaloisNs3102) (combinatoricsGraphDef_234 : ArtinGaloisStruct496) (gp : IsPolynomialRingsIffPred) (nu : CoreArithmeticNs938) (cl : IsPolynomialRingsNeZeroPred40) {t : Fin 2 → CoreArithmeticNs1920 D.n ℝ} (h : zmodDef_386 D t) :
    ∃ (e : ℕ) (d : Fin 2 → ℕ) (S : IsMultiplicativeSpectrumPoint (MatrixLinearNs74 gp D) D.X e d) (μ : IsPolynomialRingsEqPred490 D.n ℂ →L[ℂ] (Fin e → ℂ)), S.y = sumDef_200 D ∧
      (∀ x z, S.q x z = √(derivDef_10 D x z)) ∧ (∀ r u, u ∈ S.N r ↔ ∀ i j, |(u.1 - 1) i j| ≤ r) ∧ (∀ i x, x ∈ S.Λ i ↔ x.1 ∈ SchemesCurvesNs450 D (t i)) ∧
      (∀ x, S.A x = μ (D.co D.y₀ x)) ∧ (∀ f, D.ComplexAnalyticNs154 f → S.CoreArithmeticNs1670 fun x => f x) ∧
      (IsDiffAbsExistsPred → S.MatrixLinearNs44 (fun g x => IsCardProdExistsPred12 D g x) fun x => matrixMatrixDef_4 D x) ∧
      ∀ f, D.ComplexAnalyticNs154 f → DifferentiableOn ℂ (fun a => f (S.χ a)) (ball 0 1) := by
  obtain ⟨c, -, nu⟩ := nu D.n
  obtain ⟨c', -, cl⟩ := cl D.n
  replace nu := nu D le_rfl
  obtain ⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320, -⟩ := (gp D).2.2.2.2 _ (sumDef_200 D).2
  have absMeasurableDef : ∀ x, ∃ g : MatrixLinearNs74 gp D, g • sumDef_200 D = x := fun x =>
    let ⟨v, _, e, _⟩ := linear_recurrence_eq_lem_320 _ x.2; ⟨⟨_, (gp D).2.1 v⟩, Subtype.ext e.symm⟩
  have cm : Continuous fun g : CoreArithmeticNs1920 D.n ℝ => g *ᵥ D.y₀ := continuous_id.matrix_mulVec continuous_const
  obtain ⟨C₃, h3⟩ := convexMeasureDef_116 (D.exp_norm_exists_lem_6 D.y₀) ((linear_recurrence_eq_lem_486 1).image cm)
  obtain ⟨C, C1, ArtinGaloisNs674, MatrixLinearNs1582, PolynomialRingsNs1868, PolynomialRingsNs2338⟩ : ∃ C : ℝ, 1 ≤ C ∧ c ≤ C ∧ c' ≤ C ∧ 2 * 2 ^ c ≤ C ∧ 2 ^ c * C₃ ≤ C :=
    ⟨max 1 (max c (max c' (max (2 * 2 ^ c) (2 ^ c * C₃)))), by simp⟩
  obtain ⟨e, -, -, β, χ₀, hχ⟩ := cl D le_rfl 1 D.y₀ ⟨mvpoly_poly_tot_deg_exists_lem_18 (1 : MatrixLinearNs74 gp D), mul_one _, one_mulVec _, (sumDef_200 D).2⟩
  choose d _ _ B h_eq_hyp_6376 hψ using fun i => cl D le_rfl (t i) D.y₀ (h.1 i)
  obtain ⟨χ, x0, x1, core_arithmetic_le_lem_5742, core_arithmetic_le_lem_5916⟩ := artin_galois_eq_lem_7100 hχ C1 MatrixLinearNs1582
  choose ψ p0 p1 p2 core_arithmetic_ne_zero_lem_70 using fun i => artin_galois_eq_lem_7100 (hψ i) C1 MatrixLinearNs1582
  have matrix_linear_eq_lem_4104 : (0 : Fin e → ℂ) ∈ ball 0 1 := mem_ball_self one_pos
  obtain ⟨μ₀, hμ⟩ := (β : (Fin e → ℂ) →ₗ[ℂ] IsPolynomialRingsEqPred490 D.n ℂ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 fun a ha => by
    obtain ⟨s, s1, (s0 : 0 < s)⟩ := ((small ‖a‖ one_pos).and self_mem_nhdsWithin).exists
    have m : (s : ℂ) • a ∈ ball 0 1 := by rwa [mem_ball_zero_iff, norm_smul, Complex.norm_of_nonneg s0.le, mul_comm]
    have := ((x1 _ m).2.2 0 matrix_linear_eq_lem_4104).1
    rw [convex_measure_mem_lem_216 ((x1 _ m).2.1.trans (Eq.trans (by rw [map_smul, map_zero, show β a = 0 from ha, smul_zero])
      (x1 0 matrix_linear_eq_lem_4104).2.1.symm))] at this
    simpa [derivDef_10, euclid_norm_eq_lem_8, s0.ne'] using this)
  let μ := LinearMap.toContinuousLinearMap μ₀
  have μβ : ∀ a, μ (β a) = a := fun a => LinearMap.congr_fun hμ a
  have IsMatrixSumEqPred2 : ∀ x z : D.X, derivDef_10 D x z = derivDef_10 D z x := fun x z => ((combinatoricsGraphDef_234 D _ x.2).2.2.1 _ z.2).2.2.1
  have cmp : ∀ x z : D.X, √(derivDef_10 D z x) ≤ 1 → ∀ v, euclid_norm_eq_lem_8 D x v ≤ 2 ^ c * euclid_norm_eq_lem_8 D z v := fun x z l v =>
    ((nu _ x.2 _ z.2).2.2.2.1 v).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by linarith) c) (core_arithmetic_eq_zero_lem_926 z v))
  have hl : ∀ f, D.ComplexAnalyticNs154 f → ∀ (g : MatrixLinearNs74 gp D) i, DifferentiableOn ℂ (fun a => f (g • ψ i a).1) (ball 0 1) := fun f hf g i =>
    core_arithmetic_ne_zero_lem_70 i _ (((tr D D _ (sum_le_lem_556 (mvpoly_poly_tot_deg_exists_lem_18 g))).2.2.2.1 f).1 hf)
  refine ⟨e, d, {
    y := sumDef_200 D, q := fun x z => √(derivDef_10 D x z), N := fun r => {u | ∀ i j, |(u.1 - 1) i j| ≤ r}, Λ := fun i => {x | x.1 ∈ SchemesCurvesNs450 D (t i)}
    A := fun x => μ (D.co D.y₀ x), χ := χ, ψ := ψ, B := fun i => μ.comp (B i), c := C, c1 := C1
    q0 := fun _ _ => Real.sqrt_nonneg _, matrixLinearDef_906 := fun x z => ?_, qs := fun x z => congrArg _ (IsMatrixSumEqPred2 x z), sumDef_142 := fun g x z => ?_
    core_arithmetic_eq_lem_856 := fun x z w l => ?_, qc := ?_, tr := absMeasurableDef, cp := ?_, cn := ?_, nb := MatrixLinearStruct10 _
    nm := fun _ _ l u hu i j => (hu i j).trans l, euclid_norm_eq_lem_8 := fun r abelianHeightsDef_526 u hu x l => ?_, prop_fld_28 := x0
    norm_le_fld_2 := fun a ha => ⟨by rw [(x1 a ha).2.1, μβ], (x1 a ha).2.2⟩, prop_fld_736 := fun x => core_arithmetic_le_lem_5742 x ⟨x.2, one_mulVec _⟩, polynomial_rings_eq_lem_1186 := p0
    norm_le_fld_4 := fun i a ha => ⟨(p1 i a ha).1, congrArg μ (p1 i a ha).2.1, ?_⟩, prop_fld_82 := p2
    hA := fun g i => μ.differentiable.comp_differentiableOn (differentiableOn_pi.2 fun k => hl (fun y => D.co D.y₀ y k)
      ⟨fun ξ => ξ k, (differentiable_apply k).differentiableOn, fun _ _ => rfl⟩ g i)
    artin_galois_eq_of_matrix_lem := fun a => ?_ }, μ, rfl, fun _ _ => rfl, fun _ _ => Iff.rfl, fun _ _ => Iff.rfl, fun _ => rfl, hl, fun cn => ?_, core_arithmetic_le_lem_5916⟩
  · refine ⟨fun l => Subtype.ext (sub_eq_zero.1 (by_contra fun n => (Real.sqrt_pos.2 (core_arithmetic_le_lem_3336 x n)).not_ge l)), ?_⟩
    rintro rfl
    simp [derivDef_10, euclid_norm_eq_lem_8]
  · exact congrArg _ ((congrArg _ (mulVec_sub _ _ _).symm).trans ((tr D D _ (sum_le_lem_556 (mvpoly_poly_tot_deg_exists_lem_18 g))).2.1 _ _))
  · have a : √(derivDef_10 D x z) ^ 2 = euclid_norm_eq_lem_8 D x (z - x) := Real.sq_sqrt (core_arithmetic_eq_zero_lem_926 x _)
    have b : √(derivDef_10 D z w) ^ 2 = euclid_norm_eq_lem_8 D z (w - z) := Real.sq_sqrt (core_arithmetic_eq_zero_lem_926 z _)
    have p := matrix_linear_eq_of_matrix_lem_4 x.1 (w - z) (z - x)
    rw [sub_add_sub_cancel] at p
    have u := cmp x z (IsMatrixSumEqPred2 x z ▸ l) (w - z)
    have v : (1 : ℝ) ≤ 2 ^ c := one_le_pow₀ one_le_two
    refine sqrt_eventually_lem C1 (by positivity) (le_trans ?_ (mul_le_mul_of_nonneg_right PolynomialRingsNs1868 (sq_nonneg _)))
    have m : 0 ≤ 2 ^ c * (√(derivDef_10 D x z) * √(derivDef_10 D z w)) := by positivity
    rw [add_sq, a, b, derivDef_10]
    nlinarith [core_arithmetic_eq_zero_lem_926 x (w - z - (z - x)), mul_le_mul_of_nonneg_right v (core_arithmetic_eq_zero_lem_926 x (z - x))]
  · have := (cm.comp (continuous_subtype_val (p := (· ∈ MatrixLinearNs74 gp D)))).sub (continuous_const (y := D.y₀))
    exact (this.dotProduct (continuous_const.matrix_mulVec this)).sqrt
  · rw [Subtype.isCompact_iff]
    convert linear_recurrence_eq_lem_486 1 using 1
    exact Set.ext fun g => ⟨fun ⟨u, l, e⟩ => e ▸ ⟨u.2, Real.sqrt_le_one.1 l⟩, fun l => ⟨⟨g, l.1⟩, Real.sqrt_le_one.2 l.2, rfl⟩⟩
  · rw [← IsInducing.subtypeVal.isPreconnected_image]
    convert linear_recurrence_eq_lem_500 using 1
    exact Set.ext fun g => ⟨fun ⟨u, l, e⟩ => e ▸ ⟨u.2, congrArg Subtype.val l⟩, fun l => ⟨⟨g, l.1⟩, Subtype.ext l.2, rfl⟩⟩
  · obtain ⟨g, rfl⟩ := absMeasurableDef x
    have := h3 r abelianHeightsDef_526 _ hu _ ⟨g.1, ⟨g.2, Real.sqrt_le_one.1 l⟩, rfl⟩
    rw [sub_mulVec, one_mulVec] at this
    refine sqrt_eventually_lem C1 abelianHeightsDef_526 ((cmp _ _ l _).trans ((mul_le_mul_of_nonneg_left this (by positivity)).trans ?_))
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right PolynomialRingsNs2338 (sq_nonneg r)
  · simpa only [p0, zero_sub, norm_neg] using (p1 i 0 (mem_ball_self one_pos)).2.2 a ha
  · obtain ⟨z, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩ := IsCoreArithmeticEqPred2 (J := ad D.L ℝ D.y₀) (t := t) D.mem.1 (fun i => by
        have := (h.1 i).1.1.2 D.y₀
        rwa [(h.1 i).2.2.1] at this) (fun i => (h.1 i).2.1) (fun v core_arithmetic_eq_lem_15176 e => h.2 v core_arithmetic_eq_lem_15176 (by
      have n : ∀ i, euclid_norm_eq_lem_8 D D.y₀ (t i *ᵥ v) = euclid_norm_eq_lem_8 D D.y₀ v := fun i => by
        have := (tr D D _ (sum_le_lem_556 (h.1 i).1)).2.1 D.y₀ v
        rwa [(h.1 i).2.2.1] at this
      have e1 : t 0 *ᵥ v + t 1 *ᵥ v = (-2 : ℝ) • v := by linear_combination (norm := module) e
      have p := matrix_linear_eq_of_matrix_lem_4 D.y₀ (t 0 *ᵥ v) (t 1 *ᵥ v)
      have e2 : euclid_norm_eq_lem_8 D D.y₀ ((-2 : ℝ) • v) = 4 * euclid_norm_eq_lem_8 D D.y₀ v := by
        simp only [euclid_norm_eq_lem_8, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]; ring
      rw [e1, e2, n, n] at p
      have matrix_linear_eq_lem_9940 : t 0 *ᵥ v - t 1 *ᵥ v = 0 := by_contra fun m => by
        have : 0 < euclid_norm_eq_lem_8 D D.y₀ _ := core_arithmetic_le_lem_3336 (sumDef_200 D) m
        linarith
      exact Fin.forall_fin_two.2 ⟨by linear_combination (norm := module) (2⁻¹ : ℝ) • e1 + (2⁻¹ : ℝ) • matrix_linear_eq_lem_9940,
        by linear_combination (norm := module) (2⁻¹ : ℝ) • e1 - (2⁻¹ : ℝ) • matrix_linear_eq_lem_9940⟩))
      (P := D.pm D.y₀) (by rw [PolynomialRingsNs280.pm, PolynomialRingsNs280.artinGaloisDef_152, L.matrix_eq_lem_400]) ((hχ.IsMatrixLinearLePred72 (β a)).1 ⟨a, rfl⟩).1
    choose b hb using fun i => ((hψ i).IsMatrixLinearLePred72 (z i)).2 (matrix_linear_mem_lem_1776 i)
    exact ⟨b 0, b 1, by rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hb, hb, ← map_add, matrix_linear_ne_zero_lem_38, μβ]⟩
  · have linear_recurrence_eq_lem_476 : tensorKronecker D D.y₀ = 1 := by
      have := (x1 0 matrix_linear_eq_lem_4104).2.1
      rw [x0, map_zero] at this
      simp [tensorKronecker, show D.co D.y₀ D.y₀ = 0 from this, PolynomialRingsNs280.e2, L.sum_eq_zero_lem_176]
    obtain ⟨_, _, matrixLinearDef_936, -⟩ := (cn D).2.2.2.2
    refine ⟨fun g g' x => Eq.trans (congrArg (D.detDef_26 · x.1) (Matrix.map_mul (f := ofRealHom))) ((MatrixLinearNs826.K.IsAbsPropPred42 cn (mvpoly_poly_tot_deg_exists_lem_18 g') x.2).2 _),
      fun g x => ?_, fun x => ⟨(matrixLinearDef_936 _ x.2).1, (matrixLinearDef_936 _ x.2).2.1, ?_⟩, fun g => hl _ (det_norm_ne_zero_lem cn _).1, fun g => core_arithmetic_le_lem_5916 _ (det_norm_ne_zero_lem cn _).1⟩
    · have := congrArg norm (((combinatoricsGraphDef_234 D _ x.2).2.2.1 _ x.2).2.2.2 _ (mvpoly_poly_tot_deg_exists_lem_18 g))
      rwa [norm_mul, norm_mul, norm_star, mul_assoc, ← sq] at this
    · have := (nu _ x.2 D.y₀ (sumDef_200 D).2).2.2.1
      have z : 0 ≤ derivDef_10 D D.y₀ x := core_arithmetic_eq_zero_lem_926 (sumDef_200 D) _
      have g1 : matrixMatrixDef_4 D D.y₀ = 1 := by rw [CombinatoricsGraphNs1064.matrixMatrixDef_4, linear_recurrence_eq_lem_476, core_arithmetic_eq_lem_21562 cn (y := D.y₀) (sumDef_200 D).2, norm_one]
      rw [rho, linear_recurrence_eq_lem_476, g1, core_arithmetic_eq_lem_21562 cn x.2, norm_one, one_pow, mul_one, div_one] at this
      refine this.trans (mul_le_mul_of_nonneg_left ?_ (matrixLinearDef_936 _ x.2).1.le)
      change _ ≤ Real.exp (C * √(derivDef_10 D D.y₀ x) ^ 2)
      rw [Real.sq_sqrt z, add_comm]
      refine (pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) c).trans ?_
      rw [← Real.exp_nat_mul]
      exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right ArtinGaloisNs674 z)

theorem combinatorics_graph_exists_lem_98 (tr : ArtinGaloisNs3102) (combinatoricsGraphDef_234 : ArtinGaloisStruct496) (gp : IsPolynomialRingsIffPred) (nu : CoreArithmeticNs938) (cl : IsPolynomialRingsNeZeroPred40) : IsSumEventuallyPred12 := fun D t h => by
  obtain ⟨e, d, S, μ, hy, hq, -, hΛ, -⟩ := coreArithmeticDef_62 tr combinatoricsGraphDef_234 gp nu cl h
  obtain ⟨C, C0, O, hO, H⟩ := S.combinatorics_graph_exists_lem_98
  obtain ⟨O', h1, h2⟩ := (mem_nhds_subtype _ _ _).1 hO
  refine ⟨2 * C ^ 2, ?_⟩
  filter_upwards [eventually_all.2 fun i : Fin 2 => (continuous_apply i).continuousAt (x := (1 : Fin 2 → CoreArithmeticNs1920 D.n ℝ)) h1] with u hu g
  obtain ⟨x, hx, z, hz, e, l⟩ := H ⟨u 0, g 0⟩ (h2 (hu 0)) ⟨u 1, g 1⟩ (h2 (hu 1))
  refine ⟨u 0 *ᵥ x.1, Fin.forall_fin_two.2 ⟨⟨x, (hΛ _ _).1 hx, rfl⟩, ⟨z, (hΛ _ _).1 hz, congrArg Subtype.val e.symm⟩⟩, ?_⟩
  rw [hq, hq, hq, hy] at l
  have l' : derivDef_10 D D.y₀ (u 0 *ᵥ x.1) ≤ (C * (√(derivDef_10 D D.y₀ (u 0 *ᵥ D.y₀)) + √(derivDef_10 D D.y₀ (u 1 *ᵥ D.y₀)))) ^ 2 :=
    (Real.sqrt_le_iff.1 l).2
  have a : ∀ v, √(derivDef_10 D D.y₀ v) ^ 2 = derivDef_10 D D.y₀ v := fun v => Real.sq_sqrt (core_arithmetic_eq_zero_lem_926 (sumDef_200 D) _)
  rw [Fin.sum_univ_two]
  nlinarith [a (u 0 *ᵥ D.y₀), a (u 1 *ᵥ D.y₀), sq_nonneg (C * (√(derivDef_10 D D.y₀ (u 0 *ᵥ D.y₀)) - √(derivDef_10 D D.y₀ (u 1 *ᵥ D.y₀))))]
end PureShimura.ConvexMeasureNs670
