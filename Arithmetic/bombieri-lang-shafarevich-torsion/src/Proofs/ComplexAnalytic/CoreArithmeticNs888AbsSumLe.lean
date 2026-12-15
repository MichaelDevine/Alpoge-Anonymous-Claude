import Mathlib
import Proofs.CoreArithmetic.CoreArithmeticNs888ExpNormLt
import Proofs.ComplexAnalytic.ComplexAnalyticNs116NormLe228

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace PolynomialRingsNs360.P.CoreArithmeticNs888

open Filter Topology UpperHalfPlane Metric
open scoped MatrixGroups

theorem abs_sum_le_lem_28 {α : Type*} (s : Finset α) (f : α → ℝ) : ∃ Y : ℝ, ∀ a ∈ s, f a ≤ Y :=
  ⟨∑ a ∈ s, |f a|, fun a ha =>
    (le_abs_self _).trans (Finset.single_le_sum (f := fun a => |f a|) (fun _ _ => abs_nonneg _) ha)⟩

theorem complex_analytic_ne_zero_lem_80 (u : ℂ) : complexAnalyticDef_42 u ≠ 0 := Complex.exp_ne_zero _

theorem diff_mem_lem_4 : Differentiable ℂ complexAnalyticDef_42 := fun u =>
  ((differentiableAt_id.const_mul (2 * Real.pi * Complex.I))).cexp

theorem norm_exists_lem_64 (e : ℕ) (u w : ℂ) : complexAnalyticDef_42 ((e : ℂ) * u + w) = complexAnalyticDef_42 u ^ e * complexAnalyticDef_42 w := by
  unfold complexAnalyticDef_42
  rw [← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1
  ring

theorem exp_norm_le_lem_108 {ε : ℝ} (hε : 0 < ε) : ∃ Y : ℝ, 0 ≤ Y ∧ ∀ u : ℂ, Y ≤ u.im → ‖complexAnalyticDef_42 u‖ < ε := by
  refine ⟨|Real.log ε| + 1, by positivity, fun u hu => ?_⟩
  rw [exp_norm_eq_lem_42]
  calc Real.exp (-2 * Real.pi * u.im) < Real.exp (Real.log ε) := by
        apply Real.exp_lt_exp.mpr
        have h1 : -|Real.log ε| ≤ Real.log ε := neg_abs_le _
        have h2 : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
        have h3 : 0 ≤ u.im := by linarith [abs_nonneg (Real.log ε)]
        nlinarith [mul_nonneg (sub_nonneg.mpr h2) h3]
    _ = ε := Real.exp_log hε

theorem complex_analytic_exists_lem_46 (hJ1 : ConvexMeasureNs1344) (c : ℂ) : ∃ z ∈ MatrixLinearNs4, artinGaloisDef_834 z ≠ c := by
  obtain ⟨IsPolynomialRingsExistsPred146, C, hY⟩ := hJ1.2.2.2.2.2
  have hm := le_max_right IsPolynomialRingsExistsPred146 (0 : ℝ)
  have hm' := le_max_left IsPolynomialRingsExistsPred146 (0 : ℝ)
  have ha := abs_nonneg C
  have hb := abs_nonneg (Real.log ‖c‖)
  set y : ℝ := max IsPolynomialRingsExistsPred146 0 + |C| + |Real.log ‖c‖| + 1 with hy
  have h_step_hyp_15764 : (Complex.I * (y : ℂ)).im = y := by simp
  have hy0 : 0 < y := by linarith
  refine ⟨Complex.I * y, by show 0 < (Complex.I * (y : ℂ)).im; rw [h_step_hyp_15764]; exact hy0, fun h => ?_⟩
  have hb2 := (hY (Complex.I * y) (by rw [h_step_hyp_15764]; linarith)).2
  rw [h, h_step_hyp_15764] at hb2
  have h2 : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  nlinarith [le_abs_self C, le_abs_self (Real.log ‖c‖), mul_nonneg (sub_nonneg.mpr h2) hy0.le]

theorem complex_analytic_prop_lem_30 (hJ1 : ConvexMeasureNs1344) {U : Set ℂ} (hUo : IsOpen U) (h_mem_hyp_4184 : U ⊆ MatrixLinearNs4)
    (coeff_ne_zero_of_val_lem : U.Nonempty) : (artinGaloisDef_834 '' U).Infinite := by
  intro hfin
  obtain ⟨w, hw⟩ := coeff_ne_zero_of_val_lem
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hUo w hw
  have hcont : ContinuousOn artinGaloisDef_834 (ball w ε) := hJ1.1.1.continuousOn.mono (hball.trans h_mem_hyp_4184)
  have hconst : ∀ x ∈ ball w ε, artinGaloisDef_834 x = artinGaloisDef_834 w := fun x hx =>
    (convex_ball w ε).isPreconnected.constant_of_mapsTo hfin.isDiscrete hcont
      (fun y hy => ⟨y, hball hy, rfl⟩) hx (mem_ball_self hε)
  have hA : AnalyticOnNhd ℂ (fun z => artinGaloisDef_834 z - artinGaloisDef_834 w) MatrixLinearNs4 :=
    (hJ1.1.1.sub (differentiableOn_const _)).analyticOnNhd PolynomialRingsNs360.A.ComplexAnalyticNs116.complex_analytic_eq_lem_792
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : (fun z => artinGaloisDef_834 z - artinGaloisDef_834 w) =ᶠ[𝓝 w] 0 := by
    filter_upwards [ball_mem_nhds w hε] with x hx
    simp [hconst x hx]
  have heq := hA.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    PolynomialRingsNs360.A.ComplexAnalyticNs116.convex_abs_lt_lem (h_mem_hyp_4184 hw) matrix_linear_eq_of_mvpoly_poly_lem_12
  obtain ⟨z, hz, coeff_ne_zero_of_val_lem⟩ := complex_analytic_exists_lem_46 hJ1 (artinGaloisDef_834 w)
  exact coeff_ne_zero_of_val_lem (sub_eq_zero.mp (heq hz))

theorem mvpoly_poly_eq_lem_2252 {n : ℕ} (m : Fin n → ℂ → ℂ) (hm : ∀ k, MeromorphicAt (m k) 0)
    (F : MvPolynomial (Fin n) ℂ) :
    MeromorphicAt (fun q => MvPolynomial.eval (fun k => m k q) F) 0 := by
  induction F using MvPolynomial.induction_on with
  | C a => simpa using MeromorphicAt.const a 0
  | add p r hp hr =>
    have h : (fun q => MvPolynomial.eval (fun k => m k q) (p + r)) =
        (fun q => MvPolynomial.eval (fun k => m k q) p) +
          (fun q => MvPolynomial.eval (fun k => m k q) r) := by
      funext q
      simp
    rw [h]
    exact hp.add hr
  | mul_X p k hp =>
    have h : (fun q => MvPolynomial.eval (fun k => m k q) (p * MvPolynomial.X k)) =
        (fun q => MvPolynomial.eval (fun k => m k q) p) * m k := by
      funext q
      simp
    rw [h]
    exact hp.mul (hm k)

theorem diff_eq_of_mvpoly_poly_lem_22 {n : ℕ} {U : Set ℂ} (m : Fin n → ℂ → ℂ) (hm : ∀ k, DifferentiableOn ℂ (m k) U)
    (F : MvPolynomial (Fin n) ℂ) :
    DifferentiableOn ℂ (fun q => MvPolynomial.eval (fun k => m k q) F) U := by
  induction F using MvPolynomial.induction_on with
  | C a => simpa using differentiableOn_const a
  | add p r hp hr =>
    refine (hp.add hr).congr ?_
    intro x _
    simp
  | mul_X p k hp =>
    refine (hp.mul (hm k)).congr ?_
    intro x _
    simp

theorem diff_on_diff_eq_lem_46 (hJ1 : ConvexMeasureNs1344) {n : ℕ} (P : ArtinGaloisNs1844 n) (k : Fin n) :
    DifferentiableOn ℂ (fun u => artinGaloisDef_834 (P.β u k)) MatrixLinearNs4 := by
  intro u hu
  have hφ : DifferentiableAt ℂ (P.φ k) (complexAnalyticDef_42 u) :=
    (P.diff k).differentiableAt (isOpen_ball.mem_nhds (core_arithmetic_lt_lem_606 hu))
  have h1 : DifferentiableAt ℂ (fun u => (P.e k : ℂ) * u + P.φ k (complexAnalyticDef_42 u)) u :=
    (differentiableAt_id.const_mul _).add (hφ.comp u (diff_mem_lem_4 u))
  have h2 : DifferentiableAt ℂ artinGaloisDef_834 (P.β u k) :=
    hJ1.1.1.differentiableAt (PolynomialRingsNs360.A.ComplexAnalyticNs116.complex_analytic_eq_lem_792.mem_nhds (core_arithmetic_mem_lem_1152 P hu k))
  exact (h2.comp u h1).differentiableWithinAt

theorem complex_analytic_le_lem_54 (hJ1 : ConvexMeasureNs1344) {n : ℕ} (P : ArtinGaloisNs1844 n) (k : Fin n) :
    ∃ m : ℂ → ℂ, MeromorphicAt m 0 ∧ ∃ Y : ℝ, ∀ u : ℂ, Y ≤ u.im → artinGaloisDef_834 (P.β u k) = m (complexAnalyticDef_42 u) := by
  have hφ : AnalyticAt ℂ (P.φ k) 0 :=
    (P.diff k).analyticAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  by_cases he : P.e k = 0
  · have hH : P.φ k 0 ∈ MatrixLinearNs4 := lt_of_lt_of_le P.val_fld_6608 (P.prop_fld_328 k 0 h0)
    have hj : AnalyticAt ℂ artinGaloisDef_834 (P.φ k 0) :=
      hJ1.1.1.analyticAt (PolynomialRingsNs360.A.ComplexAnalyticNs116.complex_analytic_eq_lem_792.mem_nhds hH)
    refine ⟨fun q => artinGaloisDef_834 (P.φ k q), (hj.comp hφ).meromorphicAt, 0, fun u _ => ?_⟩
    simp [ArtinGaloisNs1844.β, he]
  · obtain ⟨IsPolynomialRingsExistsPred146, C, hY⟩ := hJ1.2.2.2.2.2
    have hee : AnalyticAt ℂ complexAnalyticDef_42 (P.φ k 0) := diff_mem_lem_4.analyticAt _
    have core_arithmetic_prop_lem_2620 : AnalyticAt ℂ (fun q => q ^ P.e k * complexAnalyticDef_42 (P.φ k q)) 0 :=
      (analyticAt_id.pow _).mul (hee.comp hφ)
    have h_eq_zero_hyp_18 : (fun q : ℂ => q ^ P.e k * complexAnalyticDef_42 (P.φ k q)) 0 = 0 := by simp [he]
    have hh : AnalyticAt ℂ (fun q => convexMeasureDef_844 (q ^ P.e k * complexAnalyticDef_42 (P.φ k q))) 0 :=
      AnalyticAt.comp_of_eq (g := convexMeasureDef_844) hJ1.2.2.2.1 core_arithmetic_prop_lem_2620 h_eq_zero_hyp_18
    refine ⟨fun q => (convexMeasureDef_844 (q ^ P.e k * complexAnalyticDef_42 (P.φ k q)))⁻¹, hh.meromorphicAt.inv, max IsPolynomialRingsExistsPred146 1,
      fun u hu => ?_⟩
    have hu1 : 1 ≤ u.im := le_trans (le_max_right _ _) hu
    have huH : u ∈ MatrixLinearNs4 := show 0 < u.im by linarith
    have core_arithmetic_eq_of_has_deriv_lem := core_arithmetic_le_lem_3652 P huH k
    have hbe : (P.β u k).im = (P.e k : ℝ) * u.im + (P.φ k (complexAnalyticDef_42 u)).im := by
      simp [ArtinGaloisNs1844.β, Complex.add_im, Complex.mul_im]
    have he1 : (1 : ℝ) ≤ P.e k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr he
    have h_eq_hyp_890 := P.prop_fld_328 k (complexAnalyticDef_42 u) (core_arithmetic_lt_lem_606 huH)
    have IsSumExistsPred28 : IsPolynomialRingsExistsPred146 ≤ (P.β u k).im := by
      rw [hbe]
      nlinarith [le_max_left IsPolynomialRingsExistsPred146 1, P.val_fld_6608, mul_le_mul_of_nonneg_right he1 (by linarith : (0:ℝ) ≤ u.im)]
    have h1 := (hY (P.β u k) IsSumExistsPred28).1
    have h2 : complexAnalyticDef_42 (P.β u k) = complexAnalyticDef_42 u ^ P.e k * complexAnalyticDef_42 (P.φ k (complexAnalyticDef_42 u)) := norm_exists_lem_64 _ _ _
    rw [h2] at h1
    exact eq_inv_of_mul_eq_one_left h1

theorem polynomial_rings_ne_of_card_lem (hJ1 : ConvexMeasureNs1344) {n : ℕ} (P : ArtinGaloisNs1844 n) (F : MvPolynomial (Fin n) ℂ) :
    (∀ u ∈ MatrixLinearNs4, MvPolynomial.eval (artinGaloisDef_534 (P.β u)) F = 0) ∨
      ∃ Y : ℝ, ∀ u : ℂ, Y ≤ u.im → MvPolynomial.eval (artinGaloisDef_534 (P.β u)) F ≠ 0 := by
  choose m hm h_mem_hyp_3988 h_log_le_hyp_598 using complex_analytic_le_lem_54 hJ1 P
  obtain ⟨MatrixLinearNs1718, h_le_hyp_11368⟩ := abs_sum_le_lem_28 Finset.univ h_mem_hyp_3988
  have key : ∀ u : ℂ, MatrixLinearNs1718 ≤ u.im →
      MvPolynomial.eval (artinGaloisDef_534 (P.β u)) F = MvPolynomial.eval (fun k => m k (complexAnalyticDef_42 u)) F := by
    intro u hu
    rw [show artinGaloisDef_534 (P.β u) = fun k => m k (complexAnalyticDef_42 u) from
      funext fun k => h_log_le_hyp_598 k u ((h_le_hyp_11368 k (Finset.mem_univ _)).trans hu)]
  rcases (mvpoly_poly_eq_lem_2252 m hm F).eventually_eq_zero_or_eventually_ne_zero with h | h
  · left
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp h)
    obtain ⟨WittSubspaceNs1126, _, hee⟩ := exp_norm_le_lem_108 hε
    set Y := max (max MatrixLinearNs1718 WittSubspaceNs1126) 1 with h_step_hyp_54166
    have hz : ∀ u : ℂ, Y < u.im → MvPolynomial.eval (artinGaloisDef_534 (P.β u)) F = 0 := fun u hu => by
      have h1 : MatrixLinearNs1718 ≤ u.im := by linarith [le_max_left MatrixLinearNs1718 WittSubspaceNs1126, le_max_left (max MatrixLinearNs1718 WittSubspaceNs1126) 1]
      have h2 : WittSubspaceNs1126 ≤ u.im := by linarith [le_max_right MatrixLinearNs1718 WittSubspaceNs1126, le_max_left (max MatrixLinearNs1718 WittSubspaceNs1126) 1]
      rw [key u h1]
      exact hball (by rw [dist_zero_right]; exact hee u h2)
        (Set.mem_compl_singleton_iff.mpr (complex_analytic_ne_zero_lem_80 u))
    have hA : AnalyticOnNhd ℂ (fun u => MvPolynomial.eval (artinGaloisDef_534 (P.β u)) F) MatrixLinearNs4 :=
      (diff_eq_of_mvpoly_poly_lem_22 (fun k u => artinGaloisDef_834 (P.β u k)) (fun k => diff_on_diff_eq_lem_46 hJ1 P k) F).analyticOnNhd
        PolynomialRingsNs360.A.ComplexAnalyticNs116.complex_analytic_eq_lem_792
    have h_le_hyp_10728 : (1 : ℝ) ≤ Y := le_max_right _ _
    have hu0 : (Complex.I * ((Y + 1 : ℝ) : ℂ)).im = Y + 1 := by simp
    have matrix_linear_eq_of_mvpoly_poly_lem_12 : (fun u => MvPolynomial.eval (artinGaloisDef_534 (P.β u)) F) =ᶠ[𝓝 (Complex.I * ((Y + 1 : ℝ) : ℂ))] 0 := by
      have hO : {u : ℂ | Y < u.im} ∈ 𝓝 (Complex.I * ((Y + 1 : ℝ) : ℂ)) :=
        (isOpen_lt continuous_const Complex.continuous_im).mem_nhds (by
          show Y < (Complex.I * ((Y + 1 : ℝ) : ℂ)).im
          rw [hu0]
          linarith)
      filter_upwards [hO] with u hu using hz u hu
    intro u hu
    exact hA.eqOn_zero_of_preconnected_of_eventuallyEq_zero PolynomialRingsNs360.A.ComplexAnalyticNs116.convex_abs_lt_lem
      (show 0 < (Complex.I * ((Y + 1 : ℝ) : ℂ)).im by rw [hu0]; linarith) matrix_linear_eq_of_mvpoly_poly_lem_12 hu
  · right
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp h)
    obtain ⟨WittSubspaceNs1126, _, hee⟩ := exp_norm_le_lem_108 hε
    refine ⟨max MatrixLinearNs1718 WittSubspaceNs1126, fun u hu => ?_⟩
    rw [key u (le_trans (le_max_left _ _) hu)]
    exact hball (by rw [dist_zero_right]; exact hee u (le_trans (le_max_right _ _) hu))
      (Set.mem_compl_singleton_iff.mpr (complex_analytic_ne_zero_lem_80 u))

theorem complex_analytic_le_of_mvpoly_poly_lem_4 (hJ1 : ConvexMeasureNs1344) {n : ℕ} (B : Finset (ArtinGaloisNs1844 n))
    (G : Finset (MvPolynomial (Fin n) ℂ)) :
    ∃ Y : ℝ, ∀ P ∈ B, ∀ u : ℂ, Y ≤ u.im → artinGaloisDef_534 (P.β u) ∈ IsMvpolyPolyAbsEqZeroPred2 G →
      ∀ u' ∈ MatrixLinearNs4, artinGaloisDef_534 (P.β u') ∈ IsMvpolyPolyAbsEqZeroPred2 G := by
  have h : ∀ (P : ArtinGaloisNs1844 n) (F : MvPolynomial (Fin n) ℂ), ∃ Y : ℝ,
      (∀ u ∈ MatrixLinearNs4, MvPolynomial.eval (artinGaloisDef_534 (P.β u)) F = 0) ∨
        ∀ u : ℂ, Y ≤ u.im → MvPolynomial.eval (artinGaloisDef_534 (P.β u)) F ≠ 0 := by
    intro P F
    rcases polynomial_rings_ne_of_card_lem hJ1 P F with h | ⟨Y, hY⟩
    exacts [⟨0, Or.inl h⟩, ⟨Y, Or.inr hY⟩]
  choose IsMatrixLinearExistsPred544 h_tendsto_hyp_104 using h
  obtain ⟨Y, hY⟩ := abs_sum_le_lem_28 (B ×ˢ G) (fun p => IsMatrixLinearExistsPred544 p.1 p.2)
  refine ⟨Y, fun P hP u hu hV u' hu' F hF => ?_⟩
  rcases h_tendsto_hyp_104 P F with h | h
  · exact h u' hu'
  · exact absurd (hV F hF) (h u ((hY (P, F) (Finset.mem_product.mpr ⟨hP, hF⟩)).trans hu))

theorem artin_galois_eq_lem_1870 {n : ℕ} (V : CoreArithmeticNs2430 n) (P : ArtinGaloisNs1844 n) (i : Fin n)
    (hconst : ∀ k, k ∉ V.S → P.e k = 0 ∧ ∃ z : ℂ, ∀ u ∈ MatrixLinearNs4, P.β u k = z)
    (hinf : (artinGaloisDef_834 '' ((fun u => P.β u i) '' MatrixLinearNs4)).Infinite)
    (hV : ∀ u ∈ MatrixLinearNs4, artinGaloisDef_534 (P.β u) ∈ V.V) : Over P V := by
  refine ⟨hV, hconst, fun k hk ⟨w, hw⟩ => hinf ?_⟩
  refine ((V.fibre k hk (artinGaloisDef_834 w)).image (fun x => x i)).subset ?_
  rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
  exact ⟨artinGaloisDef_534 (P.β u), ⟨hV u hu, by simp [artinGaloisDef_534, hw u hu]⟩, rfl⟩

end PolynomialRingsNs360.P.CoreArithmeticNs888
