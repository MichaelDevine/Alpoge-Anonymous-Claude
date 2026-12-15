import Proofs.PolynomialRings.MilnorWoodComp
import Proofs.ConvexMeasure.ConvexMeasureNs484NormSumLe
import Proofs.MatrixLinear.MatrixLinearNs1406MvpolyPolyExists
import Proofs.PolynomialRings.PolynomialRingsNs1058ArtinGaloisEq

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace Arithmetic2.MilnorWood.Core
open Hyperbolic (Space2 matrixNormSumDef)

variable {X : Type} [TopologicalSpace X]

private def IsLogNormSumLePred {N r : ℕ} (U : MatrixLinearNs626 X N) (ξ : Fin r → Space2 N) (e : Fin r → X → ℂ) (x : X) : ℝ :=
  ∑ j, (Real.log (matrixNormSumDef (U.p x - ξ j) + ‖1 - e j x‖ ^ 2) - Real.log (1 + matrixNormSumDef (U.p x) + ‖1 - e j x‖ ^ 2))

private lemma convex_measure_ne_zero_lem_140 {N : ℕ} (v : Space2 N) : 0 ≤ matrixNormSumDef v :=
  Finset.sum_nonneg fun _ _ => by positivity

private lemma core_arithmetic_le_lem_1090 {N : ℕ} (v ξ : Space2 N) : matrixNormSumDef (v - ξ) ≤ 2 * matrixNormSumDef v + 2 * matrixNormSumDef ξ := by
  unfold matrixNormSumDef
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ => ?_
  have h1 := norm_sub_le (v k) (ξ k)
  have h2 := norm_nonneg (v k - ξ k)
  simp only [Pi.sub_apply]
  have h3 : ‖v k - ξ k‖ ^ 2 ≤ (‖v k‖ + ‖ξ k‖) ^ 2 := pow_le_pow_left₀ h2 h1 2
  nlinarith [sq_nonneg (‖v k‖ - ‖ξ k‖)]

private lemma mvpoly_poly_iff_lem_110 {N : ℕ} (v ξ : Space2 N) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ (matrixNormSumDef (v - ξ) + t) / (1 + matrixNormSumDef v + t) := by
  have := convex_measure_ne_zero_lem_140 (v - ξ); have := convex_measure_ne_zero_lem_140 v
  positivity

private lemma matrix_linear_le_lem_1078 {N : ℕ} (v ξ : Space2 N) {t : ℝ} (ht : 0 ≤ t) :
    (matrixNormSumDef (v - ξ) + t) / (1 + matrixNormSumDef v + t) ≤ matrixNormSumDef (v - ξ) + t := by
  have := convex_measure_ne_zero_lem_140 (v - ξ); have := convex_measure_ne_zero_lem_140 v
  exact div_le_self (by positivity) (by linarith)

private lemma core_arithmetic_le_lem_4308 {N : ℕ} (v ξ : Space2 N) {t : ℝ} (ht : 0 ≤ t) :
    (matrixNormSumDef (v - ξ) + t) / (1 + matrixNormSumDef v + t) ≤ 2 + 2 * matrixNormSumDef ξ := by
  have h0 := convex_measure_ne_zero_lem_140 v; have h1 := convex_measure_ne_zero_lem_140 ξ; have h2 := core_arithmetic_le_lem_1090 v ξ
  rw [div_le_iff₀ (by positivity)]
  nlinarith [mul_nonneg h1 h0, mul_nonneg h1 ht]

omit [TopologicalSpace X] in
private lemma exp_norm_prod_eq_lem {N r : ℕ} (U : MatrixLinearNs626 X N) (ξ : Fin r → Space2 N) (e : Fin r → X → ℂ)
    (μ : ℕ) {w : X} (hpos : ∀ j, 0 < matrixNormSumDef (U.p w - ξ j) + ‖1 - e j w‖ ^ 2) :
    Real.exp (μ * IsLogNormSumLePred U ξ e w) =
      ∏ j, ((matrixNormSumDef (U.p w - ξ j) + ‖1 - e j w‖ ^ 2) / (1 + matrixNormSumDef (U.p w) + ‖1 - e j w‖ ^ 2)) ^ μ := by
  unfold IsLogNormSumLePred
  rw [Finset.mul_sum, Real.exp_sum]
  refine Finset.prod_congr rfl fun j _ => ?_
  have ha := hpos j
  have hb : 0 < 1 + matrixNormSumDef (U.p w) + ‖1 - e j w‖ ^ 2 := by have := convex_measure_ne_zero_lem_140 (U.p w); positivity
  rw [← Real.log_div ha.ne' hb.ne', Real.exp_nat_mul, Real.exp_log (div_pos ha hb)]

private lemma card_norm_ne_lem (hl : CoreArithmeticNs134) (hc : CoreArithmeticNs2632) {N : ℕ} {U : MatrixLinearNs626 X N} (hU : U.IsMvpolyPolyAbsNeZeroPred2) {x₀ : X}
    (hx : x₀ ∈ U.Ω) : ∃ e : X → ℂ, U.MatrixLinearNs1264 e ∧ e x₀ = 1 ∧ ∀ x ∈ U.abs_le_lem_6 (U.p x₀), x ≠ x₀ → e x = 0 := by
  obtain ⟨c, hc'⟩ := hc.separation N X U hU
  obtain ⟨f, hf, hf1, core_arithmetic_eq_zero_lem_46⟩ := hc' x₀ hx
  obtain ⟨-, -, -, -, -, -, hα, -, -⟩ := hl.matrix_linear_prop_of_norm_lem_16 N X U hU
  have h_eq_hyp_1204 : U.ConvexMeasureAlgebraNs ((c : ℝ) • U.α) := Submodule.smul_mem _ _ (Submodule.subset_span hα)
  obtain ⟨-, -, absDef_164, -⟩ := (hl.val_fld_2340 N X U hU).2 _ h_eq_hyp_1204
  exact ⟨f, absDef_164 f (Or.inr hf), hf1, core_arithmetic_eq_zero_lem_46⟩

private lemma matrix_linear_eq_lem_5484 (hl : CoreArithmeticNs134) {N : ℕ} {U : MatrixLinearNs626 X N} (hU : U.IsMvpolyPolyAbsNeZeroPred2) {f : X → ℂ}
    (hf : U.MatrixLinearNs1264 f) : U.MatrixLinearNs1264 fun x => 1 - f x := by
  obtain ⟨matrix_linear_eq_of_mvpoly_poly_lem_444, h_eq_hyp_6194, -⟩ := hl.matrix_linear_prop_of_norm_lem_16 N X U hU
  have h := (h_eq_hyp_6194 _ _ (matrix_linear_eq_of_mvpoly_poly_lem_444 (MvPolynomial.C 1)) ((h_eq_hyp_6194 _ _ (matrix_linear_eq_of_mvpoly_poly_lem_444 (MvPolynomial.C (-1))) hf).2)).1
  convert h using 1
  funext x
  simp; ring

private lemma matrix_linear_eq_lem_8818 (hl : CoreArithmeticNs134) {N : ℕ} {U : MatrixLinearNs626 X N} (hU : U.IsMvpolyPolyAbsNeZeroPred2) (k : Fin N) (c : ℂ) :
    U.MatrixLinearNs1264 fun x => U.p x k - c := by
  obtain ⟨matrix_linear_eq_of_mvpoly_poly_lem_444, -⟩ := hl.matrix_linear_prop_of_norm_lem_16 N X U hU
  convert matrix_linear_eq_of_mvpoly_poly_lem_444 (MvPolynomial.X k - MvPolynomial.C c) using 1
  funext x; simp

private lemma matrix_linear_eq_lem_6290 (hl : CoreArithmeticNs134) {N : ℕ} {U : MatrixLinearNs626 X N} (hU : U.IsMvpolyPolyAbsNeZeroPred2) :
    U.MatrixLinearNs1264 fun _ => (1 : ℂ) := by
  obtain ⟨matrix_linear_eq_of_mvpoly_poly_lem_444, -⟩ := hl.matrix_linear_prop_of_norm_lem_16 N X U hU
  simpa using matrix_linear_eq_of_mvpoly_poly_lem_444 (MvPolynomial.C 1)

omit [TopologicalSpace X] in
private lemma norm_eq_lem_72 {N : ℕ} (U : MatrixLinearNs626 X N) (ξ : Space2 N) (e : X → ℂ) (x : X) :
    cont_measurable_norm_eq_lem (Fin.cons (fun x => 1 - e x) (fun k x => U.p x k - ξ k) : Fin (N + 1) → X → ℂ) x =
      matrixNormSumDef (U.p x - ξ) + ‖1 - e x‖ ^ 2 := by
  unfold cont_measurable_norm_eq_lem matrixNormSumDef
  rw [Fin.sum_univ_succ]
  simp [add_comm]

omit [TopologicalSpace X] in
private lemma norm_eq_lem_46 {N : ℕ} (U : MatrixLinearNs626 X N) (e : X → ℂ) (x : X) :
    cont_measurable_norm_eq_lem (Fin.cons (fun _ => 1) (Fin.cons (fun x => 1 - e x) (fun k x => U.p x k)) : Fin (N + 2) → X → ℂ) x =
      1 + matrixNormSumDef (U.p x) + ‖1 - e x‖ ^ 2 := by
  unfold cont_measurable_norm_eq_lem matrixNormSumDef
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp; ring

private lemma matrix_linear_prop_of_norm_lem_14 (hl : CoreArithmeticNs134) {N r : ℕ} {U V : MatrixLinearNs626 X N} {J : X → ℂ} (hU : U.IsMatrixLinearEqPred1430)
    (hUV : U.IsCoeffEqZeroPred6 V J) (ξ : Fin r → Space2 N) (e : Fin r → X → ℂ) (he : ∀ j, U.MatrixLinearNs1264 (e j))
    (hpos : ∀ j, ∀ x ∈ V.Ω, 0 < matrixNormSumDef (U.p x - ξ j) + ‖1 - e j x‖ ^ 2) : V.MatrixLinearNs48 (IsLogNormSumLePred U ξ e) := by
  have hV : V.IsMvpolyPolyAbsNeZeroPred2 := hUV.1
  have absDef_164 : ∀ f, U.MatrixLinearNs1264 f → V.MatrixLinearNs1264 f := hUV.2.2.2.1
  obtain ⟨-, -, -, -, -, h0, -, matrix_linear_le_lem_250, -⟩ := hl.matrix_linear_prop_of_norm_lem_16 N X V hV
  have hsum : ∀ B : Fin r → X → ℝ, (∀ j, V.MatrixLinearNs220 (B j)) → V.MatrixLinearNs220 fun x => ∑ j, B j x := by
    intro B hB
    have : (fun x => ∑ j, B j x) = ∑ j, B j := by funext x; simp [Finset.sum_apply]
    rw [this]
    exact Finset.sum_induction _ V.MatrixLinearNs220 (fun a b ha hb => matrix_linear_le_lem_250 a b ha hb) h0 fun j _ => hB j
  refine ⟨fun x => ∑ j, Real.log (matrixNormSumDef (U.p x - ξ j) + ‖1 - e j x‖ ^ 2),
    fun x => ∑ j, Real.log (1 + matrixNormSumDef (U.p x) + ‖1 - e j x‖ ^ 2), hsum _ fun j => ?_, hsum _ fun j => ?_, ?_⟩
  · refine ⟨N + 1, Fin.cons (fun x => 1 - e j x) (fun k x => U.p x k - ξ j k), fun i => ?_, fun x hx => ?_⟩
    · refine Fin.cases ?_ (fun k => ?_) i
      · simpa using absDef_164 _ (matrix_linear_eq_lem_5484 hl hU.1 (he j))
      · simpa using absDef_164 _ (matrix_linear_eq_lem_8818 hl hU.1 k (ξ j k))
    · rw [norm_eq_lem_72]; exact ⟨hpos j x hx, rfl⟩
  · refine ⟨N + 2, Fin.cons (fun _ => 1) (Fin.cons (fun x => 1 - e j x) (fun k x => U.p x k)),
      fun i => ?_, fun x hx => ?_⟩
    · refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun k => ?_) i) i
      · simpa using absDef_164 _ (matrix_linear_eq_lem_6290 hl hU.1)
      · simpa using absDef_164 _ (matrix_linear_eq_lem_5484 hl hU.1 (he j))
      · simpa using absDef_164 _ (matrix_linear_eq_lem_8818 hl hU.1 k 0)
    · rw [norm_eq_lem_46]; exact ⟨by have := convex_measure_ne_zero_lem_140 (U.p x); positivity, rfl⟩
  · funext x
    simp [IsLogNormSumLePred, Finset.sum_sub_distrib]

private lemma mvpoly_poly_ne_zero_lem_4 {n : ℕ} (k : Fin n) (c : ℂ) : (MvPolynomial.X k - MvPolynomial.C c : MvPolynomial (Fin n) ℂ) ≠ 0 := by
  intro h
  have := congrArg (MvPolynomial.eval fun _ => c + 1) h
  simp at this

private lemma matrix_linear_eq_lem_478 (hl : CoreArithmeticNs134) {n r : ℕ} {U : MatrixLinearNs626 X (n + 1)} (hU : U.IsMatrixLinearEqPred1430) (x : Fin r → X) :
    ∃ V : MatrixLinearNs626 X (n + 1), U.IsCoeffEqZeroPred6 V 1 ∧ V.p = U.p ∧ ∀ i, x i ∉ V.Ω := by
  set P : MvPolynomial (Fin (n + 1)) ℂ := ∏ i, (MvPolynomial.X 0 - MvPolynomial.C (U.p (x i) 0)) with hP
  obtain ⟨matrix_linear_eq_of_mvpoly_poly_lem_444, -⟩ := hl.matrix_linear_prop_of_norm_lem_16 (n + 1) X U hU.1
  have h_ne_hyp_196 : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => mvpoly_poly_ne_zero_lem_4 0 _
  have h_ne_zero_hyp_1908 : U.Δ * P ≠ 0 := mul_ne_zero hU.1.1 h_ne_hyp_196
  obtain ⟨ξ, hξ⟩ : ∃ ξ, MvPolynomial.eval ξ (U.Δ * P) ≠ 0 := by
    by_contra h
    push Not at h
    exact h_ne_zero_hyp_1908 (MvPolynomial.funext fun ξ => by simpa using h ξ)
  rw [MvPolynomial.eval_mul, mul_ne_zero_iff] at hξ
  have hS := hl.deriv_sum_eq_of_analytic_lem (n + 1) X U hU.1
  obtain ⟨x₀, hx₀⟩ := hU.2.nonempty
  have IsPolyCoeffNatDegLePred6 : 0 < U.deg_ne_lem := by
    rw [← hS.2.1 _ (hU.1.2.1 x₀ hx₀)]
    exact Set.ncard_pos (hU.1.2.2.2 _) |>.mpr ⟨x₀, hx₀, rfl⟩
  obtain ⟨w, hw⟩ : (U.abs_le_lem_6 ξ).Nonempty := by
    apply Set.nonempty_of_ncard_ne_zero
    rw [hS.2.1 ξ hξ.1]; omega
  have hg : U.MatrixLinearNs1264 fun y => MvPolynomial.eval (U.p y) P := matrix_linear_eq_of_mvpoly_poly_lem_444 P
  obtain ⟨⟨V, hUV, hp, hV⟩, -⟩ := hl.val_fld_3178 (n + 1) X U _ hU hg ⟨w, hw.1, by rw [hw.2]; exact hξ.2⟩
  refine ⟨V, hUV, hp, fun i hi => hV _ hi ?_⟩
  rw [hP, MvPolynomial.eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)


private lemma matrix_linear_eq_lem_8074 {m : ℕ} (U : MatrixLinearNs626 X m) : U.AbelianHeightsNs8 id 1 := by
  refine ⟨fun x _ => ?_, fun x _ => by simp⟩
  have h : IsEvenlyCovered (id : X → X) x Unit :=
    ⟨inferInstance, univ, mem_univ x, isOpen_univ, isOpen_univ,
      ((Homeomorph.Set.univ X).trans (Homeomorph.prodUnique X Unit).symm).trans
        ((Homeomorph.Set.univ X).symm.prodCongr (Homeomorph.refl Unit)), fun y => rfl⟩
  exact h.to_isEvenlyCovered_preimage

theorem matrix_linear_eq_lem_3786 : IsMatrixLinearEqPred506 := by
  intro hl hc hT n r X _ U x hU hx hxU
  choose e he using fun i => card_norm_ne_lem hl hc hU.1 (hxU i)
  obtain ⟨V, hUV, hp, hxV⟩ := matrix_linear_eq_lem_478 hl hU x
  set ξ : Fin r → Space2 (n + 1) := fun i => U.p (x i) with hξ
  have hVU : V.Ω ⊆ U.Ω := by
    obtain ⟨_, _, ⟨h, _, h_step_hyp_61992, _⟩, _⟩ := hUV
    rw [h_step_hyp_61992]; exact fun w hw => hw.1
  have hpos : ∀ j, ∀ w ∈ V.Ω, 0 < matrixNormSumDef (U.p w - ξ j) + ‖1 - e j w‖ ^ 2 := by
    intro j w hw
    by_contra hle
    push Not at hle
    have h0 := convex_measure_ne_zero_lem_140 (U.p w - ξ j)
    have h_deriv_hyp_28 := sq_nonneg ‖1 - e j w‖
    have h1 : matrixNormSumDef (U.p w - ξ j) = 0 := by linarith
    have h2 : ‖1 - e j w‖ ^ 2 = 0 := by linarith
    have h_eq_hyp_6708 : U.p w = ξ j := by
      have h3 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg ‖(U.p w - ξ j) i‖)).1 h1
      funext i
      have h4 := h3 i (Finset.mem_univ i)
      rwa [sq_eq_zero_iff, norm_eq_zero, Pi.sub_apply, sub_eq_zero] at h4
    have h_step_hyp_62094 : e j w = 1 := by
      rw [sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at h2
      exact h2.symm
    by_cases hwx : w = x j
    · exact hxV j (hwx ▸ hw)
    · have h5 := (he j).2.2 w ⟨hVU hw, h_eq_hyp_6708⟩ hwx
      rw [h_step_hyp_62094] at h5
      exact one_ne_zero h5
  have hML := (hl.matrix_linear_prop_of_norm_lem_16 _ _ U hU.1).2.2.2.2.2.2.2.2
  have h_card_hyp_78 := hl.change _ _ U V 1 hU hUV
  have hint := matrix_linear_prop_of_norm_lem_14 hl hU hUV ξ e (fun j => (he j).1) hpos
  refine ⟨V, IsLogNormSumLePred U ξ e, hUV, hp, hint, ?_, ?_⟩
  · intro Λ μ hΛ f hf
    obtain ⟨hfhol, hfz, C, hC⟩ := hf
    have h_cont_hyp_170 : ContinuousOn Λ U.Ω := (hML Λ hΛ).1
    have hq : ∀ w ∈ V.Ω, ‖f w‖ ^ 2 ≤ max C 0 * (Real.exp (Λ w) * ∏ j, ((matrixNormSumDef (U.p w - ξ j) + ‖1 - e j w‖ ^ 2) /
        (1 + matrixNormSumDef (U.p w) + ‖1 - e j w‖ ^ 2)) ^ μ) := by
      intro w hw
      have h1 := hC w hw
      rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Real.exp_add,
        exp_norm_prod_eq_lem U ξ e μ (fun j => hpos j w hw)] at h1
      refine h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) ?_)
      exact mul_nonneg (Real.exp_pos _).le (Finset.prod_nonneg fun j _ =>
        pow_nonneg (mvpoly_poly_iff_lem_110 _ _ (sq_nonneg _)) _)
    have hK : ∀ w, ∏ j, ((matrixNormSumDef (U.p w - ξ j) + ‖1 - e j w‖ ^ 2) / (1 + matrixNormSumDef (U.p w) + ‖1 - e j w‖ ^ 2)) ^ μ ≤
        ∏ j, (2 + 2 * matrixNormSumDef (ξ j)) ^ μ := fun w =>
      Finset.prod_le_prod₀ (fun j _ => pow_nonneg (mvpoly_poly_iff_lem_110 _ _ (sq_nonneg _)) _)
        (fun j _ => pow_le_pow_left₀ (mvpoly_poly_iff_lem_110 _ _ (sq_nonneg _)) (core_arithmetic_le_lem_4308 _ _ (sq_nonneg _)) _)
    have h_cont_hyp_40 : f ∈ (V.pull id).core_arithmetic_eq_lem_244 (Λ ∘ id) := by
      refine ⟨hfhol, hfz, max C 0 * ∏ j, (2 + 2 * matrixNormSumDef (ξ j)) ^ μ, fun w hw => (hq w hw).trans ?_⟩
      rw [mul_comm (Real.exp _), ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hK w) (le_max_right _ _)) (Real.exp_pos _).le
    obtain ⟨-, -, -, -, hcont⟩ := h_card_hyp_78.2.2.2 X id 1 (matrix_linear_eq_lem_8074 U)
    obtain ⟨-, schemes_curves_eq_lem_3492, -, -⟩ := hcont (Λ ∘ id) h_cont_hyp_170
    obtain ⟨g, hg, hgf⟩ := schemes_curves_eq_lem_3492 f h_cont_hyp_40
    refine ⟨g, hg, hgf, fun i => ?_⟩
    obtain ⟨-, h_nonempty_hyp_18, ⟨h, hh, h_step_hyp_61992, -⟩, -⟩ := hUV
    have hD : U.Ω ⊆ closure V.Ω := by
      have hS := hl.deriv_sum_eq_of_analytic_lem _ _ U hU.1
      obtain ⟨w, hw⟩ := h_nonempty_hyp_18
      have hw' := hw
      rw [h_step_hyp_61992] at hw'
      rw [h_step_hyp_61992]
      exact (hS.2.2.2.2.2.2.1 hU.2.isPreconnected h hh.1 ⟨w, hw'.1, hw'.2⟩).1
    set K : ℝ := ∏ j ∈ Finset.univ.erase i, (2 + 2 * matrixNormSumDef (ξ j)) ^ μ
    refine ConvexMeasureNs484.convex_measure_prop_of_cont_exp_lem hl.deriv_sum_eq_of_analytic_lem hU.1 hD hVU (hxU i) hg.1 (he i).1.1 (he i).2.1 h_cont_hyp_170
      (C := max C 0 * K) μ fun w hw => ?_
    rw [hgf hw]
    refine (hq w hw).trans ?_
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    have hnn : ∀ j, 0 ≤ ((matrixNormSumDef (U.p w - ξ j) + ‖1 - e j w‖ ^ 2) / (1 + matrixNormSumDef (U.p w) + ‖1 - e j w‖ ^ 2)) ^ μ :=
      fun j => pow_nonneg (mvpoly_poly_iff_lem_110 _ _ (sq_nonneg _)) _
    have h1 : ((matrixNormSumDef (U.p w - ξ i) + ‖1 - e i w‖ ^ 2) / (1 + matrixNormSumDef (U.p w) + ‖1 - e i w‖ ^ 2)) ^ μ ≤
        (matrixNormSumDef (U.p w - U.p (x i)) + ‖1 - e i w‖ ^ 2) ^ μ :=
      pow_le_pow_left₀ (mvpoly_poly_iff_lem_110 _ _ (sq_nonneg _)) (matrix_linear_le_lem_1078 _ _ (sq_nonneg _)) _
    have h2 : ∏ j ∈ Finset.univ.erase i, ((matrixNormSumDef (U.p w - ξ j) + ‖1 - e j w‖ ^ 2) /
        (1 + matrixNormSumDef (U.p w) + ‖1 - e j w‖ ^ 2)) ^ μ ≤ K :=
      Finset.prod_le_prod₀ (fun j _ => hnn j)
        (fun j _ => pow_le_pow_left₀ (mvpoly_poly_iff_lem_110 _ _ (sq_nonneg _)) (core_arithmetic_le_lem_4308 _ _ (sq_nonneg _)) _)
    have hK0 : 0 ≤ K := Finset.prod_nonneg fun j _ => pow_nonneg (by linarith [convex_measure_ne_zero_lem_140 (ξ j)]) _
    calc max C 0 * (Real.exp (Λ w) * (((matrixNormSumDef (U.p w - ξ i) + ‖1 - e i w‖ ^ 2) /
          (1 + matrixNormSumDef (U.p w) + ‖1 - e i w‖ ^ 2)) ^ μ * ∏ j ∈ Finset.univ.erase i,
          ((matrixNormSumDef (U.p w - ξ j) + ‖1 - e j w‖ ^ 2) / (1 + matrixNormSumDef (U.p w) + ‖1 - e j w‖ ^ 2)) ^ μ))
        ≤ max C 0 * (Real.exp (Λ w) * ((matrixNormSumDef (U.p w - U.p (x i)) + ‖1 - e i w‖ ^ 2) ^ μ * K)) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul h1 h2
            (Finset.prod_nonneg fun j _ => hnn j) (pow_nonneg ?_ _)) (Real.exp_pos _).le) (le_max_right _ _)
          exact add_nonneg (convex_measure_ne_zero_lem_140 _) (sq_nonneg _)
      _ = max C 0 * K * Real.exp (Λ w) * (matrixNormSumDef (U.p w - U.p (x i)) + ‖1 - e i w‖ ^ 2) ^ μ := by ring
  · intro X' _ π d μ L hπ hL
    have h_step_hyp_12520 : V.IsMvpolyPolyAbsNeZeroPred2 := hUV.1
    have h_step_hyp_40604 : V.AbelianHeightsNs8 π d := (h_card_hyp_78.2.2.2 X' π d hπ).1
    have h_step_hyp_10878 := hl.cover _ _ _ V π d h_step_hyp_12520 h_step_hyp_40604
    have h_det_ne_zero_hyp_60 := hl.cover _ _ _ U π d hU.1 hπ
    have h_eq_hyp_1204 : V.ConvexMeasureAlgebraNs (L + (μ : ℝ) • IsLogNormSumLePred U ξ e) := by
      refine Submodule.add_mem _ (h_card_hyp_78.2.2.1 L hL) (Submodule.smul_mem _ _ ?_)
      obtain ⟨B, B', hB, hB', h_nat_deg_eq_hyp_30⟩ := hint
      rw [h_nat_deg_eq_hyp_30]
      exact Submodule.sub_mem _ (Submodule.subset_span hB) (Submodule.subset_span hB')
    refine MatrixLinearNs1406.matrix_linear_prop_of_exp_norm_lem_2 hl hT hU hUV x hxU π d μ hπ hL (h_step_hyp_10878.2.2.2.2.2.1 _ h_eq_hyp_1204) ?_
    intro f hf h_mem_hyp_1406
    obtain ⟨-, -, C₀, hC₀⟩ := hf
    have h_eq_hyp_1538 := (hl.matrix_linear_prop_of_norm_lem_16 _ _ (U.pull π) h_det_ne_zero_hyp_60.1).2.2.2.2.2.2.2.2
    have hsep : ∀ j w, π w ∈ U.abs_le_lem_6 (ξ j) → e j (π w) = 1 → π w = x j := by
      intro j w hw h1
      by_contra coeff_ne_zero_of_val_lem
      rw [(he j).2.2 (π w) hw coeff_ne_zero_of_val_lem] at h1
      exact zero_ne_one h1
    obtain ⟨C, h_step_hyp_9860⟩ := PolynomialRingsNs1058.polynomial_rings_prop_of_mvpoly_poly_lem_834 hl.deriv_sum_eq_of_analytic_lem h_det_ne_zero_hyp_60.1 ξ (fun j => e j ∘ π)
      (fun j => hU.1.2.1 _ (hxU j)) (fun j => h_det_ne_zero_hyp_60.2.2.1 _ (he j).1.1)
      (fun j w hw => by
        by_cases h : π w = x j
        · right; simp only [Function.comp_apply, h]; exact (he j).2.1
        · left; exact (he j).2.2 (π w) ⟨hw.1, hw.2⟩ h)
      (fun j k w h_eq_hyp_1886 hj hwk hk => hx ((hsep j w ⟨h_eq_hyp_1886.1, h_eq_hyp_1886.2⟩ hj).symm.trans (hsep k w ⟨hwk.1, hwk.2⟩ hk)))
      (h_eq_hyp_1538 _ (h_det_ne_zero_hyp_60.2.2.2.2.2.1 L hL)).1 hC₀ μ
      (fun j w hw h1 => h_mem_hyp_1406 j w (hsep j w ⟨hw.1, hw.2⟩ h1))
    refine ⟨C, fun w hw => (h_step_hyp_9860 w (hVU hw)).trans_eq ?_⟩
    simp only [Function.comp_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Real.exp_add]
    rw [exp_norm_prod_eq_lem U ξ e μ (fun j => hpos j (π w) hw)]
    rfl

end Arithmetic2.MilnorWood.Core
