import Proofs.PolynomialRings.PolynomialRingsNs120CoreArithmeticLe
import Proofs.ComplexAnalytic.PolynomialRingsNs120NormAbsNe

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.PolynomialRingsNs120.MatrixLinearNs1588
open MvPolynomial Filter Topology
open scoped Classical
variable {s a k r T T₀ x y : ℕ} {ζ : V s} {F : ℕ → ℕ} {ρ : ℝ} {𝒮 : Finset (MvPolynomial (Option (Fin r)) ℂ)}

theorem combinatorics_graph_ne_zero_of_cont_card_lem {X ι : Type} [TopologicalSpace X] [Fintype ι] {S : Set X} (c : IsPreconnected S) {g : ι → X → ℂ}
    (h : ∀ i, ContinuousOn (g i) S)
    (n : ∀ x ∈ S, ∀ y ∈ S, (Finset.univ.filter (g · x = 0)).card = (Finset.univ.filter (g · y = 0)).card) (i : ι) :
    (∀ x ∈ S, g i x = 0) ∨ ∀ x ∈ S, g i x ≠ 0 := by
  let _ : TopologicalSpace (Finset ι) := ⊥
  have : DiscreteTopology (Finset ι) := ⟨rfl⟩
  have k : ContinuousOn (fun x => Finset.univ.filter (g · x = 0)) S := fun x m => by
    rw [ContinuousWithinAt, nhds_discrete, tendsto_pure]
    have e : ∀ᶠ y in 𝓝[S] x, ∀ j, g j x ≠ 0 → g j y ≠ 0 := eventually_all.2 fun j => by
      by_cases z : g j x = 0
      · simp [z]
      · exact (Tendsto.eventually_ne (h j x m) z).mono fun _ p _ => p
    filter_upwards [e, self_mem_nhdsWithin] with y p q
    refine Finset.eq_of_subset_of_card_le (fun j l => ?_) (n x m y q).le
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, not_not.1 fun z => p j z (Finset.mem_filter.1 l).2⟩
  by_contra! H
  obtain ⟨⟨x, m, p⟩, y, m', q⟩ := H
  have e : Finset.univ.filter (g · y = 0) = Finset.univ.filter (g · x = 0) := c.constant k m' m
  exact p (Finset.mem_filter.1 (e.le (Finset.mem_filter.2 ⟨Finset.mem_univ i, q⟩))).2

theorem polynomial_rings_le_lem_80 (o : PolynomialRingsNs1454 ζ F) {j : ℕ} (p : x ≤ A j T) (l : j ≤ 9 := by decide) : x ≤ F^[1] T := p.trans ((ArtinGaloisNs2270.core_arithmetic_le_lem_5182 l).trans (o.matrixLinearDef_1292.le T))
theorem cont_measurable_norm_eq_lem (o : PolynomialRingsNs1454 ζ F) (b : ContainsSpecialLinear T) (p : x ≤ T) (q : y ≤ T) : x * y ≤ F^[1] T := polynomial_rings_le_lem_80 o (ArtinGaloisNs2270.core_arithmetic_le_lem_90 b (j := 0) p q)
theorem matrix_linear_eq_of_mvpoly_poly_lem_4 (o : PolynomialRingsNs1454 ζ F) (b : ContainsSpecialLinear T) (p : x ≤ T) : x + 1 ≤ F^[1] T := polynomial_rings_le_lem_80 o (ArtinGaloisNs2270.ad b (j := 0) p (ArtinGaloisNs2270.IsAbelianHeightsLePred24 b (by norm_num)))

theorem computable_eq_lem_6 (cmp : IsMatrixLinearEqPred1446) (o : PolynomialRingsNs1454 ζ F) (b : ContainsSpecialLinear T) {h : V a → V k} {β : V a → V r} (p : ArtinGaloisNs144 ζ T ρ h) (q : ArtinGaloisNs144 ζ T ρ β) (i : Fin k) :
    ArtinGaloisNs144 ζ (F^[4] T) ρ fun x => (Fin.cons (h x i) (β x) : V (r + 1)) := by
  have u := (cmp _ ζ F T o b _ _ _ _ p).2.2.2.1 _ _ q
  refine u.linear_recurrence_eq_of_computable_lem (le_trans (by have := i.2; omega) u.2.1) fun j => ?_
  induction j using Fin.cases with
  | zero => exact ⟨Fin.castAdd r i, fun x _ => by simp⟩
  | succ j => exact ⟨Fin.natAdd k j, fun x _ => by simp⟩

variable (𝒮) in
def ArtinGaloisNs636 (a : ℕ) (ψ : V a → V (r + 1)) : Prop := ∀ P ∈ 𝒮, (∀ x ∈ MatrixLinearNs1610 1000 a, (convex_measure_eq_lem_120 P (Fin.tail (ψ x))).eval (ψ x 0) = 0) ∨
  ∀ x ∈ MatrixLinearNs1610 1000 a, (convex_measure_eq_lem_120 P (Fin.tail (ψ x))).eval (ψ x 0) ≠ 0
variable (𝒮 ρ) in
def PolynomialRingsNs1156 (β : V a → V r) (h : V a → V k) : Prop := ∀ P ∈ 𝒮, (∀ x ∈ MatrixLinearNs1610 ρ a, convex_measure_eq_lem_120 P (β x) = 0) ∨
  ((∀ x ∈ MatrixLinearNs1610 ρ a, ∀ Y, (convex_measure_eq_lem_120 P (β x)).eval Y = 0 → Y ∈ Set.range (h x)) ∧
    ∀ i, (∀ x ∈ MatrixLinearNs1610 ρ a, (convex_measure_eq_lem_120 P (β x)).eval (h x i) = 0) ∨ ∀ x ∈ MatrixLinearNs1610 ρ a, (convex_measure_eq_lem_120 P (β x)).eval (h x i) ≠ 0)

theorem abs_mem_of_inj_lem_2 (cmp : IsMatrixLinearEqPred1446) (fb : MvpolyPolyIdealStruct148) (o : PolynomialRingsNs1454 ζ F) (b : ContainsSpecialLinear T) {β : V a → V r} {h : V a → V k} (c : PolynomialRingsNs50 ζ T 1000 β) (l : ArtinGaloisNs144 ζ T 1000 h)
    (inj : ∀ x ∈ MatrixLinearNs1610 1000 a, Function.Injective (h x)) (H : PolynomialRingsNs1156 1000 𝒮 β h) :
    CoreArithmeticNs1474 ζ (F^[69] T) {p : V (r + 1) | Fin.tail p ∈ β '' ArtinGaloisNs846 a} (ArtinGaloisNs636 𝒮) := by
  have mvpoly_poly_eq_lem_1986 := o.matrix_linear_mem_of_mvpoly_poly_lem_134 b 60
  have polynomial_rings_eq_lem_4406 := o.matrix_linear_mem_of_mvpoly_poly_lem_134 mvpoly_poly_eq_lem_1986 4
  have e : F^[4] (F^[4] (F^[60] T)) = F^[68] T := by rw [abs_le_lem_2188, abs_le_lem_2188]
  have zmod_eq_of_measurable_lem_2 := (fb _ ζ F T o b a k h l inj).push (R' := F^[68] T) (o.mono T (by omega)) subset_rfl
    (fun p => (Fin.cons (p 0) (β (Fin.tail p)) : V (r + 1))) (Q' := ArtinGaloisNs636 𝒮) fun a' ψ h_step_hyp_31174 q _ _ _ => by
      have l1 := (cmp _ ζ F _ o mvpoly_poly_eq_lem_1986 _ _ _ _ (c.1.mono (o.le 60 T) le_rfl)).2.2.1 _ _ _ h_step_hyp_31174.1.computable_eq_lem_18 fun w m => (q w m).1
      have sqrtNormIntegralDef := computable_eq_lem_6 cmp o polynomial_rings_eq_lem_4406 (h_step_hyp_31174.1.mono (o.le 4 _) le_rfl) l1 0
      rw [e] at sqrtNormIntegralDef
      refine ⟨⟨sqrtNormIntegralDef, fun w m => (deriv_inj_iff_of_diff_lem (sqrtNormIntegralDef.matrix_linear_eq_lem_6810 w m).differentiableAt).2 fun v z => ?_⟩, fun P hP => ?_⟩
      · refine (deriv_inj_iff_of_diff_lem (h_step_hyp_31174.1.matrix_linear_eq_lem_6810 w m).differentiableAt).1 (h_step_hyp_31174.2 w m) v fun j => ?_
        have dt := (h_step_hyp_31174.1.computable_eq_lem_18.matrix_linear_eq_lem_6810 w m).differentiableAt
        have z' : fderiv ℂ (fun x => Fin.tail (ψ x)) w v = 0 := c.2 _ (q w m).1 (by
          rw [map_zero, ← ContinuousLinearMap.comp_apply, ← fderiv_comp w (c.1.matrix_linear_eq_lem_6810 _ (q w m).1).differentiableAt dt]
          exact funext fun i => (analytic_deriv_eq_of_diff_lem (l1.matrix_linear_eq_lem_6810 w m).differentiableAt v i).trans (z i.succ))
        induction j using Fin.cases with
        | zero => exact z 0
        | succ j => exact (analytic_deriv_eq_of_diff_lem dt v j).symm.trans (congrFun z' j)
      · simp only [Function.comp_apply, Fin.tail_cons, Fin.cons_zero]
        exact (H P hP).imp (fun z w m => by rw [z _ (q w m).1, Polynomial.eval_zero]) fun z w m u => (q w m).2 (z.1 _ (q w m).1 _ u)
  have sec : ∀ i, CoreArithmeticNs1474 ζ (F^[68] T) ((fun x => (Fin.cons (h x i) (β x) : V (r + 1))) '' ArtinGaloisNs846 a) (ArtinGaloisNs636 𝒮) := fun i => by
    have sqrtNormIntegralDef := (computable_eq_lem_6 cmp o b l c.1 i).mono (o.mono T (k := 68) (by omega)) le_rfl
    refine CoreArithmeticNs1474.mvpoly_poly_eq_lem ⟨sqrtNormIntegralDef, fun w m => (deriv_inj_iff_of_diff_lem (sqrtNormIntegralDef.matrix_linear_eq_lem_6810 w m).differentiableAt).2 fun v z =>
      (deriv_inj_iff_of_diff_lem (c.1.matrix_linear_eq_lem_6810 w m).differentiableAt).1 (c.2 w m) v fun j => z j.succ⟩ (fun P hP => ?_) (le_trans (by norm_num) (o.matrix_linear_mem_of_mvpoly_poly_lem_134 b 68))
    simp only [Fin.tail_cons, Fin.cons_zero]
    exact (H P hP).elim (fun z => .inl fun w m => by rw [z w m, Polynomial.eval_zero]) fun z => z.2 i
  refine CoreArithmeticNs1474.convex_measure_prop_of_measurable_lem_2 (ι := Option (Fin k)) (T := fun i => i.elim ((fun p : V (a + 1) => (Fin.cons (p 0) (β (Fin.tail p)) : V (r + 1))) ''
      {p | Fin.tail p ∈ ArtinGaloisNs846 a ∧ p 0 ∉ Set.range (h (Fin.tail p))}) fun i => (fun x => (Fin.cons (h x i) (β x) : V (r + 1))) '' ArtinGaloisNs846 a)
    (fun i => by cases i; exacts [zmod_eq_of_measurable_lem_2, sec _]) (o.mono T (by omega)) ?_ ?_
  · rw [Fintype.card_option, Fintype.card_fin]
    exact (cont_measurable_norm_eq_lem o (o.matrix_linear_mem_of_mvpoly_poly_lem_134 b 68) ((matrix_linear_eq_of_mvpoly_poly_lem_4 o b l.2.1).trans (o.mono T (by omega))) le_rfl).trans_eq (abs_le_lem_2188 F 1 68 T)
  · rintro p ⟨x, m, q⟩
    by_cases u : p 0 ∈ Set.range (h x)
    · obtain ⟨i, u⟩ := u
      exact ⟨some i, x, m, by simp only [u, q, Fin.cons_self_tail]⟩
    · exact ⟨none, Fin.cons (p 0) x, ⟨m, u⟩, by simp only [Fin.tail_cons, Fin.cons_zero, q, Fin.cons_self_tail]⟩

theorem matrix_deriv_nat_deg_ne_zero_lem (n : ℕ) (w : V a) : mono (Matrix.diagonal fun _ => n) w = w ^ n := funext fun j =>
  (Finset.prod_eq_single j (fun i _ e => by rw [Matrix.diagonal_apply_ne' _ e, pow_zero]) (by simp)).trans (by simp)

theorem matrix_linear_prop_of_matrix_lem (cmp : IsMatrixLinearEqPred1446) (ref : IsNormLePred34) (ord : IsContNormAbsExistsPred) (combinatorics_graph_eq_zero_of_mvpoly_poly_lem : IsPolySeparableInjExistsPred) (fb : MvpolyPolyIdealStruct148) (o : PolynomialRingsNs1454 ζ F) (b : ContainsSpecialLinear T) {φ : V a → V r} (c : PolynomialRingsNs50 ζ T 1000 φ)
    (linear_recurrence_eq_zero_of_submodule_matrix_lem_4 : T₀.factorial ≤ T) (cl : ∀ P ∈ 𝒮, ∀ p, (convex_measure_eq_lem_120 P p).natDegree ≠ 0 → pderiv none P ∈ 𝒮) (zp : ∀ 𝒬 ⊆ 𝒮, PolynomialRingsNs1074 ζ T₀ (∏ P ∈ 𝒬, P))
    (IsAbelianHeightsLePred24 : ∀ Q, PolynomialRingsNs1074 ζ T₀ Q → ∀ x ∈ MatrixLinearNs1610 1000 a, ∀ x' ∈ MatrixLinearNs1610 1000 a, (convex_measure_eq_lem_120 Q (φ x)).degree = (convex_measure_eq_lem_120 Q (φ x')).degree ∧
      (convex_measure_eq_lem_120 Q (φ x)).roots.toFinset.card = (convex_measure_eq_lem_120 Q (φ x')).roots.toFinset.card) :
    CoreArithmeticNs1474 ζ (F^[83] T) {p : V (r + 1) | Fin.tail p ∈ φ '' ArtinGaloisNs846 a} (ArtinGaloisNs636 𝒮) := by
  have matrix_linear_mem_lem_1776 : ∀ P ∈ 𝒮, PolynomialRingsNs1074 ζ T₀ P := fun P m => by simpa using zp {P} (by simpa using m)
  have core_arithmetic_le_lem_4728 : (1 : V a) ∈ ArtinGaloisNs846 a := fun j => by simp
  have m1 : (1 : V a) ∈ MatrixLinearNs1610 1000 a := complex_analytic_mem_lem_158 (by norm_num) core_arithmetic_le_lem_4728
  have MatrixLinearNs2180 : T₀ ≤ T := (Nat.self_le_factorial _).trans linear_recurrence_eq_zero_of_submodule_matrix_lem_4
  have matrixLinearDef_164 : (65536 : ℝ) ≤ T := by exact_mod_cast b
  obtain ⟨𝒬, val_fld_2712⟩ : ∃ 𝒬 : Finset _, 𝒬 = 𝒮.filter fun P => convex_measure_eq_lem_120 P (φ 1) ≠ 0 := ⟨_, rfl⟩
  have sub : 𝒬 ⊆ 𝒮 := val_fld_2712 ▸ Finset.filter_subset _ _
  have nz : ∀ P ∈ 𝒮, ∀ x ∈ MatrixLinearNs1610 1000 a, P ∈ 𝒬 ↔ convex_measure_eq_lem_120 P (φ x) ≠ 0 := fun P m x IsMatrixLinearLePred76 => by
    rw [val_fld_2712, Finset.mem_filter, and_iff_right m, Ne, Ne, ← Polynomial.degree_eq_bot, ← Polynomial.degree_eq_bot, (IsAbelianHeightsLePred24 P (matrix_linear_mem_lem_1776 P m) 1 m1 x IsMatrixLinearLePred76).1]
  have sum_le_lem_864 : ∀ p, convex_measure_eq_lem_120 (∏ P ∈ 𝒬, P) p = ∏ P ∈ 𝒬, convex_measure_eq_lem_120 P p := fun p => map_prod (aeval _) _ _
  have matrixDef_170 := zp 𝒬 sub
  generalize ∏ P ∈ 𝒬, P = Q at sum_le_lem_864 matrixDef_170
  have CoreArithmeticNs3418 : convex_measure_eq_lem_120 Q (φ 1) ≠ 0 := by rw [sum_le_lem_864]; exact Finset.prod_ne_zero_iff.2 fun P m => (nz P (sub m) 1 m1).1 m
  have deriv_coeff_nat_deg_le_lem_2 : (convex_measure_eq_lem_120 Q (φ 1)).natDegree ≤ T₀ := (poly_deg_nat_deg_le_lem _ _).trans matrixDef_170.deg_ne_lem
  have matrix_exists_lem_38 : (convex_measure_eq_lem_120 Q (φ 1)).roots.toFinset.card ≤ T := ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' _)).trans (deriv_coeff_nat_deg_le_lem_2.trans MatrixLinearNs2180)
  have logSumDef_26 := Polynomial.degree_eq_natDegree CoreArithmeticNs3418
  generalize (convex_measure_eq_lem_120 Q (φ 1)).natDegree = d at deriv_coeff_nat_deg_le_lem_2 logSumDef_26
  have matrix_linear_mem_lem_2576 : d.factorial ≤ T := (Nat.factorial_le deriv_coeff_nat_deg_le_lem_2).trans linear_recurrence_eq_zero_of_submodule_matrix_lem_4
  have r1 : (1 : ℝ) < 1 + 1 / T := lt_add_of_pos_right _ (by positivity)
  have combinatoricsGraphDef_88 : (1 + 1 / T : ℝ) ^ d.factorial ≤ 1000 := by
    refine (pow_le_pow_right₀ r1.le matrix_linear_mem_lem_2576).trans ((pow_le_pow_left₀ (by positivity) ((add_comm _ _).trans_le (Real.add_one_le_exp (1 / T))) T).trans ?_)
    rw [← Real.exp_nat_mul, mul_one_div_cancel (by positivity)]
    exact Real.exp_one_lt_d9.le.trans (by norm_num)
  obtain ⟨h, matrix_linear_eq_lem_6810, hh⟩ := combinatorics_graph_eq_zero_of_mvpoly_poly_lem a d _ (1 + 1 / T) (fun x => convex_measure_eq_lem_120 Q (φ x)) (by positivity)
    (fun i x m => by
      simp only [poly_coeff_nat_deg_le_lem_18]
      exact mvpoly_poly_eq_lem_680 (analyticAt_pi_iff.1 (c.1.matrix_linear_eq_lem_6810 x (complex_analytic_lt_lem_16 combinatoricsGraphDef_88 m))) _)
    fun x m => ⟨(IsAbelianHeightsLePred24 Q matrixDef_170 x (complex_analytic_lt_lem_16 combinatoricsGraphDef_88 m) 1 m1).1.trans logSumDef_26, (IsAbelianHeightsLePred24 Q matrixDef_170 x (complex_analytic_lt_lem_16 combinatoricsGraphDef_88 m) 1 m1).2⟩
  have val_fld_852 := (ord _ ζ F T o b a c.1.1).1 (Matrix.diagonal fun _ => d.factorial) (1 + 1 / T)
    (fun i j => by rw [Matrix.diagonal_apply]; split_ifs; exacts [matrix_linear_mem_lem_2576, T.zero_le])
    (by rw [Matrix.diagonal_map Nat.cast_zero, Matrix.det_diagonal]; exact Finset.prod_ne_zero_iff.2 fun _ _ => Nat.cast_ne_zero.2 d.factorial_ne_zero)
  rw [funext (matrix_deriv_nat_deg_ne_zero_lem d.factorial)] at val_fld_852
  have h_step_hyp_40150 : Set.MapsTo (fun w : V a => w ^ d.factorial) (MatrixLinearNs1610 (1 + 1 / T) a) (MatrixLinearNs1610 1000 a) := fun w m j => ⟨pow_ne_zero _ (m j).1,
    ((norm_pow _ _).trans_lt (pow_lt_pow_left₀ (m j).2 (norm_nonneg _) d.factorial_ne_zero)).trans_le combinatoricsGraphDef_88⟩
  have mvpoly_poly_eq_lem_1986 := o.matrix_linear_mem_of_mvpoly_poly_lem_134 b 1
  have core_arithmetic_le_lem_4402 := o.matrix_linear_mem_of_mvpoly_poly_lem_134 mvpoly_poly_eq_lem_1986 4
  have coreArithmeticDef_306 := o.matrix_linear_mem_of_mvpoly_poly_lem_134 core_arithmetic_le_lem_4402 4
  have combinatoricsGraphDef_290 := c.comp val_fld_852 h_step_hyp_40150 ((cmp _ ζ F _ o mvpoly_poly_eq_lem_1986 _ _ _ _ (c.1.mono (o.le 1 T) le_rfl)).2.2.1 _ _ _ val_fld_852.1 h_step_hyp_40150)
  have polynomial_rings_eq_lem_3886 : ∀ P ∈ 𝒬, ∀ w ∈ MatrixLinearNs1610 (1 + 1 / T) a, ∀ Y, (convex_measure_eq_lem_120 P (φ (w ^ d.factorial))).eval Y = 0 → Y ∈ Set.range (h w) := fun P m w submodule_eq_lem_196 Y z =>
    ((hh w submodule_eq_lem_196).2 Y).1 (by rw [sum_le_lem_864, Polynomial.eval_prod]; exact Finset.prod_eq_zero m z)
  have co : ∀ P ∈ 𝒬, ∀ i, (∀ w ∈ MatrixLinearNs1610 (1 + 1 / T) a, (convex_measure_eq_lem_120 P (φ (w ^ d.factorial))).eval (h w i) = 0) ∨
      ∀ w ∈ MatrixLinearNs1610 (1 + 1 / T) a, (convex_measure_eq_lem_120 P (φ (w ^ d.factorial))).eval (h w i) ≠ 0 := fun P m => by
    have e : ∀ w ∈ MatrixLinearNs1610 (1 + 1 / T) a, (Finset.univ.filter fun i => (convex_measure_eq_lem_120 P (φ (w ^ d.factorial))).eval (h w i) = 0).card =
        (convex_measure_eq_lem_120 P (φ (w ^ d.factorial))).roots.toFinset.card := fun w submodule_eq_lem_196 => by
      rw [← Finset.card_image_of_injective _ (hh w submodule_eq_lem_196).1]
      congr 1
      ext Y
      rw [Multiset.mem_toFinset, Polynomial.mem_roots ((nz P (sub m) _ (h_step_hyp_40150 submodule_eq_lem_196)).1 m), Finset.mem_image]
      exact ⟨fun ⟨i, p, q⟩ => q ▸ (Finset.mem_filter.1 p).2, fun z => (polynomial_rings_eq_lem_3886 P m w submodule_eq_lem_196 Y z).imp fun i q =>
        ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [q]; exact z⟩, q⟩⟩
    refine combinatorics_graph_ne_zero_of_cont_card_lem complex_analytic_le_lem_8 (g := fun i w => (convex_measure_eq_lem_120 P (φ (w ^ d.factorial))).eval (h w i)) (fun i w submodule_eq_lem_196 => ?_) fun w submodule_eq_lem_196 w' h_step_hyp_27342 =>
      (e w submodule_eq_lem_196).trans ((IsAbelianHeightsLePred24 P (matrix_linear_mem_lem_1776 P (sub m)) _ (h_step_hyp_40150 submodule_eq_lem_196) _ (h_step_hyp_40150 h_step_hyp_27342)).2.trans (e w' h_step_hyp_27342).symm)
    simp only [mvpoly_poly_deriv_lt_lem_32]
    refine (mvpoly_poly_eq_lem_680 (fun j => ?_) P).continuousAt.continuousWithinAt
    cases j
    exacts [analyticAt_pi_iff.1 (matrix_linear_eq_lem_6810 w submodule_eq_lem_196) i, analyticAt_pi_iff.1 (combinatoricsGraphDef_290.1.matrix_linear_eq_lem_6810 w submodule_eq_lem_196) _]
  have matrix_linear_le_lem_2338 : ∀ i, ∃ P ∈ 𝒮, ∀ w ∈ MatrixLinearNs1610 (1 + 1 / T) a, (convex_measure_eq_lem_120 P (φ (w ^ d.factorial))).eval (h w i) = 0 ∧
      (convex_measure_eq_lem_120 P (φ (w ^ d.factorial))).derivative.eval (h w i) ≠ 0 := fun i => by
    have m0 : (1 : V a) ∈ MatrixLinearNs1610 (1 + 1 / T) a := complex_analytic_mem_lem_158 r1 core_arithmetic_le_lem_4728
    have z := ((hh 1 m0).2 _).2 ⟨i, rfl⟩
    rw [sum_le_lem_864, Polynomial.eval_prod, Finset.prod_eq_zero_iff] at z
    obtain ⟨P, m, mvpolyPolySumDef_62⟩ := (𝒬.filter fun P => (convex_measure_eq_lem_120 P (φ (1 ^ d.factorial))).eval (h 1 i) = 0).exists_min_image
      (fun P => (convex_measure_eq_lem_120 P (φ (1 ^ d.factorial))).natDegree) (z.imp fun _ => Finset.mem_filter.2)
    obtain ⟨m, z⟩ := Finset.mem_filter.1 m
    have d0 := (Polynomial.natDegree_pos_iff_degree_pos.2 (Polynomial.degree_pos_of_root ((nz P (sub m) _ (h_step_hyp_40150 m0)).1 m) z)).ne'
    have m' := (nz _ (cl P (sub m) _ d0) _ (h_step_hyp_40150 m0)).2 fun e => d0 (Polynomial.natDegree_eq_zero_of_derivative_eq_zero ((mvpoly_poly_deriv_exists_lem_22 _ _).trans e))
    refine ⟨P, sub m, fun w submodule_eq_lem_196 => ⟨(co P m i).resolve_right (fun q => q 1 m0 z) w submodule_eq_lem_196, ?_⟩⟩
    rw [mvpoly_poly_deriv_exists_lem_22]
    refine (co _ m' i).resolve_left (fun q => ?_) w submodule_eq_lem_196
    have := mvpolyPolySumDef_62 _ (Finset.mem_filter.2 ⟨m', q 1 m0⟩)
    rw [← mvpoly_poly_deriv_exists_lem_22] at this
    exact this.not_gt (Polynomial.natDegree_derivative_lt d0)
  choose P matrix_linear_mem_lem_2048 hP using matrix_linear_le_lem_2338
  have h_lt_hyp_1872 : T ≤ F^[4] (F^[1] T) := (o.le 1 T).trans (o.le 4 _)
  have val_fld_3436 := (cmp _ ζ F _ o core_arithmetic_le_lem_4402 _ _ _ _ combinatoricsGraphDef_290.1).2.2.2.2 _ (matrix_exists_lem_38.trans h_lt_hyp_1872) h P matrix_linear_eq_lem_6810 fun i => ⟨(matrix_linear_mem_lem_1776 _ (matrix_linear_mem_lem_2048 i)).mono (MatrixLinearNs2180.trans h_lt_hyp_1872), hP i⟩
  obtain ⟨N, hN, a', ψ, hψ, polynomial_rings_iff_lem_290⟩ := ref _ ζ F T o b a c.1.1
  have e : F^[69] (F^[4] (F^[4] (F^[4] (F^[1] T)))) = F^[82] T := by rw [abs_le_lem_2188, abs_le_lem_2188, abs_le_lem_2188, abs_le_lem_2188]
  refine CoreArithmeticNs1474.convex_measure_prop_of_measurable_lem_2 (R := F^[82] T) (T := fun i => {p | Fin.tail p ∈ ((φ ∘ fun w => w ^ d.factorial) ∘ ψ i) '' ArtinGaloisNs846 (a' i)}) (fun i => ?_)
    (o.mono T (by omega)) ?_ ?_
  · obtain ⟨h_step_hyp_31174, h_step_hyp_3446, -⟩ := hψ i
    have h_eq_hyp_9542 := h_step_hyp_31174.1.mono ((o.le 4 _).trans (o.le 4 _)) le_rfl
    rw [← e]
    refine abs_mem_of_inj_lem_2 cmp fb o (o.matrix_linear_mem_of_mvpoly_poly_lem_134 coreArithmeticDef_306 4) (combinatoricsGraphDef_290.comp h_step_hyp_31174 h_step_hyp_3446 ((cmp _ ζ F _ o coreArithmeticDef_306 _ _ _ _ (combinatoricsGraphDef_290.1.mono (o.le 4 _) le_rfl)).2.2.1 _ _ _ h_eq_hyp_9542 h_step_hyp_3446))
      ((cmp _ ζ F _ o coreArithmeticDef_306 _ _ _ _ val_fld_3436).2.2.1 _ _ _ h_eq_hyp_9542 h_step_hyp_3446) (fun x m => (hh _ (h_step_hyp_3446 m)).1) fun P m => ?_
    by_cases q : P ∈ 𝒬
    · exact .inr ⟨fun x IsMatrixLinearLePred76 => polynomial_rings_eq_lem_3886 P q _ (h_step_hyp_3446 IsMatrixLinearLePred76), fun j => (co P q j).imp (fun z x IsMatrixLinearLePred76 => z _ (h_step_hyp_3446 IsMatrixLinearLePred76)) fun z x IsMatrixLinearLePred76 => z _ (h_step_hyp_3446 IsMatrixLinearLePred76)⟩
    · exact .inl fun x IsMatrixLinearLePred76 => not_not.1 fun z => q ((nz P m _ (h_step_hyp_40150 (h_step_hyp_3446 IsMatrixLinearLePred76))).2 z)
  · rw [Fintype.card_fin]
    exact (cont_measurable_norm_eq_lem o (o.matrix_linear_mem_of_mvpoly_poly_lem_134 b 82) (hN.trans (o.mono T (by omega))) le_rfl).trans_eq (abs_le_lem_2188 F 1 82 T)
  · rintro p ⟨x, m, q⟩
    choose w hw using fun j => IsAlgClosed.exists_pow_nat_eq (x j) d.factorial_pos
    obtain ⟨i, v, mv, e⟩ := polynomial_rings_iff_lem_290 w fun j => ⟨fun z => (m j).1 (by rw [← hw, z, zero_pow d.factorial_ne_zero]),
      (pow_le_one_iff_of_nonneg (norm_nonneg _) d.factorial_ne_zero).1 (by rw [← norm_pow, hw]; exact (m j).2)⟩
    exact ⟨i, v, mv, (congrArg φ (funext fun j => (congrArg (fun u : V a => u j ^ d.factorial) e).trans (hw j))).trans q⟩

theorem lin_indep_exists_lem (o : PolynomialRingsNs1454 ζ F) (b : ContainsSpecialLinear T) (l : r ≤ T) : ∃ 𝒮 : Finset (MvPolynomial (Option (Fin r)) ℂ),
    (∀ Q, PolynomialRingsNs1074 ζ T Q → rename (finSuccEquiv r) Q ∈ 𝒮) ∧ (∀ P ∈ 𝒮, ∀ p, (convex_measure_eq_lem_120 P p).natDegree ≠ 0 → pderiv none P ∈ 𝒮) ∧
      ∀ 𝒬 ⊆ 𝒮, PolynomialRingsNs1074 ζ (F^[3] T) (∏ P ∈ 𝒬, P) := by
  have mvpoly_poly_eq_lem_1986 := o.matrix_linear_mem_of_mvpoly_poly_lem_134 b 1
  have u := o.le 1 T
  have r1 := matrix_linear_eq_of_mvpoly_poly_lem_4 o b l
  have hL : ∀ j ≤ T, PolynomialRingsNs274.tensorPower^[3] (F^[1] T) * T ^ j ≤ A 2 (F^[1] T) := fun j h => ArtinGaloisNs2270.core_arithmetic_le_lem_90 mvpoly_poly_eq_lem_1986 (PolynomialRingsNs274.mvpoly_poly_le_lem_174 mvpoly_poly_eq_lem_1986) (ArtinGaloisNs2270.tensorPower mvpoly_poly_eq_lem_1986 (j := 0) u (h.trans u))
  obtain ⟨S, cS, hS⟩ := mvpoly_poly_card_iff_lem_4 (ζ := ζ) (κ := Option (Fin r)) (ArtinGaloisNs2270.matrix_linear_mem_of_mvpoly_poly_lem_134 mvpoly_poly_eq_lem_1986 (j := 2)) le_rfl
    (by rw [Fintype.card_option, Fintype.card_fin]; exact ArtinGaloisNs2270.ad mvpoly_poly_eq_lem_1986 (ArtinGaloisNs2270.IsIdealAbsExistsPred (o.polynomial_rings_le_lem_132 0 T)) (ArtinGaloisNs2270.IsIdealAbsExistsPred r1))
  rw [ArtinGaloisNs2270.core_arithmetic_le_lem_2860] at cS
  have mk : ∀ P, (∃ j ≤ T, PolynomialRingsNs1146 ζ T (PolynomialRingsNs274.tensorPower^[3] (F^[1] T) * T ^ j) P ∧ ∀ p, (convex_measure_eq_lem_120 P p).natDegree + j ≤ T) → P ∈ S.filter fun P =>
      ∃ j ≤ T, PolynomialRingsNs1146 ζ T (PolynomialRingsNs274.tensorPower^[3] (F^[1] T) * T ^ j) P ∧ ∀ p, (convex_measure_eq_lem_120 P p).natDegree + j ≤ T := fun P ⟨j, h, z⟩ =>
    Finset.mem_filter.2 ⟨(hS P).2 (z.1.deriv_coeff_abs_mem_lem (ArtinGaloisNs2270.IsIdealAbsExistsPred u) (hL j h)), j, h, z⟩
  refine ⟨_, fun Q h => mk _ ?_, fun P m p d => mk _ ?_, fun 𝒬 sub => ?_⟩
  · have z := (h.polynomial_rings_prop_of_card_lem_32 o (k := 0) u (by rw [Fintype.card_fin]; exact r1)).rename (finSuccEquiv r)
    exact ⟨0, T.zero_le, by rw [pow_zero, mul_one]; exact z, fun p => (poly_deg_nat_deg_le_lem _ p).trans z.deg_ne_lem⟩
  · obtain ⟨j, -, z, q⟩ := (Finset.mem_filter.1 m).2
    have := q p
    refine ⟨j + 1, by omega, by rw [pow_succ, ← mul_assoc]; exact z.mvpoly_poly_eq_of_computable_lem none, fun p' => ?_⟩
    have := q p'
    have := Polynomial.natDegree_derivative_le (convex_measure_eq_lem_120 P p')
    rw [← mvpoly_poly_deriv_exists_lem_22]
    omega
  · have z := PolynomialRingsNs1146.sum_prod_mem_of_mvpoly_poly_lem (ζ := ζ) (d := fun _ => T) (L := fun _ => A 2 (F^[1] T)) (p := fun P => P) 𝒬 fun P m =>
      (Finset.mem_filter.1 (sub m)).2.elim fun j h => h.2.1.mono le_rfl (hL j h.1)
    have n := (Finset.card_le_card (sub.trans (Finset.filter_subset _ _))).trans cS
    have e : F^[1] (F^[1] T) ≤ F^[3] T := (abs_le_lem_2188 F 1 1 T).trans_le (o.mono T (by omega))
    rw [Finset.sum_const, Finset.prod_const, smul_eq_mul] at z
    exact z.deriv_coeff_abs_mem_lem ((polynomial_rings_le_lem_80 o (ArtinGaloisNs2270.core_arithmetic_le_lem_90 mvpoly_poly_eq_lem_1986 n (ArtinGaloisNs2270.IsIdealAbsExistsPred u))).trans e) ((polynomial_rings_le_lem_80 o (ArtinGaloisNs2270.tensorPower mvpoly_poly_eq_lem_1986 (ArtinGaloisNs2270.up le_rfl) n)).trans e)

theorem matrix_linear_eq_lem_192 (cmp : IsMatrixLinearEqPred1446) (ref : IsNormLePred34) (ord : IsContNormAbsExistsPred) (matrix_linear_iff_of_submodule_lem_24 : FinrankMeasurableSubmoduleStruct) (combinatorics_graph_eq_zero_of_mvpoly_poly_lem : IsPolySeparableInjExistsPred) (fb : MvpolyPolyIdealStruct148) : IsArtinGaloisEqPred1606 := fun s ζ F R R₁ r o b l u IsNormLePred22 => by
  obtain ⟨𝒮, h1, h2, h3⟩ := lin_indep_exists_lem o b l
  have polynomial_rings_eq_lem_3516 := o.matrix_linear_mem_of_mvpoly_poly_lem_134 b 3
  have mvpoly_poly_eq_lem_1986 : ContainsSpecialLinear R₁ := le_trans (o.matrix_linear_mem_of_mvpoly_poly_lem_134 b 5) u
  have linear_recurrence_eq_zero_of_submodule_matrix_lem_4 : (F^[3] R).factorial ≤ R₁ := ((polynomial_rings_le_lem_80 o (ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 polynomial_rings_eq_lem_3516 (j := 0) le_rfl)).trans_eq (abs_le_lem_2188 F 1 3 R)).trans ((o.mono R (by omega)).trans u)
  refine IsNormLePred22.polynomial_rings_eq_lem_4 (R₁ := F^[83] R₁) Fin.tail (Set.mapsTo_univ _ _) (fun a φ c q => ?_) (o.mono R₁ (by omega))
    (((cont_measurable_norm_eq_lem o (o.matrix_linear_mem_of_mvpoly_poly_lem_134 mvpoly_poly_eq_lem_1986 83) (o.le 83 R₁) le_rfl).trans_eq (abs_le_lem_2188 F 1 83 R₁)).trans (o.mono R₁ (by omega)))
  refine (matrix_linear_prop_of_matrix_lem cmp ref ord combinatorics_graph_eq_zero_of_mvpoly_poly_lem fb o mvpoly_poly_eq_lem_1986 c linear_recurrence_eq_zero_of_submodule_matrix_lem_4 h2 h3 fun Q z x m x' m' => matrix_linear_iff_of_submodule_lem_24 _ ζ F _ o polynomial_rings_eq_lem_3516 r (l.trans (o.le 3 R)) Q z _ _ fun P wittSubspaceDef_942 => ?_).mono
    le_rfl (fun p m => m.2) fun a' ψ _ g Q z => ?_
  · rw [abs_le_lem_2188] at wittSubspaceDef_942
    exact (q P wittSubspaceDef_942).elim (fun h => iff_of_true (h x m) (h x' m')) fun h => iff_of_false (h x m) (h x' m')
  · have e : ∀ p : V (r + 1), (convex_measure_eq_lem_120 (rename (finSuccEquiv r) Q) (Fin.tail p)).eval (p 0) = eval p Q := fun p => by
      rw [mvpoly_poly_deriv_lt_lem_32, eval_rename]
      congr 2
      funext i
      induction i using Fin.cases <;> simp [Fin.tail]
    simpa only [e] using g _ (h1 Q z)

theorem abelianHeightsDef_4 (st : IsArtinGaloisEqPred1606) : IsComplexAnalyticLePred6 := fun s ζ F R r o b l => by
  induction r generalizing R with
  | zero =>
    refine (CoreArithmeticNs1474.mvpoly_poly_eq_lem (φ := id) (Q := IsDiffMatrixExistsPred6 ζ R) ⟨⟨l, l, 0, l, id, ⟨analyticOnNhd_id, fun i => i.elim0⟩, fun i => i.elim0, fun i => i.elim0⟩,
      fun _ _ => Function.injective_of_subsingleton _⟩ (fun Q _ => ?_) (le_trans (by norm_num) b)).mono le_rfl fun p _ => ⟨p, fun i => i.elim0, rfl⟩
    exact (em (eval 0 Q = 0)).imp (fun h x _ => Subsingleton.elim 0 x ▸ h) fun h x _ => Subsingleton.elim 0 x ▸ h
  | succ r ih =>
    have l' : r ≤ R := by omega
    have := st s ζ F R _ r o b l' (o.le _ _) (ih _ (o.matrix_linear_mem_of_mvpoly_poly_lem_134 b 5) (l'.trans (o.le 5 R)))
    rwa [abs_le_lem_2188, abs_le_lem_2188, show 110 + 115 * r + 5 = 115 * (r + 1) by omega] at this
end PureShimuraBounds.PolynomialRingsNs120.MatrixLinearNs1588
