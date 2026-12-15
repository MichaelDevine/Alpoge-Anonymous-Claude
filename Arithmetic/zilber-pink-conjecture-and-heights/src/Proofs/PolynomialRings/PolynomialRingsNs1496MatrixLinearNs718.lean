import Proofs.PolynomialRings.ZAbsSumEq
import Proofs.PolynomialRings.MatrixLinearNs2644NormIff
import Proofs.PolynomialRings.PolynomialRingsNs768PolynomialRingsEq
import Proofs.MatrixLinear.PMono
import Proofs.ArtinGalois.ArtinGaloisNs2210WittSubspaceNs114

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.Z.PolynomialRingsNs1496
open MvPolynomial PureShimura.Z PureShimuraBounds.PolynomialRingsNs768 MatrixLinearNs2372.CurveReduction.PolynomialRingsNs220
open CoreArithmeticNs1418 (E core_arithmetic_le_lem_4468 abs_le_lem_1444)
open MatrixLinearNs2372.CurveReduction (MatrixLinearNs1270 mvpolyPolyDef_146 PolynomialRingsNs244 BinaryPolynomial MatrixLinearNs1854 Indep)
open MatrixLinearNs2372.F (AlgebraicNumbers)
variable {σ ι τ : Type} {T : σ → ℂ} {a z : ℂ} {R Y : ℕ}

def MatrixLinearNs718 (T : σ → ℂ) (a : ℂ) (Y : ℕ) : Prop := ∃ c : ℂ, c ≠ 0 ∧ CoreArithmeticNs3798 T c Y ∧ CoreArithmeticNs3798 T (c * a) Y
theorem matrix_linear_exists_lem (hY : CoreArithmeticNs1418.ContainsSpecialLinear Y) {q : Polynomial (MvPolynomial σ ℤ)} (d : q.natDegree ≤ Y) (h : ∀ k, MatrixLinearNs1270 (q.coeff k) Y (2 ^ Y))
    (e : q.eval₂ (mvpolyPolyDef_146 T) a = 0) (n : q.map (mvpolyPolyDef_146 T) ≠ 0) : MatrixLinearNs718 T a (E 1 Y) := by
  induction c : q.support.card using Nat.strong_induction_on generalizing q with | _ m ih =>
  by_cases l : mvpolyPolyDef_146 T q.leadingCoeff = 0
  · have u : q.eraseLead.map (mvpolyPolyDef_146 T) = q.map (mvpolyPolyDef_146 T) := Polynomial.ext fun k => by
      rw [Polynomial.coeff_map, Polynomial.coeff_map, Polynomial.eraseLead_coeff]
      split_ifs with o
      exacts [(map_zero _).trans (o ▸ l.symm), rfl]
    refine ih _ (c ▸ Polynomial.eraseLead_support_card_lt fun o => n (by simp [o]))
      (Polynomial.eraseLead_natDegree_le_aux.trans d) (fun k => ?_) (by rw [← Polynomial.eval_map, u, Polynomial.eval_map, e]) (u ▸ n) rfl
    rw [Polynomial.eraseLead_coeff]
    split_ifs
    exacts [mvpoly_poly_le_lem_228, h k]
  · exact ⟨_, l, (poly_nat_deg_eq_lem_34 hY (h _)).up 1, lead hY d h e⟩
theorem MatrixLinearNs718.mono {Y' : ℕ} (h : MatrixLinearNs718 T a Y) (l : Y ≤ Y') : MatrixLinearNs718 T a Y' := h.imp fun _ h => ⟨h.1, h.2.1.mono l, h.2.2.mono l⟩
theorem polynomial_rings_eq_lem_4210 (hY : CoreArithmeticNs1418.ContainsSpecialLinear Y) (h : PolynomialRingsNs410 Y a) : MatrixLinearNs718 T a (E 1 Y) := by
  obtain ⟨P, P0, d, h, e⟩ := h
  have u : (mvpolyPolyDef_146 T).comp C = algebraMap ℤ ℂ := RingHom.ext_int _ _
  refine matrix_linear_exists_lem hY (q := P.map C) (Polynomial.natDegree_map_le.trans d) (fun k => ?_) (by rw [Polynomial.eval₂_map, u]; exact e) ?_
  · rw [Polynomial.coeff_map]
    exact abs_lt_of_mvpoly_poly_lem (Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le (h k)))
  · rwa [Polynomial.map_map, u, Polynomial.map_ne_zero_iff (algebraMap ℤ ℂ).injective_int]
theorem polynomial_rings_le_of_nat_deg_lem (t : ℂ) (Q : MvPolynomial (Option σ) ℤ) :
    ((optionEquivLeft ℤ σ Q).map (mvpolyPolyDef_146 T)).eval t = aeval (fun o : Option σ => o.elim t T) Q := by
  rw [Polynomial.eval_map, (MatrixLinearNs2644.opt _ _ Q).1]
  simp [mvpolyPolyDef_146]
theorem poly_deriv_ne_zero_lem (core_arithmetic_ne_zero_lem_70 : MatrixLinearNs1854) (n : ℕ) {Q : MvPolynomial (Option σ) ℤ} {B : ℝ} (h : MatrixLinearNs1270 Q Y B) (b : 0 ≤ B)
    (d : ((optionEquivLeft ℤ σ Q).map (mvpolyPolyDef_146 T)).natDegree ≤ n) (u : (optionEquivLeft ℤ σ Q).map (mvpolyPolyDef_146 T) ≠ 0)
    (e : aeval (fun o : Option σ => o.elim z T) Q = 0) : ∃ Q : MvPolynomial (Option σ) ℤ, MatrixLinearNs1270 Q Y (2 ^ (n * Y) * B) ∧
      aeval (fun o : Option σ => o.elim z T) Q = 0 ∧ aeval (fun o : Option σ => o.elim z T) (pderiv none Q) ≠ 0 := by
  induction n generalizing Q B with
  | zero => exact absurd d (Polynomial.natDegree_pos_iff_degree_pos.2 (Polynomial.degree_pos_of_root u ((polynomial_rings_le_of_nat_deg_lem z Q).trans e))).not_ge
  | succ n ih =>
    have l := Polynomial.natDegree_pos_iff_degree_pos.2 (Polynomial.degree_pos_of_root u ((polynomial_rings_le_of_nat_deg_lem z Q).trans e))
    by_cases o : aeval (fun o : Option σ => o.elim z T) (pderiv none Q) = 0
    · have v : (optionEquivLeft ℤ σ (pderiv none Q)).map (mvpolyPolyDef_146 T) = ((optionEquivLeft ℤ σ Q).map (mvpolyPolyDef_146 T)).derivative := by
        rw [Polynomial.derivative_map, (MatrixLinearNs2644.opt (mvpolyPolyDef_146 T) z Q).2]
      rw [add_one_mul, pow_add, mul_assoc]
      exact ih ((core_arithmetic_ne_zero_lem_70 _ Q Y B none).1 h) (by positivity) (v ▸ Nat.le_of_lt_succ ((Polynomial.natDegree_derivative_lt l.ne').trans_le d))
        (v ▸ mt Polynomial.natDegree_eq_zero_of_derivative_eq_zero l.ne') o
    · exact ⟨Q, h.mono le_rfl (le_mul_of_one_le_left b (polynomial_rings_le_lem_1470 _)), e, o⟩
variable [Fintype σ] [Fintype ι] [Fintype τ]
theorem den (hY : CoreArithmeticNs1418.ContainsSpecialLinear Y) (c : Fintype.card τ ≤ Y) {u : τ → ℂ} (h : ∀ i, MatrixLinearNs718 T (u i) Y) :
    ∃ Δ : ℂ, Δ ≠ 0 ∧ ∀ o : Option τ, CoreArithmeticNs3798 T (o.elim Δ fun i => Δ * u i) (E 2 Y) := by
  classical
  choose f linear_recurrence_eq_lem_96 f1 f2 using h
  have p (s : Finset τ) : CoreArithmeticNs3798 T (∏ i ∈ s, f i) (E 1 Y) := by
    simpa using (poly_nat_deg_eq_lem_34 (T := f) hY (polynomial_rings_eq_lem_1320 (card_prod_mem_lem_46 s fun i _ => mvpoly_poly_eq_lem_2430 i) ((mul_one _).trans_le (s.card_le_univ.trans c)))).mvpoly_poly_eq_lem_4 hY c f1
  refine ⟨∏ i, f i, Finset.prod_ne_zero_iff.2 fun i _ => linear_recurrence_eq_lem_96 i, fun o => ?_⟩
  rcases o with _ | i
  · exact (p _).up 1
  · rw [Option.elim_some, ← Finset.prod_erase_mul _ _ (Finset.mem_univ i), mul_assoc]
    exact (p _).mul (hY.E 1) ((f2 i).up 1)
theorem matrix_linear_exists_of_poly_lem (g : CoreArithmeticNs1418.ContainsSpecialLinear R) (c : Fintype.card ι ≤ R) {x : ι → ℂ} (hx : ∀ i, MatrixLinearNs718 T (x i) (E 2 R)) {P : MvPolynomial (ι ⊕ Unit) ℂ}
    (p : PureShimuraBounds.PolynomialRingsNs8 R P) (e : eval (Sum.elim x fun _ => z) P = 0) {t : ℂ} (n : eval (Sum.elim x fun _ => t) P ≠ 0) : MatrixLinearNs718 T z (E 5 R) := by
  classical
  have s : P.support.card ≤ (R + 1) ^ (R + 1) := (K.ArtinGaloisNs2210.coreArithmeticDef_100 p.1).trans (Nat.pow_le_pow_right (by omega) (by simpa))
  have c' : Fintype.card (Option (ι ⊕ P.support)) ≤ E 1 R :=
    le_trans (b := R + (R + 1) ^ (R + 1) + 1) (by simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_coe]; omega) (abelian_heights_eq_lem_14 g)
  obtain ⟨Δ, h_ne_zero_hyp_52, h⟩ := den (T := T) (g.E 2) (((Fintype.card_option.ge.trans' (Nat.le_succ _)).trans c').trans (core_arithmetic_le_lem_4468 1 _))
    (u := Sum.elim x fun m : P.support => P.coeff m) (Sum.forall.2 ⟨hx, fun m => (polynomial_rings_eq_lem_4210 g (p.2 m)).mono (core_arithmetic_le_lem_4468 1 _)⟩)
  have d (m : P.support) : ∑ j, m.1 (.inl j) + m.1 (.inr ()) ≤ R := by
    have := (le_totalDegree m.2).trans p.1
    rwa [Finsupp.sum_fintype _ _ fun _ => rfl, Fintype.sum_sum_type, Fintype.sum_unique (ι := Unit)] at this
  let q : Polynomial (MvPolynomial (Option (ι ⊕ P.support)) ℤ) := ∑ m : P.support, Polynomial.monomial (m.1 (.inr ()))
    (X (some (.inr m)) * X none ^ (R - ∑ j, m.1 (.inl j)) * ∏ j, X (some (.inl j)) ^ m.1 (.inl j))
  have v (t : ℂ) : q.eval₂ (mvpolyPolyDef_146 fun o => o.elim Δ fun i => Δ * Sum.elim x (fun m : P.support => P.coeff m) i) t =
      Δ ^ (R + 1) * eval (Sum.elim x fun _ => t) P := by
    rw [Polynomial.eval₂_finsetSum, eval_eq', ← Finset.sum_coe_sort P.support, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le ((Nat.le_add_right _ _).trans (d m))
    rw [Polynomial.eval₂_monomial, Nat.sub_eq_of_eq_add' hr, show Δ ^ (R + 1) = _ from congrArg (fun n => Δ ^ (n + 1)) hr]
    simp only [mvpolyPolyDef_146, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, map_pow, map_prod, aeval_X, Option.elim_some, Option.elim_none,
      Sum.elim_inl, Sum.elim_inr, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Fintype.prod_sum_type,
      Fintype.sum_unique]
    ring
  obtain ⟨b, matrix_linear_eq_lem_4104, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := matrix_linear_exists_lem (g.E 1) (q := q) (Polynomial.natDegree_sum_le_of_forall_le _ _ fun m _ =>
    (Polynomial.natDegree_monomial_le _).trans (((Nat.le_add_left _ _).trans (d m)).trans (core_arithmetic_le_lem_4468 1 R))) (fun k => by
      rw [Polynomial.finsetSum_coeff]
      refine polynomial_rings_eq_lem_1320 (mvpoly_poly_card_le_lem_42 (X := (R + 1) ^ (R + 1)) (Y := 1 + R + R * R) (fun m _ => ?_)
        ((Fintype.card_coe _).trans_le (s.trans Nat.lt_two_pow_self.le))) (abelian_heights_eq_lem_14 g)
      rw [Polynomial.coeff_monomial]
      split_ifs
      · exact polynomial_rings_eq_lem_1784 (polynomial_rings_eq_lem_1784 (mvpoly_poly_eq_lem_2430 _) (polynomial_rings_eq_lem_1320 (mvpoly_poly_eq_lem_1596 (mvpoly_poly_eq_lem_2430 _) _) (by omega))) (polynomial_rings_eq_lem_1320 (card_prod_mem_lem_46 (Y := R) _ fun j _ =>
          polynomial_rings_eq_lem_1320 (mvpoly_poly_eq_lem_1596 (mvpoly_poly_eq_lem_2430 _) _) ((mul_one _).trans_le ((Finset.single_le_sum (f := fun j => m.1 (.inl j))
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans ((Nat.le_add_right _ _).trans (d m))))) (Nat.mul_le_mul_right _ c))
      · exact mvpoly_poly_le_lem_228) ((v z).trans (by rw [e, mul_zero])) fun o => mul_ne_zero (pow_ne_zero _ h_ne_zero_hyp_52) n (by
        rw [← v, ← Polynomial.eval_map, o, Polynomial.eval_zero])
  exact ⟨b, matrix_linear_eq_lem_4104, (mvpoly_poly_eq_lem_1986.up 2).mvpoly_poly_eq_lem_4 (g.E 4) (c'.trans (core_arithmetic_le_lem_4468 3 _)) h, (polynomial_rings_eq_lem_4406.up 2).mvpoly_poly_eq_lem_4 (g.E 4) (c'.trans (core_arithmetic_le_lem_4468 3 _)) h⟩
theorem convex_measure_eq_of_zmod_lem_38 (p1 : PolynomialRingsNs244) (p2 : BinaryPolynomial) (g : CoreArithmeticNs1418.ContainsSpecialLinear R) {s : ℕ} (c : s ≤ R) {w : Fin s → ℂ} (h : PolynomialRingsNs1582 R w z) : MatrixLinearNs718 w z (E 2 R) := by
  obtain ⟨Q, a, b, d⟩ := h
  obtain ⟨a1, a2⟩ := p1 _ Q _ _ a
  refine matrix_linear_exists_lem (g.E 1) (q := optionEquivLeft ℤ _ Q) (((natDegree_optionEquivLeft _ _).trans_le (degreeOf_le_totalDegree _ _)).trans
    (a1.trans (core_arithmetic_le_lem_4468 1 R))) (fun k => (p2 _ _ R (2 ^ R) ((totalDegree_coeff_optionEquivLeft_le _ _ Q _).trans a1) fun μ => by
      rw [optionEquivLeft_coeff_coeff]; exact a2 _).mono (core_arithmetic_le_lem_4468 1 R) ?_) (by rw [← Polynomial.eval_map, polynomial_rings_le_of_nat_deg_lem, b]) fun o => d ?_
  · rw [Fintype.card_fin]
    exact_mod_cast (abelian_heights_eq_lem_14 g (a := (R + 1) ^ s * 2 ^ R)).trans Nat.lt_two_pow_self.le
  · rw [← polynomial_rings_le_of_nat_deg_lem, ← (MatrixLinearNs2644.opt (mvpolyPolyDef_146 w) z Q).2, ← Polynomial.derivative_map, o, Polynomial.derivative_zero, Polynomial.eval_zero]
theorem schemes_curves_eq_lem_3746 (core_arithmetic_ne_zero_lem_70 : MatrixLinearNs1854) (g : CoreArithmeticNs1418.ContainsSpecialLinear Y) {s : ℕ} {w : Fin s → ℂ} (i : AlgebraicIndependent ℚ w) (h : MatrixLinearNs718 w z Y) : PolynomialRingsNs1582 (E 4 Y) w z := by
  obtain ⟨b, matrix_linear_eq_lem_4104, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := h
  obtain ⟨F, artinGaloisDef_144, PolynomialRingsNs1186, MatrixLinearNs1124⟩ := discr_finrank_dvd_lem g {b} (by have := coreArithmeticDef_306 g; simp only [Finset.card_singleton]; omega) (by simpa)
  obtain ⟨p, ⟨m, d, k⟩, e⟩ : CoreArithmeticNs3798 w _ (E 3 Y) := (MatrixLinearNs1124 b (Finset.mem_singleton_self b)).mul (g.E 2) (polynomial_rings_eq_lem_4406.up 2)
  rw [← mul_assoc, div_mul_cancel₀ _ matrix_linear_eq_lem_4104] at e
  replace PolynomialRingsNs1186 : MatrixLinearNs1270 F (E 3 Y) (2 ^ E 3 Y) := polynomial_rings_eq_lem_1320 PolynomialRingsNs1186 (core_arithmetic_le_lem_4468 2 _)
  have g' := g.E 3
  change PolynomialRingsNs1582 (E 1 (E 3 Y)) w z
  generalize E 3 Y = Z at d k PolynomialRingsNs1186 g' ⊢
  have linear_recurrence_eq_lem_96 : mvpolyPolyDef_146 w F ≠ 0 := fun o => artinGaloisDef_144 (algebraicIndependent_iff.1 (i.restrictScalars (algebraMap ℤ ℚ).injective_int) F o)
  let Q : MvPolynomial (Option (Fin s)) ℤ := ∑ j ∈ Finset.range (p.natDegree + 1), rename some (p.coeff j) * (rename some F * X none) ^ j
  have v : (optionEquivLeft ℤ _ Q).map (mvpolyPolyDef_146 w) = (p.map (mvpolyPolyDef_146 w)).comp (Polynomial.C (mvpolyPolyDef_146 w F) * Polynomial.X) := Polynomial.funext fun t => by
    rw [polynomial_rings_le_of_nat_deg_lem, Polynomial.eval_comp, Polynomial.eval_map, Polynomial.eval₂_eq_sum_range, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X]
    simp [Q, mvpolyPolyDef_146, aeval_rename, Function.comp_def]
  obtain ⟨Q', h⟩ := poly_deriv_ne_zero_lem (T := w) (z := z) core_arithmetic_ne_zero_lem_70 Z (Q := Q) (mvpoly_poly_card_le_lem_42 (X := Z) (Y := Z + Z * (Z + 1)) (fun j hj => polynomial_rings_eq_lem_1784 (coeff_tot_deg_eq_of_mvpoly_poly_lem_12 _ (k j))
    (polynomial_rings_eq_lem_1320 (mvpoly_poly_eq_lem_1596 (polynomial_rings_eq_lem_1784 (coeff_tot_deg_eq_of_mvpoly_poly_lem_12 _ PolynomialRingsNs1186) (mvpoly_poly_eq_lem_2430 _)) j) (Nat.mul_le_mul_right _ ((Finset.mem_range_succ_iff.1 hj).trans d))))
    ((Finset.card_range _).trans_le (d.trans_lt Nat.lt_two_pow_self))) (by positivity)
    (by rw [v, Polynomial.natDegree_comp, Polynomial.natDegree_C_mul_X _ linear_recurrence_eq_lem_96, mul_one]; exact Polynomial.natDegree_map_le.trans d)
    (by rw [v, Ne, Polynomial.comp_C_mul_X_eq_zero_iff (mem_nonZeroDivisors_of_ne_zero linear_recurrence_eq_lem_96)]; exact (m.map _).ne_zero)
    (by rw [← polynomial_rings_le_of_nat_deg_lem, v, Polynomial.eval_comp, Polynomial.eval_map, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, e])
  exact ⟨Q', h.1.mono (abelian_heights_eq_lem_14 g') ((pow_add _ _ _).ge.trans (polynomial_rings_le_lem_14 (abelian_heights_eq_lem_14 g'))), h.2⟩
theorem polynomial_rings_eq_lem_6484 (p1 : PolynomialRingsNs244) (p2 : BinaryPolynomial) (core_arithmetic_ne_zero_lem_70 : MatrixLinearNs1854) : IsMatrixLinearEqPred658 fun η I R => ∀ z : ℂ, ArtinGaloisNs2632 ℂ R η z → PolynomialRingsNs1582 (A 3 R) (η ∘ I) z := fun s κ _ η I R g n h z r => by
  obtain ⟨P, p, e, t, u⟩ := r ()
  have v (t : ℂ) : eval (Sum.elim (fun i : κ × Unit => η i.1) fun _ : Unit => t) P = ev (η, t) P :=
    congrArg (eval · P) (funext fun i => by cases i <;> rfl)
  have c : s ≤ R := (Fintype.card_fin s).ge.trans ((Fintype.card_le_of_injective _ h.1.injective.of_comp).trans n)
  exact (schemes_curves_eq_lem_3746 core_arithmetic_ne_zero_lem_70 (CoreArithmeticNs1418.ContainsSpecialLinear.E g 5) h.1 (matrix_linear_exists_of_poly_lem g (by simpa) (fun i : κ × Unit => convex_measure_eq_of_zmod_lem_38 p1 p2 g c (h.2 i.1)) p ((v z).trans e)
    ((v t).trans_ne u))).mono ((abs_le_lem_1444 4 5 R).trans_le (matrix_linear_eq_lem_13958 9 R g (abelian_heights_eq_lem_14 g)))
theorem core_arithmetic_eq_lem_18510 (p1 : PolynomialRingsNs244) (p2 : BinaryPolynomial) (core_arithmetic_ne_zero_lem_70 : MatrixLinearNs1854) : IsComplexAnalyticEqPred54 := fun s κ _ η I R g n h z r =>
  (polynomial_rings_eq_lem_6484 p1 p2 core_arithmetic_ne_zero_lem_70 s κ η I R g n h z r).mono (core_arithmetic_le_lem_4240 (by omega) R)

omit [Fintype ι] in
theorem lift {P : MvPolynomial ι ℂ} (h : PureShimuraBounds.PolynomialRingsNs8 R P) : ∃ P' : MvPolynomial ι AlgebraicNumbers, ∀ x, aeval x P' = eval x P := by
  obtain ⟨P, rfl⟩ : P ∈ (MvPolynomial.map (algebraMap AlgebraicNumbers ℂ)).range := mem_range_map_iff_coeffs_subset.2 fun c hc => by
    obtain ⟨m, -, rfl⟩ := mem_coeffs_iff.1 hc
    obtain ⟨p, p0, -, -, e⟩ := h.2 m
    exact ⟨⟨_, mem_algebraicClosure_iff.2 ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).1 ⟨p, p0, e⟩)⟩, rfl⟩
  exact ⟨P, fun x => (aeval_map_algebraMap ℂ x P).symm⟩
theorem polynomial_rings_eq_lem_2904 {α : Type} [MatrixLinearNs44 ℂ α] (g : ContainsSpecialLinear R) (n : diff_deriv_eq_lem ℂ α ≤ R) (k : ℕ) {f f' : α → ℂ} (h : MatrixLinearNs2040 ℂ (A k R) f) (h' : MatrixLinearNs2040 ℂ (A k R) f') :
    (MatrixLinearNs2040 ℂ (A (k + 1) R) fun a => f a + f' a) ∧ MatrixLinearNs2040 ℂ (A (k + 1) R) fun a => f a * f' a := by
  have l := Z.matrix_linear_le_lem_576 k R
  rw [core_arithmetic_eq_lem_4466]
  simpa using (K.P.matrix_linear_eq_of_mvpoly_poly_lem_274 ℂ α α _ (polynomial_rings_le_lem_736 g l) (n.trans l) (n.trans l)).2.2.2.2.2.1 Bool Finset.univ (cond · f f')
    (K.P.IsCoreArithmeticEqPred2 (polynomial_rings_le_lem_736 g l) (k := 2)) fun i _ => by cases i; exacts [h', h]
theorem core_arithmetic_eq_lem_18274 (p1 : PolynomialRingsNs244) (p2 : BinaryPolynomial) (core_arithmetic_ne_zero_lem_70 : MatrixLinearNs1854) (sp : IsCoreArithmeticExistsPred242) : IsPolynomialRingsIffPred30 := fun s κ _ η I R g n h x hx ind P Q p q => by
  obtain ⟨P', e⟩ := lift p
  obtain ⟨Q', e'⟩ := lift q
  have v (y : κ → ℂ) : aeval y (rename Prod.fst (P' - Q')) = ev y P - ev y Q := by rw [aeval_rename, map_sub, e, e']; rfl
  refine ⟨fun a => by_contra fun b => ?_, fun a => sub_eq_zero.1 ((v x).symm.trans (mvpoly_poly_eq_zero_lem_256.1 hx _ ((v η).trans (sub_eq_zero.2 a))))⟩
  have l : R < A 1 R := lt_ack_right 6 R
  have g' := polynomial_rings_le_lem_736 g l.le
  have n0 : diff_deriv_eq_lem ℂ (κ → ℂ) ≤ R := (show Fintype.card (κ × Unit) = _ by simp).trans_le n
  have n1 : diff_deriv_eq_lem ℂ ((κ → ℂ) × ℂ) ≤ A 1 R := (Fintype.card_sum (α := κ × Unit) (β := Unit)).trans_le (n0.trans_lt l)
  obtain ⟨-, f1, f2, -⟩ := K.P.matrix_linear_eq_of_mvpoly_poly_lem_274 ℂ (κ → ℂ) ℂ _ g' (n0.trans l.le) (K.P.IsCoreArithmeticEqPred2 g' (k := 1))
  have linear_recurrence_eq_lem_228 (P) (p : PureShimuraBounds.PolynomialRingsNs8 R P) : MatrixLinearNs2040 ℂ (A 1 (A 1 R)) fun a : (κ → ℂ) × ℂ => ev a.1 P :=
    (K.P.matrix_linear_eq_of_mvpoly_poly_lem_274 ℂ _ _ _ g' n1 (n0.trans l.le)).2.2.2.2.1 ℂ _ (ev · P) f1 fun _ => ⟨P, mvpoly_poly_inj_le_lem p l.le, fun _ => rfl⟩
  have linear_recurrence_eq_lem_836 : MatrixLinearNs2040 ℂ (A 1 R) fun _ : (κ → ℂ) × ℂ => (-1 : ℂ) := K.P.IsAbelianHeightsLePred24 fun _ => K.P.poly_coeff_eq_zero_lem_24 (z := (-1 : ℂ)) g' 1 (by omega) (by norm_num)
  obtain ⟨G, CoreArithmeticNs3954, G2⟩ := (polynomial_rings_eq_lem_2904 g' n1 3 (polynomial_rings_eq_lem_2904 g' n1 2 (polynomial_rings_eq_lem_2904 g' n1 1 (K.P.mono f2 (Z.matrix_linear_le_lem_576 1 _)) (linear_recurrence_eq_lem_228 P p)).2 (K.P.mono linear_recurrence_eq_lem_836 (Z.matrix_linear_le_lem_576 2 _))).1
    (K.P.mono (polynomial_rings_eq_lem_2904 g' n1 1 (polynomial_rings_eq_lem_2904 g' n1 0 linear_recurrence_eq_lem_836 f2).2 (linear_recurrence_eq_lem_228 Q q)).2 (core_arithmetic_le_lem_4240 (by omega) _))).1 ()
  have ArtinGaloisNs2546 (t : ℂ) : ev (η, t) G = t * (ev η P - ev η Q) - 1 := (G2 _).symm.trans (by
    change t * ev η P + -1 + -1 * t * ev η Q = _
    ring)
  have i := inv_mul_cancel₀ (sub_ne_zero.2 b : ev η P - ev η Q ≠ 0)
  have core_arithmetic_le_lem_6338 := Z.matrix_linear_le_lem_576 5 R
  have h_dvd_hyp_108 := l.trans_le (core_arithmetic_le_lem_4240 (show 1 ≤ 8 by omega) R)
  obtain ⟨y, hy, rfl⟩ := sp s (Option κ) (·.elim (ev η P - ev η Q)⁻¹ η) (some ∘ I) (A 8 R) (polynomial_rings_le_lem_736 g h_dvd_hyp_108.le)
    (Fintype.card_option.trans_le (n.trans_lt h_dvd_hyp_108)) ⟨h.1, Option.forall.2 ⟨mono_eq_lem_66 3 5 R ▸ polynomial_rings_eq_lem_6484 p1 p2 core_arithmetic_ne_zero_lem_70 s κ η I _ (polynomial_rings_le_lem_736 g core_arithmetic_le_lem_6338) (n.trans core_arithmetic_le_lem_6338)
      (h.mono core_arithmetic_le_lem_6338) _ fun _ => ⟨G, mono_eq_lem_66 4 1 R ▸ CoreArithmeticNs3954, (ArtinGaloisNs2546 _).trans (sub_eq_zero.2 i), 0, (ArtinGaloisNs2546 0).trans_ne (by simp)⟩,
      fun j => (h.2 j).mono h_dvd_hyp_108.le⟩⟩ κ some I rfl x hx (core_arithmetic_eq_lem_4466 8 R ▸ ind)
  have := mvpoly_poly_eq_zero_lem_256.1 hy (X none * rename some (rename Prod.fst (P' - Q')) - 1) (by
    rw [map_sub, map_mul, aeval_X, aeval_rename, v, map_one]; exact sub_eq_zero.2 i)
  rw [map_sub, map_mul, aeval_rename, v, sub_eq_zero.2 (show ev (y ∘ some) P = ev (y ∘ some) Q from a)] at this
  simp at this

end PureShimuraBounds.Z.PolynomialRingsNs1496
