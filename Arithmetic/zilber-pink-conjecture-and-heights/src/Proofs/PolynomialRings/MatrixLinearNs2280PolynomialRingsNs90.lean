import Proofs.MatrixLinear.MatrixLinearNs2280MatrixLinearExists
import Proofs.WittSubspace.KAbs16
import Proofs.PolynomialRings.PolynomialRingsNs1072PolynomialRingsEq

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura.PolynomialRingsNs1568.MatrixLinearNs2280
open Matrix MvPolynomial PureShimura.PolynomialRingsNs1568.K
open W (CombinatoricsGraphNs186 CoreArithmeticNs40 CoreArithmeticNs1166 deriv_eq_zero_lem matrix_eq_lem_36 deriv_dvd_lem)
open PureShimura.PolynomialRingsNs606.PolynomialRingsNs1072 (polynomial_rings_eq_of_mvpoly_poly_lem_856)
variable {D : PolynomialRingsNs280} {M w d d' : ℕ} {S : Set (IsPolynomialRingsEqPred490 D.n ℝ)} {t f g : IsPolynomialRingsEqPred490 D.n ℝ → ℂ} {B B' V : ℝ}

variable (M w d S t f B) in
def PolynomialRingsNs90 : Prop := D.ArtinGaloisNs1316 M (w * d) f ∧ ∀ y ∈ S, CombinatoricsGraphNs186 B (t y ^ d * f y)
theorem PolynomialRingsNs90.mono (h : PolynomialRingsNs90 M w d S t f B) (l : B ≤ B') : PolynomialRingsNs90 M w d S t f B' := ⟨h.1, fun y m => W.MatrixLinearNs852.mono (h.2 y m) l⟩
theorem PolynomialRingsNs90.mvpoly_poly_eq_lem_14 (h : PolynomialRingsNs90 M w d S t f B) : PolynomialRingsNs90 M w d S t (fun y => (-1) ^ 1 * f y) B :=
  ⟨sum_mem_lem_1720 _ h.1, fun y m => by rw [mul_left_comm]; exact W.MatrixLinearNs852.TensorLiouvilleStruct26 (h.2 y m) 1⟩
theorem PolynomialRingsNs90.sum_prod_mem_of_mvpoly_poly_lem {ι : Type} [Fintype ι] {F : ι → IsPolynomialRingsEqPred490 D.n ℝ → ℂ} {a : ι → ℕ} (h : ∀ i, PolynomialRingsNs90 M w (a i) S t (F i) B) :
    PolynomialRingsNs90 M w (∑ i, a i) S t (fun y => ∏ i, F i y) (Fintype.card ι * B) :=
  ⟨by rw [Finset.mul_sum]; exact sum_prod_mem_lem_230 _ fun i _ => (h i).1, fun y m => by
    have := W.MatrixLinearNs852.sum_prod_mem_of_mvpoly_poly_lem Finset.univ _ (fun _ => B) fun i _ => (h i).2 y m
    rwa [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this⟩
theorem PolynomialRingsNs90.pow (h : PolynomialRingsNs90 M w d S t f B) (n : ℕ) : PolynomialRingsNs90 M w (n * d) S t (fun y => f y ^ n) (n * B) :=
  ⟨by rw [mul_left_comm]; exact mvpoly_poly_weighted_homog_eq_lem_16 h.1 n, fun y m => by rw [pow_mul', ← mul_pow]; exact W.MatrixLinearNs852.pow (h.2 y m) n⟩
theorem PolynomialRingsNs90.det {n : ℕ} {F : Fin n → Fin n → IsPolynomialRingsEqPred490 D.n ℝ → ℂ} (h : ∀ i j, PolynomialRingsNs90 M w d S t (F i j) B) :
    PolynomialRingsNs90 M w (n * d) S t (fun y => (of fun i j => F i j y).det) (n * (B + n)) := by
  refine ⟨?_, fun y m => ?_⟩
  · simp only [det_apply', of_apply]
    refine sum_mem_lem_544 _ fun σ _ => sum_mem_lem_1720 _ ?_
    have := sum_prod_mem_lem_230 Finset.univ fun i _ => (h (σ i) i).1
    rwa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_left_comm] at this
  · have := W.MatrixLinearNs852.det (t y ^ d • of fun i j => F i j y) fun i j => (h i j).2 y m
    rwa [det_smul, Fintype.card_fin, ← pow_mul'] at this
variable {β : Fin (deriv_eq_zero_lem D) → IsPolynomialRingsEqPred490 D.n ℂ} {cd : IsPolynomialRingsEqPred490 D.n ℝ → Fin (deriv_eq_zero_lem D) → ℂ}
variable (β f) in
def mvpoly_poly_ideal_eq_zero_lem_10 (y : IsPolynomialRingsEqPred490 D.n ℝ) : Fin (deriv_eq_zero_lem D + 1) → ℂ := Fin.cons (f y) fun i => matrix_eq_lem_36 D (β i) f y
variable (c : MatrixLinearNs1998 D β cd) {r Δ Q Z n : ℕ} {z : IsPolynomialRingsEqPred490 D.n ℝ → Fin r → ℂ} (E : CoreArithmeticNs40 D M w z Δ) (polynomial_rings_eq_lem_2330 : CoreArithmeticNs1166 D M Q S)
  (ht : ∀ y ∈ S, t y ≠ 0 ∧ ∀ i, CombinatoricsGraphNs186 V (t y * z y i)) {Δ' : ℕ} (hΔ : Δ * M ^ D.n ^ 2 * w ^ deriv_eq_zero_lem D ≤ Δ')
  (IsConvexMeasureExistsPred82 : (deriv_eq_zero_lem D + 1) * (Δ' * (deriv_eq_zero_lem D + 1) ^ deriv_eq_zero_lem D * 1) ≤ Z) (hQ : w * Z ≤ Q) (IsPolynomialRingsMemPred8 : Z ≤ V) (en : deriv_eq_zero_lem D ≤ n)
  {I : Fin (deriv_eq_zero_lem D + 1) → Fin r} (hI : deriv_dvd_lem D β (fun x => z x ∘ I) D.y₀ ≠ 0)
include c E polynomial_rings_eq_lem_2330 ht hΔ IsConvexMeasureExistsPred82 hQ IsPolynomialRingsMemPred8 en hI
omit hI in
theorem sum_exists_lem_66 {v : IsPolynomialRingsEqPred490 D.n ℝ → Option (Fin (deriv_eq_zero_lem D + 1)) → ℂ} (integralDef_28 : ∀ o, D.ArtinGaloisNs1316 M (w * 1) (v · o)) (core_arithmetic_eq_lem_15176 : ∀ y ∈ S, ∀ o, CombinatoricsGraphNs186 V (t y * v y o))
    (hI : deriv_dvd_lem D β (fun x i => v x (some i)) D.y₀ ≠ 0) (hw : D.ComplexAnalyticNs154 (deriv_dvd_lem D β fun x i => v x (some i))) : ∃ d ≤ Z,
    ∃ p : Option (Fin (deriv_eq_zero_lem D + 1)) → IsPolynomialRingsEqPred490 D.n ℝ → ℂ, (∀ o, PolynomialRingsNs90 M w d S t (p o) (mvpoly_poly_eq_lem_1986 (n + 2) V)) ∧ (∃ y ∈ D.X, p none y ≠ 0) ∧
      ∀ y ∈ D.X, p none y • mvpoly_poly_ideal_eq_zero_lem_10 (v · none) β y = ∑ i, ((-1) ^ 1 * p (some i) y) • mvpoly_poly_ideal_eq_zero_lem_10 (v · (some i)) β y := by
  classical
  obtain ⟨-, M0, -, polynomial_rings_lt_lem_158, -⟩ := E.pos
  have m0 := CombinatoricsGraphNs1064.P.mvpoly_poly_coeff_le_lem_62 (D := D)
  have matrix_linear_le_lem_2338 := c.matrix_linear_le_lem_2338 E M0 polynomial_rings_lt_lem_158 (wt := 1) (u := v) integralDef_28 polynomial_rings_eq_lem_2330 hQ (B := V) (fun y m => ⟨t y, (ht y m).1, fun o => by
    rw [Pi.one_apply, pow_one]; exact core_arithmetic_eq_lem_15176 y m o⟩) hΔ
  have e1 : (fun o : Option (Fin (deriv_eq_zero_lem D + 1)) => o.elim 1 fun _ => 1) = (1 : Option (Fin (deriv_eq_zero_lem D + 1)) → ℕ) := _root_.funext fun o => by cases o <;> rfl
  obtain ⟨F₀, a1, a2, -, a3⟩ := W.PolynomialRingsNs1122.count_2 matrix_linear_le_lem_2338.deg 1 X fun o => by rw [congrFun e1 o]; exact isWeightedHomogeneous_X ℂ 1 o
  rw [e1] at a2
  rw [aeval_X_left_apply] at a3
  have ex : ∃ δ, δ ≤ Z ∧ ∃ F : MvPolynomial (Option (Fin (deriv_eq_zero_lem D + 1))) ℂ, F ≠ 0 ∧ F.IsHomogeneous δ ∧
      ∀ y ∈ D.X, eval (v y) F = 0 := ⟨_, IsConvexMeasureExistsPred82, F₀, a1, a2, fun y hy => Polynomial.C_eq_zero.1
        ((mul_eq_zero.1 ((W.PolynomialRingsNs1122.poly_eq_of_mvpoly_lem_60 D.X 1 v a2 ⟨y, hy⟩).symm.trans (congrFun a3 ⟨y, hy⟩))).resolve_left (pow_ne_zero _ Polynomial.X_ne_zero))⟩
  obtain ⟨derivDef_74, F, h_le_hyp_13800, polynomial_rings_eq_lem_4406, h_mvpoly_poly_hyp_104⟩ := Nat.find_spec ex
  have mvpolyPolySumDef_62 := fun δ => Nat.find_min ex (m := δ)
  generalize Nat.find ex = δ at derivDef_74 polynomial_rings_eq_lem_4406 mvpolyPolySumDef_62
  obtain ⟨G, matrixLinearDef_936, g1, g2⟩ := mvpoly_poly_deriv_ne_zero_lem_16 (S := S) (x := fun y => t y • v y) (s := n + 2)
    core_arithmetic_eq_lem_15176 h_le_hyp_13800 polynomial_rings_eq_lem_4406 (fun y m => by rw [polynomial_rings_eq_of_mvpoly_poly_lem_856 polynomial_rings_eq_lem_4406, h_mvpoly_poly_hyp_104 y (polynomial_rings_eq_lem_2330.1 m), mul_zero]) ((Nat.cast_le.2 derivDef_74).trans IsPolynomialRingsMemPred8)
    (by rw [Fintype.card_option, Fintype.card_fin]; omega)
  have coreArithmeticDef_2204 := polynomial_rings_eq_lem_2330.2 _ ((Nat.mul_le_mul_left w derivDef_74).trans hQ) _ (witt_subspace_eq_of_mvpoly_poly_lem_6 (wt := 1) (u := v) integralDef_28 g1) fun y m =>
    (mul_eq_zero.1 ((polynomial_rings_eq_of_mvpoly_poly_lem_856 g1 (t y) (v y)).symm.trans (g2 y m).1)).resolve_left (pow_ne_zero _ (ht y m).1)
  have sum_le_lem_864 := fun o => witt_subspace_eq_of_mvpoly_poly_lem_6 (wt := 1) (u := v) integralDef_28 (g1.pderiv (i := o))
  have norm_sum_le_lem_4 := g1.sum_X_mul_pderiv
  have k : ∀ y ∈ D.X, eval (v y) (pderiv none G) • mvpoly_poly_ideal_eq_zero_lem_10 (v · none) β y =
      ∑ i, ((-1) ^ 1 * eval (v y) (pderiv (some i) G)) • mvpoly_poly_ideal_eq_zero_lem_10 (v · (some i)) β y := fun y hy => by
    simp only [pow_one, neg_one_mul, neg_smul, Finset.sum_neg_distrib, eq_neg_iff_add_eq_zero]
    refine (Fintype.sum_option fun o => eval (v y) (pderiv o G) • mvpoly_poly_ideal_eq_zero_lem_10 (v · o) β y).symm.trans
      (_root_.funext fun a => (Finset.sum_apply _ _ _).trans (Fin.cases ?_ (fun a => ?_) a))
    · have := congrArg (eval (v y)) norm_sum_le_lem_4
      rw [map_nsmul, coreArithmeticDef_2204 y hy, smul_zero, map_sum] at this
      exact (Finset.sum_congr rfl fun o _ => by rw [map_mul, eval_X]; exact mul_comm _ _).trans this
    · exact (c.deriv_sum_eq_of_mvpoly_poly_lem_112 (u := v) (fun o => (integralDef_28 o).1.1) G hy a).symm.trans ((c.tendsto_deriv_eq_lem (f := fun x => eval (v x) G) (g := fun _ => 0) coreArithmeticDef_2204 hy a).trans
        (deriv_const (0 : ℂ) (0 : ℂ)))
  refine ⟨δ - 1, tsub_le_self.trans derivDef_74, fun o y => eval (v y) (pderiv o G), fun o => ⟨sum_le_lem_864 o, fun y m => by
    rw [← polynomial_rings_eq_of_mvpoly_poly_lem_856 g1.pderiv]; exact (g2 y m).2 o⟩, by_contra fun z0 => ?_, k⟩
  have d0 : δ ≠ 0 := by
    rintro rfl
    obtain ⟨a, rfl⟩ : ∃ a, G = C a := ⟨_, totalDegree_eq_zero_iff_eq_C.1 ((totalDegree_zero_iff_isHomogeneous _).2 g1)⟩
    exact matrixLinearDef_936 (by rw [(eval_C a).symm.trans (coreArithmeticDef_2204 _ m0), map_zero])
  have matrix_linear_mem_lem_1776 : ∀ y ∈ D.X, eval (v y) (pderiv none G) = 0 := fun y hy => by_contra fun n => z0 ⟨y, hy, n⟩
  refine matrixLinearDef_936 ((smul_eq_zero.1 (norm_sum_le_lem_4.symm.trans (Finset.sum_eq_zero fun o _ => mul_eq_zero_of_right _ (by_contra fun n =>
    mvpolyPolySumDef_62 (δ - 1) (by omega) ⟨tsub_le_self.trans derivDef_74, _, n, g1.pderiv, ?_⟩)))).resolve_left d0)
  obtain _ | i := o
  · exact matrix_linear_mem_lem_1776
  refine (c.schemes_curves_eq_zero_of_diff_on_diff_lem (sum_le_lem_864 _).1.1 hw fun y hy => mul_eq_zero.2 (or_iff_not_imp_right.2 fun n => ?_)).resolve_right fun q => hI (q _ m0)
  have := k y hy
  rw [matrix_linear_mem_lem_1776 y hy, zero_smul] at this
  exact (mul_eq_zero.1 (congrFun (eq_zero_of_vecMul_eq_zero (M := of fun i => mvpoly_poly_ideal_eq_zero_lem_10 (v · (some i)) β y)
    (v := fun i => (-1) ^ 1 * eval (v y) (pderiv (some i) G)) n ((vecMul_eq_sum _ _).trans this.symm)) i)).resolve_left (by simp)

theorem row (hw : D.ComplexAnalyticNs154 (deriv_dvd_lem D β fun x => z x ∘ I)) (j : Fin r) : ∃ d ≤ Z, ∃ p : Option (Fin (deriv_eq_zero_lem D + 1)) → IsPolynomialRingsEqPred490 D.n ℝ → ℂ, (∀ o, PolynomialRingsNs90 M w d S t (p o) (mvpoly_poly_eq_lem_1986 (n + 2) V)) ∧
    (∃ y ∈ D.X, p none y ≠ 0) ∧ ∀ y ∈ D.X, p none y • mvpoly_poly_ideal_eq_zero_lem_10 (z · j) β y = ∑ i, ((-1) ^ 1 * p (some i) y) • mvpoly_poly_ideal_eq_zero_lem_10 (z · (I i)) β y :=
  sum_exists_lem_66 c E polynomial_rings_eq_lem_2330 ht hΔ IsConvexMeasureExistsPred82 hQ IsPolynomialRingsMemPred8 en (v := fun y o => z y (o.elim j I)) (fun o => by rw [mul_one]; exact E.polynomial_rings_iff_lem_218 _) (fun y m _ => (ht y m).2 _) hI hw

theorem matrix_linear_eq_of_matrix_lem_4 (rZ : r ≤ Z) (eZ : deriv_eq_zero_lem D + 1 ≤ Z) (hw : ∀ J, D.ComplexAnalyticNs154 (deriv_dvd_lem D β fun x => z x ∘ J)) : ∃ d ≤ Z * (Z * Z),
    ∃ G : (Fin (deriv_eq_zero_lem D + 1) → Fin r) → IsPolynomialRingsEqPred490 D.n ℝ → ℂ, (∀ J, PolynomialRingsNs90 M w d S t (G J) (V * (V * mvpoly_poly_eq_lem_1986 (n + 2) V + V))) ∧ (∃ y ∈ D.X, G I y ≠ 0) ∧
      ∀ J J', ∀ y ∈ D.X, G J y * deriv_dvd_lem D β (fun x => z x ∘ J') y = G J' y * deriv_dvd_lem D β (fun x => z x ∘ J) y := by
  classical
  choose d derivDef_74 p p1 p2 core_arithmetic_ne_zero_lem_70 using row c E polynomial_rings_eq_lem_2330 ht hΔ IsConvexMeasureExistsPred82 hQ IsPolynomialRingsMemPred8 en hI (hw I)
  have matrix_linear_eq_zero_lem_172 : 0 ≤ V := Z.cast_nonneg.trans IsPolynomialRingsMemPred8
  have matrix_linear_eq_lem_4104 : 0 ≤ mvpoly_poly_eq_lem_1986 (n + 2) V := by unfold mvpoly_poly_eq_lem_1986; positivity
  have coreArithmeticDef_2818 : ((deriv_eq_zero_lem D + 1 : ℕ) : ℝ) ≤ V := (Nat.cast_le.2 eZ).trans IsPolynomialRingsMemPred8
  obtain ⟨A, a1, a2⟩ : ∃ A : Fin r → Fin (deriv_eq_zero_lem D + 1) → IsPolynomialRingsEqPred490 D.n ℝ → ℂ, (∀ j i, PolynomialRingsNs90 M w (∑ j, d j) S t (A j i) (V * mvpoly_poly_eq_lem_1986 (n + 2) V)) ∧
      ∀ y ∈ D.X, ∀ j, (∏ j, p j none y) • mvpoly_poly_ideal_eq_zero_lem_10 (z · j) β y = ∑ i, A j i y • mvpoly_poly_ideal_eq_zero_lem_10 (z · (I i)) β y := by
    refine ⟨fun j i y => ∏ l, (if l = j then fun y => (-1) ^ 1 * p l (some i) y else p l none) y, fun j i => (PolynomialRingsNs90.sum_prod_mem_of_mvpoly_poly_lem fun l => by
      split_ifs; exacts [(p1 l _).mvpoly_poly_eq_lem_14, p1 l _]).mono (mul_le_mul_of_nonneg_right (by
        rw [Fintype.card_fin]; exact (Nat.cast_le.2 rZ).trans IsPolynomialRingsMemPred8) matrix_linear_eq_lem_4104), fun y hy j => ?_⟩
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ j), mul_smul, core_arithmetic_ne_zero_lem_70 j y hy, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    beta_reduce
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ j), if_pos rfl, smul_smul]
    exact congrArg (fun u => (u * _) • _) (Finset.prod_congr rfl fun l h => by rw [if_neg (Finset.ne_of_mem_erase h)])
  have coreArithmeticDef_1832 := fun J : Fin (deriv_eq_zero_lem D + 1) → Fin r => PolynomialRingsNs90.det fun a i => a1 (J a) i
  have k : ∀ J : Fin (deriv_eq_zero_lem D + 1) → Fin r, ∀ y ∈ D.X, (∏ j, p j none y) ^ (deriv_eq_zero_lem D + 1) * deriv_dvd_lem D β (fun x => z x ∘ J) y =
      (of fun a i => A (J a) i y).det * deriv_dvd_lem D β (fun x => z x ∘ I) y := fun J y hy => by
    have : (∏ j, p j none y) • (of fun a => mvpoly_poly_ideal_eq_zero_lem_10 (z · (J a)) β y) = (of fun a i => A (J a) i y) * of fun i => mvpoly_poly_ideal_eq_zero_lem_10 (z · (I i)) β y :=
      Matrix.ext fun a b => (congrFun (a2 y hy (J a)) b).trans (Finset.sum_apply _ _ _)
    have := congrArg det this
    rwa [det_smul, det_mul, Fintype.card_fin] at this
  refine ⟨_, Nat.mul_le_mul eZ ((Finset.sum_le_card_nsmul _ _ Z fun j _ => derivDef_74 j).trans (by
    rw [Finset.card_univ, Fintype.card_fin]; exact Nat.mul_le_mul_right Z rZ)), _, fun J => (coreArithmeticDef_1832 J).mono (by gcongr), ?_,
      fun J J' y hy => sub_eq_zero.1 ((c.schemes_curves_eq_zero_of_diff_on_diff_lem (f := fun y => (of fun a i => A (J a) i y).det * deriv_dvd_lem D β (fun x => z x ∘ J') y -
        (of fun a i => A (J' a) i y).det * deriv_dvd_lem D β (fun x => z x ∘ J) y) ((submoduleMatrixDef D).sub_mem ((submoduleMatrixDef D).mul_mem (coreArithmeticDef_1832 J).1.1.1 (hw J'))
          ((submoduleMatrixDef D).mul_mem (coreArithmeticDef_1832 J').1.1.1 (hw J))) (hw I) fun y hy => by
            linear_combination deriv_dvd_lem D β (fun x => z x ∘ J) y * k J' y hy - deriv_dvd_lem D β (fun x => z x ∘ J') y * k J y hy).resolve_right
              (fun q => hI (q _ CombinatoricsGraphNs1064.P.mvpoly_poly_coeff_le_lem_62)) y hy)⟩
  obtain ⟨y, hy, v⟩ := c.polynomial_rings_eq_of_inj_prod_lem (fun o : Option (Fin r) => o.elim (deriv_dvd_lem D β fun x => z x ∘ I) fun j => p j none) fun o => by
    cases o; exacts [hw I, (p1 _ _).1.1.1]
  exact ⟨y, hy, left_ne_zero_of_mul ((k I y hy).symm.trans_ne (mul_ne_zero (pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun j _ q =>
    let ⟨x, hx, n⟩ := p2 j; n (v (some j) q x hx))) fun q => hI (v none q _ CombinatoricsGraphNs1064.P.mvpoly_poly_coeff_le_lem_62)))⟩

end PureShimura.PolynomialRingsNs1568.MatrixLinearNs2280
