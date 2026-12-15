import Proofs.MatrixLinear.MatrixLinearNs1676MatrixLinearProducts
import Proofs.MatrixLinear.MatrixLinearNs126SumMem
import Proofs.MatrixLinear.LMatrixMatrix250
import Proofs.CoreArithmetic.LDerivEqCont
import Proofs.MatrixLinear.LMatrixLinearMemPart3
import Proofs.MatrixLinear.PContEq186
import Proofs.LinearRecurrence.PolynomialRingsNs1734LinearRecurrenceEq

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs126
open Matrix Complex PureShimura.L
open NormedSpace (exp)
open W (CoreArithmeticNs4008 artin_galois_iff_lem_86)
open CoreArithmeticNs3740 (IsPolynomialRingsIffPred derivDef_10 euclid_norm_eq_lem_8)
open CombinatoricsGraphNs1064 (CoreArithmeticNs1730)
open scoped ComplexOrder

section
variable {n : ℕ} {L : MatrixMatrixSumStruct n} {y : IsPolynomialRingsEqPred490 n ℝ} {g : CoreArithmeticNs1920 n ℝ}
theorem matrix_mem_of_det_lem {R : Type} [CommRing R] {g g' : CoreArithmeticNs1920 n R} (h : MatrixLinearNs2814 L g) (e : g * g' = 1) (u v : IsPolynomialRingsEqPred490 n R) :
    (g *ᵥ u) ⬝ᵥ matrix_linear_mem_lem_2370 L R *ᵥ g *ᵥ v = u ⬝ᵥ matrix_linear_mem_lem_2370 L R *ᵥ v := by
  rw [← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, h.matrix_linear_mem_lem_2370 e]
abbrev artinGaloisDef_132 : CoreArithmeticNs1920 n ℝ →+* CoreArithmeticNs1920 n ℂ := ofRealHom.mapMatrix
theorem matrix_inj_eq_lem_34 : Function.Injective (artinGaloisDef_132 (n := n)) := Matrix.map_injective ofReal_injective
theorem matrix_eq_lem_1090 (A : CoreArithmeticNs1920 n ℝ) : (artinGaloisDef_132 A)ᴴ = artinGaloisDef_132 Aᵀ := Matrix.ext fun _ _ => conj_ofReal _
theorem matrix_eq_lem_2524 (A : CoreArithmeticNs1920 n ℝ) : (artinGaloisDef_132 A).map (starRingEnd ℂ) = artinGaloisDef_132 A := Matrix.ext fun _ _ => conj_ofReal _
theorem matrix_linear_eq_lem_1428 (A : CoreArithmeticNs1920 n ℂ) (v : IsPolynomialRingsEqPred490 n ℂ) : star (A *ᵥ v) = A.map (starRingEnd ℂ) *ᵥ star v := by
  ext i; simp [mulVec, dotProduct]
theorem matrix_exists_lem_82 (x : IsPolynomialRingsEqPred490 n ℂ) : (ad L ℂ x).map (starRingEnd ℂ) = ad L ℂ (star x) := by
  ext p q; simp [ad, Matrix.sum_apply]
theorem log_le_lem {x : IsPolynomialRingsEqPred490 n ℂ} (h : star x = x) : ∃ a, x = mvpoly_poly_eq_lem_10 a := ⟨fun i => (x i).re, funext fun i => (conj_eq_iff_re.1 (congrFun h i)).symm⟩
theorem matrix_linear_eq_lem_5216 (a : IsPolynomialRingsEqPred490 n ℝ) : artinGaloisDef_132 (exp (ad L ℝ a)) = exp (ad L ℂ (mvpoly_poly_eq_lem_10 a)) := by
  rw [matrix_eq_lem_400]; exact matrix_linear_eq_of_cont_matrix_lem ofRealHom continuous_ofReal _
theorem core_arithmetic_eq_of_matrix_lem_304 (h : MatrixLinearNs2814 L g) : MatrixLinearNs2814 L (artinGaloisDef_132 g) := fun x => by
  have e : ∀ a, artinGaloisDef_132 g * ad L ℂ (mvpoly_poly_eq_lem_10 a) = ad L ℂ (artinGaloisDef_132 g *ᵥ mvpoly_poly_eq_lem_10 a) * artinGaloisDef_132 g := fun a => by
    rw [show artinGaloisDef_132 g *ᵥ mvpoly_poly_eq_lem_10 a = _ from (matrix_linear_eq_of_matrix_lem_1158 g a).symm, matrix_eq_lem_400, matrix_eq_lem_400]
    exact (map_mul artinGaloisDef_132 _ _).symm.trans ((congrArg artinGaloisDef_132 (h a)).trans (map_mul artinGaloisDef_132 _ _))
  have : x = mvpoly_poly_eq_lem_10 (fun i => (x i).re) + I • mvpoly_poly_eq_lem_10 fun i => (x i).im := funext fun i => by simp [mvpoly_poly_eq_lem_10, mul_comm I]
  rw [this, mulVec_add, mulVec_smul, matrix_linear_eq_lem_7480, matrix_linear_eq_lem_7480, matrix_linear_eq_zero_lem_1314, matrix_linear_eq_zero_lem_1314, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, e, e]
theorem matrix_linear_eq_lem_5550 (h : MatrixLinearNs2814 L g) (a b : IsPolynomialRingsEqPred490 n ℂ) : artinGaloisDef_132 g *ᵥ star (ad L ℂ a *ᵥ b) = ad L ℂ (artinGaloisDef_132 g *ᵥ star a) *ᵥ artinGaloisDef_132 g *ᵥ star b := by
  rw [matrix_linear_eq_lem_1428, matrix_exists_lem_82, (core_arithmetic_eq_of_matrix_lem_304 h).matrix_linear_le_of_matrix_lem_2]
theorem matrix_linear_eq_lem_12294 (e : g * g = 1) (v : IsPolynomialRingsEqPred490 n ℂ) : artinGaloisDef_132 g *ᵥ star (artinGaloisDef_132 g *ᵥ star v) = v := by
  rw [matrix_linear_eq_lem_1428, matrix_eq_lem_2524, star_star, mulVec_mulVec, ← map_mul, e, map_one, one_mulVec]
theorem matrix_linear_eq_lem_3032 (h : MatrixLinearNs2814 L g) {w : IsPolynomialRingsEqPred490 n ℂ} (e : artinGaloisDef_132 g *ᵥ star w = w) :
    artinGaloisDef_132 g * (exp (ad L ℂ w)).map (starRingEnd ℂ) = exp (ad L ℂ w) * artinGaloisDef_132 g := by
  rw [matrix_linear_eq_of_cont_matrix_lem _ continuous_conj, matrix_exists_lem_82]
  exact cont_matrix_eq_lem_22 (by rw [core_arithmetic_eq_of_matrix_lem_304 h, e])
variable (h : y ∈ matrix_linear_nonempty_lem_12 L)
include h
theorem core_arithmetic_lt_lem_192 : (artinGaloisDef_132 (matrixMatrixDef_250 L y)).PosDef := by
  obtain ⟨P, P', -, e, q, -⟩ := matrix_exists_lem_154 (matrix_linear_eq_lem_5762 h) (T := 1) (by simp)
  rw [q, map_mul, ← matrix_eq_lem_1090]
  exact PosDef.conjTranspose_mul_self _ (mulVec_injective_iff_isUnit.2 ((IsUnit.of_mul_eq_one_right P e).map artinGaloisDef_132))
theorem deriv_sum_eq_of_coeff_lem {c : CoreArithmeticNs1920 n ℂ} (a : MatrixLinearNs2814 L c) (d : PolynomialRingsNs64 c) {ψ : ℂ → ℂ} (p : ∀ a ∈ PolynomialRingsNs1928 c, ∀ b ∈ PolynomialRingsNs1928 c, ψ (a * b) = ψ a + ψ b) (m : MatrixLinearNs2814 L g)
    (e : g * g = 1) (t : ∀ a ∈ PolynomialRingsNs1928 c, ∃ b, ψ b = star (ψ a) ∧ ∀ v, c *ᵥ v = a • v → c *ᵥ artinGaloisDef_132 g *ᵥ star v = b • artinGaloisDef_132 g *ᵥ star v) :
    ∃ Z, artinGaloisDef_132 g *ᵥ star Z = Z ∧ ∀ a v, c *ᵥ v = a • v → exp (ad L ℂ Z) *ᵥ v = Complex.exp (ψ a) • v := by
  obtain ⟨δ, q⟩ := linear_recurrence_eq_zero_of_submodule_matrix_lem_4 c ψ
  obtain ⟨Z, rfl⟩ := matrix_linear_exists_of_matrix_lem_38 h (δ := δ) (d _ _ (fun u v => by rw [mulVec_add, matrix_linear_eq_lem_7480])
    (fun u v => by rw [matrix_linear_eq_lem_7480]; noncomm_ring) fun s hs x ex => d.ext fun b hb v ev => by
      rw [sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, q _ _ ex, q _ _ ev, q (s * b) _ (by
        rw [a.matrix_linear_le_of_matrix_lem_2, ex, ev, matrix_linear_eq_zero_lem_1314, smul_mulVec, mulVec_smul, mul_smul]), p s hs b hb, matrix_linear_eq_zero_lem_1314, smul_mulVec, mulVec_smul]
      module)
  refine ⟨Z, matrix_inj_exists_lem h (mulVec_injective (funext fun v => ?_)), fun s v ev => matrix_linear_eq_lem_11282 (q s v ev)⟩
  rw [← matrix_linear_eq_lem_12294 e v, ← matrix_linear_eq_lem_5550 m]
  refine d (fun v => artinGaloisDef_132 g *ᵥ star (ad L ℂ Z *ᵥ v)) (fun v => ad L ℂ Z *ᵥ artinGaloisDef_132 g *ᵥ star v) (fun u v => by
    rw [mulVec_add, star_add, mulVec_add]) (fun u v => by rw [star_add, mulVec_add, mulVec_add]) (fun s hs v ev => ?_) _
  obtain ⟨b, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := t s hs
  rw [q _ _ ev, q _ _ (polynomial_rings_eq_lem_4406 v ev), mvpoly_poly_eq_lem_1986, star_smul, mulVec_smul]
theorem matrix_linear_exists_lem_278 {Z₀ : IsPolynomialRingsEqPred490 n ℂ} (t : artinGaloisDef_132 (matrixDef_210 L y) *ᵥ star Z₀ = Z₀) (f : exp (ad L ℂ Z₀) *ᵥ mvpoly_poly_eq_lem_10 y = mvpoly_poly_eq_lem_10 y) :
    ∃ x, exp (ad L ℂ Z₀) = artinGaloisDef_132 (exp (ad L ℝ x)) := by
  have m := matrix_linear_eq_lem_8440 h.1
  have H : ∀ Z, artinGaloisDef_132 (matrixDef_210 L y) *ᵥ star Z = Z → star Z ⬝ᵥ artinGaloisDef_132 (matrixMatrixDef_250 L y) *ᵥ Z = -(Z ⬝ᵥ matrix_linear_mem_lem_2370 L ℂ *ᵥ Z) := fun Z e => by
    rw [matrixMatrixDef_250, ← matrix_linear_eq_lem_3284 h, map_neg, map_mul, neg_mulVec, dotProduct_neg, ← mulVec_mulVec, dotProduct_mulVec,
      show artinGaloisDef_132 (matrixDef_210 L y)ᵀ = (artinGaloisDef_132 (matrixDef_210 L y))ᵀ from rfl, vecMul_transpose, e, matrix_linear_mem_lem_940]
    rfl
  obtain ⟨Z, ⟨matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38, matrix_linear_mem_lem_616⟩, mvpolyPolySumDef_62⟩ := (compact_prop_of_closed_lem (core_arithmetic_lt_lem_192 h) (-(Z₀ ⬝ᵥ matrix_linear_mem_lem_2370 L ℂ *ᵥ Z₀)).re (S := {Z | artinGaloisDef_132 (matrixDef_210 L y) *ᵥ star Z = Z ∧
      exp (ad L ℂ Z) = exp (ad L ℂ Z₀) ∧ Z ⬝ᵥ matrix_linear_mem_lem_2370 L ℂ *ᵥ Z = Z₀ ⬝ᵥ matrix_linear_mem_lem_2370 L ℂ *ᵥ Z₀})
    ((isClosed_eq (continuous_const.matrix_mulVec continuous_star) continuous_id).inter ((isClosed_eq
      (cont_matrix_eq_lem_16.comp (matrixDef_478 L ℂ).continuous_of_finiteDimensional) continuous_const).inter (isClosed_eq
      (continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id)) continuous_const)))
    fun Z z => by rw [H Z z.1, z.2.2]).exists_isMinOn ⟨Z₀, t, rfl, rfl⟩ (f := fun Z => (mvpoly_poly_eq_lem_10 y ⬝ᵥ matrix_linear_mem_lem_2370 L ℂ *ᵥ Z).re)
    (continuous_re.comp (continuous_const.dotProduct (continuous_const.matrix_mulVec continuous_id))).continuousOn
  obtain ⟨w, hw⟩ : ∃ w, w = ad L ℂ Z *ᵥ mvpoly_poly_eq_lem_10 y := ⟨_, rfl⟩
  have abelianHeightsDef_260 : artinGaloisDef_132 (matrixDef_210 L y) *ᵥ star w = w := by
    rw [hw, matrix_linear_eq_lem_5550 m, matrix_linear_mem_lem_1776, show star (mvpoly_poly_eq_lem_10 y) = mvpoly_poly_eq_lem_10 y from funext fun _ => conj_ofReal _,
      show artinGaloisDef_132 _ *ᵥ mvpoly_poly_eq_lem_10 y = _ from (matrix_linear_eq_of_matrix_lem_1158 _ y).symm, matrix_eq_lem_2460]
  have complexAnalyticDef_38 : exp (ad L ℂ Z) *ᵥ w = w := by
    rw [hw, (core_arithmetic_mem_lem_320 Z).matrix_linear_le_of_matrix_lem_2, matrix_linear_eq_lem_11282 (a := 0) (by rw [matrix_linear_eq_zero_lem_986, zero_smul]), matrix_linear_ne_zero_lem_38, f, Complex.exp_zero, one_smul]
  have := matrix_linear_le_lem_170 (ad L ℂ w) 0 1 ⟨⟨fun M => (mvpoly_poly_eq_lem_10 y ⬝ᵥ matrix_linear_mem_lem_2370 L ℂ *ᵥ M *ᵥ Z).re, fun A B => by
    rw [add_mulVec, mulVec_add, dotProduct_add, add_re]⟩, fun r A => by
      simp only [smul_mulVec, mulVec_smul, dotProduct_smul, smul_re, RingHom.id_apply]⟩ fun s => by
    rw [smul_zero, NormedSpace.exp_zero, mul_one, mul_one, ← coe_smul, ← matrix_linear_eq_zero_lem_1314]
    have i := core_arithmetic_eq_lem_19690 (ad L ℂ ((s : ℂ) • w))
    have a := core_arithmetic_mem_lem_320 (L := L) ((s : ℂ) • w)
    refine (congrArg (fun v => (mvpoly_poly_eq_lem_10 y ⬝ᵥ matrix_linear_mem_lem_2370 L ℂ *ᵥ v).re) (one_mulVec Z)).trans_le (mvpolyPolySumDef_62 ⟨?_, ?_, (matrix_mem_of_det_lem a i _ _).trans matrix_linear_mem_lem_616⟩)
    · rw [matrix_linear_eq_lem_1428, mulVec_mulVec, matrix_linear_eq_lem_3032 m (by rw [star_smul, mulVec_smul, abelianHeightsDef_260]; simp), ← mulVec_mulVec, matrix_linear_mem_lem_1776]
    · rw [← mul_one (exp (ad L ℂ (_ *ᵥ Z))), ← i, ← mul_assoc, ← cont_matrix_eq_lem_22 (a Z), ← cont_matrix_eq_lem_22 (g := exp (ad L ℂ Z))
        (A := ad L ℂ ((s : ℂ) • w)) (by rw [core_arithmetic_mem_lem_320 Z, mulVec_smul, complexAnalyticDef_38]), mul_assoc, i, mul_one, matrix_linear_ne_zero_lem_38]
  have polynomial_rings_lt_lem_158 : w = 0 := by_contra fun o => by
    have p := (pos_iff.1 ((core_arithmetic_lt_lem_192 h).dotProduct_mulVec_pos o)).1
    change (mvpoly_poly_eq_lem_10 y ⬝ᵥ matrix_linear_mem_lem_2370 L ℂ *ᵥ _ *ᵥ Z).re = 0 at this
    rw [mul_one, mul_zero, add_zero, matrix_eq_lem_1910, mulVec_neg, dotProduct_neg, ← matrix_eq_lem_1636, ← hw] at this
    rw [H w abelianHeightsDef_260, neg_re, this] at p
    simp at p
  have polynomialRingsDef_754 : artinGaloisDef_132 (matrixDef_210 L y) *ᵥ Z = Z := by
    have : artinGaloisDef_132 (ad L ℝ y) *ᵥ Z = 0 := by rw [show artinGaloisDef_132 _ = _ from (matrix_eq_lem_400 y).symm, matrix_eq_lem_1910, ← hw, polynomial_rings_lt_lem_158, neg_zero]
    simp only [matrixDef_210, two_smul, sq, map_add, map_mul, map_one, add_mulVec, one_mulVec, ← mulVec_mulVec, this, mulVec_zero, add_zero]
  obtain ⟨x, rfl⟩ := log_le_lem (x := Z) (by have := matrix_linear_eq_lem_12294 (matrix_linear_eq_lem_4560 h.1) (star Z); rwa [star_star, polynomialRingsDef_754, matrix_linear_mem_lem_1776, eq_comm] at this)
  exact ⟨x, matrix_linear_ne_zero_lem_38.symm.trans (matrix_linear_eq_lem_5216 x).symm⟩
end

variable {D : PolynomialRingsNs280} (gp : IsPolynomialRingsIffPred) {x x' : IsPolynomialRingsEqPred490 D.n ℝ} {g : CoreArithmeticNs1920 D.n ℝ}
theorem IsConvexMeasureExistsPred2 (h : x ∈ D.X) : x ∈ matrix_linear_nonempty_lem_12 D.L := connectedComponentIn_subset _ _ h
theorem matrix_linear_eq_zero_lem_976 (x v : IsPolynomialRingsEqPred490 D.n ℝ) : euclid_norm_eq_lem_8 D x v = -(v ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℝ *ᵥ matrixDef_210 D.L x *ᵥ v) := by
  rw [mulVec_mulVec, ← dotProduct_neg, ← neg_mulVec]; rfl
theorem matrix_linear_eq_zero_lem_1414 (h : x ∈ D.X) {v : IsPolynomialRingsEqPred490 D.n ℝ} (l : euclid_norm_eq_lem_8 D x v ≤ 0) : v = 0 :=
  by_contra fun o => ((matrix_linear_eq_lem_5762 (IsConvexMeasureExistsPred2 h)).dotProduct_mulVec_pos o).not_ge l
theorem det_eq_lem_216 {g' : CoreArithmeticNs1920 D.n ℝ} (a : CoreArithmeticNs1730 D g) (b : CoreArithmeticNs1730 D g') : CoreArithmeticNs1730 D (g * g') :=
  ⟨⟨det_mul g g' ▸ a.1.1.mul b.1.1, MatrixLinearNs2814.mul a.1.2 b.1.2⟩, fun y m => mulVec_mulVec y g g' ▸ a.2 _ (b.2 _ m)⟩
theorem matrix_linear_eq_lem_10582 (h : x ∈ D.X) {v : IsPolynomialRingsEqPred490 D.n ℝ} (p : v ∈ D.pp x) : matrixDef_210 D.L x *ᵥ exp (ad D.L ℝ v) *ᵥ x = exp (-ad D.L ℝ v) *ᵥ x := by
  obtain ⟨w, rfl⟩ := p
  rw [mulVecLin_apply, mulVec_mulVec, cont_matrix_eq_lem_22 (((matrix_linear_eq_lem_5566 (IsConvexMeasureExistsPred2 h) w).norm_sum_le_lem (IsConvexMeasureExistsPred2 h)).trans (neg_mul _ _).symm), ← mulVec_mulVec, matrix_eq_lem_2460]
include gp
theorem det_eq_lem_338 (h : x ∈ D.X) : CoreArithmeticNs1730 D (matrixDef_210 D.L x) := ⟨⟨isUnit_det_of_right_inverse (matrix_linear_eq_lem_4560 (IsConvexMeasureExistsPred2 h).1), matrix_linear_eq_lem_8440 (IsConvexMeasureExistsPred2 h).1⟩, fun z m => by
  obtain ⟨v, p, rfl, -⟩ := ((gp D).2.2.2.2 x h).2.2.1 z m
  rw [matrix_linear_eq_lem_10582 h p, ← matrix_linear_eq_lem_11984]; exact cont_mem_lem_18 _ h⟩
theorem polynomial_rings_exists_lem (h : x ∈ D.X) (h' : x' ∈ D.X) (e : matrixDef_210 D.L x *ᵥ x' = x') : x' = x := by
  obtain ⟨_, ⟨w, rfl⟩, q, u⟩ := ((gp D).2.2.2.2 x h).2.2.1 x' h'
  rw [q, det_eq_lem_278 ((u _ (det_eq_lem_338 gp h) e matrix_eq_lem_2460).symm.trans (matrix_linear_eq_lem_5566 (IsConvexMeasureExistsPred2 h) w)), sum_eq_zero_lem_176, NormedSpace.exp_zero, one_mulVec]
theorem mid (h : x ∈ D.X) (h' : x' ∈ D.X) : ∃ v, x' = exp (ad D.L ℝ v) *ᵥ exp (ad D.L ℝ v) *ᵥ x ∧
    euclid_norm_eq_lem_8 D x (exp (ad D.L ℝ v) *ᵥ x) = -(x ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℝ *ᵥ x') := by
  obtain ⟨v, p, q, -⟩ := ((gp D).2.2.2.2 x h).2.2.1 x' h'
  have e : x' = exp (ad D.L ℝ ((2⁻¹ : ℝ) • v)) *ᵥ exp (ad D.L ℝ ((2⁻¹ : ℝ) • v)) *ᵥ x := by
    rw [mulVec_mulVec, ← Matrix.exp_add_of_commute _ _ (Commute.refl _), ← matrix_linear_eq_lem_7480, ← add_smul, q]; norm_num
  refine ⟨_, e, ?_⟩
  rw [matrix_linear_eq_zero_lem_976, matrix_linear_eq_lem_10582 h (Submodule.smul_mem _ _ p), ← matrix_mem_of_det_lem (core_arithmetic_mem_lem_320 ((2⁻¹ : ℝ) • v)) (core_arithmetic_eq_lem_19690 _), ← e, mulVec_mulVec x, core_arithmetic_eq_lem_19690,
    one_mulVec, matrix_linear_eq_lem_2948]
theorem sum_exists_lem_6 (h : x ∈ D.X) (h' : x' ∈ D.X) (l : (x - x') ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℝ *ᵥ (x - x') ≤ 0) : x = x' := by
  obtain ⟨v, e, q⟩ := mid gp h h'
  have k := matrix_mem_of_det_lem (core_arithmetic_mem_lem_320 (L := D.L) v) (core_arithmetic_eq_lem_19690 _)
  have linear_recurrence_eq_lem_486 := k x x
  have hm : exp (ad D.L ℝ v) *ᵥ x ∈ D.X := cont_mem_lem_18 v h
  generalize hm' : exp (ad D.L ℝ v) *ᵥ x = m at *
  have linear_recurrence_eq_lem_500 := k m m
  have linear_recurrence_eq_lem_320 := matrix_mem_of_det_lem (matrix_linear_eq_lem_8440 (IsConvexMeasureExistsPred2 h).1) (matrix_linear_eq_lem_4560 (IsConvexMeasureExistsPred2 h).1) m m
  rw [← e] at linear_recurrence_eq_lem_500
  rw [matrix_linear_eq_zero_lem_976] at q
  have := polynomial_rings_exists_lem gp h hm (sub_eq_zero.1 (matrix_linear_eq_zero_lem_1414 h (by
    simp only [matrix_linear_eq_zero_lem_976, mulVec_sub, sub_dotProduct, dotProduct_sub, coeff_abs_eq_zero_lem (IsConvexMeasureExistsPred2 h)] at l ⊢
    linarith [matrix_linear_eq_lem_2948 (L := D.L) x x', matrix_linear_eq_lem_2948 (L := D.L) m (matrixDef_210 D.L x *ᵥ m)])))
  rw [e, this, hm', this]

theorem norm_integral_eq_of_measurable_lem {P : Set (CoreArithmeticNs1920 D.n ℝ)} (cl : IsClosed P) (val_lt_lem_128 : ∀ c ∈ P, ∀ u u', u * u' = 1 → u * c * u' ∈ P) (a : CoreArithmeticNs1730 D g) (polynomial_rings_eq_lem_3548 : CoreArithmeticNs1730 D g⁻¹)
    (m : g ∈ P) : ∃ c ∈ P, ∃ c', CoreArithmeticNs1730 D c ∧ c * c' = 1 ∧ (c ∈ CoreArithmeticNs4008 D → g ∈ CoreArithmeticNs4008 D) ∧
      c * (matrixDef_210 D.L D.y₀ * c' * matrixDef_210 D.L D.y₀) = matrixDef_210 D.L D.y₀ * c' * matrixDef_210 D.L D.y₀ * c := by
  have h : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  obtain ⟨g1, g2, coreArithmeticDef_2204, -, artin_galois_eq_lem_10278⟩ := gp D
  obtain ⟨artin_galois_eq_lem_10278, -, artin_galois_eq_lem_1364, -⟩ := artin_galois_eq_lem_10278 _ h
  obtain ⟨v, -, q, -⟩ := artin_galois_eq_lem_1364 _ (a.2 _ h)
  obtain ⟨k, hk⟩ : ∃ k, k = exp (-ad D.L ℝ v) * g := ⟨_, rfl⟩
  have linear_recurrence_eq_lem_476 : exp (ad D.L ℝ v) * k = g := by rw [hk, ← mul_assoc, core_arithmetic_eq_lem_19690, one_mul]
  have linear_recurrence_eq_lem_486 : CoreArithmeticNs1730 D k := hk ▸ det_eq_lem_216 (matrix_linear_eq_lem_11984 (L := D.L) v ▸ det_mem_lem_16 D _) a
  have linear_recurrence_eq_lem_500 : k *ᵥ D.y₀ = D.y₀ := by rw [hk, ← mulVec_mulVec, q, mulVec_mulVec, mul_eq_one_comm.1 (core_arithmetic_eq_lem_19690 _), one_mulVec]
  let l : CoreArithmeticNs1920 D.n ℝ →ₗ[ℝ] ℝ := ⟨⟨fun M => -(D.y₀ ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℝ *ᵥ M *ᵥ D.y₀), fun A B => by
    rw [add_mulVec, mulVec_add, dotProduct_add, neg_add]⟩, fun r A => by
      simp only [smul_mulVec, mulVec_smul, dotProduct_smul, smul_neg, RingHom.id_apply]⟩
  have matrix_linear_prop_of_prime_lem_26 : Continuous (derivDef_10 D D.y₀) := (continuous_sub_right _).dotProduct (continuous_const.matrix_mulVec (continuous_sub_right _))
  obtain ⟨R, hR⟩ := (matrix_linear_exists_lem_198 (matrix_linear_eq_lem_5762 D.mem) (l g) (S := {u | euclid_norm_eq_lem_8 D D.y₀ u ≤ l g}) (isClosed_le (continuous_id.dotProduct
    (continuous_const.matrix_mulVec continuous_id)) continuous_const) fun _ => id).bddAbove_image matrix_linear_prop_of_prime_lem_26.continuousOn
  obtain ⟨R', hR'⟩ := (artin_galois_eq_lem_10278 R).bddAbove_image (f := fun u => derivDef_10 D D.y₀ (u *ᵥ u *ᵥ D.y₀))
    (matrix_linear_prop_of_prime_lem_26.comp (continuous_id.matrix_mulVec (continuous_id.matrix_mulVec continuous_const))).continuousOn
  have h_mem_hyp_4370 : Continuous fun s => l (s * k) := l.continuous_of_finiteDimensional.comp (continuous_mul_const k)
  obtain ⟨s, ⟨s1, s2, witt_subspace_eq_lem_2272⟩, mvpolyPolySumDef_62⟩ := ((artin_galois_eq_lem_10278 R').of_isClosed_subset (t := {s | s ∈ CoreArithmeticNs4008 D ∧ s * k ∈ P ∧ l (s * k) ≤ l g})
    (g1.inter ((cl.preimage (continuous_mul_const k)).inter (isClosed_le h_mem_hyp_4370 continuous_const))) fun s ⟨s1, _, witt_subspace_eq_lem_2272⟩ => ⟨s1, by
      obtain ⟨u, e, q⟩ := mid gp h ((coreArithmeticDef_2204 s s1).1.2 _ h)
      change -(_ ⬝ᵥ _ *ᵥ _ *ᵥ _) ≤ _ at witt_subspace_eq_lem_2272
      rw [← mulVec_mulVec D.y₀ s, linear_recurrence_eq_lem_500, ← q] at witt_subspace_eq_lem_2272
      rw [e]; exact hR' ⟨_, ⟨g2 u, hR ⟨_, witt_subspace_eq_lem_2272, rfl⟩⟩, rfl⟩⟩).exists_isMinOn ⟨_, g2 v, linear_recurrence_eq_lem_476.symm ▸ m, linear_recurrence_eq_lem_476.symm ▸ le_rfl⟩ h_mem_hyp_4370.continuousOn
  obtain ⟨r1, r2, -⟩ := coreArithmeticDef_2204 s s1
  have c1 := det_eq_lem_216 r1 linear_recurrence_eq_lem_486
  have c2 := det_eq_lem_216 (det_eq_lem_216 polynomial_rings_eq_lem_3548 (det_mem_lem_16 D v)) (coreArithmeticDef_2204 _ r2).1
  have matrix_linear_eq_lem_12938 : s * k * (g⁻¹ * exp (ad D.L ℝ v) * s⁻¹) = 1 := mul_eq_one_comm.1 (by
    rw [mul_assoc, nonsing_inv_mul_cancel_left _ _ r1.1.1, mul_assoc, linear_recurrence_eq_lem_476, nonsing_inv_mul _ a.1.1])
  refine ⟨_, s2, _, c1, matrix_linear_eq_lem_12938, fun o => ?_, ?_⟩
  · rw [← linear_recurrence_eq_lem_476, ← nonsing_inv_mul_cancel_left s k r1.1.1]
    exact (coreArithmeticDef_2204 _ (g2 v)).2.2 _ ((coreArithmeticDef_2204 _ r2).2.2 _ o)
  have cr : ∀ w, l (ad D.L ℝ w * (s * k) + s * k * -ad D.L ℝ w) = 0 := fun w => matrix_linear_le_lem_170 _ _ _ l fun t => by
    rw [smul_neg, ← matrix_linear_eq_zero_lem_1314]
    have p := val_lt_lem_128 _ s2 _ _ (core_arithmetic_eq_lem_19690 (ad D.L ℝ (t • w)))
    rw [← matrix_linear_eq_lem_11984, mul_assoc, mul_assoc, cont_matrix_eq_lem_22 (linear_recurrence_eq_lem_486.1.2 _), ← mul_assoc, ← mul_assoc] at p ⊢
    exact (le_total _ (l g)).elim (fun o => mvpolyPolySumDef_62 ⟨(coreArithmeticDef_2204 _ ((coreArithmeticDef_2204 _ (g2 _)).2.2 _ s1)).2.2 _ (g2 _), p, o⟩) witt_subspace_eq_lem_2272.trans
  clear * - cr c1 c2 matrix_linear_eq_lem_12938 gp h
  generalize s * k = c, g⁻¹ * exp (ad D.L ℝ v) * s⁻¹ = c' at *
  have t1 := det_eq_lem_338 gp h
  have t2 := matrix_linear_eq_lem_4560 D.mem.1
  have combinatoricsGraphDef_634 := mul_eq_one_comm.1 matrix_linear_eq_lem_12938
  have z : ad D.L ℝ D.y₀ *ᵥ (c *ᵥ D.y₀ + c' *ᵥ D.y₀) = 0 := eq_zero_of_mulVec_eq_zero (det_ne_zero_lem_14 D.mem) (dotProduct_eq_zero _ fun w => by
    have e : -(D.y₀ ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℝ *ᵥ (ad D.L ℝ w * c + c * -ad D.L ℝ w) *ᵥ D.y₀) = 0 := cr w
    have e1 := matrix_mem_of_det_lem c1.1.2 matrix_linear_eq_lem_12938 (c' *ᵥ D.y₀) (ad D.L ℝ w *ᵥ D.y₀)
    have e2 := matrix_eq_lem_1636 (L := D.L) D.y₀ w (c *ᵥ D.y₀ + c' *ᵥ D.y₀)
    rw [mulVec_mulVec D.y₀ c c', matrix_linear_eq_lem_12938, one_mulVec, matrix_linear_eq_lem_2948 (c' *ᵥ _)] at e1
    rw [matrix_eq_lem_1910, neg_dotProduct, mulVec_add (matrix_linear_mem_lem_2370 _ _), dotProduct_add, matrix_eq_lem_1636 w D.y₀ (c *ᵥ _)] at e2
    rw [mul_neg, add_mulVec, neg_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, mulVec_add, mulVec_neg, dotProduct_add,
      dotProduct_neg] at e
    rw [dotProduct_comm]; linarith)
  have matrix_linear_mem_lem_1776 : matrixDef_210 D.L D.y₀ *ᵥ (c *ᵥ D.y₀ + c' *ᵥ D.y₀) = c *ᵥ D.y₀ + c' *ᵥ D.y₀ := by
    rw [matrixDef_210, add_mulVec, smul_mulVec, sq, ← mulVec_mulVec, z, mulVec_zero, smul_zero, add_zero, one_mulVec]
  have matrix_linear_ne_zero_lem_38 := sum_exists_lem_6 gp (c1.2 _ h) (t1.2 _ (c2.2 _ h)) (by
    have e : 0 ≤ euclid_norm_eq_lem_8 D D.y₀ (c *ᵥ D.y₀ - matrixDef_210 D.L D.y₀ *ᵥ c' *ᵥ D.y₀) := (matrix_linear_eq_lem_5762 D.mem).posSemidef.dotProduct_mulVec_nonneg _
    rw [mulVec_add] at matrix_linear_mem_lem_1776
    rwa [matrix_linear_eq_zero_lem_976, mulVec_sub (matrixDef_210 _ _), coeff_abs_eq_zero_lem D.mem, sub_eq_sub_iff_add_eq_add.2 matrix_linear_mem_lem_1776, neg_nonneg] at e)
  have matrix_linear_mem_lem_616 := congrArg (matrixDef_210 D.L) matrix_linear_ne_zero_lem_38
  rw [MatrixLinearNs2814.matrixDef_210 c1.1.2 matrix_linear_eq_lem_12938, MatrixLinearNs2814.matrixDef_210 t1.1.2 t2, MatrixLinearNs2814.matrixDef_210 c2.1.2 combinatoricsGraphDef_634] at matrix_linear_mem_lem_616
  linear_combination (norm := noncomm_ring) matrix_linear_mem_lem_616 * matrixDef_210 D.L D.y₀ + matrixDef_210 D.L D.y₀ * c' * matrixDef_210 D.L D.y₀ * c * t2

theorem matrix_linear_eq_of_submodule_lem_42 (T : Subgroup ℂˣ) (hT : ∀ u ∈ T, ∀ d, 0 < d → u ^ d = 1 → u = 1) {P : Set (CoreArithmeticNs1920 D.n ℝ)} (cl : IsClosed P)
    (val_lt_lem_128 : ∀ c ∈ P, ∀ u u', u * u' = 1 → u * c * u' ∈ P) (ev : ∀ c ∈ P, ∀ a ∈ PolynomialRingsNs1928 (artinGaloisDef_132 c), ∃ u ∈ T, ↑u = a) (a : CoreArithmeticNs1730 D g)
    (polynomial_rings_eq_lem_3548 : CoreArithmeticNs1730 D g⁻¹) (m : g ∈ P) : g ∈ CoreArithmeticNs4008 D := by
  obtain ⟨c, m, c', r, i, o, k⟩ := norm_integral_eq_of_measurable_lem gp cl val_lt_lem_128 a polynomial_rings_eq_lem_3548 m
  have t1 := matrix_linear_eq_lem_8440 D.mem.1
  have t2 := matrix_linear_eq_lem_4560 D.mem.1
  obtain ⟨n1, d⟩ := mvpoly_poly_abs_eq_lem (core_arithmetic_lt_lem_192 D.mem) (c := artinGaloisDef_132 c) (c' := artinGaloisDef_132 (matrixDef_210 D.L D.y₀ * c' * matrixDef_210 D.L D.y₀)) (by
    rw [matrix_eq_lem_1090, ← map_mul, ← map_mul, matrixMatrixDef_250]
    congr 1
    linear_combination (norm := noncomm_ring) matrix_linear_mem_lem_2370 D.L ℝ * t2 * c' * matrixDef_210 D.L D.y₀ + cᵀ * matrix_linear_mem_lem_2370 D.L ℝ * i * matrixDef_210 D.L D.y₀ -
      MatrixLinearNs2814.matrix_linear_mem_lem_2370 r.1.2 i * c' * matrixDef_210 D.L D.y₀) (by rw [← map_mul, k, map_mul _ _ c])
  obtain ⟨φ, hφ⟩ := sum_mem_of_val_lem T hT (polynomial_rings_eq_lem_3774 (artinGaloisDef_132 c)) (ev c m)
  have z : ∀ a ∈ PolynomialRingsNs1928 (artinGaloisDef_132 c), a ≠ 0 := fun a ha => (hφ a ha).1 ▸ exp_ne_zero _
  have matrixLinearDef_900 : ∀ a ∈ PolynomialRingsNs1928 (artinGaloisDef_132 c), ∀ b ∈ PolynomialRingsNs1928 (artinGaloisDef_132 c), (Real.log ‖a * b‖ : ℂ) = Real.log ‖a‖ + Real.log ‖b‖ := fun a ha b hb => by
    rw [norm_mul, Real.log_mul (norm_ne_zero_iff.2 (z a ha)) (norm_ne_zero_iff.2 (z b hb)), ofReal_add]
  have st : ∀ (a : ℂ) v, artinGaloisDef_132 c *ᵥ v = a • v → artinGaloisDef_132 c *ᵥ star v = star a • star v := fun a v e => by
    rw [← star_smul, ← e, matrix_linear_eq_lem_1428, matrix_eq_lem_2524]
  obtain ⟨A, a1, a2⟩ := deriv_sum_eq_of_coeff_lem D.mem (core_arithmetic_eq_of_matrix_lem_304 r.1.2) d (ψ := fun a => Real.log ‖a‖) matrixLinearDef_900 (g := 1) (fun x => by simp) (mul_one _) fun a _ =>
    ⟨star a, by rw [norm_star]; exact (conj_ofReal _).symm, fun v e => by rw [map_one, one_mulVec, st a v e]⟩
  obtain ⟨Z, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩ := deriv_sum_eq_of_coeff_lem D.mem (core_arithmetic_eq_of_matrix_lem_304 r.1.2) d (ψ := fun a => φ a - Real.log ‖a‖) (fun a ha b hb => by
    rw [(hφ a ha).2.2 b hb, matrixLinearDef_900 a ha b hb]; ring) t1 t2 fun a ha => ⟨a⁻¹, by
      have : Real.log ‖a‖ = (φ a).re := by rw [← Real.log_exp (φ a).re, ← norm_exp, (hφ a ha).1]
      rw [(hφ a ha).2.1, norm_inv, Real.log_inv, this]
      apply Complex.ext <;> simp, fun v e => by
      have := congrArg (artinGaloisDef_132 (c * matrixDef_210 D.L D.y₀) *ᵥ ·) (n1 _ _ (st a v e))
      simp only [mulVec_mulVec, ← map_mul, star_star, mulVec_smul] at this ⊢
      rw [show c * matrixDef_210 D.L D.y₀ * (matrixDef_210 D.L D.y₀ * c' * matrixDef_210 D.L D.y₀) = matrixDef_210 D.L D.y₀ by
        linear_combination (norm := noncomm_ring) c * t2 * c' * matrixDef_210 D.L D.y₀ + i * matrixDef_210 D.L D.y₀] at this
      rw [this, inv_smul_smul₀ (z a ha)]⟩
  rw [map_one, one_mulVec] at a1
  obtain ⟨A, rfl⟩ := log_le_lem a1
  have e : artinGaloisDef_132 c = artinGaloisDef_132 (exp (ad D.L ℝ A)) * exp (ad D.L ℂ Z) := d.ext fun a ha v ev => by
    rw [← mulVec_mulVec, matrix_linear_ne_zero_lem_38 a v ev, mulVec_smul, matrix_linear_eq_lem_5216, a2 a v ev, smul_smul, ← Complex.exp_add, sub_add_cancel, (hφ a ha).1, ev]
  have e' : exp (ad D.L ℂ Z) = artinGaloisDef_132 (exp (-ad D.L ℝ A) * c) := by
    rw [map_mul, e, ← mul_assoc, ← map_mul, mul_eq_one_comm.1 (core_arithmetic_eq_lem_19690 (ad D.L ℝ A)), map_one, one_mul]
  have h : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  have cm := matrix_linear_eq_lem_3032 t1 matrix_linear_mem_lem_1776
  rw [e', matrix_eq_lem_2524, ← map_mul, ← map_mul] at cm
  obtain ⟨x, hx⟩ := matrix_linear_exists_lem_278 D.mem matrix_linear_mem_lem_1776 (e' ▸ (matrix_linear_eq_of_matrix_lem_1158 _ _).symm.trans (congrArg mvpoly_poly_eq_lem_10 (polynomial_rings_exists_lem gp h
    ((det_eq_lem_216 (matrix_linear_eq_lem_11984 (L := D.L) A ▸ det_mem_lem_16 D _) r).2 _ h) (by rw [mulVec_mulVec, matrix_inj_eq_lem_34 cm, ← mulVec_mulVec, matrix_eq_lem_2460]))))
  rw [hx, ← map_mul] at e
  exact o (matrix_inj_eq_lem_34 e ▸ ((gp D).2.2.1 _ ((gp D).2.1 A)).2.2 _ ((gp D).2.1 x))

theorem core_arithmetic_mem_lem_360 {α : CoreArithmeticNs1920 D.n ℚ} {q : ℕ} (i : D.MatrixLinearNs62 D α) (c : q.Coprime 3) (h : IsIntegral ℤ (((q : ℚ) / 3) • (α - 1))) :
    artin_galois_iff_lem_86 α ∈ CoreArithmeticNs4008 D := by
  obtain ⟨p, p1, p2⟩ := h
  have wittMvpolyPolyDef_84 : ∀ b : ℂ, IsIntegral ℤ b → 1 + 3 * b ≠ 0 := fun b hb => by
    simpa using (MatrixLinearNs826.PolynomialRingsNs1734.linear_recurrence_eq_lem_138 1 (by norm_num) b hb).ne_zero
  have core_arithmetic_le_lem_3670 : IsIntegral ℤ (3 : ℂ) := by simpa using isIntegral_algebraMap (R := ℤ) (A := ℂ) (x := 3)
  let T : Subgroup ℂˣ := {
    carrier := {u | ∃ a b : ℂ, IsIntegral ℤ a ∧ IsIntegral ℤ b ∧ u * (1 + 3 * b) = 1 + 3 * a}
    one_mem' := ⟨0, 0, isIntegral_zero, isIntegral_zero, one_mul _⟩
    mul_mem' := fun {u v} ⟨a, b, ha, hb, e⟩ ⟨a', b', ha', hb', e'⟩ => ⟨_, _, (ha.add ha').add (core_arithmetic_le_lem_3670.mul (ha.mul ha')),
      (hb.add hb').add (core_arithmetic_le_lem_3670.mul (hb.mul hb')), by
        rw [Units.val_mul]; linear_combination (v * (1 + 3 * b')) * e + (1 + 3 * a) * e'⟩
    inv_mem' := fun ⟨a, b, ha, hb, e⟩ => ⟨b, a, hb, ha, by rw [← e, Units.inv_mul_cancel_left]⟩ }
  obtain ⟨m, hm⟩ : ∃ m : ℕ, q ^ 2 = 1 + 3 * m := ⟨q ^ 2 / 3, by
    have := (Nat.coprime_comm.trans Nat.prime_three.coprime_iff_not_dvd).1 c
    have : q % 3 = 1 ∨ q % 3 = 2 := by omega
    have : q ^ 2 % 3 = 1 := by rcases this with h | h <;> simp [Nat.pow_mod, h]
    omega⟩
  have hm' : (q : ℂ) ^ 2 = 1 + 3 * m := by exact_mod_cast hm
  have r : CoreArithmeticNs1730 D (artin_galois_iff_lem_86 α) := ⟨⟨by
    have : α.det ≠ 0 := ((isUnit_iff_isUnit_det α).1 (linearIndependent_rows_iff_isUnit.1 (by
      rw [linearIndependent_iff_card_eq_finrank_span, Fintype.card_fin]
      exact i.1.symm.trans (rank_eq_finrank_span_row α)))).ne_zero
    exact IsUnit.mk0 _ fun z => this (Rat.cast_eq_zero.1 (((Rat.castHom ℝ).map_det α).trans z)), submodule_abs_mem_lem_16 i.2.2⟩, i.2.2.2⟩
  refine matrix_linear_eq_of_submodule_lem_42 gp T (fun u ⟨a, b, ha, hb, e⟩ d d0 o => ?_) (P := {c | Polynomial.aeval (((q : ℝ) / 3) • (c - 1)) p = 0})
    (isClosed_eq (p.continuous_aeval.comp ((continuous_sub_right 1).const_smul ((q : ℝ) / 3))) continuous_const)
    (fun c (hc : _ = _) u u' e => ?_) (fun c (hc : _ = _) a ⟨v, z, e⟩ => ?_) r (CombinatoricsGraphNs1064.P.matrix_linear_eq_lem_916 r) ?_
  · obtain rfl := MatrixLinearNs826.PolynomialRingsNs1734.abelian_heights_eq_zero_lem_208 d d0 a b ha hb (by rw [← e, mul_pow, ← Units.val_pow_eq_pow_val, o, Units.val_one, one_mul])
    exact Units.ext (mul_right_cancel₀ (wittMvpolyPolyDef_84 a ha) (e.trans (one_mul _).symm))
  · have e' := mul_eq_one_comm.1 e
    let f : CoreArithmeticNs1920 D.n ℝ →+* CoreArithmeticNs1920 D.n ℝ := ⟨⟨⟨fun A => u * A * u', by rw [mul_one, e]⟩, fun A B => by
      linear_combination (norm := noncomm_ring) -u * A * e' * B * u'⟩, by simp, fun A B => by noncomm_ring⟩
    have := Polynomial.aeval_algHom_apply f.toIntAlgHom (((q : ℝ) / 3) • (c - 1)) p
    rw [hc, map_zero] at this
    refine Eq.trans (congrArg (Polynomial.aeval · p) ?_) this
    change _ = u * _ * u'
    rw [mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, mul_one, e]
  · have := Polynomial.aeval_algHom_apply (artinGaloisDef_132 (n := D.n)).toIntAlgHom (((q : ℝ) / 3) • (c - 1)) p
    rw [hc, map_zero] at this
    have e2 := mvpoly_poly_supp_le_lem_98 (c := artinGaloisDef_132 (((q : ℝ) / 3) • (c - 1))) (a := q / 3 * (a - 1)) (v := v) (by
      rw [show artinGaloisDef_132 (((q : ℝ) / 3) • (c - 1)) = ((q : ℂ) / 3) • artinGaloisDef_132 (c - 1) from Matrix.ext fun _ _ => by simp, map_sub, map_one,
        smul_mulVec, sub_mulVec, one_mulVec, e, mul_smul, sub_smul, one_smul]) p
    have b : IsIntegral ℤ ((q : ℂ) / 3 * (a - 1)) := ⟨p, p1, (smul_eq_zero.1 (e2.symm.trans
      ((congrArg (· *ᵥ v) this).trans (zero_mulVec v)))).resolve_right z⟩
    have b' := (isIntegral_natCast (R := ℤ) (B := ℂ) m).add ((isIntegral_natCast q).mul b)
    have matrix_linear_eq_lem_9940 : a * (1 + 3 * m) = 1 + 3 * (m + q * (q / 3 * (a - 1))) := by linear_combination (1 - a) * hm'
    exact ⟨Units.mk0 a (left_ne_zero_of_mul (matrix_linear_eq_lem_9940 ▸ wittMvpolyPolyDef_84 _ b')), ⟨_, _, b', isIntegral_natCast m, matrix_linear_eq_lem_9940⟩, rfl⟩
  · have := Polynomial.aeval_algHom_apply (Rat.castHom ℝ).mapMatrix.toIntAlgHom (((q : ℚ) / 3) • (α - 1)) p
    rw [(Polynomial.aeval_def _ p).trans p2, map_zero] at this
    refine Eq.trans (congrArg (Polynomial.aeval · p) (Matrix.ext fun i j => ?_)) this
    by_cases h : i = j <;> simp [artin_galois_iff_lem_86, h]

theorem matrix_linear_eq_zero_of_mvpoly_poly_lem_66 : CoreArithmeticNs3740.IsAbelianHeightsEqPred454 := fun _ _ _ i c h _ _ w => w _ (core_arithmetic_mem_lem_360 gp i c h)
theorem sum_eq_lem_2258 : MatrixLinearNs1676.IsCoprimeMemPred4 ∧ CoreArithmeticNs3740.IsCoprimeMemPred4 := ⟨fun _ _ _ _ => core_arithmetic_mem_lem_360 gp, fun D α q _ _ i c h => core_arithmetic_mem_lem_360 gp i c (by
  choose k hk using h
  have := (Algebra.IsIntegral.isIntegral (R := ℤ) (of fun i j => ((α - 1) i j / 3).num * k i j : CoreArithmeticNs1920 D.n ℤ)).map
    (Int.castRingHom ℚ).mapMatrix.toIntAlgHom
  convert this using 1
  ext i j
  have e := Rat.mul_den_eq_num ((α - 1) i j / 3)
  have e' : (q : ℚ) = _ * _ := (congrArg Nat.cast (hk i j)).trans (Nat.cast_mul _ _)
  change _ * _ = ((_ * _ : ℤ) : ℚ)
  push_cast
  rw [← e]
  linear_combination (α - 1) i j / 3 * e')⟩
end PureShimura.MatrixLinearNs126
