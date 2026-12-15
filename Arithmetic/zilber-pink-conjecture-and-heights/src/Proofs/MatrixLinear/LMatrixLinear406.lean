import Proofs.MatrixLinear.LMatrixLinear486
import Proofs.CoreArithmetic.LDerivEqCont
import Proofs.MatrixLinear.LMatrixLinearMemPart2
import Proofs.TensorLiouville.NMatrixLinearLe
import Proofs.MatrixLinear.LieMatrixLinearLe

set_option autoImplicit false
noncomputable section
namespace PureShimura.L
open Matrix Complex Finset Topology
open NormedSpace (exp)
open scoped ComplexOrder
variable {n : ℕ} {D : PolynomialRingsNs280} {y y' b v : IsPolynomialRingsEqPred490 D.n ℝ} {w ξ : IsPolynomialRingsEqPred490 D.n ℂ}

def matrixLinearDef_406 (n : ℕ) : IsPolynomialRingsEqPred490 n ℝ →ₗ[ℝ] IsPolynomialRingsEqPred490 n ℂ := ofRealAm.toLinearMap.compLeft _
theorem matrix_linear_eq_lem_11858 (x : IsPolynomialRingsEqPred490 n ℝ) : mvpoly_poly_eq_lem_10 x = matrixLinearDef_406 n x := rfl
theorem matrix_linear_mem_lem_1208 (x z : IsPolynomialRingsEqPred490 D.n ℝ) : D.artinGaloisDef_152 x *ᵥ mvpoly_poly_eq_lem_10 z = mvpoly_poly_eq_lem_10 (ad D.L ℝ x *ᵥ z) := by rw [PolynomialRingsNs280.artinGaloisDef_152, matrix_eq_lem_400, matrix_linear_eq_of_matrix_lem_1158]
theorem matrix_linear_mem_lem_2604 (h : y ∈ D.X) : y ∈ matrix_linear_nonempty_lem_12 D.L := connectedComponentIn_subset _ _ h
theorem matrix_linear_iff_lem_1008 (h : y ∈ D.X) : matrix_linear_prop_of_mvpoly_poly_lem_2 D.L y = D.X := (connectedComponentIn_eq h).symm
theorem matrix_linear_iff_lem_1196 (h : y ∈ matrix_linear_nonempty_lem_12 D.L) : b ∈ D.pp y ↔ MatrixLinearNs2128 D.L y b :=
  ⟨fun ⟨z, e⟩ => e ▸ matrix_linear_eq_lem_5566 h z, fun p => ⟨-(ad D.L ℝ y *ᵥ b), by rw [mulVecLin_apply, mulVec_neg, matrix_linear_iff_lem_1210.1 p, neg_neg]⟩⟩
theorem matrix_linear_iff_lem_396 : b ∈ Lie.pp D.L y ↔ MatrixLinearNs2128 D.L y b := by
  rw [matrix_linear_iff_lem_1210, Lie.pp, LinearMap.mem_ker, mulVecLin_apply, add_mulVec, one_mulVec, pow_two, ← mulVec_mulVec, add_eq_zero_iff_neg_eq,
    eq_comm]
theorem matrix_linear_eq_lem_2424 (h : y ∈ matrix_linear_nonempty_lem_12 D.L) : Lie.core_arithmetic_mem_lem_4 D.L y = matrixLinearDef_486 D.L y := Set.ext fun b => (and_congr_left' matrix_linear_iff_lem_396).trans
  (and_congr_right fun p => by
    obtain ⟨c⟩ := matrix_linear_eq_lem_3580 (matrix_linear_eq_lem_5762 h) (p.sym h)
    refine ⟨fun q => ?_, fun q => ?_⟩
    · have := c.pos (1 - id) fun a m => by
        obtain ⟨v, d, k⟩ := c.norm_le_of_matrix_abs_lem_2 a m
        have := matrix_linear_lt_lem_284 (a := 1 - a * a) (matrix_linear_eq_lem_5762 h) q (by
          rw [sub_mulVec, pow_two, ← mulVec_mulVec, k, mulVec_smul, k, one_mulVec]; module) d
        change 0 < 1 - a
        nlinarith
      rwa [map_sub, map_one, c.id] at this
    · have l : ∀ (a : ℝ) v, ad D.L ℝ b *ᵥ v = a • v → v ≠ 0 → 0 < 1 - a := fun a v k d =>
        matrix_linear_lt_lem_284 (matrix_linear_eq_lem_5762 h) q (by rw [sub_mulVec, k, one_mulVec]; module) d
      have := c.pos (1 - id ^ 2) fun a m => by
        obtain ⟨v, d, k⟩ := c.norm_le_of_matrix_abs_lem_2 a m
        have := mul_pos (l a v k d) (l _ _ (p.norm_le_of_matrix_abs_lem_2 h k) fun q => d (by rw [← coeff_abs_eq_zero_lem h v, q, mulVec_zero]))
        change 0 < 1 - a ^ 2
        nlinarith
      rwa [map_sub, map_one, map_pow, c.id] at this)
theorem matrix_linear_eq_lem_10932 {s : ℂ} (e : D.artinGaloisDef_152 y *ᵥ w = s • w) :
    D.pm y *ᵥ w = (2⁻¹ * (I * s - s * s)) • w ∧ D.mvpoly_poly_coeff_ne_zero_lem y *ᵥ w = -(2⁻¹ * (I * s + s * s)) • w := by
  simp only [PolynomialRingsNs280.pm, PolynomialRingsNs280.mvpoly_poly_coeff_ne_zero_lem, neg_mulVec, smul_mulVec, sub_mulVec, add_mulVec, pow_two, ← mulVec_mulVec, e, mulVec_smul]
  constructor <;> module
theorem matrix_linear_eq_zero_lem_1088 (e : D.artinGaloisDef_152 y *ᵥ w = I • w) : D.pm y *ᵥ w = 0 ∧ D.mvpoly_poly_coeff_ne_zero_lem y *ᵥ w = w :=
  ⟨by rw [(matrix_linear_eq_lem_10932 e).1, sub_self, mul_zero, zero_smul], by rw [(matrix_linear_eq_lem_10932 e).2, I_mul_I]; module⟩
theorem matrix_linear_eq_lem_5052 (e : D.artinGaloisDef_152 y *ᵥ w = -I • w) : D.pm y *ᵥ w = w := by
  rw [(matrix_linear_eq_lem_10932 e).1, neg_mul_neg, mul_neg, I_mul_I]; module
theorem matrix_linear_eq_lem_1478 (p : MatrixLinearNs2128 D.L y v) : D.artinGaloisDef_152 y *ᵥ (mvpoly_poly_eq_lem_10 (ad D.L ℝ y *ᵥ v) + I • mvpoly_poly_eq_lem_10 v) = I • (mvpoly_poly_eq_lem_10 (ad D.L ℝ y *ᵥ v) + I • mvpoly_poly_eq_lem_10 v) := by
  rw [mulVec_add, mulVec_smul, matrix_linear_mem_lem_1208, matrix_linear_mem_lem_1208, matrix_linear_iff_lem_1210.1 p, smul_add, smul_smul, I_mul_I, matrix_linear_eq_lem_11858 (-v), map_neg, matrix_linear_eq_lem_11858 v]; module
theorem matrix_linear_eq_lem_12942 (p : MatrixLinearNs2128 D.L y b) : D.artinGaloisDef_152 y *ᵥ Lie.IsMvpolyPolyMvpolyLePred2 D.L y b = -I • Lie.IsMvpolyPolyMvpolyLePred2 D.L y b := by
  rw [Lie.IsMvpolyPolyMvpolyLePred2, Lie.matrix_linear_le_of_matrix_lem_2, mulVec_add, mulVec_smul, matrix_linear_mem_lem_1208, matrix_linear_mem_lem_1208, matrix_linear_iff_lem_1210.1 p, smul_add, smul_smul, neg_mul, I_mul_I, matrix_linear_eq_lem_11858 (-b), map_neg,
    matrix_linear_eq_lem_11858 b]
  module
theorem matrix_linear_eq_lem_9996 (e : D.artinGaloisDef_152 y *ᵥ ξ = -I • ξ) : D.e2 ξ *ᵥ mvpoly_poly_eq_lem_10 y = mvpoly_poly_eq_lem_10 y + I • ξ := by
  have : ad D.L ℂ ξ *ᵥ mvpoly_poly_eq_lem_10 y = I • ξ := by rw [matrix_eq_lem_1910, show ad D.L ℂ (mvpoly_poly_eq_lem_10 y) *ᵥ ξ = _ from e, neg_smul, neg_neg]
  rw [PolynomialRingsNs280.e2, add_mulVec, add_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, this, mulVec_smul, matrix_linear_eq_zero_lem_986, one_mulVec]; simp
theorem matrix_linear_prop_lem_1664 {Y : IsPolynomialRingsEqPred490 D.n ℝ} (h : y ∈ matrix_linear_nonempty_lem_12 D.L) (p : MatrixLinearNs2128 D.L y Y) (q : MatrixLinearNs2128 D.L y b) (e : ad D.L ℝ Y *ᵥ b = 0) :
    MatrixLinearNs2128 D.L (exp (ad D.L ℝ Y) *ᵥ y) b := by
  have k := (p.ex h).2.2.2 b e
  rw [matrix_linear_iff_lem_1210, ← k, ← (p.ex h).1.matrix_linear_le_of_matrix_lem_2, ← (p.ex h).1.matrix_linear_le_of_matrix_lem_2, matrix_linear_iff_lem_1210.1 q, mulVec_neg]
theorem matrix_linear_eq_lem_302 (h : y ∈ matrix_linear_nonempty_lem_12 D.L) (m : b ∈ matrixLinearDef_486 D.L y) : D.artinGaloisDef_152 (absDef_232 D.L y b) *ᵥ (mvpoly_poly_eq_lem_10 (absDef_232 D.L y b) - (mvpoly_poly_eq_lem_10 y + I • Lie.IsMvpolyPolyMvpolyLePred2 D.L y b)) =
    I • (mvpoly_poly_eq_lem_10 (absDef_232 D.L y b) - (mvpoly_poly_eq_lem_10 y + I • Lie.IsMvpolyPolyMvpolyLePred2 D.L y b)) := by
  obtain ⟨Y, p, e, k⟩ := matrix_linear_exists_lem_1332 h m
  have q := matrix_linear_eq_lem_1478 (matrix_linear_prop_lem_1664 h p m.1 k)
  have r := congrArg (matrixLinearDef_406 _) ((cont_iff_lem m).1 (rfl : absDef_232 D.L y b = _))
  rw [← e] at q
  rw [show _ - _ = -(mvpoly_poly_eq_lem_10 (ad D.L ℝ (absDef_232 D.L y b) *ᵥ b) + I • mvpoly_poly_eq_lem_10 b) from ?_, mulVec_neg, q, smul_neg]
  simp only [sub_mulVec, add_mulVec, one_mulVec, matrix_eq_lem_1910 b, map_sub, map_add, map_neg] at r
  simp only [Lie.IsMvpolyPolyMvpolyLePred2, Lie.matrix_linear_le_of_matrix_lem_2, matrix_linear_eq_lem_11858]
  linear_combination (norm := module) r - I_mul_I • matrixLinearDef_406 _ (ad D.L ℝ y *ᵥ b)
theorem artin_galois_lt_lem_414 {M : CoreArithmeticNs1920 n ℝ} (h : M.PosDef) : (M.map ofReal).PosDef := by
  obtain ⟨P, P', -, e, rfl, -⟩ := matrix_exists_lem_154 h (T := 1) (by simp)
  have := congrArg ofRealHom.mapMatrix (mul_eq_one_comm.1 e)
  rw [map_mul, map_one] at this
  convert PosDef.conjTranspose_mul_self _ (mulVec_injective_iff_isUnit.2 (IsUnit.of_mul_eq_one _ this)) using 1
  ext i j
  simp [Matrix.mul_apply]
theorem matrix_linear_eq_zero_lem_572 {Q G G' P : CoreArithmeticNs1920 n ℂ} (q : (Q * G').PosDef) (e : G' * G = 1) (i : P * P = P) (s : Pᴴ * Q = Q * P) {u : IsPolynomialRingsEqPred490 n ℂ}
    (z : (G * P * G' * P) *ᵥ u = 0) : P *ᵥ u = 0 := by_contra fun d => (q.dotProduct_mulVec_pos d).ne' (by
  rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, show Pᴴ * (Q * G') * P = Q * G' * (G * P * G' * P) by
    linear_combination (norm := noncomm_ring) s * G' * P - Q * e * P * G' * P, ← mulVec_mulVec, z, mulVec_zero, dotProduct_zero])
theorem matrix_linear_eq_lem_9066 (h : y ∈ matrix_linear_nonempty_lem_12 D.L) : D.pm y * D.pm y = D.pm y := by
  have a : D.artinGaloisDef_152 y * D.artinGaloisDef_152 y ^ 2 = -D.artinGaloisDef_152 y := (pow_succ' _ 2).symm.trans (matrix_linear_eq_lem_2648 h)
  have a' : D.artinGaloisDef_152 y ^ 2 * D.artinGaloisDef_152 y = -D.artinGaloisDef_152 y := (pow_succ _ 2).symm.trans (matrix_linear_eq_lem_2648 h)
  have a2 : D.artinGaloisDef_152 y ^ 2 * D.artinGaloisDef_152 y ^ 2 = -D.artinGaloisDef_152 y ^ 2 := by linear_combination (norm := noncomm_ring) a' * D.artinGaloisDef_152 y
  simp only [PolynomialRingsNs280.pm, smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub, a, a', a2]
  rw [← pow_two]
  linear_combination (norm := module) (4 : ℂ)⁻¹ • I_mul_I • D.artinGaloisDef_152 y ^ 2
theorem det_ne_zero_lem_106 (h : y ∈ matrix_linear_nonempty_lem_12 D.L) (m : b ∈ matrixLinearDef_486 D.L y) :
    (D.pm (absDef_232 D.L y b) * D.pm y + (1 - D.pm (absDef_232 D.L y b)) * (1 - D.pm y)).det ≠ 0 := by
  obtain ⟨Y, p, k, -⟩ := matrix_linear_exists_lem_1332 h m
  have e := congrArg ofRealHom.mapMatrix (matrix_exp_eq_lem (ad D.L ℝ Y))
  have q : (ofRealHom.mapMatrix _).PosDef := artin_galois_lt_lem_414 (p.ex h).2.2.1
  have a : D.artinGaloisDef_152 (absDef_232 D.L y b) = _ := (matrix_eq_lem_400 _).trans (congrArg ofRealHom.mapMatrix (k ▸ (p.ex h).1.matrix_linear_eq_lem_11628 (matrix_exp_eq_lem _) y))
  have s := congrArg ofRealHom.mapMatrix (show (ad D.L ℝ y)ᵀ * matrixMatrixDef_250 D.L y = -(matrixMatrixDef_250 D.L y * ad D.L ℝ y) by
    rw [matrixMatrixDef_250]
    linear_combination (norm := noncomm_ring) matrix_linear_mem_lem_2370 D.L ℝ * matrix_linear_eq_lem_13400 h.1 - matrix_linear_mem_lem_2370 D.L ℝ * matrix_linear_eq_lem_8808 h.1 - matrix_linear_eq_lem_290 (L := D.L) y * matrixDef_210 D.L y)
  have t : ofRealHom.mapMatrix (ad D.L ℝ y) = D.artinGaloisDef_152 y := (matrix_eq_lem_400 y).symm
  have t' : ofRealHom.mapMatrix (ad D.L ℝ y)ᵀ = (D.artinGaloisDef_152 y)ᴴ := by rw [← t]; ext i j; simp
  simp only [map_mul, map_one, map_neg, t, t'] at e q a s
  generalize ofRealHom.mapMatrix (exp (ad D.L ℝ Y)) = G at *
  generalize ofRealHom.mapMatrix (exp (-ad D.L ℝ Y)) = G' at *
  generalize ofRealHom.mapMatrix (matrixMatrixDef_250 D.L y) = Q at *
  have e' := mul_eq_one_comm.1 e
  have i := matrix_linear_eq_lem_9066 h
  have c : D.pm (absDef_232 D.L y b) = G * D.pm y * G' := by
    simp only [PolynomialRingsNs280.pm, smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub, a]
    congr 2
    linear_combination (norm := noncomm_ring) G * D.artinGaloisDef_152 y * e' * D.artinGaloisDef_152 y * G'
  have r : (D.pm y)ᴴ * Q = Q * D.pm y := by
    have : (D.artinGaloisDef_152 y)ᴴ ^ 2 * Q = Q * D.artinGaloisDef_152 y ^ 2 := by linear_combination (norm := noncomm_ring) (D.artinGaloisDef_152 y)ᴴ * s - s * D.artinGaloisDef_152 y
    simp [PolynomialRingsNs280.pm, sub_mul, mul_sub, add_mul, s, this]
  rw [c]
  generalize D.pm y = P at *
  intro z
  obtain ⟨u, d, z⟩ := exists_mulVec_eq_zero_iff.2 z
  have matrix_linear_mem_lem_1776 := matrix_linear_eq_zero_lem_572 q e' i r (u := u) (by
    rw [show G * P * G' * P = G * P * G' * (G * P * G' * P + (1 - G * P * G') * (1 - P)) by
      linear_combination (norm := noncomm_ring) G * P * e' * P * G' * (1 - 2 * P) + G * i * G' * (1 - 2 * P), ← mulVec_mulVec, z,
      mulVec_zero])
  have matrix_linear_ne_zero_lem_38 := matrix_linear_eq_zero_lem_572 q e' (P := 1 - P) (by linear_combination (norm := noncomm_ring) i) (by
    rw [conjTranspose_sub, conjTranspose_one, sub_mul, r]; noncomm_ring) (u := u) (by
    rw [add_mulVec, ← mulVec_mulVec, matrix_linear_mem_lem_1776, mulVec_zero, zero_add] at z
    rwa [mul_sub G, sub_mul, mul_one, e])
  rw [sub_mulVec, matrix_linear_mem_lem_1776, one_mulVec, sub_zero] at matrix_linear_ne_zero_lem_38
  exact d matrix_linear_ne_zero_lem_38
theorem matrix_linear_eq_lem_3852 (h : y ∈ matrix_linear_nonempty_lem_12 D.L) (m : b ∈ matrixLinearDef_486 D.L y) : D.co y (absDef_232 D.L y b) = Lie.IsMvpolyPolyMvpolyLePred2 D.L y b := by
  have a := (matrix_linear_eq_zero_lem_1088 (matrix_linear_eq_lem_302 h m)).1
  have c := (matrix_linear_eq_lem_10932 (D := D) (y := absDef_232 D.L y b) ((matrix_linear_eq_zero_lem_986 _).trans (zero_smul ℂ _).symm)).1
  have x := matrix_linear_eq_lem_5052 (matrix_linear_eq_lem_12942 m.1)
  rw [PolynomialRingsNs280.co, ← mulVec_smul, show I • _ = (D.pm (absDef_232 D.L y b) * D.pm y + (1 - D.pm (absDef_232 D.L y b)) * (1 - D.pm y)) *ᵥ Lie.IsMvpolyPolyMvpolyLePred2 D.L y b from ?_,
    mulVec_mulVec, nonsing_inv_mul _ (det_ne_zero_lem_106 h m).isUnit, one_mulVec]
  rw [mulVec_sub, mulVec_add, mulVec_smul, c] at a
  rw [add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, sub_mulVec 1 (D.pm y), x, one_mulVec, sub_self, mulVec_zero]
  linear_combination (norm := module) -I • a - I_mul_I • D.pm (absDef_232 D.L y b) *ᵥ Lie.IsMvpolyPolyMvpolyLePred2 D.L y b
theorem abs_mem_lem_354 (h : y ∈ matrix_linear_nonempty_lem_12 D.L) (m : b ∈ matrixLinearDef_486 D.L y) : {x | MatrixLinearNs2128 D.L y x → x ∈ matrixLinearDef_486 D.L y} ∈ 𝓝 b := by
  refine Filter.mem_of_superset ((isCompact_sphere (0 : IsPolynomialRingsEqPred490 D.n ℝ) 1).eventually_forall_of_forall_eventually
    (P := fun x v => 0 < v ⬝ᵥ (matrixMatrixDef_250 D.L y * (1 - ad D.L ℝ x)) *ᵥ v) fun v s => (isOpen_lt continuous_const (by fun_prop)).mem_nhds
      (m.2.dotProduct_mulVec_pos (Metric.ne_of_mem_sphere s one_ne_zero))) fun x a p => ⟨p, .of_dotProduct_mulVec_pos ?_ fun v d => ?_⟩
  · change (matrixMatrixDef_250 D.L y * (1 - ad D.L ℝ x))ᵀ = _
    rw [transpose_mul, show (matrixMatrixDef_250 D.L y)ᵀ = matrixMatrixDef_250 D.L y from (matrix_linear_eq_lem_5762 h).1, transpose_sub, transpose_one, sub_mul, p.sym h, mul_sub, one_mul, mul_one]
  · have := a _ (mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm (𝕜 := ℝ) d))
    have k : 0 < ‖v‖⁻¹ := inv_pos.2 (norm_pos_iff.2 d)
    rw [mulVec_smul, smul_dotProduct, dotProduct_smul] at this
    exact (mul_pos_iff_of_pos_left k).1 ((mul_pos_iff_of_pos_left k).1 this)
theorem matrix_linear_mem_lem_1394 (y b : IsPolynomialRingsEqPred490 D.n ℝ) : (fun i => (Lie.IsMvpolyPolyMvpolyLePred2 D.L y b i).re) = b := funext fun i => by simp [Lie.IsMvpolyPolyMvpolyLePred2, mvpoly_poly_eq_lem_10]
theorem matrix_linear_eq_lem_9360 (h : y ∈ D.X) (m : b ∈ matrixLinearDef_486 D.L y) : D.SchemesCurvesNs116 (Lie.IsMvpolyPolyMvpolyLePred2 D.L y b) y (absDef_232 D.L y b) :=
  ⟨(matrix_linear_iff_lem_1008 h).le ((closed_eq_lem_2 (matrix_linear_mem_lem_2604 h)).1.ge ⟨b, m, rfl⟩), by rw [matrix_linear_eq_lem_9996 (matrix_linear_eq_lem_12942 m.1)]; exact (matrix_linear_eq_zero_lem_1088 (matrix_linear_eq_lem_302 (matrix_linear_mem_lem_2604 h) m)).2⟩
theorem submodule_eq_lem_448 : Lie.CoreArithmeticNs1244 := fun _ _ h => ⟨matrix_linear_iff_lem_1008 h, Submodule.ext fun _ => matrix_linear_iff_lem_396.trans (matrix_linear_iff_lem_1196 (matrix_linear_mem_lem_2604 h)).symm, fun _ m =>
  ⟨matrix_linear_eq_lem_3852 (matrix_linear_mem_lem_2604 h) ((matrix_linear_eq_lem_2424 (matrix_linear_mem_lem_2604 h)).le m), matrix_linear_eq_lem_9360 h ((matrix_linear_eq_lem_2424 (matrix_linear_mem_lem_2604 h)).le m)⟩⟩

end PureShimura.L
