import Proofs.MatrixLinear.MatrixLinearNs2072MatrixLinearEq
import Proofs.MatrixLinear.AMatrixLinearEventually

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1676.CoreArithmeticNs2332
open Matrix Complex PureShimura.L PureShimura.CoreArithmeticNs3740 PureShimura.CoreArithmeticNs3740.A Filter Topology
open NormedSpace (exp)
open W (CoreArithmeticNs4008)
open CombinatoricsGraphNs1064 (CoreArithmeticNs1730 matrixMatrixDef_4 tensorKronecker IsDiffAbsExistsPred)
open CombinatoricsGraphNs1064.P (computable_eq_lem_48 E mvpoly_poly_coeff_le_lem_62)
open N (MatrixLinearNs34 IsTensorLiouvilleMemPred2)

section
variable {R : Type} [Field R] {a b : ℕ} {φ : Matrix (Fin a) (Fin b) R} {A : CoreArithmeticNs1920 a R} {B : CoreArithmeticNs1920 b R}
def MatrixLinearNs442 (φ : Matrix (Fin a) (Fin b) R) : Subalgebra R (CoreArithmeticNs1920 a R × CoreArithmeticNs1920 b R) where
  carrier := {p | p.1 * φ = φ * p.2}
  mul_mem' {p q} h k := show p.1 * q.1 * φ = φ * (p.2 * q.2) by
    rw [Matrix.mul_assoc, show q.1 * φ = _ from k, ← Matrix.mul_assoc, show p.1 * φ = _ from h, Matrix.mul_assoc]
  add_mem' {p q} h k := show (p.1 + q.1) * φ = φ * (p.2 + q.2) by
    rw [Matrix.add_mul, Matrix.mul_add, show q.1 * φ = _ from k, show p.1 * φ = _ from h]
  algebraMap_mem' c := by simp [Algebra.algebraMap_eq_smul_one]
theorem linear_recurrence_eq_lem_862 (h : A * φ = φ * B) (p : IsUnit A.det) (q : IsUnit B.det) : A⁻¹ * φ = φ * B⁻¹ := by
  rw [← nonsing_inv_mul_cancel_left A (φ * B⁻¹) p, ← Matrix.mul_assoc A, h, mul_nonsing_inv_cancel_right _ _ q]
theorem matrix_linear_eq_lem_12524 : (1 : CoreArithmeticNs1920 a R) * φ = φ * (1 : CoreArithmeticNs1920 b R) := (MatrixLinearNs442 φ).one_mem
theorem matrix_eq_lem_384 (c : R) (h : A * φ = φ * B) : (c • A) * φ = φ * (c • B) := by rw [Matrix.smul_mul, h, Matrix.mul_smul]
theorem linear_recurrence_eq_lem_226 {A' B'} (h : A * φ = φ * B) (k : A' * φ = φ * B') : (A * A') * φ = φ * (B * B') :=
  (MatrixLinearNs442 φ).mul_mem (x := (A, B)) (y := (A', B')) h k
theorem matrix_eq_lem_650 {A' B'} (h : A * φ = φ * B) (k : A' * φ = φ * B') : (A + A') * φ = φ * (B + B') := by
  rw [Matrix.add_mul, h, k, Matrix.mul_add]
theorem matrix_eq_lem_2072 {A' B'} (h : A * φ = φ * B) (k : A' * φ = φ * B') : (A - A') * φ = φ * (B - B') := by
  rw [Matrix.sub_mul, h, k, Matrix.mul_sub]
theorem matrix_linear_eq_lem_5712 (h : A * φ = φ * B) : A ^ 2 * φ = φ * B ^ 2 := by rw [sq, sq]; exact linear_recurrence_eq_lem_226 h h
theorem matrix_linear_eq_zero_lem_964 (h : A * φ = φ * B) (v : IsPolynomialRingsEqPred490 b R) : A *ᵥ φ *ᵥ v = φ *ᵥ B *ᵥ v := by rw [mulVec_mulVec, h, mulVec_mulVec]
theorem abs_eq_lem_542 [CharZero R] {D : PolynomialRingsNs280} (l : IsPolynomialRingsEqPred490 D.n R →ₗ[R] R) (h : ∀ u v, l (ad D.L R u *ᵥ v) = 0) (x : IsPolynomialRingsEqPred490 D.n R) : l x = 0 := by
  obtain ⟨w, hw⟩ := (vecMul_surjective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 (det_ne_zero_lem_14 (R := R) D.mem).isUnit))
    fun i => l (Pi.single i 1)
  have e : ∀ v, l v = w ⬝ᵥ matrix_linear_mem_lem_2370 D.L R *ᵥ v := fun v => by
    rw [dotProduct_mulVec, show w ᵥ* _ = _ from hw, pi_eq_sum_univ' v, map_sum, ← pi_eq_sum_univ' v]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, mul_comm]
  rw [e, matrix_linear_eq_zero_lem_210 D.mem (x := w) (mulVec_injective (funext fun u => ?_)), zero_dotProduct]
  rw [matrix_eq_lem_1910, zero_mulVec, neg_eq_zero]
  refine eq_zero_of_vecMul_eq_zero (det_ne_zero_lem_14 D.mem) (dotProduct_eq_zero _ fun v => ?_)
  rw [← dotProduct_mulVec, matrix_eq_lem_1636, ← e, h, neg_zero]
end
open scoped Matrix.Norms.Operator in
theorem submodule_mem_lem {a b : ℕ} {A : CoreArithmeticNs1920 a ℝ} {B : CoreArithmeticNs1920 b ℝ} (S : Subalgebra ℝ (CoreArithmeticNs1920 a ℝ × CoreArithmeticNs1920 b ℝ)) (h : (A, B) ∈ S) : (exp A, exp B) ∈ S :=
  S.toSubmodule.closed_of_finiteDimensional.mem_of_tendsto ((NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) A).prodMk
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) B)).tendsto_sum_nat (.of_forall fun _ => sum_mem fun k _ =>
      S.smul_mem (pow_mem h k) _)
theorem prod_mem_of_submodule_lem_12 {n : ℕ} (Z : IsPolynomialRingsEqPred490 n ℂ) : ∃ u v, Z = mvpoly_poly_eq_lem_10 u + I • mvpoly_poly_eq_lem_10 v :=
  ⟨fun j => (Z j).re, fun j => (Z j).im, funext fun j => (re_add_im (Z j)).symm.trans (congrArg _ (mul_comm _ _))⟩
def CoreArithmeticNs1746 {n : ℕ} (G : ℝ → CoreArithmeticNs1920 n ℂ) (A : CoreArithmeticNs1920 n ℂ) : Prop := G 0 = 1 ∧ (∀ s t, G (s + t) = G s * G t) ∧
  ∀ l : CoreArithmeticNs1920 n ℂ →ₗ[ℝ] ℂ, HasDerivAt (fun t => l (G t)) (l A) 0
theorem det_has_deriv_eq_lem {n : ℕ} {M : ℝ → CoreArithmeticNs1920 n ℂ} {A : CoreArithmeticNs1920 n ℂ} (z : M 0 = 1) (h : ∀ i j, HasDerivAt (M · i j) (A i j) 0) :
    HasDerivAt (fun t => (M t).det) A.trace 0 := by
  simp only [det_apply']
  convert HasDerivAt.fun_sum fun (σ : Equiv.Perm (Fin n)) _ => (HasDerivAt.fun_finsetProd (u := Finset.univ)
    fun i _ => h (σ i) i).const_mul ((Equiv.Perm.sign σ : ℤ) : ℂ) using 1
  rw [Finset.sum_eq_single 1 (fun σ _ s => ?_) (by simp)]
  · simp [z, trace]
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun i _ => smul_eq_zero_of_left ?_ _)
  obtain ⟨j, m, k⟩ := Finset.exists_mem_ne (Equiv.Perm.one_lt_card_support_of_ne_one s) i
  exact Finset.prod_eq_zero (Finset.mem_erase.2 ⟨k, Finset.mem_univ j⟩) (by rw [z, one_apply_ne (Equiv.Perm.mem_support.1 m)])
theorem det_has_deriv_eq_lem_2 {n : ℕ} {G : ℝ → CoreArithmeticNs1920 n ℂ} {A P M : CoreArithmeticNs1920 n ℂ} (d : CoreArithmeticNs1746 G A) (e : P * M * P = P) :
    HasDerivAt (fun t => (computable_eq_lem_48 P (G t * M)).det) (P * (A * M) * P).trace 0 :=
  det_has_deriv_eq_lem (by rw [d.1, one_mul, CombinatoricsGraphNs1064.P.core_arithmetic_eq_zero_lem_1030 e]) fun i j => (d.2.2 ((entryLinearMap ℝ ℂ i j).comp
    ((LinearMap.mulRight ℝ P).comp ((LinearMap.mulLeft ℝ P).comp (LinearMap.mulRight ℝ M))))).add_const _
theorem IsAbelianHeightsLePred24 {ψ : ℝ → ℂ} (h : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ χ : ℝ → ℂ, HasDerivAt χ 0 0 ∧ ∀ s, ψ (s + t) = χ s * ψ t) : ψ 1 = ψ 0 := by
  have d : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt ψ 0 t := fun t m => by
    obtain ⟨χ, p, q⟩ := h t m
    rw [← sub_self t] at p
    convert (p.comp_sub_const t t).mul_const (ψ t) using 1
    exacts [funext fun s => by rw [← q, sub_add_cancel], (zero_mul _).symm]
  exact constant_of_has_deriv_right_zero (fun t m => (d t m).continuousAt.continuousWithinAt)
    (fun t m => (d t (Set.Ico_subset_Icc_self m)).hasDerivWithinAt) 1 ⟨zero_le_one, le_rfl⟩
open scoped Matrix.Norms.Operator in
theorem matrix_eq_lem_2758 {n : ℕ} (A : CoreArithmeticNs1920 n ℝ) : CoreArithmeticNs1746 (fun t => (exp (t • A)).map ofReal) (A.map ofReal) :=
  ⟨by simp, fun s t => by
    dsimp only
    rw [add_smul, Matrix.exp_add_of_commute _ _ (((Commute.refl A).smul_left s).smul_right t)]
    exact Matrix.map_mul (f := ofRealHom), fun l => MatrixLinearNs826.MatrixLinearNs1796.mvpoly_poly_tot_deg_le_lem_236 A (l.comp ofRealAm.toLinearMap.mapMatrix)⟩

variable {H D : PolynomialRingsNs280} {φ : Matrix (Fin D.n) (Fin H.n) ℝ} {z : IsPolynomialRingsEqPred490 D.n ℝ} {q : ℝ} {x y : IsPolynomialRingsEqPred490 H.n ℝ}
theorem has_deriv_eq_lem_60 {y : IsPolynomialRingsEqPred490 D.n ℝ} (hy : y ∈ D.X) {G : ℝ → CoreArithmeticNs1920 D.n ℂ} {Z : IsPolynomialRingsEqPred490 D.n ℂ} (d : CoreArithmeticNs1746 G (ad D.L ℂ Z)) :
    HasDerivAt (fun t => D.detDef_26 (G t) y) (-(I / 2) * (mvpoly_poly_eq_lem_10 D.y₀ ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℂ *ᵥ (E D y)⁻¹ *ᵥ Z)) 0 := by
  obtain ⟨a, -, e⟩ := CombinatoricsGraphNs1064.P.artin_galois_eq_lem_7100 core_arithmetic_eq_lem_4782 core_arithmetic_mem_lem_478 hy
  simp only [CombinatoricsGraphNs1064.P.det_norm_eq_lem_22]
  convert det_has_deriv_eq_lem_2 d (by rw [e, CombinatoricsGraphNs1064.P.matrix_linear_eq_lem_7698 mvpoly_poly_coeff_le_lem_62]) using 1
  have k := a.2 ((E D y)⁻¹ *ᵥ Z)
  rw [mulVec_mulVec, mul_nonsing_inv _ a.1, one_mulVec] at k
  rw [← k, trace_mul_comm, ← mul_assoc, ← mul_assoc, CombinatoricsGraphNs1064.P.matrix_linear_eq_lem_7698 mvpoly_poly_coeff_le_lem_62, e, matrix_linear_eq_lem_12614]
  generalize (E D y)⁻¹ *ᵥ Z = W
  have t : (D.artinGaloisDef_152 D.y₀ ^ 2 * ad D.L ℂ W).trace = 0 := by
    have := congrArg (fun M => ((matrix_linear_mem_lem_2370 D.L ℂ)⁻¹ * M).trace) (show (D.artinGaloisDef_152 D.y₀ ^ 2 * ad D.L ℂ W)ᵀ * matrix_linear_mem_lem_2370 D.L ℂ =
      -(matrix_linear_mem_lem_2370 D.L ℂ * (ad D.L ℂ W * D.artinGaloisDef_152 D.y₀ ^ 2)) by
        simp only [PolynomialRingsNs280.artinGaloisDef_152, sq, transpose_mul, mul_assoc, matrix_linear_eq_lem_290, CombinatoricsGraphNs1064.P.matrix_eq_lem_1374 (matrix_linear_eq_lem_290 _), mul_neg, neg_mul, neg_neg])
    simp only [mul_neg, trace_neg, nonsing_inv_mul_cancel_left _ _ CombinatoricsGraphNs1064.P.det_eq_lem_170] at this
    rw [trace_mul_comm, mul_nonsing_inv_cancel_right _ _ CombinatoricsGraphNs1064.P.det_eq_lem_170, trace_transpose, trace_mul_comm (ad _ _ _)] at this
    linear_combination this / 2
  simp only [PolynomialRingsNs280.mvpoly_poly_coeff_ne_zero_lem, neg_mul, smul_mul_assoc, add_mul, trace_neg, trace_smul, trace_add, t, smul_eq_mul]
  rw [PolynomialRingsNs280.artinGaloisDef_152]; ring

structure MatrixLinearNs2500 (H D : PolynomialRingsNs280) (φ : Matrix (Fin D.n) (Fin H.n) ℝ) (z : IsPolynomialRingsEqPred490 D.n ℝ) (q : ℝ) : Prop where
  hom : ∀ x, ad D.L ℝ (φ *ᵥ x) * φ = φ * ad H.L ℝ x
  submoduleDef_248 : ad D.L ℝ z * φ = 0
  mem : ∀ y ∈ H.X, φ *ᵥ y + z ∈ D.X
  inj : Function.Injective φ.mulVec
  matrix_linear_mem_lem_2370 : φᵀ * matrix_linear_mem_lem_2370 D.L ℝ * φ = q • matrix_linear_mem_lem_2370 H.L ℝ
theorem matrix_eq_lem_2202 {a b c : ℕ} (A : Matrix (Fin a) (Fin b) ℝ) (B : Matrix (Fin b) (Fin c) ℝ) :
    (A * B).map ofReal = A.map ofReal * B.map ofReal := Matrix.map_mul (f := ofRealHom)
namespace MatrixLinearNs2500
variable (h : MatrixLinearNs2500 H D φ z q)
include h
theorem IsAbsPropPred2 (x : IsPolynomialRingsEqPred490 H.n ℝ) : ad D.L ℝ (φ *ᵥ x) *ᵥ z = 0 := by rw [matrix_eq_lem_1910, mulVec_mulVec, h.submoduleDef_248, zero_mulVec, neg_zero]
theorem matrix_eq_zero_lem_70 (y : IsPolynomialRingsEqPred490 H.n ℝ) : ad D.L ℝ (φ *ᵥ y + z) * φ = φ * ad H.L ℝ y := by rw [matrix_linear_eq_lem_7480, Matrix.add_mul, h.hom, h.submoduleDef_248, add_zero]
theorem matrix_linear_eq_zero_lem_692 (Z : IsPolynomialRingsEqPred490 H.n ℂ) : ad D.L ℂ (φ.map ofReal *ᵥ Z) * φ.map ofReal = φ.map ofReal * ad H.L ℂ Z ∧
    ad D.L ℂ (φ.map ofReal *ᵥ Z) *ᵥ mvpoly_poly_eq_lem_10 z = 0 := by
  obtain ⟨u, v, rfl⟩ := prod_mem_of_submodule_lem_12 Z
  have r : ∀ x, ad D.L ℂ (mvpoly_poly_eq_lem_10 (φ *ᵥ x)) * φ.map ofReal = φ.map ofReal * ad H.L ℂ (mvpoly_poly_eq_lem_10 x) ∧ ad D.L ℂ (mvpoly_poly_eq_lem_10 (φ *ᵥ x)) *ᵥ mvpoly_poly_eq_lem_10 z = 0 :=
    fun x => ⟨by rw [matrix_eq_lem_400, matrix_eq_lem_400, ← matrix_eq_lem_2202, ← matrix_eq_lem_2202, h.hom], by rw [matrix_eq_lem_400, ← matrix_linear_eq_of_matrix_lem_1158, h.IsAbsPropPred2, matrix_linear_eq_lem_11858, map_zero]⟩
  rw [mulVec_add, mulVec_smul, matrix_linear_eq_lem_7480, matrix_linear_eq_lem_7480, matrix_linear_eq_zero_lem_1314, matrix_linear_eq_zero_lem_1314, ← matrix_linear_eq_of_matrix_lem_1158, ← matrix_linear_eq_of_matrix_lem_1158, add_mulVec, smul_mulVec, (r _).2, (r _).2]
  exact ⟨matrix_eq_lem_650 (r u).1 (matrix_eq_lem_384 I (r v).1), by simp⟩
theorem artinGaloisDef_152 (y : IsPolynomialRingsEqPred490 H.n ℝ) : D.artinGaloisDef_152 (φ *ᵥ y + z) * φ.map ofReal = φ.map ofReal * H.artinGaloisDef_152 y := by
  rw [PolynomialRingsNs280.artinGaloisDef_152, PolynomialRingsNs280.artinGaloisDef_152, matrix_eq_lem_400, matrix_eq_lem_400, ← matrix_eq_lem_2202, ← matrix_eq_lem_2202, h.matrix_eq_zero_lem_70]
theorem matrix_linear_mem_lem_2366 (y : IsPolynomialRingsEqPred490 H.n ℝ) : D.artinGaloisDef_152 (φ *ᵥ y + z) *ᵥ mvpoly_poly_eq_lem_10 z = (0 : ℂ) • mvpoly_poly_eq_lem_10 z := by
  rw [matrix_linear_mem_lem_1208, matrix_linear_eq_lem_7480, add_mulVec, h.IsAbsPropPred2, matrix_linear_eq_zero_lem_986, add_zero, matrix_linear_eq_lem_11858, map_zero, zero_smul]
theorem pm (y : IsPolynomialRingsEqPred490 H.n ℝ) : D.pm (φ *ᵥ y + z) * φ.map ofReal = φ.map ofReal * H.pm y :=
  matrix_eq_lem_384 _ (matrix_eq_lem_2072 (matrix_eq_lem_384 I (h.artinGaloisDef_152 y)) (matrix_linear_eq_lem_5712 (h.artinGaloisDef_152 y)))
theorem mvpoly_poly_coeff_ne_zero_lem (y : IsPolynomialRingsEqPred490 H.n ℝ) : D.mvpoly_poly_coeff_ne_zero_lem (φ *ᵥ y + z) * φ.map ofReal = φ.map ofReal * H.mvpoly_poly_coeff_ne_zero_lem y := by
  rw [PolynomialRingsNs280.mvpoly_poly_coeff_ne_zero_lem, PolynomialRingsNs280.mvpoly_poly_coeff_ne_zero_lem, ← neg_smul, ← neg_smul]
  exact matrix_eq_lem_384 _ (matrix_eq_lem_650 (matrix_eq_lem_384 I (h.artinGaloisDef_152 y)) (matrix_linear_eq_lem_5712 (h.artinGaloisDef_152 y)))
theorem e2 (Z : IsPolynomialRingsEqPred490 H.n ℂ) : D.e2 (φ.map ofReal *ᵥ Z) * φ.map ofReal = φ.map ofReal * H.e2 Z :=
  matrix_eq_lem_650 (matrix_eq_lem_650 matrix_linear_eq_lem_12524 (h.matrix_linear_eq_zero_lem_692 Z).1) (matrix_eq_lem_384 _ (matrix_linear_eq_lem_5712 (h.matrix_linear_eq_zero_lem_692 Z).1))
omit h in
theorem matrix_linear_mem_lem_1548 (y : IsPolynomialRingsEqPred490 H.n ℝ) : mvpoly_poly_eq_lem_10 (φ *ᵥ y + z) = φ.map ofReal *ᵥ mvpoly_poly_eq_lem_10 y + mvpoly_poly_eq_lem_10 z := by rw [← matrix_linear_eq_of_matrix_lem_1158, matrix_linear_eq_lem_11858, map_add]; rfl
theorem co (hy : y ∈ H.X) (hx : x ∈ H.X) : D.co (φ *ᵥ y + z) (φ *ᵥ x + z) = φ.map ofReal *ᵥ H.co y x := by
  have k := linear_recurrence_eq_lem_862 (matrix_eq_lem_650 (linear_recurrence_eq_lem_226 (h.pm x) (h.pm y)) (linear_recurrence_eq_lem_226 (matrix_eq_lem_2072 matrix_linear_eq_lem_12524 (h.pm x)) (matrix_eq_lem_2072 matrix_linear_eq_lem_12524 (h.pm y))))
    (((core_arithmetic_eq_lem_4782 D).1 _ (h.mem y hy)).2 _ (h.mem x hx)).2.2.1.isUnit (((core_arithmetic_eq_lem_4782 H).1 _ hy).2 _ hx).2.2.1.isUnit
  rw [PolynomialRingsNs280.co, PolynomialRingsNs280.co, matrix_linear_mem_lem_1548, mulVec_add, (matrix_linear_eq_lem_10932 (h.matrix_linear_mem_lem_2366 x)).1, matrix_linear_eq_zero_lem_964 (h.pm x), mulVec_smul, ← matrix_linear_eq_zero_lem_964 k]
  simp
theorem core_arithmetic_eq_zero_lem_52 : Function.Injective (φ.map ofReal).mulVec := (injective_iff_map_eq_zero (φ.map ofReal).mulVecLin).2 fun Z e => by
  have p : ∀ f : ℂ →ₗ[ℝ] ℝ, (fun i => f (Z i)) = 0 := fun f => h.inj (funext fun i => by
    simpa [mulVec, dotProduct, ← real_smul] using congrArg f (congrFun e i))
  exact funext fun i => Complex.ext (congrFun (p reLm) i) (congrFun (p imLm) i)
theorem mvpoly_poly_eq_lem_4 {g : CoreArithmeticNs1920 D.n ℂ} {g' : CoreArithmeticNs1920 H.n ℂ} (e : g * φ.map ofReal = φ.map ofReal * g') (f : g *ᵥ mvpoly_poly_eq_lem_10 z = mvpoly_poly_eq_lem_10 z) (hy : y ∈ H.X) :
    IsTensorLiouvilleMemPred2 D g (φ *ᵥ x + z) (φ *ᵥ y + z) ↔ IsTensorLiouvilleMemPred2 H g' x y := by
  rw [IsTensorLiouvilleMemPred2, IsTensorLiouvilleMemPred2, matrix_linear_mem_lem_1548, matrix_linear_mem_lem_1548, mulVec_add, f, add_sub_add_right_eq_sub, matrix_linear_eq_zero_lem_964 e, ← mulVec_sub, matrix_linear_eq_zero_lem_964 (h.mvpoly_poly_coeff_ne_zero_lem y), h.core_arithmetic_eq_zero_lem_52.eq_iff,
    and_iff_right hy, and_iff_right (h.mem y hy)]
theorem matrix_linear_eq_zero_lem_794 (y : IsPolynomialRingsEqPred490 H.n ℝ) (Z : IsPolynomialRingsEqPred490 H.n ℂ) : mvpoly_poly_eq_lem_10 (φ *ᵥ y + z) ⬝ᵥ PureShimura.matrix_linear_mem_lem_2370 D.L ℂ *ᵥ φ.map ofReal *ᵥ Z = q * (mvpoly_poly_eq_lem_10 y ⬝ᵥ PureShimura.matrix_linear_mem_lem_2370 H.L ℂ *ᵥ Z) := by
  have k : mvpoly_poly_eq_lem_10 z ⬝ᵥ PureShimura.matrix_linear_mem_lem_2370 D.L ℂ *ᵥ φ.map ofReal *ᵥ Z = 0 :=
    abs_eq_lem_542 ((dotProductBilin ℂ ℂ (mvpoly_poly_eq_lem_10 z)).comp ((PureShimura.matrix_linear_mem_lem_2370 D.L ℂ).mulVecLin.comp (φ.map ofReal).mulVecLin)) (fun u v => by
      change mvpoly_poly_eq_lem_10 z ⬝ᵥ _ *ᵥ _ *ᵥ _ = 0
      rw [← matrix_linear_eq_zero_lem_964 (h.matrix_linear_eq_zero_lem_692 u).1, ← neg_eq_zero, ← matrix_eq_lem_1636, (h.matrix_linear_eq_zero_lem_692 u).2, zero_dotProduct]) Z
  rw [matrix_linear_mem_lem_1548, add_dotProduct, k, add_zero, ← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, matrix_linear_mem_lem_940, matrix_linear_mem_lem_940,
    ← transpose_map, ← matrix_eq_lem_2202, ← matrix_eq_lem_2202, h.matrix_linear_mem_lem_2370, ← smul_eq_mul, ← dotProduct_smul, ← smul_mulVec]
  congr 2
  exact Matrix.ext fun _ _ => ofReal_mul _ _
theorem artin_galois_prop_lem_1672 (k : ArtinGaloisStruct496) {f : IsPolynomialRingsEqPred490 D.n ℝ → ℂ} (a : D.ComplexAnalyticNs154 f) : H.ComplexAnalyticNs154 fun y => f (φ *ᵥ y + z) := by
  obtain ⟨F, p, r⟩ := ((k D _ (h.mem _ mvpoly_poly_coeff_le_lem_62)).1 f).1 a
  exact ⟨fun ξ => F (φ.map ofReal *ᵥ ξ), p.comp (LinearMap.toContinuousLinearMap (φ.map ofReal).mulVecLin).differentiableOn
    (by rintro _ ⟨x, hx, rfl⟩; exact ⟨_, h.mem x hx, h.co mvpoly_poly_coeff_le_lem_62 hx⟩), fun x hx => (r _ (h.mem x hx)).trans (congrArg F (h.co mvpoly_poly_coeff_le_lem_62 hx))⟩
theorem IsNormAbsExistsPred8 (k : ArtinGaloisStruct496) {f : IsPolynomialRingsEqPred490 D.n ℝ → ℂ} (a : f ∈ D.IsNormAbsExistsPred8) : (fun y => f (φ *ᵥ y + z)) ∈ H.IsNormAbsExistsPred8 := by
  obtain ⟨a, C, c, b⟩ := a
  refine ⟨h.artin_galois_prop_lem_1672 k a, |C| * (1 + ‖z‖ + ‖LinearMap.toContinuousLinearMap φ.mulVecLin‖) ^ c, c, fun y hy => (b _ (h.mem y hy)).trans ?_⟩
  have t : ‖φ *ᵥ y‖ ≤ _ := (LinearMap.toContinuousLinearMap φ.mulVecLin).le_opNorm y
  rw [mul_assoc, ← mul_pow]
  gcongr
  · exact le_abs_self C
  · nlinarith [norm_add_le (φ *ᵥ y) z, norm_nonneg y, norm_nonneg z, norm_nonneg (LinearMap.toContinuousLinearMap φ.mulVecLin)]
theorem IsCoreArithmeticEqPred2272 : MatrixLinearNs2500 H (CombinatoricsGraphNs1064.P.IsCoreArithmeticEqPred2272 (h.mem _ mvpoly_poly_coeff_le_lem_62)) φ z q := ⟨h.hom, h.submoduleDef_248, fun y hy => (CombinatoricsGraphNs1064.P.norm_mem_lem _).ge (h.mem y hy), h.inj, h.matrix_linear_mem_lem_2370⟩

variable (cn : IsDiffAbsExistsPred) (bs : D.y₀ = φ *ᵥ H.y₀ + z) {a b : ℕ} (matrixLinearDef_184 : b * q = a)
include cn bs matrixLinearDef_184
theorem cont_has_deriv_mem_of_compact_lem {G : ℝ → CoreArithmeticNs1920 D.n ℂ} {G' : ℝ → CoreArithmeticNs1920 H.n ℂ} {Z : IsPolynomialRingsEqPred490 H.n ℂ} (d : CoreArithmeticNs1746 G (ad D.L ℂ (φ.map ofReal *ᵥ Z))) (d' : CoreArithmeticNs1746 G' (ad H.L ℂ Z))
    (hx : x ∈ H.X) (t : ∀ t ∈ Set.Icc (0 : ℝ) 1, MatrixLinearNs34 D (G t) ∧ MatrixLinearNs34 H (G' t) ∧ ∃ y, IsTensorLiouvilleMemPred2 H (G' t) x y ∧
      IsTensorLiouvilleMemPred2 D (G t) (φ *ᵥ x + z) (φ *ᵥ y + z)) : D.detDef_26 (G 1) (φ *ᵥ x + z) ^ b = H.detDef_26 (G' 1) x ^ a := by
  have := IsAbelianHeightsLePred24 (ψ := fun t => D.detDef_26 (G t) (φ *ᵥ x + z) ^ b / H.detDef_26 (G' t) x ^ a) fun s m => by
    obtain ⟨p, p', y, r', r⟩ := t s m
    refine ⟨fun t => D.detDef_26 (G t) (φ *ᵥ y + z) ^ b / H.detDef_26 (G' t) y ^ a, ?_, fun u => by
      rw [d.2.1, d'.2.1, ((cn D).1 _ p _ (h.mem x hx) _ r).2.1, ((cn H).1 _ p' _ hx _ r').2.1, mul_pow, mul_pow, mul_div_mul_comm]⟩
    have e := CombinatoricsGraphNs1064.P.core_arithmetic_eq_lem_21562 cn r'.1
    convert ((has_deriv_eq_lem_60 r.1 d).fun_pow b).fun_div ((has_deriv_eq_lem_60 r'.1 d').fun_pow a) (by simp [d'.1, e]) using 1
    have k : E D (φ *ᵥ y + z) * φ.map ofReal = φ.map ofReal * E H y := by rw [E, bs, h.co mvpoly_poly_coeff_le_lem_62 r'.1]; exact h.e2 _
    rw [matrix_linear_eq_zero_lem_964 (linear_recurrence_eq_lem_862 k (CombinatoricsGraphNs1064.P.artin_galois_eq_lem_7100 core_arithmetic_eq_lem_4782 core_arithmetic_mem_lem_478 r.1).1.1 (CombinatoricsGraphNs1064.P.artin_galois_eq_lem_7100 core_arithmetic_eq_lem_4782 core_arithmetic_mem_lem_478 r'.1).1.1), bs, h.matrix_linear_eq_zero_lem_794, d.1, d'.1, e,
      CombinatoricsGraphNs1064.P.core_arithmetic_eq_lem_21562 cn r.1, show (a : ℂ) = b * q by exact_mod_cast matrixLinearDef_184.symm]
    ring
  obtain ⟨-, p', y, r', -⟩ := t 1 ⟨zero_le_one, le_rfl⟩
  simp only [d.1, d'.1, CombinatoricsGraphNs1064.P.core_arithmetic_eq_lem_21562 cn hx, CombinatoricsGraphNs1064.P.core_arithmetic_eq_lem_21562 cn (h.mem x hx), one_pow, div_one] at this
  exact (div_eq_one_iff_eq (pow_ne_zero _ ((cn H).1 _ p' _ hx _ r').1)).1 this
end MatrixLinearNs2500
end PureShimura.MatrixLinearNs1676.CoreArithmeticNs2332
