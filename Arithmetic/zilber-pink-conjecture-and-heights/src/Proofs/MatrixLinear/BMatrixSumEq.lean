import Proofs.SchemesCurves.CoreArithmeticNs1734CoprimeEq
import Proofs.MatrixLinear.MatrixLinearNs1452MatrixLinearEq
import Proofs.MatrixLinear.MatrixLinearNs1048SumEq1622

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs1734.B
open Matrix
open IsNilpotent (exp exp_eq_sum exp_add_of_commute exp_zero)
open L (MatrixLinearNs2814)
open Lie (MatrixLinearNs34)
open E.MatrixLinearNs1048 (coeff_eq_lem_6 mvpoly_poly_eq_lem_914 submodule_matrix_mem_lem_6)
variable {n m : ℕ} {L : MatrixMatrixSumStruct n} {L' : MatrixMatrixSumStruct m} {K K' : Type} [Field K] [CharZero K] [Field K'] [CharZero K']

theorem matrix_sum_eq_lem_132 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (x : IsPolynomialRingsEqPred490 n R) : (ad L R x).map f = ad L S (f ∘ x) := by
  ext; simp [ad, Matrix.sum_apply]
theorem polynomial_rings_prop_lem_102 {R : Type} [CommRing R] {g : CoreArithmeticNs1920 n R}
    (h : ∀ i, g * ad L R (Pi.single i 1) = ad L R (g *ᵥ Pi.single i 1) * g) : MatrixLinearNs2814 L g := fun x => by
  rw [pi_eq_sum_univ' x]
  simp only [PureShimura.L.sum_mem_lem_2116, PureShimura.L.matrix_linear_eq_zero_lem_1314, mulVec_sum, mulVec_smul, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, h]
theorem artin_galois_eq_lem_9362 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {g : CoreArithmeticNs1920 n R} (h : MatrixLinearNs2814 L g) : MatrixLinearNs2814 L (g.map f) := polynomial_rings_prop_lem_102 fun i => by
  have e : f ∘ (Pi.single i 1 : IsPolynomialRingsEqPred490 n R) = Pi.single i 1 := funext fun j => by by_cases c : j = i <;> simp [c]
  have := congrArg (fun A : CoreArithmeticNs1920 n R => A.map f) (h (Pi.single i 1))
  simp only [Matrix.map_mul, matrix_sum_eq_lem_132] at this
  rwa [show f ∘ (g *ᵥ Pi.single i 1) = _ from funext (f.map_mulVec g _), e] at this
theorem matrix_exists_lem_160 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {g : CoreArithmeticNs1920 n R} (h : MatrixLinearNs34 L g) : MatrixLinearNs34 L (g.map f) :=
  ⟨h.1.map f.mapMatrix, artin_galois_eq_lem_9362 f h.2⟩

omit [CharZero K] in
theorem matrix_abs_eq_lem_58 {A : CoreArithmeticNs1920 n K} {B : CoreArithmeticNs1920 m K} {W : Matrix (Fin m) (Fin n) K} (h : W * A = B * W) (i : ℕ) : W * A ^ i = B ^ i * W := by
  induction i with
  | zero => simp
  | succ i ih => rw [pow_succ, pow_succ', ← Matrix.mul_assoc, ih, Matrix.mul_assoc, h, ← Matrix.mul_assoc, pow_mul_comm']
theorem artin_galois_eq_of_matrix_lem_90 {A : CoreArithmeticNs1920 n K} {B : CoreArithmeticNs1920 m K} {W : Matrix (Fin m) (Fin n) K} (a : IsNilpotent A) (b : IsNilpotent B)
    (h : W * A = B * W) : W * exp A = exp B * W := by
  obtain ⟨i, a⟩ := a
  obtain ⟨j, b⟩ := b
  rw [exp_eq_sum (pow_eq_zero_of_le (Nat.le_add_right i j) a), exp_eq_sum (pow_eq_zero_of_le (Nat.le_add_left j i) b),
    Matrix.mul_sum, Matrix.sum_mul]
  exact Finset.sum_congr rfl fun k _ => by rw [Matrix.mul_smul, Matrix.smul_mul, matrix_abs_eq_lem_58 h]
theorem abs_eq_lem_34 {A : CoreArithmeticNs1920 n K} (a : IsNilpotent A) (k : ℕ) : exp (k • A) = exp A ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [succ_nsmul, exp_add_of_commute ((Commute.refl A).smul_left k) (a.smul k) a, ih, pow_succ]

def matrixLinearDef_1286 (_ : MatrixMatrixSumStruct n) (K : Type) := IsPolynomialRingsEqPred490 n K
instance : NonUnitalNonAssocRing (matrixLinearDef_1286 L K) :=
  { (inferInstance : AddCommGroup (IsPolynomialRingsEqPred490 n K)) with
    mul := fun x y => ad L K x *ᵥ y
    left_distrib := fun _ => mulVec_add _
    right_distrib := fun a b c => (congrArg (· *ᵥ c) (PureShimura.L.matrix_linear_eq_lem_7480 a b)).trans (add_mulVec _ _ _)
    zero_mul := fun a => (congrArg (· *ᵥ a) PureShimura.L.sum_eq_zero_lem_176).trans (zero_mulVec _)
    mul_zero := fun _ => mulVec_zero _ }
instance : Module K (matrixLinearDef_1286 L K) := inferInstanceAs (Module K (IsPolynomialRingsEqPred490 n K))
instance : Module ℚ (matrixLinearDef_1286 L K) := inferInstanceAs (Module ℚ (IsPolynomialRingsEqPred490 n K))
theorem matrix_linear_eq_lem_4632 {x : IsPolynomialRingsEqPred490 n K} (h : IsNilpotent (ad L K x)) : MatrixLinearNs34 L (exp (ad L K x)) := ⟨h.isUnit_exp, fun y => by
  have e : ∀ v, exp (ad L K x) *ᵥ v = exp (toLinAlgEquiv' (ad L K x)) v := fun v =>
    LinearMap.congr_fun (h.map_exp toLinAlgEquiv') v
  refine ext_iff_mulVec.2 fun z => ?_
  rw [← mulVec_mulVec, ← mulVec_mulVec, e, e, e]
  exact @Module.End.exp_mul_of_derivation K (matrixLinearDef_1286 L K) _ _ _ ⟨fun c x y => (mulVec_smul (ad L K x) c y).symm⟩
    ⟨fun c x y => (congrArg (· *ᵥ y) (PureShimura.L.matrix_linear_eq_zero_lem_1314 c x)).trans (smul_mulVec _ _ _)⟩ _ (toLinAlgEquiv' (ad L K x))
    (fun a b => (PureShimura.L.matrix_linear_eq_lem_128 x a b).trans (add_comm _ _)) (h.map toLinAlgEquiv') y z⟩

variable (L K) in
def U : Submonoid (CoreArithmeticNs1920 n K) := .closure {u | ∃ x, IsNilpotent (ad L K x) ∧ u = exp (ad L K x)}
variable {u g s ε : CoreArithmeticNs1920 n K} {x : IsPolynomialRingsEqPred490 n K}
theorem matrix_linear_mem_lem_2812 (h : IsNilpotent (ad L K x)) : exp (ad L K x) ∈ U L K := Submonoid.subset_closure ⟨x, h, rfl⟩
theorem matrix_linear_prop_lem_1798 {P : CoreArithmeticNs1920 n K → Prop} (h1 : P 1) (h2 : ∀ x, IsNilpotent (ad L K x) → P (exp (ad L K x)))
    (h3 : ∀ a b, a ∈ U L K → b ∈ U L K → P a → P b → P (a * b)) (h : u ∈ U L K) : P u :=
  Submonoid.closure_induction (fun _ ⟨x, a, e⟩ => e ▸ h2 x a) h1 h3 h
theorem matrix_linear_exists_lem_590 (h : u ∈ U L K) : ∃ v ∈ U L K, u * v = 1 :=
  matrix_linear_prop_lem_1798 (P := fun u => ∃ v ∈ U L K, u * v = 1) ⟨1, one_mem _, mul_one _⟩ (fun x a => ⟨_, matrix_linear_mem_lem_2812 (x := -x) (by
    rw [PureShimura.L.matrix_linear_eq_lem_11984]; exact a.neg), by rw [PureShimura.L.matrix_linear_eq_lem_11984]; exact a.exp_mul_exp_neg_self⟩) (fun a b _ _ ⟨v, m, e⟩ ⟨w, m', e'⟩ =>
    ⟨w * v, mul_mem m' m, by rw [mul_assoc, ← mul_assoc b, e', one_mul, e]⟩) h
theorem matrix_linear_mem_lem_1250 (h : u ∈ U L K) (h' : g * u ∈ U L K) : g ∈ U L K :=
  let ⟨v, m, e⟩ := matrix_linear_exists_lem_590 h; by simpa only [mul_assoc, e, mul_one] using mul_mem h' m
theorem matrix_linear_mem_lem_1934 (f : K →+* K') (h : u ∈ U L K) : u.map f ∈ U L K' :=
  matrix_linear_prop_lem_1798 (P := fun u => f.mapMatrix u ∈ U L K') (by rw [map_one]; exact one_mem _) (fun x a => by
    have b := a.map f.mapMatrix
    rw [a.map_exp]
    rw [f.mapMatrix_apply, matrix_sum_eq_lem_132] at b ⊢
    exact matrix_linear_mem_lem_2812 b) (fun _ _ _ _ a b => by rw [map_mul]; exact mul_mem a b) h
theorem matrix_linear_exists_of_matrix_lem_50 {W : Matrix (Fin m) (Fin n) K} {f : IsPolynomialRingsEqPred490 n K → IsPolynomialRingsEqPred490 m K} (e : ∀ x, IsNilpotent (ad L K x) →
    IsNilpotent (ad L' K (f x)) ∧ W * ad L K x = ad L' K (f x) * W) (h : u ∈ U L K) : ∃ v ∈ U L' K, W * u = v * W :=
  matrix_linear_prop_lem_1798 (P := fun u => ∃ v ∈ U L' K, W * u = v * W) ⟨1, one_mem _, by simp⟩ (fun x a => ⟨_, matrix_linear_mem_lem_2812 (e x a).1,
    artin_galois_eq_of_matrix_lem_90 a (e x a).1 (e x a).2⟩) (fun a b _ _ ⟨v, m, e⟩ ⟨w, m', e'⟩ => ⟨v * w, mul_mem m m', by
      rw [← Matrix.mul_assoc, e, Matrix.mul_assoc, e', Matrix.mul_assoc]⟩) h
theorem matrix_linear_exists_of_matrix_lem_22 {W : Matrix (Fin m) (Fin n) K} {S : Matrix (Fin n) (Fin m) K} (i : W * S = 1)
    (e : ∀ x, W * ad L K x = ad L' K (W *ᵥ x) * W) (h : u ∈ U L K) : ∃ v ∈ U L' K, W * u = v * W :=
  matrix_linear_exists_of_matrix_lem_50 (fun x ⟨k, a⟩ => ⟨⟨k, by
    rw [← Matrix.mul_one (_ ^ k), ← i, ← Matrix.mul_assoc, ← matrix_abs_eq_lem_58 (e x), a, Matrix.mul_zero, Matrix.zero_mul]⟩, e x⟩) h
theorem matrix_linear_eq_lem_2502 (c : ε ∈ coeff_eq_lem_6 L K) (h : u ∈ U L K) : ε * u = u * ε :=
  matrix_linear_prop_lem_1798 (P := fun u => ε * u = u * ε) (by simp) (fun x a => artin_galois_eq_of_matrix_lem_90 a a (mvpoly_poly_eq_lem_914.1 c x))
    (fun a b _ _ e e' => by rw [← mul_assoc, e, mul_assoc, e', mul_assoc]) h
theorem matrix_linear_exists_lem_902 (c : ε ∈ coeff_eq_lem_6 L K) (i : ε * ε = ε) (h : u ∈ U L K) : ∃ v ∈ U L K, ε * v = ε * u ∧ (1 - ε) * v = 1 - ε :=
  matrix_linear_prop_lem_1798 (P := fun u => ∃ v ∈ U L K, ε * v = ε * u ∧ (1 - ε) * v = 1 - ε) ⟨1, one_mem _, rfl, mul_one _⟩ (fun x a => by
    have b : IsNilpotent (ad L K (ε *ᵥ x)) := by rw [submodule_matrix_mem_lem_6 c]; exact Commute.isNilpotent_mul_left (mvpoly_poly_eq_lem_914.1 c x) a
    refine ⟨_, matrix_linear_mem_lem_2812 b, (artin_galois_eq_of_matrix_lem_90 b a ?_).trans (matrix_linear_eq_lem_2502 c (matrix_linear_mem_lem_2812 a)).symm, (artin_galois_eq_of_matrix_lem_90 b .zero ?_).trans (by rw [exp_zero, one_mul])⟩
    · rw [submodule_matrix_mem_lem_6 c, ← mul_assoc, i, mvpoly_poly_eq_lem_914.1 c]
    · rw [submodule_matrix_mem_lem_6 c, ← mul_assoc, sub_mul, i, one_mul, sub_self, zero_mul, zero_mul])
    (fun a b m _ ⟨v, v1, v2, v3⟩ ⟨w, abelianHeightsDef_260, complexAnalyticDef_38, complexAnalyticDef_128⟩ => ⟨v * w, mul_mem v1 abelianHeightsDef_260, by
      rw [← mul_assoc, v2, matrix_linear_eq_lem_2502 c m, mul_assoc, complexAnalyticDef_38, ← mul_assoc, ← matrix_linear_eq_lem_2502 c m, mul_assoc], by rw [← mul_assoc, v3, complexAnalyticDef_128]⟩) h

theorem det_ne_zero_lem_172 (h : (matrix_linear_mem_lem_2370 L ℚ).det ≠ 0) : (matrix_linear_mem_lem_2370 L K).det ≠ 0 := by
  have e : ∀ (S : Type) [CommRing S], (matrix_linear_mem_lem_2370 L S).det = ((matrix_linear_mem_lem_2370 L ℤ).det : ℤ) := fun S _ => (Int.cast_det (matrix_linear_mem_lem_2370 L ℤ)).symm
  rw [e] at h ⊢
  exact Int.cast_ne_zero.2 (Int.cast_ne_zero.1 h)
theorem tot_deg_ne_zero_lem_2 (h : (matrix_linear_mem_lem_2370 L ℚ).det ≠ 0) {δ : CoreArithmeticNs1920 n K} (d : ∀ x, ad L K (δ *ᵥ x) = δ * ad L K x - ad L K x * δ) : ∃ y, δ = ad L K y := by
  have u := (det_ne_zero_lem_172 (K := K) h).isUnit
  let φ : IsPolynomialRingsEqPred490 n K →ₗ[K] K := traceLinearMap _ K K ∘ₗ LinearMap.mulRight K δ ∘ₗ PureShimura.L.matrixDef_478 L K
  obtain ⟨y, e⟩ : ∃ y, ∀ x, x ⬝ᵥ matrix_linear_mem_lem_2370 L K *ᵥ y = (ad L K x * δ).trace := ⟨(matrix_linear_mem_lem_2370 L K)⁻¹ *ᵥ fun i => φ (Pi.single i 1), fun x => by
    rw [mulVec_mulVec, mul_nonsing_inv _ u, one_mulVec]
    exact ((congrArg φ (pi_eq_sum_univ' x)).trans (by simp only [map_sum, _root_.map_smul]; rfl)).symm⟩
  refine ⟨y, ((isUnit_iff_isUnit_det _).2 u).mul_left_cancel (PureShimura.L.mvpoly_poly_coeff_eq_lem_76 fun a b => ?_)⟩
  have := e (ad L K b *ᵥ a)
  rw [PureShimura.L.matrix_linear_eq_lem_12614, PureShimura.L.matrix_linear_eq_lem_4996] at this
  rw [← mulVec_mulVec, ← mulVec_mulVec, PureShimura.L.matrix_linear_eq_lem_12614, PureShimura.L.matrix_linear_eq_lem_12614, d, PureShimura.L.matrix_linear_eq_lem_4996]
  simp only [mul_sub, sub_mul, trace_sub, ← mul_assoc, trace_mul_cycle (ad L K a) _ (ad L K b)] at this ⊢
  exact this.symm

theorem SchemesCurvesStruct118 (h : (matrix_linear_mem_lem_2370 L ℚ).det ≠ 0) (h' : (matrix_linear_mem_lem_2370 L' ℚ).det ≠ 0) {E : Matrix (Fin m) (Fin n) K} (r : E.rank = m)
    (e : ∀ x, E * ad L K x = ad L' K (E *ᵥ x) * E) : ∃ S : Matrix (Fin n) (Fin m) K, E * S = 1 ∧
      (∀ x, ad L K x * S = S * ad L' K (E *ᵥ x)) ∧ ∀ a, ad L K (S *ᵥ a) = S * ad L' K a * E := by
  have u := (det_ne_zero_lem_172 (K := K) h).isUnit
  have u' := (isUnit_iff_isUnit_det _).2 (det_ne_zero_lem_172 (K := K) h').isUnit
  have sj : Function.Surjective E.mulVec := (LinearMap.range_eq_top (f := E.mulVecLin)).1
    (Submodule.eq_top_of_finrank_eq (r.trans (Module.finrank_fin_fun K).symm))
  obtain ⟨S, hS⟩ : ∃ S, matrix_linear_mem_lem_2370 L K * S = Eᵀ * matrix_linear_mem_lem_2370 L' K := ⟨_, mul_nonsing_inv_cancel_left _ _ u⟩
  have a1 : ∀ x, ad L K x * S = S * ad L' K (E *ᵥ x) := fun x => by
    rw [← nonsing_inv_mul_cancel_left _ (ad L K x * S) u, ← nonsing_inv_mul_cancel_left _ (S * _) u, ← Matrix.mul_assoc (matrix_linear_mem_lem_2370 L K),
      ← Matrix.mul_assoc (matrix_linear_mem_lem_2370 L K), hS, ← neg_neg (matrix_linear_mem_lem_2370 L K * _), ← PureShimura.L.matrix_linear_eq_lem_290, Matrix.neg_mul, Matrix.mul_assoc (ad L K x)ᵀ, hS,
      ← Matrix.mul_assoc (ad L K x)ᵀ, ← transpose_mul, e, transpose_mul, Matrix.mul_assoc Eᵀ, PureShimura.L.matrix_linear_eq_lem_290, Matrix.mul_neg Eᵀ, neg_neg,
      Matrix.mul_assoc Eᵀ]
  have a2 : ∀ a, ad L K (S *ᵥ a) = S * ad L' K a * E := fun a => ext_iff_mulVec.2 fun x => by
    rw [PureShimura.L.matrix_eq_lem_1910, mulVec_mulVec, a1, ← mulVec_mulVec, PureShimura.L.matrix_eq_lem_1910, mulVec_neg, neg_neg, ← mulVec_mulVec, ← mulVec_mulVec]
  have c : E * S ∈ coeff_eq_lem_6 L' K := mvpoly_poly_eq_lem_914.2 fun b => by
    obtain ⟨x, rfl⟩ := sj b
    rw [Matrix.mul_assoc, ← a1, ← Matrix.mul_assoc, e, Matrix.mul_assoc]
  refine ⟨S, u'.mul_left_cancel (PureShimura.L.mvpoly_poly_coeff_eq_lem_76 fun b a => ?_), a1, a2⟩
  obtain ⟨x, rfl⟩ := sj b
  have k := PureShimura.L.matrix_linear_eq_lem_12614 (L := L) x (S *ᵥ a)
  rw [mulVec_mulVec, hS, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, a2, ← Matrix.mul_assoc, trace_mul_comm,
    ← Matrix.mul_assoc, e, Matrix.mul_assoc, ← Matrix.mul_assoc E, ← submodule_matrix_mem_lem_6 c, ← PureShimura.L.matrix_linear_eq_lem_12614] at k
  rw [mul_one, k, mulVec_mulVec]

omit [CharZero K] in
theorem poly_abs_eq_lem_6 {μ : K} {v : IsPolynomialRingsEqPred490 n K} (h : s *ᵥ v = μ • v) (P : Polynomial K) : Polynomial.aeval s P *ᵥ v = P.eval μ • v := by
  induction P using Polynomial.induction_on with
  | C a => rw [Polynomial.aeval_C, Polynomial.eval_C, Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec]
  | add p q a b => rw [map_add, add_mulVec, a, b, Polynomial.eval_add, add_smul]
  | monomial k a e => rw [pow_succ, ← mul_assoc, map_mul, Polynomial.aeval_X, ← mulVec_mulVec, h, mulVec_smul, e,
      Polynomial.eval_mul_X, mul_smul, smul_comm]
def PolynomialRingsNs1928 (s : CoreArithmeticNs1920 n K) : Set K := {μ | ∃ v, v ≠ 0 ∧ s *ᵥ v = μ • v}
omit [CharZero K] in
theorem polynomial_rings_eq_lem_3774 : (PolynomialRingsNs1928 s).Finite := (Module.End.finite_hasEigenvalue s.mulVecLin).subset fun _ ⟨_, a, b⟩ =>
  Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.2 b, a⟩
abbrev PolynomialRingsNs64 (s : CoreArithmeticNs1920 n K) : Prop := ⨆ μ, Module.End.eigenspace s.mulVecLin μ = ⊤
omit [CharZero K] in
theorem matrix_linear_eq_lem_1640 (t : PolynomialRingsNs64 s) {W : Type} [AddCommGroup W] [Module K W] {f f' : IsPolynomialRingsEqPred490 n K →ₗ[K] W}
    (h : ∀ (μ : K) v, v ≠ 0 → s *ᵥ v = μ • v → f v = f' v) (v : IsPolynomialRingsEqPred490 n K) : f v = f' v :=
  (show ⊤ ≤ LinearMap.eqLocus f f' from t.ge.trans (iSup_le fun μ v m => by
    by_cases z : v = 0
    exacts [z ▸ zero_mem _, h μ v z (Module.End.mem_eigenspace_iff.1 m)])) Submodule.mem_top
omit [CharZero K] in
theorem matrix_linear_eq_lem_6996 (t : PolynomialRingsNs64 s) {A B : CoreArithmeticNs1920 n K} (h : ∀ (μ : K) v, v ≠ 0 → s *ᵥ v = μ • v → A *ᵥ v = B *ᵥ v) : A = B :=
  ext_iff_mulVec.2 (matrix_linear_eq_lem_1640 t (f := A.mulVecLin) (f' := B.mulVecLin) h)

theorem matrix_linear_eq_zero_lem_1402 {l : ℕ} {H : PolynomialRingsNs1684.ArtinGaloisNs1828 n l} (σ : MatrixLinearNs1452.Std H) (Ψ) : MatrixLinearNs1452.U H (⊤ : Subring K) Ψ ≤ U H.L K := by
  refine Submonoid.closure_le.2 ?_
  · rintro _ ⟨i, o, -, a, -, rfl⟩
    have c : ad H.L K (a • Pi.single i 1) ^ 3 = 0 := by
      rw [PureShimura.L.matrix_linear_eq_zero_lem_1314, smul_pow, (σ.tac_step_4 le_rfl (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)).isUnit).convexMeasureDef_696 i o, smul_zero]
    refine Set.mem_of_eq_of_mem ?_ (matrix_linear_mem_lem_2812 ⟨3, c⟩)
    rw [exp_eq_sum c, PureShimura.L.matrix_linear_eq_zero_lem_1314, MatrixLinearNs1452.x, Ring.inverse_eq_inv, mul_smul, ← smul_pow]
    simp [Finset.sum_range_succ, ← Rat.cast_smul_eq_qsmul K]

variable [IsAlgClosed K] (artin_galois_exists_lem_268 : AbelianHeightsStruct196) (hk : (matrix_linear_mem_lem_2370 L ℚ).det ≠ 0)
include artin_galois_exists_lem_268 hk
theorem tor (a : MatrixLinearNs2814 L s) (t : PolynomialRingsNs64 s) (φ : K → ℤ) (hφ : ∀ μ ∈ PolynomialRingsNs1928 s, ∀ ν ∈ PolynomialRingsNs1928 s, φ (μ * ν) = φ μ + φ ν) {z : K} (z0 : z ≠ 0) :
    ∃ τ ∈ U L K, ∀ (μ : K) v, s *ᵥ v = μ • v → τ *ᵥ v = z ^ φ μ • v := by
  classical
  obtain ⟨δ, hδ⟩ : ∃ δ : CoreArithmeticNs1920 n K, ∀ (μ : K) v, s *ᵥ v = μ • v → δ *ᵥ v = (φ μ : K) • v := ⟨_, fun μ v h => by
    by_cases o : v = 0
    · rw [o, mulVec_zero, smul_zero]
    · exact (poly_abs_eq_lem_6 h (Lagrange.interpolate (polynomial_rings_eq_lem_3774 (s := s)).toFinset id fun μ => (φ μ : K))).trans (congrArg (· • v)
        (Lagrange.eval_interpolate_at_node _ (Set.injOn_id _) (polynomial_rings_eq_lem_3774.mem_toFinset.2 ⟨v, o, h⟩)))⟩
  obtain ⟨y, rfl⟩ := tot_deg_ne_zero_lem_2 hk (δ := δ) (matrix_linear_eq_lem_1640 t (f := PureShimura.L.matrixDef_478 L K ∘ₗ δ.mulVecLin)
    (f' := (LinearMap.mulLeft K δ - LinearMap.mulRight K δ) ∘ₗ PureShimura.L.matrixDef_478 L K) fun μ v o h => matrix_linear_eq_lem_6996 t fun ν w o' h' => by
      show ad L K (δ *ᵥ v) *ᵥ w = (δ * ad L K v - ad L K v * δ) *ᵥ w
      rw [sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, hδ μ v h, hδ ν w h', hδ (μ * ν) _ (by
        rw [a.matrix_linear_le_of_matrix_lem_2, h, h', PureShimura.L.matrix_linear_eq_zero_lem_1314, smul_mulVec, mulVec_smul, mul_smul]), hφ μ ⟨v, o, h⟩ ν ⟨w, o', h'⟩, PureShimura.L.matrix_linear_eq_zero_lem_1314, smul_mulVec,
        mulVec_smul, Int.cast_add, add_smul, add_sub_cancel_right])
  obtain ⟨c, c0, hc⟩ := artin_galois_exists_lem_268 n L hk
  obtain ⟨r, rfl⟩ := IsAlgClosed.exists_pow_nat_eq z c0
  obtain ⟨τ, m, hτ⟩ := hc K y r (ne_zero_pow c0.ne' z0) ⟨(polynomial_rings_eq_lem_3774 (s := s)).toFinset.image φ, matrix_linear_eq_lem_6996 t fun μ v o h => by
    rw [← Polynomial.aeval_map_algebraMap K, poly_abs_eq_lem_6 (hδ μ v h), zero_mulVec, Polynomial.map_prod, Polynomial.eval_prod,
      Finset.prod_eq_zero (Finset.mem_image_of_mem φ (polynomial_rings_eq_lem_3774.mem_toFinset.2 ⟨v, o, h⟩)) (by simp), zero_smul]⟩
  exact ⟨τ, m, fun μ v h => by rw [hτ v _ (hδ μ v h), _root_.zpow_mul, _root_.zpow_natCast]⟩

theorem ncard_supp_eq_zero_of_lin_indep_lem (a : MatrixLinearNs2814 L s) (t : PolynomialRingsNs64 s) (Γ : Subgroup Kˣ) [IsMulTorsionFree Γ] (h : ∀ μ ∈ PolynomialRingsNs1928 s, ∃ γ : Γ, γ.1.1 = μ) : s ∈ U L K := by
  classical
  let w : Additive Γ → K := fun γ => γ.toMul.1.1
  have mvpolyPolyAbsDef_78 : Function.Injective w := fun _ _ e => Additive.toMul.injective (Subtype.ext (Units.ext e))
  let M := Submodule.span ℤ (w ⁻¹' PolynomialRingsNs1928 s)
  haveI : Module.Finite ℤ M := .span_of_finite ℤ (polynomial_rings_eq_lem_3774.preimage mvpolyPolyAbsDef_78.injOn)
  have b := Module.Free.chooseBasis ℤ M
  have e : ∀ j (x : M), Function.extend (fun x : M => w x) (b.coord j) 0 (w x) = b.coord j x := fun j =>
    (mvpolyPolyAbsDef_78.comp Subtype.val_injective).extend_apply _ _
  have k : ∀ μ ∈ PolynomialRingsNs1928 s, ∃ x : M, w x = μ := fun μ m => let ⟨γ, e⟩ := h μ m
    ⟨⟨.ofMul γ, Submodule.subset_span (show w (.ofMul γ) ∈ PolynomialRingsNs1928 s from Set.mem_of_eq_of_mem e m)⟩, e⟩
  have l : ∀ T : Finset _, ∃ τ ∈ U L K, ∀ (x : M) v, s *ᵥ v = w x • v → τ *ᵥ v = w (∑ j ∈ T, b.repr x j • b j : M) • v := fun T => by
    induction T using Finset.cons_induction with
    | empty => exact ⟨1, one_mem _, fun x v _ => (one_mulVec v).trans (one_smul K v).symm⟩
    | cons j T m ih =>
      obtain ⟨τ, t1, t2⟩ := ih
      obtain ⟨τ', matrix_linear_le_lem_2088, matrix_linear_lt_lem_352⟩ := tor artin_galois_exists_lem_268 hk a t (Function.extend (fun x : M => w x) (b.coord j) 0) (fun μ m ν m' => by
        obtain ⟨x, rfl⟩ := k μ m
        obtain ⟨y, rfl⟩ := k ν m'
        rw [e, e, ← map_add, ← e]
        rfl) (z := w (b j)) (Units.ne_zero _)
      refine ⟨τ * τ', mul_mem t1 matrix_linear_le_lem_2088, fun x v o => ?_⟩
      rw [← mulVec_mulVec, matrix_linear_lt_lem_352 _ v o, mulVec_smul, t2 x v o, e, smul_smul, Finset.sum_cons]
      exact congrArg (fun c => (c * _) • v) (Units.val_zpow_eq_zpow_val _ _).symm
  obtain ⟨τ, m, hτ⟩ := l Finset.univ
  rwa [matrix_linear_eq_lem_6996 t (A := s) (B := τ) fun μ v o c => by
    obtain ⟨x, rfl⟩ := k μ ⟨v, o, c⟩
    rw [hτ x v c, b.sum_repr, c]]

omit hk in
theorem core_arithmetic_le_lem_1050 {l : ℕ} {H : PolynomialRingsNs1684.ArtinGaloisNs1828 n l} (σ : MatrixLinearNs1452.Std H) : MatrixLinearNs1452.G H ⊤ (⊤ : Subring K) ≤ U H.L K := by
  refine sup_le (Submonoid.closure_le.2 ?_) (matrix_linear_eq_zero_lem_1402 σ _)
  · rintro _ ⟨ν, z, -, -, rfl⟩
    have mvpolyPolyAbsDef_78 : Function.Injective fun k : ℤ => (2 : K) ^ k := fun a b e => zpow_right_injective₀ (a := (2 : ℚ)) two_pos (by norm_num)
      (Rat.cast_injective (α := K) (by simpa using e))
    have d : ∀ (z : Kˣ) i, H.tensorPower ν z *ᵥ Pi.single i 1 = z.1 ^ (H.wt i ⬝ᵥ ν) • (Pi.single i 1 : IsPolynomialRingsEqPred490 n K) := fun z i => by
      rw [PolynomialRingsNs1684.ArtinGaloisNs1828.tensorPower, diagonal_mulVec_single, ← Pi.single_smul', Units.val_zpow_eq_zpow_val, smul_eq_mul]
    have k : ∀ μ ∈ PolynomialRingsNs1928 (H.tensorPower ν (Units.mk0 (2 : K) two_ne_zero)), ∃ k : ℤ, (2 : K) ^ k = μ := fun μ ⟨v, o, e⟩ =>
      let ⟨i, c⟩ := Function.ne_iff.1 o
      ⟨_, (Units.val_zpow_eq_zpow_val (Units.mk0 (2 : K) two_ne_zero) _).symm.trans
        (mul_right_cancel₀ c ((mulVec_diagonal _ _ i).symm.trans (congrFun e i)))⟩
    obtain ⟨τ, m, hτ⟩ := tor artin_galois_exists_lem_268 σ.matrix_linear_mem_lem_2370 (MatrixLinearNs1452.matrix_linear_eq_lem_12336 ν (Units.mk0 (2 : K) two_ne_zero)) (eq_top_iff.2 ((Pi.basisFun K _).span_eq.ge.trans
      (Submodule.span_le.2 (by
        rintro _ ⟨i, rfl⟩
        rw [Pi.basisFun_apply]
        exact Submodule.mem_iSup_of_mem _ (Module.End.mem_eigenspace_iff.2 (d _ i))))))
      (Function.extend (fun k : ℤ => (2 : K) ^ k) id 0) (fun μ m ν m' => by
        obtain ⟨a, rfl⟩ := k μ m
        obtain ⟨b, rfl⟩ := k ν m'
        rw [← zpow_add₀ two_ne_zero, mvpolyPolyAbsDef_78.extend_apply, mvpolyPolyAbsDef_78.extend_apply, mvpolyPolyAbsDef_78.extend_apply]
        rfl) z.ne_zero
    rwa [ext_of_mulVec_single (M := H.tensorPower ν z) (N := τ) fun i => by rw [hτ _ _ (d _ i), d, Units.val_mk0, mvpolyPolyAbsDef_78.extend_apply]; rfl]

end PureShimura.CoreArithmeticNs1734.B
