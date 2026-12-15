import Proofs.MatrixLinear.CoreArithmeticNs2568AbsLe1148
import Proofs.ArtinGalois.CoreArithmeticNs2568MatrixLinearNs932

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs2568.MatrixLinearNs1282
open Matrix Polynomial
open L (MatrixLinearNs2814)

section
variable {R S φ : Type} [CommRing R] [CommRing S] [FunLike φ R S] [RingHomClass φ R S] (f : φ) {n : ℕ} {L : MatrixMatrixSumStruct n} {a b c : Type}
theorem matrix_linear_eq_lem_120 [Fintype b] (A : Matrix a b R) (x : b → R) : f ∘ (A *ᵥ x) = A.map f *ᵥ (f ∘ x) :=
  funext fun i => by simp [mulVec, dotProduct, map_sum]
theorem complexAnalyticDef_6 [Fintype b] (A : Matrix a b R) (B : Matrix b c R) : (A * B).map f = A.map f * B.map f := Matrix.map_mul
theorem val_eq_lem_8 (x : IsPolynomialRingsEqPred490 n R) : (ad L R x).map f = ad L S (f ∘ x) := by ext i j; simp [ad, Matrix.sum_apply, map_sum]
theorem matrix_eq_lem_1062 : (matrix_linear_mem_lem_2370 L R).map f = matrix_linear_mem_lem_2370 L S := by ext i j; simp [matrix_linear_mem_lem_2370]
theorem matrixSumMatrixDef_20 (A B : Matrix a b R) : (A - B).map f = A.map f - B.map f := by ext i j; simp
theorem matrix_abs_lt_lem_2 : (0 : Matrix a b R).map f = 0 := by ext i j; simp
theorem prod_eq_lem_6 : (1 : CoreArithmeticNs1920 n R).map f = 1 := Matrix.map_one _ (map_zero f) (map_one f)
theorem IsArtinGaloisIffPred126 (x y : a → R) : f ∘ (x - y) = f ∘ x - f ∘ y := by ext i; simp
theorem matrix_linear_eq_lem_172 (x y : a → R) : f ∘ (x + y) = f ∘ x + f ∘ y := by ext i; simp
theorem submodule_mem_lem_406 (t : R) (x : a → R) : f ∘ (t • x) = f t • f ∘ x := by ext i; simp
theorem artin_galois_eq_zero_lem : f ∘ (0 : a → R) = 0 := by ext i; simp
theorem val_eq_lem_92 (i : Fin n) : f ∘ (Pi.single i 1 : IsPolynomialRingsEqPred490 n R) = Pi.single i 1 := by
  ext j; by_cases h : j = i <;> simp [h]
theorem matrix_linear_prop_of_mvpoly_poly_lem_16 (P : IsPolynomialRingsEqPred490 n R → Prop) (z : P 0) (ad : ∀ x y, P x → P y → P (x + y)) (s : ∀ i (t : R), P (t • Pi.single i 1)) (x : IsPolynomialRingsEqPred490 n R) :
    P x := by
  rw [pi_eq_sum_univ' x]; exact Finset.sum_induction _ P ad z fun i _ => s i _
theorem artin_galois_eq_lem_9362 {g : CoreArithmeticNs1920 n R} (h : MatrixLinearNs2814 L g) : MatrixLinearNs2814 L (g.map f) := matrix_linear_prop_of_mvpoly_poly_lem_16 _ (by simp [PureShimura.L.sum_eq_zero_lem_176]) (fun x y p q => by
    rw [mulVec_add, PureShimura.L.matrix_linear_eq_lem_7480, PureShimura.L.matrix_linear_eq_lem_7480, mul_add, add_mul, p, q]) fun i t => by
  rw [mulVec_smul, PureShimura.L.matrix_linear_eq_zero_lem_1314, PureShimura.L.matrix_linear_eq_zero_lem_1314, Matrix.mul_smul, Matrix.smul_mul, ← val_eq_lem_92 f, ← matrix_linear_eq_lem_120, ← val_eq_lem_8, ← val_eq_lem_8, ← complexAnalyticDef_6, ← complexAnalyticDef_6, h]
theorem absDef_436 {𝕜 : Type} [CommRing 𝕜] [Algebra 𝕜 R] {m : ℕ} {A : Matrix (Fin m) (Fin n) R} {M : CoreArithmeticNs1920 n R} {N : CoreArithmeticNs1920 m R}
    (h : A * M = N * A) (p : 𝕜[X]) : A * aeval M p = aeval N p * A := by
  refine Polynomial.induction_on p (fun a => ?_) (fun p q hp hq => ?_) (fun k a ih => ?_)
  · simp [Algebra.algebraMap_eq_smul_one]
  · rw [map_add, map_add, Matrix.mul_add, Matrix.add_mul, hp, hq]
  · rw [pow_succ, ← mul_assoc, map_mul (aeval M), map_mul (aeval N), aeval_X, aeval_X, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, h,
      Matrix.mul_assoc]
theorem arithmeticAction {A : CoreArithmeticNs1920 n R} {μ : R} {y : IsPolynomialRingsEqPred490 n R} (hy : A *ᵥ y = μ • y) (p : R[X]) : aeval A p *ᵥ y = p.eval μ • y := by
  refine Polynomial.induction_on p (fun a => ?_) (fun p q hp hq => ?_) (fun k a ih => ?_)
  · simp [Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec]
  · rw [map_add, eval_add, add_mulVec, hp, hq, add_smul]
  · rw [pow_succ, ← mul_assoc, map_mul, aeval_X, ← mulVec_mulVec, hy, mulVec_smul, ih, eval_mul (q := X), eval_X, smul_smul, mul_comm]
theorem matrix_eq_lem_776 [Fintype b] [DecidableEq b] {A B : Matrix a b R} (h : ∀ y, A *ᵥ y = B *ᵥ y) : A = B := by
  ext i j; simpa using congrFun (h (Pi.single j 1)) i
end

section
variable {n : ℕ} {L : MatrixMatrixSumStruct n} {K K' φ : Type} [Field K] [Field K'] [FunLike φ K K'] [RingHomClass φ K K'] (f : φ) {v : Val K}
  {g : GL (Fin n) K} {a b : Type}
theorem artin_galois_mem_lem_416 {x y : a → K} (h : f ∘ x = f ∘ y) : x = y := funext fun i => (f : K →+* K').injective (congrFun h i)
theorem matrix_iff_lem_90 {A B : Matrix a b K} (h : A.map f = B.map f) : A = B :=
  Matrix.ext fun i j => (f : K →+* K').injective (congrFun (congrFun h i) j)
theorem combinatorics_graph_iff_lem_98 {S : Set (CoreArithmeticNs1920 n K)} : g ∈ sum_iff_lem S ↔ ∀ z ∈ S, z * g.1 = g.1 * z := (Submonoid.mem_units_iff _ _).trans
  ⟨fun h => Submonoid.mem_centralizer_iff.1 h.1, fun h => ⟨Submonoid.mem_centralizer_iff.2 h,
    Submonoid.mem_centralizer_iff.2 fun z m => Commute.units_inv_right (h z m)⟩⟩
theorem matrix_linear_iff_lem_714 {z : CoreArithmeticNs1920 n K} : g ∈ sum_iff_lem {z} ↔ z * g.1 = g.1 * z := by simp [combinatorics_graph_iff_lem_98]
theorem artin_galois_iff_lem_228 {x : IsPolynomialRingsEqPred490 n K} : g ∈ abs_exists_lem x ↔ g.1 *ᵥ x = x := (Submonoid.mem_units_iff _ _).trans ⟨fun h => h.1, fun h => ⟨h, by
  change g⁻¹.1 *ᵥ x = x
  conv_lhs => rw [← h, mulVec_mulVec, Units.inv_mul, one_mulVec]⟩⟩
theorem submodule_iff_lem_66 : g ∈ G L K ↔ MatrixLinearNs2814 L g.1 ∧ ∀ z ∈ cen L K, z * g.1 = g.1 * z := Subgroup.mem_inf.trans (and_congr
  ((Submonoid.mem_units_iff _ _).trans ⟨fun h => h.1, fun h => ⟨h, h.core_arithmetic_eq_lem_90 g.mul_inv⟩⟩) combinatorics_graph_iff_lem_98)
theorem polynomial_rings_eq_of_mvpoly_poly_lem_762 {z : CoreArithmeticNs1920 n K} (h : z ∈ cen L K) : z.map f ∈ cen L K' := matrix_linear_prop_of_mvpoly_poly_lem_16 _ (by simp [PureShimura.L.sum_eq_zero_lem_176]) (fun x y p q => by
    rw [PureShimura.L.matrix_linear_eq_lem_7480, mul_add, add_mul, p, q]) fun i t => by
  rw [PureShimura.L.matrix_linear_eq_zero_lem_1314, Matrix.mul_smul, Matrix.smul_mul, ← val_eq_lem_92 f, ← val_eq_lem_8, ← complexAnalyticDef_6, ← complexAnalyticDef_6, h]
theorem matrix_linear_mem_lem_628 (f : K →+* K') {A : CoreArithmeticNs1920 n K} (h : ∀ z ∈ cen L K, z * A = A * z) : ∀ z ∈ cen L K', z * A.map f = A.map f * z := by
  intro z m
  letI := f.toAlgebra
  have p (μ : K' →ₗ[K] K) (B : CoreArithmeticNs1920 n K) : (z * B.map f).map μ = z.map μ * B ∧ (B.map f * z).map μ = B * z.map μ := by
    have e (s : K) (t : K') : μ (f s * t) = s * μ t := μ.map_smul s t
    constructor <;> ext i j <;> simp only [map_apply, Matrix.mul_apply, map_sum]
    · exact Finset.sum_congr rfl fun k _ => by rw [mul_comm, e, mul_comm]
    · exact Finset.sum_congr rfl fun k _ => e _ _
  ext i j
  refine sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff K _).1 fun μ => ?_)
  have := h (z.map μ) fun x => by rw [← (p μ _).1, ← (p μ _).2, val_eq_lem_8, m]
  rw [← (p μ _).1, ← (p μ _).2] at this
  rw [map_sub]; exact sub_eq_zero.2 (congrFun (congrFun this i) j)
theorem matrix_linear_mem_lem_1398 (f : K →+* K') (h : g ∈ G L K) : GeneralLinearGroup.map f g ∈ G L K' :=
  submodule_iff_lem_66.2 ⟨artin_galois_eq_lem_9362 f (submodule_iff_lem_66.1 h).1, matrix_linear_mem_lem_628 f (submodule_iff_lem_66.1 h).2⟩
theorem cont_eq_lem_42 {z : CoreArithmeticNs1920 n K} (hz : z ∈ cen L K) (a : IsPolynomialRingsEqPred490 n K) : ad L K (z *ᵥ a) = z * ad L K a := matrix_eq_lem_776 fun y => by
  rw [PureShimura.L.matrix_eq_lem_1910, mulVec_mulVec, ← hz y, ← mulVec_mulVec, PureShimura.L.matrix_eq_lem_1910 y a, mulVec_neg, neg_neg, mulVec_mulVec]
theorem matrix_linear_iff_lem_858 {z : CoreArithmeticNs1920 n K} (hz : z ∈ cen L K) : zᵀ * matrix_linear_mem_lem_2370 L K = matrix_linear_mem_lem_2370 L K * z := PureShimura.L.mvpoly_poly_coeff_eq_lem_76 fun x y => by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec x, vecMul_transpose, PureShimura.L.matrix_linear_eq_lem_12614, PureShimura.L.matrix_linear_eq_lem_12614, cont_eq_lem_42 hz, cont_eq_lem_42 hz, hz x, mul_assoc]
theorem matrix_linear_iff_lem_1094 {h y : IsPolynomialRingsEqPred490 n K} {i : ℤ} : y ∈ wt L h i ↔ ad L K h *ᵥ y = (i : K) • y := by
  simp [wt, Module.End.mem_eigenspace_iff]
theorem submodule_le_lem_150 {h y : IsPolynomialRingsEqPred490 n K} {i j : ℤ} (hj : j ≤ i) (hy : y ∈ wt L h j) : y ∈ lo L h i :=
  (le_iSup₂ (f := fun j (_ : j ≤ i) => wt L h j) j hj) hy
theorem matrix_linear_prop_lem_12 {h : IsPolynomialRingsEqPred490 n K} {I : ℤ → Prop} (P : IsPolynomialRingsEqPred490 n K → Prop) (z : P 0) (ad : ∀ x y, P x → P y → P (x + y))
    (w : ∀ j, I j → ∀ y ∈ wt L h j, P y) {y : IsPolynomialRingsEqPred490 n K} (m : y ∈ ⨆ j, ⨆ _ : I j, wt L h j) : P y :=
  Submodule.iSup_induction _ (motive := P) m (fun j x m => Submodule.iSup_induction _ (motive := P) m (w j) z ad) z ad
theorem matrix_linear_eq_of_abs_lem_14 {c : ℕ} {h : IsPolynomialRingsEqPred490 n K} (hz : MatrixLinearNs2588 L c h) (P : IsPolynomialRingsEqPred490 n K → Prop) (z : P 0) (ad : ∀ x y, P x → P y → P (x + y))
    (w : ∀ j ∈ Set.Icc (-c : ℤ) c, ∀ y ∈ wt L h j, P y) (y : IsPolynomialRingsEqPred490 n K) : P y := matrix_linear_prop_lem_12 P z ad w (hz.ge Submodule.mem_top)
theorem matrix_linear_exists_lem_22 {c : ℕ} {h : IsPolynomialRingsEqPred490 n K} (hz : MatrixLinearNs2588 L c h) {A B : Matrix a (Fin n) K}
    (e : ∀ i ∈ Set.Icc (-c : ℤ) c, ∀ y ∈ wt L h i, A *ᵥ y = B *ᵥ y) : A = B :=
  matrix_eq_lem_776 (matrix_linear_eq_of_abs_lem_14 hz _ (by simp) (fun x y p q => by rw [mulVec_add, mulVec_add, p, q]) e)
theorem matrix_linear_eq_lem_10942 {c c' : ℕ} {h : IsPolynomialRingsEqPred490 n K} (hz : MatrixLinearNs2588 L c h) (hc : c ≤ c') : MatrixLinearNs2588 L c' h :=
  top_unique (hz.ge.trans (biSup_mono fun i hi => ⟨by have := hi.1; omega, by have := hi.2; omega⟩))
theorem matrix_linear_mem_lem_306 {h y : IsPolynomialRingsEqPred490 n K} {i : ℤ} : f ∘ y ∈ wt L (f ∘ h) i ↔ y ∈ wt L h i := by
  rw [matrix_linear_iff_lem_1094, matrix_linear_iff_lem_1094, ← val_eq_lem_8, ← matrix_linear_eq_lem_120, ← map_intCast f, ← submodule_mem_lem_406]; exact ⟨artin_galois_mem_lem_416 f, congrArg _⟩
theorem matrix_linear_le_lem_996 {h y : IsPolynomialRingsEqPred490 n K} {i : ℤ} (m : y ∈ lo L h i) : f ∘ y ∈ lo L (f ∘ h) i :=
  matrix_linear_prop_lem_12 (f ∘ · ∈ lo L (f ∘ h) i) (by simp [artin_galois_eq_zero_lem]) (fun x y p q => by simpa only [matrix_linear_eq_lem_172] using add_mem p q)
    (fun _ p _ q => submodule_le_lem_150 p ((matrix_linear_mem_lem_306 f).2 q)) m
theorem matrix_linear_mem_of_matrix_lem_32 {m : ℕ} {L' : MatrixMatrixSumStruct m} {A : Matrix (Fin m) (Fin n) K} {h y : IsPolynomialRingsEqPred490 n K} {h' : IsPolynomialRingsEqPred490 m K} (e : A * ad L K h = ad L' K h' * A)
    {i : ℤ} (p : y ∈ wt L h i) : A *ᵥ y ∈ wt L' h' i := by
  rw [matrix_linear_iff_lem_1094] at *; rw [mulVec_mulVec, ← e, ← mulVec_mulVec, p, mulVec_smul]
theorem matrix_linear_mem_of_matrix_lem_40 {m : ℕ} {L' : MatrixMatrixSumStruct m} {A : Matrix (Fin m) (Fin n) K} {h y : IsPolynomialRingsEqPred490 n K} {h' : IsPolynomialRingsEqPred490 m K} (e : A * ad L K h = ad L' K h' * A)
    {i : ℤ} (p : y ∈ lo L h i) : A *ᵥ y ∈ lo L' h' i :=
  matrix_linear_prop_lem_12 (A *ᵥ · ∈ lo L' h' i) (by simp) (fun x y p q => by simpa only [mulVec_add] using add_mem p q)
    (fun _ p _ q => submodule_le_lem_150 p (matrix_linear_mem_of_matrix_lem_32 e q)) p
theorem matrix_linear_ne_zero_lem_444 {h x y : IsPolynomialRingsEqPred490 n K} {i j : ℤ} (p : x ∈ wt L h i) (q : y ∈ wt L h j) : ad L K x *ᵥ y ∈ wt L h (i + j) := by
  rw [matrix_linear_iff_lem_1094] at *
  rw [mulVec_mulVec, eq_add_of_sub_eq (PureShimura.L.matrix_linear_eq_lem_4996 h x).symm, p, PureShimura.L.matrix_linear_eq_zero_lem_1314, add_mulVec, ← mulVec_mulVec, q, mulVec_smul, smul_mulVec,
    Int.cast_add, add_smul]
theorem combinatorics_graph_le_of_fin_place_lem_2 {z : K} (h : IsIntegral ℤ z) : v.ν z ≤ 1 := by
  obtain ⟨p, m, e⟩ := h
  by_contra c
  rw [not_le] at c
  have c0 := one_pos.trans c
  rw [eval₂_eq_sum_range, Finset.sum_range_succ, m.coeff_natDegree, map_one, one_mul, add_eq_zero_iff_eq_neg] at e
  have := sum_le_lem_10 (v := v) (r := v.ν z ^ p.natDegree / v.ν z) (f := fun i => algebraMap ℤ K (p.coeff i) * z ^ i)
    (Finset.range p.natDegree) (by positivity) fun i hi => by
      rw [map_mul, map_pow, le_div_iff₀ c0, mul_assoc, ← pow_succ]
      exact (mul_le_of_le_one_left (by positivity) (abs_ne_zero_lem_204 v _)).trans (pow_le_pow_right₀ c.le (Finset.mem_range.1 hi))
  rw [e, AbsoluteValue.map_neg, map_pow] at this
  exact this.not_gt (div_lt_self (by positivity) c)

variable [CharZero K] [CharZero K']
def core_arithmetic_eq_zero_lem_70 (s : Finset ℤ) : ℚ[X] := ∏ i ∈ s, (X - C (i : ℚ))
theorem prod_eq_zero_lem_8 (s : Finset ℤ) (μ : K) : aeval μ (core_arithmetic_eq_zero_lem_70 s) = ∏ i ∈ s, (μ - i) := by simp [core_arithmetic_eq_zero_lem_70, map_prod]
theorem abs_eq_zero_lem_156 (h : IsPolynomialRingsEqPred490 n K) (s : Finset ℤ) : ∀ y, aeval (ad L K h) (core_arithmetic_eq_zero_lem_70 s) *ᵥ y = 0 → y ∈ ⨆ i ∈ s, wt L h i := by
  induction s using Finset.induction_on with
  | empty => intro y e; simpa [core_arithmetic_eq_zero_lem_70] using e
  | insert a s ha ih =>
    intro y e
    obtain ⟨Q, hQ⟩ := X_sub_C_dvd_sub_C_eval (a := (a : ℚ)) (p := core_arithmetic_eq_zero_lem_70 s)
    have n0 : (core_arithmetic_eq_zero_lem_70 s).eval (a : ℚ) ≠ 0 := by
      rw [← coe_aeval_eq_eval, prod_eq_zero_lem_8]
      exact Finset.prod_ne_zero_iff.2 fun i m z => ha (Int.cast_injective (sub_eq_zero.1 z) ▸ m)
    rw [show core_arithmetic_eq_zero_lem_70 (insert a s) = (X - C (a : ℚ)) * core_arithmetic_eq_zero_lem_70 s from Finset.prod_insert ha] at e
    rw [Finset.iSup_insert, ← Submodule.smul_mem_iff _ (Rat.cast_ne_zero.2 n0 : (_ : K) ≠ 0), Rat.cast_smul_eq_qsmul, show (core_arithmetic_eq_zero_lem_70 s).eval (a : ℚ) • y = aeval (ad L K h) (core_arithmetic_eq_zero_lem_70 s) *ᵥ y +
      -(aeval (ad L K h) ((X - C (a : ℚ)) * Q) *ᵥ y) by
        rw [← hQ, map_sub, aeval_C, sub_mulVec, Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec]; abel]
    refine Submodule.add_mem_sup (matrix_linear_iff_lem_1094.2 (sub_eq_zero.1 ?_)) (neg_mem (ih _ ?_))
    · rw [← e, map_mul, ← mulVec_mulVec, map_sub, aeval_X, aeval_C, sub_mulVec, Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec,
        Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul]
    · rw [mulVec_mulVec, ← map_mul, show core_arithmetic_eq_zero_lem_70 s * ((X - C (a : ℚ)) * Q) = Q * ((X - C (a : ℚ)) * core_arithmetic_eq_zero_lem_70 s) by ring, map_mul,
        ← mulVec_mulVec, e, mulVec_zero]
theorem matrix_linear_iff_lem_1136 {c : ℕ} {h : IsPolynomialRingsEqPred490 n K} : MatrixLinearNs2588 L c h ↔ aeval (ad L K h) (core_arithmetic_eq_zero_lem_70 (Finset.Icc (-c) c)) = 0 :=
  ⟨fun z => matrix_linear_exists_lem_22 z fun i m y p => by
    rw [matrix_linear_eq_lem_10940 (matrix_linear_iff_lem_1094.1 p), prod_eq_zero_lem_8, Finset.prod_eq_zero (f := fun j : ℤ => (i : K) - j) (Finset.mem_Icc.2 m) (sub_self _), zero_smul, zero_mulVec],
  fun e => top_unique fun y _ => by simpa only [Finset.mem_Icc, Set.mem_Icc] using abs_eq_zero_lem_156 h _ y ((congrArg (· *ᵥ y) e).trans (zero_mulVec y))⟩
theorem poly_eq_lem_54 (A : CoreArithmeticNs1920 n K) (p : ℚ[X]) : (aeval A p).map f = aeval (A.map f) p :=
  (aeval_algHom_apply ((f : K →+* K').mapMatrix : CoreArithmeticNs1920 n K →+* CoreArithmeticNs1920 n K').toRatAlgHom A p).symm
theorem matrix_iff_lem_164 {c : ℕ} {h : IsPolynomialRingsEqPred490 n K} : MatrixLinearNs2588 L c (f ∘ h) ↔ MatrixLinearNs2588 L c h := by
  rw [matrix_linear_iff_lem_1136, matrix_linear_iff_lem_1136, ← val_eq_lem_8, ← poly_eq_lem_54, ← matrix_abs_lt_lem_2 f]; exact ⟨matrix_iff_lem_90 f, congrArg (Matrix.map · f)⟩
theorem matrix_linear_eq_lem_3968 (c : ℕ) : MatrixLinearNs2588 L c (0 : IsPolynomialRingsEqPred490 n K) := top_unique fun y _ =>
  le_biSup (s := Set.Icc (-c : ℤ) c) (wt L (0 : IsPolynomialRingsEqPred490 n K)) (i := 0) (by simp) (matrix_linear_iff_lem_1094.2 (by simp [PureShimura.L.sum_eq_zero_lem_176]))
theorem artin_galois_eq_lem_492 {c : ℕ} {h : IsPolynomialRingsEqPred490 n K} (z : MatrixLinearNs2588 L c h) {M : CoreArithmeticNs1920 n K} {μ : ℤ → K} (e : ∀ i, ∀ y ∈ wt L h i, M *ᵥ y = μ i • y)
    (j : Set.InjOn μ (Set.Icc (-c) c)) (r : ℤ → K) : ∃ p : K[X], ∀ i, ∀ y ∈ wt L h i, aeval M p *ᵥ y = r i • y := by
  classical
  refine ⟨Lagrange.interpolate (Finset.Icc (-c : ℤ) c) μ r, fun i y m => ?_⟩
  by_cases hi : i ∈ Set.Icc (-c : ℤ) c
  · rw [arithmeticAction (e i y m), Lagrange.eval_interpolate_at_node _ (by rwa [Finset.coe_Icc]) (Finset.mem_Icc.2 hi)]
  · simp [matrix_linear_eq_zero_lem_666 L z hi m]
theorem tor {c : ℕ} {x : IsPolynomialRingsEqPred490 n K} (z : MatrixLinearNs2588 L c x) {u : K} (u0 : u ≠ 0) : ∃ t ∈ G L K, (∀ i, ∀ y ∈ wt L x i, t.1 *ᵥ y = u ^ i • y) ∧
    ∀ M, M * ad L K x = ad L K x * M → M * t.1 = t.1 * M := by
  obtain ⟨p, hp⟩ := artin_galois_eq_lem_492 z (fun _ _ => matrix_linear_iff_lem_1094.1) Int.cast_injective.injOn (u ^ ·)
  obtain ⟨q, hq⟩ := artin_galois_eq_lem_492 z (fun _ _ => matrix_linear_iff_lem_1094.1) Int.cast_injective.injOn fun i => (u ^ i)⁻¹
  have e : aeval (ad L K x) p * aeval (ad L K x) q = 1 := matrix_linear_exists_lem_22 z fun i _ y m => by
    rw [← mulVec_mulVec, hq i y m, mulVec_smul, hp i y m, smul_smul, inv_mul_cancel₀ (zpow_ne_zero _ u0), one_smul, one_mulVec]
  refine ⟨⟨_, _, e, mul_eq_one_comm.1 e⟩, submodule_iff_lem_66.2 ⟨show MatrixLinearNs2814 L (aeval (ad L K x) p) from matrix_linear_eq_of_abs_lem_14 z _ (by simp [PureShimura.L.sum_eq_zero_lem_176]) (fun x y p q => by
    rw [mulVec_add, PureShimura.L.matrix_linear_eq_lem_7480, PureShimura.L.matrix_linear_eq_lem_7480, mul_add, add_mul, p, q]) fun i _ a m => matrix_linear_exists_lem_22 z fun j _ y m' => ?_,
    fun M m => absDef_436 (m x) p⟩, hp, fun M m => absDef_436 m p⟩
  rw [← mulVec_mulVec, ← mulVec_mulVec, hp _ _ (matrix_linear_ne_zero_lem_444 m m'), hp i a m, hp j y m', PureShimura.L.matrix_linear_eq_zero_lem_1314, smul_mulVec, mulVec_smul, smul_smul,
    zpow_add₀ u0]
theorem abelian_heights_eq_lem_142 {T : Submodule K (IsPolynomialRingsEqPred490 n K)} (R : MatrixLinearNs932 L T) {c c' : ℕ} {b : ℝ} (ok : ConvexMeasureSitesNs2 L v c b) (hπ : ∀ i, MatrixLinearNs2280 v b (R.π i)) {a : IsPolynomialRingsEqPred490 n K}
    (m : a ∈ T) (z : MatrixLinearNs2588 L c' a) : ConvexMeasureSitesNs v (b * b) a := by
  have matrix_linear_eq_lem_4104 := one_pos.le.trans (matrix_linear_ne_zero_lem_576 v L ok).1
  have e : ad L K a = ∑ i, R.α i a • R.π i := matrix_eq_lem_776 fun y => by
    have := (R.norm_le_of_matrix_abs_lem_2 a m).1 _ (R.dec y).1
    rw [mulVec_sub, sub_eq_zero, mulVec_sum] at this
    rw [this, sum_mulVec]
    refine Finset.sum_congr rfl fun i _ => ?_
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.1 ((R.dec y).2 i)
    rw [smul_mulVec, ← ht, mulVec_smul, ((R.norm_le_of_matrix_abs_lem_2 a m).2 i).1, smul_comm]
  have p : MatrixLinearNs2280 v b (ad L K a) := fun j k => by
    rw [e, Matrix.sum_apply]
    refine sum_le_lem_10 _ matrix_linear_eq_lem_4104 fun i _ => ?_
    have := matrix_linear_eq_lem_10940 ((R.norm_le_of_matrix_abs_lem_2 a m).2 i).1 (core_arithmetic_eq_zero_lem_70 (Finset.Icc (-c') c'))
    rw [matrix_linear_iff_lem_1136.1 z, zero_mulVec, prod_eq_zero_lem_8, eq_comm, smul_eq_zero_iff_left (R.matrix_linear_iff_of_submodule_lem_24 i).1, Finset.prod_eq_zero_iff] at this
    obtain ⟨t, -, ht⟩ := this
    rw [sub_eq_zero.1 ht, Matrix.smul_apply, smul_eq_mul, map_mul]
    exact (mul_le_of_le_one_left (v.ν.nonneg _) (abs_ne_zero_lem_204 v t)).trans (hπ i j k)
  have q : ConvexMeasureSitesNs v (1 * b) (matrix_linear_mem_lem_2370 L K *ᵥ a) := fun j => by
    rw [← single_one_dotProduct j (matrix_linear_mem_lem_2370 L K *ᵥ a), PureShimura.L.matrix_linear_eq_lem_12614]
    exact sum_le_lem_10 _ (by positivity) fun i _ => (matrix_eq_lem_2074 v L one_pos.le (x := Pi.single j 1) fun k => by
      by_cases h : k = j <;> simp [h]).mul p one_pos.le matrix_linear_eq_lem_4104 i i
  have r : MatrixLinearNs2280 v 1 (matrix_linear_mem_lem_2370 L K).adjugate := fun i j => by
    rw [← matrix_eq_lem_1062 (Int.castRingHom K), ← RingHom.mapMatrix_apply, ← RingHom.map_adjugate]; exact abs_ne_zero_lem_204 v _
  intro i
  have s := r.suppCoeffDef q one_pos.le (by positivity) i
  have o := ok.2
  rw [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, Pi.smul_apply, smul_eq_mul, map_mul, one_mul, one_mul] at s
  rw [map_mul] at o
  have o' := o.trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (v.ν.nonneg _) (abs_le_lem_1148 v _)) matrix_linear_eq_lem_4104)
  exact (le_mul_of_one_le_left (v.ν.nonneg _) o').trans (mul_assoc b _ _ ▸ mul_le_mul_of_nonneg_left s matrix_linear_eq_lem_4104)
end

section
variable {l : ℕ} [Fact l.Prime]
theorem euclid_norm_eq_lem_8 {q : ℕ} (h : 0 < q) : ‖(q : ℚ_[l])‖⁻¹ = (l : ℝ) ^ q.factorization l := by
  rw [Padic.norm_eq_zpow_neg_valuation (Nat.cast_ne_zero.2 h.ne'), Padic.valuation_natCast, Nat.factorization_def _ Fact.out,
    _root_.zpow_neg, inv_inv, zpow_natCast]
theorem matrix_lt_lem_16 (v : CoreArithmeticNs226 l) {q : ℕ} (h : 0 < q) : (v.ν q)⁻¹ = (l : ℝ) ^ q.factorization l := by rw [← map_natCast v.κ, v.nm, euclid_norm_eq_lem_8 h]
theorem matrix_linear_prop_of_matrix_lem_172 (v : CoreArithmeticNs226 l) {a b : Type} {q : ℕ} (h : 0 < q) {A : Matrix a b ℂ} (z : PolynomialRingsNs1866 q A) (σ : ℂ ≃+* ℂ) :
    MatrixLinearNs2280 v.toVal (l ^ q.factorization l) (A.map σ) := fun i j => by
  have := combinatorics_graph_le_of_fin_place_lem_2 (v := v.toVal) ((z i j).map (σ : ℂ →+* ℂ).toIntAlgHom)
  have p : 0 < v.ν q := v.ν.pos (Nat.cast_ne_zero.2 h.ne')
  rw [← matrix_lt_lem_16 v h, ← mul_one (v.ν q)⁻¹, le_inv_mul_iff₀ p]
  simpa using this
end
end PureShimura.CoreArithmeticNs2568.MatrixLinearNs1282
