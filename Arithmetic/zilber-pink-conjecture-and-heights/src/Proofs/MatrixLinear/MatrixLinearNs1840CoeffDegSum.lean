import Proofs.MatrixLinear.MatrixLinearNs1840SumMem1990
import Proofs.CoreArithmetic.GRingPolynomialRings562
set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.MatrixLinearNs1842.MatrixLinearNs1840
open Matrix Complex MatrixLinearNs2372 Filter Topology Metric
open MatrixLinearNs2372.MatrixLinearNs1428 (complexAnalyticDef_90 sym ArtinGaloisNs2080 complexAnalyticDef_36 IsAbsExistsPred380 complexAnalyticDef_30 complexAnalyticDef_136)
open MatrixLinearNs2372.ComplexAnalyticNs108 (AbelianHeightsNs314 MatrixLinearNs2678 CoreArithmeticNs908 MatrixLinearNs42 ConvexMeasureNs1988 ConvexMeasureNs104 Eqv complexAnalyticDef_72)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MatrixLinearNs2372.ComplexAnalyticNs108.G
section
variable {m n k : Type}
def coeff_deg_sum_mem_lem (x : Matrix m n ℚ) : Matrix m n ℂ := x.map (Rat.cast : ℚ → ℂ)
theorem matrix_eq_lem_1002 (x : Matrix m n ℚ) : matrixMatrixDef_14 (submoduleMatrixMatrixDef_2 x) = coeff_deg_sum_mem_lem x := by ext; simp [matrixMatrixDef_14, submoduleMatrixMatrixDef_2, coeff_deg_sum_mem_lem]
theorem tensor_liouville_eq_lem_414 (x y : Matrix m n ℝ) : matrixMatrixDef_14 (x + y) = matrixMatrixDef_14 x + matrixMatrixDef_14 y := by ext; simp [matrixMatrixDef_14]
theorem matrix_eq_lem_682 (x y : Matrix m n ℝ) : matrixMatrixDef_14 (x - y) = matrixMatrixDef_14 x - matrixMatrixDef_14 y := by ext; simp [matrixMatrixDef_14]
theorem artin_galois_eq_lem_4952 (a : ℝ) (x : Matrix m n ℝ) : matrixMatrixDef_14 (a • x) = (a : ℂ) • matrixMatrixDef_14 x := by ext; simp [matrixMatrixDef_14]
theorem matrix_eq_lem_692 [Fintype n] (x : Matrix m n ℝ) (y : Matrix n k ℝ) : matrixMatrixDef_14 (x * y) = matrixMatrixDef_14 x * matrixMatrixDef_14 y :=
  Matrix.map_mul (f := ofRealHom)
theorem matrix_eq_lem_1556 (x y : Matrix m n ℚ) : coeff_deg_sum_mem_lem (x + y) = coeff_deg_sum_mem_lem x + coeff_deg_sum_mem_lem y := by ext; simp [coeff_deg_sum_mem_lem]
theorem matrix_eq_lem_2004 (x y : Matrix m n ℚ) : coeff_deg_sum_mem_lem (x - y) = coeff_deg_sum_mem_lem x - coeff_deg_sum_mem_lem y := by ext; simp [coeff_deg_sum_mem_lem]
theorem matrix_eq_lem_1030 (a : ℚ) (x : Matrix m n ℚ) : coeff_deg_sum_mem_lem (a • x) = (a : ℂ) • coeff_deg_sum_mem_lem x := by ext; simp [coeff_deg_sum_mem_lem]
theorem matrix_eq_lem_2252 [Fintype n] (x : Matrix m n ℚ) (y : Matrix n k ℚ) : coeff_deg_sum_mem_lem (x * y) = coeff_deg_sum_mem_lem x * coeff_deg_sum_mem_lem y :=
  Matrix.map_mul (f := Rat.castHom ℂ)
theorem matrix_eq_lem_938 (x y : Matrix m n ℚ) : submoduleMatrixMatrixDef_2 (x + y) = submoduleMatrixMatrixDef_2 x + submoduleMatrixMatrixDef_2 y := by ext; simp [submoduleMatrixMatrixDef_2]
theorem matrix_eq_lem_1226 (x y : Matrix m n ℚ) : submoduleMatrixMatrixDef_2 (x - y) = submoduleMatrixMatrixDef_2 x - submoduleMatrixMatrixDef_2 y := by ext; simp [submoduleMatrixMatrixDef_2]
theorem matrix_eq_lem_2850 [Fintype n] (x : Matrix m n ℚ) (y : Matrix n k ℚ) : submoduleMatrixMatrixDef_2 (x * y) = submoduleMatrixMatrixDef_2 x * submoduleMatrixMatrixDef_2 y :=
  Matrix.map_mul (f := Rat.castHom ℝ)
theorem submodule_matrix_mem_lem_40 (K : Type) [Field K] {U : Submodule ℚ (Matrix m n ℚ)} {x} (h : x ∈ U) :
    x.map (Rat.cast : ℚ → K) ∈ submoduleMatrixSubmoduleDef K U := Submodule.subset_span ⟨x, h, rfl⟩
theorem matrix_linear_mem_of_submodule_matrix_lem_44 {K W : Type} [Field K] [AddCommGroup W] [Module K W] {U : Submodule ℚ (Matrix m n ℚ)}
    (φ : Matrix m n K →ₗ[K] W) (V : Submodule K W) (h : ∀ x ∈ U, φ (x.map (Rat.cast : ℚ → K)) ∈ V) :
    ∀ y ∈ submoduleMatrixSubmoduleDef K U, φ y ∈ V := fun _ hy =>
  (Submodule.span_le (p := V.comap φ)).2 (by rintro _ ⟨x, hx, rfl⟩; exact h x hx) hy
theorem submodule_abs_mem_of_matrix_lem_4 {U : Submodule ℚ (Matrix m n ℚ)} {y} (h : y ∈ submoduleMatrixSubmoduleDef ℝ U) : matrixMatrixDef_14 y ∈ submoduleMatrixSubmoduleDef ℂ U := by
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨x, hx, rfl⟩ := hx
    exact (matrix_eq_lem_1002 x).symm ▸ submodule_matrix_mem_lem_40 ℂ hx
  | zero => exact (show matrixMatrixDef_14 (0 : Matrix m n ℝ) = 0 by ext; simp [matrixMatrixDef_14]).symm ▸ zero_mem _
  | add _ _ _ _ a b => rw [tensor_liouville_eq_lem_414]; exact add_mem a b
  | smul a _ _ b => rw [artin_galois_eq_lem_4952]; exact Submodule.smul_mem _ _ b
theorem submodule_matrix_mem_lem_22 [Fintype m] [Fintype n] (y : Matrix m n ℂ) : y ∈ submoduleMatrixSubmoduleDef ℂ (⊤ : Submodule ℚ (Matrix m n ℚ)) := by
  classical
  rw [Matrix.matrix_eq_sum_single y]
  refine sum_mem fun i _ => sum_mem fun j _ => ?_
  have : single i j (y i j) = y i j • (single i j (1 : ℚ)).map (Rat.cast : ℚ → ℂ) := by
    ext a b
    simp only [single, Matrix.smul_apply, Matrix.map_apply, Matrix.of_apply]
    split_ifs <;> simp
  rw [this]
  exact Submodule.smul_mem _ _ (submodule_matrix_mem_lem_40 ℂ trivial)
def matrixMatrixDef_48 [Fintype m] [Fintype n] (l : Matrix m n ℤ) : Matrix m n ℂ →ₗ[ℂ] ℂ where
  toFun := card_abs_prod_le_lem l
  map_add' x y := by simp [card_abs_prod_le_lem, mul_add, Finset.sum_add_distrib]
  map_smul' a x := by simp [card_abs_prod_le_lem, Finset.mul_sum, mul_left_comm]
theorem submodule_matrix_eq_zero_lem_2 [Fintype m] [Fintype n] (l : Matrix m n ℤ) (x : Matrix m n ℚ) : matrixMatrixDef_48 l (coeff_deg_sum_mem_lem x) = (card_abs_prod_le_lem l x : ℚ) := by
  change card_abs_prod_le_lem l (coeff_deg_sum_mem_lem x) = _
  simp [card_abs_prod_le_lem, coeff_deg_sum_mem_lem]
theorem matrix_linear_eq_zero_of_submodule_matrix_lem_2 [Fintype m] [Fintype n] {l : Matrix m n ℤ} {U : Submodule ℚ (Matrix m n ℚ)} (h : ∀ y ∈ U, card_abs_prod_le_lem l y = 0) :
    ∀ y ∈ submoduleMatrixSubmoduleDef ℂ U, matrixMatrixDef_48 l y = 0 :=
  matrix_linear_mem_of_submodule_matrix_lem_44 (matrixMatrixDef_48 l) ⊥ fun x hx => (submodule_matrix_eq_zero_lem_2 l x).trans (by rw [h x hx, Rat.cast_zero])
def ArtinGaloisNs846 (x : Matrix m n ℚ) : Prop := ∀ i j, x i j ∈ (Int.castRingHom ℚ).range
theorem ArtinGaloisNs846.map (z : Matrix m n ℤ) : ArtinGaloisNs846 (z.map Int.cast) := fun i j => ⟨z i j, rfl⟩
theorem ArtinGaloisNs846.add {x y : Matrix m n ℚ} (h : ArtinGaloisNs846 x) (h' : ArtinGaloisNs846 y) : ArtinGaloisNs846 (x + y) := fun i j => add_mem (h i j) (h' i j)
theorem ArtinGaloisNs846.core_arithmetic_prop_lem_12 {x y : Matrix m n ℚ} (h : ArtinGaloisNs846 x) (h' : ArtinGaloisNs846 y) : ArtinGaloisNs846 (x - y) := fun i j => sub_mem (h i j) (h' i j)
theorem ArtinGaloisNs846.smul {x : Matrix m n ℚ} (h : ArtinGaloisNs846 x) (q : ℕ) : ArtinGaloisNs846 ((q : ℚ) • x) := fun i j => mul_mem (natCast_mem _ q) (h i j)
theorem ArtinGaloisNs846.mul [Fintype n] {x : Matrix m n ℚ} {y : Matrix n k ℚ} (h : ArtinGaloisNs846 x) (h' : ArtinGaloisNs846 y) : ArtinGaloisNs846 (x * y) :=
  fun i j => sum_mem fun a _ => mul_mem (h i a) (h' a j)
theorem norm_le_of_matrix_lem_44 [Fintype m] [Fintype n] (l : Matrix m n ℤ) (x : Matrix m n ℚ) (d : ℕ) (hd : 0 < d) (h : ArtinGaloisNs846 ((d : ℚ) • x))
    (h0 : card_abs_prod_le_lem l x ≠ 0) : 1 ≤ d * ‖matrixMatrixDef_48 l (coeff_deg_sum_mem_lem x)‖ := by
  obtain ⟨z, hz⟩ : (d : ℚ) * card_abs_prod_le_lem l x ∈ (Int.castRingHom ℚ).range := by
    simp only [card_abs_prod_le_lem, Finset.mul_sum]
    exact sum_mem fun i _ => sum_mem fun j _ => by
      rw [mul_left_comm]; exact mul_mem (intCast_mem _ _) (h i j)
  have hz' : (z : ℚ) = d * card_abs_prod_le_lem l x := hz
  have h1 : z ≠ 0 := by
    rintro rfl
    exact mul_ne_zero (Nat.cast_ne_zero.2 hd.ne') h0 (by simpa using hz'.symm)
  have h2 : (z : ℂ) = d * (card_abs_prod_le_lem l x : ℚ) := by exact_mod_cast hz'
  rw [submodule_matrix_eq_zero_lem_2, ← Complex.norm_natCast, ← norm_mul, ← h2, Complex.norm_intCast]
  exact_mod_cast Int.one_le_abs h1
variable {X : ℝ} {a b : ℕ}
theorem matrix_linear_le_of_matrix_lem_36 {x : Matrix m n ℂ} (hX : 2 ≤ X) (h : AbelianHeightsNs314 (X ^ a) x) (hab : a ≤ b) : AbelianHeightsNs314 (X ^ b) x :=
  artin_galois_le_lem_50 h (pow_le_pow_right₀ (by linarith) hab)
theorem matrix_card_le_lem_32 (hX : 2 ≤ X) (a : ℕ) : X ^ a + X ^ a ≤ X ^ (a + 1) := by
  rw [← two_mul, pow_succ']; exact mul_le_mul_of_nonneg_right hX (by positivity)
theorem matrix_linear_eq_lem_1178 [Fintype n] {x : Matrix m n ℂ} {y : Matrix n k ℂ} (hX : 2 ≤ X) (hn : (Fintype.card n : ℝ) ≤ X)
    (h : AbelianHeightsNs314 (X ^ a) x) (h' : AbelianHeightsNs314 (X ^ b) y) : AbelianHeightsNs314 (X ^ (a + b + 1)) (x * y) :=
  artin_galois_le_lem_50 (norm_le_lem_362 h h') (by rw [pow_succ', pow_add]; exact mul_le_mul_of_nonneg_right hn (by positivity))
theorem sum_prop_of_matrix_card_lem {ι : Type} [Fintype ι] {x : ι → Matrix m n ℂ} (hX : 2 ≤ X) (hn : (Fintype.card ι : ℝ) ≤ X)
    (h : ∀ i, AbelianHeightsNs314 (X ^ a) (x i)) : AbelianHeightsNs314 (X ^ (a + 1)) (∑ i, x i) := fun i j => by
  rw [Matrix.sum_apply]
  refine (norm_sum_le_of_le _ fun s _ => h s i j).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, pow_succ']
  exact mul_le_mul_of_nonneg_right hn (by positivity)
theorem norm_le_of_matrix_card_lem [Fintype m] [Fintype n] {l : Matrix m n ℤ} {x : Matrix m n ℂ} {μ : ℝ} (hX : 2 ≤ X) (hμ : 0 ≤ μ)
    (hm : (Fintype.card m : ℝ) ≤ X) (hn : (Fintype.card n : ℝ) ≤ X) (h : AbelianHeightsNs314 X l) (h' : AbelianHeightsNs314 μ x) :
    ‖matrixMatrixDef_48 l x‖ ≤ X ^ 3 * μ := by
  refine (norm_sum_le_of_le (n := fun _ => X * (X * μ)) _ fun i _ =>
    (norm_sum_le_of_le (n := fun _ => X * μ) _ fun j _ => ?_).trans ?_).trans ?_
  · rw [norm_mul, Complex.norm_intCast]
    exact mul_le_mul (h i j) (h' i j) (norm_nonneg _) (by linarith)
  · rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hn (by positivity)
  · rw [Finset.sum_const, nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right hm (by positivity)).trans (le_of_eq (by ring))
def MatrixLinearNs1362 (F : ArtinGaloisNs1088 (g + r) → Matrix m n ℂ) : Prop := ∀ i j, ComplexAnalyticNs196 fun T => F T i j
theorem MatrixLinearNs1362.const (x : Matrix m n ℂ) : MatrixLinearNs1362 fun _ : ArtinGaloisNs1088 (g + r) => x := fun _ _ _ _ => differentiable_const _
theorem MatrixLinearNs1362.sub' (e : m → Fin (g + r)) (e' : n → Fin (g + r)) : MatrixLinearNs1362 fun T : ArtinGaloisNs1088 (g + r) => T.submatrix e e' :=
  fun _ _ _ h => h _ _
variable {F F' : ArtinGaloisNs1088 (g + r) → Matrix m n ℂ}
theorem MatrixLinearNs1362.add (h : MatrixLinearNs1362 F) (h' : MatrixLinearNs1362 F') : MatrixLinearNs1362 fun T => F T + F' T := fun i j T hT => (h i j T hT).add (h' i j T hT)
theorem MatrixLinearNs1362.core_arithmetic_prop_lem_12 (h : MatrixLinearNs1362 F) (h' : MatrixLinearNs1362 F') : MatrixLinearNs1362 fun T => F T - F' T := fun i j T hT => (h i j T hT).sub (h' i j T hT)
theorem MatrixLinearNs1362.smul (h : MatrixLinearNs1362 F) (c : ℂ) : MatrixLinearNs1362 fun T => c • F T := fun i j T hT => (h i j T hT).const_mul c
theorem MatrixLinearNs1362.mvpoly_poly_eq_lem_4 (h : MatrixLinearNs1362 F) : MatrixLinearNs1362 fun T => (F T)ᵀ := fun i j => h j i
theorem MatrixLinearNs1362.mul [Fintype n] {F' : ArtinGaloisNs1088 (g + r) → Matrix n k ℂ} (h : MatrixLinearNs1362 F) (h' : MatrixLinearNs1362 F') : MatrixLinearNs1362 fun T => F T * F' T :=
  fun i j T hT => Differentiable.fun_sum fun a _ => (h i a T hT).mul (h' a j T hT)
theorem MatrixLinearNs1362.core_arithmetic_prop_lem_8 {ι : Type} [Fintype ι] {F : ι → ArtinGaloisNs1088 (g + r) → Matrix m n ℂ} (h : ∀ i, MatrixLinearNs1362 (F i)) :
    MatrixLinearNs1362 fun T => ∑ i, F i T := fun i j T hT => by
  simp only [Matrix.sum_apply]
  exact Differentiable.fun_sum fun a _ => h a i j T hT
theorem MatrixLinearNs1362.card_abs_prod_le_lem [Fintype m] [Fintype n] (h : MatrixLinearNs1362 F) (l : Matrix m n ℤ) : ComplexAnalyticNs196 fun T => matrixMatrixDef_48 l (F T) := fun T hT =>
  Differentiable.fun_sum fun i _ => Differentiable.fun_sum fun j _ => (h i j T hT).const_mul _
end

section
variable {R S : Type} [Field R] [Field S]
theorem abs_lt_lem_276 (f : R →+* S) : (J (Fin g) R).map f = J (Fin g) S := by
  ext (i | i) (j | j) <;> simp [Matrix.J, Matrix.one_apply, apply_ite f]
theorem matrix_linear_eq_lem_6560 (f : R →+* S) (p q : OptimalSubvarieties.MatrixLinearNs2262 g r R) : (matrixLinearDef_962 p q).map f = matrixLinearDef_962 (p.map f) (q.map f) := by
  rw [matrixLinearDef_962, matrixLinearDef_962, Matrix.map_sub _ (map_sub f), Matrix.map_mul, Matrix.map_mul, Matrix.map_mul, Matrix.map_mul, abs_lt_lem_276,
    transpose_map, transpose_map]
theorem core_arithmetic_eq_of_matrix_lem_574 (f : R →+* S) (P : Fin r → Fin r → AbelianHeightsNs14 g R) (x : OptimalSubvarieties.MatrixLinearNs2262 g r R) :
    (MatrixLinearNs98 P x).map f = MatrixLinearNs98 (fun j k => (P j k).map f) (x.map f) := by
  ext a b
  simp [MatrixLinearNs98, Matrix.sum_apply, Matrix.mul_apply, single, apply_ite f]
def matrixDef_206 (R : Type) [Field R] : OptimalSubvarieties.MatrixLinearNs2262 g r R →ₗ[R] OptimalSubvarieties.MatrixLinearNs2262 g r R →ₗ[R] MatrixLinearNs1734 r R := LinearMap.mk₂ R matrixLinearDef_962
  (fun a b c => by simp only [matrixLinearDef_962, Matrix.mul_add, transpose_add, Matrix.add_mul]; abel)
  (fun a b c => by simp only [matrixLinearDef_962, Matrix.mul_smul, transpose_smul, Matrix.smul_mul, smul_sub])
  (fun a b c => by simp only [matrixLinearDef_962, Matrix.mul_add, transpose_add, Matrix.add_mul]; abel)
  (fun a b c => by simp only [matrixLinearDef_962, Matrix.mul_smul, transpose_smul, Matrix.smul_mul, smul_sub])
theorem core_arithmetic_eq_lem_25068 (p q : OptimalSubvarieties.MatrixLinearNs2262 g r R) : matrixLinearDef_962 p q = matrixDef_206 R p q := rfl
theorem matrix_linear_eq_zero_lem_718 (p : OptimalSubvarieties.MatrixLinearNs2262 g r R) : matrixDef_206 R p p = 0 := sub_self _
theorem matrix_linear_eq_zero_lem_1008 {p q : OptimalSubvarieties.MatrixLinearNs2262 g r R} (h : pᵀ * J (Fin g) R * q = 0) : matrixDef_206 R p q = 0 := by
  have := congrArg transpose h
  rw [transpose_mul, transpose_mul, transpose_transpose, J_transpose, Matrix.neg_mul, Matrix.mul_neg, transpose_zero,
    neg_eq_zero, ← Matrix.mul_assoc] at this
  rw [← core_arithmetic_eq_lem_25068, matrixLinearDef_962, h, this, sub_zero]
theorem matrix_linear_eq_lem_3602 {γ : AbelianHeightsNs14 g R} (h : γᵀ * J (Fin g) R * γ = J (Fin g) R) (p q : OptimalSubvarieties.MatrixLinearNs2262 g r R) :
    matrixDef_206 R (γ * p) (γ * q) = matrixDef_206 R p q := by
  have e : ∀ p q : OptimalSubvarieties.MatrixLinearNs2262 g r R, (γ * p)ᵀ * J (Fin g) R * (γ * q) = pᵀ * J (Fin g) R * q := fun p q => by
    conv_rhs => rw [← h]
    simp only [transpose_mul, Matrix.mul_assoc]
  rw [← core_arithmetic_eq_lem_25068, ← core_arithmetic_eq_lem_25068, matrixLinearDef_962, matrixLinearDef_962, e, e]
def matrixLinearDef_1206 (P : Fin r → Fin r → AbelianHeightsNs14 g R) : OptimalSubvarieties.MatrixLinearNs2262 g r R →ₗ[R] OptimalSubvarieties.MatrixLinearNs2262 g r R where
  toFun := MatrixLinearNs98 P
  map_add' x y := by simp only [MatrixLinearNs98, Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]
  map_smul' a x := by simp only [MatrixLinearNs98, Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum, RingHom.id_apply]
theorem matrix_linear_eq_of_matrix_lem_752 {m n : Type} (a b : Matrix (Fin g) m R) (c d : Matrix (Fin g) n R) :
    (fromRows a b)ᵀ * J (Fin g) R * fromRows c d = bᵀ * c - aᵀ * d := by
  rw [Matrix.mul_assoc, Matrix.J, fromBlocks_mul_fromRows, transpose_fromRows, fromCols_mul_fromRows]
  simp only [Matrix.zero_mul, Matrix.neg_mul, Matrix.one_mul, zero_add, add_zero, Matrix.mul_neg]
  abel
end
theorem matrix_linear_mem_of_submodule_lem_56 {U : Submodule ℚ (OptimalSubvarieties.MatrixLinearNs2262 g r ℚ)} {L : Sub r} (h : ∀ v ∈ U, ∀ v' ∈ U, matrixLinearDef_962 v v' ∈ L) {p q}
    (hp : p ∈ submoduleMatrixSubmoduleDef ℂ U) (hq : q ∈ submoduleMatrixSubmoduleDef ℂ U) : matrixDef_206 ℂ p q ∈ submoduleMatrixSubmoduleDef ℂ L := by
  refine matrix_linear_mem_of_submodule_matrix_lem_44 (matrixDef_206 ℂ p) _ (fun y hy => ?_) q hq
  rw [← LinearMap.flip_apply]
  refine matrix_linear_mem_of_submodule_matrix_lem_44 _ _ (fun x hx => ?_) p hp
  have e : coeff_deg_sum_mem_lem (matrixLinearDef_962 x y) = matrixLinearDef_962 (coeff_deg_sum_mem_lem x) (coeff_deg_sum_mem_lem y) := matrix_linear_eq_lem_6560 (Rat.castHom ℂ) x y
  have := submodule_matrix_mem_lem_40 ℂ (h x hx y hy)
  change coeff_deg_sum_mem_lem _ ∈ _ at this
  rw [e] at this
  exact this
theorem matrix_linear_eq_lem_790 {p q : OptimalSubvarieties.MatrixLinearNs2262 g r ℚ} (hp : ArtinGaloisNs846 p) (hq : ArtinGaloisNs846 q) : ArtinGaloisNs846 (matrixDef_206 ℚ p q) := by
  have matrix_eq_zero_lem_168 : ArtinGaloisNs846 (J (Fin g) ℚ) := by
    rintro (i | i) (j | j) <;> simp only [Matrix.J, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
      fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.neg_apply, Matrix.one_apply, neg_mem_iff, zero_mem]
    all_goals split_ifs <;> simp only [zero_mem, one_mem]
  exact ((ArtinGaloisNs846.mul (fun i j => hq j i) matrix_eq_zero_lem_168).mul hp).core_arithmetic_prop_lem_12 ((ArtinGaloisNs846.mul (fun i j => hp j i) matrix_eq_zero_lem_168).mul hq)

end OptimalSubvarieties.MatrixLinearNs1842.MatrixLinearNs1840
