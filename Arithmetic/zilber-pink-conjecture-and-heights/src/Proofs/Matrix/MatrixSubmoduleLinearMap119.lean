import Proofs.Matrix.MatrixSubmoduleSubmonoid
import Proofs.Matrix.MatrixLinearMapRingHom5
set_option autoImplicit false
noncomputable section
namespace aux_sym_2832.aux_sym_7288.aux_sym_7279
open Matrix Complex aux_sym_9078 Filter Topology Metric
open aux_sym_9078.aux_sym_5475 (complexDef_360 sym aux_sym_7103 auxDef_2809 aux_sym_10930 aux_sym_2041 auxDef_13176)
open aux_sym_9078.aux_sym_6091 (aux_sym_5701 aux_sym_10005 AuxNs1675 AuxStruct17 AuxStruct302 AuxNs457 Eqv auxDef_6215)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open aux_sym_9078.aux_sym_6091.G
section
variable {m n k : Type}
def aux_decl_38 (x : Matrix m n ℚ) : Matrix m n ℂ := x.map (Rat.cast : ℚ → ℂ)
theorem eq_of_matrix_lem_310 (x : Matrix m n ℚ) : aux_sym_267 (aux_sym_4062 x) = aux_decl_38 x := by ext; simp [aux_sym_267, aux_sym_4062, aux_decl_38]
theorem aux_lem_14232 (x y : Matrix m n ℝ) : aux_sym_267 (x + y) = aux_sym_267 x + aux_sym_267 y := by ext; simp [aux_sym_267]
theorem eq_of_matrix_lem_208 (x y : Matrix m n ℝ) : aux_sym_267 (x - y) = aux_sym_267 x - aux_sym_267 y := by ext; simp [aux_sym_267]
theorem aux_eq_lem_7952 (a : ℝ) (x : Matrix m n ℝ) : aux_sym_267 (a • x) = (a : ℂ) • aux_sym_267 x := by ext; simp [aux_sym_267]
theorem aux_lem_7235 [Fintype n] (x : Matrix m n ℝ) (y : Matrix n k ℝ) : aux_sym_267 (x * y) = aux_sym_267 x * aux_sym_267 y :=
  Matrix.map_mul (f := ofRealHom)
theorem eq_of_matrix_lem_469 (x y : Matrix m n ℚ) : aux_decl_38 (x + y) = aux_decl_38 x + aux_decl_38 y := by ext; simp [aux_decl_38]
theorem aux_eq_lem_10887 (x y : Matrix m n ℚ) : aux_decl_38 (x - y) = aux_decl_38 x - aux_decl_38 y := by ext; simp [aux_decl_38]
theorem aux_eq_lem_5473 (a : ℚ) (x : Matrix m n ℚ) : aux_decl_38 (a • x) = (a : ℂ) • aux_decl_38 x := by ext; simp [aux_decl_38]
theorem aux_eq_lem_12289 [Fintype n] (x : Matrix m n ℚ) (y : Matrix n k ℚ) : aux_decl_38 (x * y) = aux_decl_38 x * aux_decl_38 y :=
  Matrix.map_mul (f := Rat.castHom ℂ)
theorem eq_of_matrix_lem_295 (x y : Matrix m n ℚ) : aux_sym_4062 (x + y) = aux_sym_4062 x + aux_sym_4062 y := by ext; simp [aux_sym_4062]
theorem eq_of_matrix_lem_375 (x y : Matrix m n ℚ) : aux_sym_4062 (x - y) = aux_sym_4062 x - aux_sym_4062 y := by ext; simp [aux_sym_4062]
theorem aux_eq_lem_15563 [Fintype n] (x : Matrix m n ℚ) (y : Matrix n k ℚ) : aux_sym_4062 (x * y) = aux_sym_4062 x * aux_sym_4062 y :=
  Matrix.map_mul (f := Rat.castHom ℝ)
theorem aux_sym_8489 (K : Type) [Field K] {U : Submodule ℚ (Matrix m n ℚ)} {x} (h : x ∈ U) :
    x.map (Rat.cast : ℚ → K) ∈ aux_sym_9204 K U := Submodule.subset_span ⟨x, h, rfl⟩
theorem mem_of_matrix_submodule_lem_21 {K W : Type} [Field K] [AddCommGroup W] [Module K W] {U : Submodule ℚ (Matrix m n ℚ)}
    (φ : Matrix m n K →ₗ[K] W) (V : Submodule K W) (h : ∀ x ∈ U, φ (x.map (Rat.cast : ℚ → K)) ∈ V) :
    ∀ y ∈ aux_sym_9204 K U, φ y ∈ V := fun _ hy =>
  (Submodule.span_le (p := V.comap φ)).2 (by rintro _ ⟨x, hx, rfl⟩; exact h x hx) hy
theorem complex_mem_of_matrix_submodule_lem_2 {U : Submodule ℚ (Matrix m n ℚ)} {y} (h : y ∈ aux_sym_9204 ℝ U) : aux_sym_267 y ∈ aux_sym_9204 ℂ U := by
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨x, hx, rfl⟩ := hx
    exact (eq_of_matrix_lem_310 x).symm ▸ aux_sym_8489 ℂ hx
  | zero => exact (show aux_sym_267 (0 : Matrix m n ℝ) = 0 by ext; simp [aux_sym_267]).symm ▸ zero_mem _
  | add _ _ _ _ a b => rw [aux_lem_14232]; exact add_mem a b
  | smul a _ _ b => rw [aux_eq_lem_7952]; exact Submodule.smul_mem _ _ b
theorem matrix_submodule_mem_lem_2 [Fintype m] [Fintype n] (y : Matrix m n ℂ) : y ∈ aux_sym_9204 ℂ (⊤ : Submodule ℚ (Matrix m n ℚ)) := by
  classical
  rw [Matrix.matrix_eq_sum_single y]
  refine sum_mem fun i _ => sum_mem fun j _ => ?_
  have : single i j (y i j) = y i j • (single i j (1 : ℚ)).map (Rat.cast : ℚ → ℂ) := by
    ext a b
    simp only [single, Matrix.smul_apply, Matrix.map_apply, Matrix.of_apply]
    split_ifs <;> simp
  rw [this]
  exact Submodule.smul_mem _ _ (aux_sym_8489 ℂ trivial)
def matrixLinearMapComplexDef_4 [Fintype m] [Fintype n] (l : Matrix m n ℤ) : Matrix m n ℂ →ₗ[ℂ] ℂ where
  toFun := aux_sym_297 l
  map_add' x y := by simp [aux_sym_297, mul_add, Finset.sum_add_distrib]
  map_smul' a x := by simp [aux_sym_297, Finset.mul_sum, mul_left_comm]
theorem eq_of_matrix_lem_102 [Fintype m] [Fintype n] (l : Matrix m n ℤ) (x : Matrix m n ℚ) : matrixLinearMapComplexDef_4 l (aux_decl_38 x) = (aux_sym_297 l x : ℚ) := by
  change aux_sym_297 l (aux_decl_38 x) = _
  simp [aux_sym_297, aux_decl_38]
theorem complex_eq_zero_of_matrix_submodule_lem [Fintype m] [Fintype n] {l : Matrix m n ℤ} {U : Submodule ℚ (Matrix m n ℚ)} (h : ∀ y ∈ U, aux_sym_297 l y = 0) :
    ∀ y ∈ aux_sym_9204 ℂ U, matrixLinearMapComplexDef_4 l y = 0 :=
  mem_of_matrix_submodule_lem_21 (matrixLinearMapComplexDef_4 l) ⊥ fun x hx => (eq_of_matrix_lem_102 l x).trans (by rw [h x hx, Rat.cast_zero])
def AuxStruct101 (x : Matrix m n ℚ) : Prop := ∀ i j, x i j ∈ (Int.castRingHom ℚ).range
theorem AuxStruct101.map (z : Matrix m n ℤ) : AuxStruct101 (z.map Int.cast) := fun i j => ⟨z i j, rfl⟩
theorem AuxStruct101.add {x y : Matrix m n ℚ} (h : AuxStruct101 x) (h' : AuxStruct101 y) : AuxStruct101 (x + y) := fun i j => add_mem (h i j) (h' i j)
theorem AuxStruct101.aux_sym_60 {x y : Matrix m n ℚ} (h : AuxStruct101 x) (h' : AuxStruct101 y) : AuxStruct101 (x - y) := fun i j => sub_mem (h i j) (h' i j)
theorem AuxStruct101.smul {x : Matrix m n ℚ} (h : AuxStruct101 x) (q : ℕ) : AuxStruct101 ((q : ℚ) • x) := fun i j => mul_mem (natCast_mem _ q) (h i j)
theorem AuxStruct101.mul [Fintype n] {x : Matrix m n ℚ} {y : Matrix n k ℚ} (h : AuxStruct101 x) (h' : AuxStruct101 y) : AuxStruct101 (x * y) :=
  fun i j => sum_mem fun a _ => mul_mem (h i a) (h' a j)
theorem norm_le_of_matrix_lem_8 [Fintype m] [Fintype n] (l : Matrix m n ℤ) (x : Matrix m n ℚ) (d : ℕ) (hd : 0 < d) (h : AuxStruct101 ((d : ℚ) • x))
    (h0 : aux_sym_297 l x ≠ 0) : 1 ≤ d * ‖matrixLinearMapComplexDef_4 l (aux_decl_38 x)‖ := by
  obtain ⟨z, hz⟩ : (d : ℚ) * aux_sym_297 l x ∈ (Int.castRingHom ℚ).range := by
    simp only [aux_sym_297, Finset.mul_sum]
    exact sum_mem fun i _ => sum_mem fun j _ => by
      rw [mul_left_comm]; exact mul_mem (intCast_mem _ _) (h i j)
  have hz' : (z : ℚ) = d * aux_sym_297 l x := hz
  have h1 : z ≠ 0 := by
    rintro rfl
    exact mul_ne_zero (Nat.cast_ne_zero.2 hd.ne') h0 (by simpa using hz'.symm)
  have h2 : (z : ℂ) = d * (aux_sym_297 l x : ℚ) := by exact_mod_cast hz'
  rw [eq_of_matrix_lem_102, ← Complex.norm_natCast, ← norm_mul, ← h2, Complex.norm_intCast]
  exact_mod_cast Int.one_le_abs h1
variable {X : ℝ} {a b : ℕ}
theorem of_matrix_complex_lem_79 {x : Matrix m n ℂ} (hX : 2 ≤ X) (h : aux_sym_5701 (X ^ a) x) (hab : a ≤ b) : aux_sym_5701 (X ^ b) x :=
  aux_lem_804 h (pow_le_pow_right₀ (by linarith) hab)
theorem aux_le_lem_8938 (hX : 2 ≤ X) (a : ℕ) : X ^ a + X ^ a ≤ X ^ (a + 1) := by
  rw [← two_mul, pow_succ']; exact mul_le_mul_of_nonneg_right hX (by positivity)
theorem aux_lem_2835 [Fintype n] {x : Matrix m n ℂ} {y : Matrix n k ℂ} (hX : 2 ≤ X) (hn : (Fintype.card n : ℝ) ≤ X)
    (h : aux_sym_5701 (X ^ a) x) (h' : aux_sym_5701 (X ^ b) y) : aux_sym_5701 (X ^ (a + b + 1)) (x * y) :=
  aux_lem_804 (aux_lem_9406 h h') (by rw [pow_succ', pow_add]; exact mul_le_mul_of_nonneg_right hn (by positivity))
theorem sum_of_matrix_complex_lem_6 {ι : Type} [Fintype ι] {x : ι → Matrix m n ℂ} (hX : 2 ≤ X) (hn : (Fintype.card ι : ℝ) ≤ X)
    (h : ∀ i, aux_sym_5701 (X ^ a) (x i)) : aux_sym_5701 (X ^ (a + 1)) (∑ i, x i) := fun i j => by
  rw [Matrix.sum_apply]
  refine (norm_sum_le_of_le _ fun s _ => h s i j).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, pow_succ']
  exact mul_le_mul_of_nonneg_right hn (by positivity)
theorem norm_le_of_matrix_complex_lem_11 [Fintype m] [Fintype n] {l : Matrix m n ℤ} {x : Matrix m n ℂ} {μ : ℝ} (hX : 2 ≤ X) (hμ : 0 ≤ μ)
    (hm : (Fintype.card m : ℝ) ≤ X) (hn : (Fintype.card n : ℝ) ≤ X) (h : aux_sym_5701 X l) (h' : aux_sym_5701 μ x) :
    ‖matrixLinearMapComplexDef_4 l x‖ ≤ X ^ 3 * μ := by
  refine (norm_sum_le_of_le (n := fun _ => X * (X * μ)) _ fun i _ =>
    (norm_sum_le_of_le (n := fun _ => X * μ) _ fun j _ => ?_).trans ?_).trans ?_
  · rw [norm_mul, Complex.norm_intCast]
    exact mul_le_mul (h i j) (h' i j) (norm_nonneg _) (by linarith)
  · rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hn (by positivity)
  · rw [Finset.sum_const, nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right hm (by positivity)).trans (le_of_eq (by ring))
def aux_sym_5237 (F : aux_sym_3628 (g + r) → Matrix m n ℂ) : Prop := ∀ i j, aux_sym_10343 fun T => F T i j
theorem aux_sym_5237.const (x : Matrix m n ℂ) : aux_sym_5237 fun _ : aux_sym_3628 (g + r) => x := fun _ _ _ _ => differentiable_const _
theorem aux_sym_5237.sub' (e : m → Fin (g + r)) (e' : n → Fin (g + r)) : aux_sym_5237 fun T : aux_sym_3628 (g + r) => T.submatrix e e' :=
  fun _ _ _ h => h _ _
variable {F F' : aux_sym_3628 (g + r) → Matrix m n ℂ}
theorem aux_sym_5237.add (h : aux_sym_5237 F) (h' : aux_sym_5237 F') : aux_sym_5237 fun T => F T + F' T := fun i j T hT => (h i j T hT).add (h' i j T hT)
theorem aux_sym_5237.aux_sym_60 (h : aux_sym_5237 F) (h' : aux_sym_5237 F') : aux_sym_5237 fun T => F T - F' T := fun i j T hT => (h i j T hT).sub (h' i j T hT)
theorem aux_sym_5237.smul (h : aux_sym_5237 F) (c : ℂ) : aux_sym_5237 fun T => c • F T := fun i j T hT => (h i j T hT).const_mul c
theorem aux_sym_5237.aux_sym_79 (h : aux_sym_5237 F) : aux_sym_5237 fun T => (F T)ᵀ := fun i j => h j i
theorem aux_sym_5237.mul [Fintype n] {F' : aux_sym_3628 (g + r) → Matrix n k ℂ} (h : aux_sym_5237 F) (h' : aux_sym_5237 F') : aux_sym_5237 fun T => F T * F' T :=
  fun i j T hT => Differentiable.fun_sum fun a _ => (h i a T hT).mul (h' a j T hT)
theorem aux_sym_5237.aux_sym_39 {ι : Type} [Fintype ι] {F : ι → aux_sym_3628 (g + r) → Matrix m n ℂ} (h : ∀ i, aux_sym_5237 (F i)) :
    aux_sym_5237 fun T => ∑ i, F i T := fun i j T hT => by
  simp only [Matrix.sum_apply]
  exact Differentiable.fun_sum fun a _ => h a i j T hT
theorem aux_sym_5237.aux_sym_297 [Fintype m] [Fintype n] (h : aux_sym_5237 F) (l : Matrix m n ℤ) : aux_sym_10343 fun T => matrixLinearMapComplexDef_4 l (F T) := fun T hT =>
  Differentiable.fun_sum fun i _ => Differentiable.fun_sum fun j _ => (h i j T hT).const_mul _
end

section
variable {R S : Type} [Field R] [Field S]
theorem aux_sym_6333 (f : R →+* S) : (J (Fin g) R).map f = J (Fin g) S := by
  ext (i | i) (j | j) <;> simp [Matrix.J, Matrix.one_apply, apply_ite f]
theorem aux_eq_lem_7659 (f : R →+* S) (p q : aux_sym_2832.aux_sym_8656 g r R) : (aux_sym_6869 p q).map f = aux_sym_6869 (p.map f) (q.map f) := by
  rw [aux_sym_6869, aux_sym_6869, Matrix.map_sub _ (map_sub f), Matrix.map_mul, Matrix.map_mul, Matrix.map_mul, Matrix.map_mul, aux_sym_6333,
    transpose_map, transpose_map]
theorem aux_eq_lem_10686 (f : R →+* S) (P : Fin r → Fin r → AuxNs196 g R) (x : aux_sym_2832.aux_sym_8656 g r R) :
    (AuxNs283 P x).map f = AuxNs283 (fun j k => (P j k).map f) (x.map f) := by
  ext a b
  simp [AuxNs283, Matrix.sum_apply, Matrix.mul_apply, single, apply_ite f]
def matrixLinearMapDef_5 (R : Type) [Field R] : aux_sym_2832.aux_sym_8656 g r R →ₗ[R] aux_sym_2832.aux_sym_8656 g r R →ₗ[R] AuxNs4330 r R := LinearMap.mk₂ R aux_sym_6869
  (fun a b c => by simp only [aux_sym_6869, Matrix.mul_add, transpose_add, Matrix.add_mul]; abel)
  (fun a b c => by simp only [aux_sym_6869, Matrix.mul_smul, transpose_smul, Matrix.smul_mul, smul_sub])
  (fun a b c => by simp only [aux_sym_6869, Matrix.mul_add, transpose_add, Matrix.add_mul]; abel)
  (fun a b c => by simp only [aux_sym_6869, Matrix.mul_smul, transpose_smul, Matrix.smul_mul, smul_sub])
theorem aux_eq_lem_16168 (p q : aux_sym_2832.aux_sym_8656 g r R) : aux_sym_6869 p q = matrixLinearMapDef_5 R p q := rfl
theorem aux_eq_zero_lem_964 (p : aux_sym_2832.aux_sym_8656 g r R) : matrixLinearMapDef_5 R p p = 0 := sub_self _
theorem aux_eq_zero_lem_1303 {p q : aux_sym_2832.aux_sym_8656 g r R} (h : pᵀ * J (Fin g) R * q = 0) : matrixLinearMapDef_5 R p q = 0 := by
  have := congrArg transpose h
  rw [transpose_mul, transpose_mul, transpose_transpose, J_transpose, Matrix.neg_mul, Matrix.mul_neg, transpose_zero,
    neg_eq_zero, ← Matrix.mul_assoc] at this
  rw [← aux_eq_lem_16168, aux_sym_6869, h, this, sub_zero]
theorem aux_eq_lem_4350 {γ : AuxNs196 g R} (h : γᵀ * J (Fin g) R * γ = J (Fin g) R) (p q : aux_sym_2832.aux_sym_8656 g r R) :
    matrixLinearMapDef_5 R (γ * p) (γ * q) = matrixLinearMapDef_5 R p q := by
  have e : ∀ p q : aux_sym_2832.aux_sym_8656 g r R, (γ * p)ᵀ * J (Fin g) R * (γ * q) = pᵀ * J (Fin g) R * q := fun p q => by
    conv_rhs => rw [← h]
    simp only [transpose_mul, Matrix.mul_assoc]
  rw [← aux_eq_lem_16168, ← aux_eq_lem_16168, aux_sym_6869, aux_sym_6869, e, e]
def matrixLinearMapRingHomDef_16 (P : Fin r → Fin r → AuxNs196 g R) : aux_sym_2832.aux_sym_8656 g r R →ₗ[R] aux_sym_2832.aux_sym_8656 g r R where
  toFun := AuxNs283 P
  map_add' x y := by simp only [AuxNs283, Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]
  map_smul' a x := by simp only [AuxNs283, Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum, RingHom.id_apply]
theorem eq_of_matrix_lem_484 {m n : Type} (a b : Matrix (Fin g) m R) (c d : Matrix (Fin g) n R) :
    (fromRows a b)ᵀ * J (Fin g) R * fromRows c d = bᵀ * c - aᵀ * d := by
  rw [Matrix.mul_assoc, Matrix.J, fromBlocks_mul_fromRows, transpose_fromRows, fromCols_mul_fromRows]
  simp only [Matrix.zero_mul, Matrix.neg_mul, Matrix.one_mul, zero_add, add_zero, Matrix.mul_neg]
  abel
end
theorem mem_of_submodule_lem_29 {U : Submodule ℚ (aux_sym_2832.aux_sym_8656 g r ℚ)} {L : Sub r} (h : ∀ v ∈ U, ∀ v' ∈ U, aux_sym_6869 v v' ∈ L) {p q}
    (hp : p ∈ aux_sym_9204 ℂ U) (hq : q ∈ aux_sym_9204 ℂ U) : matrixLinearMapDef_5 ℂ p q ∈ aux_sym_9204 ℂ L := by
  refine mem_of_matrix_submodule_lem_21 (matrixLinearMapDef_5 ℂ p) _ (fun y hy => ?_) q hq
  rw [← LinearMap.flip_apply]
  refine mem_of_matrix_submodule_lem_21 _ _ (fun x hx => ?_) p hp
  have e : aux_decl_38 (aux_sym_6869 x y) = aux_sym_6869 (aux_decl_38 x) (aux_decl_38 y) := aux_eq_lem_7659 (Rat.castHom ℂ) x y
  have := aux_sym_8489 ℂ (h x hx y hy)
  change aux_decl_38 _ ∈ _ at this
  rw [e] at this
  exact this
theorem aux_lem_1966 {p q : aux_sym_2832.aux_sym_8656 g r ℚ} (hp : AuxStruct101 p) (hq : AuxStruct101 q) : AuxStruct101 (matrixLinearMapDef_5 ℚ p q) := by
  have aux_sym_5952 : AuxStruct101 (J (Fin g) ℚ) := by
    rintro (i | i) (j | j) <;> simp only [Matrix.J, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
      fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.neg_apply, Matrix.one_apply, neg_mem_iff, zero_mem]
    all_goals split_ifs <;> simp only [zero_mem, one_mem]
  exact ((AuxStruct101.mul (fun i j => hq j i) aux_sym_5952).mul hp).aux_sym_60 ((AuxStruct101.mul (fun i j => hp j i) aux_sym_5952).mul hq)

end aux_sym_2832.aux_sym_7288.aux_sym_7279
