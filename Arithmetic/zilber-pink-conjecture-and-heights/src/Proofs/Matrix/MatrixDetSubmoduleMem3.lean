import Proofs.Matrix.MatrixSubmoduleLinearMap76
import Proofs.MvPolynomial.MvpolyMatrixDetDefs4
import Proofs.Matrix.MatrixSubmoduleLinearMapEq15
set_option autoImplicit false
noncomputable section
namespace aux_sym_2832.aux_sym_5475.aux_sym_8961
open Matrix Complex Filter Topology Metric aux_sym_9078 aux_sym_9078.aux_sym_5475
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

section
variable {K m n k : Type} [Field K] [CharZero K]
theorem aux_mem_lem_23 {U : Submodule ℚ (Matrix m n ℚ)} {Y : Matrix m n K} (h : Y ∈ aux_sym_9204 K U) :
    ∀ l : K →ₗ[ℚ] ℚ, Y.map l ∈ U := by
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨A, hA, rfl⟩ := hx
    intro l
    convert U.smul_mem (l 1) hA using 1
    ext i j
    change l ((A i j : ℚ) : K) = l 1 * A i j
    rw [mul_comm, ← smul_eq_mul, ← map_smul, Rat.smul_one_eq_cast]
  | zero => intro l; rw [Matrix.map_zero _ (map_zero l)]; exact U.zero_mem
  | add x y _ _ hx hy => intro l; rw [Matrix.map_add _ (map_add l)]; exact U.add_mem (hx l) (hy l)
  | smul a x _ hx => exact fun l => hx (l ∘ₗ LinearMap.mulLeft ℚ a)
theorem mem_of_matrix_submodule_lem_19 [Fintype m] [Fintype n] (W : Submodule K (Matrix m n K)) (Y : Matrix m n K)
    (h : ∀ l : K →ₗ[ℚ] ℚ, (Y.map l).map (Rat.cast : ℚ → K) ∈ W) : Y ∈ W := by
  classical
  let b := Module.Basis.ofVectorSpace ℚ K
  have e : Y = ∑ i ∈ Finset.univ.biUnion fun p : m × n => (b.repr (Y p.1 p.2)).support,
      b i • (Y.map (b.coord i)).map (Rat.cast : ℚ → K) := by
    ext p q
    conv_lhs => rw [← b.linearCombination_repr (Y p q), Finsupp.linearCombination_apply]
    rw [Matrix.sum_apply, Finsupp.sum_of_support_subset (b.repr (Y p q))
      (Finset.subset_biUnion_of_mem (fun p : m × n => (b.repr (Y p.1 p.2)).support) (Finset.mem_univ (p, q)))
      (fun i a => a • b i) fun _ _ => zero_smul _ _]
    exact Finset.sum_congr rfl fun i _ => by rw [Rat.smul_def, mul_comm]; rfl
  rw [e]
  exact W.sum_mem fun i _ => W.smul_mem _ (h _)
theorem eq_of_matrix_linear_map_lem_17 [Fintype n] (A : Matrix m n ℚ) (Y : Matrix n k K) (l : K →ₗ[ℚ] ℚ) :
    (A.map (Rat.cast : ℚ → K) * Y).map l = A * Y.map l := by
  ext i j
  simp only [map_apply, Matrix.mul_apply, map_sum]
  exact Finset.sum_congr rfl fun x _ => by rw [← Rat.smul_def, map_smul, smul_eq_mul]
theorem eq_of_matrix_linear_map_lem_19 [Fintype n] (Y : Matrix m n K) (A : Matrix n k ℚ) (l : K →ₗ[ℚ] ℚ) :
    (Y * A.map (Rat.cast : ℚ → K)).map l = Y.map l * A := by
  ext i j
  simp only [map_apply, Matrix.mul_apply, map_sum]
  exact Finset.sum_congr rfl fun x _ => by rw [mul_comm, ← Rat.smul_def, map_smul, smul_eq_mul, mul_comm]
theorem eq_of_matrix_lem_2 [Fintype n] (A : Matrix m n ℚ) (B : Matrix n k ℚ) :
    (A * B).map (Rat.cast : ℚ → K) = A.map (Rat.cast : ℚ → K) * B.map (Rat.cast : ℚ → K) :=
  Matrix.map_mul (f := Rat.castHom K)
theorem aux_eq_lem_103 (A B : Matrix m n ℚ) : (A - B).map (Rat.cast : ℚ → K) = A.map Rat.cast - B.map Rat.cast :=
  Matrix.map_sub _ Rat.cast_sub _ _
omit [CharZero K] in
theorem of_matrix_submodule_lem_13 {U : Submodule ℚ (Matrix m n ℚ)} {A : Matrix m n ℚ} (h : A ∈ U) :
    A.map (Rat.cast : ℚ → K) ∈ aux_sym_9204 K U := Submodule.subset_span ⟨A, h, rfl⟩
omit [CharZero K] in
theorem le_of_matrix_submodule_lem {U : Submodule ℚ (Matrix m n ℚ)} (W : Submodule K (Matrix m n K))
    (h : ∀ A ∈ U, A.map (Rat.cast : ℚ → K) ∈ W) : aux_sym_9204 K U ≤ W :=
  Submodule.span_le.2 (by rintro _ ⟨A, hA, rfl⟩; exact h A hA)
theorem mem_of_matrix_submodule_lem_13 {s : Set (Matrix m n ℚ)} (W : Submodule K (Matrix m n K))
    (h : ∀ A ∈ s, A.map (Rat.cast : ℚ → K) ∈ W) {A : Matrix m n ℚ} (hA : A ∈ Submodule.span ℚ s) :
    A.map (Rat.cast : ℚ → K) ∈ W :=
  (Submodule.span_le (p := (W.restrictScalars ℚ).comap (Algebra.linearMap ℚ K).mapMatrix)).2 h hA
end
theorem complex_of_matrix_lem_11 {m n : Type} [Fintype m] [Fintype n] {U : Submodule ℚ (Matrix m n ℚ)} {Y : Matrix m n ℝ}
    (h : Y ∈ aux_sym_9204 ℝ U) : aux_sym_267 Y ∈ aux_sym_9204 ℂ U :=
  mem_of_matrix_submodule_lem_19 _ _ fun l => of_matrix_submodule_lem_13 (aux_mem_lem_23 h (l ∘ₗ (ofRealAm.toLinearMap.restrictScalars ℚ)))
theorem aux_lem_7235 {m n k : Type} [Fintype n] (A : Matrix m n ℝ) (B : Matrix n k ℝ) : aux_sym_267 (A * B) = aux_sym_267 A * aux_sym_267 B :=
  Matrix.map_mul (f := ofRealHom)
theorem eq_of_matrix_lem_208 {m n : Type} (A B : Matrix m n ℝ) : aux_sym_267 (A - B) = aux_sym_267 A - aux_sym_267 B := Matrix.map_sub _ ofReal_sub _ _
theorem eq_of_matrix_lem_287 {m n : Type} (A : Matrix m n ℚ) : aux_sym_267 (A.map Rat.cast) = A.map Rat.cast := by ext; simp [aux_sym_267]
theorem linear_map_eq_lem_3 : ∃ l : ℝ →ₗ[ℚ] ℚ, ∀ q : ℚ, l q = q :=
  let ⟨l, hl⟩ := (Algebra.linearMap ℚ ℝ).exists_leftInverse_of_injective 
    (LinearMap.ker_eq_bot.2 (algebraMap ℚ ℝ).injective)
  ⟨l, fun q => LinearMap.congr_fun hl q⟩

section
variable {R R' : Type} [Field R] [Field R']
theorem eq_of_matrix_lem_722 {m : Type} (f : R →+ R') (x : Matrix m (aux_sym_6975 g) R) :
    (x * J (Fin g) R).map f = x.map f * J (Fin g) R' := by
  ext i (j | j) <;> simp [Matrix.mul_apply, J, Matrix.one_apply]
theorem eq_of_matrix_lem_566 {m : Type} (f : R →+ R') (x : Matrix (aux_sym_6975 g) m R) :
    (J (Fin g) R * x).map f = J (Fin g) R' * x.map f := by
  ext (i | i) j <;> simp [Matrix.mul_apply, J, Matrix.one_apply]
theorem aux_lem_22712 (f : R →+ R') {a : AuxNs196 g R} (h : aux_sym_2941 a) : aux_sym_2941 (a.map f) := by
  have h1 := congrArg (fun x : AuxNs196 g R => x.map f) (show aᵀ * J (Fin g) R + J (Fin g) R * a = 0 from h)
  simp only [Matrix.map_add _ (map_add f), eq_of_matrix_lem_722, eq_of_matrix_lem_566, Matrix.map_zero _ (map_zero f)] at h1
  exact h1
theorem aux_eq_lem_12282 (f : R →+ R') (c : R) (a : AuxNs196 g R) (v : aux_sym_8656 g r R) (S : AuxNs4330 r R) :
    (aux_sym_241 c a v S).map f = aux_sym_241 (f c) (a.map f) (v.map f) (S.map f) := by
  have h := eq_of_matrix_lem_722 f vᵀ
  ext i j
  obtain ⟨i, rfl⟩ := (aux_sym_7858 g r).surjective i
  obtain ⟨j, rfl⟩ := (aux_sym_7858 g r).surjective j
  simp only [aux_sym_241, aux_sym_7739, map_apply, reindex_apply, submatrix_apply, Equiv.symm_apply_apply, ← transpose_map, ← h]
  rcases i with i | i | i <;> rcases j with j | j | j <;> simp [Matrix.one_apply, apply_ite f]
def matrixSubmoduleDef_12 (g : ℕ) (R : Type) [Field R] : Submodule R (AuxNs196 g R) where
  carrier := {a | aux_sym_2941 a}
  zero_mem' := by simp [aux_sym_2941]
  add_mem' := fun {x y} (hx : aux_sym_2941 x) (hy : aux_sym_2941 y) => by
    change aux_sym_2941 _
    unfold aux_sym_2941 at *
    rw [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add, add_add_add_comm, hx, hy, add_zero]
  smul_mem' := fun a x (hx : aux_sym_2941 x) => by
    change aux_sym_2941 _
    unfold aux_sym_2941 at *
    rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, ← smul_add, hx, smul_zero]
theorem aux_lem_26010 : aux_sym_2941 (0 : AuxNs196 g R) := (matrixSubmoduleDef_12 g R).zero_mem
theorem aux_eq_lem_15555 {a : AuxNs196 g R} (h : aux_sym_2941 a) (x y : aux_sym_8656 g r R) : aux_sym_6869 (a * x) y = -aux_sym_6869 x (a * y) := by
  have h1 : aᵀ * J (Fin g) R = -(J (Fin g) R * a) := eq_neg_of_add_eq_zero_left h
  simp only [aux_sym_6869, transpose_mul, Matrix.mul_assoc _ aᵀ, h1, Matrix.mul_neg, Matrix.neg_mul]
  simp only [Matrix.mul_assoc]
  abel
theorem aux_eq_zero_lem_1303 (x : aux_sym_8656 g r R) : aux_sym_6869 x 0 = 0 := (matrixLinearMapDef_5 R x).map_zero
theorem aux_eq_zero_lem_2029 (x : aux_sym_8656 g r R) : aux_sym_6869 0 x = 0 := (matrixLinearMapDef_5 R).map_zero₂ x
theorem aux_eq_zero_lem_727 : aux_sym_241 (0 : R) (0 : AuxNs196 g R) (0 : aux_sym_8656 g r R) 0 = 0 := by simp [aux_sym_241, aux_sym_7739]
def linearMapDef_123 (m1 : auxDef_11792) (R : Type) [Field R] : (R × AuxNs196 g R × aux_sym_8656 g r R × AuxNs4330 r R) →ₗ[R] AuxNs196 (g + r) R where
  toFun p := aux_sym_241 p.1 p.2.1 p.2.2.1 p.2.2.2
  map_add' p q := by
    simpa using ((m1 g r).1 R p.1 q.1 1 p.2.1 q.2.1 p.2.2.1 q.2.2.1 p.2.2.2 q.2.2.2).1.symm
  map_smul' t p := by simpa [aux_eq_zero_lem_727] using ((m1 g r).1 R 0 p.1 t 0 p.2.1 0 p.2.2.1 0 p.2.2.2).1.symm
variable (m1 : auxDef_11792) (c c' : R) (a a' : AuxNs196 g R) (v v' : aux_sym_8656 g r R) (S S' : AuxNs4330 r R)
include m1
theorem aux_sym_7463 : aux_sym_241 c a v S + aux_sym_241 c' a' v' S' = aux_sym_241 (c + c') (a + a') (v + v') (S + S') :=
  ((linearMapDef_123 m1 R).map_add (c, a, v, S) (c', a', v', S')).symm
theorem aux_lem_32800 : aux_sym_241 c a v S - aux_sym_241 c' a' v' S' = aux_sym_241 (c - c') (a - a') (v - v') (S - S') :=
  ((linearMapDef_123 m1 R).map_sub (c, a, v, S) (c', a', v', S')).symm
theorem aux_sym_7385 (t : R) : t • aux_sym_241 c a v S = aux_sym_241 (t * c) (t • a) (t • v) (t • S) :=
  ((linearMapDef_123 m1 R).map_smul t (c, a, v, S)).symm
theorem aux_eq_lem_15271 : aux_sym_8626 (aux_sym_241 c a v S) = a := ((m1 g r).1 R c c c a a v v S S).2.2.1
theorem aux_lem_19593 : (aux_sym_6869 v v').IsSymm := ((m1 g r).1 R 0 0 0 0 0 v v' 0 0).2.2.2.1
variable {c c' a a' v v' S S'}
theorem aux_lem_4175 (h : aux_sym_241 c a v S = aux_sym_241 c' a' v' S') : a = a' ∧ v = v' ∧ S = S' :=
  (((m1 g r).1 R c c' c a a' v v' S S').2.1.1 h).2
theorem aux_lem_16282 (h : aux_sym_2941 a) (h' : aux_sym_2941 a') : aux_sym_241 c a v S * aux_sym_241 c' a' v' S' - aux_sym_241 c' a' v' S' * aux_sym_241 c a v S =
    aux_sym_241 0 (a * a' - a' * a) (a * v' - a' * v + c' • v - c • v') (aux_sym_6869 v v' + (2 * c') • S - (2 * c) • S') :=
  ((m1 g r).1 R c c' c a a' v v' S S').2.2.2.2 h h'
theorem aux_lem_15513 (h : aux_sym_2941 a) (h' : aux_sym_2941 a') : aux_sym_241 0 a v S * aux_sym_241 0 a' v' S' - aux_sym_241 0 a' v' S' * aux_sym_241 0 a v S =
    aux_sym_241 0 (a * a' - a' * a) (a * v' - a' * v) (aux_sym_6869 v v') := by
  rw [aux_lem_16282 m1 h h']; simp
end

theorem complex_eq_lem_538 (c : ℚ) (a : AuxNs196 g ℚ) (v : aux_sym_8656 g r ℚ) (S : AuxNs4330 r ℚ) :
    aux_sym_2832.toC (aux_sym_241 c a v S) = aux_sym_241 (c : ℂ) (aux_sym_2832.toC a) (v.map Rat.cast) (S.map Rat.cast) :=
  aux_eq_lem_12282 (Rat.castHom ℂ).toAddMonoidHom c a v S
theorem aux_lem_32027 {a : AuxNs196 g ℚ} (h : aux_sym_2941 a) : aux_sym_2941 (aux_sym_2832.toC a) := aux_lem_22712 (Rat.castHom ℂ).toAddMonoidHom h
theorem aux_lem_4604 {𝔩 : Lie g} (W : Submodule ℂ (AuxNs196 g ℂ)) (h : ∀ A ∈ 𝔩, aux_sym_2832.toC A ∈ W) : aux_sym_2832.aux_sym_13 𝔩 ≤ W :=
  le_of_matrix_submodule_lem (U := 𝔩.toSubmodule) W h
theorem aux_mem_lem_975 {𝔩 : Lie g} {A : AuxNs196 g ℚ} (h : A ∈ 𝔩) : aux_sym_2832.toC A ∈ aux_sym_2832.aux_sym_13 𝔩 := Submodule.subset_span ⟨A, h, rfl⟩
theorem aux_lem_7480 {𝔩 : Lie g} {Y : AuxNs196 g ℂ} (h : Y ∈ aux_sym_2832.aux_sym_13 𝔩) (l : ℂ →ₗ[ℚ] ℚ) : Y.map l ∈ 𝔩 :=
  aux_mem_lem_23 (U := 𝔩.toSubmodule) h l
theorem aux_mem_lem_520 {𝔩 : Lie g} {Y : AuxNs196 g ℝ} (h : Y ∈ aux_sym_4713 𝔩) : aux_sym_267 Y ∈ aux_sym_2832.aux_sym_13 𝔩 := complex_of_matrix_lem_11 (U := 𝔩.toSubmodule) h
theorem aux_sym_1751 (A B : AuxNs196 g ℚ) : aux_sym_2832.toC (A * B) = aux_sym_2832.toC A * aux_sym_2832.toC B := eq_of_matrix_lem_2 A B
theorem aux_sym_10480 (A B : AuxNs196 g ℚ) : aux_sym_2832.toC (A - B) = aux_sym_2832.toC A - aux_sym_2832.toC B := aux_eq_lem_103 A B
theorem of_complex_lem_507 {𝔩 : Lie g} (h : aux_sym_9078.auxDef_7669 𝔩) {a : AuxNs196 g ℂ} (ha : a ∈ aux_sym_2832.aux_sym_13 𝔩) : aux_sym_2941 a :=
  aux_lem_4604 (matrixSubmoduleDef_12 g ℂ) (fun A hA => aux_lem_32027 (h A hA)) ha
theorem aux_lem_9387 {𝔩 : Lie g} {a z : AuxNs196 g ℂ} (ha : a ∈ aux_sym_2832.aux_sym_13 𝔩) (hz : z ∈ aux_sym_2832.aux_sym_13 𝔩) : a * z - z * a ∈ aux_sym_2832.aux_sym_13 𝔩 := by
  refine aux_lem_4604 ((aux_sym_2832.aux_sym_13 𝔩).comap (LinearMap.mulRight ℂ z - LinearMap.mulLeft ℂ z)) (fun A hA => ?_) ha
  refine aux_lem_4604 ((aux_sym_2832.aux_sym_13 𝔩).comap (LinearMap.mulLeft ℂ (aux_sym_2832.toC A) - LinearMap.mulRight ℂ (aux_sym_2832.toC A)))
    (fun B hB => ?_) hz
  change aux_sym_2832.toC A * aux_sym_2832.toC B - aux_sym_2832.toC B * aux_sym_2832.toC A ∈ aux_sym_2832.aux_sym_13 𝔩
  rw [← aux_sym_1751, ← aux_sym_1751, ← aux_sym_10480]
  exact aux_mem_lem_975 (𝔩.lie_mem hA hB)
def aux_sym_5619 {n K : Type} [Field K] [Fintype n] [DecidableEq n] (z : Matrix n n K) : Submodule K (Matrix n n K) :=
  LinearMap.ker (LinearMap.mulLeft K z - LinearMap.mulRight K z)
theorem aux_iff_lem_1823 {n K : Type} [Field K] [Fintype n] [DecidableEq n] {z a : Matrix n n K} :
    a ∈ aux_sym_5619 z ↔ z * a = a * z := LinearMap.mem_ker.trans sub_eq_zero

theorem aux_lem_26333 {τ : aux_sym_3628 g} (h : τ.IsSymm) : aux_sym_2941 (aux_sym_267 (aux_sym_822 τ)) := by
  refine aux_lem_22712 ofRealHom.toAddMonoidHom (a := aux_sym_822 τ) ?_
  have h1 : (τ.map re)ᵀ = τ.map re := (h.map re).eq
  have h2 : (τ.map im)ᵀ = τ.map im := (h.map im).eq
  have h3 : (τ.map im + τ.map re * (τ.map im)⁻¹ * τ.map re)ᵀ = τ.map im + τ.map re * (τ.map im)⁻¹ * τ.map re := by
    simp only [transpose_add, transpose_mul, transpose_nonsing_inv, h1, h2, Matrix.mul_assoc]
  rw [aux_sym_2941, aux_sym_822, J, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply, fromBlocks_add]
  generalize τ.map im + τ.map re * (τ.map im)⁻¹ * τ.map re = Z at h3 ⊢
  simp [transpose_nonsing_inv, h1, h2, h3]

theorem aux_lem_28021 {G : ℕ} (T : aux_sym_3628 G) : aux_sym_9036 T * aux_sym_1179 T = 0 := by simp [aux_sym_9036, aux_sym_1179, fromCols_mul_fromRows]
theorem aux_lem_29810 {T : aux_sym_3628 (g + r)} (h : (aux_sym_7649 T).det ≠ 0) (y : AuxNs196 (g + r) ℂ) :
    ev T y = 0 ↔ (aux_sym_8744 T - I • 1) * y * (aux_sym_8744 T + I • 1) = 0 := by
  have u : IsUnit (aux_sym_7649 T).det := isUnit_iff_ne_zero.2 h
  have f1 := Matrix.mul_nonsing_inv _ u
  have f2 := Matrix.nonsing_inv_mul _ u
  have hR : ∀ k : aux_sym_3628 (g + r), aux_sym_7649 T * fromRows k (0 : aux_sym_3628 (g + r)) = aux_sym_1179 T * k := fun k => by
    rw [aux_sym_7649, fromCols_mul_fromRows, Matrix.mul_zero, add_zero]
  have e : ∀ (t : ℂ) (a b : aux_sym_3628 (g + r)), (aux_sym_8744 T + t • (1 : AuxNs196 (g + r) ℂ)) * (aux_sym_7649 T * fromRows a b) =
      aux_sym_7649 T * fromRows ((I + t) • a) ((-I + t) • b) := fun t a b => by
    rw [Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, ← Matrix.mul_smul, aux_sym_8744, Matrix.mul_assoc,
      ← Matrix.mul_assoc (aux_sym_7649 T)⁻¹, f2, Matrix.one_mul, Matrix.mul_assoc, fromBlocks_mul_fromRows, ← Matrix.mul_add]
    congr 1
    ext (i | i) j <;> simp [add_mul]
  have d : ∀ M : Matrix (aux_sym_6975 (g + r)) (Fin (g + r)) ℂ,
      M = aux_sym_7649 T * fromRows ((aux_sym_7649 T)⁻¹ * M).toRows₁ ((aux_sym_7649 T)⁻¹ * M).toRows₂ := fun M => by
    rw [fromRows_toRows, ← Matrix.mul_assoc, f1, Matrix.one_mul]
  have aux_sym_4725 : I + I ≠ 0 := by rw [← two_mul]; exact mul_ne_zero two_ne_zero I_ne_zero
  rw [sub_eq_add_neg, ← neg_smul]
  change aux_sym_9036 T * y * aux_sym_1179 T = 0 ↔ _
  constructor
  · intro h0
    have h1 : y * aux_sym_1179 T = aux_sym_1179 T * (y * aux_sym_1179 T).toRows₂ := by
      rw [Matrix.mul_assoc] at h0
      generalize y * aux_sym_1179 T = M at h0 ⊢
      rw [← fromRows_toRows M, aux_sym_9036, fromCols_mul_fromRows, Matrix.one_mul, Matrix.neg_mul, add_neg_eq_zero] at h0
      conv_lhs => rw [← fromRows_toRows M, h0]
      rw [aux_sym_1179, fromRows_mul, Matrix.one_mul]
    have h2 : (aux_sym_8744 T + -I • (1 : AuxNs196 (g + r) ℂ)) * (y * aux_sym_1179 T) = 0 := by
      rw [h1, ← hR, e, add_neg_cancel, zero_smul, smul_zero, fromRows_zero, Matrix.mul_zero]
    have h3 : ∀ M : Matrix (aux_sym_6975 (g + r)) (Fin (g + r)) ℂ, 
        (aux_sym_8744 T + -I • (1 : AuxNs196 (g + r) ℂ)) * y * (aux_sym_8744 T + I • (1 : AuxNs196 (g + r) ℂ)) * M = 0 := fun M => by
      rw [Matrix.mul_assoc, d M, e, neg_add_cancel, zero_smul, hR, ← Matrix.mul_assoc, Matrix.mul_assoc _ y, h2,
        Matrix.zero_mul]
    generalize (aux_sym_8744 T + -I • 1) * y * (aux_sym_8744 T + I • 1) = X at h3 ⊢
    rw [← Matrix.mul_one X, ← fromCols_toCols (1 : AuxNs196 (g + r) ℂ), mul_fromCols, h3, h3, fromCols_zero]
  · intro h0
    have h1 := congrArg (fun X : AuxNs196 (g + r) ℂ => X * (aux_sym_7649 T * fromRows (1 : aux_sym_3628 (g + r)) (0 : aux_sym_3628 (g + r)))) h0
    simp only [Matrix.mul_assoc, e, smul_zero, Matrix.zero_mul] at h1
    rw [hR, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_smul, Matrix.mul_smul, smul_eq_zero_iff_right aux_sym_4725,
      d (y * aux_sym_1179 T), e] at h1
    have h2 := congrArg (fun X : Matrix (aux_sym_6975 (g + r)) (Fin (g + r)) ℂ => (aux_sym_7649 T)⁻¹ * X) h1
    simp only [← Matrix.mul_assoc (aux_sym_7649 T)⁻¹ (aux_sym_7649 T), f2, Matrix.one_mul, Matrix.mul_zero] at h2
    rw [← fromRows_zero, fromRows_ext_iff, ← neg_add, smul_eq_zero_iff_right (neg_ne_zero.2 aux_sym_4725)] at h2
    rw [Matrix.mul_assoc, d (y * aux_sym_1179 T), h2.2, hR, ← Matrix.mul_assoc, aux_lem_28021, Matrix.zero_mul]
theorem aux_lem_21552 {T : aux_sym_3628 (g + r)} (h : (aux_sym_7649 T).det ≠ 0) : (aux_sym_8744 T - I • 1) * (aux_sym_8744 T + I • 1) = 0 := by
  have h1 := (aux_lem_29810 h 1).1 (by rw [ev, Matrix.mul_one]; exact aux_lem_28021 T)
  rwa [Matrix.mul_one] at h1

end aux_sym_2832.aux_sym_5475.aux_sym_8961
