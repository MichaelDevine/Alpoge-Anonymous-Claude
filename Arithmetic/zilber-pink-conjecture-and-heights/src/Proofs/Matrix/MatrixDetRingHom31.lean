import Proofs.Matrix.MatrixComplexContinuousEq2

set_option autoImplicit false

noncomputable section
namespace aux_sym_2832.aux_sym_1764
open Matrix Complex aux_sym_9078 Module aux_sym_2832.aux_sym_2962
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

section
variable {R n : Type} [Field R]
def matrixDef_322 (p : Matrix (aux_sym_6975 g) n R) (q t : Matrix (Fin r) n R) : Matrix (aux_sym_6975 (g + r)) n R :=
  (fromRows p (fromRows q t)).submatrix (aux_sym_7858 g r).symm id

omit [Field R] in
theorem eq_of_matrix_lem_524 (p : Matrix (aux_sym_6975 g) n R) (q t : Matrix (Fin r) n R) (x y) :
    matrixDef_322 p q t (aux_sym_7858 g r x) y = fromRows p (fromRows q t) x y := by simp [matrixDef_322]

omit [Field R] in
theorem eq_of_matrix_lem_615 {A B : Matrix (aux_sym_6975 (g + r)) n R} (h : ∀ x y, A (aux_sym_7858 g r x) y = B (aux_sym_7858 g r x) y) : A = B := by
  ext i j
  obtain ⟨i, rfl⟩ := (aux_sym_7858 g r).surjective i
  exact h i j

omit [Field R] in
theorem eq_of_matrix_lem_856 {p p' : Matrix (aux_sym_6975 g) n R} {q t q' t' : Matrix (Fin r) n R} (h : matrixDef_322 p q t = matrixDef_322 p' q' t') :
    p = p' ∧ q = q' ∧ t = t' := by
  have k := fun x y => (eq_of_matrix_lem_524 p q t x y).symm.trans
    ((congrFun (congrFun h (aux_sym_7858 g r x)) y).trans (eq_of_matrix_lem_524 p' q' t' x y))
  exact ⟨Matrix.ext fun x y => k (.inl x) y, Matrix.ext fun x y => k (.inr (.inl x)) y,
    Matrix.ext fun x y => k (.inr (.inr x)) y⟩

theorem eq_of_matrix_lem_303 (s : R) (p : Matrix (aux_sym_6975 g) n R) (q t : Matrix (Fin r) n R) :
    s • matrixDef_322 p q t = matrixDef_322 (s • p) (s • q) (s • t) := eq_of_matrix_lem_615 fun x y => by
  rw [Matrix.smul_apply, eq_of_matrix_lem_524, eq_of_matrix_lem_524]
  rcases x with x | x | x <;> rfl

theorem eq_of_matrix_lem_359 (p p' : Matrix (aux_sym_6975 g) n R) (q t q' t' : Matrix (Fin r) n R) :
    matrixDef_322 p q t + matrixDef_322 p' q' t' = matrixDef_322 (p + p') (q + q') (t + t') := eq_of_matrix_lem_615 fun x y => by
  rw [Matrix.add_apply, eq_of_matrix_lem_524, eq_of_matrix_lem_524, eq_of_matrix_lem_524]
  rcases x with x | x | x <;> rfl

theorem eq_of_matrix_lem_458 (a : AuxNs196 g R) (v : aux_sym_8656 g r R) (v' : Matrix (Fin r) (aux_sym_6975 g) R) (S c d : aux_sym_2832.AuxNs4330 r R)
    (p : Matrix (aux_sym_6975 g) n R) (q t : Matrix (Fin r) n R) :
    aux_sym_7739 a v v' S c d * matrixDef_322 p q t = matrixDef_322 (a * p + v * t) (v' * p + (c * q + S * t)) (d * t) := by
  rw [aux_sym_7739, matrixDef_322, reindex_apply, submatrix_mul_equiv, fromBlocks_mul_fromRows, fromBlocks_mul_fromRows,
    fromCols_mul_fromRows, fromRows_mul, matrixDef_322]
  congr 1
  ext (x | x | x) y <;> simp

theorem eq_of_matrix_lem_162 (c : R) (a : AuxNs196 g R) (v : aux_sym_8656 g r R) (S : aux_sym_2832.AuxNs4330 r R) (p : Matrix (aux_sym_6975 g) n R) (q t : Matrix (Fin r) n R) :
    aux_sym_241 c a v S * matrixDef_322 p q t = matrixDef_322 (a * p + v * t) (-(vᵀ * J (Fin g) R * p) - c • q + S * t) (c • t) := by
  rw [aux_sym_241, eq_of_matrix_lem_458]
  simp only [Matrix.smul_mul, Matrix.one_mul, Matrix.neg_mul, neg_smul, sub_eq_add_neg, add_assoc]

theorem eq_of_matrix_lem_368 (γ : AuxNs196 g R) (b : aux_sym_8656 g r R) (c : aux_sym_2832.AuxNs4330 r R) (p : Matrix (aux_sym_6975 g) n R) (q t : Matrix (Fin r) n R) :
    aux_sym_175 γ b c * matrixDef_322 p q t = matrixDef_322 (γ * p + b * t)
      (-(bᵀ * J (Fin g) R * γ * p) + (q + (c - (2 : R)⁻¹ • (bᵀ * J (Fin g) R * b)) * t)) t := by
  rw [aux_sym_175, eq_of_matrix_lem_458]
  simp only [Matrix.one_mul, Matrix.neg_mul]

theorem aux_lem_25542 (p : aux_sym_8656 g r R) : aux_sym_6869 p 0 = 0 := map_zero (matrixLinearMapDef_5 g r R p)
theorem aux_eq_zero_lem_1073 (p : aux_sym_8656 g r R) : aux_sym_6869 0 p = 0 := by simp [aux_sym_6869]

theorem eq_of_ring_hom_lem_132 {S : Type} [Field S] (f : R →+* S) (γ : AuxNs196 g R) (b : aux_sym_8656 g r R) (c : aux_sym_2832.AuxNs4330 r R) :
    (aux_sym_175 γ b c).map f = aux_sym_175 (γ.map f) (b.map f) (c.map f) := by
  refine aux_eq_lem_2315 fun x y => ?_
  simp only [aux_sym_175, aux_sym_7739, Matrix.map_apply, reindex_apply, submatrix_apply, Equiv.symm_apply_apply]
  rw [← aux_sym_6333 f, ← transpose_map, ← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_mul]
  generalize bᵀ * J (Fin g) R * γ = w
  generalize bᵀ * J (Fin g) R * b = w'
  rcases x with x | x | x <;> rcases y with y | y | y <;> simp [one_apply, apply_ite f, map_ofNat]

theorem mem_of_ring_hom_lem {S : Type} [Field S] (f : R →+* S) {γ : AuxNs196 g R} (h : γ ∈ symplecticGroup (Fin g) R) :
    γ.map f ∈ symplecticGroup (Fin g) S := by
  rw [SymplecticGroup.mem_iff] at h ⊢
  rw [← aux_sym_6333 f, ← transpose_map, ← Matrix.map_mul, ← Matrix.map_mul, h]
end

theorem aux_sym_1842 (i : Fin g) (j : Fin r) : Fin.castAdd r i ≠ Fin.natAdd g j := fun h => by
  have := congrArg Fin.val h
  simp only [Fin.val_castAdd, Fin.val_natAdd] at this
  omega

theorem aux_eq_lem_3016 {T : aux_sym_3628 (g + r)} (h : T.IsSymm) :
    (aux_sym_1179 T).submatrix id (Fin.castAdd r) = matrixDef_322 (aux_sym_1179 (aux_sym_358 T)) (aux_sym_5578 T)ᵀ 0 := eq_of_matrix_lem_615 fun x y => by
  rw [eq_of_matrix_lem_524]
  rcases x with (x | x) | x | x <;> simp [aux_sym_1179, aux_sym_7858, aux_sym_358, aux_sym_5578, one_apply, h.apply, (aux_sym_1842 _ _).symm]

theorem aux_lem_1223 (T : aux_sym_3628 (g + r)) : (aux_sym_1179 T).submatrix id (Fin.natAdd g) =
    matrixDef_322 (fromRows (aux_sym_5578 T) 0) (T.submatrix (Fin.natAdd g) (Fin.natAdd g)) 1 := eq_of_matrix_lem_615 fun x y => by
  rw [eq_of_matrix_lem_524]
  rcases x with (x | x) | x | x <;> simp [aux_sym_1179, aux_sym_7858, aux_sym_5578, one_apply, aux_sym_1842]

theorem matrix_eq_lem_263 (R : Type) [Field R] : (Matrix.of fun a j => low R g j a) = matrixDef_322 (0 : aux_sym_8656 g r R) 1 0 :=
  eq_of_matrix_lem_615 fun x y => by
    rw [eq_of_matrix_lem_524]
    rcases x with (x | x) | x | x <;> simp [low, aux_sym_7858, Pi.single_apply, one_apply, aux_sym_1842]

theorem eq_of_matrix_complex_lem_5 {n : Type} (p : Matrix (aux_sym_6975 g) n ℂ) (q t : Matrix (Fin r) n ℂ) :
    aux_sym_4629 (matrixDef_322 p q t) = matrixDef_322 (aux_sym_4629 p) (aux_sym_4629 q) (aux_sym_4629 t) := eq_of_matrix_lem_615 fun x y => by
  rw [aux_sym_4629, Matrix.map_apply, eq_of_matrix_lem_524, eq_of_matrix_lem_524]
  rcases x with x | x | x <;> rfl

theorem eq_of_matrix_lem_877 {m n : Type} (A : Matrix m n ℝ) : aux_sym_4629 (aux_sym_267 A) = aux_sym_267 A := by ext; simp [aux_sym_4629, aux_sym_267]

theorem aux_eq_lem_3450 {T : aux_sym_3628 (g + r)} (h : T ∈ aux_sym_10858 g r) : aux_sym_5578 T = aux_sym_267 (aux_sym_4028 T).toRows₁ - aux_sym_358 T * aux_sym_267 (aux_sym_4028 T).toRows₂ := by
  have k := mul_nonsing_inv_cancel_left ((aux_sym_358 T).map im) ((aux_sym_5578 T).map im)
    ((isUnit_iff_isUnit_det _).1 (show ((aux_sym_358 T).map im).PosDef from h.2.2).isUnit)
  rw [aux_sym_4028, toRows₁_fromRows, toRows₂_fromRows]
  generalize ((aux_sym_358 T).map im)⁻¹ * (aux_sym_5578 T).map im = V at k
  ext a b
  have := congrFun (congrFun k a) b
  apply Complex.ext
  · simp [aux_sym_267, Matrix.mul_apply]
  · simpa [aux_sym_267, Matrix.mul_apply] using this.symm

theorem aux_eq_lem_2620 (v : aux_sym_8656 g r ℝ) : aux_sym_267 v = fromRows (aux_sym_267 v.toRows₁) (aux_sym_267 v.toRows₂) := by
  ext (i | i) j <;> rfl

theorem aux_sym_8307 {n k : Type} (p q : Matrix (Fin g) n ℂ) (x y : Matrix (Fin g) k ℂ) :
    (fromRows p q)ᵀ * J (Fin g) ℂ * fromRows x y = qᵀ * x - pᵀ * y := by
  simp only [transpose_fromRows, J, fromCols_mul_fromBlocks, fromCols_mul_fromRows]
  simp [sub_eq_add_neg]

theorem aux_sym_9072 {T : aux_sym_3628 (g + r)} (h : T ∈ aux_sym_10858 g r) : (aux_sym_267 (aux_sym_4028 T))ᵀ * J (Fin g) ℂ * aux_sym_1179 (aux_sym_358 T) = -(aux_sym_5578 T)ᵀ := by
  rw [aux_eq_lem_3450 h, aux_eq_lem_2620 (aux_sym_4028 T), aux_sym_1179, aux_sym_8307, transpose_sub, transpose_mul, (show (aux_sym_358 T).IsSymm from h.2.1).eq,
    Matrix.mul_one, neg_sub]

def U (T : aux_sym_3628 (g + r)) : AuxNs196 (g + r) ℂ := aux_sym_175 1 (aux_sym_267 (aux_sym_4028 T)) (aux_sym_9323 T)
def aux_sym_4195 (T : aux_sym_3628 (g + r)) : AuxNs196 (g + r) ℂ := aux_sym_241 I (aux_sym_267 (aux_sym_822 (aux_sym_358 T))) (I • aux_sym_267 (aux_sym_4028 T) - aux_sym_267 (aux_sym_822 (aux_sym_358 T) * aux_sym_4028 T))
  ((2 * I) • aux_sym_9323 T - (2 : ℂ)⁻¹ • aux_sym_267 (aux_sym_6869 (aux_sym_4028 T) (aux_sym_822 (aux_sym_358 T) * aux_sym_4028 T)))

def aux_sym_9461 (T : aux_sym_3628 (g + r)) : AuxNs196 (g + r) ℂ := aux_sym_241 I (aux_sym_267 (aux_sym_822 (aux_sym_358 T))) 0 0

theorem eq_of_matrix_complex_lem_255 {n : Type} (T : aux_sym_3628 (g + r)) (p : Matrix (aux_sym_6975 g) n ℂ) (q t : Matrix (Fin r) n ℂ) :
    aux_sym_9461 T * matrixDef_322 p q t = matrixDef_322 (aux_sym_267 (aux_sym_822 (aux_sym_358 T)) * p) (-I • q) (I • t) := by
  rw [aux_sym_9461, eq_of_matrix_lem_162]
  simp

theorem complex_eq_of_matrix_lem_3 {n : Type} (T : aux_sym_3628 (g + r)) (p : Matrix (aux_sym_6975 g) n ℂ) (q : Matrix (Fin r) n ℂ) :
    U T * matrixDef_322 p q 0 = matrixDef_322 p (q - (aux_sym_267 (aux_sym_4028 T))ᵀ * J (Fin g) ℂ * p) 0 := by
  rw [U, eq_of_matrix_lem_368]
  simp only [Matrix.one_mul, Matrix.mul_one, Matrix.mul_zero, add_zero, neg_add_eq_sub]

theorem complex_lem_145 {T : aux_sym_3628 (g + r)} (h : T ∈ aux_sym_10858 g r) :
    U T * matrixDef_322 (-(aux_sym_1179 (aux_sym_358 T) * aux_sym_267 (aux_sym_4028 T).toRows₂) : aux_sym_8656 g r ℂ) 0 (1 : aux_sym_2832.AuxNs4330 r ℂ) =
      (aux_sym_1179 T).submatrix id (Fin.natAdd g) := by
  rw [aux_lem_1223]
  refine (eq_of_matrix_lem_368 1 (aux_sym_267 (aux_sym_4028 T)) (aux_sym_9323 T) _ 0 1).trans ?_
  simp only [Matrix.one_mul, Matrix.mul_one, Matrix.mul_neg, neg_neg, zero_add, ← Matrix.mul_assoc, aux_sym_9072 h]
  congr 1
  · rw [aux_eq_lem_3450 h, aux_eq_lem_2620 (aux_sym_4028 T), aux_sym_1179, fromRows_mul]
    ext (i | i) j <;> simp [neg_add_eq_sub]
  · rw [aux_sym_9323, aux_eq_lem_3450 h, aux_eq_lem_2620 (aux_sym_4028 T), aux_sym_8307]
    simp only [transpose_sub, transpose_mul, (show (aux_sym_358 T).IsSymm from h.2.1).eq, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.neg_mul, Matrix.mul_assoc]
    module

theorem aux_eq_lem_4043 (l1 : AuxNs382) (aux_sym_1112 : auxDef_12460) {T : aux_sym_3628 (g + r)} (h : T ∈ aux_sym_10858 g r) :
    U T * aux_sym_9461 T = aux_sym_4195 T * U T := by
  refine (((aux_sym_1112 g r).1 ℂ).2.2 1 (one_mem _) _ _).2.2 I (aux_sym_267 (aux_sym_822 (aux_sym_358 T))) 0 0
    (aux_lem_22712 ofRealHom ((l1 g).1 (aux_sym_358 T) h.2).2.1) |>.trans ?_
  refine congrArg (· * U T) (aux_eq_lem_8458 (by simp) ?_ ?_)
  · simp only [aux_lem_7235, Matrix.one_mul, inv_one, Matrix.mul_one]
    abel
  · simp only [aux_lem_7235, aux_eq_lem_8070, Matrix.one_mul, inv_one, Matrix.mul_one, aux_lem_25542]
    abel

theorem aux_lem_19663 (l1 : AuxNs382) (aux_sym_1112 : auxDef_12460) {T : aux_sym_3628 (g + r)} (h : T ∈ aux_sym_10858 g r) : complexDef_382 T (aux_sym_4195 T) := by
  have h_step_28554 : aux_sym_267 (aux_sym_822 (aux_sym_358 T)) * aux_sym_1179 (aux_sym_358 T) = I • aux_sym_1179 (aux_sym_358 T) := (((l1 g).1 (aux_sym_358 T) h.2).2.2.2.2 _).2 rfl
  have aux_sym_7358 : ∀ {n : Type} (μ : ℂ) (X : Matrix (aux_sym_6975 (g + r)) n ℂ), aux_sym_9461 T * X = μ • X →
      aux_sym_4195 T * (U T * X) = μ • (U T * X) := fun μ X e => by
    rw [← Matrix.mul_assoc, ← aux_eq_lem_4043 l1 aux_sym_1112 h, Matrix.mul_assoc, e, Matrix.mul_smul]
  have e1 := aux_sym_7358 I (matrixDef_322 (aux_sym_1179 (aux_sym_358 T)) 0 0) (by rw [eq_of_matrix_complex_lem_255, eq_of_matrix_lem_303]; simp [h_step_28554])
  have e2 := aux_sym_7358 I (matrixDef_322 (-(aux_sym_1179 (aux_sym_358 T) * aux_sym_267 (aux_sym_4028 T).toRows₂) : aux_sym_8656 g r ℂ) 0 (1 : aux_sym_2832.AuxNs4330 r ℂ)) (by
    rw [eq_of_matrix_complex_lem_255, eq_of_matrix_lem_303]
    simp [← Matrix.mul_assoc, h_step_28554])
  have aux_sym_7858 := aux_sym_7358 (-I) (matrixDef_322 (aux_sym_4629 (aux_sym_1179 (aux_sym_358 T))) 0 0) (by
    have := congrArg aux_sym_4629 h_step_28554
    rw [aux_lem_9933, eq_of_matrix_lem_877, complex_eq_of_matrix_lem_56, conj_I] at this
    rw [eq_of_matrix_complex_lem_255, eq_of_matrix_lem_303]
    simp [this])
  have aux_sym_755 := aux_sym_7358 (-I) (matrixDef_322 (0 : aux_sym_8656 g r ℂ) 1 0) (by rw [eq_of_matrix_complex_lem_255, eq_of_matrix_lem_303]; simp)
  have k := congrArg aux_sym_4629 (aux_sym_9072 h)
  rw [aux_lem_9933, aux_lem_9933, show aux_sym_4629 (aux_sym_267 (aux_sym_4028 T))ᵀ = (aux_sym_267 (aux_sym_4028 T))ᵀ from eq_of_matrix_lem_877 (aux_sym_4028 T)ᵀ,
    show aux_sym_4629 (J (Fin g) ℂ) = J (Fin g) ℂ from aux_sym_6333 _] at k
  rw [complex_eq_of_matrix_lem_3, aux_sym_9072 h, zero_sub, neg_neg, ← aux_eq_lem_3016 h.1] at e1
  rw [complex_lem_145 h] at e2
  rw [complex_eq_of_matrix_lem_3, k, show 0 - aux_sym_4629 (-(aux_sym_5578 T)ᵀ) = aux_sym_4629 (aux_sym_5578 T)ᵀ by ext; simp [aux_sym_4629], ← aux_lem_27051, ← eq_of_matrix_complex_lem_5, ← aux_eq_lem_3016 h.1] at aux_sym_7858
  rw [complex_eq_of_matrix_lem_3, Matrix.mul_zero, sub_zero, ← matrix_eq_lem_263] at aux_sym_755
  refine ⟨?_, fun i => funext fun a => congrFun (congrFun aux_sym_7858 a) i, fun j => funext fun a => congrFun (congrFun aux_sym_755 a) j⟩
  ext a b
  induction b using Fin.addCases with
  | left b => exact congrFun (congrFun e1 a) b
  | right b => exact congrFun (congrFun e2 a) b

def AuxStruct196 (T : aux_sym_3628 (g + r)) : Matrix (aux_sym_6975 (g + r)) (Fin (g + r)) ℂ := Matrix.of fun a =>
  Fin.addCases (fun i => star (aux_sym_1179 T a (Fin.castAdd r i))) fun j => low ℂ g j a

theorem aux_eq_lem_8328 (T : aux_sym_3628 (g + r)) : aux_sym_7649 T = fromCols (aux_sym_1179 T) (AuxStruct196 T) := rfl

theorem iff_of_complex_lem_86 (T : aux_sym_3628 (g + r)) (A : AuxNs196 (g + r) ℂ) :
    complexDef_382 T A ↔ A * aux_sym_1179 T = I • aux_sym_1179 T ∧ A * AuxStruct196 T = -I • AuxStruct196 T := by
  refine and_congr_right fun _ => ⟨fun h => ?_, fun h => ⟨fun i => funext fun a => ?_, fun j => funext fun a => ?_⟩⟩
  · ext a b
    induction b using Fin.addCases with
    | left b =>
      simp only [AuxStruct196, Matrix.mul_apply, Matrix.smul_apply, of_apply, Fin.addCases_left]
      exact congrFun (h.1 b) a
    | right b =>
      simp only [AuxStruct196, Matrix.mul_apply, Matrix.smul_apply, of_apply, Fin.addCases_right]
      exact congrFun (h.2 b) a
  · have := congrFun (congrFun h a) (Fin.castAdd r i)
    simp only [AuxStruct196, Matrix.mul_apply, Matrix.smul_apply, of_apply, Fin.addCases_left] at this
    exact this
  · have := congrFun (congrFun h a) (Fin.natAdd g j)
    simp only [AuxStruct196, Matrix.mul_apply, Matrix.smul_apply, of_apply, Fin.addCases_right] at this
    exact this

theorem det_ne_zero_of_complex_lem_2 {T : aux_sym_3628 (g + r)} {A : AuxNs196 (g + r) ℂ} (h : complexDef_382 T A) : (aux_sym_7649 T).det ≠ 0 := by
  obtain ⟨h1, h2⟩ := (iff_of_complex_lem_86 T A).1 h
  intro h0
  obtain ⟨x, x0, hx⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  rw [aux_eq_lem_8328, fromCols_mulVec] at hx
  have k := congrArg (A *ᵥ ·) hx
  simp only [mulVec_add, mulVec_mulVec, h1, h2, Matrix.smul_mulVec, mulVec_zero] at k
  have aux_sym_5336 : aux_sym_1179 T *ᵥ (x ∘ Sum.inl) = 0 :=
    aux_lem_114 (t := 2 * I) (by simp) (by linear_combination (norm := module) k + I • hx)
  rw [aux_sym_5336, zero_add] at hx
  have aux_sym_5555 : ∀ i, x (.inr (Fin.castAdd r i)) = 0 := fun i => by
    simpa [AuxStruct196, mulVec, dotProduct, Fin.sum_univ_add, aux_sym_1179, low, one_apply, apply_ite (starRingEnd ℂ)] using
      congrFun hx (.inr (Fin.castAdd r i))
  apply x0
  funext a
  rcases a with a | a
  · simpa [aux_sym_1179, fromRows_mulVec] using congrFun aux_sym_5336 (.inr a)
  · induction a using Fin.addCases with
    | left i => exact aux_sym_5555 i
    | right j =>
      simpa [AuxStruct196, mulVec, dotProduct, Fin.sum_univ_add, aux_sym_5555, low, Pi.single_apply] using
        congrFun hx (.inl (Fin.natAdd g j))

theorem aux_iff_lem_517 {T : aux_sym_3628 (g + r)} (d : (aux_sym_7649 T).det ≠ 0) (A : AuxNs196 (g + r) ℂ) : complexDef_382 T A ↔ A = aux_sym_8744 T := by
  have e : A * aux_sym_7649 T = aux_sym_7649 T * (fromBlocks (I • 1) 0 0 (-I • 1) : AuxNs196 (g + r) ℂ) ↔ complexDef_382 T A := by
    rw [iff_of_complex_lem_86, aux_eq_lem_8328, mul_fromCols, fromCols_mul_fromBlocks, fromCols_ext_iff]
    simp
  rw [← e, aux_sym_8744]
  exact ⟨fun h => by rw [← h, mul_nonsing_inv_cancel_right _ _ d.isUnit],
    fun h => by rw [h, nonsing_inv_mul_cancel_right _ _ d.isUnit]⟩

theorem eq_of_det_lem_35 {T : aux_sym_3628 (g + r)} (d : (aux_sym_7649 T).det ≠ 0) : aux_sym_9036 T * aux_sym_8744 T = -I • aux_sym_9036 T := by
  have : aux_sym_9036 T * aux_sym_7649 T * (fromBlocks (I • 1) 0 0 (-I • 1) : AuxNs196 (g + r) ℂ) = -I • (aux_sym_9036 T * aux_sym_7649 T) := by
    rw [aux_eq_lem_8328, mul_fromCols, aux_eq_zero_lem_1882, fromCols_mul_fromBlocks]
    ext i (j | j) <;> simp
  rw [aux_sym_8744, ← Matrix.mul_assoc, ← Matrix.mul_assoc, this, Matrix.smul_mul, mul_nonsing_inv_cancel_right _ _ d.isUnit]

theorem aux_sym_7671 {G : ℕ} (T T' : aux_sym_3628 G) : aux_sym_9036 T' * aux_sym_1179 T = T - T' := by
  simp [aux_sym_9036, aux_sym_1179, fromCols_mul_fromRows, sub_eq_add_neg]

theorem aux_lem_13777 {T T' : aux_sym_3628 (g + r)} (d : (aux_sym_7649 T).det ≠ 0) (d' : (aux_sym_7649 T').det ≠ 0) (e : aux_sym_8744 T = aux_sym_8744 T') : T = T' := by
  have h := Matrix.mul_assoc (aux_sym_9036 T') (aux_sym_8744 T') (aux_sym_1179 T)
  rw [eq_of_det_lem_35 d', ← e, ((iff_of_complex_lem_86 T _).1 ((aux_iff_lem_517 d _).2 rfl)).1, Matrix.smul_mul, Matrix.mul_smul, aux_sym_7671] at h
  exact sub_eq_zero.1 (aux_lem_114 (t := 2 * I) (by simp) (by linear_combination (norm := module) -h))

theorem aux_lem_17282 {α β : AuxNs196 (g + r) ℚ} (h : aux_decl_405 α) (k : aux_decl_405 β) : aux_decl_405 (α * β) :=
  ⟨mul_mem h.1 k.1, fun j => by rw [← mulVec_mulVec, k.2, h.2]⟩

theorem aux_sym_4137 (l1 : AuxNs382) (aux_sym_1247 : AuxNs459) (aux_sym_1112 : auxDef_12460) (aux_sym_9946 : auxDef_13014) : auxDef_11251 := by
  intro g r
  have A : ∀ T ∈ aux_sym_10858 g r, (aux_sym_7649 T).det ≠ 0 ∧ aux_sym_8744 T = aux_sym_4195 T := fun T h =>
    ⟨det_ne_zero_of_complex_lem_2 (aux_lem_19663 l1 aux_sym_1112 h), ((aux_iff_lem_517 (det_ne_zero_of_complex_lem_2 (aux_lem_19663 l1 aux_sym_1112 h)) _).1 (aux_lem_19663 l1 aux_sym_1112 h)).symm⟩
  have B : ∀ T ∈ aux_sym_10858 g r, ∀ α, aux_decl_405 α → complexDef_601 α T ∈ aux_sym_10858 g r ∧ aux_sym_8744 (complexDef_601 α T) = aux_sym_2832.toC α * aux_sym_8744 T * (aux_sym_2832.toC α)⁻¹ := by
    intro T h α hα
    obtain ⟨γ, hγ, b, c, hc, rfl⟩ := (((aux_sym_1112 g r).1 ℚ).1 α).1 hα
    obtain ⟨t1, t2, -⟩ := (aux_sym_9946 g r).1 T h
    have aux_sym_9222 := ((aux_sym_9946 g r).2.1 (aux_sym_358 T) h.2 (aux_sym_4028 T) (aux_sym_9323 T) t2).2.2.2.2 γ hγ b c hc
    rw [t1] at aux_sym_9222
    obtain ⟨s1, s2, -⟩ := ((aux_sym_1247 g).2.2.2 γ hγ).2 (aux_sym_358 T) h.2
    have bs : (aux_sym_6869 (aux_sym_4062 b) (toR γ * aux_sym_4028 T)).IsSymm := by
      simp only [aux_sym_6869, Matrix.IsSymm, transpose_sub, transpose_mul, transpose_transpose, J_transpose, Matrix.neg_mul,
        Matrix.mul_neg, Matrix.mul_assoc]
      abel
    obtain ⟨u1, aux_sym_8753, aux_sym_10939, u4, -⟩ := (aux_sym_9946 g r).2.1 _ s1 (toR γ * aux_sym_4028 T + aux_sym_4062 b) _
      (t2.add (((hc.map (Rat.cast : ℚ → ℝ)).add (bs.smul (2 : ℝ)⁻¹)).map ofReal))
    have h_step_10051 : complexDef_601 (aux_sym_175 γ b c) T ∈ aux_sym_10858 g r := aux_sym_9222 ▸ u1
    have h_step_19389 : aux_sym_358 (complexDef_601 (aux_sym_175 γ b c) T) = complexDef_601 γ (aux_sym_358 T) := aux_sym_9222 ▸ aux_sym_8753
    have h_step_42727 : aux_sym_4028 (complexDef_601 (aux_sym_175 γ b c) T) = toR γ * aux_sym_4028 T + aux_sym_4062 b := aux_sym_9222 ▸ aux_sym_10939
    have h_step_34991 : aux_sym_9323 (complexDef_601 (aux_sym_175 γ b c) T) = aux_sym_9323 T + aux_sym_267 (aux_sym_4062 c + (2 : ℝ)⁻¹ • aux_sym_6869 (aux_sym_4062 b) (toR γ * aux_sym_4028 T)) := aux_sym_9222 ▸ u4
    have hd := SymplecticGroup.symplectic_det (mem_of_ring_hom_lem (Rat.castHom ℂ) hα.1)
    have hγ' : aux_sym_267 (toR γ) ∈ symplecticGroup (Fin g) ℂ := mem_of_ring_hom_lem (Rat.castHom ℂ) hγ
    have eα : aux_sym_2832.toC (aux_sym_175 γ b c) = aux_sym_175 (aux_sym_267 (toR γ)) (aux_sym_267 (aux_sym_4062 b)) (aux_sym_267 (aux_sym_4062 c)) := eq_of_ring_hom_lem_132 (Rat.castHom ℂ) γ b c
    generalize complexDef_601 (aux_sym_175 γ b c) T = T' at *
    obtain ⟨aux_sym_6713, -, aux_sym_7426⟩ := (aux_sym_1112 g r).1 ℂ
    have aux_sym_5336 : aux_sym_2832.toC (aux_sym_175 γ b c) * U T = U T' * aux_sym_175 (aux_sym_267 (toR γ)) (0 : aux_sym_8656 g r ℂ) 0 := by
      rw [eα, U, U, (aux_sym_7426 _ hγ' _ _).2.1, (aux_sym_7426 1 (one_mem _) _ _).2.1, h_step_42727, h_step_34991, ← aux_lem_7235, ← aux_eq_lem_8070]
      simp only [Matrix.mul_one, Matrix.one_mul, aux_lem_25542, smul_zero, add_zero]
      generalize aux_sym_6869 (aux_sym_4062 b) (toR γ * aux_sym_4028 T) = β
      generalize toR γ * aux_sym_4028 T = w
      congr 1 <;> ext <;> simp [aux_sym_267] <;> ring
    have aux_sym_5555 : aux_sym_175 (aux_sym_267 (toR γ)) (0 : aux_sym_8656 g r ℂ) 0 * aux_sym_9461 T = aux_sym_9461 T' * aux_sym_175 (aux_sym_267 (toR γ)) (0 : aux_sym_8656 g r ℂ) 0 := by
      rw [aux_sym_9461, aux_sym_9461, (aux_sym_7426 _ hγ' _ _).2.2 I (aux_sym_267 (aux_sym_822 (aux_sym_358 T))) 0 0 (aux_lem_22712 ofRealHom ((l1 g).1 (aux_sym_358 T) h.2).2.1), h_step_19389, s2, aux_lem_7235,
        aux_lem_7235, inv_eq_right_inv (B := aux_sym_267 (toR γ)⁻¹) (by
          rw [← aux_lem_7235, mul_nonsing_inv _ (show IsUnit (toR γ).det from
            SymplecticGroup.symplectic_det (mem_of_ring_hom_lem (Rat.castHom ℝ) hγ))]
          exact Matrix.map_one _ ofReal_zero ofReal_one)]
      simp [aux_lem_25542]
    have aux_sym_3657 : IsUnit (U T).det := SymplecticGroup.symplectic_det ((aux_sym_6713 _).2 ⟨1, one_mem _, _, _, t2, rfl⟩).1
    have aux_sym_9236 : aux_sym_4195 T' * aux_sym_2832.toC (aux_sym_175 γ b c) * U T = aux_sym_2832.toC (aux_sym_175 γ b c) * aux_sym_4195 T * U T := by
      rw [mul_assoc, aux_sym_5336, ← mul_assoc, ← aux_eq_lem_4043 l1 aux_sym_1112 h_step_10051, mul_assoc, ← aux_sym_5555, ← mul_assoc, ← aux_sym_5336, mul_assoc, aux_eq_lem_4043 l1 aux_sym_1112 h,
        mul_assoc]
    have aux_sym_4183 := congrArg (· * (U T)⁻¹) aux_sym_9236
    simp only [mul_nonsing_inv_cancel_right _ _ aux_sym_3657] at aux_sym_4183
    refine ⟨h_step_10051, ?_⟩
    rw [(A T h).2, (A T' h_step_10051).2, ← aux_sym_4183]
    exact (mul_nonsing_inv_cancel_right _ _ hd).symm
  refine fun T h => ⟨(A T h).1, aux_iff_lem_517 (A T h).1, (A T h).2, fun α hα =>
    ⟨(B T h α hα).1, (B T h α hα).2, fun β hβ => ?_⟩⟩
  refine aux_lem_13777 (A _ (B T h _ (aux_lem_17282 hβ hα)).1).1 (A _ (B _ (B T h α hα).1 β hβ).1).1 ?_
  rw [(B T h _ (aux_lem_17282 hβ hα)).2, (B _ (B T h α hα).1 β hβ).2, (B T h α hα).2, aux_sym_1751, Matrix.mul_inv_rev]
  simp only [mul_assoc]

end aux_sym_2832.aux_sym_1764
