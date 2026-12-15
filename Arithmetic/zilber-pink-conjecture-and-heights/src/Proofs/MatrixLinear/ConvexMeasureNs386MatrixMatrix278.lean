import Proofs.MatrixLinear.MatrixLinearNs826MatrixLinearEq

set_option autoImplicit false

noncomputable section
namespace OptimalSubvarieties.ConvexMeasureNs386
open Matrix Complex MatrixLinearNs2372 Module OptimalSubvarieties.MatrixLinearNs826
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

section
variable {R n : Type} [Field R]
def matrixMatrixDef_278 (p : Matrix (artinGaloisDef_1040 g) n R) (q t : Matrix (Fin r) n R) : Matrix (artinGaloisDef_1040 (g + r)) n R :=
  (fromRows p (fromRows q t)).submatrix (matrix_linear_eq_lem_9940 g r).symm id

omit [Field R] in
theorem matrix_linear_eq_of_matrix_lem_804 (p : Matrix (artinGaloisDef_1040 g) n R) (q t : Matrix (Fin r) n R) (x y) :
    matrixMatrixDef_278 p q t (matrix_linear_eq_lem_9940 g r x) y = fromRows p (fromRows q t) x y := by simp [matrixMatrixDef_278]

omit [Field R] in
theorem matrix_linear_eq_of_matrix_lem_920 {A B : Matrix (artinGaloisDef_1040 (g + r)) n R} (h : ∀ x y, A (matrix_linear_eq_lem_9940 g r x) y = B (matrix_linear_eq_lem_9940 g r x) y) : A = B := by
  ext i j
  obtain ⟨i, rfl⟩ := (matrix_linear_eq_lem_9940 g r).surjective i
  exact h i j

omit [Field R] in
theorem matrix_linear_eq_of_matrix_lem_1310 {p p' : Matrix (artinGaloisDef_1040 g) n R} {q t q' t' : Matrix (Fin r) n R} (h : matrixMatrixDef_278 p q t = matrixMatrixDef_278 p' q' t') :
    p = p' ∧ q = q' ∧ t = t' := by
  have k := fun x y => (matrix_linear_eq_of_matrix_lem_804 p q t x y).symm.trans
    ((congrFun (congrFun h (matrix_linear_eq_lem_9940 g r x)) y).trans (matrix_linear_eq_of_matrix_lem_804 p' q' t' x y))
  exact ⟨Matrix.ext fun x y => k (.inl x) y, Matrix.ext fun x y => k (.inr (.inl x)) y,
    Matrix.ext fun x y => k (.inr (.inr x)) y⟩

theorem matrix_linear_eq_of_matrix_lem_466 (s : R) (p : Matrix (artinGaloisDef_1040 g) n R) (q t : Matrix (Fin r) n R) :
    s • matrixMatrixDef_278 p q t = matrixMatrixDef_278 (s • p) (s • q) (s • t) := matrix_linear_eq_of_matrix_lem_920 fun x y => by
  rw [Matrix.smul_apply, matrix_linear_eq_of_matrix_lem_804, matrix_linear_eq_of_matrix_lem_804]
  rcases x with x | x | x <;> rfl

theorem matrix_linear_eq_of_matrix_lem_560 (p p' : Matrix (artinGaloisDef_1040 g) n R) (q t q' t' : Matrix (Fin r) n R) :
    matrixMatrixDef_278 p q t + matrixMatrixDef_278 p' q' t' = matrixMatrixDef_278 (p + p') (q + q') (t + t') := matrix_linear_eq_of_matrix_lem_920 fun x y => by
  rw [Matrix.add_apply, matrix_linear_eq_of_matrix_lem_804, matrix_linear_eq_of_matrix_lem_804, matrix_linear_eq_of_matrix_lem_804]
  rcases x with x | x | x <;> rfl

theorem matrix_linear_eq_of_matrix_lem_706 (a : AbelianHeightsNs14 g R) (v : MatrixLinearNs2262 g r R) (v' : Matrix (Fin r) (artinGaloisDef_1040 g) R) (S c d : OptimalSubvarieties.MatrixLinearNs1734 r R)
    (p : Matrix (artinGaloisDef_1040 g) n R) (q t : Matrix (Fin r) n R) :
    core_arithmetic_eq_lem_17920 a v v' S c d * matrixMatrixDef_278 p q t = matrixMatrixDef_278 (a * p + v * t) (v' * p + (c * q + S * t)) (d * t) := by
  rw [core_arithmetic_eq_lem_17920, matrixMatrixDef_278, reindex_apply, submatrix_mul_equiv, fromBlocks_mul_fromRows, fromBlocks_mul_fromRows,
    fromCols_mul_fromRows, fromRows_mul, matrixMatrixDef_278]
  congr 1
  ext (x | x | x) y <;> simp

theorem matrix_linear_eq_of_matrix_lem_252 (c : R) (a : AbelianHeightsNs14 g R) (v : MatrixLinearNs2262 g r R) (S : OptimalSubvarieties.MatrixLinearNs1734 r R) (p : Matrix (artinGaloisDef_1040 g) n R) (q t : Matrix (Fin r) n R) :
    linearRecurrenceDef c a v S * matrixMatrixDef_278 p q t = matrixMatrixDef_278 (a * p + v * t) (-(vᵀ * J (Fin g) R * p) - c • q + S * t) (c • t) := by
  rw [linearRecurrenceDef, matrix_linear_eq_of_matrix_lem_706]
  simp only [Matrix.smul_mul, Matrix.one_mul, Matrix.neg_mul, neg_smul, sub_eq_add_neg, add_assoc]

theorem matrix_linear_eq_of_matrix_lem_580 (γ : AbelianHeightsNs14 g R) (b : MatrixLinearNs2262 g r R) (c : OptimalSubvarieties.MatrixLinearNs1734 r R) (p : Matrix (artinGaloisDef_1040 g) n R) (q t : Matrix (Fin r) n R) :
    combinatorics_graph_eq_lem_20 γ b c * matrixMatrixDef_278 p q t = matrixMatrixDef_278 (γ * p + b * t)
      (-(bᵀ * J (Fin g) R * γ * p) + (q + (c - (2 : R)⁻¹ • (bᵀ * J (Fin g) R * b)) * t)) t := by
  rw [combinatorics_graph_eq_lem_20, matrix_linear_eq_of_matrix_lem_706]
  simp only [Matrix.one_mul, Matrix.neg_mul]

theorem matrix_linear_eq_zero_lem_1312 (p : MatrixLinearNs2262 g r R) : matrixLinearDef_962 p 0 = 0 := map_zero (matrixDef_206 g r R p)
theorem matrix_linear_eq_zero_lem_822 (p : MatrixLinearNs2262 g r R) : matrixLinearDef_962 0 p = 0 := by simp [matrixLinearDef_962]

theorem matrix_linear_eq_lem_3796 {S : Type} [Field S] (f : R →+* S) (γ : AbelianHeightsNs14 g R) (b : MatrixLinearNs2262 g r R) (c : OptimalSubvarieties.MatrixLinearNs1734 r R) :
    (combinatorics_graph_eq_lem_20 γ b c).map f = combinatorics_graph_eq_lem_20 (γ.map f) (b.map f) (c.map f) := by
  refine matrix_linear_eq_lem_1836 fun x y => ?_
  simp only [combinatorics_graph_eq_lem_20, core_arithmetic_eq_lem_17920, Matrix.map_apply, reindex_apply, submatrix_apply, Equiv.symm_apply_apply]
  rw [← abs_lt_lem_276 f, ← transpose_map, ← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_mul]
  generalize bᵀ * J (Fin g) R * γ = w
  generalize bᵀ * J (Fin g) R * b = w'
  rcases x with x | x | x <;> rcases y with y | y | y <;> simp [one_apply, apply_ite f, map_ofNat]

theorem matrix_linear_mem_lem_28 {S : Type} [Field S] (f : R →+* S) {γ : AbelianHeightsNs14 g R} (h : γ ∈ symplecticGroup (Fin g) R) :
    γ.map f ∈ symplecticGroup (Fin g) S := by
  rw [SymplecticGroup.mem_iff] at h ⊢
  rw [← abs_lt_lem_276 f, ← transpose_map, ← Matrix.map_mul, ← Matrix.map_mul, h]
end

theorem matrix_linear_ne_lem_14 (i : Fin g) (j : Fin r) : Fin.castAdd r i ≠ Fin.natAdd g j := fun h => by
  have := congrArg Fin.val h
  simp only [Fin.val_castAdd, Fin.val_natAdd] at this
  omega

theorem matrix_linear_eq_lem_2418 {T : ArtinGaloisNs1088 (g + r)} (h : T.IsSymm) :
    (matrixDef_106 T).submatrix id (Fin.castAdd r) = matrixMatrixDef_278 (matrixDef_106 (tau_2 T)) (submoduleDef_176 T)ᵀ 0 := matrix_linear_eq_of_matrix_lem_920 fun x y => by
  rw [matrix_linear_eq_of_matrix_lem_804]
  rcases x with (x | x) | x | x <;> simp [matrixDef_106, matrix_linear_eq_lem_9940, tau_2, submoduleDef_176, one_apply, h.apply, (matrix_linear_ne_lem_14 _ _).symm]

theorem matrix_linear_eq_lem_484 (T : ArtinGaloisNs1088 (g + r)) : (matrixDef_106 T).submatrix id (Fin.natAdd g) =
    matrixMatrixDef_278 (fromRows (submoduleDef_176 T) 0) (T.submatrix (Fin.natAdd g) (Fin.natAdd g)) 1 := matrix_linear_eq_of_matrix_lem_920 fun x y => by
  rw [matrix_linear_eq_of_matrix_lem_804]
  rcases x with (x | x) | x | x <;> simp [matrixDef_106, matrix_linear_eq_lem_9940, submoduleDef_176, one_apply, matrix_linear_ne_lem_14]

theorem matrix_abs_lt_lem_62 (R : Type) [Field R] : (Matrix.of fun a j => low R g j a) = matrixMatrixDef_278 (0 : MatrixLinearNs2262 g r R) 1 0 :=
  matrix_linear_eq_of_matrix_lem_920 fun x y => by
    rw [matrix_linear_eq_of_matrix_lem_804]
    rcases x with (x | x) | x | x <;> simp [low, matrix_linear_eq_lem_9940, Pi.single_apply, one_apply, matrix_linear_ne_lem_14]

theorem matrix_linear_eq_of_matrix_lem_26 {n : Type} (p : Matrix (artinGaloisDef_1040 g) n ℂ) (q t : Matrix (Fin r) n ℂ) :
    val_lt_lem_128 (matrixMatrixDef_278 p q t) = matrixMatrixDef_278 (val_lt_lem_128 p) (val_lt_lem_128 q) (val_lt_lem_128 t) := matrix_linear_eq_of_matrix_lem_920 fun x y => by
  rw [val_lt_lem_128, Matrix.map_apply, matrix_linear_eq_of_matrix_lem_804, matrix_linear_eq_of_matrix_lem_804]
  rcases x with x | x | x <;> rfl

theorem matrix_linear_mem_of_matrix_lem_76 {m n : Type} (A : Matrix m n ℝ) : val_lt_lem_128 (matrixMatrixDef_14 A) = matrixMatrixDef_14 A := by ext; simp [val_lt_lem_128, matrixMatrixDef_14]

theorem matrix_linear_eq_lem_2794 {T : ArtinGaloisNs1088 (g + r)} (h : T ∈ absDef_574 g r) : submoduleDef_176 T = matrixMatrixDef_14 (polynomial_rings_eq_lem_2610 T).toRows₁ - tau_2 T * matrixMatrixDef_14 (polynomial_rings_eq_lem_2610 T).toRows₂ := by
  have k := mul_nonsing_inv_cancel_left ((tau_2 T).map im) ((submoduleDef_176 T).map im)
    ((isUnit_iff_isUnit_det _).1 (show ((tau_2 T).map im).PosDef from h.2.2).isUnit)
  rw [polynomial_rings_eq_lem_2610, toRows₁_fromRows, toRows₂_fromRows]
  generalize ((tau_2 T).map im)⁻¹ * (submoduleDef_176 T).map im = V at k
  ext a b
  have := congrFun (congrFun k a) b
  apply Complex.ext
  · simp [matrixMatrixDef_14, Matrix.mul_apply]
  · simpa [matrixMatrixDef_14, Matrix.mul_apply] using this.symm

theorem matrix_abs_lt_lem_14 (v : MatrixLinearNs2262 g r ℝ) : matrixMatrixDef_14 v = fromRows (matrixMatrixDef_14 v.toRows₁) (matrixMatrixDef_14 v.toRows₂) := by
  ext (i | i) j <;> rfl

theorem matrix_linear_eq_of_matrix_lem_1076 {n k : Type} (p q : Matrix (Fin g) n ℂ) (x y : Matrix (Fin g) k ℂ) :
    (fromRows p q)ᵀ * J (Fin g) ℂ * fromRows x y = qᵀ * x - pᵀ * y := by
  simp only [transpose_fromRows, J, fromCols_mul_fromBlocks, fromCols_mul_fromRows]
  simp [sub_eq_add_neg]

theorem matrix_eq_lem_2474 {T : ArtinGaloisNs1088 (g + r)} (h : T ∈ absDef_574 g r) : (matrixMatrixDef_14 (polynomial_rings_eq_lem_2610 T))ᵀ * J (Fin g) ℂ * matrixDef_106 (tau_2 T) = -(submoduleDef_176 T)ᵀ := by
  rw [matrix_linear_eq_lem_2794 h, matrix_abs_lt_lem_14 (polynomial_rings_eq_lem_2610 T), matrixDef_106, matrix_linear_eq_of_matrix_lem_1076, transpose_sub, transpose_mul, (show (tau_2 T).IsSymm from h.2.1).eq,
    Matrix.mul_one, neg_sub]

def U (T : ArtinGaloisNs1088 (g + r)) : AbelianHeightsNs14 (g + r) ℂ := combinatorics_graph_eq_lem_20 1 (matrixMatrixDef_14 (polynomial_rings_eq_lem_2610 T)) (matrixLinearDef_1370 T)
def matrixLinearDef_602 (T : ArtinGaloisNs1088 (g + r)) : AbelianHeightsNs14 (g + r) ℂ := linearRecurrenceDef I (matrixMatrixDef_14 (artinGaloisDef_132 (tau_2 T))) (I • matrixMatrixDef_14 (polynomial_rings_eq_lem_2610 T) - matrixMatrixDef_14 (artinGaloisDef_132 (tau_2 T) * polynomial_rings_eq_lem_2610 T))
  ((2 * I) • matrixLinearDef_1370 T - (2 : ℂ)⁻¹ • matrixMatrixDef_14 (matrixLinearDef_962 (polynomial_rings_eq_lem_2610 T) (artinGaloisDef_132 (tau_2 T) * polynomial_rings_eq_lem_2610 T)))

def ConvexMeasureNs1902 (T : ArtinGaloisNs1088 (g + r)) : AbelianHeightsNs14 (g + r) ℂ := linearRecurrenceDef I (matrixMatrixDef_14 (artinGaloisDef_132 (tau_2 T))) 0 0

theorem matrix_linear_eq_of_matrix_lem_1212 {n : Type} (T : ArtinGaloisNs1088 (g + r)) (p : Matrix (artinGaloisDef_1040 g) n ℂ) (q t : Matrix (Fin r) n ℂ) :
    ConvexMeasureNs1902 T * matrixMatrixDef_278 p q t = matrixMatrixDef_278 (matrixMatrixDef_14 (artinGaloisDef_132 (tau_2 T)) * p) (-I • q) (I • t) := by
  rw [ConvexMeasureNs1902, matrix_linear_eq_of_matrix_lem_252]
  simp

theorem matrix_linear_eq_of_matrix_lem_42 {n : Type} (T : ArtinGaloisNs1088 (g + r)) (p : Matrix (artinGaloisDef_1040 g) n ℂ) (q : Matrix (Fin r) n ℂ) :
    U T * matrixMatrixDef_278 p q 0 = matrixMatrixDef_278 p (q - (matrixMatrixDef_14 (polynomial_rings_eq_lem_2610 T))ᵀ * J (Fin g) ℂ * p) 0 := by
  rw [U, matrix_linear_eq_of_matrix_lem_580]
  simp only [Matrix.one_mul, Matrix.mul_one, Matrix.mul_zero, add_zero, neg_add_eq_sub]

theorem matrix_linear_eq_lem_4980 {T : ArtinGaloisNs1088 (g + r)} (h : T ∈ absDef_574 g r) :
    U T * matrixMatrixDef_278 (-(matrixDef_106 (tau_2 T) * matrixMatrixDef_14 (polynomial_rings_eq_lem_2610 T).toRows₂) : MatrixLinearNs2262 g r ℂ) 0 (1 : OptimalSubvarieties.MatrixLinearNs1734 r ℂ) =
      (matrixDef_106 T).submatrix id (Fin.natAdd g) := by
  rw [matrix_linear_eq_lem_484]
  refine (matrix_linear_eq_of_matrix_lem_580 1 (matrixMatrixDef_14 (polynomial_rings_eq_lem_2610 T)) (matrixLinearDef_1370 T) _ 0 1).trans ?_
  simp only [Matrix.one_mul, Matrix.mul_one, Matrix.mul_neg, neg_neg, zero_add, ← Matrix.mul_assoc, matrix_eq_lem_2474 h]
  congr 1
  · rw [matrix_linear_eq_lem_2794 h, matrix_abs_lt_lem_14 (polynomial_rings_eq_lem_2610 T), matrixDef_106, fromRows_mul]
    ext (i | i) j <;> simp [neg_add_eq_sub]
  · rw [matrixLinearDef_1370, matrix_linear_eq_lem_2794 h, matrix_abs_lt_lem_14 (polynomial_rings_eq_lem_2610 T), matrix_linear_eq_of_matrix_lem_1076]
    simp only [transpose_sub, transpose_mul, (show (tau_2 T).IsSymm from h.2.1).eq, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.neg_mul, Matrix.mul_assoc]
    module

theorem matrix_linear_eq_lem_3354 (l1 : coefficientNorm) (log_sum_prod_exists_lem : IsMatrixLinearIffPred122) {T : ArtinGaloisNs1088 (g + r)} (h : T ∈ absDef_574 g r) :
    U T * ConvexMeasureNs1902 T = matrixLinearDef_602 T * U T := by
  refine (((log_sum_prod_exists_lem g r).1 ℂ).2.2 1 (one_mem _) _ _).2.2 I (matrixMatrixDef_14 (artinGaloisDef_132 (tau_2 T))) 0 0
    (mvpoly_poly_coeff_lt_lem_20 ofRealHom ((l1 g).1 (tau_2 T) h.2).2.1) |>.trans ?_
  refine congrArg (· * U T) (matrix_linear_eq_lem_7264 (by simp) ?_ ?_)
  · simp only [matrix_eq_lem_692, Matrix.one_mul, inv_one, Matrix.mul_one]
    abel
  · simp only [matrix_eq_lem_692, matrix_linear_eq_lem_6928, Matrix.one_mul, inv_one, Matrix.mul_one, matrix_linear_eq_zero_lem_1312]
    abel

theorem matrix_linear_eq_lem_8332 (l1 : coefficientNorm) (log_sum_prod_exists_lem : IsMatrixLinearIffPred122) {T : ArtinGaloisNs1088 (g + r)} (h : T ∈ absDef_574 g r) : IsMatrixLinearEqPred1162 T (matrixLinearDef_602 T) := by
  have h_step_hyp_32392 : matrixMatrixDef_14 (artinGaloisDef_132 (tau_2 T)) * matrixDef_106 (tau_2 T) = I • matrixDef_106 (tau_2 T) := (((l1 g).1 (tau_2 T) h.2).2.2.2.2 _).2 rfl
  have norm_le_of_matrix_abs_lem_2 : ∀ {n : Type} (μ : ℂ) (X : Matrix (artinGaloisDef_1040 (g + r)) n ℂ), ConvexMeasureNs1902 T * X = μ • X →
      matrixLinearDef_602 T * (U T * X) = μ • (U T * X) := fun μ X e => by
    rw [← Matrix.mul_assoc, ← matrix_linear_eq_lem_3354 l1 log_sum_prod_exists_lem h, Matrix.mul_assoc, e, Matrix.mul_smul]
  have e1 := norm_le_of_matrix_abs_lem_2 I (matrixMatrixDef_278 (matrixDef_106 (tau_2 T)) 0 0) (by rw [matrix_linear_eq_of_matrix_lem_1212, matrix_linear_eq_of_matrix_lem_466]; simp [h_step_hyp_32392])
  have e2 := norm_le_of_matrix_abs_lem_2 I (matrixMatrixDef_278 (-(matrixDef_106 (tau_2 T) * matrixMatrixDef_14 (polynomial_rings_eq_lem_2610 T).toRows₂) : MatrixLinearNs2262 g r ℂ) 0 (1 : OptimalSubvarieties.MatrixLinearNs1734 r ℂ)) (by
    rw [matrix_linear_eq_of_matrix_lem_1212, matrix_linear_eq_of_matrix_lem_466]
    simp [← Matrix.mul_assoc, h_step_hyp_32392])
  have matrix_linear_eq_lem_9940 := norm_le_of_matrix_abs_lem_2 (-I) (matrixMatrixDef_278 (val_lt_lem_128 (matrixDef_106 (tau_2 T))) 0 0) (by
    have := congrArg val_lt_lem_128 h_step_hyp_32392
    rw [matrix_eq_lem_942, matrix_linear_mem_of_matrix_lem_76, matrix_eq_lem_1704, conj_I] at this
    rw [matrix_linear_eq_of_matrix_lem_1212, matrix_linear_eq_of_matrix_lem_466]
    simp [this])
  have matrix_linear_eq_lem_662 := norm_le_of_matrix_abs_lem_2 (-I) (matrixMatrixDef_278 (0 : MatrixLinearNs2262 g r ℂ) 1 0) (by rw [matrix_linear_eq_of_matrix_lem_1212, matrix_linear_eq_of_matrix_lem_466]; simp)
  have k := congrArg val_lt_lem_128 (matrix_eq_lem_2474 h)
  rw [matrix_eq_lem_942, matrix_eq_lem_942, show val_lt_lem_128 (matrixMatrixDef_14 (polynomial_rings_eq_lem_2610 T))ᵀ = (matrixMatrixDef_14 (polynomial_rings_eq_lem_2610 T))ᵀ from matrix_linear_mem_of_matrix_lem_76 (polynomial_rings_eq_lem_2610 T)ᵀ,
    show val_lt_lem_128 (J (Fin g) ℂ) = J (Fin g) ℂ from abs_lt_lem_276 _] at k
  rw [matrix_linear_eq_of_matrix_lem_42, matrix_eq_lem_2474 h, zero_sub, neg_neg, ← matrix_linear_eq_lem_2418 h.1] at e1
  rw [matrix_linear_eq_lem_4980 h] at e2
  rw [matrix_linear_eq_of_matrix_lem_42, k, show 0 - val_lt_lem_128 (-(submoduleDef_176 T)ᵀ) = val_lt_lem_128 (submoduleDef_176 T)ᵀ by ext; simp [val_lt_lem_128], ← matrix_eq_zero_lem_246, ← matrix_linear_eq_of_matrix_lem_26, ← matrix_linear_eq_lem_2418 h.1] at matrix_linear_eq_lem_9940
  rw [matrix_linear_eq_of_matrix_lem_42, Matrix.mul_zero, sub_zero, ← matrix_abs_lt_lem_62] at matrix_linear_eq_lem_662
  refine ⟨?_, fun i => funext fun a => congrFun (congrFun matrix_linear_eq_lem_9940 a) i, fun j => funext fun a => congrFun (congrFun matrix_linear_eq_lem_662 a) j⟩
  ext a b
  induction b using Fin.addCases with
  | left b => exact congrFun (congrFun e1 a) b
  | right b => exact congrFun (congrFun e2 a) b

def MatrixLinearNs1586 (T : ArtinGaloisNs1088 (g + r)) : Matrix (artinGaloisDef_1040 (g + r)) (Fin (g + r)) ℂ := Matrix.of fun a =>
  Fin.addCases (fun i => star (matrixDef_106 T a (Fin.castAdd r i))) fun j => low ℂ g j a

theorem matrix_mem_lem_138 (T : ArtinGaloisNs1088 (g + r)) : matrixLinearDef_1116 T = fromCols (matrixDef_106 T) (MatrixLinearNs1586 T) := rfl

theorem matrix_linear_iff_lem_912 (T : ArtinGaloisNs1088 (g + r)) (A : AbelianHeightsNs14 (g + r) ℂ) :
    IsMatrixLinearEqPred1162 T A ↔ A * matrixDef_106 T = I • matrixDef_106 T ∧ A * MatrixLinearNs1586 T = -I • MatrixLinearNs1586 T := by
  refine and_congr_right fun _ => ⟨fun h => ?_, fun h => ⟨fun i => funext fun a => ?_, fun j => funext fun a => ?_⟩⟩
  · ext a b
    induction b using Fin.addCases with
    | left b =>
      simp only [MatrixLinearNs1586, Matrix.mul_apply, Matrix.smul_apply, of_apply, Fin.addCases_left]
      exact congrFun (h.1 b) a
    | right b =>
      simp only [MatrixLinearNs1586, Matrix.mul_apply, Matrix.smul_apply, of_apply, Fin.addCases_right]
      exact congrFun (h.2 b) a
  · have := congrFun (congrFun h a) (Fin.castAdd r i)
    simp only [MatrixLinearNs1586, Matrix.mul_apply, Matrix.smul_apply, of_apply, Fin.addCases_left] at this
    exact this
  · have := congrFun (congrFun h a) (Fin.natAdd g j)
    simp only [MatrixLinearNs1586, Matrix.mul_apply, Matrix.smul_apply, of_apply, Fin.addCases_right] at this
    exact this

theorem det_ne_zero_lem_68 {T : ArtinGaloisNs1088 (g + r)} {A : AbelianHeightsNs14 (g + r) ℂ} (h : IsMatrixLinearEqPred1162 T A) : (matrixLinearDef_1116 T).det ≠ 0 := by
  obtain ⟨h1, h2⟩ := (matrix_linear_iff_lem_912 T A).1 h
  intro h0
  obtain ⟨x, x0, hx⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  rw [matrix_mem_lem_138, fromCols_mulVec] at hx
  have k := congrArg (A *ᵥ ·) hx
  simp only [mulVec_add, mulVec_mulVec, h1, h2, Matrix.smul_mulVec, mulVec_zero] at k
  have linear_recurrence_eq_lem_486 : matrixDef_106 T *ᵥ (x ∘ Sum.inl) = 0 :=
    witt_subspace_prop_lem_2 (t := 2 * I) (by simp) (by linear_combination (norm := module) k + I • hx)
  rw [linear_recurrence_eq_lem_486, zero_add] at hx
  have linear_recurrence_eq_lem_500 : ∀ i, x (.inr (Fin.castAdd r i)) = 0 := fun i => by
    simpa [MatrixLinearNs1586, mulVec, dotProduct, Fin.sum_univ_add, matrixDef_106, low, one_apply, apply_ite (starRingEnd ℂ)] using
      congrFun hx (.inr (Fin.castAdd r i))
  apply x0
  funext a
  rcases a with a | a
  · simpa [matrixDef_106, fromRows_mulVec] using congrFun linear_recurrence_eq_lem_486 (.inr a)
  · induction a using Fin.addCases with
    | left i => exact linear_recurrence_eq_lem_500 i
    | right j =>
      simpa [MatrixLinearNs1586, mulVec, dotProduct, Fin.sum_univ_add, linear_recurrence_eq_lem_500, low, Pi.single_apply] using
        congrFun hx (.inl (Fin.natAdd g j))

theorem supp_iff_of_mvpoly_poly_lem_2 {T : ArtinGaloisNs1088 (g + r)} (d : (matrixLinearDef_1116 T).det ≠ 0) (A : AbelianHeightsNs14 (g + r) ℂ) : IsMatrixLinearEqPred1162 T A ↔ A = matrixLinearDef_1292 T := by
  have e : A * matrixLinearDef_1116 T = matrixLinearDef_1116 T * (fromBlocks (I • 1) 0 0 (-I • 1) : AbelianHeightsNs14 (g + r) ℂ) ↔ IsMatrixLinearEqPred1162 T A := by
    rw [matrix_linear_iff_lem_912, matrix_mem_lem_138, mul_fromCols, fromCols_mul_fromBlocks, fromCols_ext_iff]
    simp
  rw [← e, matrixLinearDef_1292]
  exact ⟨fun h => by rw [← h, mul_nonsing_inv_cancel_right _ _ d.isUnit],
    fun h => by rw [h, nonsing_inv_mul_cancel_right _ _ d.isUnit]⟩

theorem matrix_linear_eq_of_det_lem_50 {T : ArtinGaloisNs1088 (g + r)} (d : (matrixLinearDef_1116 T).det ≠ 0) : matrixDef_792 T * matrixLinearDef_1292 T = -I • matrixDef_792 T := by
  have : matrixDef_792 T * matrixLinearDef_1116 T * (fromBlocks (I • 1) 0 0 (-I • 1) : AbelianHeightsNs14 (g + r) ℂ) = -I • (matrixDef_792 T * matrixLinearDef_1116 T) := by
    rw [matrix_mem_lem_138, mul_fromCols, matrix_linear_eq_zero_lem_1462, fromCols_mul_fromBlocks]
    ext i (j | j) <;> simp
  rw [matrixLinearDef_1292, ← Matrix.mul_assoc, ← Matrix.mul_assoc, this, Matrix.smul_mul, mul_nonsing_inv_cancel_right _ _ d.isUnit]

theorem IsSubmoduleExistsPred80 {G : ℕ} (T T' : ArtinGaloisNs1088 G) : matrixDef_792 T' * matrixDef_106 T = T - T' := by
  simp [matrixDef_792, matrixDef_106, fromCols_mul_fromRows, sub_eq_add_neg]

theorem matrix_linear_eq_lem_5806 {T T' : ArtinGaloisNs1088 (g + r)} (d : (matrixLinearDef_1116 T).det ≠ 0) (d' : (matrixLinearDef_1116 T').det ≠ 0) (e : matrixLinearDef_1292 T = matrixLinearDef_1292 T') : T = T' := by
  have h := Matrix.mul_assoc (matrixDef_792 T') (matrixLinearDef_1292 T') (matrixDef_106 T)
  rw [matrix_linear_eq_of_det_lem_50 d', ← e, ((matrix_linear_iff_lem_912 T _).1 ((supp_iff_of_mvpoly_poly_lem_2 d _).2 rfl)).1, Matrix.smul_mul, Matrix.mul_smul, IsSubmoduleExistsPred80] at h
  exact sub_eq_zero.1 (witt_subspace_prop_lem_2 (t := 2 * I) (by simp) (by linear_combination (norm := module) -h))

theorem matrix_linear_eq_lem_7362 {α β : AbelianHeightsNs14 (g + r) ℚ} (h : IsMatrixLinearMemPred2 α) (k : IsMatrixLinearMemPred2 β) : IsMatrixLinearMemPred2 (α * β) :=
  ⟨mul_mem h.1 k.1, fun j => by rw [← mulVec_mulVec, k.2, h.2]⟩

theorem det_ne_zero_lem_60 (l1 : coefficientNorm) (sqrtNormIntegralDef : ArtinGaloisNs94) (log_sum_prod_exists_lem : IsMatrixLinearIffPred122) (abelian_heights_eq_lem_2914 : IsMatrixLinearIffPred138) : IsDetIffPred6 := by
  intro g r
  have A : ∀ T ∈ absDef_574 g r, (matrixLinearDef_1116 T).det ≠ 0 ∧ matrixLinearDef_1292 T = matrixLinearDef_602 T := fun T h =>
    ⟨det_ne_zero_lem_68 (matrix_linear_eq_lem_8332 l1 log_sum_prod_exists_lem h), ((supp_iff_of_mvpoly_poly_lem_2 (det_ne_zero_lem_68 (matrix_linear_eq_lem_8332 l1 log_sum_prod_exists_lem h)) _).1 (matrix_linear_eq_lem_8332 l1 log_sum_prod_exists_lem h)).symm⟩
  have B : ∀ T ∈ absDef_574 g r, ∀ α, IsMatrixLinearMemPred2 α → artinGaloisDef_1512 α T ∈ absDef_574 g r ∧ matrixLinearDef_1292 (artinGaloisDef_1512 α T) = OptimalSubvarieties.toC α * matrixLinearDef_1292 T * (OptimalSubvarieties.toC α)⁻¹ := by
    intro T h α hα
    obtain ⟨γ, hγ, b, c, hc, rfl⟩ := (((log_sum_prod_exists_lem g r).1 ℚ).1 α).1 hα
    obtain ⟨t1, t2, -⟩ := (abelian_heights_eq_lem_2914 g r).1 T h
    have matrix_linear_le_lem_2088 := ((abelian_heights_eq_lem_2914 g r).2.1 (tau_2 T) h.2 (polynomial_rings_eq_lem_2610 T) (matrixLinearDef_1370 T) t2).2.2.2.2 γ hγ b c hc
    rw [t1] at matrix_linear_le_lem_2088
    obtain ⟨s1, s2, -⟩ := ((sqrtNormIntegralDef g).2.2.2 γ hγ).2 (tau_2 T) h.2
    have bs : (matrixLinearDef_962 (submoduleMatrixMatrixDef_2 b) (toR γ * polynomial_rings_eq_lem_2610 T)).IsSymm := by
      simp only [matrixLinearDef_962, Matrix.IsSymm, transpose_sub, transpose_mul, transpose_transpose, J_transpose, Matrix.neg_mul,
        Matrix.mul_neg, Matrix.mul_assoc]
      abel
    obtain ⟨u1, core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84, u4, -⟩ := (abelian_heights_eq_lem_2914 g r).2.1 _ s1 (toR γ * polynomial_rings_eq_lem_2610 T + submoduleMatrixMatrixDef_2 b) _
      (t2.add (((hc.map (Rat.cast : ℚ → ℝ)).add (bs.smul (2 : ℝ)⁻¹)).map ofReal))
    have h_step_hyp_11454 : artinGaloisDef_1512 (combinatorics_graph_eq_lem_20 γ b c) T ∈ absDef_574 g r := matrix_linear_le_lem_2088 ▸ u1
    have h_le_hyp_5392 : tau_2 (artinGaloisDef_1512 (combinatorics_graph_eq_lem_20 γ b c) T) = artinGaloisDef_1512 γ (tau_2 T) := matrix_linear_le_lem_2088 ▸ core_arithmetic_eq_lem_20322
    have h_step_hyp_48302 : polynomial_rings_eq_lem_2610 (artinGaloisDef_1512 (combinatorics_graph_eq_lem_20 γ b c) T) = toR γ * polynomial_rings_eq_lem_2610 T + submoduleMatrixMatrixDef_2 b := matrix_linear_le_lem_2088 ▸ wittMvpolyPolyDef_84
    have h_step_hyp_39630 : matrixLinearDef_1370 (artinGaloisDef_1512 (combinatorics_graph_eq_lem_20 γ b c) T) = matrixLinearDef_1370 T + matrixMatrixDef_14 (submoduleMatrixMatrixDef_2 c + (2 : ℝ)⁻¹ • matrixLinearDef_962 (submoduleMatrixMatrixDef_2 b) (toR γ * polynomial_rings_eq_lem_2610 T)) := matrix_linear_le_lem_2088 ▸ u4
    have hd := SymplecticGroup.symplectic_det (matrix_linear_mem_lem_28 (Rat.castHom ℂ) hα.1)
    have hγ' : matrixMatrixDef_14 (toR γ) ∈ symplecticGroup (Fin g) ℂ := matrix_linear_mem_lem_28 (Rat.castHom ℂ) hγ
    have eα : OptimalSubvarieties.toC (combinatorics_graph_eq_lem_20 γ b c) = combinatorics_graph_eq_lem_20 (matrixMatrixDef_14 (toR γ)) (matrixMatrixDef_14 (submoduleMatrixMatrixDef_2 b)) (matrixMatrixDef_14 (submoduleMatrixMatrixDef_2 c)) := matrix_linear_eq_lem_3796 (Rat.castHom ℂ) γ b c
    generalize artinGaloisDef_1512 (combinatorics_graph_eq_lem_20 γ b c) T = T' at *
    obtain ⟨matrixLinearDef_936, -, artinGaloisDef_1108⟩ := (log_sum_prod_exists_lem g r).1 ℂ
    have linear_recurrence_eq_lem_486 : OptimalSubvarieties.toC (combinatorics_graph_eq_lem_20 γ b c) * U T = U T' * combinatorics_graph_eq_lem_20 (matrixMatrixDef_14 (toR γ)) (0 : MatrixLinearNs2262 g r ℂ) 0 := by
      rw [eα, U, U, (artinGaloisDef_1108 _ hγ' _ _).2.1, (artinGaloisDef_1108 1 (one_mem _) _ _).2.1, h_step_hyp_48302, h_step_hyp_39630, ← matrix_eq_lem_692, ← matrix_linear_eq_lem_6928]
      simp only [Matrix.mul_one, Matrix.one_mul, matrix_linear_eq_zero_lem_1312, smul_zero, add_zero]
      generalize matrixLinearDef_962 (submoduleMatrixMatrixDef_2 b) (toR γ * polynomial_rings_eq_lem_2610 T) = β
      generalize toR γ * polynomial_rings_eq_lem_2610 T = w
      congr 1 <;> ext <;> simp [matrixMatrixDef_14] <;> ring
    have linear_recurrence_eq_lem_500 : combinatorics_graph_eq_lem_20 (matrixMatrixDef_14 (toR γ)) (0 : MatrixLinearNs2262 g r ℂ) 0 * ConvexMeasureNs1902 T = ConvexMeasureNs1902 T' * combinatorics_graph_eq_lem_20 (matrixMatrixDef_14 (toR γ)) (0 : MatrixLinearNs2262 g r ℂ) 0 := by
      rw [ConvexMeasureNs1902, ConvexMeasureNs1902, (artinGaloisDef_1108 _ hγ' _ _).2.2 I (matrixMatrixDef_14 (artinGaloisDef_132 (tau_2 T))) 0 0 (mvpoly_poly_coeff_lt_lem_20 ofRealHom ((l1 g).1 (tau_2 T) h.2).2.1), h_le_hyp_5392, s2, matrix_eq_lem_692,
        matrix_eq_lem_692, inv_eq_right_inv (B := matrixMatrixDef_14 (toR γ)⁻¹) (by
          rw [← matrix_eq_lem_692, mul_nonsing_inv _ (show IsUnit (toR γ).det from
            SymplecticGroup.symplectic_det (matrix_linear_mem_lem_28 (Rat.castHom ℝ) hγ))]
          exact Matrix.map_one _ ofReal_zero ofReal_one)]
      simp [matrix_linear_eq_zero_lem_1312]
    have linear_recurrence_eq_lem_320 : IsUnit (U T).det := SymplecticGroup.symplectic_det ((matrixLinearDef_936 _).2 ⟨1, one_mem _, _, _, t2, rfl⟩).1
    have linear_recurrence_eq_lem_844 : matrixLinearDef_602 T' * OptimalSubvarieties.toC (combinatorics_graph_eq_lem_20 γ b c) * U T = OptimalSubvarieties.toC (combinatorics_graph_eq_lem_20 γ b c) * matrixLinearDef_602 T * U T := by
      rw [mul_assoc, linear_recurrence_eq_lem_486, ← mul_assoc, ← matrix_linear_eq_lem_3354 l1 log_sum_prod_exists_lem h_step_hyp_11454, mul_assoc, ← linear_recurrence_eq_lem_500, ← mul_assoc, ← linear_recurrence_eq_lem_486, mul_assoc, matrix_linear_eq_lem_3354 l1 log_sum_prod_exists_lem h,
        mul_assoc]
    have linear_recurrence_eq_lem_372 := congrArg (· * (U T)⁻¹) linear_recurrence_eq_lem_844
    simp only [mul_nonsing_inv_cancel_right _ _ linear_recurrence_eq_lem_320] at linear_recurrence_eq_lem_372
    refine ⟨h_step_hyp_11454, ?_⟩
    rw [(A T h).2, (A T' h_step_hyp_11454).2, ← linear_recurrence_eq_lem_372]
    exact (mul_nonsing_inv_cancel_right _ _ hd).symm
  refine fun T h => ⟨(A T h).1, supp_iff_of_mvpoly_poly_lem_2 (A T h).1, (A T h).2, fun α hα =>
    ⟨(B T h α hα).1, (B T h α hα).2, fun β hβ => ?_⟩⟩
  refine matrix_linear_eq_lem_5806 (A _ (B T h _ (matrix_linear_eq_lem_7362 hβ hα)).1).1 (A _ (B _ (B T h α hα).1 β hβ).1).1 ?_
  rw [(B T h _ (matrix_linear_eq_lem_7362 hβ hα)).2, (B _ (B T h α hα).1 β hβ).2, (B T h α hα).2, matrix_eq_lem_460, Matrix.mul_inv_rev]
  simp only [mul_assoc]

end OptimalSubvarieties.ConvexMeasureNs386
