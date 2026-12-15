import Proofs.MatrixLinear.CoreArithmeticNs3312Matrix206
import Proofs.ComplexAnalytic.MatrixLinearNs1428MvpolyPolyStruct162
import Proofs.MatrixLinear.MatrixLinearNs1428SumEqMatrix
set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.MatrixLinearNs1428.CoreArithmeticNs3312
open Matrix Complex Filter Topology Metric MatrixLinearNs2372 MatrixLinearNs2372.MatrixLinearNs1428
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

section
variable {K m n k : Type} [Field K] [CharZero K]
theorem matrix_linear_mem_of_mvpoly_poly_lem {U : Submodule ℚ (Matrix m n ℚ)} {Y : Matrix m n K} (h : Y ∈ submoduleMatrixSubmoduleDef K U) :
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
theorem matrix_linear_mem_of_submodule_matrix_lem_36 [Fintype m] [Fintype n] (W : Submodule K (Matrix m n K)) (Y : Matrix m n K)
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
theorem matrix_linear_eq_of_matrix_lem_1268 [Fintype n] (A : Matrix m n ℚ) (Y : Matrix n k K) (l : K →ₗ[ℚ] ℚ) :
    (A.map (Rat.cast : ℚ → K) * Y).map l = A * Y.map l := by
  ext i j
  simp only [map_apply, Matrix.mul_apply, map_sum]
  exact Finset.sum_congr rfl fun x _ => by rw [← Rat.smul_def, map_smul, smul_eq_mul]
theorem matrix_linear_eq_of_matrix_lem_1412 [Fintype n] (Y : Matrix m n K) (A : Matrix n k ℚ) (l : K →ₗ[ℚ] ℚ) :
    (Y * A.map (Rat.cast : ℚ → K)).map l = Y.map l * A := by
  ext i j
  simp only [map_apply, Matrix.mul_apply, map_sum]
  exact Finset.sum_congr rfl fun x _ => by rw [mul_comm, ← Rat.smul_def, map_smul, smul_eq_mul, mul_comm]
theorem core_arithmetic_eq_of_matrix_lem [Fintype n] (A : Matrix m n ℚ) (B : Matrix n k ℚ) :
    (A * B).map (Rat.cast : ℚ → K) = A.map (Rat.cast : ℚ → K) * B.map (Rat.cast : ℚ → K) :=
  Matrix.map_mul (f := Rat.castHom K)
theorem matrix_linear_eq_lem_72 (A B : Matrix m n ℚ) : (A - B).map (Rat.cast : ℚ → K) = A.map Rat.cast - B.map Rat.cast :=
  Matrix.map_sub _ Rat.cast_sub _ _
omit [CharZero K] in
theorem matrix_linear_iff_of_submodule_matrix_lem_4 {U : Submodule ℚ (Matrix m n ℚ)} {A : Matrix m n ℚ} (h : A ∈ U) :
    A.map (Rat.cast : ℚ → K) ∈ submoduleMatrixSubmoduleDef K U := Submodule.subset_span ⟨A, h, rfl⟩
omit [CharZero K] in
theorem matrix_linear_le_of_submodule_matrix_lem {U : Submodule ℚ (Matrix m n ℚ)} (W : Submodule K (Matrix m n K))
    (h : ∀ A ∈ U, A.map (Rat.cast : ℚ → K) ∈ W) : submoduleMatrixSubmoduleDef K U ≤ W :=
  Submodule.span_le.2 (by rintro _ ⟨A, hA, rfl⟩; exact h A hA)
theorem matrix_linear_mem_of_submodule_matrix_lem_20 {s : Set (Matrix m n ℚ)} (W : Submodule K (Matrix m n K))
    (h : ∀ A ∈ s, A.map (Rat.cast : ℚ → K) ∈ W) {A : Matrix m n ℚ} (hA : A ∈ Submodule.span ℚ s) :
    A.map (Rat.cast : ℚ → K) ∈ W :=
  (Submodule.span_le (p := (W.restrictScalars ℚ).comap (Algebra.linearMap ℚ K).mapMatrix)).2 h hA
end
theorem matrix_linear_iff_of_submodule_matrix_lem {m n : Type} [Fintype m] [Fintype n] {U : Submodule ℚ (Matrix m n ℚ)} {Y : Matrix m n ℝ}
    (h : Y ∈ submoduleMatrixSubmoduleDef ℝ U) : matrixMatrixDef_14 Y ∈ submoduleMatrixSubmoduleDef ℂ U :=
  matrix_linear_mem_of_submodule_matrix_lem_36 _ _ fun l => matrix_linear_iff_of_submodule_matrix_lem_4 (matrix_linear_mem_of_mvpoly_poly_lem h (l ∘ₗ (ofRealAm.toLinearMap.restrictScalars ℚ)))
theorem matrix_eq_lem_692 {m n k : Type} [Fintype n] (A : Matrix m n ℝ) (B : Matrix n k ℝ) : matrixMatrixDef_14 (A * B) = matrixMatrixDef_14 A * matrixMatrixDef_14 B :=
  Matrix.map_mul (f := ofRealHom)
theorem matrix_eq_lem_682 {m n : Type} (A B : Matrix m n ℝ) : matrixMatrixDef_14 (A - B) = matrixMatrixDef_14 A - matrixMatrixDef_14 B := Matrix.map_sub _ ofReal_sub _ _
theorem matrix_linear_exists_of_matrix_lem_26 {m n : Type} (A : Matrix m n ℚ) : matrixMatrixDef_14 (A.map Rat.cast) = A.map Rat.cast := by ext; simp [matrixMatrixDef_14]
theorem matrix_linear_eq_lem_316 : ∃ l : ℝ →ₗ[ℚ] ℚ, ∀ q : ℚ, l q = q :=
  let ⟨l, hl⟩ := (Algebra.linearMap ℚ ℝ).exists_leftInverse_of_injective 
    (LinearMap.ker_eq_bot.2 (algebraMap ℚ ℝ).injective)
  ⟨l, fun q => LinearMap.congr_fun hl q⟩

section
variable {R R' : Type} [Field R] [Field R']
theorem matrix_linear_eq_of_matrix_lem_1104 {m : Type} (f : R →+ R') (x : Matrix m (artinGaloisDef_1040 g) R) :
    (x * J (Fin g) R).map f = x.map f * J (Fin g) R' := by
  ext i (j | j) <;> simp [Matrix.mul_apply, J, Matrix.one_apply]
theorem matrix_linear_eq_of_matrix_lem_856 {m : Type} (f : R →+ R') (x : Matrix (artinGaloisDef_1040 g) m R) :
    (J (Fin g) R * x).map f = J (Fin g) R' * x.map f := by
  ext (i | i) j <;> simp [Matrix.mul_apply, J, Matrix.one_apply]
theorem mvpoly_poly_coeff_lt_lem_20 (f : R →+ R') {a : AbelianHeightsNs14 g R} (h : PolynomialRingsNs660 a) : PolynomialRingsNs660 (a.map f) := by
  have h1 := congrArg (fun x : AbelianHeightsNs14 g R => x.map f) (show aᵀ * J (Fin g) R + J (Fin g) R * a = 0 from h)
  simp only [Matrix.map_add _ (map_add f), matrix_linear_eq_of_matrix_lem_1104, matrix_linear_eq_of_matrix_lem_856, Matrix.map_zero _ (map_zero f)] at h1
  exact h1
theorem matrix_linear_eq_lem_10452 (f : R →+ R') (c : R) (a : AbelianHeightsNs14 g R) (v : MatrixLinearNs2262 g r R) (S : MatrixLinearNs1734 r R) :
    (linearRecurrenceDef c a v S).map f = linearRecurrenceDef (f c) (a.map f) (v.map f) (S.map f) := by
  have h := matrix_linear_eq_of_matrix_lem_1104 f vᵀ
  ext i j
  obtain ⟨i, rfl⟩ := (matrix_linear_eq_lem_9940 g r).surjective i
  obtain ⟨j, rfl⟩ := (matrix_linear_eq_lem_9940 g r).surjective j
  simp only [linearRecurrenceDef, core_arithmetic_eq_lem_17920, map_apply, reindex_apply, submatrix_apply, Equiv.symm_apply_apply, ← transpose_map, ← h]
  rcases i with i | i | i <;> rcases j with j | j | j <;> simp [Matrix.one_apply, apply_ite f]
def submoduleDef_240 (g : ℕ) (R : Type) [Field R] : Submodule R (AbelianHeightsNs14 g R) where
  carrier := {a | PolynomialRingsNs660 a}
  zero_mem' := by simp [PolynomialRingsNs660]
  add_mem' := fun {x y} (hx : PolynomialRingsNs660 x) (hy : PolynomialRingsNs660 y) => by
    change PolynomialRingsNs660 _
    unfold PolynomialRingsNs660 at *
    rw [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add, add_add_add_comm, hx, hy, add_zero]
  smul_mem' := fun a x (hx : PolynomialRingsNs660 x) => by
    change PolynomialRingsNs660 _
    unfold PolynomialRingsNs660 at *
    rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, ← smul_add, hx, smul_zero]
theorem tendsto_sum_mem_lem_12 : PolynomialRingsNs660 (0 : AbelianHeightsNs14 g R) := (submoduleDef_240 g R).zero_mem
theorem matrix_linear_eq_lem_13166 {a : AbelianHeightsNs14 g R} (h : PolynomialRingsNs660 a) (x y : MatrixLinearNs2262 g r R) : matrixLinearDef_962 (a * x) y = -matrixLinearDef_962 x (a * y) := by
  have h1 : aᵀ * J (Fin g) R = -(J (Fin g) R * a) := eq_neg_of_add_eq_zero_left h
  simp only [matrixLinearDef_962, transpose_mul, Matrix.mul_assoc _ aᵀ, h1, Matrix.mul_neg, Matrix.neg_mul]
  simp only [Matrix.mul_assoc]
  abel
theorem matrix_linear_eq_zero_lem_1008 (x : MatrixLinearNs2262 g r R) : matrixLinearDef_962 x 0 = 0 := (matrixDef_206 R x).map_zero
theorem matrix_linear_eq_zero_lem_1576 (x : MatrixLinearNs2262 g r R) : matrixLinearDef_962 0 x = 0 := (matrixDef_206 R).map_zero₂ x
theorem matrix_linear_eq_zero_lem_534 : linearRecurrenceDef (0 : R) (0 : AbelianHeightsNs14 g R) (0 : MatrixLinearNs2262 g r R) 0 = 0 := by simp [linearRecurrenceDef, core_arithmetic_eq_lem_17920]
def matrixLinearDef_1478 (m1 : IsMatrixLinearIffPred110) (R : Type) [Field R] : (R × AbelianHeightsNs14 g R × MatrixLinearNs2262 g r R × MatrixLinearNs1734 r R) →ₗ[R] AbelianHeightsNs14 (g + r) R where
  toFun p := linearRecurrenceDef p.1 p.2.1 p.2.2.1 p.2.2.2
  map_add' p q := by
    simpa using ((m1 g r).1 R p.1 q.1 1 p.2.1 q.2.1 p.2.2.1 q.2.2.1 p.2.2.2 q.2.2.2).1.symm
  map_smul' t p := by simpa [matrix_linear_eq_zero_lem_534] using ((m1 g r).1 R 0 p.1 t 0 p.2.1 0 p.2.2.1 0 p.2.2.2).1.symm
variable (m1 : IsMatrixLinearIffPred110) (c c' : R) (a a' : AbelianHeightsNs14 g R) (v v' : MatrixLinearNs2262 g r R) (S S' : MatrixLinearNs1734 r R)
include m1
theorem matrix_linear_eq_lem_9472 : linearRecurrenceDef c a v S + linearRecurrenceDef c' a' v' S' = linearRecurrenceDef (c + c') (a + a') (v + v') (S + S') :=
  ((matrixLinearDef_1478 m1 R).map_add (c, a, v, S) (c', a', v', S')).symm
theorem polynomial_rings_mem_lem_640 : linearRecurrenceDef c a v S - linearRecurrenceDef c' a' v' S' = linearRecurrenceDef (c - c') (a - a') (v - v') (S - S') :=
  ((matrixLinearDef_1478 m1 R).map_sub (c, a, v, S) (c', a', v', S')).symm
theorem matrix_linear_eq_lem_9388 (t : R) : t • linearRecurrenceDef c a v S = linearRecurrenceDef (t * c) (t • a) (t • v) (t • S) :=
  ((matrixLinearDef_1478 m1 R).map_smul t (c, a, v, S)).symm
theorem matrix_linear_eq_lem_12902 : artin_galois_mem_lem_1100 (linearRecurrenceDef c a v S) = a := ((m1 g r).1 R c c c a a v v S S).2.2.1
theorem matrix_card_abs_le_lem_8 : (matrixLinearDef_962 v v').IsSymm := ((m1 g r).1 R 0 0 0 0 0 v v' 0 0).2.2.2.1
variable {c c' a a' v v' S S'}
theorem core_arithmetic_eq_lem_3184 (h : linearRecurrenceDef c a v S = linearRecurrenceDef c' a' v' S') : a = a' ∧ v = v' ∧ S = S' :=
  (((m1 g r).1 R c c' c a a' v v' S S').2.1.1 h).2
theorem matrix_linear_eq_lem_6970 (h : PolynomialRingsNs660 a) (h' : PolynomialRingsNs660 a') : linearRecurrenceDef c a v S * linearRecurrenceDef c' a' v' S' - linearRecurrenceDef c' a' v' S' * linearRecurrenceDef c a v S =
    linearRecurrenceDef 0 (a * a' - a' * a) (a * v' - a' * v + c' • v - c • v') (matrixLinearDef_962 v v' + (2 * c') • S - (2 * c) • S') :=
  ((m1 g r).1 R c c' c a a' v v' S S').2.2.2.2 h h'
theorem matrix_linear_eq_lem_6586 (h : PolynomialRingsNs660 a) (h' : PolynomialRingsNs660 a') : linearRecurrenceDef 0 a v S * linearRecurrenceDef 0 a' v' S' - linearRecurrenceDef 0 a' v' S' * linearRecurrenceDef 0 a v S =
    linearRecurrenceDef 0 (a * a' - a' * a) (a * v' - a' * v) (matrixLinearDef_962 v v') := by
  rw [matrix_linear_eq_lem_6970 m1 h h']; simp
end

theorem matrix_linear_eq_lem_10068 (c : ℚ) (a : AbelianHeightsNs14 g ℚ) (v : MatrixLinearNs2262 g r ℚ) (S : MatrixLinearNs1734 r ℚ) :
    OptimalSubvarieties.toC (linearRecurrenceDef c a v S) = linearRecurrenceDef (c : ℂ) (OptimalSubvarieties.toC a) (v.map Rat.cast) (S.map Rat.cast) :=
  matrix_linear_eq_lem_10452 (Rat.castHom ℂ).toAddMonoidHom c a v S
theorem submodule_le_lem_250 {a : AbelianHeightsNs14 g ℚ} (h : PolynomialRingsNs660 a) : PolynomialRingsNs660 (OptimalSubvarieties.toC a) := mvpoly_poly_coeff_lt_lem_20 (Rat.castHom ℂ).toAddMonoidHom h
theorem submodule_le_lem_38 {𝔩 : Lie g} (W : Submodule ℂ (AbelianHeightsNs14 g ℂ)) (h : ∀ A ∈ 𝔩, OptimalSubvarieties.toC A ∈ W) : OptimalSubvarieties.core_arithmetic_le_lem 𝔩 ≤ W :=
  matrix_linear_le_of_submodule_matrix_lem (U := 𝔩.toSubmodule) W h
theorem submodule_mem_lem_172 {𝔩 : Lie g} {A : AbelianHeightsNs14 g ℚ} (h : A ∈ 𝔩) : OptimalSubvarieties.toC A ∈ OptimalSubvarieties.core_arithmetic_le_lem 𝔩 := Submodule.subset_span ⟨A, h, rfl⟩
theorem artin_galois_iff_lem_156 {𝔩 : Lie g} {Y : AbelianHeightsNs14 g ℂ} (h : Y ∈ OptimalSubvarieties.core_arithmetic_le_lem 𝔩) (l : ℂ →ₗ[ℚ] ℚ) : Y.map l ∈ 𝔩 :=
  matrix_linear_mem_of_mvpoly_poly_lem (U := 𝔩.toSubmodule) h l
theorem submodule_mem_lem_86 {𝔩 : Lie g} {Y : AbelianHeightsNs14 g ℝ} (h : Y ∈ matrixLinearDef_666 𝔩) : matrixMatrixDef_14 Y ∈ OptimalSubvarieties.core_arithmetic_le_lem 𝔩 := matrix_linear_iff_of_submodule_matrix_lem (U := 𝔩.toSubmodule) h
theorem matrix_eq_lem_460 (A B : AbelianHeightsNs14 g ℚ) : OptimalSubvarieties.toC (A * B) = OptimalSubvarieties.toC A * OptimalSubvarieties.toC B := core_arithmetic_eq_of_matrix_lem A B
theorem matrix_linear_eq_lem_13344 (A B : AbelianHeightsNs14 g ℚ) : OptimalSubvarieties.toC (A - B) = OptimalSubvarieties.toC A - OptimalSubvarieties.toC B := matrix_linear_eq_lem_72 A B
theorem matrix_linear_mem_lem_1566 {𝔩 : Lie g} (h : MatrixLinearNs2372.IsMatrixMatrixEqZeroPred2 𝔩) {a : AbelianHeightsNs14 g ℂ} (ha : a ∈ OptimalSubvarieties.core_arithmetic_le_lem 𝔩) : PolynomialRingsNs660 a :=
  submodule_le_lem_38 (submoduleDef_240 g ℂ) (fun A hA => submodule_le_lem_250 (h A hA)) ha
theorem linear_recurrence_eq_zero_lem_28 {𝔩 : Lie g} {a z : AbelianHeightsNs14 g ℂ} (ha : a ∈ OptimalSubvarieties.core_arithmetic_le_lem 𝔩) (hz : z ∈ OptimalSubvarieties.core_arithmetic_le_lem 𝔩) : a * z - z * a ∈ OptimalSubvarieties.core_arithmetic_le_lem 𝔩 := by
  refine submodule_le_lem_38 ((OptimalSubvarieties.core_arithmetic_le_lem 𝔩).comap (LinearMap.mulRight ℂ z - LinearMap.mulLeft ℂ z)) (fun A hA => ?_) ha
  refine submodule_le_lem_38 ((OptimalSubvarieties.core_arithmetic_le_lem 𝔩).comap (LinearMap.mulLeft ℂ (OptimalSubvarieties.toC A) - LinearMap.mulRight ℂ (OptimalSubvarieties.toC A)))
    (fun B hB => ?_) hz
  change OptimalSubvarieties.toC A * OptimalSubvarieties.toC B - OptimalSubvarieties.toC B * OptimalSubvarieties.toC A ∈ OptimalSubvarieties.core_arithmetic_le_lem 𝔩
  rw [← matrix_eq_lem_460, ← matrix_eq_lem_460, ← matrix_linear_eq_lem_13344]
  exact submodule_mem_lem_172 (𝔩.lie_mem hA hB)
def cen {n K : Type} [Field K] [Fintype n] [DecidableEq n] (z : Matrix n n K) : Submodule K (Matrix n n K) :=
  LinearMap.ker (LinearMap.mulLeft K z - LinearMap.mulRight K z)
theorem matrix_linear_iff_lem_1120 {n K : Type} [Field K] [Fintype n] [DecidableEq n] {z a : Matrix n n K} :
    a ∈ cen z ↔ z * a = a * z := LinearMap.mem_ker.trans sub_eq_zero

theorem matrix_linear_eq_lem_11126 {τ : ArtinGaloisNs1088 g} (h : τ.IsSymm) : PolynomialRingsNs660 (matrixMatrixDef_14 (artinGaloisDef_132 τ)) := by
  refine mvpoly_poly_coeff_lt_lem_20 ofRealHom.toAddMonoidHom (a := artinGaloisDef_132 τ) ?_
  have h1 : (τ.map re)ᵀ = τ.map re := (h.map re).eq
  have h2 : (τ.map im)ᵀ = τ.map im := (h.map im).eq
  have h3 : (τ.map im + τ.map re * (τ.map im)⁻¹ * τ.map re)ᵀ = τ.map im + τ.map re * (τ.map im)⁻¹ * τ.map re := by
    simp only [transpose_add, transpose_mul, transpose_nonsing_inv, h1, h2, Matrix.mul_assoc]
  rw [PolynomialRingsNs660, artinGaloisDef_132, J, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply, fromBlocks_add]
  generalize τ.map im + τ.map re * (τ.map im)⁻¹ * τ.map re = Z at h3 ⊢
  simp [transpose_nonsing_inv, h1, h2, h3]

theorem det_iff_lem_18 {G : ℕ} (T : ArtinGaloisNs1088 G) : matrixDef_792 T * matrixDef_106 T = 0 := by simp [matrixDef_792, matrixDef_106, fromCols_mul_fromRows]
theorem poly_iff_lem_26 {T : ArtinGaloisNs1088 (g + r)} (h : (matrixLinearDef_1116 T).det ≠ 0) (y : AbelianHeightsNs14 (g + r) ℂ) :
    ev T y = 0 ↔ (matrixLinearDef_1292 T - I • 1) * y * (matrixLinearDef_1292 T + I • 1) = 0 := by
  have u : IsUnit (matrixLinearDef_1116 T).det := isUnit_iff_ne_zero.2 h
  have f1 := Matrix.mul_nonsing_inv _ u
  have f2 := Matrix.nonsing_inv_mul _ u
  have hR : ∀ k : ArtinGaloisNs1088 (g + r), matrixLinearDef_1116 T * fromRows k (0 : ArtinGaloisNs1088 (g + r)) = matrixDef_106 T * k := fun k => by
    rw [matrixLinearDef_1116, fromCols_mul_fromRows, Matrix.mul_zero, add_zero]
  have e : ∀ (t : ℂ) (a b : ArtinGaloisNs1088 (g + r)), (matrixLinearDef_1292 T + t • (1 : AbelianHeightsNs14 (g + r) ℂ)) * (matrixLinearDef_1116 T * fromRows a b) =
      matrixLinearDef_1116 T * fromRows ((I + t) • a) ((-I + t) • b) := fun t a b => by
    rw [Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, ← Matrix.mul_smul, matrixLinearDef_1292, Matrix.mul_assoc,
      ← Matrix.mul_assoc (matrixLinearDef_1116 T)⁻¹, f2, Matrix.one_mul, Matrix.mul_assoc, fromBlocks_mul_fromRows, ← Matrix.mul_add]
    congr 1
    ext (i | i) j <;> simp [add_mul]
  have d : ∀ M : Matrix (artinGaloisDef_1040 (g + r)) (Fin (g + r)) ℂ,
      M = matrixLinearDef_1116 T * fromRows ((matrixLinearDef_1116 T)⁻¹ * M).toRows₁ ((matrixLinearDef_1116 T)⁻¹ * M).toRows₂ := fun M => by
    rw [fromRows_toRows, ← Matrix.mul_assoc, f1, Matrix.one_mul]
  have core_arithmetic_le_lem_2850 : I + I ≠ 0 := by rw [← two_mul]; exact mul_ne_zero two_ne_zero I_ne_zero
  rw [sub_eq_add_neg, ← neg_smul]
  change matrixDef_792 T * y * matrixDef_106 T = 0 ↔ _
  constructor
  · intro h0
    have h1 : y * matrixDef_106 T = matrixDef_106 T * (y * matrixDef_106 T).toRows₂ := by
      rw [Matrix.mul_assoc] at h0
      generalize y * matrixDef_106 T = M at h0 ⊢
      rw [← fromRows_toRows M, matrixDef_792, fromCols_mul_fromRows, Matrix.one_mul, Matrix.neg_mul, add_neg_eq_zero] at h0
      conv_lhs => rw [← fromRows_toRows M, h0]
      rw [matrixDef_106, fromRows_mul, Matrix.one_mul]
    have h2 : (matrixLinearDef_1292 T + -I • (1 : AbelianHeightsNs14 (g + r) ℂ)) * (y * matrixDef_106 T) = 0 := by
      rw [h1, ← hR, e, add_neg_cancel, zero_smul, smul_zero, fromRows_zero, Matrix.mul_zero]
    have h3 : ∀ M : Matrix (artinGaloisDef_1040 (g + r)) (Fin (g + r)) ℂ, 
        (matrixLinearDef_1292 T + -I • (1 : AbelianHeightsNs14 (g + r) ℂ)) * y * (matrixLinearDef_1292 T + I • (1 : AbelianHeightsNs14 (g + r) ℂ)) * M = 0 := fun M => by
      rw [Matrix.mul_assoc, d M, e, neg_add_cancel, zero_smul, hR, ← Matrix.mul_assoc, Matrix.mul_assoc _ y, h2,
        Matrix.zero_mul]
    generalize (matrixLinearDef_1292 T + -I • 1) * y * (matrixLinearDef_1292 T + I • 1) = X at h3 ⊢
    rw [← Matrix.mul_one X, ← fromCols_toCols (1 : AbelianHeightsNs14 (g + r) ℂ), mul_fromCols, h3, h3, fromCols_zero]
  · intro h0
    have h1 := congrArg (fun X : AbelianHeightsNs14 (g + r) ℂ => X * (matrixLinearDef_1116 T * fromRows (1 : ArtinGaloisNs1088 (g + r)) (0 : ArtinGaloisNs1088 (g + r)))) h0
    simp only [Matrix.mul_assoc, e, smul_zero, Matrix.zero_mul] at h1
    rw [hR, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_smul, Matrix.mul_smul, smul_eq_zero_iff_right core_arithmetic_le_lem_2850,
      d (y * matrixDef_106 T), e] at h1
    have h2 := congrArg (fun X : Matrix (artinGaloisDef_1040 (g + r)) (Fin (g + r)) ℂ => (matrixLinearDef_1116 T)⁻¹ * X) h1
    simp only [← Matrix.mul_assoc (matrixLinearDef_1116 T)⁻¹ (matrixLinearDef_1116 T), f2, Matrix.one_mul, Matrix.mul_zero] at h2
    rw [← fromRows_zero, fromRows_ext_iff, ← neg_add, smul_eq_zero_iff_right (neg_ne_zero.2 core_arithmetic_le_lem_2850)] at h2
    rw [Matrix.mul_assoc, d (y * matrixDef_106 T), h2.2, hR, ← Matrix.mul_assoc, det_iff_lem_18, Matrix.zero_mul]
theorem matrix_linear_eq_zero_of_det_lem_22 {T : ArtinGaloisNs1088 (g + r)} (h : (matrixLinearDef_1116 T).det ≠ 0) : (matrixLinearDef_1292 T - I • 1) * (matrixLinearDef_1292 T + I • 1) = 0 := by
  have h1 := (poly_iff_lem_26 h 1).1 (by rw [ev, Matrix.mul_one]; exact det_iff_lem_18 T)
  rwa [Matrix.mul_one] at h1

end OptimalSubvarieties.MatrixLinearNs1428.CoreArithmeticNs3312
