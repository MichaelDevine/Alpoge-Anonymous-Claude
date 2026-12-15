import Proofs.MatrixLinear.MatrixLinearNs826CoreArithmeticLe

set_option autoImplicit false

noncomputable section
namespace OptimalSubvarieties.MatrixLinearNs826
open Matrix Complex MatrixLinearNs2372 Module
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

theorem matrix_linear_eq_lem_9472 {R : Type} [Field R] (c c' : R) (a a' : AbelianHeightsNs14 g R) (v v' : MatrixLinearNs2262 g r R) (S S' : OptimalSubvarieties.MatrixLinearNs1734 r R) :
    linearRecurrenceDef c a v S + linearRecurrenceDef c' a' v' S' = linearRecurrenceDef (c + c') (a + a') (v + v') (S + S') :=
  (map_add (matrixLinearDef_1478 g r R) (c, a, v, S) (c', a', v', S')).symm

theorem matrix_linear_eq_lem_7264 {R : Type} [Field R] {c : R} {a a' : AbelianHeightsNs14 g R} {v v' : MatrixLinearNs2262 g r R} {S S' : OptimalSubvarieties.MatrixLinearNs1734 r R} (h1 : a = a')
    (h2 : v = v') (h3 : S = S') : linearRecurrenceDef c a v S = linearRecurrenceDef c a' v' S' := by rw [h1, h2, h3]

theorem matrix_linear_eq_of_matrix_lem_1036 (A : Matrix (Fin (g + r)) (Fin (g + r)) ℝ) (h : A.IsSymm) : witt_subspace_exists_lem_2 A =
    linearRecurrenceDef 0 (witt_subspace_exists_lem_2 (A.submatrix (Fin.castAdd r) (Fin.castAdd r))) (fromRows (A.submatrix (Fin.castAdd r) (Fin.natAdd g)) 0)
      (A.submatrix (Fin.natAdd g) (Fin.natAdd g)) := by
  refine matrix_linear_eq_lem_1836 fun x y => ?_
  rw [matrix_linear_eq_lem_4926, transpose_fromRows, J, fromCols_mul_fromBlocks]
  rcases x with (x | x) | x | x <;> rcases y with (y | y) | y | y <;> simp [witt_subspace_exists_lem_2, matrix_linear_eq_lem_9940, h.apply]

theorem matrix_linear_eq_of_matrix_lem_666 (v : MatrixLinearNs2262 g r ℝ) (p : Matrix (Fin g) (Fin r) ℝ) :
    matrixLinearDef_962 v (fromRows p 0) = -(pᵀ * v.toRows₂ + v.toRows₂ᵀ * p) := by
  conv_lhs => rw [← fromRows_toRows v]
  simp only [matrixLinearDef_962, transpose_fromRows, J, fromCols_mul_fromBlocks, fromCols_mul_fromRows]
  simp
  abel

def matrix_linear_eq_lem_8048 (X Z : Matrix (Fin g) (Fin g) ℝ) : AbelianHeightsNs14 g ℝ := fromBlocks (X * Z) (-(X * Z * X)) Z (-(Z * X))
def ConvexMeasureNs736 (j : AbelianHeightsNs14 g ℝ) (v : MatrixLinearNs2262 g r ℝ) : AbelianHeightsNs14 (g + r) ℝ := linearRecurrenceDef 0 j (-(j * v)) (-((2 : ℝ)⁻¹ • matrixLinearDef_962 v (j * v)))

theorem matrix_abs_le_lem_26 (g r : ℕ) (B : ℝ) : ∃ C : ℝ, ∀ (X Z : Matrix (Fin g) (Fin g) ℝ) (v : MatrixLinearNs2262 g r ℝ), (∀ a b, |X a b| ≤ B) →
    (∀ a b, |Z a b| ≤ B) → (∀ a b, |v a b| ≤ B) → ∀ a b, |ConvexMeasureNs736 (matrix_linear_eq_lem_8048 X Z) v a b| ≤ C := by
  have c0 : Continuous fun p : Matrix (Fin g) (Fin g) ℝ × Matrix (Fin g) (Fin g) ℝ × MatrixLinearNs2262 g r ℝ => matrix_linear_eq_lem_8048 p.1 p.2.1 :=
    Continuous.matrix_fromBlocks (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
  have c1 : Continuous fun p : Matrix (Fin g) (Fin g) ℝ × Matrix (Fin g) (Fin g) ℝ × MatrixLinearNs2262 g r ℝ =>
      ConvexMeasureNs736 (matrix_linear_eq_lem_8048 p.1 p.2.1) p.2.2 := by
    refine (matrixLinearDef_1478 g r ℝ).continuous_of_finiteDimensional.comp (f := fun p : Matrix (Fin g) (Fin g) ℝ ×
      Matrix (Fin g) (Fin g) ℝ × MatrixLinearNs2262 g r ℝ => ((0 : ℝ), matrix_linear_eq_lem_8048 p.1 p.2.1, -(matrix_linear_eq_lem_8048 p.1 p.2.1 * p.2.2),
        -((2 : ℝ)⁻¹ • matrixLinearDef_962 p.2.2 (matrix_linear_eq_lem_8048 p.1 p.2.1 * p.2.2)))) ?_
    unfold matrixLinearDef_962
    fun_prop
  have k : ∀ {m n : Type}, IsCompact {A : Matrix m n ℝ | ∀ a b, |A a b| ≤ B} := fun {m n} => by
    have := isCompact_univ_pi fun _ : m => isCompact_univ_pi fun _ : n => isCompact_Icc (a := -B) (b := B)
    have e : {A : Matrix m n ℝ | ∀ a b, |A a b| ≤ B} =
        (Set.univ.pi fun _ : m => Set.univ.pi fun _ : n => Set.Icc (-B) B : Set (m → n → ℝ)) :=
      Set.ext fun A => ⟨fun h a _ b _ => abs_le.1 (h a b), fun h a b => abs_le.2 (h a trivial b trivial)⟩
    rw [e]
    exact this
  obtain ⟨C, hC⟩ := (k.prod (k.prod k)).bddAbove_image
    (f := fun p => ∑ q : artinGaloisDef_1040 (g + r) × artinGaloisDef_1040 (g + r), |ConvexMeasureNs736 (matrix_linear_eq_lem_8048 p.1 p.2.1) p.2.2 q.1 q.2|)
    (continuous_finsetSum _ fun q _ => (c1.matrix_elem q.1 q.2).abs).continuousOn
  exact ⟨C, fun X Z v h1 h2 h3 a b => (Finset.single_le_sum (f := fun q : artinGaloisDef_1040 (g + r) × artinGaloisDef_1040 (g + r) =>
    |ConvexMeasureNs736 (matrix_linear_eq_lem_8048 X Z) v q.1 q.2|) (fun _ _ => abs_nonneg _) (Finset.mem_univ (a, b))).trans
      (hC ⟨(X, Z, v), ⟨h1, h2, h3⟩, rfl⟩)⟩

theorem matrix_linear_eq_lem_6600 {T : ArtinGaloisNs1088 (g + r)} (h : T ∈ absDef_574 g r) :
    linearRecurrenceDef 0 (artinGaloisDef_132 (tau_2 T)) (-(artinGaloisDef_132 (tau_2 T) * polynomial_rings_eq_lem_2610 T)) (-(matrixLinearDef_1370 T).map im - (2 : ℝ)⁻¹ • matrixLinearDef_962 (polynomial_rings_eq_lem_2610 T) (artinGaloisDef_132 (tau_2 T) * polynomial_rings_eq_lem_2610 T)) +
      witt_subspace_exists_lem_2 (T.map im) = ConvexMeasureNs736 (matrix_linear_eq_lem_8048 ((tau_2 T).map re) ((tau_2 T).map im)⁻¹) (polynomial_rings_eq_lem_2610 T) := by
  have e1 : matrix_linear_eq_lem_8048 ((tau_2 T).map re) ((tau_2 T).map im)⁻¹ = artinGaloisDef_132 (tau_2 T) + witt_subspace_exists_lem_2 ((tau_2 T).map im) := by
    simp [matrix_linear_eq_lem_8048, artinGaloisDef_132, witt_subspace_exists_lem_2, fromBlocks_add]
  have e2 : witt_subspace_exists_lem_2 ((tau_2 T).map im) * polynomial_rings_eq_lem_2610 T = -fromRows ((submoduleDef_176 T).map im) 0 := by
    rw [witt_subspace_exists_lem_2, polynomial_rings_eq_lem_2610, fromBlocks_mul_fromRows, fromRows_neg]
    simp [mul_nonsing_inv_cancel_left _ _ ((isUnit_iff_isUnit_det _).1 (show ((tau_2 T).map im).PosDef from h.2.2).isUnit)]
  rw [matrix_linear_eq_of_matrix_lem_1036 _ (h.1.map _), e1, ConvexMeasureNs736, Matrix.add_mul, e2, matrix_linear_eq_lem_9472, add_zero]
  refine matrix_linear_eq_lem_7264 rfl ?_ ?_
  · show _ + fromRows ((submoduleDef_176 T).map im) 0 = -(_ + -_)
    abel
  · have matrix_linear_eq_lem_9940 : matrixLinearDef_962 (polynomial_rings_eq_lem_2610 T) (artinGaloisDef_132 (tau_2 T) * polynomial_rings_eq_lem_2610 T + -fromRows ((submoduleDef_176 T).map im) 0) =
        matrixLinearDef_962 (polynomial_rings_eq_lem_2610 T) (artinGaloisDef_132 (tau_2 T) * polynomial_rings_eq_lem_2610 T) - matrixLinearDef_962 (polynomial_rings_eq_lem_2610 T) (fromRows ((submoduleDef_176 T).map im) 0) := by
      rw [← sub_eq_add_neg]
      exact map_sub (matrixDef_206 g r ℝ (polynomial_rings_eq_lem_2610 T)) _ _
    show _ - _ + _ = -((2 : ℝ)⁻¹ • matrixLinearDef_962 _ _)
    rw [matrix_linear_eq_lem_9940, matrix_linear_eq_of_matrix_lem_666]
    ext i j
    simp [matrixLinearDef_1370, matrixMatrixDef_14, Matrix.mul_apply]
    ring

theorem matrix_linear_eq_lem_6928 (p q : MatrixLinearNs2262 g r ℝ) : matrixMatrixDef_14 (matrixLinearDef_962 p q) = matrixLinearDef_962 (matrixMatrixDef_14 p) (matrixMatrixDef_14 q) := by
  have matrix_eq_zero_lem_168 : matrixMatrixDef_14 (J (Fin g) ℝ) = J (Fin g) ℂ := abs_lt_lem_276 ofRealHom
  have hs : ∀ A B : OptimalSubvarieties.MatrixLinearNs1734 r ℝ, matrixMatrixDef_14 (A - B) = matrixMatrixDef_14 A - matrixMatrixDef_14 B := fun A B => by ext; simp [matrixMatrixDef_14]
  simp only [matrixLinearDef_962, hs, matrix_eq_lem_692, matrix_eq_zero_lem_168]
  rfl

theorem sum_ne_zero_of_abs_lem (l1 : coefficientNorm) (m1 : IsMatrixLinearIffPred110) (val_fld_1812 : IsDetIffPred6) (𝔥 : Lie (g + r)) {T : ArtinGaloisNs1088 (g + r)} (h : OptimalSubvarieties.ConvexMeasureNs1540 𝔥 T) :
    matrixMatrixDef_14 (linearRecurrenceDef 0 (artinGaloisDef_132 (tau_2 T)) (-(artinGaloisDef_132 (tau_2 T) * polynomial_rings_eq_lem_2610 T))
      (-(matrixLinearDef_1370 T).map im - (2 : ℝ)⁻¹ • matrixLinearDef_962 (polynomial_rings_eq_lem_2610 T) (artinGaloisDef_132 (tau_2 T) * polynomial_rings_eq_lem_2610 T))) ∈ OptimalSubvarieties.core_arithmetic_le_lem 𝔥 := by
  obtain ⟨a1, hp, a3⟩ := h
  have sp : matrixMatrixDef_14 (artinGaloisDef_132 (tau_2 T)) ∈ submoduleDef_290 g := mvpoly_poly_coeff_lt_lem_20 ofRealHom ((l1 g).1 (tau_2 T) a1.2).2.1
  rw [(val_fld_1812 g r T a1).2.2.1] at a3
  have artin_galois_le_lem_2990 : matrixDef_206 g r ℂ (matrixMatrixDef_14 (polynomial_rings_eq_lem_2610 T)) (matrixMatrixDef_14 (artinGaloisDef_132 (tau_2 T) * polynomial_rings_eq_lem_2610 T)) = matrixMatrixDef_14 (matrixLinearDef_962 (polynomial_rings_eq_lem_2610 T) (artinGaloisDef_132 (tau_2 T) * polynomial_rings_eq_lem_2610 T)) :=
    (matrix_linear_eq_lem_6928 _ _).symm
  have coreArithmeticDef_1900 := matrix_eq_lem_692 (artinGaloisDef_132 (tau_2 T)) (polynomial_rings_eq_lem_2610 T)
  generalize artinGaloisDef_132 (tau_2 T) * polynomial_rings_eq_lem_2610 T = w at *
  generalize matrixLinearDef_962 (polynomial_rings_eq_lem_2610 T) w = β at *
  have polynomial_rings_le_lem_1056 : matrixLinearDef_1478 g r ℂ (I, matrixMatrixDef_14 (artinGaloisDef_132 (tau_2 T)), I • matrixMatrixDef_14 (polynomial_rings_eq_lem_2610 T) - matrixMatrixDef_14 w, (2 * I) • matrixLinearDef_1370 T - (2 : ℂ)⁻¹ • matrixMatrixDef_14 β) ∈ OptimalSubvarieties.core_arithmetic_le_lem 𝔥 := a3
  have hcj : ∀ c a b S, val_lt_lem_128 (matrixLinearDef_1478 g r ℂ (c, a, b, S)) = matrixLinearDef_1478 g r ℂ (starRingEnd ℂ c, val_lt_lem_128 a, val_lt_lem_128 b, val_lt_lem_128 S) :=
    (val_iff_lem_12 m1 𝔥 hp).conj
  have h_step_hyp_47926 : ∀ c a b S c' a' b' S', a ∈ submoduleDef_290 g → a' ∈ submoduleDef_290 g → ad (matrixLinearDef_1478 g r ℂ (c, a, b, S)) (matrixLinearDef_1478 g r ℂ (c', a', b', S')) =
      matrixLinearDef_1478 g r ℂ (0, ad a a', a * b' - a' * b + c' • b - c • b', matrixDef_206 g r ℂ b b' + (2 * c') • S - (2 * c) • S') :=
    (val_iff_lem_12 m1 𝔥 hp).matrix_linear_le_of_matrix_lem_2
  have polynomial_rings_le_lem_1128 : val_lt_lem_128 _ ∈ OptimalSubvarieties.core_arithmetic_le_lem 𝔥 := submodule_le_lem_258 𝔥 polynomial_rings_le_lem_1056
  rw [hcj] at polynomial_rings_le_lem_1128
  have R : matrixLinearDef_1478 g r ℂ (0, matrixMatrixDef_14 (artinGaloisDef_132 (tau_2 T)), -matrixMatrixDef_14 w, -(2 : ℂ) • matrixMatrixDef_14 ((matrixLinearDef_1370 T).map im) - (2 : ℂ)⁻¹ • matrixMatrixDef_14 β) ∈ OptimalSubvarieties.core_arithmetic_le_lem 𝔥 := by
    convert (OptimalSubvarieties.core_arithmetic_le_lem 𝔥).smul_mem (2 : ℂ)⁻¹ (add_mem polynomial_rings_le_lem_1056 polynomial_rings_le_lem_1128) using 1
    rw [← map_add, ← map_smul]
    refine congrArg _ (Prod.ext (by simp) (Prod.ext ?_ (Prod.ext ?_ ?_))) <;> ext <;>
      apply Complex.ext <;> simp [matrixMatrixDef_14, val_lt_lem_128] <;> ring
  have W : matrixLinearDef_1478 g r ℂ (1, 0, matrixMatrixDef_14 (polynomial_rings_eq_lem_2610 T), matrixLinearDef_1370 T + val_lt_lem_128 (matrixLinearDef_1370 T)) ∈ OptimalSubvarieties.core_arithmetic_le_lem 𝔥 := by
    convert (OptimalSubvarieties.core_arithmetic_le_lem 𝔥).smul_mem (-(2⁻¹ * I)) (sub_mem polynomial_rings_le_lem_1056 polynomial_rings_le_lem_1128) using 1
    rw [← map_sub, ← map_smul]
    refine congrArg _ (Prod.ext (by apply Complex.ext <;> simp; norm_num) (Prod.ext ?_ (Prod.ext ?_ ?_))) <;> ext <;>
      apply Complex.ext <;> simp [matrixMatrixDef_14, val_lt_lem_128] <;> ring
  have U := linear_recurrence_eq_zero_lem_28 𝔥 _ W _ R
  rw [h_step_hyp_47926 _ _ _ _ _ _ _ _ (zero_mem _) sp, map_neg, artin_galois_le_lem_2990, ← coreArithmeticDef_1900] at U
  convert add_mem R ((OptimalSubvarieties.core_arithmetic_le_lem 𝔥).smul_mem (4 : ℂ)⁻¹ U) using 1
  rw [← map_smul, ← map_add]
  refine (matrix_linear_eq_lem_10452 ofRealHom _ _ _ _).trans ?_
  show matrixLinearDef_1478 g r ℂ (ofRealHom 0, matrixMatrixDef_14 (artinGaloisDef_132 (tau_2 T)), matrixMatrixDef_14 (-w), matrixMatrixDef_14 (-(matrixLinearDef_1370 T).map im - (2 : ℝ)⁻¹ • β)) = _
  refine congrArg _ (Prod.ext (by simp) (Prod.ext (by simp [core_arithmetic_eq_lem_188]) (Prod.ext ?_ ?_)))
  · ext
    simp [matrixMatrixDef_14]
  · ext
    simp [matrixMatrixDef_14]
    ring

theorem matrix_linear_eq_lem_9946 (l1 : coefficientNorm) (core_arithmetic_le_lem_1308 : ArtinGaloisNs1838) (val_fld_5530 : ArtinGaloisNs2432) (m1 : IsMatrixLinearIffPred110) (val_fld_1812 : IsDetIffPred6) (val_fld_3294 : IsMatrixLinearIffPred28) : IsDiffLePred := by
  refine fun g r => ⟨fun 𝔥 T₀ h₀ => ⟨matrix_linear_iff_lem_614 l1 core_arithmetic_le_lem_1308 val_fld_5530 m1 val_fld_1812 val_fld_3294 𝔥 T₀ h₀, fun T Δ h => ?_, ?_, fun Δ => ?_⟩,
    fun c hc => ?_⟩
  · have a := shift _ (linear_recurrence_eq_zero_lem_28 𝔥) T Δ h
    have b := shift _ (linear_recurrence_eq_zero_lem_28 𝔥) (T + Δ) (-Δ) (by rw [schemes_curves_eq_lem_2264]; exact neg_mem h)
    rw [add_neg_cancel_right] at b
    exact ⟨a.1.antisymm b.1, a.2.antisymm b.2⟩
  · rw [(matrix_linear_eq_lem_7238 val_fld_1812 h₀.1).2.1, Matrix.smul_mul, matrix_linear_eq_zero_lem_1462, smul_zero]
  · rw [(matrix_linear_eq_lem_7238 val_fld_1812 h₀.1).2.1, Matrix.mul_assoc, (matrix_linear_eq_lem_7238 val_fld_1812 h₀.1).1]
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.sub_mul, Matrix.mul_sub, matrixDef_792, matrixDef_106, fromCols_mul_fromRows,
      Matrix.one_mul, Matrix.mul_one]
    module
  obtain ⟨C, hC⟩ := matrix_abs_le_lem_26 g r (max 1 (1 / (c * c)))
  refine ⟨1 + g * (1 + g) + g + C, fun 𝔥 T hT h => ⟨_, (OptimalSubvarieties.core_arithmetic_le_lem 𝔥).smul_mem (-I) (sum_ne_zero_of_abs_lem l1 m1 val_fld_1812 𝔥 h), fun i j => ?_⟩⟩
  obtain ⟨-, polynomial_rings_eq_lem_4406, -, polynomial_rings_exists_lem_690, core_arithmetic_le_lem_4402⟩ := hT.2.1
  obtain ⟨Z, matrix_linear_mem_lem_1776, -, matrix_linear_mem_lem_616⟩ := MatrixLinearNs2372.Count2.PolynomialRingsNs410.matrix_abs_le_of_sum_lem ((tau_2 T).map im) (c * c) (mul_pos hc hc) fun m => le_trans (by
    rw [mul_assoc, Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ =>
      mul_le_mul_of_nonneg_right (polynomial_rings_eq_lem_4406 a) (sq_nonneg _)) hc.le) (polynomial_rings_exists_lem_690 m)
  have k := hC ((tau_2 T).map re) Z (polynomial_rings_eq_lem_2610 T) (fun a b => le_max_of_le_left ((core_arithmetic_le_lem_4402 a b).trans (by norm_num)))
    (fun a b => le_max_of_le_right (matrix_linear_mem_lem_616 a b)) (fun a b => le_max_of_le_left (hT.2.2.1 a b)) i j
  rw [← inv_eq_right_inv matrix_linear_mem_lem_1776, ← matrix_linear_eq_lem_6600 h.1] at k
  generalize linearRecurrenceDef 0 (artinGaloisDef_132 (tau_2 T)) _ _ = E at k ⊢
  refine (norm_le_abs_re_add_abs_im _).trans (add_le_add ?_ (le_trans (le_of_eq ?_) k))
  · have := (core_arithmetic_eq_lem_8478 hT).re
    have p : (0 : ℝ) ≤ 1 + g * (1 + g) + g := by positivity
    rcases i with i | i <;> rcases j with j | j <;> simp [matrixMatrixDef_14, this, p]
  · rcases i with i | i <;> rcases j with j | j <;> simp [matrixMatrixDef_14, witt_subspace_exists_lem_2, add_comm]

end OptimalSubvarieties.MatrixLinearNs826
