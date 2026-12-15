import Proofs.MatrixLinear.BMvpolyPolyCoeff

set_option autoImplicit false
noncomputable section
namespace MatrixLinearNs642.WittSubspaceNs304
open Matrix Complex MatrixLinearNs642.B
open MatrixLinearNs2372 (AbelianHeightsNs14 absDef_314 IsSubmoduleEqPred8)
open PureShimura (MatrixMatrixSumStruct ad matrix_linear_mem_lem_2370 matrix_linear_nonempty_lem_12 matrix_linear_prop_of_mvpoly_poly_lem_2 matrixLinearDef_510 IsMatrixLinearEqPred634 SchemesCurvesGaloisNs)

section
variable {n : ℕ} (L : MatrixMatrixSumStruct n) (J₀ : Fin n → ℝ)

lemma core_arithmetic_eq_lem_24950 (γ δ : GL (Fin n) ℤ) : PureShimura.arithmeticAction (γ * δ) = PureShimura.arithmeticAction γ ∘ PureShimura.arithmeticAction δ :=
  funext fun x => (congrArg (· *ᵥ x) (matrix_eq_lem_940 γ δ)).trans (mulVec_mulVec _ _ _).symm
lemma core_arithmetic_eq_lem_248 : PureShimura.arithmeticAction (1 : GL (Fin n) ℤ) = id := funext fun x => (congrArg (· *ᵥ x) matrix_eq_lem_1670).trans (one_mulVec x)

def coreArithmeticDef_8 : Subgroup (GL (Fin n) ℤ) where
  carrier := {γ | IsMatrixLinearEqPred634 L J₀ γ}
  one_mem' := ⟨fun x => by simp, by rw [core_arithmetic_eq_lem_248, Set.image_id]⟩
  mul_mem' := fun {γ δ} a b => ⟨fun x => by
    rw [Units.val_mul, mul_assoc, b.1, ← mul_assoc, a.1, mulVec_mulVec, mul_assoc],
    by rw [core_arithmetic_eq_lem_24950, Set.image_comp, b.2, a.2]⟩
  inv_mem' := fun {γ} a => ⟨fun x => by
    have := a.1 (γ⁻¹.1 *ᵥ x)
    rw [mulVec_mulVec, Units.mul_inv, one_mulVec] at this
    rw [Units.inv_mul_eq_iff_eq_mul, ← mul_assoc, this, Units.mul_inv_cancel_right], by
    conv_lhs => rw [← a.2, ← Set.image_comp, ← core_arithmetic_eq_lem_24950, inv_mul_cancel, core_arithmetic_eq_lem_248, Set.image_id]⟩

theorem abelian_heights_le_of_abs_lem : SchemesCurvesGaloisNs L J₀ (coreArithmeticDef_8 L J₀) :=
  ⟨fun _ h => h, {1}, Set.finite_singleton _, fun γ h => ⟨1, rfl, by rwa [inv_one, one_mul]⟩⟩
end

def combinatorics_graph_exists_lem_2 : MatrixMatrixSumStruct 3 where
  c := ![!![0, -2, 0; 0, 0, 1; 0, 0, 0], !![2, 0, 0; 0, 0, 0; 0, 0, -2], !![0, 0, 0; -1, 0, 0; 0, 2, 0]]
  alt := by decide
  jac := by decide

def J₀ : Fin 3 → ℝ := ![-1 / 2, 0, 1 / 2]

lemma matrix_linear_eq_lem_11628 {R : Type} [CommRing R] (x : Fin 3 → R) :
    ad combinatorics_graph_exists_lem_2 R x = !![2 * x 1, -2 * x 0, 0; -x 2, 0, x 0; 0, 2 * x 2, -2 * x 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ad, combinatorics_graph_exists_lem_2, Fin.sum_univ_three, mul_comm]

lemma core_arithmetic_eq_lem_6770 : matrix_linear_mem_lem_2370 combinatorics_graph_exists_lem_2 ℝ = !![0, 0, 4; 0, 8, 0; 4, 0, 0] := by
  have : matrix_linear_mem_lem_2370 combinatorics_graph_exists_lem_2 ℤ = !![0, 0, 4; 0, 8, 0; 4, 0, 0] := by decide
  rw [show matrix_linear_mem_lem_2370 combinatorics_graph_exists_lem_2 ℝ = (matrix_linear_mem_lem_2370 combinatorics_graph_exists_lem_2 ℤ).map (Int.cast : ℤ → ℝ) from rfl, this]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

lemma core_arithmetic_lt_lem_240 : ad combinatorics_graph_exists_lem_2 ℝ J₀ = !![0, 1, 0; -1 / 2, 0, -1 / 2; 0, 1, 0] := by
  rw [matrix_linear_eq_lem_11628]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [J₀] <;> norm_num

theorem convex_measure_mem_lem_12 : J₀ ∈ matrix_linear_nonempty_lem_12 combinatorics_graph_exists_lem_2 := by
  refine ⟨?_, ?_⟩
  · rw [core_arithmetic_lt_lem_240, pow_three]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [mul_apply, Fin.sum_univ_three] <;> norm_num
  · rw [show -(matrix_linear_mem_lem_2370 combinatorics_graph_exists_lem_2 ℝ * (1 + (2 : ℝ) • ad combinatorics_graph_exists_lem_2 ℝ J₀ ^ 2)) = diagonal ![4, 8, 4] by
      rw [core_arithmetic_lt_lem_240, core_arithmetic_eq_lem_6770, pow_two, one_fin_three]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [mul_apply, Fin.sum_univ_three] <;> norm_num]
    exact posDef_diagonal_iff.2 fun i => by fin_cases i <;> simp

theorem abs_mem_of_submodule_matrix_lem_4 : matrixLinearDef_510 combinatorics_graph_exists_lem_2 J₀ = 1 := by
  have a := rank_le_width (ad combinatorics_graph_exists_lem_2 ℝ J₀)
  have e : (!![1, 0, 0; 0, 1, 0] : Matrix (Fin 2) (Fin 3) ℝ) * ad combinatorics_graph_exists_lem_2 ℝ J₀ *
      (!![0, -2; 1, 0; 0, 0] : Matrix (Fin 3) (Fin 2) ℝ) = 1 := by
    rw [core_arithmetic_lt_lem_240]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [mul_apply, Fin.sum_univ_three]
  have b := (rank_mul_le_left _ (!![0, -2; 1, 0; 0, 0] : Matrix (Fin 3) (Fin 2) ℝ)).trans
    (rank_mul_le_right (!![1, 0, 0; 0, 1, 0] : Matrix (Fin 2) (Fin 3) ℝ) (ad combinatorics_graph_exists_lem_2 ℝ J₀))
  rw [e, rank_one, Fintype.card_fin] at b
  rw [matrixLinearDef_510]
  omega

def matrixLinearDef_284 : Fin 3 → AbelianHeightsNs14 1 ℤ := ![fromBlocks 0 1 0 0, fromBlocks 1 0 0 (-1), fromBlocks 0 0 1 0]

def SchemesCurvesNs32 : CombinatoricsGraphNs30 combinatorics_graph_exists_lem_2 J₀ 1 0 where
  ρ i := (Int.castRingHom ℚ).mapMatrix (matrixLinearDef_284 i)
  z := Fin.elim0
  t := Fin.elim0
  τ₀ := diagonal fun _ => I
  ind := Fintype.linearIndependent_iff.2 fun x h i => by
    have a := congrFun (congrFun h (.inl 0)) (.inr 0)
    have b := congrFun (congrFun h (.inl 0)) (.inl 0)
    have c := congrFun (congrFun h (.inr 0)) (.inl 0)
    simp [Fin.sum_univ_three, matrixLinearDef_284] at a b c
    fin_cases i
    exacts [a, b, c]
  lie i j := by
    have : ∀ i j, matrixLinearDef_284 i * matrixLinearDef_284 j - matrixLinearDef_284 j * matrixLinearDef_284 i = ∑ k, combinatorics_graph_exists_lem_2.c i k j • matrixLinearDef_284 k := by decide
    rw [← map_mul, ← map_mul, ← map_sub, this, map_sum]
    exact Finset.sum_congr rfl fun k _ => (map_zsmul _ _ _).trans (Int.cast_smul_eq_zsmul ℚ _ _).symm
  prop_fld_2142 i := by
    ext (p | p) (q | q) <;> fin_cases i <;> fin_cases p <;> fin_cases q <;> simp [matrixLinearDef_284, J, mul_apply]
  artin_galois_eq_lem_7226 k := k.elim0
  cen k := k.elim0
  mem := ⟨isSymm_diagonal _, by
    rw [diagonal_map zero_im]
    exact posDef_diagonal_iff.2 fun _ => by simp⟩
  artinGaloisDef_132 := by
    ext (p | p) q <;> fin_cases p <;> fin_cases q <;>
      simp [matrixLinearDef_284, J₀, mul_apply, Fin.sum_univ_three, Matrix.sum_apply] <;> norm_num

def U {R : Type} [CommRing R] (t : R) : Matrix (Fin 3) (Fin 3) R := !![1, -2 * t, -t ^ 2; 0, 1, t; 0, 0, 1]

section
variable {R : Type} [CommRing R]
lemma combinatorics_graph_prop_lem_1440 (s t : R) : U s * U t = U (s + t) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [U, mul_apply, Fin.sum_univ_three] <;> ring
lemma core_arithmetic_le_lem_32 : U (0 : R) = 1 := by rw [one_fin_three]; simp [U]
lemma core_arithmetic_lt_lem_860 (t : R) (x : Fin 3 → R) : U t * ad combinatorics_graph_exists_lem_2 R x = ad combinatorics_graph_exists_lem_2 R (U t *ᵥ x) * U t := by
  rw [matrix_linear_eq_lem_11628, matrix_linear_eq_lem_11628]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [U, mul_apply, mulVec, dotProduct, Fin.sum_univ_three] <;> ring
end

lemma core_arithmetic_mem_lem_1280 (t : ℝ) {x : Fin 3 → ℝ} (h : x ∈ matrix_linear_nonempty_lem_12 combinatorics_graph_exists_lem_2) : U t *ᵥ x ∈ matrix_linear_nonempty_lem_12 combinatorics_graph_exists_lem_2 := by
  have a : U t * U (-t) = 1 := by rw [combinatorics_graph_prop_lem_1440, add_neg_cancel, core_arithmetic_le_lem_32]
  have u : IsUnit (U t) := isUnit_iff_exists.2 ⟨_, a, by rw [combinatorics_graph_prop_lem_1440, neg_add_cancel, core_arithmetic_le_lem_32]⟩
  have s : ∀ k : ℕ, U t * ad combinatorics_graph_exists_lem_2 ℝ x ^ k = ad combinatorics_graph_exists_lem_2 ℝ (U t *ᵥ x) ^ k * U t := fun k =>
    SemiconjBy.pow_right (core_arithmetic_lt_lem_860 t x) k
  have k : star (U t) * matrix_linear_mem_lem_2370 combinatorics_graph_exists_lem_2 ℝ * U t = matrix_linear_mem_lem_2370 combinatorics_graph_exists_lem_2 ℝ := by
    rw [core_arithmetic_eq_lem_6770]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [U, mul_apply, Fin.sum_univ_three] <;> ring
  refine ⟨u.mul_right_cancel (by rw [← s, h.1, mul_neg, neg_mul, core_arithmetic_lt_lem_860]),
    (Matrix.IsUnit.posDef_star_left_conjugate_iff u).1 ?_⟩
  rw [mul_neg, neg_mul, ← mul_assoc, mul_assoc _ _ (U t), add_mul, Matrix.smul_mul, ← s, one_mul, mul_add,
    Matrix.mul_smul, ← mul_assoc, k]
  have := h.2
  rwa [mul_add, mul_one, Matrix.mul_smul] at this

lemma cont_mem_lem_22 (t : ℝ) {x : Fin 3 → ℝ} (h : x ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 combinatorics_graph_exists_lem_2 J₀) : U t *ᵥ x ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 combinatorics_graph_exists_lem_2 J₀ := by
  have c : Continuous fun t : ℝ => U t *ᵥ x := Continuous.matrix_mulVec (continuous_matrix fun i j => by
    fin_cases i <;> fin_cases j <;> simp [U] <;> fun_prop) continuous_const
  rw [matrix_linear_prop_of_mvpoly_poly_lem_2, connectedComponentIn_eq h]
  exact (isPreconnected_range c).subset_connectedComponentIn ⟨0, by beta_reduce; rw [core_arithmetic_le_lem_32, one_mulVec]⟩
    (by rintro _ ⟨s, rfl⟩; exact core_arithmetic_mem_lem_1280 s (connectedComponentIn_subset _ _ h)) ⟨t, rfl⟩

def V (k : ℤ) : GL (Fin 3) ℤ :=
  ⟨U k, U (-k), by rw [combinatorics_graph_prop_lem_1440, add_neg_cancel, core_arithmetic_le_lem_32], by rw [combinatorics_graph_prop_lem_1440, neg_add_cancel, core_arithmetic_le_lem_32]⟩

lemma core_arithmetic_eq_lem_5286 (k : ℤ) : IsMatrixLinearEqPred634 combinatorics_graph_exists_lem_2 J₀ (V k) := by
  have e : ∀ x, PureShimura.arithmeticAction (V k) x = U (k : ℝ) *ᵥ x := fun x => congrArg (· *ᵥ x) (by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [V, U])
  refine ⟨core_arithmetic_lt_lem_860 k, Set.Subset.antisymm ?_ fun x h => ⟨_, cont_mem_lem_22 (-k) h, ?_⟩⟩
  · rintro _ ⟨x, h, rfl⟩
    rw [e]
    exact cont_mem_lem_22 _ h
  · rw [e, mulVec_mulVec, combinatorics_graph_prop_lem_1440, add_neg_cancel, core_arithmetic_le_lem_32, one_mulVec]

theorem ex : ∃ (L : MatrixMatrixSumStruct 3) (J₀ : Fin 3 → ℝ) (Γ : Subgroup (GL (Fin 3) ℤ)), J₀ ∈ matrix_linear_nonempty_lem_12 L ∧
    (∃ g m, Nonempty (CombinatoricsGraphNs30 L J₀ g m)) ∧ SchemesCurvesGaloisNs L J₀ Γ ∧ matrixLinearDef_510 L J₀ = 1 ∧ (Γ : Set (GL (Fin 3) ℤ)).Infinite :=
  ⟨combinatorics_graph_exists_lem_2, J₀, coreArithmeticDef_8 _ _, convex_measure_mem_lem_12, ⟨1, 0, ⟨SchemesCurvesNs32⟩⟩, abelian_heights_le_of_abs_lem _ _, abs_mem_of_submodule_matrix_lem_4, Set.infinite_of_injective_forall_mem (f := V)
    (fun _ _ h => congrArg (fun γ : GL (Fin 3) ℤ => γ.1 1 2) h) core_arithmetic_eq_lem_5286⟩

end MatrixLinearNs642.WittSubspaceNs304
