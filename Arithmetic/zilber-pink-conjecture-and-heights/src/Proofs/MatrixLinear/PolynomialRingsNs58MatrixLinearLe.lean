import Proofs.MatrixLinear.PolynomialRingsNs58NormLePred22

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.PolynomialRingsNs58
open Matrix Complex MatrixLinearNs2372
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r n : ℕ}

namespace U
def matrix_linear_le_lem_12 {R : Type} [Field R] (a : R) (w : Fin n → R) : MatrixLinearNs1734 (n + 1) R := diagonal (Fin.cons a fun j => 2 * w j)
section
variable {R : Type} [Field R]
theorem matrix_linear_eq_lem_8424 (a : R) (w : Fin n → R) : (matrix_linear_le_lem_12 a w).IsSymm := isSymm_diagonal _
theorem integral_lt_lem_6 (a a' : R) (w w' : Fin n → R) : matrix_linear_le_lem_12 a w + matrix_linear_le_lem_12 a' w' = matrix_linear_le_lem_12 (a + a') (w + w') := by
  rw [matrix_linear_le_lem_12, matrix_linear_le_lem_12, matrix_linear_le_lem_12, diagonal_add]
  congr 1
  funext i
  refine Fin.cases ?_ (fun i => ?_) i <;> simp [mul_add]
theorem convex_measure_eq_lem_3852 (t a : R) (w : Fin n → R) : t • matrix_linear_le_lem_12 a w = matrix_linear_le_lem_12 (t * a) (t • w) := by
  rw [matrix_linear_le_lem_12, matrix_linear_le_lem_12, ← diagonal_smul]
  congr 1
  funext i
  refine Fin.cases ?_ (fun i => ?_) i <;> simp [mul_left_comm]
theorem matrix_lt_lem_24 (t : R) : t • (single 0 0 1 : MatrixLinearNs1734 (n + 1) R) = matrix_linear_le_lem_12 t 0 := by
  ext i j
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;>
    simp [matrix_linear_le_lem_12, diagonal_apply, Matrix.single_apply, (Fin.succ_ne_zero _).symm]
theorem polynomial_rings_eq_lem_6472 {S : Type} [Field S] (f : R →+* S) (a : R) (w : Fin n → R) :
    (matrix_linear_le_lem_12 a w).map f = matrix_linear_le_lem_12 (f a) fun j => f (w j) := by
  rw [matrix_linear_le_lem_12, matrix_linear_le_lem_12, diagonal_map (map_zero f)]
  congr 1
  funext i
  refine Fin.cases ?_ (fun i => ?_) i <;> simp [map_ofNat]
theorem matrix_linear_eq_zero_lem_1404 (a : R) (w : Fin n → R) {i j} (h : i ≠ j) : matrix_linear_le_lem_12 a w i j = 0 := diagonal_apply_ne _ h
theorem matrix_linear_eq_lem_2338 [CharZero R] {s : MatrixLinearNs1734 (n + 1) R} (h : ∀ i j, i ≠ j → s i j = 0) :
    s = matrix_linear_le_lem_12 (s 0 0) fun j => s j.succ j.succ / 2 := by
  ext i j
  by_cases e : i = j
  · subst e
    rw [matrix_linear_le_lem_12, diagonal_apply_eq]
    refine Fin.cases rfl (fun i => ?_) i
    rw [Fin.cons_succ, mul_div_cancel₀ _ two_ne_zero]
  · rw [h i j e, matrix_linear_eq_zero_lem_1404 _ _ e]
theorem matrix_linear_exists_of_matrix_lem_36 {ι : Type} {v : Matrix ι (Fin (n + 1)) R} (h : ∀ i (j : Fin n), v i j.succ = 0) : v = IsNormLePred22 n fun i => v i 0 := by
  ext i j
  exact Fin.cases rfl (fun j => h i j) j
theorem matrix_exists_lem_164 (p q : artinGaloisDef_1040 g → R) : ∃ t, matrixLinearDef_962 (IsNormLePred22 n p) (IsNormLePred22 n q) = matrix_linear_le_lem_12 t 0 :=
  ⟨q ⬝ᵥ J (Fin g) R *ᵥ p - p ⬝ᵥ J (Fin g) R *ᵥ q, by
    rw [matrixLinearDef_962, Matrix.mul_assoc, Matrix.mul_assoc, matrix_lt_lem_50 (J (Fin g) R) p, matrix_lt_lem_50 (J (Fin g) R) q, matrix_linear_eq_lem_4654, matrix_linear_eq_lem_4654, ← sub_smul,
      matrix_lt_lem_24]⟩
variable (R) in
def matrixDef_468 (ι : Type) (n : ℕ) : (ι → R) →ₗ[R] Matrix ι (Fin (n + 1)) R where
  toFun := IsNormLePred22 n
  map_add' := matrix_linear_eq_zero_lem_1446
  map_smul' t p := by
    ext i j
    refine Fin.cases ?_ (fun j => ?_) j <;> simp [IsNormLePred22]
variable (R) in
def convex_measure_eq_zero_lem_18 (n : ℕ) : (Fin n → R) →ₗ[R] MatrixLinearNs1734 (n + 1) R where
  toFun := matrix_linear_le_lem_12 0
  map_add' w w' := by rw [integral_lt_lem_6, add_zero]
  map_smul' t w := by rw [convex_measure_eq_lem_3852, mul_zero]; rfl
theorem submodule_iff_lem_128 {L : Submodule R (Fin n → R)} {s : MatrixLinearNs1734 (n + 1) R} :
    s ∈ Submodule.span R {(single 0 0 1 : MatrixLinearNs1734 (n + 1) R)} ⊔ L.map (convex_measure_eq_zero_lem_18 R n) ↔ ∃ w ∈ L, ∃ a, s = matrix_linear_le_lem_12 a w := by
  have k : ∀ (a : R) (w : Fin n → R), a • (single 0 0 1 : MatrixLinearNs1734 (n + 1) R) + convex_measure_eq_zero_lem_18 R n w = matrix_linear_le_lem_12 a w := fun a w => by
    rw [matrix_lt_lem_24]
    exact (integral_lt_lem_6 a 0 0 w).trans (by rw [add_zero, zero_add])
  rw [Submodule.mem_sup]
  constructor
  · rintro ⟨_, h, _, ⟨w, hw, rfl⟩, rfl⟩
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 h
    exact ⟨w, hw, a, k a w⟩
  · rintro ⟨w, hw, a, rfl⟩
    exact ⟨_, Submodule.mem_span_singleton.2 ⟨a, rfl⟩, _, ⟨w, hw, rfl⟩, k a w⟩
variable [CharZero R] {μ ν : Type}
theorem matrix_linear_le_of_submodule_matrix_lem_4 (s : Set (Matrix μ ν ℚ)) :
    submoduleMatrixSubmoduleDef R (Submodule.span ℚ s) = Submodule.span R ((fun A => A.map (Rat.cast : ℚ → R)) '' s) := by
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_mono (Set.image_mono Submodule.subset_span))
  rintro _ ⟨A, hA, rfl⟩
  show A.map (Rat.cast : ℚ → R) ∈ Submodule.span R _
  induction hA using Submodule.span_induction with
  | mem A h => exact Submodule.subset_span ⟨A, h, rfl⟩
  | zero => rw [Matrix.map_zero _ Rat.cast_zero]; exact zero_mem _
  | add A B _ _ a b => rw [Matrix.map_add _ Rat.cast_add]; exact add_mem a b
  | smul q A _ a =>
    rw [show (q • A).map (Rat.cast : ℚ → R) = (q : R) • A.map (Rat.cast : ℚ → R) by ext i j; simp]
    exact Submodule.smul_mem _ _ a
theorem matrix_linear_le_of_submodule_matrix_lem_2 (U V : Submodule ℚ (Matrix μ ν ℚ)) : submoduleMatrixSubmoduleDef R (U ⊔ V) = submoduleMatrixSubmoduleDef R U ⊔ submoduleMatrixSubmoduleDef R V := by
  rw [show U ⊔ V = Submodule.span ℚ ((U : Set _) ∪ V) by rw [Submodule.span_union, U.span_eq, V.span_eq], matrix_linear_le_of_submodule_matrix_lem_4,
    Set.image_union, Submodule.span_union]
  rfl
omit [CharZero R] in
theorem matrix_linear_mem_of_submodule_matrix_lem_4 {ι : Type} (f : (ι → ℚ) →ₗ[ℚ] Matrix μ ν ℚ) (f' : (ι → R) →ₗ[R] Matrix μ ν R)
    (h : ∀ b, (f b).map (Rat.cast : ℚ → R) = f' fun i => (b i : R)) (B : Submodule ℚ (ι → ℚ)) :
    submoduleMatrixSubmoduleDef R (B.map f) = (submoduleDef_192 R (B : Set (ι → ℚ))).map f' := by
  rw [submoduleMatrixSubmoduleDef, submoduleDef_192, Submodule.map_span, Submodule.map_coe, Set.image_image, Set.image_image]
  exact congrArg _ (Set.image_congr fun b _ => h b)
theorem submodule_matrix_lt_lem : submoduleMatrixSubmoduleDef R (submoduleDef_44 n) = Submodule.span R {(single 0 0 1 : MatrixLinearNs1734 (n + 1) R)} := by
  rw [submoduleDef_44, matrix_linear_le_of_submodule_matrix_lem_4, Set.image_singleton]
  congr 2
  ext i j
  simp only [Matrix.map_apply, Matrix.single_apply]
  split_ifs <;> simp
omit [CharZero R] in
theorem submodule_mem_lem_2 {ι : Type} [Fintype ι] (x : ι → R) : x ∈ submoduleDef_192 R ((⊤ : Submodule ℚ (ι → ℚ)) : Set (ι → ℚ)) := by
  classical
  rw [pi_eq_sum_univ x]
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span
    ⟨fun j => if i = j then 1 else 0, trivial, funext fun j => ?_⟩)
  by_cases e : i = j <;> simp [e]
end
def ArtinGaloisNs1516 (L : Submodule ℚ (Fin n → ℚ)) : Sub (n + 1) := submoduleDef_44 n ⊔ L.map (convex_measure_eq_zero_lem_18 ℚ n)
theorem submodule_iff_lem_174 {L : Submodule ℚ (Fin n → ℚ)} {s} : s ∈ ArtinGaloisNs1516 L ↔ ∃ w ∈ L, ∃ a, s = matrix_linear_le_lem_12 a w := submodule_iff_lem_128
theorem matrix_linear_iff_of_submodule_lem_50 {L : Submodule ℚ (Fin n → ℚ)} {s} :
    s ∈ submoduleMatrixSubmoduleDef ℂ (ArtinGaloisNs1516 L) ↔ ∃ w ∈ submoduleDef_192 ℂ (L : Set (Fin n → ℚ)), ∃ a, s = matrix_linear_le_lem_12 a w := by
  rw [ArtinGaloisNs1516, matrix_linear_le_of_submodule_matrix_lem_2, submodule_matrix_lt_lem, matrix_linear_mem_of_submodule_matrix_lem_4 (convex_measure_eq_zero_lem_18 ℚ n) (convex_measure_eq_zero_lem_18 ℂ n) fun b =>
    (polynomial_rings_eq_lem_6472 (Rat.castHom ℂ) 0 b).trans (congrArg (fun a => matrix_linear_le_lem_12 a fun j => (b j : ℂ)) Rat.cast_zero)]
  exact submodule_iff_lem_128
theorem matrix_linear_iff_of_submodule_lem_36 {B : Submodule ℚ (artinGaloisDef_1040 g → ℚ)} {v} :
    v ∈ submoduleMatrixSubmoduleDef ℝ (B.map (matrixDef_468 ℚ (artinGaloisDef_1040 g) n)) ↔ ∃ x ∈ submoduleDef_192 ℝ (B : Set (artinGaloisDef_1040 g → ℚ)), IsNormLePred22 n x = v := by
  rw [matrix_linear_mem_of_submodule_matrix_lem_4 (matrixDef_468 ℚ (artinGaloisDef_1040 g) n) (matrixDef_468 ℝ (artinGaloisDef_1040 g) n) fun b => matrix_linear_eq_lem_8064 _ Rat.cast_zero b]
  rfl
theorem det_eq_lem_342 {𝔥 : Lie g} (h : IsMatrixMatrixEqZeroPred2 𝔥) {B : Submodule ℚ (artinGaloisDef_1040 g → ℚ)} (hB : ∀ a ∈ 𝔥, ∀ b ∈ B, a *ᵥ b ∈ B)
    (L : Submodule ℚ (Fin n → ℚ)) : CoreArithmeticNs1322 𝔥 (B.map (matrixDef_468 ℚ (artinGaloisDef_1040 g) n)) (ArtinGaloisNs1516 L) := by
  refine ⟨h, fun S hS => ?_, ?_, ?_⟩
  · obtain ⟨w, -, a, rfl⟩ := submodule_iff_lem_174.1 hS
    exact matrix_linear_eq_lem_8424 a w
  · rintro a ha _ ⟨b, hb, rfl⟩
    exact ⟨_, hB a ha b hb, (matrix_lt_lem_50 a b).symm⟩
  · rintro _ ⟨b, -, rfl⟩ _ ⟨b', -, rfl⟩
    exact submodule_iff_lem_174.2 ⟨0, zero_mem L, matrix_exists_lem_164 b b'⟩
theorem finrank_submodule_eq_lem_4 : Module.finrank ℚ ((⊤ : Submodule ℚ (artinGaloisDef_1040 g → ℚ)).map (matrixDef_468 ℚ (artinGaloisDef_1040 g) n)) = g + g := by
  rw [Submodule.map_top, LinearMap.finrank_range_of_inj (f := matrixDef_468 ℚ (artinGaloisDef_1040 g) n)
    fun p q e => funext fun i => congrFun (congrFun e i) 0]
  simp
theorem finrank_submodule_eq_lem_30 : Module.finrank ℚ (ArtinGaloisNs1516 (⊤ : Submodule ℚ (Fin n → ℚ))) = n + 1 := by
  have : ArtinGaloisNs1516 (⊤ : Submodule ℚ (Fin n → ℚ)) = LinearMap.range (diagonalLinearMap (Fin (n + 1)) ℚ ℚ) := by
    ext s
    rw [submodule_iff_lem_174]
    constructor
    · rintro ⟨w, -, a, rfl⟩
      exact ⟨_, rfl⟩
    · rintro ⟨d, rfl⟩
      exact ⟨_, trivial, _, matrix_linear_eq_lem_2338 fun i j e => diagonal_apply_ne d e⟩
  rw [this, LinearMap.finrank_range_of_inj (f := diagonalLinearMap (Fin (n + 1)) ℚ ℚ) fun _ _ e => diagonal_injective e]
  simp
theorem matrix_linear_ne_zero_lem_372 (u : Fin n → ℂ) : ∃ k : Fin n → ℤ, matrixLinearDef_900 (fun j => complexAnalyticDef_42 (u j)) = matrix_linear_le_lem_12 0 u + matrix_linear_le_lem_12 0 fun j => (k j : ℂ) := by
  choose k hk using fun j => Complex.exp_eq_exp_iff_exists_int.1 (exp_log (exp_ne_zero (2 * Real.pi * I * u j)))
  refine ⟨k, ?_⟩
  rw [integral_lt_lem_6, add_zero, matrixLinearDef_900, matrix_linear_le_lem_12]
  congr 2
  funext j
  have : (Real.pi * I : ℂ) ≠ 0 := mul_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero) I_ne_zero
  rw [complexAnalyticDef_42, hk j, div_eq_iff this, Pi.add_apply]
  ring
theorem artin_galois_ne_zero_lem_124 (o : Option {p : Fin (n + 1) × Fin (n + 1) // p.1 ≤ p.2}) (s : ArtinGaloisNs1088 (n + 1)) (k : Fin n → ℤ) :
    ex ((fun j => (suppCoeffDef o j : ℂ)) ⬝ᵥ (s + matrix_linear_le_lem_12 0 fun j => (k j : ℂ)) *ᵥ (fun j => (suppCoeffDef o j : ℂ)) / 2) =
      ex ((fun j => (suppCoeffDef o j : ℂ)) ⬝ᵥ s *ᵥ (fun j => (suppCoeffDef o j : ℂ)) / 2) := by
  obtain ⟨m, hm⟩ : ∃ m : Fin (n + 1) → ℤ, (fun j => (suppCoeffDef o j : ℂ)) = fun j => (m j : ℂ) := by
    cases o with
    | none => exact ⟨0, funext fun j => by simp [suppCoeffDef]⟩
    | some p =>
      refine ⟨fun j => if j = p.1.1 ∨ j = p.1.2 then 1 else 0, funext fun j => ?_⟩
      by_cases e : j = p.1.1 ∨ j = p.1.2 <;> simp [suppCoeffDef, e]
  rw [hm]
  refine Complex.exp_eq_exp_iff_exists_int.2 ⟨∑ j, m j.succ * k j * m j.succ, ?_⟩
  have : (fun j => (m j : ℂ)) ⬝ᵥ (matrix_linear_le_lem_12 0 fun j => (k j : ℂ)) *ᵥ (fun j => (m j : ℂ)) =
      2 * ((∑ j, m j.succ * k j * m j.succ : ℤ) : ℂ) := by
    simp only [matrix_linear_le_lem_12, dotProduct, mulVec_diagonal, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Int.cast_sum, Int.cast_mul,
      Finset.mul_sum, zero_mul, mul_zero, zero_add]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [add_mulVec, dotProduct_add, this]
  ring
end U
end OptimalSubvarieties.PolynomialRingsNs58
