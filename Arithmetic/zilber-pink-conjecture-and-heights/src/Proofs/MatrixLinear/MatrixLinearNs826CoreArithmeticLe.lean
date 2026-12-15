import Proofs.CoreArithmetic.MatrixLinearNs826CoreArithmeticEq
import Proofs.MatrixLinear.MatrixLinearNs826Lt128

set_option autoImplicit false

noncomputable section
namespace OptimalSubvarieties.MatrixLinearNs826
open Matrix Complex MatrixLinearNs2372 Module
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

section
variable {G : ℕ}
def core_arithmetic_le_lem_4728 (G : ℕ) : Matrix (artinGaloisDef_1040 G) (Fin G) ℂ := fromRows 1 0
def core_arithmetic_eq_lem_9840 (G : ℕ) : Matrix (Fin G) (artinGaloisDef_1040 G) ℂ := fromCols 0 1
def polynomial_rings_eq_lem_2 (Δ : ArtinGaloisNs1088 G) : AbelianHeightsNs14 G ℂ := fromBlocks 0 Δ 0 0

theorem matrix_linear_eq_zero_lem_498 (T : ArtinGaloisNs1088 G) : core_arithmetic_le_lem_4728 G * matrixDef_792 T + matrixDef_106 T * core_arithmetic_eq_lem_9840 G = 1 := by
  rw [core_arithmetic_le_lem_4728, core_arithmetic_eq_lem_9840, matrixDef_792, matrixDef_106, fromRows_mul_fromCols, fromRows_mul_fromCols, fromBlocks_add, ← fromBlocks_one]
  simp
theorem matrix_linear_eq_zero_lem_1462 (T : ArtinGaloisNs1088 G) : matrixDef_792 T * matrixDef_106 T = 0 := by simp [matrixDef_792, matrixDef_106, fromCols_mul_fromRows]
theorem combinatorics_graph_le_lem_1686 (Δ : ArtinGaloisNs1088 G) : polynomial_rings_eq_lem_2 Δ * polynomial_rings_eq_lem_2 Δ = 0 := by simp [polynomial_rings_eq_lem_2, fromBlocks_multiply]
theorem schemes_curves_eq_lem_2264 (Δ : ArtinGaloisNs1088 G) : polynomial_rings_eq_lem_2 (-Δ) = -polynomial_rings_eq_lem_2 Δ := by simp [polynomial_rings_eq_lem_2, fromBlocks_neg]
theorem matrix_abs_lt_lem_6 (T Δ : ArtinGaloisNs1088 G) : matrixDef_792 (T + Δ) = matrixDef_792 T * (1 - polynomial_rings_eq_lem_2 Δ) := by
  rw [Matrix.mul_sub, Matrix.mul_one, matrixDef_792, matrixDef_792, polynomial_rings_eq_lem_2, fromCols_mul_fromBlocks]
  ext i (j | j) <;> simp
  ring
theorem matrix_abs_lt_lem_60 (T Δ : ArtinGaloisNs1088 G) : matrixDef_106 (T + Δ) = (1 + polynomial_rings_eq_lem_2 Δ) * matrixDef_106 T := by
  rw [Matrix.add_mul, Matrix.one_mul, matrixDef_106, matrixDef_106, polynomial_rings_eq_lem_2, fromBlocks_mul_fromRows]
  ext (i | i) j <;> simp

def linear_recurrence_eq_lem_96 (T : ArtinGaloisNs1088 G) : AbelianHeightsNs14 G ℂ →ₗ[ℂ] ArtinGaloisNs1088 G where
  toFun A := matrixDef_792 T * A * matrixDef_106 T
  map_add' A B := by rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' t A := by simp
def linear_recurrence_eq_lem_6 (T : ArtinGaloisNs1088 G) : AbelianHeightsNs14 G ℂ →ₗ[ℂ] Matrix (Fin G) (artinGaloisDef_1040 G) ℂ × Matrix (artinGaloisDef_1040 G) (Fin G) ℂ where
  toFun A := (matrixDef_792 T * A, A * matrixDef_106 T)
  map_add' A B := by rw [Matrix.mul_add, Matrix.add_mul]; rfl
  map_smul' t A := by simp

theorem finrank_submodule_eq_lem_48 (U : Submodule ℂ (AbelianHeightsNs14 G ℂ)) (T : ArtinGaloisNs1088 G) : finrankSubmoduleDef_2 U T = finrank ℂ (U.map (linear_recurrence_eq_lem_96 T)) :=
  congrArg (fun V : Submodule ℂ _ => finrank ℂ V) (Submodule.span_eq (U.map (linear_recurrence_eq_lem_96 T)))
theorem finrank_submodule_eq_lem_14 (U : Submodule ℂ (AbelianHeightsNs14 G ℂ)) (T : ArtinGaloisNs1088 G) : finrankSubmoduleDef_8 U T = finrank ℂ (U.map (linear_recurrence_eq_lem_6 T)) :=
  congrArg (fun V : Submodule ℂ _ => finrank ℂ V) (Submodule.span_eq (U.map (linear_recurrence_eq_lem_6 T)))
theorem submodule_mem_lem_382 (𝔩 : Lie G) (T : ArtinGaloisNs1088 G) : OptimalSubvarieties.finrankDef_12 𝔩 T = finrankSubmoduleDef_2 (OptimalSubvarieties.core_arithmetic_le_lem 𝔩) T := by
  rw [finrank_submodule_eq_lem_48, OptimalSubvarieties.core_arithmetic_le_lem, Submodule.map_span, Set.image_image]
  rfl

theorem finrank_eq_of_submodule_lem_18 {V W : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [AddCommGroup W] [Module ℂ W]
    (f : V →ₗ[ℂ] W) (U : Submodule ℂ V) : finrank ℂ (U.map f) + finrank ℂ ↥(U ⊓ LinearMap.ker f) = finrank ℂ U := by
  rw [← LinearMap.finrank_range_add_finrank_ker (f ∘ₗ U.subtype), LinearMap.range_comp, Submodule.range_subtype,
    LinearMap.ker_comp, ← Submodule.map_comap_subtype, Submodule.finrank_map_subtype_eq]

theorem matrix_linear_eq_lem_1174 (T : ArtinGaloisNs1088 G) (J : AbelianHeightsNs14 G ℂ) (h1 : J * matrixDef_106 T = I • matrixDef_106 T) (h2 : matrixDef_792 T * J = -I • matrixDef_792 T) (h3 : J * J = -1) :
    LinearMap.ker (linear_recurrence_eq_lem_96 T) = LinearMap.ker (ad J * ad J - (2 * I) • ad J) ∧
    LinearMap.ker (linear_recurrence_eq_lem_6 T) = LinearMap.ker (ad J - (2 * I) • 1) := by
  have i0 : (2 * I : ℂ) ≠ 0 := by simp
  have hL : ∀ {n : Type} (Z : Matrix (artinGaloisDef_1040 G) n ℂ), matrixDef_792 T * Z = 0 ↔ J * Z - I • Z = 0 := fun Z => by
    refine ⟨fun h => ?_, fun h => witt_subspace_prop_lem_2 i0 ?_⟩
    · have : Z = matrixDef_106 T * (core_arithmetic_eq_lem_9840 G * Z) := by
        conv_lhs => rw [← Matrix.one_mul Z, ← matrix_linear_eq_zero_lem_498 T, Matrix.add_mul, Matrix.mul_assoc, h, Matrix.mul_zero,
          zero_add, Matrix.mul_assoc]
      rw [this, ← Matrix.mul_assoc J, h1, Matrix.smul_mul, sub_self]
    · have := congrArg (matrixDef_792 T * ·) h
      simp only [Matrix.mul_sub, ← Matrix.mul_assoc, h2, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_zero] at this
      linear_combination (norm := module) -this
  have hR : ∀ Z : AbelianHeightsNs14 G ℂ, Z * matrixDef_106 T = 0 ↔ Z * J + I • Z = 0 := fun Z => by
    refine ⟨fun h => ?_, fun h => witt_subspace_prop_lem_2 i0 ?_⟩
    · have : Z = Z * core_arithmetic_le_lem_4728 G * matrixDef_792 T := by
        conv_lhs => rw [← Matrix.mul_one Z, ← matrix_linear_eq_zero_lem_498 T, Matrix.mul_add, ← Matrix.mul_assoc Z (matrixDef_106 T), h,
          Matrix.zero_mul, add_zero, ← Matrix.mul_assoc]
      rw [this, Matrix.mul_assoc _ _ J, h2, Matrix.mul_smul, neg_smul, neg_add_cancel]
    · have := congrArg (· * matrixDef_106 T) h
      simp only [Matrix.add_mul, Matrix.mul_assoc, h1, Matrix.smul_mul, Matrix.mul_smul, Matrix.zero_mul] at this
      linear_combination (norm := module) this
  have l1 : ∀ A, J * (J * A) = -A := fun A => by rw [← mul_assoc, h3, neg_one_mul]
  have sqrtNormIntegralDef : ∀ A, A * J * J = -A := fun A => by rw [mul_assoc, h3, mul_neg_one]
  refine ⟨Submodule.ext fun A => ?_, Submodule.ext fun A => ?_⟩
  · show matrixDef_792 T * A * matrixDef_106 T = 0 ↔ ad J (ad J A) - (2 * I) • ad J A = 0
    rw [Matrix.mul_assoc, hL, ← Matrix.mul_assoc, ← Matrix.smul_mul, ← Matrix.sub_mul, hR]
    have : ad J (ad J A) - (2 * I) • ad J A = (-2 : ℂ) • ((J * A - I • A) * J + I • (J * A - I • A)) := by
      simp only [core_arithmetic_eq_lem_188, mul_sub, sub_mul, l1, sqrtNormIntegralDef, smul_mul_assoc, mul_assoc J A J]
      linear_combination (norm := module) -((2 * I_mul_I) • A)
    rw [this, smul_eq_zero, or_iff_right (by norm_num)]
  · show (matrixDef_792 T * A, A * matrixDef_106 T) = 0 ↔ J * A - A * J - (2 * I) • A = 0
    rw [Prod.mk_eq_zero, hL, hR]
    refine ⟨fun h => by linear_combination (norm := module) h.1 - h.2, fun h => ?_⟩
    have a := congrArg (J * ·) h
    have b := congrArg (· * J) h
    simp only [mul_sub, sub_mul, l1, sqrtNormIntegralDef, smul_mul_assoc, mul_smul_comm, mul_zero, zero_mul, mul_assoc J A J] at a b
    have c : J * A + A * J = 0 := witt_subspace_prop_lem_2 i0 (by linear_combination (norm := module) -a - b)
    exact ⟨witt_subspace_prop_lem_2 two_ne_zero (by linear_combination (norm := module) c + h),
      witt_subspace_prop_lem_2 two_ne_zero (by linear_combination (norm := module) c - h)⟩

theorem shift (U : Submodule ℂ (AbelianHeightsNs14 G ℂ)) (hb : ∀ A ∈ U, ∀ B ∈ U, ad A B ∈ U) (T Δ : ArtinGaloisNs1088 G) (h : polynomial_rings_eq_lem_2 Δ ∈ U) :
    finrankSubmoduleDef_2 U (T + Δ) ≤ finrankSubmoduleDef_2 U T ∧ finrankSubmoduleDef_8 U (T + Δ) ≤ finrankSubmoduleDef_8 U T := by
  have e := combinatorics_graph_le_lem_1686 Δ
  have st : ∀ A ∈ U, (1 - polynomial_rings_eq_lem_2 Δ) * A * (1 + polynomial_rings_eq_lem_2 Δ) ∈ U := fun A a => by
    convert add_mem (sub_mem a (hb _ h _ a)) (U.smul_mem (2 : ℂ)⁻¹ (hb _ h _ (hb _ h _ a))) using 1
    have : ad (polynomial_rings_eq_lem_2 Δ) (ad (polynomial_rings_eq_lem_2 Δ) A) = (2 : ℂ) • -(polynomial_rings_eq_lem_2 Δ * A * polynomial_rings_eq_lem_2 Δ) := by
      rw [two_smul]
      simp only [core_arithmetic_eq_lem_188]
      linear_combination (norm := noncomm_ring) e * A + A * e
    rw [this, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul, core_arithmetic_eq_lem_188]
    noncomm_ring
  have e1 : (1 + polynomial_rings_eq_lem_2 Δ) * (1 - polynomial_rings_eq_lem_2 Δ) = 1 := by linear_combination (norm := noncomm_ring) -e
  simp only [finrank_submodule_eq_lem_48, finrank_submodule_eq_lem_14]
  constructor
  · refine Submodule.finrank_mono ?_
    rintro _ ⟨A, a, rfl⟩
    refine ⟨_, st A a, ?_⟩
    show matrixDef_792 T * ((1 - polynomial_rings_eq_lem_2 Δ) * A * (1 + polynomial_rings_eq_lem_2 Δ)) * matrixDef_106 T = matrixDef_792 (T + Δ) * A * matrixDef_106 (T + Δ)
    simp only [matrix_abs_lt_lem_6, matrix_abs_lt_lem_60, Matrix.mul_assoc]
  · let Ψ : Matrix (Fin G) (artinGaloisDef_1040 G) ℂ × Matrix (artinGaloisDef_1040 G) (Fin G) ℂ →ₗ[ℂ]
        Matrix (Fin G) (artinGaloisDef_1040 G) ℂ × Matrix (artinGaloisDef_1040 G) (Fin G) ℂ :=
      { toFun := fun p => (p.1 * (1 - polynomial_rings_eq_lem_2 Δ), (1 + polynomial_rings_eq_lem_2 Δ) * p.2)
        map_add' := fun p q => by simp only [Prod.fst_add, Prod.snd_add, Matrix.add_mul p.1,
          Matrix.mul_add _ p.2, Prod.mk_add_mk]
        map_smul' := fun t p => by simp }
    refine le_trans (Submodule.finrank_mono ?_) (Submodule.finrank_map_le Ψ _)
    rintro _ ⟨A, a, rfl⟩
    refine ⟨_, ⟨_, st A a, rfl⟩, Prod.ext ?_ ?_⟩
    · show matrixDef_792 T * ((1 - polynomial_rings_eq_lem_2 Δ) * A * (1 + polynomial_rings_eq_lem_2 Δ)) * (1 - polynomial_rings_eq_lem_2 Δ) = matrixDef_792 (T + Δ) * A
      simp only [matrix_abs_lt_lem_6, Matrix.mul_assoc, e1, Matrix.mul_one]
    · show (1 + polynomial_rings_eq_lem_2 Δ) * ((1 - polynomial_rings_eq_lem_2 Δ) * A * (1 + polynomial_rings_eq_lem_2 Δ) * matrixDef_106 T) = A * matrixDef_106 (T + Δ)
      simp only [matrix_abs_lt_lem_60, ← Matrix.mul_assoc, e1, Matrix.one_mul]

theorem matrix_eq_lem_460 (A B : AbelianHeightsNs14 G ℚ) : OptimalSubvarieties.toC (A * B) = OptimalSubvarieties.toC A * OptimalSubvarieties.toC B := Matrix.map_mul (f := Rat.castHom ℂ)
theorem matrix_linear_eq_lem_13344 (A B : AbelianHeightsNs14 G ℚ) : OptimalSubvarieties.toC (A - B) = OptimalSubvarieties.toC A - OptimalSubvarieties.toC B := by ext; simp [OptimalSubvarieties.toC]

theorem linear_recurrence_eq_zero_lem_28 (𝔩 : Lie G) : ∀ A ∈ OptimalSubvarieties.core_arithmetic_le_lem 𝔩, ∀ B ∈ OptimalSubvarieties.core_arithmetic_le_lem 𝔩, ad A B ∈ OptimalSubvarieties.core_arithmetic_le_lem 𝔩 := by
  have k : ∀ A : AbelianHeightsNs14 G ℂ, (∀ B ∈ 𝔩, ad A (OptimalSubvarieties.toC B) ∈ OptimalSubvarieties.core_arithmetic_le_lem 𝔩) → ∀ B ∈ OptimalSubvarieties.core_arithmetic_le_lem 𝔩, ad A B ∈ OptimalSubvarieties.core_arithmetic_le_lem 𝔩 := fun A h =>
    show OptimalSubvarieties.core_arithmetic_le_lem 𝔩 ≤ (OptimalSubvarieties.core_arithmetic_le_lem 𝔩).comap (ad A) from Submodule.span_le.2 (by rintro _ ⟨B, b, rfl⟩; exact h B b)
  refine fun A a => k A fun B b => ?_
  have := neg_mem (k (OptimalSubvarieties.toC B) (fun C c => Submodule.subset_span ⟨_, 𝔩.lie_mem b c, by
    rw [Ring.lie_def, matrix_linear_eq_lem_13344, matrix_eq_lem_460, matrix_eq_lem_460, core_arithmetic_eq_lem_188]⟩) A a)
  rwa [core_arithmetic_eq_lem_188, neg_sub] at this

theorem submodule_le_lem_258 (𝔩 : Lie G) : OptimalSubvarieties.core_arithmetic_le_lem 𝔩 ≤ IsPolynomialRingsExistsPred102 (OptimalSubvarieties.core_arithmetic_le_lem 𝔩) := Submodule.span_le.2 (by
  rintro _ ⟨B, b, rfl⟩
  refine Submodule.subset_span ⟨B, b, ?_⟩
  ext
  simp [val_lt_lem_128, OptimalSubvarieties.toC])

theorem abs_lt_lem_276 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) : (J (Fin G) R).map f = J (Fin G) S := by
  ext (i | i) (j | j) <;> simp [J, one_apply, apply_ite f]

theorem mvpoly_poly_coeff_lt_lem_20 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {a : AbelianHeightsNs14 G R} (h : PolynomialRingsNs660 a) : PolynomialRingsNs660 (a.map f) := by
  have := congrArg (fun A : AbelianHeightsNs14 G R => A.map f) h
  simpa only [PolynomialRingsNs660, Matrix.map_add _ (map_add f), Matrix.map_mul, abs_lt_lem_276, transpose_map,
    Matrix.map_zero _ (map_zero f)] using this

def submoduleDef_290 (G : ℕ) : Submodule ℂ (AbelianHeightsNs14 G ℂ) where
  carrier := {a | PolynomialRingsNs660 a}
  add_mem' a b := by
    simp only [Set.mem_setOf_eq, PolynomialRingsNs660, transpose_add] at a b ⊢
    linear_combination (norm := noncomm_ring) a + b
  zero_mem' := by simp [PolynomialRingsNs660]
  smul_mem' t A a := by
    simp only [Set.mem_setOf_eq, PolynomialRingsNs660, transpose_smul, smul_mul_assoc, mul_smul_comm, ← smul_add] at a ⊢
    rw [a, smul_zero]
end

variable {g r : ℕ}

theorem matrix_linear_eq_lem_1836 {R : Type} {A B : AbelianHeightsNs14 (g + r) R} (h : ∀ x y, A (matrix_linear_eq_lem_9940 g r x) (matrix_linear_eq_lem_9940 g r y) = B (matrix_linear_eq_lem_9940 g r x) (matrix_linear_eq_lem_9940 g r y)) :
    A = B := by
  ext i j
  obtain ⟨i, rfl⟩ := (matrix_linear_eq_lem_9940 g r).surjective i
  obtain ⟨j, rfl⟩ := (matrix_linear_eq_lem_9940 g r).surjective j
  exact h i j

theorem matrix_linear_eq_lem_4926 {R : Type} [Field R] (c : R) (a : AbelianHeightsNs14 g R) (v : MatrixLinearNs2262 g r R) (S : OptimalSubvarieties.MatrixLinearNs1734 r R) (x y) :
    linearRecurrenceDef c a v S (matrix_linear_eq_lem_9940 g r x) (matrix_linear_eq_lem_9940 g r y) = fromBlocks a (fromCols 0 v) (fromRows (-(vᵀ * J (Fin g) R)) 0)
      (fromBlocks (-c • 1) S 0 (c • 1)) x y := by
  simp only [linearRecurrenceDef, core_arithmetic_eq_lem_17920, reindex_apply, submatrix_apply, Equiv.symm_apply_apply]

theorem matrix_linear_eq_lem_10452 {R S : Type} [Field R] [Field S] (f : R →+* S) (c : R) (a : AbelianHeightsNs14 g R) (v : MatrixLinearNs2262 g r R) (s : OptimalSubvarieties.MatrixLinearNs1734 r R) :
    (linearRecurrenceDef c a v s).map f = linearRecurrenceDef (f c) (a.map f) (v.map f) (s.map f) := by
  refine matrix_linear_eq_lem_1836 fun x y => ?_
  rw [Matrix.map_apply, matrix_linear_eq_lem_4926, matrix_linear_eq_lem_4926, ← abs_lt_lem_276 f, ← transpose_map, ← Matrix.map_mul]
  generalize vᵀ * J (Fin g) R = w
  rcases x with x | x | x <;> rcases y with y | y | y <;> simp [one_apply, apply_ite f]

def matrixLinearDef_1478 (g r : ℕ) (R : Type) [Field R] : (R × AbelianHeightsNs14 g R × MatrixLinearNs2262 g r R × OptimalSubvarieties.MatrixLinearNs1734 r R) →ₗ[R] AbelianHeightsNs14 (g + r) R where
  toFun p := linearRecurrenceDef p.1 p.2.1 p.2.2.1 p.2.2.2
  map_add' p q := matrix_linear_eq_lem_1836 fun x y => by
    simp only [Matrix.add_apply, matrix_linear_eq_lem_4926]
    rcases x with x | x | x <;> rcases y with y | y | y <;> simp [Matrix.add_mul, add_mul, add_comm]
  map_smul' t p := matrix_linear_eq_lem_1836 fun x y => by
    simp only [Matrix.smul_apply, matrix_linear_eq_lem_4926]
    rcases x with x | x | x <;> rcases y with y | y | y <;> simp [mul_assoc]

def matrixDef_206 (g r : ℕ) (R : Type) [Field R] : MatrixLinearNs2262 g r R →ₗ[R] MatrixLinearNs2262 g r R →ₗ[R] OptimalSubvarieties.MatrixLinearNs1734 r R := LinearMap.mk₂ R matrixLinearDef_962
  (fun p p' q => by simp only [matrixLinearDef_962, transpose_add, Matrix.mul_add, Matrix.add_mul]; abel)
  (fun t p q => by simp [matrixLinearDef_962, smul_sub])
  (fun p q q' => by simp only [matrixLinearDef_962, transpose_add, Matrix.mul_add, Matrix.add_mul]; abel)
  (fun t p q => by simp [matrixLinearDef_962, smul_sub])

theorem matrix_linear_exists_lem_386 (m1 : IsMatrixLinearIffPred110) {A : AbelianHeightsNs14 (g + r) ℚ} (h : IsTensorLiouvilleExistsPred10 A) : ∃ c a v S, PolynomialRingsNs660 a ∧ A = linearRecurrenceDef c a v S := by
  obtain ⟨h1, c, h2⟩ := h
  obtain ⟨a, v, S, linear_recurrence_eq_lem_486, -, linear_recurrence_eq_lem_500⟩ := ((m1 g r).2.1 ℚ A (-c)).1 ⟨h1, by simpa using h2⟩
  exact ⟨_, a, v, S, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩

def val_iff_lem_12 (m1 : IsMatrixLinearIffPred110) (𝔥 : Lie (g + r)) (hp : ∀ A ∈ 𝔥, IsTensorLiouvilleExistsPred10 A) : CoreArithmeticNs104 (artinGaloisDef_1040 (g + r)) (artinGaloisDef_1040 g) (Fin r) where
  el := matrixLinearDef_1478 g r ℂ
  matrixLinearDef_962 := matrixDef_206 g r ℂ
  sp := submoduleDef_290 g
  h := OptimalSubvarieties.core_arithmetic_le_lem 𝔥
  alt p := sub_self _
  inj c a b S h := (((m1 g r).1 ℂ c 0 0 a 0 b 0 S 0).2.1.1 (h.trans (map_zero (matrixLinearDef_1478 g r ℂ)).symm)).2
  matrix_linear_le_of_matrix_lem_2 c a b S c' a' b' S' h h' := ((m1 g r).1 ℂ c c' 0 a a' b b' S S').2.2.2.2 h h'
  conj c a b S := matrix_linear_eq_lem_10452 (starRingEnd ℂ) c a b S
  prop_fld_1160 a h a' h' := by
    have k : PolynomialRingsNs660 a := h
    have k' : PolynomialRingsNs660 a' := h'
    show PolynomialRingsNs660 (a * a' - a' * a)
    simp only [PolynomialRingsNs660, transpose_sub, transpose_mul] at k k' ⊢
    linear_combination (norm := noncomm_ring) a'ᵀ * k - aᵀ * k' - k' * a + k * a'
  par A h := by
    have : OptimalSubvarieties.core_arithmetic_le_lem 𝔥 ≤ ((submoduleDef_290 g).comap (LinearMap.fst ℂ _ _ ∘ₗ LinearMap.snd ℂ _ _)).map (matrixLinearDef_1478 g r ℂ) :=
      Submodule.span_le.2 (by
        rintro _ ⟨B, b, rfl⟩
        obtain ⟨c, a, v, S, k, rfl⟩ := matrix_linear_exists_lem_386 m1 (hp B b)
        exact ⟨(_, _, _, _), mvpoly_poly_coeff_lt_lem_20 (Rat.castHom ℂ) k, (matrix_linear_eq_lem_10452 (Rat.castHom ℂ) c a v S).symm⟩)
    obtain ⟨p, k, rfl⟩ := this h
    exact ⟨_, _, _, _, k, rfl⟩
  hb := linear_recurrence_eq_zero_lem_28 𝔥
  hc := submodule_le_lem_258 𝔥

theorem matrix_eq_lem_692 {l m n : Type} [Fintype m] (A : Matrix l m ℝ) (B : Matrix m n ℝ) : matrixMatrixDef_14 (A * B) = matrixMatrixDef_14 A * matrixMatrixDef_14 B :=
  Matrix.map_mul (f := ofRealHom)

theorem matrix_linear_eq_lem_7238 (val_fld_1812 : IsDetIffPred6) {T : ArtinGaloisNs1088 (g + r)} (h : T ∈ absDef_574 g r) :
    matrixLinearDef_1292 T * matrixDef_106 T = I • matrixDef_106 T ∧ matrixDef_792 T * matrixLinearDef_1292 T = -I • matrixDef_792 T ∧ matrixLinearDef_1292 T * matrixLinearDef_1292 T = -1 := by
  obtain ⟨d, k, -⟩ := val_fld_1812 g r T h
  have u := mul_nonsing_inv _ d.isUnit
  have u' := nonsing_inv_mul _ d.isUnit
  refine ⟨((k _).2 rfl).1, ?_, ?_⟩
  · have z : ∀ Z : ArtinGaloisNs1088 (g + r), fromCols (0 : ArtinGaloisNs1088 (g + r)) Z * (fromBlocks (I • 1) 0 0 (-I • 1) : AbelianHeightsNs14 (g + r) ℂ) =
        -I • fromCols (0 : ArtinGaloisNs1088 (g + r)) Z := fun Z => by
      rw [fromCols_mul_fromBlocks]
      ext i (j | j) <;> simp
    have : matrixDef_792 T * matrixLinearDef_1116 T * (fromBlocks (I • 1) 0 0 (-I • 1) : AbelianHeightsNs14 (g + r) ℂ) = -I • (matrixDef_792 T * matrixLinearDef_1116 T) := by
      rw [matrixLinearDef_1116, mul_fromCols, matrix_linear_eq_zero_lem_1462]
      exact z _
    rw [matrixLinearDef_1292, ← Matrix.mul_assoc, ← Matrix.mul_assoc, this, Matrix.smul_mul, Matrix.mul_assoc, u, Matrix.mul_one]
  · have : (fromBlocks (I • 1) 0 0 (-I • 1) : AbelianHeightsNs14 (g + r) ℂ) * fromBlocks (I • 1) 0 0 (-I • 1) = -1 := by
      rw [← fromBlocks_one, fromBlocks_neg]
      simp [fromBlocks_multiply, smul_smul]
    rw [matrixLinearDef_1292]
    generalize (fromBlocks (I • 1) 0 0 (-I • 1) : AbelianHeightsNs14 (g + r) ℂ) = D at this
    linear_combination (norm := noncomm_ring) (matrixLinearDef_1116 T * D) * u' * (D * (matrixLinearDef_1116 T)⁻¹) + matrixLinearDef_1116 T * this * (matrixLinearDef_1116 T)⁻¹ - u

theorem convexMeasureDef_606 (l1 : coefficientNorm) (m1 : IsMatrixLinearIffPred110) (val_fld_1812 : IsDetIffPred6) (𝔥 : Lie (g + r)) (hp : ∀ A ∈ 𝔥, IsTensorLiouvilleExistsPred10 A) {T : ArtinGaloisNs1088 (g + r)}
    (h : T ∈ absDef_574 g r) : ∃ x y, (val_iff_lem_12 m1 𝔥 hp).MatrixLinearNs2362 (matrixLinearDef_1292 T) (matrixMatrixDef_14 (artinGaloisDef_132 (tau_2 T))) x y := by
  obtain ⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, -⟩ := (l1 g).1 (tau_2 T) h.2
  have sq : matrixMatrixDef_14 (artinGaloisDef_132 (tau_2 T)) * matrixMatrixDef_14 (artinGaloisDef_132 (tau_2 T)) = -1 := by
    rw [← matrix_eq_lem_692, linear_recurrence_eq_lem_486]
    ext i j
    simp [matrixMatrixDef_14, one_apply, apply_ite]
  refine ⟨_, _, (val_fld_1812 g r T h).2.2.1, (matrix_linear_eq_lem_7238 val_fld_1812 h).2.2, sq, by ext; simp [val_lt_lem_128, matrixMatrixDef_14], mvpoly_poly_coeff_lt_lem_20 ofRealHom linear_recurrence_eq_lem_500, ?_⟩
  rw [matrix_eq_lem_692, Matrix.mul_sub, Matrix.mul_smul, ← Matrix.mul_assoc, sq, Matrix.neg_mul, Matrix.one_mul]
  linear_combination (norm := module) I_mul_I • matrixMatrixDef_14 (polynomial_rings_eq_lem_2610 T)

def matrixLinearDef_526 (g r : ℕ) (R : Type) [Field R] : AbelianHeightsNs14 (g + r) R →ₗ[R] AbelianHeightsNs14 g R where
  toFun := artin_galois_mem_lem_1100
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem matrix_linear_iff_lem_614 (l1 : coefficientNorm) (core_arithmetic_le_lem_1308 : ArtinGaloisNs1838) (val_fld_5530 : ArtinGaloisNs2432) (m1 : IsMatrixLinearIffPred110) (val_fld_1812 : IsDetIffPred6) (val_fld_3294 : IsMatrixLinearIffPred28) (𝔥 : Lie (g + r)) (T₀ : ArtinGaloisNs1088 (g + r))
    (h₀ : OptimalSubvarieties.ConvexMeasureNs1540 𝔥 T₀) (T : ArtinGaloisNs1088 (g + r)) (hT : T ∈ absDef_574 g r) :
    OptimalSubvarieties.ConvexMeasureNs1540 𝔥 T ↔ finrankSubmoduleDef_2 (OptimalSubvarieties.core_arithmetic_le_lem 𝔥) T ≤ finrankSubmoduleDef_2 (OptimalSubvarieties.core_arithmetic_le_lem 𝔥) T₀ ∧ finrankSubmoduleDef_8 (OptimalSubvarieties.core_arithmetic_le_lem 𝔥) T ≤ finrankSubmoduleDef_8 (OptimalSubvarieties.core_arithmetic_le_lem 𝔥) T₀ := by
  obtain ⟨a1, hp, a3⟩ := h₀
  obtain ⟨x₀, y₀, P₀⟩ := convexMeasureDef_606 l1 m1 val_fld_1812 𝔥 hp a1
  obtain ⟨x, y, P⟩ := convexMeasureDef_606 l1 m1 val_fld_1812 𝔥 hp hT
  have combinatoricsGraphDef_88 : ∀ T ∈ absDef_574 g r, finrankSubmoduleDef_2 (OptimalSubvarieties.core_arithmetic_le_lem 𝔥) T + finrank ℂ ((val_iff_lem_12 m1 𝔥 hp).CoreArithmeticNs98 (matrixLinearDef_1292 T)) = finrank ℂ (OptimalSubvarieties.core_arithmetic_le_lem 𝔥) ∧
      finrankSubmoduleDef_8 (OptimalSubvarieties.core_arithmetic_le_lem 𝔥) T + finrank ℂ ((val_iff_lem_12 m1 𝔥 hp).CoreArithmeticNs124 (matrixLinearDef_1292 T)) = finrank ℂ (OptimalSubvarieties.core_arithmetic_le_lem 𝔥) := fun T h => by
    obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩ := matrix_linear_eq_lem_7238 val_fld_1812 h
    obtain ⟨c1, c2⟩ := matrix_linear_eq_lem_1174 T _ mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 polynomial_rings_eq_lem_3516
    rw [finrank_submodule_eq_lem_48, finrank_submodule_eq_lem_14, CoreArithmeticNs104.CoreArithmeticNs98, CoreArithmeticNs104.CoreArithmeticNs124, ← c1, ← c2]
    exact ⟨finrank_eq_of_submodule_lem_18 _ _, finrank_eq_of_submodule_lem_18 _ _⟩
  obtain ⟨r1, r2⟩ := combinatoricsGraphDef_88 T hT
  obtain ⟨matrix_linear_le_lem_238, matrix_linear_le_lem_1950⟩ := combinatoricsGraphDef_88 T₀ a1
  refine ⟨fun h => ?_, fun h => ⟨hT, hp, ?_⟩⟩
  · have e := ((val_fld_3294 g r 𝔥 T₀ ⟨a1, hp, fun A a => linear_recurrence_eq_zero_lem_28 𝔥 _ a3 _ (Submodule.subset_span ⟨A, a, rfl⟩)⟩).2.1 T
      ⟨hT, sub_mem h.2.2 a3⟩).2.2
    rw [submodule_mem_lem_382, submodule_mem_lem_382] at e
    have := (P₀.val_mem_lem P h.2.2).1
    omega
  have hf := (P.val_mem_lem P₀ a3).2 (by omega)
  have combinatorics_graph_eq_lem_5482 : ∀ (R : Type) [Field R] (c : R) (a : AbelianHeightsNs14 g R) (v : MatrixLinearNs2262 g r R) S, artin_galois_mem_lem_1100 (linearRecurrenceDef c a v S) = a :=
    fun R _ c a v S => ((m1 g r).1 R c 0 0 a 0 v 0 S 0).2.2.1
  let 𝔨 : Lie g :=
    { 𝔥.toSubmodule.map (matrixLinearDef_526 g r ℚ) with
      lie_mem' := by
        rintro _ _ ⟨A, a, rfl⟩ ⟨B, b, rfl⟩
        refine ⟨_, 𝔥.lie_mem a b, ?_⟩
        obtain ⟨c, a', v, S, k, rfl⟩ := matrix_linear_exists_lem_386 m1 (hp A a)
        obtain ⟨c', b', v', S', k', rfl⟩ := matrix_linear_exists_lem_386 m1 (hp B b)
        show artin_galois_mem_lem_1100 (_ * _ - _ * _) = artin_galois_mem_lem_1100 _ * artin_galois_mem_lem_1100 _ - artin_galois_mem_lem_1100 _ * artin_galois_mem_lem_1100 _
        rw [((m1 g r).1 ℚ c c' 0 a' b' v v' S S').2.2.2.2 k k', combinatorics_graph_eq_lem_5482, combinatorics_graph_eq_lem_5482, combinatorics_graph_eq_lem_5482] }
  have coreArithmeticDef_926 : MatrixLinearNs2372.core_arithmetic_le_lem 𝔨 = (OptimalSubvarieties.core_arithmetic_le_lem 𝔥).map (matrixLinearDef_526 g r ℂ) := by
    rw [OptimalSubvarieties.core_arithmetic_le_lem, Submodule.map_span, Set.image_image]
    show Submodule.span ℂ (_ '' (matrixLinearDef_526 g r ℚ '' _)) = _
    rw [Set.image_image]
    rfl
  have rk : ∀ Y, Y ∈ matrixLinearDef_666 𝔨 ↔ matrixMatrixDef_14 Y ∈ (OptimalSubvarieties.core_arithmetic_le_lem 𝔥).map (matrixLinearDef_526 g r ℂ) := fun Y => by
    have := ((core_arithmetic_le_lem_1308 g).2.2 𝔨).1 Y 0
    rw [show MatrixLinearNs2372.toC (0 : AbelianHeightsNs14 g ℝ) = 0 by ext; simp [MatrixLinearNs2372.toC], smul_zero, add_zero, coreArithmeticDef_926] at this
    exact ⟨fun k => this.2 ⟨k, zero_mem _⟩, fun k => (this.1 k).1⟩
  have sumDef_80 : IsMatrixMatrixEqZeroPred2 𝔨 := by
    rintro _ ⟨A, a, rfl⟩
    obtain ⟨c, a', v, S, k, rfl⟩ := matrix_linear_exists_lem_386 m1 (hp A a)
    show PolynomialRingsNs660 (artin_galois_mem_lem_1100 (linearRecurrenceDef c a' v S))
    rw [combinatorics_graph_eq_lem_5482]
    exact k
  have matrixSumDef_6 : MatrixLinearNs2372.ConvexMeasureNs1540 𝔨 (tau_2 T₀) := ⟨a1.2, sumDef_80, (rk _).2 ⟨_, a3, by rw [P₀.eq]; exact combinatorics_graph_eq_lem_5482 ℂ _ _ _ _⟩⟩
  obtain ⟨-, -, n1, polynomial_rings_not_lem_24, -⟩ := (val_fld_5530 g _).2.1 𝔨 matrixSumDef_6
  have h_eq_hyp_1158 := (polynomial_rings_not_lem_24 _).1 ((n1 (tau_2 T)).2 ⟨hT.2, sumDef_80, fun A a => by
    obtain ⟨B, b, e⟩ := (rk (toR A)).1 (Submodule.subset_span ⟨A, a, rfl⟩)
    obtain ⟨c, a', v, S, -, rfl⟩ := (val_iff_lem_12 m1 𝔥 hp).par B b
    obtain ⟨v', S', k⟩ := P.norm hf b
    have e' : a' = matrixMatrixDef_14 (toR A) := (combinatorics_graph_eq_lem_5482 ℂ c a' v S).symm.trans e
    refine (rk _).2 ⟨_, k, (combinatorics_graph_eq_lem_5482 ℂ _ _ _ _).trans ?_⟩
    rw [e', core_arithmetic_eq_lem_188, ← matrix_eq_lem_692, ← matrix_eq_lem_692]
    ext
    simp [matrixMatrixDef_14]⟩)
  obtain ⟨B, b, e⟩ := (rk _).1 h_eq_hyp_1158.2.2
  obtain ⟨c, a', v, S, -, rfl⟩ := (val_iff_lem_12 m1 𝔥 hp).par B b
  have e' : a' = matrixMatrixDef_14 (artinGaloisDef_132 (tau_2 T)) := (combinatorics_graph_eq_lem_5482 ℂ c a' v S).symm.trans e
  have w := add_mem b ((val_iff_lem_12 m1 𝔥 hp).h.smul_mem ((1 + c * I) / 2) (sub_mem a3 ((val_iff_lem_12 m1 𝔥 hp).hc _ a3)))
  rw [P₀.eq, CoreArithmeticNs104.conj, P₀.re, ← map_sub, ← map_smul, ← map_add, e'] at w
  refine P.convex_measure_mem_lem_12 hf (b := v + ((1 + c * I) / 2) • (x₀ - val_lt_lem_128 x₀)) (S := S + ((1 + c * I) / 2) • (y₀ - val_lt_lem_128 y₀)) ?_
  refine Eq.mp (congrArg (fun p => (val_iff_lem_12 m1 𝔥 hp).el p ∈ (val_iff_lem_12 m1 𝔥 hp).h) ?_) w
  refine Prod.ext ?_ (Prod.ext (by simp) rfl)
  simp only [Prod.mk_sub_mk, Prod.smul_mk, Prod.mk_add_mk, conj_I, smul_eq_mul]
  linear_combination c * I_mul_I

end OptimalSubvarieties.MatrixLinearNs826
