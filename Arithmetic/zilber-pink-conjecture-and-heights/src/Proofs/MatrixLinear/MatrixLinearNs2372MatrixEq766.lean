import Mathlib
import Proofs.MatrixLinear.MatrixLinearNs2372ToC
import Proofs.MatrixLinear.MatrixLinearNs2372TensorLiouville4
import Proofs.MatrixLinear.MatrixLinearNs2372WittSubspace798
set_option autoImplicit false

namespace MatrixLinearNs2372
open Matrix

attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {g : ℕ}

private lemma matrix_eq_lem_766 (A B : AbelianHeightsNs14 g ℚ) : toR (A * B) = toR A * toR B :=
  Matrix.map_mul_ratCast A B

private lemma matrix_eq_lem_1460 (A B : AbelianHeightsNs14 g ℚ) : toR (A - B) = toR A - toR B :=
  Matrix.map_sub _ (fun a b => Rat.cast_sub a b) A B

private lemma matrix_linear_eq_lem_1430 (A B : AbelianHeightsNs14 g ℚ) : toR (A + B) = toR A + toR B :=
  Matrix.map_add _ (fun a b => Rat.cast_add a b) A B

private lemma matrix_eq_lem_106 (A : AbelianHeightsNs14 g ℚ) : toR Aᵀ = (toR A)ᵀ :=
  Matrix.transpose_map

private lemma matrix_abs_lt_lem_42 : toR (J (Fin g) ℚ) = J (Fin g) ℝ := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    simp [toR, Matrix.J, Matrix.one_apply, apply_ite (Rat.cast : ℚ → ℝ)]

private lemma matrix_linear_eq_lem_7366 (i j : Fin g ⊕ Fin g) :
    toR (single i j (1 : ℚ)) = single i j (1 : ℝ) := by
  ext a b
  simp [toR, Matrix.single_apply, apply_ite (Rat.cast : ℚ → ℝ)]

private lemma matrix_linear_eq_zero_lem_1468 (M : AbelianHeightsNs14 g ℝ) (h : ∀ C : AbelianHeightsNs14 g ℚ, (toR C * M).trace = 0) :
    M = 0 := by
  ext i j
  have hij := h (single j i 1)
  rw [matrix_linear_eq_lem_7366, trace_single_mul, one_smul] at hij
  simpa using hij

private lemma matrix_linear_eq_zero_lem_598 (M : AbelianHeightsNs14 g ℚ) (h : ∀ C : AbelianHeightsNs14 g ℚ, (C * M).trace = 0) :
    M = 0 := by
  ext i j
  have hij := h (single j i 1)
  rw [trace_single_mul, one_smul] at hij
  simpa using hij

private lemma matrix_linear_eq_lem_4042 {R : Type} [CommRing R] (A B X : AbelianHeightsNs14 g R) :
    ((A * B - B * A) * X).trace = (B * (X * A - A * X)).trace := by
  rw [Matrix.sub_mul, Matrix.mul_sub, trace_sub, trace_sub, Matrix.mul_assoc B A X]
  congr 1
  rw [← Matrix.mul_assoc, trace_mul_comm (B * X) A, Matrix.mul_assoc]

private lemma matrix_linear_eq_lem_10174 {R : Type} [CommRing R] (A B : AbelianHeightsNs14 g R) :
    ((Bᵀ * (J (Fin g) R)ᵀ + B * J (Fin g) R) * A).trace =
      (B * (Aᵀ * J (Fin g) R + J (Fin g) R * A)).trace := by
  rw [Matrix.add_mul, Matrix.mul_add, trace_add, trace_add, Matrix.mul_assoc B (J (Fin g) R) A]
  congr 1
  rw [← trace_transpose, transpose_mul, transpose_mul, transpose_transpose, transpose_transpose,
    trace_mul_comm, Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc]

private lemma matrix_linear_iff_lem_808 (𝔩 : Lie g) (T : Set (AbelianHeightsNs14 g ℚ))
    (hT : ∀ A, A ∈ 𝔩 ↔ ∀ B ∈ T, (B * A).trace = 0) (Y : AbelianHeightsNs14 g ℝ) :
    Y ∈ matrixLinearDef_666 𝔩 ↔ ∀ B ∈ T, (toR B * Y).trace = 0 := by
  have h_closed_hyp_32 : (𝔩 : Set (AbelianHeightsNs14 g ℚ)) = {A | ∀ B ∈ T, (B * A).trace = 0} := Set.ext hT
  show Y ∈ submoduleDef_216 (𝔩 : Set (AbelianHeightsNs14 g ℚ)) ↔ _
  rw [h_closed_hyp_32]
  exact (artin_galois_eq_lem_5302 g).2.1 T Y

private lemma matrix_linear_iff_lem_1162 (𝔩 : Lie g) :
    ∃ T : Set (AbelianHeightsNs14 g ℚ), ∀ A, A ∈ 𝔩 ↔ ∀ B ∈ T, (B * A).trace = 0 := by
  obtain ⟨T, hT⟩ := ((artin_galois_eq_lem_5302 g).1 𝔩.toSubmodule).2
  exact ⟨T, fun A => by simpa using hT A⟩

private lemma matrix_linear_iff_lem_190 (𝒮 : Set (Lie g)) : matrixLinearDef_666 (sInf 𝒮) = ⨅ 𝔥 ∈ 𝒮, matrixLinearDef_666 𝔥 := by
  choose T hT using fun 𝔥 : Lie g => matrix_linear_iff_lem_1162 𝔥
  have h : ∀ A, A ∈ sInf 𝒮 ↔ ∀ B ∈ ⋃ 𝔥 ∈ 𝒮, T 𝔥, (B * A).trace = 0 := by
    intro A
    rw [← SetLike.mem_coe, LieSubalgebra.coe_sInf]
    simp only [Set.mem_iInter, SetLike.mem_coe, Set.mem_iUnion, hT]
    exact ⟨fun h B ⟨𝔥, h_iff_hyp_74, hB⟩ => h 𝔥 h_iff_hyp_74 B hB, fun h 𝔥 h_iff_hyp_74 B hB => h B ⟨𝔥, h_iff_hyp_74, hB⟩⟩
  ext Y
  simp only [Submodule.mem_iInf, matrix_linear_iff_lem_808 _ _ h, matrix_linear_iff_lem_808 _ _ (hT _), Set.mem_iUnion]
  exact ⟨fun h 𝔥 h_iff_hyp_74 B hB => h B ⟨𝔥, h_iff_hyp_74, hB⟩, fun h B ⟨𝔥, h_iff_hyp_74, hB⟩ => h 𝔥 h_iff_hyp_74 B hB⟩

private def matrixLinearDef_68 (g : ℕ) : Lie g where
  carrier := {A | PolynomialRingsNs660 A}
  zero_mem' := by simp [PolynomialRingsNs660]
  add_mem' := by
    intro A B hA hB
    simp only [Set.mem_ofPred_eq, PolynomialRingsNs660] at *
    rw [transpose_add, Matrix.add_mul, Matrix.mul_add, add_add_add_comm, hA, hB, add_zero]
  smul_mem' := by
    intro c A hA
    simp only [Set.mem_ofPred_eq, PolynomialRingsNs660] at *
    rw [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, ← smul_add, hA, smul_zero]
  lie_mem' := by
    intro A B hA hB
    simp only [Set.mem_ofPred_eq, PolynomialRingsNs660, Ring.lie_def] at *
    have hA' : Aᵀ * J (Fin g) ℚ = -(J (Fin g) ℚ * A) := eq_neg_of_add_eq_zero_left hA
    have hB' : Bᵀ * J (Fin g) ℚ = -(J (Fin g) ℚ * B) := eq_neg_of_add_eq_zero_left hB
    have h1 : Bᵀ * (Aᵀ * J (Fin g) ℚ) = J (Fin g) ℚ * B * A := by
      rw [hA', Matrix.mul_neg, ← Matrix.mul_assoc, hB', Matrix.neg_mul, neg_neg]
    have h2 : Aᵀ * (Bᵀ * J (Fin g) ℚ) = J (Fin g) ℚ * A * B := by
      rw [hB', Matrix.mul_neg, ← Matrix.mul_assoc, hA', Matrix.neg_mul, neg_neg]
    rw [transpose_sub, transpose_mul, transpose_mul, Matrix.sub_mul, Matrix.mul_assoc,
      Matrix.mul_assoc, h1, h2, Matrix.mul_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
    abel

private lemma matrix_linear_iff_lem_1264 (A : AbelianHeightsNs14 g ℚ) : A ∈ matrixLinearDef_68 g ↔ PolynomialRingsNs660 A := Iff.rfl

private lemma matrix_linear_eq_zero_lem_830 (A : AbelianHeightsNs14 g ℚ) : A ∈ matrixLinearDef_68 g ↔
    ∀ C ∈ Set.range fun B : AbelianHeightsNs14 g ℚ => Bᵀ * (J (Fin g) ℚ)ᵀ + B * J (Fin g) ℚ, (C * A).trace = 0 := by
  rw [matrix_linear_iff_lem_1264, PolynomialRingsNs660, Set.forall_mem_range]
  simp only [matrix_linear_eq_lem_10174]
  exact ⟨fun h B => by rw [h, Matrix.mul_zero, trace_zero], matrix_linear_eq_zero_lem_598 _⟩

private lemma matrix_iff_lem_84 (Y : AbelianHeightsNs14 g ℝ) : Y ∈ matrixLinearDef_666 (matrixLinearDef_68 g) ↔ PolynomialRingsNs660 Y := by
  rw [matrix_linear_iff_lem_808 _ _ matrix_linear_eq_zero_lem_830, Set.forall_mem_range, PolynomialRingsNs660]
  simp only [matrix_linear_eq_lem_1430, matrix_eq_lem_766, matrix_eq_lem_106, matrix_abs_lt_lem_42, matrix_linear_eq_lem_10174]
  exact ⟨matrix_linear_eq_zero_lem_1468 _, fun h B => by rw [h, Matrix.mul_zero, trace_zero]⟩

private lemma matrix_linear_iff_lem_666 (𝔩 : Lie g) (Y : AbelianHeightsNs14 g ℝ) :
    Y ∈ matrixLinearDef_666 𝔩.normalizer ↔ ∀ A ∈ 𝔩, Y * toR A - toR A * Y ∈ matrixLinearDef_666 𝔩 := by
  obtain ⟨T, hT⟩ := matrix_linear_iff_lem_1162 𝔩
  have hN : ∀ X, X ∈ 𝔩.normalizer ↔
      ∀ C ∈ {C | ∃ A ∈ 𝔩, ∃ B ∈ T, C = A * B - B * A}, (C * X).trace = 0 := by
    intro X
    rw [LieSubalgebra.mem_normalizer_iff]
    simp only [Ring.lie_def, hT, Set.mem_ofPred_eq]
    constructor
    · rintro h C ⟨A, hA, B, hB, rfl⟩
      rw [matrix_linear_eq_lem_4042]
      exact h A hA B hB
    · intro h A hA B hB
      rw [← matrix_linear_eq_lem_4042]
      exact h _ ⟨A, hA, B, hB, rfl⟩
  rw [matrix_linear_iff_lem_808 _ _ hN]
  simp only [matrix_linear_iff_lem_808 _ _ hT, Set.mem_ofPred_eq]
  constructor
  · intro h A hA B hB
    rw [← matrix_linear_eq_lem_4042, ← matrix_eq_lem_766, ← matrix_eq_lem_766, ← matrix_eq_lem_1460]
    exact h _ ⟨A, hA, B, hB, rfl⟩
  · rintro h C ⟨A, hA, B, hB, rfl⟩
    rw [matrix_eq_lem_1460, matrix_eq_lem_766, matrix_eq_lem_766, matrix_linear_eq_lem_4042]
    exact h A hA B hB

private lemma matrix_linear_iff_lem_142 (T : Set (AbelianHeightsNs14 g ℚ)) : ∃ 𝔷 : Lie g,
    (∀ A, A ∈ 𝔷 ↔ ∀ B ∈ T, A * B = B * A) ∧
      ∀ Y, Y ∈ matrixLinearDef_666 𝔷 ↔ ∀ B ∈ T, Y * toR B = toR B * Y := by
  let 𝔷 : Lie g :=
    { carrier := {A | ∀ B ∈ T, A * B = B * A}
      zero_mem' := by simp
      add_mem' := by
        intro A A' hA hA' B hB
        rw [Matrix.add_mul, Matrix.mul_add, hA B hB, hA' B hB]
      smul_mem' := by
        intro c A hA B hB
        rw [Matrix.smul_mul, Matrix.mul_smul, hA B hB]
      lie_mem' := by
        intro A A' hA hA' B hB
        simp only [Ring.lie_def]
        rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc, hA' B hB, ← Matrix.mul_assoc, hA B hB,
          Matrix.mul_assoc A' A B, hA B hB, ← Matrix.mul_assoc, hA' B hB, Matrix.mul_assoc,
          Matrix.mul_assoc] }
  have hmem : ∀ A, A ∈ 𝔷 ↔ ∀ B ∈ T, A * B = B * A := fun A => Iff.rfl
  have matrix_linear_mem_lem_1702 : ∀ A, A ∈ 𝔷 ↔
      ∀ D ∈ {D | ∃ B ∈ T, ∃ C : AbelianHeightsNs14 g ℚ, D = B * C - C * B}, (D * A).trace = 0 := by
    intro A
    rw [hmem]
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro h D ⟨B, hB, C, rfl⟩
      rw [matrix_linear_eq_lem_4042, h B hB, sub_self, Matrix.mul_zero, trace_zero]
    · intro h B hB
      rw [← sub_eq_zero]
      exact matrix_linear_eq_zero_lem_598 _ fun C => by
        rw [← matrix_linear_eq_lem_4042]
        exact h _ ⟨B, hB, C, rfl⟩
  refine ⟨𝔷, hmem, fun Y => ?_⟩
  rw [matrix_linear_iff_lem_808 _ _ matrix_linear_mem_lem_1702]
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro h B hB
    rw [← sub_eq_zero]
    exact matrix_linear_eq_zero_lem_1468 _ fun C => by
      rw [← matrix_linear_eq_lem_4042, ← matrix_eq_lem_766, ← matrix_eq_lem_766, ← matrix_eq_lem_1460]
      exact h _ ⟨B, hB, C, rfl⟩
  · rintro h D ⟨B, hB, C, rfl⟩
    rw [matrix_eq_lem_1460, matrix_eq_lem_766, matrix_eq_lem_766, matrix_linear_eq_lem_4042, h B hB, sub_self, Matrix.mul_zero, trace_zero]

theorem abs_mem_lem_390 : ConvexMeasureNs386 := by
  intro g
  refine ⟨matrix_linear_iff_lem_190, ⟨matrixLinearDef_68 g, matrix_linear_iff_lem_1264, matrix_iff_lem_84⟩,
    matrix_linear_iff_lem_666, matrix_linear_iff_lem_142, fun τ hτ => ?_⟩
  have hcx : ∀ 𝔥 ∈ {𝔥 : Lie g | artinGaloisDef_132 τ ∈ matrixLinearDef_666 𝔥}, artinGaloisDef_132 τ ∈ matrixLinearDef_666 𝔥 := fun 𝔥 h => h
  have hmt : artinGaloisDef_132 τ ∈ matrixLinearDef_666 (submoduleDef_14 τ) := by
    show artinGaloisDef_132 τ ∈ matrixLinearDef_666 (sInf {𝔥 : Lie g | artinGaloisDef_132 τ ∈ matrixLinearDef_666 𝔥})
    rw [matrix_linear_iff_lem_190]
    simpa only [Submodule.mem_iInf] using hcx
  have mvpoly_poly_submodule_exists_lem_6 : artinGaloisDef_132 τ ∈ matrixLinearDef_666 (matrixLinearDef_68 g) :=
    (matrix_iff_lem_84 _).2 ((matrix_linear_eq_lem_7998 g).1 τ hτ).2.1
  refine ⟨⟨hτ, fun A hA => (matrix_linear_iff_lem_1264 A).1
    ((sInf_le (show matrixLinearDef_68 g ∈ {𝔥 : Lie g | artinGaloisDef_132 τ ∈ matrixLinearDef_666 𝔥} from mvpoly_poly_submodule_exists_lem_6) : submoduleDef_14 τ ≤ _) hA), hmt⟩, fun 𝔥 h => sInf_le h⟩

end MatrixLinearNs2372
