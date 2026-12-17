import Mathlib
import Proofs.Convex.ConvexMvpolyPoly4
import Proofs.Matrix.MatrixDetComplex13
import Proofs.Matrix.MatrixTraceFinrank7
set_option autoImplicit false

namespace aux_sym_9078
open Matrix

attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {g : ℕ}

private lemma aux_eq_lem_4133 (A B : AuxNs196 g ℚ) : toR (A * B) = toR A * toR B :=
  Matrix.map_mul_ratCast A B

private lemma aux_eq_lem_7875 (A B : AuxNs196 g ℚ) : toR (A - B) = toR A - toR B :=
  Matrix.map_sub _ (fun a b => Rat.cast_sub a b) A B

private lemma aux_eq_lem_1742 (A B : AuxNs196 g ℚ) : toR (A + B) = toR A + toR B :=
  Matrix.map_add _ (fun a b => Rat.cast_add a b) A B

private lemma aux_eq_lem_495 (A : AuxNs196 g ℚ) : toR Aᵀ = (toR A)ᵀ :=
  Matrix.transpose_map

private lemma aux_eq_lem_7760 : toR (J (Fin g) ℚ) = J (Fin g) ℝ := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    simp [toR, Matrix.J, Matrix.one_apply, apply_ite (Rat.cast : ℚ → ℝ)]

private lemma aux_eq_lem_8585 (i j : Fin g ⊕ Fin g) :
    toR (single i j (1 : ℚ)) = single i j (1 : ℝ) := by
  ext a b
  simp [toR, Matrix.single_apply, apply_ite (Rat.cast : ℚ → ℝ)]

private lemma eq_zero_of_trace_lem_5 (M : AuxNs196 g ℝ) (h : ∀ C : AuxNs196 g ℚ, (toR C * M).trace = 0) :
    M = 0 := by
  ext i j
  have hij := h (single j i 1)
  rw [aux_eq_lem_8585, trace_single_mul, one_smul] at hij
  simpa using hij

private lemma eq_zero_of_trace_lem (M : AuxNs196 g ℚ) (h : ∀ C : AuxNs196 g ℚ, (C * M).trace = 0) :
    M = 0 := by
  ext i j
  have hij := h (single j i 1)
  rw [trace_single_mul, one_smul] at hij
  simpa using hij

private lemma trace_eq_lem_21 {R : Type} [CommRing R] (A B X : AuxNs196 g R) :
    ((A * B - B * A) * X).trace = (B * (X * A - A * X)).trace := by
  rw [Matrix.sub_mul, Matrix.mul_sub, trace_sub, trace_sub, Matrix.mul_assoc B A X]
  congr 1
  rw [← Matrix.mul_assoc, trace_mul_comm (B * X) A, Matrix.mul_assoc]

private lemma trace_lem_7 {R : Type} [CommRing R] (A B : AuxNs196 g R) :
    ((Bᵀ * (J (Fin g) R)ᵀ + B * J (Fin g) R) * A).trace =
      (B * (Aᵀ * J (Fin g) R + J (Fin g) R * A)).trace := by
  rw [Matrix.add_mul, Matrix.mul_add, trace_add, trace_add, Matrix.mul_assoc B (J (Fin g) R) A]
  congr 1
  rw [← trace_transpose, transpose_mul, transpose_mul, transpose_transpose, transpose_transpose,
    trace_mul_comm, Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc]

private lemma trace_iff_lem_3 (𝔩 : Lie g) (T : Set (AuxNs196 g ℚ))
    (hT : ∀ A, A ∈ 𝔩 ↔ ∀ B ∈ T, (B * A).trace = 0) (Y : AuxNs196 g ℝ) :
    Y ∈ aux_sym_4713 𝔩 ↔ ∀ B ∈ T, (toR B * Y).trace = 0 := by
  have h_step_10179 : (𝔩 : Set (AuxNs196 g ℚ)) = {A | ∀ B ∈ T, (B * A).trace = 0} := Set.ext hT
  show Y ∈ submoduleDef_92 (𝔩 : Set (AuxNs196 g ℚ)) ↔ _
  rw [h_step_10179]
  exact (aux_lem_17026 g).2.1 T Y

private lemma trace_iff_lem_4 (𝔩 : Lie g) :
    ∃ T : Set (AuxNs196 g ℚ), ∀ A, A ∈ 𝔩 ↔ ∀ B ∈ T, (B * A).trace = 0 := by
  obtain ⟨T, hT⟩ := ((aux_lem_17026 g).1 𝔩.toSubmodule).2
  exact ⟨T, fun A => by simpa using hT A⟩

private lemma i_inf_eq_lem_4 (𝒮 : Set (Lie g)) : aux_sym_4713 (sInf 𝒮) = ⨅ 𝔥 ∈ 𝒮, aux_sym_4713 𝔥 := by
  choose T hT using fun 𝔥 : Lie g => trace_iff_lem_4 𝔥
  have h : ∀ A, A ∈ sInf 𝒮 ↔ ∀ B ∈ ⋃ 𝔥 ∈ 𝒮, T 𝔥, (B * A).trace = 0 := by
    intro A
    rw [← SetLike.mem_coe, LieSubalgebra.coe_sInf]
    simp only [Set.mem_iInter, SetLike.mem_coe, Set.mem_iUnion, hT]
    exact ⟨fun h B ⟨𝔥, h_step_39911, hB⟩ => h 𝔥 h_step_39911 B hB, fun h 𝔥 h_step_39911 B hB => h B ⟨𝔥, h_step_39911, hB⟩⟩
  ext Y
  simp only [Submodule.mem_iInf, trace_iff_lem_3 _ _ h, trace_iff_lem_3 _ _ (hT _), Set.mem_iUnion]
  exact ⟨fun h 𝔥 h_step_39911 B hB => h B ⟨𝔥, h_step_39911, hB⟩, fun h B ⟨𝔥, h_step_39911, hB⟩ => h 𝔥 h_step_39911 B hB⟩

private def matrixDef_5 (g : ℕ) : Lie g where
  carrier := {A | aux_sym_2941 A}
  zero_mem' := by simp [aux_sym_2941]
  add_mem' := by
    intro A B hA hB
    simp only [Set.mem_ofPred_eq, aux_sym_2941] at *
    rw [transpose_add, Matrix.add_mul, Matrix.mul_add, add_add_add_comm, hA, hB, add_zero]
  smul_mem' := by
    intro c A hA
    simp only [Set.mem_ofPred_eq, aux_sym_2941] at *
    rw [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, ← smul_add, hA, smul_zero]
  lie_mem' := by
    intro A B hA hB
    simp only [Set.mem_ofPred_eq, aux_sym_2941, Ring.lie_def] at *
    have hA' : Aᵀ * J (Fin g) ℚ = -(J (Fin g) ℚ * A) := eq_neg_of_add_eq_zero_left hA
    have hB' : Bᵀ * J (Fin g) ℚ = -(J (Fin g) ℚ * B) := eq_neg_of_add_eq_zero_left hB
    have h1 : Bᵀ * (Aᵀ * J (Fin g) ℚ) = J (Fin g) ℚ * B * A := by
      rw [hA', Matrix.mul_neg, ← Matrix.mul_assoc, hB', Matrix.neg_mul, neg_neg]
    have h2 : Aᵀ * (Bᵀ * J (Fin g) ℚ) = J (Fin g) ℚ * A * B := by
      rw [hB', Matrix.mul_neg, ← Matrix.mul_assoc, hA', Matrix.neg_mul, neg_neg]
    rw [transpose_sub, transpose_mul, transpose_mul, Matrix.sub_mul, Matrix.mul_assoc,
      Matrix.mul_assoc, h1, h2, Matrix.mul_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
    abel

private lemma aux_iff_lem_2091 (A : AuxNs196 g ℚ) : A ∈ matrixDef_5 g ↔ aux_sym_2941 A := Iff.rfl

private lemma trace_iff_lem_2 (A : AuxNs196 g ℚ) : A ∈ matrixDef_5 g ↔
    ∀ C ∈ Set.range fun B : AuxNs196 g ℚ => Bᵀ * (J (Fin g) ℚ)ᵀ + B * J (Fin g) ℚ, (C * A).trace = 0 := by
  rw [aux_iff_lem_2091, aux_sym_2941, Set.forall_mem_range]
  simp only [trace_lem_7]
  exact ⟨fun h B => by rw [h, Matrix.mul_zero, trace_zero], eq_zero_of_trace_lem _⟩

private lemma aux_iff_lem_1082 (Y : AuxNs196 g ℝ) : Y ∈ aux_sym_4713 (matrixDef_5 g) ↔ aux_sym_2941 Y := by
  rw [trace_iff_lem_3 _ _ trace_iff_lem_2, Set.forall_mem_range, aux_sym_2941]
  simp only [aux_eq_lem_1742, aux_eq_lem_4133, aux_eq_lem_495, aux_eq_lem_7760, trace_lem_7]
  exact ⟨eq_zero_of_trace_lem_5 _, fun h B => by rw [h, Matrix.mul_zero, trace_zero]⟩

private lemma aux_iff_lem_1110 (𝔩 : Lie g) (Y : AuxNs196 g ℝ) :
    Y ∈ aux_sym_4713 𝔩.normalizer ↔ ∀ A ∈ 𝔩, Y * toR A - toR A * Y ∈ aux_sym_4713 𝔩 := by
  obtain ⟨T, hT⟩ := trace_iff_lem_4 𝔩
  have hN : ∀ X, X ∈ 𝔩.normalizer ↔
      ∀ C ∈ {C | ∃ A ∈ 𝔩, ∃ B ∈ T, C = A * B - B * A}, (C * X).trace = 0 := by
    intro X
    rw [LieSubalgebra.mem_normalizer_iff]
    simp only [Ring.lie_def, hT, Set.mem_ofPred_eq]
    constructor
    · rintro h C ⟨A, hA, B, hB, rfl⟩
      rw [trace_eq_lem_21]
      exact h A hA B hB
    · intro h A hA B hB
      rw [← trace_eq_lem_21]
      exact h _ ⟨A, hA, B, hB, rfl⟩
  rw [trace_iff_lem_3 _ _ hN]
  simp only [trace_iff_lem_3 _ _ hT, Set.mem_ofPred_eq]
  constructor
  · intro h A hA B hB
    rw [← trace_eq_lem_21, ← aux_eq_lem_4133, ← aux_eq_lem_4133, ← aux_eq_lem_7875]
    exact h _ ⟨A, hA, B, hB, rfl⟩
  · rintro h C ⟨A, hA, B, hB, rfl⟩
    rw [aux_eq_lem_7875, aux_eq_lem_4133, aux_eq_lem_4133, trace_eq_lem_21]
    exact h A hA B hB

private lemma aux_iff_lem_245 (T : Set (AuxNs196 g ℚ)) : ∃ 𝔷 : Lie g,
    (∀ A, A ∈ 𝔷 ↔ ∀ B ∈ T, A * B = B * A) ∧
      ∀ Y, Y ∈ aux_sym_4713 𝔷 ↔ ∀ B ∈ T, Y * toR B = toR B * Y := by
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
  have aux_sym_6778 : ∀ A, A ∈ 𝔷 ↔
      ∀ D ∈ {D | ∃ B ∈ T, ∃ C : AuxNs196 g ℚ, D = B * C - C * B}, (D * A).trace = 0 := by
    intro A
    rw [hmem]
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro h D ⟨B, hB, C, rfl⟩
      rw [trace_eq_lem_21, h B hB, sub_self, Matrix.mul_zero, trace_zero]
    · intro h B hB
      rw [← sub_eq_zero]
      exact eq_zero_of_trace_lem _ fun C => by
        rw [← trace_eq_lem_21]
        exact h _ ⟨B, hB, C, rfl⟩
  refine ⟨𝔷, hmem, fun Y => ?_⟩
  rw [trace_iff_lem_3 _ _ aux_sym_6778]
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro h B hB
    rw [← sub_eq_zero]
    exact eq_zero_of_trace_lem_5 _ fun C => by
      rw [← trace_eq_lem_21, ← aux_eq_lem_4133, ← aux_eq_lem_4133, ← aux_eq_lem_7875]
      exact h _ ⟨B, hB, C, rfl⟩
  · rintro h D ⟨B, hB, C, rfl⟩
    rw [aux_eq_lem_7875, aux_eq_lem_4133, aux_eq_lem_4133, trace_eq_lem_21, h B hB, sub_self, Matrix.mul_zero, trace_zero]

theorem aux_lem_29848 : aux_sym_1764 := by
  intro g
  refine ⟨i_inf_eq_lem_4, ⟨matrixDef_5 g, aux_iff_lem_2091, aux_iff_lem_1082⟩,
    aux_iff_lem_1110, aux_iff_lem_245, fun τ hτ => ?_⟩
  have hcx : ∀ 𝔥 ∈ {𝔥 : Lie g | aux_sym_822 τ ∈ aux_sym_4713 𝔥}, aux_sym_822 τ ∈ aux_sym_4713 𝔥 := fun 𝔥 h => h
  have hmt : aux_sym_822 τ ∈ aux_sym_4713 (aux_decl_364 τ) := by
    show aux_sym_822 τ ∈ aux_sym_4713 (sInf {𝔥 : Lie g | aux_sym_822 τ ∈ aux_sym_4713 𝔥})
    rw [i_inf_eq_lem_4]
    simpa only [Submodule.mem_iInf] using hcx
  have aux_sym_2720 : aux_sym_822 τ ∈ aux_sym_4713 (matrixDef_5 g) :=
    (aux_iff_lem_1082 _).2 ((aux_lem_18853 g).1 τ hτ).2.1
  refine ⟨⟨hτ, fun A hA => (aux_iff_lem_2091 A).1
    ((sInf_le (show matrixDef_5 g ∈ {𝔥 : Lie g | aux_sym_822 τ ∈ aux_sym_4713 𝔥} from aux_sym_2720) : aux_decl_364 τ ≤ _) hA), hmt⟩, fun 𝔥 h => sInf_le h⟩

end aux_sym_9078
