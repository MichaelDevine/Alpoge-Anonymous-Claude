module

public import Proofs.Measure.MeasureMatrixSubmoduleIff

@[expose] public section

open scoped BigOperators
noncomputable section
namespace aux_sym_4249
universe u

section act
variable {R : Type} [CommRing R] {W : Type u} [AddCommGroup W] [Module R W]
variable {ι κ μ ν : Type} [Fintype ι] [Fintype κ]

theorem eq_of_matrix_lem_220 (f : μ → ι) (t : Matrix μ ι R) (h₁ : ∀ k, t k (f k) = 1) (h₀ : ∀ k i, i ≠ f k → t k i = 0)
    (x : ι → W) : aux_sym_47 W t x = fun k => x (f k) := by
  ext k
  rw [aux_sym_9294, Finset.sum_eq_single (f k) (fun i _ hi => by rw [h₀ k i hi, zero_smul]) (by simp), h₁, one_smul]

end act

namespace AuxStruct26.Sub
variable {R : Type} [CommRing R] {M : AuxStruct26.{u} R} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

omit [Fintype ι] in
theorem aux_eq_lem_16641 {A B : M.Sub ι} (h : ∀ x, x ∈ A.1 ↔ x ∈ B.1) : A = B := Subtype.ext (Submodule.ext h)

theorem aux_iff_lem_969 {A B : M.Sub ι} : A ≤ B ↔ ∀ x, x ∈ A.1 → x ∈ B.1 := Iff.rfl

theorem aux_lem_554 (x : ι → M.W) : x ∈ (⊤ : M.Sub ι).1 := Submodule.mem_top

theorem aux_sym_334 {x : ι → M.W} : x ∈ (⊥ : M.Sub ι).1 ↔ x = 0 := Submodule.mem_bot R

theorem aux_iff_lem_49 {A B : M.Sub ι} {x : ι → M.W} : x ∈ (A ⊓ B).1 ↔ x ∈ A.1 ∧ x ∈ B.1 := Iff.rfl

theorem aux_iff_lem_4 {A B : M.Sub ι} {x : ι → M.W} : x ∈ (A ⊔ B).1 ↔ ∃ y ∈ A.1, ∃ z ∈ B.1, y + z = x :=
  Submodule.mem_sup

theorem iff_of_matrix_lem_2 {t : Matrix κ ι R} {A : M.Sub ι} {B : M.Sub κ} : A.map t ≤ B ↔ A ≤ B.aux_sym_254 t :=
  Submodule.map_le_iff_le_comap

theorem eq_of_matrix_lem_555 {c : R} (hc : IsUnit c) (t : Matrix κ ι R) (A : M.Sub ι) : A.map (c • t) = A.map t := by
  obtain ⟨c, rfl⟩ := hc
  refine aux_eq_lem_16641 fun y => ⟨fun ⟨x, hx, e⟩ => ⟨(c : R) • x, A.1.smul_mem _ hx, ?_⟩,
    fun ⟨x, hx, e⟩ => ⟨((c⁻¹ : Rˣ) : R) • x, A.1.smul_mem _ hx, ?_⟩⟩
  · rw [map_smul, ← aux_eq_lem_12521, e]
  · rw [aux_eq_lem_12521, map_smul, smul_smul, Units.mul_inv, one_smul, e]

theorem eq_of_matrix_lem_911 {c : R} (hc : IsUnit c) (t : Matrix κ ι R) (B : M.Sub κ) :
    B.aux_sym_254 (c • t) = B.aux_sym_254 t := by
  refine aux_eq_lem_16641 fun x => ?_
  rw [iff_of_matrix_lem, iff_of_matrix_lem, aux_eq_lem_12521]
  obtain ⟨c, rfl⟩ := hc
  exact Submodule.smul_mem_iff' _ c

omit [Fintype ι] in
theorem aux_eq_lem_13290 [IsEmpty ι] (A B : M.Sub ι) : A = B :=
  aux_eq_lem_16641 fun x => by rw [Subsingleton.elim x 0]; exact iff_of_true A.1.zero_mem B.1.zero_mem

end AuxStruct26.Sub

end aux_sym_4249
