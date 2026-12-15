module

public import Proofs.MatrixLinear.PlacedTensorLiouvilleExtPart2

@[expose] public section

open scoped BigOperators
noncomputable section
namespace PlacedTensorLiouville
universe u

section act
variable {R : Type} [CommRing R] {W : Type u} [AddCommGroup W] [Module R W]
variable {ι κ μ ν : Type} [Fintype ι] [Fintype κ]

theorem matrix_linear_eq_of_matrix_lem_370 (f : μ → ι) (t : Matrix μ ι R) (h₁ : ∀ k, t k (f k) = 1)
    (h₀ : ∀ k i, i ≠ f k → t k i = 0)
    (x : ι → W) : arithmeticAction W t x = fun k => x (f k) := by
  funext k
  rw [matrix_sum_iff_lem_12, Finset.sum_eq_single (f k) (fun i _ hi => by rw [h₀ k i hi, zero_smul])
    (fun h => absurd (Finset.mem_univ _) h), h₁, one_smul]

end act

namespace CoreArithmeticNs170.Sub
variable {R : Type} [CommRing R] {M : CoreArithmeticNs170.{u} R} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

omit [Fintype ι] in
theorem submodule_iff_lem_212 {A B : M.Sub ι} (h : ∀ x, x ∈ A.1 ↔ x ∈ B.1) : A = B := Sub.ext h

theorem matrix_linear_iff_lem_580 {A B : M.Sub ι} : A ≤ B ↔ ∀ x, x ∈ A.1 → x ∈ B.1 := Iff.rfl

theorem submodule_iff_lem_4 (x : ι → M.W) : x ∈ (⊤ : M.Sub ι).1 := by
  rw [Sub.matrix_linear_eq_lem_212]; exact Submodule.mem_top

theorem submodule_iff_lem_2 {x : ι → M.W} : x ∈ (⊥ : M.Sub ι).1 ↔ x = 0 := by
  rw [Sub.matrix_eq_lem_10, Submodule.mem_bot]

theorem matrix_linear_iff_lem_16 {A B : M.Sub ι} {x : ι → M.W} : x ∈ (A ⊓ B).1 ↔ x ∈ A.1 ∧ x ∈ B.1 := Iff.rfl

theorem submodule_matrix_iff_lem {A B : M.Sub ι} {x : ι → M.W} :
    x ∈ (A ⊔ B).1 ↔ ∃ y ∈ A.1, ∃ z ∈ B.1, y + z = x := by
  rw [Sub.matrix_linear_eq_lem_200, Submodule.mem_sup]

theorem submodule_matrix_iff_lem_4 {t : Matrix κ ι R} {A : M.Sub ι} {B : M.Sub κ} :
    A.map t ≤ B ↔ A ≤ B.tensorLiouvilleDef_10 t :=
  Sub.matrix_iff_lem_18

theorem matrix_linear_eq_of_matrix_lem_842 {c : R} (hc : IsUnit c) (t : Matrix κ ι R) (A : M.Sub ι) :
    A.map (c • t) = A.map t := by
  obtain ⟨u, rfl⟩ := hc
  ext y
  rw [Sub.polynomial_rings_iff_lem_6, Sub.polynomial_rings_iff_lem_6]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨(u : R) • x, A.1.smul_mem _ hx, by rw [convex_measure_eq_lem_5700, map_smul]⟩
  · rintro ⟨x, hx, rfl⟩
    refine ⟨((u⁻¹ : Rˣ) : R) • x, A.1.smul_mem _ hx, ?_⟩
    rw [convex_measure_eq_lem_5700, map_smul, smul_smul, Units.mul_inv, one_smul]

theorem matrix_linear_eq_of_matrix_lem_1384 {c : R} (hc : IsUnit c) (t : Matrix κ ι R) (B : M.Sub κ) :
    B.tensorLiouvilleDef_10 (c • t) = B.tensorLiouvilleDef_10 t := by
  obtain ⟨u, rfl⟩ := hc
  ext x
  rw [Sub.matrix_linear_iff_of_matrix_lem, Sub.matrix_linear_iff_of_matrix_lem, convex_measure_eq_lem_5700]
  refine ⟨fun h => ?_, fun h => B.1.smul_mem _ h⟩
  have := B.1.smul_mem ((u⁻¹ : Rˣ) : R) h
  rwa [smul_smul, Units.inv_mul, one_smul] at this

omit [Fintype ι] in
theorem matrix_linear_eq_lem_11300 [IsEmpty ι] (A B : M.Sub ι) : A = B :=
  Sub.ext fun x => by rw [Subsingleton.elim x 0]; exact iff_of_true A.1.zero_mem B.1.zero_mem

end CoreArithmeticNs170.Sub

end PlacedTensorLiouville
