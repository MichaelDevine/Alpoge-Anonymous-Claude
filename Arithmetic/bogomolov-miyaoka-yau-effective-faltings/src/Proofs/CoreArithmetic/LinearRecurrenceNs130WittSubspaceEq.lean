import Proofs.CoreArithmetic.LinearRecurrenceNs130EchelonDerivEq10

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace Arithmetic2.MilnorWood.LinearRecurrenceNs130
open Genus

variable {A B : Subalgebra ℂ ℂ⸨X⸩} {γ k : ℕ}

theorem SchemesCurvesNs520.witt_subspace_eq_of_mvpoly_poly_lem_350 (convexMeasureDef_662 : IsSubmoduleCoeffIffPred2) (hA : CoreArithmeticEchelonNs A γ) (hB : SchemesCurvesNs520 A B) :
    A ≤ B ∧ IsIntegrallyClosed B ∧ ∃ γ', CoreArithmeticEchelonNs B γ' := by
  obtain ⟨B', γ', h₁, h₂, h₃, h₄, -⟩ := (convexMeasureDef_662.2 A γ hA).2.2.2
  obtain rfl : B' = B := SetLike.ext fun y => (h₁ y).trans (hB y).symm
  exact ⟨h₂, h₄, γ', h₃⟩

theorem CoreArithmeticNs412.nat_deg_mem_lem_6 (dl : CoreArithmeticNs412) {γ' : ℕ} (hA : CoreArithmeticEchelonNs A γ) (hB : CoreArithmeticEchelonNs B γ') (i : A ≤ B)
    (hk : 0 < k)
    {φ f : A} (hφ : CoreArithmeticEchelonNs2 k φ.1) (hf : CoreArithmeticEchelonNs2 (k + 1) f.1) {D : ℂ[X]} (hD : D.Monic) (hd : CoreArithmeticNs946 k φ D) :
    ∃ D' η : ℂ[X], D'.Monic ∧ CoreArithmeticNs946 k (Subalgebra.inclusion i φ) D' ∧ η.Monic ∧ D = D' * η ^ 2 ∧
      γ' + η.natDegree = γ ∧ ∀ y ∈ B, aeval φ.1 η * y ∈ A := by
  obtain ⟨D', ⟨h₁, h₂⟩, -⟩ := (dl B γ' k (Subalgebra.inclusion i φ) (Subalgebra.inclusion i f) hB hk hφ hf).1
  obtain ⟨η, h⟩ := (dl A γ k φ f hA hk hφ hf).2.2.2 B γ' i D D' hB hD h₁ hd h₂
  exact ⟨D', η, h₁, h₂, h⟩

theorem core_arithmetic_finite_lem_10 (convexMeasureDef_662 : IsSubmoduleCoeffIffPred2) (fl : IsSeparableNatDegEventuallyPred) (dl : CoreArithmeticNs412) (hA : CoreArithmeticEchelonNs A γ) (hB : SchemesCurvesNs520 A B) :
    (IsAbsEqZeroPred18 A B).Finite := by
  obtain ⟨i, -, γ', hB'⟩ := hB.witt_subspace_eq_of_mvpoly_poly_lem_350 convexMeasureDef_662 hA
  obtain ⟨φ, hφA, hφ⟩ := (convexMeasureDef_662.2 A γ hA).1 (2 * γ + 1) (by omega)
  obtain ⟨f, hfA, hf⟩ := (convexMeasureDef_662.2 A γ hA).1 (2 * γ + 1 + 1) (by omega)
  have hk : 0 < 2 * γ + 1 := by omega
  obtain ⟨D, ⟨hD, hd⟩, -⟩ := (dl A γ _ ⟨φ, hφA⟩ ⟨f, hfA⟩ hA hk hφ hf).1
  obtain ⟨-, η, -, -, hη, -, -, h⟩ := dl.nat_deg_mem_lem_6 hA hB' i hk (φ := ⟨φ, hφA⟩) (f := ⟨f, hfA⟩) hφ hf hD hd
  refine ((η.finite_setOfPred_isRoot hη.ne_zero).biUnion fun T _ =>
    (fl A γ _ ⟨φ, hφA⟩ ⟨f, hfA⟩ hA hk hφ hf).2.2.1 T).subset fun x hx => ?_
  refine mem_biUnion (x := x ⟨φ, hφA⟩) ?_ rfl
  have h0 := hx (aeval (⟨φ, hφA⟩ : A) η) fun z hz => by rw [mvpoly_poly_exists_lem_72]; exact h z hz
  rwa [core_arithmetic_eq_lem_20908] at h0

end Arithmetic2.MilnorWood.LinearRecurrenceNs130
