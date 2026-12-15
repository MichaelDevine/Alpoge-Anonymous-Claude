module
public import Proofs.PolynomialRings.AbelianHeightsMatrixExistsPred48
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.IsAlgClosed.Classification
import Mathlib.FieldTheory.Minpoly.IsConjRoot
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open MvPolynomial

private theorem polynomial_rings_eq_of_mvpoly_poly_lem_732 {F : Type*} [Field F] [Algebra F ℂ] {ι : Type*}
    {v : ι → ℂ} (core_arithmetic_eq_lem_15176 : IsTranscendenceBasis F v)
    (τ : MvPolynomial ι F ≃+* MvPolynomial ι F) :
    ∃ φ : ℂ ≃+* ℂ, ∀ p, φ (aeval v p) = aeval v (τ p) := by
  let S := Algebra.adjoin F (Set.range v)
  have : IsAlgClosure S ℂ := IsAlgClosed.isAlgClosure_of_transcendence_basis v core_arithmetic_eq_lem_15176
  let e : S ≃+* S :=
    core_arithmetic_eq_lem_15176.1.aevalEquiv.symm.toRingEquiv.trans (τ.trans core_arithmetic_eq_lem_15176.1.aevalEquiv.toRingEquiv)
  refine ⟨IsAlgClosure.equivOfEquiv ℂ ℂ e, fun p => ?_⟩
  rw [← core_arithmetic_eq_lem_15176.1.algebraMap_aevalEquiv, IsAlgClosure.equivOfEquiv_algebraMap,
    ← core_arithmetic_eq_lem_15176.1.algebraMap_aevalEquiv]
  simp [e]

private theorem polynomial_rings_ne_lem_26 {K : Type*} [Field K] [CharZero K]
    [Algebra K ℂ] {x : ℂ} (hx : IsAlgebraic K x)
    (hxK : x ∉ Set.range (algebraMap K ℂ)) :
    ∃ φ : ℂ ≃+* ℂ, (∀ a, φ (algebraMap K ℂ a) = algebraMap K ℂ a) ∧ φ x ≠ x := by
  let A := algebraicClosure K ℂ
  let y : A := ⟨x, mem_algebraicClosure_iff.mpr hx⟩
  have hsep : IsSeparable K y := Algebra.IsSeparable.isSeparable K y
  have mvpoly_poly_submodule_exists_lem_6 : ((minpoly K y).map (algebraMap K A)).Splits := Normal.splits inferInstance y
  have h_step_hyp_17542 : y ∉ (⊥ : Subalgebra K A) := by
    rintro ⟨a, ha⟩
    exact hxK ⟨a, congrArg Subtype.val ha⟩
  obtain ⟨z, coeff_ne_zero_of_val_lem, hz⟩ := (notMem_iff_exists_ne_and_isConjRoot hsep mvpoly_poly_submodule_exists_lem_6).mp h_step_hyp_17542
  obtain ⟨σ, hσ⟩ := hz.symm.exists_algEquiv
  obtain ⟨ι, v, core_arithmetic_eq_lem_15176⟩ := exists_isTranscendenceBasis' A ℂ
  obtain ⟨φ, hφ⟩ := polynomial_rings_eq_of_mvpoly_poly_lem_732 core_arithmetic_eq_lem_15176 (MvPolynomial.mapEquiv ι σ.toRingEquiv)
  have hA : ∀ a : A, φ a = σ a := fun a => by simpa using hφ (C a)
  refine ⟨φ, fun a => ?_, ?_⟩
  · have := hA (algebraMap K A a)
    simpa using this
  · have := hA y
    rw [hσ] at this
    exact fun h => coeff_ne_zero_of_val_lem (Subtype.ext (h.symm.trans this))

private theorem polynomial_rings_ne_lem_20 {K : Type*} [Field K] [Algebra K ℂ]
    {x : ℂ} (hx : Transcendental K x) :
    ∃ φ : ℂ ≃+* ℂ, (∀ a, φ (algebraMap K ℂ a) = algebraMap K ℂ a) ∧ φ x ≠ x := by
  have hind : AlgebraicIndepOn K id {x} := algebraicIndependent_unique_type_iff.mpr hx
  obtain ⟨t, hst, ht⟩ := exists_isTranscendenceBasis_superset hind
  let j₀ : t := ⟨x, hst rfl⟩
  let f : t → MvPolynomial t K := fun j => if j = j₀ then X j + 1 else X j
  let g : t → MvPolynomial t K := fun j => if j = j₀ then X j - 1 else X j
  let τ : MvPolynomial t K ≃ₐ[K] MvPolynomial t K := AlgEquiv.ofAlgHom (aeval f) (aeval g)
    (by ext j : 1; by_cases h : j = j₀ <;> simp [f, g, h])
    (by ext j : 1; by_cases h : j = j₀ <;> simp [f, g, h])
  obtain ⟨φ, hφ⟩ := polynomial_rings_eq_of_mvpoly_poly_lem_732 ht τ.toRingEquiv
  refine ⟨φ, fun a => ?_, ?_⟩
  · have h := hφ (algebraMap K (MvPolynomial t K) a)
    have hc : τ.toRingEquiv (algebraMap K (MvPolynomial t K) a) =
        algebraMap K (MvPolynomial t K) a := τ.commutes a
    rw [hc] at h
    simpa using h
  · have h := hφ (X j₀)
    simp [τ, f, j₀] at h
    rw [h]
    simp

theorem polynomial_rings_eq_lem_5868 : PolynomialRingsStruct94 := by
  intro L _ _ i x hx
  let : Algebra L ℂ := i.toAlgebra
  by_contra hxL
  obtain ⟨φ, hφ, coeff_ne_zero_of_val_lem⟩ :
      ∃ φ : ℂ ≃+* ℂ, (∀ a, φ (algebraMap L ℂ a) = algebraMap L ℂ a) ∧ φ x ≠ x := by
    by_cases halg : IsAlgebraic L x
    · exact polynomial_rings_ne_lem_26 halg hxL
    · exact polynomial_rings_ne_lem_20 halg
  exact coeff_ne_zero_of_val_lem (hx φ hφ)

end Arithmetic2.AbelianHeights
