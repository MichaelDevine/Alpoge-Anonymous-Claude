import Mathlib.FieldTheory.IsAlgClosed.Classification
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure

namespace Arithmetic2.CoreArithmeticNs3662.ArtinGaloisNs2148.PolynomialRingsExtendNs

open MvPolynomial

section Extend

variable {R Ω ι : Type*} [Field R] [Field Ω] [Algebra R Ω] [IsAlgClosed Ω]

theorem polynomial_rings_eq_of_mvpoly_poly_lem_1260 {v : ι → Ω} (core_arithmetic_eq_lem_15176 : IsTranscendenceBasis R v)
    (φ : MvPolynomial ι R ≃+* MvPolynomial ι R) :
    ∃ σ : Ω ≃+* Ω, ∀ p, σ (aeval v p) = aeval v (φ p) := by
  let := IsAlgClosed.isAlgClosure_of_transcendence_basis v core_arithmetic_eq_lem_15176
  let e : Algebra.adjoin R (Set.range v) ≃+* Algebra.adjoin R (Set.range v) :=
    core_arithmetic_eq_lem_15176.1.aevalEquiv.symm.toRingEquiv.trans (φ.trans core_arithmetic_eq_lem_15176.1.aevalEquiv.toRingEquiv)
  refine ⟨IsAlgClosure.equivOfEquiv Ω Ω e, fun p => ?_⟩
  rw [← core_arithmetic_eq_lem_15176.1.algebraMap_aevalEquiv, ← core_arithmetic_eq_lem_15176.1.algebraMap_aevalEquiv,
    IsAlgClosure.equivOfEquiv_algebraMap]
  simp [e]

end Extend

theorem polynomial_rings_mem_lem_168 {E Ω : Type*} [Field E] [Field Ω] [Algebra E Ω] [CharZero E]
    [IsAlgClosed Ω] (x : Ω) (hx : ∀ σ : Ω ≃ₐ[E] Ω, σ x = x) :
    x ∈ Set.range (algebraMap E Ω) := by
  classical
  let A := algebraicClosure E Ω
  have : IsAlgClosed A := IsAlgClosure.isAlgClosed E
  by_cases halg : IsAlgebraic E x
  · obtain ⟨B, hB⟩ := exists_isTranscendenceBasis A Ω
    have hxA : x ∈ A := mem_algebraicClosure_iff.mpr halg
    have key : (⟨x, hxA⟩ : A) ∈ Set.range (algebraMap E A) := by
      rw [InfiniteGalois.mem_range_algebraMap_iff_fixed]
      intro τ
      obtain ⟨σ, hσ⟩ :=
        polynomial_rings_eq_of_mvpoly_poly_lem_1260 hB (MvPolynomial.mapEquiv _ τ.toRingEquiv)
      have h_step_hyp_31414 : ∀ a : A, σ (a : Ω) = ((τ a : A) : Ω) := by
        intro a
        simpa using hσ (C a)
      let h_step_hyp_13762 : Ω ≃ₐ[E] Ω := AlgEquiv.ofRingEquiv (f := σ) (fun c => by
        simpa using h_step_hyp_31414 (algebraMap E A c))
      apply Subtype.ext
      rw [← h_step_hyp_31414]
      exact hx h_step_hyp_13762
    obtain ⟨c, hc⟩ := key
    exact ⟨c, by simpa using congrArg Subtype.val hc⟩
  · exfalso
    have hxA : Transcendental A x := fun h => halg (h.restrictScalars E)
    have hind : AlgebraicIndepOn A id ({x} : Set Ω) :=
      algebraicIndependent_unique_type_iff.mpr hxA
    obtain ⟨T, h_step_hyp_16180, hT⟩ := exists_isTranscendenceBasis_superset hind
    let i0 : T := ⟨x, h_step_hyp_16180 rfl⟩
    let f : T → MvPolynomial T A := fun i => if i = i0 then X i + 1 else X i
    let g : T → MvPolynomial T A := fun i => if i = i0 then X i - 1 else X i
    let φ : MvPolynomial T A ≃ₐ[A] MvPolynomial T A :=
      AlgEquiv.ofAlgHom (aeval f) (aeval g)
        (by ext i : 1; by_cases h : i = i0 <;> simp [f, g, h])
        (by ext i : 1; by_cases h : i = i0 <;> simp [f, g, h])
    obtain ⟨σ, hσ⟩ := polynomial_rings_eq_of_mvpoly_poly_lem_1260 hT φ.toRingEquiv
    have h_step_hyp_31414 : ∀ a : A, σ (a : Ω) = a := by
      intro a
      have h := hσ (algebraMap A (MvPolynomial T A) a)
      rw [AlgEquiv.coe_ringEquiv, AlgEquiv.commutes] at h
      simpa using h
    let h_step_hyp_13762 : Ω ≃ₐ[E] Ω := AlgEquiv.ofRingEquiv (f := σ) (fun c => by
      simpa using h_step_hyp_31414 (algebraMap E A c))
    have h1 : σ x = x + 1 := by
      simpa [φ, f, i0] using hσ (X i0)
    have h2 := hx h_step_hyp_13762
    change σ x = x at h2
    rw [h1] at h2
    simp at h2

end Arithmetic2.CoreArithmeticNs3662.ArtinGaloisNs2148.PolynomialRingsExtendNs
