module
public import Proofs.PolynomialRings.CorollariesPolynomialRingsEqPart4
public import Proofs.CoreArithmetic.CorollariesArtinGaloisMem

@[expose] public section

namespace Corollaries

open IntermediateField

theorem artin_galois_mem_lem_874 {F : Type} [Field F] [NumberField F] (σ : F →+* ℂ) {β : ℂ}
    (hβ : IsAlgebraic ℚ β) (h : ∀ τ : ℂ ≃+* ℂ, (τ : ℂ →+* ℂ).comp σ = σ → τ β = β) :
    β ∈ σ.range := by
  let := σ.toAlgebra
  by_contra coeff_ne_zero_of_val_lem
  have hint : IsIntegral F β := hβ.isIntegral.tower_top
  have hrange : β ∉ (algebraMap F ℂ).range := coeff_ne_zero_of_val_lem
  have IsPolyCoeffNatDegLePred6 : 2 ≤ (minpoly F β).natDegree := (minpoly.two_le_natDegree_iff hint).2 hrange
  have hp : minpoly F β ≠ 0 := minpoly.ne_zero hint
  have h_step_hyp_39696 : ((minpoly F β).aroots ℂ).Nodup :=
    (Polynomial.nodup_aroots_iff_of_splits hp (IsAlgClosed.splits _)).2
      (minpoly.irreducible hint).separable
  have hcard : ((minpoly F β).aroots ℂ).card = (minpoly F β).natDegree :=
    IsAlgClosed.card_roots_map_eq_natDegree_from_simpleRing (algebraMap F ℂ) _
  obtain ⟨β', hβ', hne'⟩ : ∃ β' ∈ (minpoly F β).aroots ℂ, β' ≠ β := by
    by_contra! core_arithmetic_eq_lem_7230
    have h_card_hyp_132 := Multiset.count_eq_card.2 fun x hx ↦ (core_arithmetic_eq_lem_7230 x hx).symm
    have := Multiset.nodup_iff_count_le_one.1 h_step_hyp_39696 β
    omega
  set φ := (IntermediateField.algHomAdjoinIntegralEquiv F hint).symm ⟨β', hβ'⟩
  have hφ : φ (IntermediateField.AdjoinSimple.gen F β) = β' :=
    IntermediateField.algHomAdjoinIntegralEquiv_symm_apply_gen F hint _
  have : FiniteDimensional F F⟮β⟯ := IntermediateField.adjoin.finiteDimensional hint
  have : FiniteDimensional ℚ F⟮β⟯ := Module.Finite.trans F F⟮β⟯
  obtain ⟨τ, hτ⟩ := polynomial_rings_eq_lem_702 (algebraMap F⟮β⟯ ℂ) (φ : F⟮β⟯ →+* ℂ)
  have hcomp : (τ : ℂ →+* ℂ).comp σ = σ := by
    ext x
    have hx : σ x = algebraMap F⟮β⟯ ℂ (algebraMap F F⟮β⟯ x) := rfl
    rw [RingHom.comp_apply, RingHom.coe_coe, hx, hτ]
    exact φ.commutes x
  have h_step_hyp_38728 : τ β = β' := by
    rw [← hφ]
    exact hτ (AdjoinSimple.gen F β)
  exact hne' (h_step_hyp_38728.symm.trans (h τ hcomp))

end Corollaries
