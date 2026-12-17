module
public import Proofs.Weierstrass.WeierstrassGaloisNumberField2
import Proofs.NumberField.NumberFieldMatrixDet40
import Proofs.NumberField.NumberFieldPolyMatrix24
import Proofs.Galois.GaloisIntermediateFieldNumberFieldEq14
import Proofs.Weierstrass.WeierstrassNumberFieldMatrixNeZero5
import Proofs.MvPolynomial.MvpolyRingHomAlgHomEq33

@[expose] public section

namespace AuxNs3019.AuxNs273

open aux_sym_4157 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups

theorem number_field_exists_of_weierstrass_prime_lem {F : Type} [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ)
    [Fact p.Prime] (hΔ : W.Δ ≠ 0) : ∃ (L : Type) (_ : Field L) (_ : NumberField L), Nonempty (AuxNs4573 W p L) := by
  classical
  choose τ₀ e₀ hj he hr hw using fun σ : F →+* ℂ => zmod_ne_zero_of_weierstrass_ring_hom_lem W hΔ σ p
  have h_step_49781 : ∀ σ : F →+* ℂ, IsAlgebraic ℚ (aux_sym_10519 (τ₀ σ)) := fun σ => by
    rw [hj σ]
    exact (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) (W.c₄ ^ 3 / W.Δ)).algHom σ.toRatAlgHom
  let s : Finset ℂ := insert (zmodComplexDef_20 p) (Finset.univ.image
    fun x : (F →+* ℂ) × Fin 3 × (Fin 2 → ZMod p) => zmodComplexDef_17 x.2.1 p x.2.2 (τ₀ x.1))
  have hs : ∀ x ∈ s, IsAlgebraic ℚ x := by
    intro x hx
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact aux_lem_26700
    · obtain ⟨⟨σ, k, v⟩, -, rfl⟩ := Finset.mem_image.1 hx
      exact of_zmod_lem_249 k v (h_step_49781 σ)
  obtain ⟨L, _, _, h_step_43967, ι, a₀, -, hsL⟩ :=
    galois_number_field_eq_of_finset_lem F (IsAlgClosed.lift : F →ₐ[ℚ] ℂ).toRingHom s hs
  obtain ⟨ζ, hζ⟩ := RingHom.mem_fieldRange.1 (hsL _ (Finset.mem_insert_self _ _))
  have hξ : ∀ (σ : F →+* ℂ) (k : Fin 3) (v : Fin 2 → ZMod p), ∃ x : L, ι x = zmodComplexDef_17 k p v (τ₀ σ) :=
    fun σ k v => RingHom.mem_fieldRange.1 (hsL _ (Finset.mem_insert_of_mem
      (Finset.mem_image.2 ⟨(σ, k, v), Finset.mem_univ _, rfl⟩)))
  choose ξ hξ using hξ
  have hinv : ∀ a : F →+* L, ι (a (W.c₄ ^ 3 / W.Δ)) = aux_sym_10519 (τ₀ (ι.comp a)) := fun a => (hj (ι.comp a)).symm
  have hconj : ∀ (t : L ≃ₐ[ℚ] L) (a : F →+* L), ∃ S : Matrix (Fin 2) (Fin 2) (ZMod p),
      ∃ σ : ℂ ≃+* ℂ, (∀ x, σ (ι x) = ι (t x)) ∧
        AuxNs2036 σ (τ₀ (ι.comp a)) (τ₀ (ι.comp ((t : L →+* L).comp a))) S := by
    intro t a
    obtain ⟨σ, hσ⟩ := ring_hom_eq_lem_17 ι (ι.comp (t : L →+* L))
    have h : σ (aux_sym_10519 (τ₀ (ι.comp a))) = aux_sym_10519 (τ₀ (ι.comp ((t : L →+* L).comp a))) := by
      rw [← hinv, ← hinv, hσ]
      rfl
    obtain ⟨S, hS⟩ := matrix_zmod_exists_of_ring_hom_lem (p := p) σ _ _ h
    exact ⟨S, σ, hσ, hS⟩
  choose S σ hσ hS using hconj
  exact ⟨L, inferInstance, inferInstance, ⟨{
    ι := ι
    ζ := ζ
    τ := fun a => τ₀ (ι.comp a)
    ξ := fun a => ξ (ι.comp a)
    S := S
    aux_sym_2496 := h_step_43967
    embeds := ⟨a₀⟩
    root := hζ
    invariant := hinv
    fld_2317 := fun a k v => hξ _ k v
    basis := fun a => ⟨e₀ (ι.comp a), he _, hr _, hw _⟩
    conj := fun t a => ⟨σ t a, hσ t a, hS t a⟩ }⟩⟩

end AuxNs3019.AuxNs273
