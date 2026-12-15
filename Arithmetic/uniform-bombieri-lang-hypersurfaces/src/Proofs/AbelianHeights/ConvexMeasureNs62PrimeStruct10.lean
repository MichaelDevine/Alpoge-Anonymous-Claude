module
public import Proofs.AbelianHeights.ConvexMeasureNs62Abs238
import Proofs.MatrixLinear.ConvexMeasureNs62ZmodEqPrime
import Proofs.CoreArithmetic.ConvexMeasureNs62ZmodStruct26
import Proofs.ArtinGalois.ConvexMeasureNs62GaloisStruct12
import Proofs.AbelianHeights.ConvexMeasureNs62InjZmodExists
import Proofs.PolynomialRings.CorollariesPolynomialRingsEqPart4

@[expose] public section

namespace Corollaries.ConvexMeasureNs62

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups

theorem PrimeStruct10 {F : Type} [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ)
    [Fact p.Prime] (hΔ : W.Δ ≠ 0) : ∃ (L : Type) (_ : Field L) (_ : NumberField L), Nonempty (AbelianHeightsNs388 W p L) := by
  classical
  choose τ₀ e₀ hj he hr hw using fun σ : F →+* ℂ => inj_zmod_exists_of_prime_lem W hΔ σ p
  have h_step_hyp_56234 : ∀ σ : F →+* ℂ, IsAlgebraic ℚ (discrMatrixDef (τ₀ σ)) := fun σ => by
    rw [hj σ]
    exact (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) (W.c₄ ^ 3 / W.Δ)).algHom σ.toRatAlgHom
  let s : Finset ℂ := insert (zmodDef_408 p) (Finset.univ.image
    fun x : (F →+* ℂ) × Fin 3 × (Fin 2 → ZMod p) => absZmodDef_24 x.2.1 p x.2.2 (τ₀ x.1))
  have hs : ∀ x ∈ s, IsAlgebraic ℚ x := by
    intro x hx
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact prime_zmod_mem_lem_6
    · obtain ⟨⟨σ, k, v⟩, -, rfl⟩ := Finset.mem_image.1 hx
      exact core_arithmetic_prop_of_zmod_lem_84 k v (h_step_hyp_56234 σ)
  obtain ⟨L, _, _, h_step_hyp_49662, ι, a₀, -, hsL⟩ :=
    GaloisStruct12 F (IsAlgClosed.lift : F →ₐ[ℚ] ℂ).toRingHom s hs
  obtain ⟨ζ, hζ⟩ := RingHom.mem_fieldRange.1 (hsL _ (Finset.mem_insert_self _ _))
  have hξ : ∀ (σ : F →+* ℂ) (k : Fin 3) (v : Fin 2 → ZMod p), ∃ x : L, ι x = absZmodDef_24 k p v (τ₀ σ) :=
    fun σ k v => RingHom.mem_fieldRange.1 (hsL _ (Finset.mem_insert_of_mem
      (Finset.mem_image.2 ⟨(σ, k, v), Finset.mem_univ _, rfl⟩)))
  choose ξ hξ using hξ
  have hinv : ∀ a : F →+* L, ι (a (W.c₄ ^ 3 / W.Δ)) = discrMatrixDef (τ₀ (ι.comp a)) := fun a => (hj (ι.comp a)).symm
  have hconj : ∀ (t : L ≃ₐ[ℚ] L) (a : F →+* L), ∃ S : Matrix (Fin 2) (Fin 2) (ZMod p),
      ∃ σ : ℂ ≃+* ℂ, (∀ x, σ (ι x) = ι (t x)) ∧
        AbelianHeightsNs176 σ (τ₀ (ι.comp a)) (τ₀ (ι.comp ((t : L →+* L).comp a))) S := by
    intro t a
    obtain ⟨σ, hσ⟩ := polynomial_rings_eq_lem_702 ι (ι.comp (t : L →+* L))
    have h : σ (discrMatrixDef (τ₀ (ι.comp a))) = discrMatrixDef (τ₀ (ι.comp ((t : L →+* L).comp a))) := by
      rw [← hinv, ← hinv, hσ]
      rfl
    obtain ⟨S, hS⟩ := matrix_zmod_prop_lem_2 (p := p) σ _ _ h
    exact ⟨S, σ, hσ, hS⟩
  choose S σ hσ hS using hconj
  exact ⟨L, inferInstance, inferInstance, ⟨{
    ι := ι
    ζ := ζ
    τ := fun a => τ₀ (ι.comp a)
    ξ := fun a => ξ (ι.comp a)
    S := S
    galois_finrank_exists_lem_2 := h_step_hyp_49662
    embeds := ⟨a₀⟩
    root := hζ
    invariant := hinv
    prop_fld_1828 := fun a k v => hξ _ k v
    basis := fun a => ⟨e₀ (ι.comp a), he _, hr _, hw _⟩
    conj := fun t a => ⟨σ t a, hσ t a, hS t a⟩ }⟩⟩

end Corollaries.ConvexMeasureNs62
