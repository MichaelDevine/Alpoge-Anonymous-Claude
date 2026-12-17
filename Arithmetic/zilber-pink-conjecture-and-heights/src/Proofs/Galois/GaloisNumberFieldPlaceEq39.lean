import Mathlib
import Proofs.ZetaAndIdealCharacterConditions
import Proofs.Galois.GaloisNumberFieldPlace40
import Proofs.Galois.GaloisNumberFieldPlaceEq37
import Proofs.Galois.GaloisNumberFieldPlaceEq30

namespace AuxNs288

namespace AuxNs3766

open NumberField NumberField.InfinitePlace

noncomputable section

theorem ideal_eq_of_galois_number_field_lem_3 {K L L' : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Field L'] [NumberField L'] [Algebra K L] [Algebra L L'] [Algebra K L'] [IsScalarTower K L L']
    [IsGalois K L] [IsGalois K L'] {Q : ℕ} {ζ : 𝓞 L'} (hζ : IsPrimitiveRoot ζ Q)
    (h_step_20500 : ∀ g : Gal(L'/K), (∀ x : L, g (algebraMap L L' x) = algebraMap L L' x) → g • ζ = ζ →
      g = 1) (hab : ∀ a b : Gal(L/K), a * b = b * a)
    (hab' : ∀ a b : Gal(L'/K), a * b = b * a) {p : Ideal (𝓞 K)} (hp : p.IsMaximal)
    (hpQ : (Q : 𝓞 K) ∉ p) (h_step_5122 : ¬ idealDef_114 K L p) (h_step_20914 : ¬ idealDef_114 K L' p) :
    (aux_decl_111 K L' p).restrictNormal L = aux_decl_111 K L p ∧ aux_decl_111 K L' p • ζ = ζ ^ Ideal.absNorm p := by
  obtain ⟨P, h_step_2512, h_step_25805⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L') p
  have hPp : P.under (𝓞 K) = p := h_step_25805.over.symm
  have hσ := of_galois_number_field_lem hab' hp h_step_20914 P hPp
  refine ⟨?_, ?_⟩
  · have h1 := of_galois_number_field_lem_24 (F := L) P (aux_decl_111 K L' p) hσ
    have h_step_31812 : (P.under (𝓞 L)).under (𝓞 K) = p := by
      rw [Ideal.under_under]; exact hPp
    have aux_sym_7472 := eq_of_galois_number_field_lem_9 h_step_5122 (P.under (𝓞 L)) h_step_31812
    have h2 := eq_of_galois_number_field_lem hab (P.under (𝓞 L)) aux_sym_7472 _ h1
    rw [h_step_31812] at h2
    exact h2.symm
  · have hd : ((Q : ℕ) : 𝓞 L') ∉ P := by
      intro hmem
      apply hpQ
      rw [← hPp, Ideal.mem_comap, map_natCast]
      exact hmem
    have h3 := ideal_eq_of_galois_number_field_lem (aux_decl_111 K L' p) P hσ hζ.pow_eq_one hd
    rw [hPp] at h3
    exact h3

theorem eq_of_galois_number_field_lem_10 {K L L' : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Field L'] [NumberField L'] [Algebra K L] [Algebra L L'] [Algebra K L'] [IsScalarTower K L L']
    [IsGalois K L] [IsGalois K L'] {Q : ℕ} {ζ : 𝓞 L'} (hζ : IsPrimitiveRoot ζ Q)
    (h_step_20500 : ∀ g : Gal(L'/K), (∀ x : L, g (algebraMap L L' x) = algebraMap L L' x) → g • ζ = ζ →
      g = 1) {g h : Gal(L'/K)}
    (hL : g.restrictNormal L = h.restrictNormal L) (hz : g • ζ = h • ζ) : g = h := by
  have hx : ∀ x : L, g (algebraMap L L' x) = h (algebraMap L L' x) := by
    intro x
    rw [← AlgEquiv.restrictNormal_commutes, ← AlgEquiv.restrictNormal_commutes, hL]
  have h1 : h⁻¹ * g = 1 := by
    apply h_step_20500
    · intro x
      rw [AlgEquiv.mul_apply, hx x, ← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]
    · rw [mul_smul, hz, inv_smul_smul]
  exact (inv_mul_eq_one.mp h1).symm

end

end AuxNs3766

end AuxNs288
