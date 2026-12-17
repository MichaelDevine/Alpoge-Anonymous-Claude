import Mathlib
import Proofs.ZetaAndIdealCharacterConditions
import Proofs.Galois.GaloisNumberFieldPlace40

namespace AuxNs288

namespace AuxNs3766

open NumberField NumberField.InfinitePlace

noncomputable section

theorem eq_of_galois_number_field_lem {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L] (hab : ∀ a b : Gal(L/K), a * b = b * a) (Q : Ideal (𝓞 L))
    [Q.IsMaximal] (aux_sym_7472 : Q.inertia Gal(L/K) = ⊥) (σ : Gal(L/K)) (hσ : IsArithFrobAt (𝓞 K) σ Q) :
    aux_decl_111 K L (Q.under (𝓞 K)) = σ := by
  classical
  have hex : ∃ σ : Gal(L/K), ∃ Q' : Ideal (𝓞 L), Q'.IsMaximal ∧ Q'.under (𝓞 K) = Q.under (𝓞 K) ∧
      IsArithFrobAt (𝓞 K) σ Q' := ⟨σ, Q, inferInstance, rfl, hσ⟩
  rw [aux_decl_111, dite_cond_eq_true (eq_true hex)]
  obtain ⟨Q', h_step_39333, h_step_17499, hσ'⟩ := hex.choose_spec
  have hQp : Q.IsPrime := Ideal.IsMaximal.isPrime inferInstance
  have h_step_7454 : Q'.IsPrime := h_step_39333.isPrime
  open scoped Pointwise in
  obtain ⟨τ, hτ⟩ := Algebra.IsInvariant.exists_smul_of_under_eq (𝓞 K) (𝓞 L) Gal(L/K) Q Q'
    h_step_17499.symm
  open scoped Pointwise in
  have hc : IsArithFrobAt (𝓞 K) (τ * σ * τ⁻¹) (τ • Q) := hσ.conj τ
  have hcs : τ * σ * τ⁻¹ = σ := by rw [hab τ σ, mul_inv_cancel_right]
  rw [hcs, ← hτ] at hc
  have hmem := hσ'.mul_inv_mem_inertia hc
  open scoped Pointwise in
  have h_step_715 : Q'.inertia Gal(L/K) = ⊥ := by
    rw [hτ, Ideal.inertia_smul, aux_sym_7472, Subgroup.map_bot]
  rw [h_step_715, Subgroup.mem_bot, mul_inv_eq_one] at hmem
  exact hmem

theorem eq_of_galois_number_field_lem_9 {K L : Type} [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] [IsGalois K L] {p : Ideal (𝓞 K)} (hp : ¬ idealDef_114 K L p)
    (Q : Ideal (𝓞 L)) [Q.IsMaximal] (hQ : Q.under (𝓞 K) = p) : Q.inertia Gal(L/K) = ⊥ := by
  by_contra h
  exact hp ⟨Q, inferInstance, hQ, h⟩

theorem of_galois_number_field_lem {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L] (hab : ∀ a b : Gal(L/K), a * b = b * a) {p : Ideal (𝓞 K)}
    (hp : p.IsMaximal) (h_step_5122 : ¬ idealDef_114 K L p) (Q : Ideal (𝓞 L)) [Q.IsMaximal]
    (hQ : Q.under (𝓞 K) = p) : IsArithFrobAt (𝓞 K) (aux_decl_111 K L p) Q := by
  have hQp : Q.IsPrime := Ideal.IsMaximal.isPrime inferInstance
  have : Finite ((𝓞 L) ⧸ Q) := inferInstance
  obtain ⟨σ, hσ⟩ := IsArithFrobAt.exists_of_isInvariant (𝓞 K) Gal(L/K) Q
  have aux_sym_7472 := eq_of_galois_number_field_lem_9 h_step_5122 Q hQ
  subst hQ
  rw [eq_of_galois_number_field_lem hab Q aux_sym_7472 σ hσ]
  exact hσ

end

end AuxNs3766

end AuxNs288
