module
public import Proofs.Weierstrass.WeierstrassNumberFieldValuationEq9
public import Proofs.Weierstrass.WeierstrassGaloisIntermediateField7
public import Proofs.Weierstrass.WeierstrassGaloisNumberFieldIff
public import Proofs.Weierstrass.WeierstrassNumberFieldZmodLe
public import Proofs.Weierstrass.WeierstrassNumberFieldFinrankEq2

@[expose] public section

namespace AuxNs3019

open IsDedekindDomain NumberField WeierstrassCurve Module

theorem aux_lem_25448 (h_step_39657 : weierstrassNumberFieldZmodDef) : weierstrassNumberFieldFinrankDef_39 := by
  intro F _ _ W p v hΔ hp h_step_40064 hj aux_sym_9897
  have hd : 1 ≤ finrank ℚ F := Module.finrank_pos
  rcases lt_or_ge p 5 with aux_sym_8215 | aux_sym_8215
  · omega
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨e, he, hs⟩ := aux_sym_9897
  obtain ⟨ρ, hρ, hsum⟩ := alg_hom_zmod_eq_of_weierstrass_lem_3 h_step_39657 W p hΔ (by omega) e he hs
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap F (AlgebraicClosure F) W.Δ)
    (by norm_num : 0 < 12)
  obtain ⟨L, _, _, _, _, ι, h_step_54936, eL, h_step_21537, aux_sym_5060, h_step_47537, hsL⟩ :=
    galois_number_field_ne_zero_of_weierstrass_lem F W p e he.1 hs u
  have hinj : Function.Injective ι := ι.toRingHom.injective
  have h_step_35218 : h_step_54936 ^ 12 = algebraMap F L W.Δ := by
    apply hinj
    rw [map_pow, h_step_21537, hu, AlgHom.commutes]
  have h_step_33061 : ∀ c, algebraMap F L (ρ c) = weierstrassFinsetProdDef (W.baseChange L) p (eL (zmodOptionDef_5 p c)) := by
    intro c
    apply hinj
    rw [AlgHom.commutes, hρ c, ← aux_sym_5060, aux_lem_33330 F L (AlgebraicClosure F) W ι p]
  obtain ⟨P, W', e', hD⟩ :=
    weierstrass_zmod_exists_of_galois_lem W hΔ p aux_sym_8215 v h_step_40064 hj h_step_54936 h_step_35218 eL h_step_47537 hsL ρ h_step_33061 (hsum v)
  have h_step_43846 := aux_le_lem_9791 hD
  have h_step_26621 := (finrank_le_of_number_field_prime_lem v hp h_step_40064).2
  have : (p : ℤ) ≤ 144 * (finrank ℚ F : ℤ) + 1 := by omega
  exact_mod_cast this

end AuxNs3019
