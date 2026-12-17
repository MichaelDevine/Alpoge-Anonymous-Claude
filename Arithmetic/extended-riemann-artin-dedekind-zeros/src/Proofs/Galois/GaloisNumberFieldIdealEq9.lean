import Mathlib
import Proofs.ZetaAndIdealCharacterConditions
import Proofs.Galois.GaloisNumberFieldPlace15
import Proofs.Galois.GaloisNumberFieldPlace40
import Proofs.Galois.GaloisNumberFieldIdeal10
import Proofs.General.AuxLemmas1418

namespace AuxNs288.AuxNs3937.AuxNs1215

open NumberField

noncomputable section

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

omit [NumberField K] [NumberField L] [IsGalois K L] in
private lemma ideal_eq_lem_27 (p : Ideal (𝓞 K)) (hp : p.IsMaximal) :
    ∃ Q : Ideal (𝓞 L), Q.IsMaximal ∧ Q.under (𝓞 K) = p := by
  have := hp
  obtain ⟨Q, h_step_30683, hQ⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L) p
  exact ⟨Q, h_step_30683, hQ.over.symm⟩

private lemma complex_eq_of_ideal_lem_4 (χ : Gal(L/K) →* ℂˣ) (Q : Ideal (𝓞 L)) [Q.IsMaximal]
    (σ : Gal(L/K)) (hσ : IsArithFrobAt (𝓞 K) σ Q)
    (h : (AuxNs4586.aux_sym_857 aux_lem_10602 χ).toFun (Q.under (𝓞 K)) ≠ 0 ∨ Q.inertia Gal(L/K) = ⊥) :
    (AuxNs4586.aux_sym_857 aux_lem_10602 χ).toFun (Q.under (𝓞 K)) = (χ σ : ℂ) := by
  have hs := (aux_lem_10602 K L χ).choose_spec.1 Q σ hσ
  change (AuxNs4586.aux_sym_857 aux_lem_10602 χ).toFun _ = _ at hs
  split_ifs at hs with hc
  · exact hs
  · exfalso
    rcases h with h | h
    · exact h hs
    · apply hc
      intro g hg
      rw [h, Subgroup.mem_bot] at hg
      simp [hg]

theorem complex_eq_of_ideal_lem_3 (hab : ∀ a b : Gal(L/K), a * b = b * a)
    (χ : Gal(L/K) →* ℂˣ) (p : Ideal (𝓞 K)) (hp : p.IsMaximal)
    (h_step_5122 : ¬ AuxNs3766.idealDef_114 K L p) :
    (AuxNs4586.aux_sym_857 aux_lem_10602 χ).toFun p = (χ (AuxNs3766.aux_decl_111 K L p) : ℂ) := by
  obtain ⟨Q, h_step_30683, hQ⟩ := ideal_eq_lem_27 (L := L) p hp
  have := h_step_30683
  have aux_sym_7472 := AuxNs3766.eq_of_galois_number_field_lem_9 h_step_5122 Q hQ
  have hfr := AuxNs3766.of_galois_number_field_lem hab hp h_step_5122 Q hQ
  have h := complex_eq_of_ideal_lem_4 χ Q _ hfr (Or.inr aux_sym_7472)
  rw [hQ] at h
  exact h

theorem of_ideal_complex_lem_2 (hab : ∀ a b : Gal(L/K), a * b = b * a)
    (χ : Gal(L/K) →* ℂˣ) (p : Ideal (𝓞 K)) (hp : p.IsMaximal)
    (hle : (AuxNs4586.aux_sym_857 aux_lem_10602 χ).modulus ≤ p) : AuxNs3766.idealDef_114 K L p := by
  by_contra h_step_5122
  have aux_sym_8036 : p ≠ ⊥ := Ring.ne_bot_of_isMaximal_of_not_isField hp (RingOfIntegers.not_isField K)
  have h1 := complex_eq_of_ideal_lem_3 hab χ p hp h_step_5122
  have h0 : (AuxNs4586.aux_sym_857 aux_lem_10602 χ).toFun p ≠ 0 := by
    rw [h1]
    exact Units.ne_zero _
  have hcop : IsCoprime p (AuxNs4586.aux_sym_857 aux_lem_10602 χ).modulus := by
    by_contra h
    exact h0 (((AuxNs4586.aux_sym_857 aux_lem_10602 χ).eq_zero_iff p aux_sym_8036).2 h)
  rw [Ideal.isCoprime_iff_sup_eq, sup_eq_left.2 hle] at hcop
  exact hp.ne_top hcop

theorem eq_of_ideal_complex_lem_2 {n : ℕ} (hn : ∀ σ : Gal(L/K), σ ^ n = 1) (χ : Gal(L/K) →* ℂˣ)
    (I : Ideal (𝓞 K)) (hI : I ≠ ⊥) (hcop : IsCoprime I (AuxNs4586.aux_sym_857 aux_lem_10602 χ).modulus) :
    (AuxNs4586.aux_sym_857 aux_lem_10602 χ).toFun I ^ n = 1 := by
  set c := AuxNs4586.aux_sym_857 (K := K) (L := L) aux_lem_10602 χ
  have hprime : ∀ p : Ideal (𝓞 K), p.IsMaximal → c.toFun p ≠ 0 → c.toFun p ^ n = 1 := by
    intro p hp hp0
    obtain ⟨Q, h_step_30683, hQ⟩ := ideal_eq_lem_27 (L := L) p hp
    have := h_step_30683
    obtain ⟨σ, hσ⟩ := IsArithFrobAt.exists_of_isInvariant (𝓞 K) Gal(L/K) Q
    have h := complex_eq_of_ideal_lem_4 χ Q σ hσ (Or.inl (by rw [hQ]; exact hp0))
    rw [hQ] at h
    rw [h, ← Units.val_pow_eq_pow_val, ← map_pow, hn, map_one, Units.val_one]
  induction I using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact absurd rfl hI
  | h₂ x hx =>
    rw [Ideal.isUnit_iff] at hx
    rw [hx, c.map_top, one_pow]
  | h₃ a p ha hp ih =>
    have hpa : IsCoprime p c.modulus := IsCoprime.of_mul_left_left hcop
    have aux_sym_9233 : IsCoprime a c.modulus := IsCoprime.of_mul_left_right hcop
    have hp0 : p ≠ ⊥ := hp.ne_zero
    have aux_sym_6094 : p.IsMaximal :=
      Ideal.IsPrime.isMaximal ((Ideal.prime_iff_isPrime hp0).1 hp) hp0
    have hcp : c.toFun p ≠ 0 := fun h => ((c.eq_zero_iff p hp0).1 h) hpa
    rw [c.map_mul, mul_pow, hprime p aux_sym_6094 hcp, ih ha aux_sym_9233, one_mul]

end

end AuxNs288.AuxNs3937.AuxNs1215
