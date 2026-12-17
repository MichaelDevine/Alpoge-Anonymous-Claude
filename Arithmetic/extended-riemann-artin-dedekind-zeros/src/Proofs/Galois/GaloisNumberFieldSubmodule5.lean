module

public import Proofs.Galois.GaloisNumberFieldPlace33
public import Proofs.NumberField.NumberFieldSubmoduleIdealEq5
public import Proofs.Galois.GaloisIntermediateFieldNumberFieldSurjective
public import Proofs.Galois.GaloisNumberFieldIdealIff2

@[expose] public section

namespace aux_sym_10207.AuxNs135.AuxNs2701

open NumberField IsDedekindDomain

variable {M : Type} [Field M] [NumberField M] [IsGalois ℚ M]

theorem ideal_complex_lem_2 (φ : Gal(M/ℚ) → ℂ) (v : HeightOneSpectrum (𝓞 ℚ))
    (aux_sym_6589 : ¬ ((Ideal.absNorm v.asIdeal : ℕ) : ℤ) ∣ discr M) (j : ℕ) (hj : 1 ≤ j) :
    ∑ c : Gal(M/ℚ), (aux_sym_9833.idealAlgHomPrimeDef M c (Ideal.absNorm v.asIdeal) : ℂ) * φ (c ^ j) =
      complexSumDef_3 (K := ℚ) φ v j := by
  classical
  have hp : (Ideal.absNorm v.asIdeal).Prime := ideal_prime_lem v
  have hcard : Nat.card (𝓞 ℚ ⧸ v.asIdeal) = Ideal.absNorm v.asIdeal := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
  set p := Ideal.absNorm v.asIdeal with h_step_12248
  set S : Set (Ideal (𝓞 M)) := (Ideal.span {(p : ℤ)}).primesOver (𝓞 M) with h_step_38171
  have hS : S.Finite := AuxNs4698.aux_lem_431 hp
  have hex : ∀ Q : Ideal (𝓞 M), ∃ σ : Gal(M/ℚ), Q ∈ S → IsArithFrobAt ℤ σ Q := fun Q => by
    by_cases hQ : Q ∈ S
    · obtain ⟨σ, hσ⟩ := AuxNs4698.exists_of_ideal_prime_lem hp hQ
      exact ⟨σ, fun _ => hσ⟩
    · exact ⟨1, fun h => absurd h hQ⟩
  choose fr hfr using hex
  have h_step_52 : ∀ Q ∈ S, ∀ c : Gal(M/ℚ), IsArithFrobAt ℤ c Q ↔ c = fr Q := by
    intro Q hQ c
    have h1 := AuxNs867.iff_of_ideal_prime_lem_2 hp aux_sym_6589 hQ (hfr Q hQ) 1 c
    rw [pow_one, pow_one] at h1
    rw [← h1]
    simp only [AlgHom.IsArithFrobAt, MulSemiringAction.toAlgHom_apply, AuxNs4698.card_eq_of_ideal_prime_lem hp hQ]
  have hinj : Function.Injective (fun Q : Ideal (𝓞 M) => (Q, fr Q ^ j)) :=
    fun _ _ h => congrArg Prod.fst h
  have hF : idealAlgHomCardDef_3 (L := M) v j = (fun Q : Ideal (𝓞 M) => (Q, fr Q ^ j)) '' S := by
    ext ⟨Q, g⟩
    simp only [idealAlgHomCardDef_3, Set.mem_ofPred_eq, Set.mem_image, Prod.mk.injEq]
    rw [hcard]
    constructor
    · rintro ⟨hQp, h_step_40344, hg⟩
      have hQ : Q ∈ S := (AuxNs4698.ideal_alg_hom_iff_lem_4 v Q).1 ⟨hQp, h_step_40344⟩
      exact ⟨Q, hQ, rfl, ((AuxNs867.iff_of_ideal_prime_lem_2 hp aux_sym_6589 hQ (hfr Q hQ) j g).1 hg).symm⟩
    · rintro ⟨Q', hQ', rfl, rfl⟩
      obtain ⟨hQp, h_step_40344⟩ := (AuxNs4698.ideal_alg_hom_iff_lem_4 v Q').2 hQ'
      exact ⟨hQp, h_step_40344, (AuxNs867.iff_of_ideal_prime_lem_2 hp aux_sym_6589 hQ' (hfr Q' hQ') j _).2 rfl⟩
  have h_step_29987 : ∀ c : Gal(M/ℚ), (aux_sym_9833.idealAlgHomPrimeDef M c p : ℂ) =
      ((hS.toFinset.filter (fun Q => fr Q = c)).card : ℂ) / (hS.toFinset.card : ℂ) := by
    intro c
    have e1 : Nat.card {P : Ideal (𝓞 M) // P ∈ S ∧ IsArithFrobAt ℤ c P} =
        (hS.toFinset.filter (fun Q => fr Q = c)).card := by
      rw [← Set.ncard_coe_finset, ← Nat.card_coe_set_eq]
      exact Nat.card_congr (Equiv.subtypeEquivRight fun P => by
        simp only [Finset.mem_coe, Finset.mem_filter, Set.Finite.mem_toFinset]
        exact ⟨fun h => ⟨h.1, ((h_step_52 P h.1 c).1 h.2).symm⟩,
          fun h => ⟨h.1, (h_step_52 P h.1 c).2 h.2.symm⟩⟩)
    have e2 : Nat.card {P : Ideal (𝓞 M) // P ∈ S} = hS.toFinset.card := by
      rw [Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card S hS]
    rw [aux_sym_9833.idealAlgHomPrimeDef, ite_eq_left ⟨hp, aux_sym_6589⟩, e1, e2]
    push_cast
    rfl
  have h_step_23817 : ∑ Q ∈ hS.toFinset, φ (fr Q ^ j) =
      ∑ c : Gal(M/ℚ), ((hS.toFinset.filter (fun Q => fr Q = c)).card : ℂ) * φ (c ^ j) := by
    rw [← Finset.sum_fiberwise hS.toFinset fr (fun Q => φ (fr Q ^ j))]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_congr rfl (fun Q hQ => by rw [(Finset.mem_filter.1 hQ).2]), Finset.sum_const,
      nsmul_eq_mul]
  rw [complexSumDef_3, hF, finsum_mem_image hinj.injOn, Set.ncard_image_of_injective S hinj,
    finsum_mem_eq_finite_toFinset_sum _ hS, Set.ncard_eq_toFinset_card S hS, h_step_23817, Finset.sum_div]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [h_step_29987 c]
  ring

end aux_sym_10207.AuxNs135.AuxNs2701
