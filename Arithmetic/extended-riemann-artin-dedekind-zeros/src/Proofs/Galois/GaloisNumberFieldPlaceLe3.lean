import Mathlib
import Proofs.ZetaAndIdealCharacterConditions
import Proofs.Galois.GaloisNumberFieldPlace15
import Proofs.Galois.GaloisNumberFieldPlace40
import Proofs.Galois.GaloisNumberFieldPlace25
import Proofs.NumberField.NumberFieldPlaceIdeal14
import Proofs.NumberField.NumberFieldPlaceFinrankNe5
import Proofs.Galois.GaloisNumberFieldPlace35

namespace AuxNs288.AuxNs3937.AuxNs1215

open NumberField NumberField.InfinitePlace Complex

noncomputable section

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]


private theorem ideal_le_of_galois_finset_lem [IsGalois K L] (hcyc : IsCyclic Gal(L/K))
    (h_step_5122 : ∀ p : Ideal (𝓞 K), p.IsMaximal → ¬ AuxNs3766.idealDef_114 K L p)
    (S : Finset (Ideal (𝓞 K)))
    (h_step_34589 : ∀ p ∈ S, AuxNs3766.aux_decl_111 K L p = 1) (J : Ideal (𝓞 K)) :
    J ≠ ⊥ → (∀ Q : Ideal (𝓞 K), Q.IsMaximal → J ≤ Q → Q ∈ S) →
      ∃ B : Ideal (𝓞 L), B ≠ ⊥ ∧ Ideal.relNorm (𝓞 K) B = J := by
  have hab : ∀ a b : Gal(L/K), a * b = b * a := by
    intro a b
    have := hcyc
    exact (IsCyclic.commGroup (α := Gal(L/K))).mul_comm a b
  induction J using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => intro h; exact absurd rfl h
  | h₂ x hx =>
    intro _ _
    refine ⟨⊤, top_ne_bot, ?_⟩
    rw [Ideal.relNorm_top, Ideal.isUnit_iff.mp hx]
  | h₃ a p ha hp ih =>
    intro hpa hsupp
    have hp0 : p ≠ ⊥ := hp.ne_zero
    have h_step_15199 : p.IsMaximal :=
      ((Ideal.prime_iff_isPrime hp0).mp hp).isMaximal hp0
    have hpS : p ∈ S := hsupp p h_step_15199 Ideal.mul_le_left
    obtain ⟨P, _, _, hP⟩ := AuxNs3766.ideal_eq_of_galois_number_field_lem_7 hab h_step_15199 (h_step_5122 p h_step_15199)
      (h_step_34589 p hpS)
    obtain ⟨aux_sym_7615, h_step_8202, h_step_37978⟩ := ih ha (fun Q hQ hle => hsupp Q hQ (le_trans Ideal.mul_le_right hle))
    have hP0 : P ≠ ⊥ := by
      rintro rfl
      rw [Ideal.relNorm_bot] at hP
      exact hp0 hP.symm
    refine ⟨P * aux_sym_7615, mul_ne_zero hP0 h_step_8202, ?_⟩
    rw [map_mul, hP, h_step_37978]

theorem finrank_eq_lem_2 [IsGalois K L] (hcyc : IsCyclic Gal(L/K))
    (hK : ∀ v : InfinitePlace K, v.IsComplex)
    (h_step_5122 : ∀ p : Ideal (𝓞 K), p.IsMaximal → ¬ AuxNs3766.idealDef_114 K L p)
    (S : Finset (Ideal (𝓞 K))) (hS : ∀ p ∈ S, p.IsMaximal)
    (aux_sym_446 : AuxNs3766.AuxNs5869.numberFieldIdealDef_4 K (· ∈ S)) (h_step_34589 : ∀ p ∈ S, AuxNs3766.aux_decl_111 K L p = 1) :
    Module.finrank K L = 1 := by
  obtain ⟨m₀, hm₀, aux_sym_2075, hle⟩ := AuxNs3766.aux_lem_9672 K L hcyc
  have h_step_42720 : m₀ = ⊤ := by
    by_contra h
    obtain ⟨p, hp, hle'⟩ := Ideal.exists_le_maximal m₀ h
    exact h_step_5122 p hp ((aux_sym_2075 p hp).mp hle')
  have h1 := hle ⊤ top_ne_bot (le_of_eq h_step_42720.symm)
  have h_step_45986 : ∀ a : 𝓞 K, a ≠ 0 → AuxNs3766.AuxNs6473 K L ⊤ a := by
    intro a ha
    refine ⟨ha, Submodule.mem_top, ?_⟩
    intro v _
    exact absurd v.2 (not_isReal_iff_isComplex.mpr (hK v.1))
  have hcop : ∀ B : Ideal (𝓞 L), IsCoprime B ((⊤ : Ideal (𝓞 K)).map (algebraMap (𝓞 K) (𝓞 L))) := by
    intro B
    rw [Ideal.map_top, ← Ideal.one_eq_top]
    exact isCoprime_one_right
  have htop : (⊤ : Ideal (𝓞 K)) ≠ ⊥ ∧ IsCoprime (⊤ : Ideal (𝓞 K)) ⊤ := by
    refine ⟨top_ne_bot, ?_⟩
    rw [← Ideal.one_eq_top]
    exact isCoprime_one_right
  have h2 : AuxNs3766.idealCardDef_2 K L ⊤ ≤ 1 := by
    unfold AuxNs3766.idealCardDef_2
    have key : ∀ I : AuxNs3766.auxDef_7421 K ⊤, AuxNs3766.idealAlgHomDef K L ⊤ I.1 ⊤ := by
      intro I
      obtain ⟨J, a, b, ha, hb, aux_sym_5952, heq, hsupp⟩ := aux_sym_446 I.1 I.2.1
      obtain ⟨B, hB0, hB⟩ := ideal_le_of_galois_finset_lem hcyc h_step_5122 S h_step_34589 J aux_sym_5952 hsupp
      refine ⟨a, b, ⊤, B, h_step_45986 a ha, h_step_45986 b hb, top_ne_bot, hB0, hcop ⊤, hcop B, ?_⟩
      rw [Ideal.relNorm_top, hB, Ideal.mul_top (Ideal.span {a}), Ideal.mul_top (Ideal.span {b} * J), heq]
    have hsub : Subsingleton
        (Quot fun I J : AuxNs3766.auxDef_7421 K ⊤ => AuxNs3766.idealAlgHomDef K L ⊤ I.1 J.1) := by
      constructor
      intro x y
      induction x using Quot.ind with
      | mk I =>
        induction y using Quot.ind with
        | mk J =>
          have e1 : Quot.mk _ I = Quot.mk (fun I J : AuxNs3766.auxDef_7421 K ⊤ => AuxNs3766.idealAlgHomDef K L ⊤ I.1 J.1)
              ⟨⊤, htop⟩ := Quot.sound (key I)
          have e2 : Quot.mk _ J = Quot.mk (fun I J : AuxNs3766.auxDef_7421 K ⊤ => AuxNs3766.idealAlgHomDef K L ⊤ I.1 J.1)
              ⟨⊤, htop⟩ := Quot.sound (key J)
          rw [e1, e2]
    have : Finite
        (Quot fun I J : AuxNs3766.auxDef_7421 K ⊤ => AuxNs3766.idealAlgHomDef K L ⊤ I.1 J.1) :=
      Finite.of_subsingleton
    exact Finite.card_le_one_iff_subsingleton.mpr hsub
  have h3 := Module.finrank_pos (R := K) (M := L)
  omega

end

end AuxNs288.AuxNs3937.AuxNs1215
