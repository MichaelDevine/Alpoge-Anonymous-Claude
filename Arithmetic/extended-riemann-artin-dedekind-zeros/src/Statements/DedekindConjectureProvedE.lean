import Statements.DedekindConjecture
import Proofs.CoreArithmetic.CoreArithmeticNs2906CoreArithmeticEq

set_option autoImplicit false

namespace ArtinGaloisNs2128

section
open NumberField IntermediateField

theorem dedekind_zeta_eq_lem_2 {A B : Type} [Field A] [NumberField A] [Field B] [NumberField B] (e : A ≃+* B) (s : ℂ) :
    dedekindZeta A s = dedekindZeta B s := by
  let f : 𝓞 A ≃+* 𝓞 B := RingOfIntegers.mapRingEquiv e
  have hn : ∀ I : Ideal (𝓞 A), Ideal.absNorm (I.map (f : 𝓞 A →+* 𝓞 B)) = Ideal.absNorm I := fun I => by
    rw [Ideal.absNorm_apply, Ideal.absNorm_apply, Submodule.cardQuot_apply, Submodule.cardQuot_apply]
    exact (Nat.card_congr (Ideal.quotientEquiv I _ f rfl).toEquiv).symm
  let E : Ideal (𝓞 A) ≃ Ideal (𝓞 B) :=
    { toFun := fun I => I.map (f : 𝓞 A →+* 𝓞 B)
      invFun := fun J => J.comap (f : 𝓞 A →+* 𝓞 B)
      left_inv := fun I => Ideal.comap_map_of_bijective (f : 𝓞 A →+* 𝓞 B) f.bijective
      right_inv := fun J => Ideal.map_comap_of_surjective (f : 𝓞 A →+* 𝓞 B) f.surjective J }
  have hc : ∀ n : ℕ, Nat.card {I : Ideal (𝓞 A) // Ideal.absNorm I = n} =
      Nat.card {J : Ideal (𝓞 B) // Ideal.absNorm J = n} := fun n =>
    Nat.card_congr (Equiv.subtypeEquiv E fun I => by
      change _ ↔ Ideal.absNorm (I.map (f : 𝓞 A →+* 𝓞 B)) = n
      rw [hn])
  unfold dedekindZeta
  simp only [hc]

theorem artin_galois_prop_of_dedekind_zeta_galois_lem
    (H : ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (K M : IntermediateField ℚ L),
      ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ ∀ s : ℂ, 1 < s.re → g s * (dedekindZeta K s * dedekindZeta M s) = dedekindZeta ↥(K ⊔ M) s * dedekindZeta ↥(K ⊓ M) s) :
    DedekindConjecture.Compositum := by
  intro K M _ _ _ _
  let N : IntermediateField ℚ (AlgebraicClosure ℚ) := normalClosure ℚ ↥(K ⊔ M) (AlgebraicClosure ℚ)
  haveI : FiniteDimensional ℚ ↥(K ⊔ M) := NumberField.to_finiteDimensional
  haveI : FiniteDimensional ℚ N := normalClosure.is_finiteDimensional ℚ ↥(K ⊔ M) (AlgebraicClosure ℚ)
  haveI : NumberField N := ⟨⟩
  haveI : Normal ℚ N := normalClosure.normal ℚ ↥(K ⊔ M) (AlgebraicClosure ℚ)
  haveI : IsGalois ℚ N := ⟨⟩
  have hN : K ⊔ M ≤ N := le_normalClosure _
  have hK : K ≤ N := le_sup_left.trans hN
  have hM : M ≤ N := le_sup_right.trans hN
  obtain ⟨g, hg, h⟩ := H N (restrict hK) (restrict hM)
  refine ⟨g, hg, fun s hs => ?_⟩
  have hs1 : lift (restrict hK ⊔ restrict hM) = K ⊔ M := by rw [lift_sup, lift_restrict, lift_restrict]
  have det_eq_lem_132 : lift (restrict hK ⊓ restrict hM) = K ⊓ M := by rw [lift_inf, lift_restrict, lift_restrict]
  rw [dedekind_zeta_eq_lem_2 (restrict_algEquiv hK).toRingEquiv s, dedekind_zeta_eq_lem_2 (restrict_algEquiv hM).toRingEquiv s,
    ← dedekind_zeta_eq_lem_2 ((liftAlgEquiv _).trans (equivOfEq hs1)).toRingEquiv s,
    ← dedekind_zeta_eq_lem_2 ((liftAlgEquiv _).trans (equivOfEq det_eq_lem_132)).toRingEquiv s]
  exact h s hs

theorem artin_galois_prop_of_dedekind_zeta_galois_lem_2
    (H : ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (K M : Subfield L),
      ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ ∀ s : ℂ, 1 < s.re → g s * (dedekindZeta K s * dedekindZeta M s) = dedekindZeta ↥(K ⊔ M) s * dedekindZeta ↥(K ⊓ M) s) :
    DedekindConjecture.Compositum := by
  refine artin_galois_prop_of_dedekind_zeta_galois_lem fun L _ _ _ K M => ?_
  obtain ⟨g, hg, h⟩ := H L K.toSubfield M.toSubfield
  refine ⟨g, hg, fun s hs => ?_⟩
  have e := h s hs
  rw [← dedekind_zeta_eq_lem_2 (RingEquiv.subfieldCongr (sup_toSubfield K M)) s,
    ← dedekind_zeta_eq_lem_2 (RingEquiv.subfieldCongr (inf_toSubfield K M)) s] at e
  exact e

theorem artin_galois_prop_of_dedekind_zeta_diff_lem
    (H : ∀ (K M : IntermediateField ℚ ℂ) [NumberField K] [NumberField M] [NumberField ↥(K ⊔ M)]
      [NumberField ↥(K ⊓ M)],
      ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ ∀ s : ℂ, 1 < s.re → g s * (dedekindZeta K s * dedekindZeta M s) = dedekindZeta ↥(K ⊔ M) s * dedekindZeta ↥(K ⊓ M) s) :
    DedekindConjecture.Compositum := by
  intro K M _ _ _ _
  let φ : AlgebraicClosure ℚ →ₐ[ℚ] ℂ := IsAlgClosed.lift
  let eK := (K.equivMap φ).toRingEquiv
  let core_arithmetic_le_lem_5014 := (M.equivMap φ).toRingEquiv
  let coreArithmeticDef_1410 := (((K ⊔ M).equivMap φ).trans (equivOfEq (IntermediateField.map_sup K M φ))).toRingEquiv
  let combinatoricsGraphDef_556 := (((K ⊓ M).equivMap φ).trans (equivOfEq (IntermediateField.map_inf K M φ))).toRingEquiv
  haveI := NumberField.of_ringEquiv _ _ eK
  haveI := NumberField.of_ringEquiv _ _ core_arithmetic_le_lem_5014
  haveI := NumberField.of_ringEquiv _ _ coreArithmeticDef_1410
  haveI := NumberField.of_ringEquiv _ _ combinatoricsGraphDef_556
  obtain ⟨g, hg, h⟩ := H (K.map φ) (M.map φ)
  refine ⟨g, hg, fun s hs => ?_⟩
  rw [dedekind_zeta_eq_lem_2 eK s, dedekind_zeta_eq_lem_2 core_arithmetic_le_lem_5014 s, dedekind_zeta_eq_lem_2 coreArithmeticDef_1410 s, dedekind_zeta_eq_lem_2 combinatoricsGraphDef_556 s]
  exact h s hs

end

theorem conjecture_proved_entry : DedekindConjecture.Compositum := by
  first
  | (refine artin_galois_prop_of_dedekind_zeta_galois_lem fun L _ _ _ K M => ?_
     obtain ⟨g, hg, h⟩ := ArtinDedekindLSeries.CoreArithmeticNs2906.core_arithmetic_eq_lem_9474 L K M
     refine ⟨g, hg, fun s hs => ?_⟩
     have e := h s hs
     first
        | exact e
        | exact e.symm
        | linear_combination e
        | linear_combination -e
        | simpa [mul_comm, mul_left_comm, mul_assoc] using e
        | simpa [mul_comm, mul_left_comm, mul_assoc] using e.symm)
  | (refine artin_galois_prop_of_dedekind_zeta_galois_lem fun L _ _ _ K M => ?_
     obtain ⟨g, hg, h⟩ := ArtinDedekindLSeries.CoreArithmeticNs2906.core_arithmetic_eq_lem_9474 ℚ L K M
     refine ⟨g, hg, fun s hs => ?_⟩
     have e := h s hs
     first
        | exact e
        | exact e.symm
        | linear_combination e
        | linear_combination -e
        | simpa [mul_comm, mul_left_comm, mul_assoc] using e
        | simpa [mul_comm, mul_left_comm, mul_assoc] using e.symm)
  | (refine artin_galois_prop_of_dedekind_zeta_galois_lem fun L _ _ _ K M => ?_
     obtain ⟨g, hg, h⟩ := ArtinDedekindLSeries.CoreArithmeticNs2906.core_arithmetic_eq_lem_9474 L ℚ K M
     refine ⟨g, hg, fun s hs => ?_⟩
     have e := h s hs
     first
        | exact e
        | exact e.symm
        | linear_combination e
        | linear_combination -e
        | simpa [mul_comm, mul_left_comm, mul_assoc] using e
        | simpa [mul_comm, mul_left_comm, mul_assoc] using e.symm)
  | (refine artin_galois_prop_of_dedekind_zeta_galois_lem fun L _ _ _ K M => ?_
     obtain ⟨g, hg, h⟩ := ArtinDedekindLSeries.CoreArithmeticNs2906.core_arithmetic_eq_lem_9474 K M
     refine ⟨g, hg, fun s hs => ?_⟩
     have e := h s hs
     first
        | exact e
        | exact e.symm
        | linear_combination e
        | linear_combination -e
        | simpa [mul_comm, mul_left_comm, mul_assoc] using e
        | simpa [mul_comm, mul_left_comm, mul_assoc] using e.symm)
  | (refine artin_galois_prop_of_dedekind_zeta_galois_lem_2 fun L _ _ _ K M => ?_
     obtain ⟨g, hg, h⟩ := ArtinDedekindLSeries.CoreArithmeticNs2906.core_arithmetic_eq_lem_9474 L K M
     refine ⟨g, hg, fun s hs => ?_⟩
     have e := h s hs
     first
        | exact e
        | exact e.symm
        | linear_combination e
        | linear_combination -e
        | simpa [mul_comm, mul_left_comm, mul_assoc] using e
        | simpa [mul_comm, mul_left_comm, mul_assoc] using e.symm)
  | (refine artin_galois_prop_of_dedekind_zeta_galois_lem_2 fun L _ _ _ K M => ?_
     obtain ⟨g, hg, h⟩ := ArtinDedekindLSeries.CoreArithmeticNs2906.core_arithmetic_eq_lem_9474 K M
     refine ⟨g, hg, fun s hs => ?_⟩
     have e := h s hs
     first
        | exact e
        | exact e.symm
        | linear_combination e
        | linear_combination -e
        | simpa [mul_comm, mul_left_comm, mul_assoc] using e
        | simpa [mul_comm, mul_left_comm, mul_assoc] using e.symm)
  | (refine artin_galois_prop_of_dedekind_zeta_diff_lem fun K M _ _ _ _ => ?_
     obtain ⟨g, hg, h⟩ := ArtinDedekindLSeries.CoreArithmeticNs2906.core_arithmetic_eq_lem_9474 K M
     refine ⟨g, hg, fun s hs => ?_⟩
     have e := h s hs
     first
        | exact e
        | exact e.symm
        | linear_combination e
        | linear_combination -e
        | simpa [mul_comm, mul_left_comm, mul_assoc] using e
        | simpa [mul_comm, mul_left_comm, mul_assoc] using e.symm)
  | exact ArtinDedekindLSeries.CoreArithmeticNs2906.core_arithmetic_eq_lem_9474

end ArtinGaloisNs2128
