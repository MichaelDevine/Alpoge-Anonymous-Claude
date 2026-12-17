import Mathlib
import Proofs.ZetaAndIdealCharacterConditions
import Proofs.Galois.GaloisNumberFieldPlace40
import Proofs.Galois.GaloisNumberFieldPlaceEq30
import Proofs.Galois.GaloisIntermediateFieldNumberFieldLe13
import Proofs.Galois.GaloisNumberFieldPlaceEq37

namespace AuxNs288

namespace AuxNs3766

open NumberField NumberField.InfinitePlace

noncomputable section

theorem intermediate_field_ideal_iff_of_galois_lem {K M : Type} [Field K] [NumberField K] [Field M]
    [NumberField M] [Algebra K M] [IsGalois K M] (hab : ∀ a b : Gal(M/K), a * b = b * a)
    (D : Subgroup Gal(M/K)) {p : Ideal (𝓞 K)} (hp : p.IsMaximal) (h_step_5122 : ¬ idealDef_114 K M p) :
    aux_decl_111 K M p ∈ D ↔ ∃ P : Ideal (𝓞 (IntermediateField.fixedField D)), P.IsMaximal ∧
      Ideal.relNorm (𝓞 K) P = p := by
  set F := IntermediateField.fixedField D with h_step_29193
  constructor
  · intro hF
    obtain ⟨P', h_step_50271, h_step_7620⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 M) p
    have hP' : P'.under (𝓞 K) = p := (Ideal.over_def P' p).symm
    obtain ⟨h1, -, -⟩ := intermediate_field_ideal_eq_of_galois_lem hab D hp h_step_5122 hF P' hP'
    exact ⟨P'.under (𝓞 F), Ideal.IsMaximal.under _ P', h1⟩
  · rintro ⟨P, h_step_2512, h_step_43576⟩
    have h_step_32599 : P.under (𝓞 K) = p := by
      have hle : p ≤ P.under (𝓞 K) := by rw [← h_step_43576]; exact Ideal.relNorm_le_comap (𝓞 K) P
      have aux_sym_8036 : P.under (𝓞 K) ≠ ⊤ := (Ideal.IsMaximal.under (𝓞 K) P).ne_top
      exact (hp.eq_of_le aux_sym_8036 hle).symm
    have : P.LiesOver p := ⟨h_step_32599.symm⟩
    have hf : P.inertiaDeg (𝓞 K) = 1 := by
      have h := Ideal.relNorm_eq_pow_of_isMaximal P p
      rw [h_step_43576] at h
      have h2 := congrArg Ideal.absNorm h
      rw [map_pow] at h2
      have hp0 : p ≠ ⊥ :=
        Ring.ne_bot_of_isMaximal_of_not_isField hp (RingOfIntegers.not_isField K)
      have aux_sym_1561 : 2 ≤ Ideal.absNorm p := by
        have a0 : Ideal.absNorm p ≠ 0 := fun h => hp0 (Ideal.absNorm_eq_zero_iff.mp h)
        have a1 : Ideal.absNorm p ≠ 1 := fun h => hp.ne_top (Ideal.absNorm_eq_one_iff.mp h)
        omega
      exact (Nat.pow_right_injective aux_sym_1561 (by simpa using h2.symm))
    obtain ⟨Q, h_step_39640, h_step_3913⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 M) P
    have hQP : Q.under (𝓞 F) = P := (Ideal.over_def Q P).symm
    have h_step_21179 : Q.under (𝓞 K) = p := by rw [← Ideal.under_under Q (B := 𝓞 F), hQP, h_step_32599]
    have : Q.IsPrime := h_step_39640.isPrime
    obtain ⟨σ, hσ⟩ := IsArithFrobAt.exists_of_isInvariant (𝓞 F) Gal(M/F) Q
    have hτ := of_galois_number_field_lem hab hp h_step_5122 Q h_step_21179
    have hmem := place_mem_of_galois_number_field_lem_2 Q σ hσ (aux_decl_111 K M p) hτ
    rw [hQP, hf, pow_one, eq_of_galois_number_field_lem_9 h_step_5122 Q h_step_21179, Subgroup.mem_bot,
      mul_inv_eq_one] at hmem
    rw [← hmem, ← IntermediateField.fixingSubgroup_fixedField D, ← h_step_29193,
      IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    exact σ.commutes ⟨x, hx⟩

end

end AuxNs3766

end AuxNs288
