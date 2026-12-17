import Mathlib
import Proofs.ZetaAndIdealCharacterConditions
import Proofs.Galois.GaloisNumberFieldPlace15
import Proofs.Galois.GaloisNumberFieldIdeal10
import Proofs.NumberField.NumberFieldPlaceIdeal13
import Proofs.NumberField.NumberFieldPlaceIdealEq24
import Proofs.NumberField.NumberFieldPlaceIdeal17

namespace AuxNs288.AuxNs3937

open NumberField NumberField.InfinitePlace Complex

noncomputable section

private theorem eq_of_number_field_ideal_lem_2 {L : Type} [Field L] [NumberField L] (c : aux_sym_851 L)
    (I : Ideal (𝓞 L)) (n : ℕ) : c.toFun (I ^ n) = c.toFun I ^ n := by
  induction n with
  | zero => simp [Ideal.one_eq_top, c.map_top]
  | succ n ih => rw [pow_succ, c.map_mul, ih, pow_succ]

private theorem place_mem_of_galois_number_field_lem {K K' : Type} [Field K] [NumberField K] [Field K']
    [NumberField K'] [Algebra K K'] [IsGalois K K'] (Q : Ideal (𝓞 K')) [Q.IsMaximal]
    (σ : Gal(K'/K)) (hσ : IsArithFrobAt (𝓞 K) σ Q) :
    σ ^ Q.inertiaDeg (𝓞 K) ∈ Q.inertia Gal(K'/K) := by
  set q := Nat.card (𝓞 K ⧸ Q.under (𝓞 K))
  have hk : ∀ (k : ℕ) (x : 𝓞 K'),
      Ideal.Quotient.mk Q ((σ ^ k) • x) = (Ideal.Quotient.mk Q x) ^ (q ^ k) := by
    intro k
    induction k with
    | zero => intro x; simp
    | succ k ih =>
      intro x
      have h1 : Ideal.Quotient.mk Q (σ • x) = (Ideal.Quotient.mk Q x) ^ q := hσ.mk_apply x
      rw [pow_succ, mul_smul, ih, h1, ← pow_mul, pow_succ, mul_comm]
  have hcard : q ^ Q.inertiaDeg (𝓞 K) = Nat.card (𝓞 K' ⧸ Q) := by
    have := Ideal.cardQuot_pow_inertiaDeg (Q.under (𝓞 K)) Q
    simpa [Submodule.cardQuot_apply] using this
  rw [Ideal.mem_inertia]
  intro x
  rw [← Ideal.Quotient.eq, hk, hcard]
  let _ : Field (𝓞 K' ⧸ Q) := Ideal.Quotient.field Q
  let _ : Fintype (𝓞 K' ⧸ Q) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, FiniteField.pow_card]

variable {K K' : Type} [Field K] [NumberField K] [Field K'] [NumberField K'] [Algebra K K']
  [IsGalois K K']

theorem of_ideal_complex_lem (hr : galoisNumberFieldPlaceDef) (hhk : numberFieldComplexDerivDef_4)
    (hab : ∀ a b : Gal(K'/K), a * b = b * a) (c : aux_sym_851 K) (c' : aux_sym_851 K')
    (hc' : ∀ I : Ideal (𝓞 K'), c'.toFun I = c.toFun (Ideal.relNorm (𝓞 K) I))
    (χ : Gal(K'/K) →* ℂˣ) (a : Ideal (𝓞 K)) (ha : a ≠ ⊥)
    (h : ∀ p : Ideal (𝓞 K), p.IsMaximal → ¬ a ≤ p →
      c.toFun p * (AuxNs4586.aux_sym_857 hr χ).toFun p = 1) :
    c'.aux_sym_72 := by
  classical
  set a' : Ideal (𝓞 K') := a.map (algebraMap (𝓞 K) (𝓞 K')) with h_step_10003
  have ha' : a' ≠ ⊥ := by
    rw [h_step_10003, Ne, Ideal.map_eq_bot_iff_of_injective (FaithfulSMul.algebraMap_injective _ _)]
    exact ha
  have h_step_43093 : ∀ Q : Ideal (𝓞 K'), Q.IsMaximal → ¬ a' ≤ Q →
      c'.toFun Q = (aux_sym_851.aux_sym_62 K').toFun Q := by
    intro Q hQ hnot
    have aux_sym_6589 : ¬ a ≤ Q.under (𝓞 K) := fun hle => hnot (Ideal.map_le_iff_le_comap.mpr hle)
    obtain ⟨σ, hσ⟩ := IsArithFrobAt.exists_of_isInvariant (𝓞 K) Gal(K'/K) Q
    have hrec := (hr K K' χ).choose_spec.1 Q σ hσ
    have hmul := h (Q.under (𝓞 K)) inferInstance aux_sym_6589
    have hrc : (AuxNs4586.aux_sym_857 hr χ).toFun (Q.under (𝓞 K)) =
        (hr K K' χ).choose.toFun (Q.under (𝓞 K)) := rfl
    rw [hrc, hrec] at hmul
    split_ifs at hmul with aux_sym_7472
    · have hχ := aux_sym_7472 _ (place_mem_of_galois_number_field_lem Q σ hσ)
      have h2 : ((χ σ : ℂˣ) : ℂ) ^ Q.inertiaDeg (𝓞 K) = 1 := by
        rw [← Units.val_pow_eq_pow_val, ← map_pow, hχ, Units.val_one]
      have h3 : c.toFun (Q.under (𝓞 K)) ^ Q.inertiaDeg (𝓞 K) *
          ((χ σ : ℂˣ) : ℂ) ^ Q.inertiaDeg (𝓞 K) = 1 := by
        rw [← mul_pow, hmul, one_pow]
      rw [h2, mul_one] at h3
      rw [hc', Ideal.relNorm_eq_pow_of_isMaximal Q (Q.under (𝓞 K)), eq_of_number_field_ideal_lem_2, h3]
      rfl
    · simp at hmul
  exact (iff_of_ideal_lem_3 hhk a' ha' h_step_43093).mpr aux_sym_851.aux_lem_25098

end

end AuxNs288.AuxNs3937
