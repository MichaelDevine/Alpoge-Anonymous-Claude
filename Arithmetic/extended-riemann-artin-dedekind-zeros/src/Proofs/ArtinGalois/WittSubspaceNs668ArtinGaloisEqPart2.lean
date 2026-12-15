import Mathlib
import Proofs.ZetaLSeries.DeductionZetaLseriesEq
import Proofs.ArtinGalois.DeductionPrimesPrimeSpectrumGalois
import Proofs.ArtinGalois.DeductionArtinGalois146
import Proofs.ZetaLSeries.DeductionPrimeSpectrumIdealPart2
import Proofs.ZetaLSeries.DeductionIdealCoeffSum
import Proofs.ZetaLSeries.WittSubspaceNs668ZetaLseriesIdealPart2

namespace Deduction.WittSubspaceNs668

open NumberField NumberField.InfinitePlace Complex

noncomputable section

private theorem artin_galois_eq_of_ideal_lem_94 {L : Type} [Field L] [NumberField L] (c : ZetaLSeriesNs6 L)
    (I : Ideal (𝓞 L)) (n : ℕ) : c.toFun (I ^ n) = c.toFun I ^ n := by
  induction n with
  | zero => simp [Ideal.one_eq_top, c.map_top]
  | succ n ih => rw [pow_succ, c.map_mul, ih, pow_succ]

private theorem artin_galois_mem_of_galois_ideal_lem {K K' : Type} [Field K] [NumberField K] [Field K']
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

theorem artin_galois_prop_of_ideal_lem_10 (hr : InfPlaceGaloisIdealStruct) (hhk : DiffNormStruct)
    (hab : ∀ a b : Gal(K'/K), a * b = b * a) (c : ZetaLSeriesNs6 K) (c' : ZetaLSeriesNs6 K')
    (hc' : ∀ I : Ideal (𝓞 K'), c'.toFun I = c.toFun (Ideal.relNorm (𝓞 K) I))
    (χ : Gal(K'/K) →* ℂˣ) (a : Ideal (𝓞 K)) (ha : a ≠ ⊥)
    (h : ∀ p : Ideal (𝓞 K), p.IsMaximal → ¬ a ≤ p →
      c.toFun p * (ArtinGaloisNs2122.artinGaloisDef_146 hr χ).toFun p = 1) :
    c'.IdealSuppSchemeStruct := by
  classical
  set a' : Ideal (𝓞 K') := a.map (algebraMap (𝓞 K) (𝓞 K')) with h_step_hyp_11394
  have ha' : a' ≠ ⊥ := by
    rw [h_step_hyp_11394, Ne, Ideal.map_eq_bot_iff_of_injective (FaithfulSMul.algebraMap_injective _ _)]
    exact ha
  have h_step_hyp_48690 : ∀ Q : Ideal (𝓞 K'), Q.IsMaximal → ¬ a' ≤ Q →
      c'.toFun Q = (ZetaLSeriesNs6.mvpoly_poly_eq_lem K').toFun Q := by
    intro Q hQ hnot
    have core_arithmetic_eq_lem_15176 : ¬ a ≤ Q.under (𝓞 K) := fun hle => hnot (Ideal.map_le_iff_le_comap.mpr hle)
    obtain ⟨σ, hσ⟩ := IsArithFrobAt.exists_of_isInvariant (𝓞 K) Gal(K'/K) Q
    have hrec := (hr K K' χ).choose_spec.1 Q σ hσ
    have hmul := h (Q.under (𝓞 K)) inferInstance core_arithmetic_eq_lem_15176
    have hrc : (ArtinGaloisNs2122.artinGaloisDef_146 hr χ).toFun (Q.under (𝓞 K)) =
        (hr K K' χ).choose.toFun (Q.under (𝓞 K)) := rfl
    rw [hrc, hrec] at hmul
    split_ifs at hmul with core_arithmetic_prop_lem_2620
    · have hχ := core_arithmetic_prop_lem_2620 _ (artin_galois_mem_of_galois_ideal_lem Q σ hσ)
      have h2 : ((χ σ : ℂˣ) : ℂ) ^ Q.inertiaDeg (𝓞 K) = 1 := by
        rw [← Units.val_pow_eq_pow_val, ← map_pow, hχ, Units.val_one]
      have h3 : c.toFun (Q.under (𝓞 K)) ^ Q.inertiaDeg (𝓞 K) *
          ((χ σ : ℂˣ) : ℂ) ^ Q.inertiaDeg (𝓞 K) = 1 := by
        rw [← mul_pow, hmul, one_pow]
      rw [h2, mul_one] at h3
      rw [hc', Ideal.relNorm_eq_pow_of_isMaximal Q (Q.under (𝓞 K)), artin_galois_eq_of_ideal_lem_94, h3]
      rfl
    · simp at hmul
  exact (zeta_lseries_iff_of_ideal_lem hhk a' ha' h_step_hyp_48690).mpr ZetaLSeriesNs6.ideal_norm_ideal_card_le_lem_6

end

end Deduction.WittSubspaceNs668
