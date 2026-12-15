import Mathlib
import Proofs.ZetaLSeries.DeductionZetaLseriesEq
import Proofs.ArtinGalois.DeductionArtinGalois1524

namespace Deduction

namespace ArtinGaloisNs1706

namespace WittSubspaceNs4

open NumberField NumberField.InfinitePlace Filter Topology

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M] {m : Ideal (𝓞 K)}

theorem artin_galois_not_lem_16 (hm : m ≠ ⊥) [Finite (IdealCoprimeStruct K M m)] (χ : IdealCoprimeStruct K M m →* ℂˣ)
    (hχ : χ ≠ 1) : ¬ (artinGaloisDef_1524 hm χ).IdealSuppSchemeStruct := by
  intro hP
  obtain ⟨x, hx⟩ := DFunLike.ne_iff.mp hχ
  obtain ⟨I, hI, rfl⟩ := ideal_coprime_exists_lem_2 x
  have h := hP I hI.1 hI.2
  change zmodDef_4 χ I = 1 at h
  rw [zmodDef_4, dif_pos hI] at h
  apply hx
  rw [MonoidHom.one_apply]
  exact Units.val_eq_one.mp h

open scoped Classical in
theorem ideal_coprime_eq_of_prime_spectrum_sum_lem (hm : m ≠ ⊥) [Finite (IdealCoprimeStruct K M m)] (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (k : ℕ)
    (hk : 1 ≤ k) :
    ∑ᶠ χ : IdealCoprimeStruct K M m →* ℂˣ, (artinGaloisDef_1524 hm χ).toFun v.asIdeal ^ k =
      if IsCoprime v.asIdeal m ∧ IsIdealCoprimeIdealExistsPred K M m (v.asIdeal ^ k) ⊤ then
        (Nat.card (IdealCoprimeStruct K M m) : ℂ) else 0 := by
  have := artin_galois_eq_lem_6314 K M m
  have deriv_coeff_nat_deg_le_lem_6 : ∀ (χ : IdealCoprimeStruct K M m →* ℂˣ) (n : ℕ),
      zmodDef_4 χ (v.asIdeal ^ n) = zmodDef_4 χ v.asIdeal ^ n := by
    intro χ n
    induction n with
    | zero => rw [pow_zero, pow_zero, Ideal.one_eq_top, ideal_eq_lem_216]
    | succ n ih => rw [pow_succ, artin_galois_eq_of_ideal_lem_66, ih, pow_succ]
  by_cases hc : IsCoprime v.asIdeal m
  · have core_arithmetic_eq_lem_15176 : v.asIdeal ≠ ⊥ := v.ne_bot
    have h_step_hyp_11634 : v.asIdeal ^ k ≠ ⊥ := by
      rw [← Ideal.zero_eq_bot] at core_arithmetic_eq_lem_15176 ⊢
      exact pow_ne_zero k core_arithmetic_eq_lem_15176
    have h : v.asIdeal ^ k ≠ ⊥ ∧ IsCoprime (v.asIdeal ^ k) m := ⟨h_step_hyp_11634, hc.pow_left⟩
    have hs : ∀ χ : IdealCoprimeStruct K M m →* ℂˣ,
        (artinGaloisDef_1524 hm χ).toFun v.asIdeal ^ k = (χ (cardIdealCoprimeDef h) : ℂ) := by
      intro χ
      change zmodDef_4 χ v.asIdeal ^ k = _
      rw [← deriv_coeff_nat_deg_le_lem_6, zmodDef_4, dif_pos h]
    rw [finsum_congr hs, card_eq_of_sum_lem_4]
    have hiff : cardIdealCoprimeDef (M := M) h = 1 ↔ IsIdealCoprimeIdealExistsPred K M m (v.asIdeal ^ k) ⊤ := by
      rw [← ideal_coprime_exists_lem (M := M) (m := m), artin_galois_prop_of_ideal_coprime_lem_6]
    by_cases hr : IsIdealCoprimeIdealExistsPred K M m (v.asIdeal ^ k) ⊤
    · rw [if_pos (hiff.mpr hr), if_pos ⟨hc, hr⟩]
    · rw [if_neg (fun e => hr (hiff.mp e)), if_neg (fun e => hr e.2)]
  · have h0 : ∀ χ : IdealCoprimeStruct K M m →* ℂˣ, (artinGaloisDef_1524 hm χ).toFun v.asIdeal ^ k = 0 := by
      intro χ
      change zmodDef_4 χ v.asIdeal ^ k = 0
      rw [(coprime_iff_of_ideal_lem χ _ v.ne_bot).mpr hc, zero_pow (by omega)]
    rw [finsum_congr h0, finsum_zero, if_neg (fun e => hc e.1)]

end WittSubspaceNs4

end ArtinGaloisNs1706

end Deduction
