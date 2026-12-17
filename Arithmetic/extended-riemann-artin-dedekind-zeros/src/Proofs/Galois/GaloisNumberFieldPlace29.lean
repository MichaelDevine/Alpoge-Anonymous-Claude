import Mathlib
import Proofs.ZetaAndIdealCharacterConditions
import Proofs.Galois.GaloisNumberFieldPlace30

namespace AuxNs288

namespace AuxNs3766

namespace aux_sym_28

open NumberField NumberField.InfinitePlace Filter Topology

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M] {m : Ideal (𝓞 K)}

theorem of_complex_lem_188 (hm : m ≠ ⊥) [Finite (aux_sym_5508 K M m)] (χ : aux_sym_5508 K M m →* ℂˣ)
    (hχ : χ ≠ 1) : ¬ (aux_sym_10301 hm χ).aux_sym_72 := by
  intro hP
  obtain ⟨x, hx⟩ := DFunLike.ne_iff.mp hχ
  obtain ⟨I, hI, rfl⟩ := ideal_ne_lem_13 x
  have h := hP I hI.1 hI.2
  change auxDef_113 χ I = 1 at h
  rw [auxDef_113, dif_pos hI] at h
  apply hx
  rw [MonoidHom.one_apply]
  exact Units.val_eq_one.mp h

open scoped Classical in
theorem complex_card_lem (hm : m ≠ ⊥) [Finite (aux_sym_5508 K M m)] (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (k : ℕ)
    (hk : 1 ≤ k) :
    ∑ᶠ χ : aux_sym_5508 K M m →* ℂˣ, (aux_sym_10301 hm χ).toFun v.asIdeal ^ k =
      if IsCoprime v.asIdeal m ∧ idealAlgHomDef K M m (v.asIdeal ^ k) ⊤ then
        (Nat.card (aux_sym_5508 K M m) : ℂ) else 0 := by
  have := aux_lem_20153 K M m
  have aux_sym_5406 : ∀ (χ : aux_sym_5508 K M m →* ℂˣ) (n : ℕ),
      auxDef_113 χ (v.asIdeal ^ n) = auxDef_113 χ v.asIdeal ^ n := by
    intro χ n
    induction n with
    | zero => rw [pow_zero, pow_zero, Ideal.one_eq_top, eq_of_complex_lem_465]
    | succ n ih => rw [pow_succ, eq_of_ideal_complex_lem_5, ih, pow_succ]
  by_cases hc : IsCoprime v.asIdeal m
  · have aux_sym_6589 : v.asIdeal ≠ ⊥ := v.ne_bot
    have h_step_10227 : v.asIdeal ^ k ≠ ⊥ := by
      rw [← Ideal.zero_eq_bot] at aux_sym_6589 ⊢
      exact pow_ne_zero k aux_sym_6589
    have h : v.asIdeal ^ k ≠ ⊥ ∧ IsCoprime (v.asIdeal ^ k) m := ⟨h_step_10227, hc.pow_left⟩
    have hs : ∀ χ : aux_sym_5508 K M m →* ℂˣ,
        (aux_sym_10301 hm χ).toFun v.asIdeal ^ k = (χ (idealDef_102 h) : ℂ) := by
      intro χ
      change auxDef_113 χ v.asIdeal ^ k = _
      rw [← aux_sym_5406, auxDef_113, dif_pos h]
    rw [finsum_congr hs, complex_card_eq_lem_10]
    have hiff : idealDef_102 (M := M) h = 1 ↔ idealAlgHomDef K M m (v.asIdeal ^ k) ⊤ := by
      rw [← aux_eq_lem_9076 (M := M) (m := m), iff_of_ideal_lem_42]
    by_cases hr : idealAlgHomDef K M m (v.asIdeal ^ k) ⊤
    · rw [if_pos (hiff.mpr hr), if_pos ⟨hc, hr⟩]
    · rw [if_neg (fun e => hr (hiff.mp e)), if_neg (fun e => hr e.2)]
  · have h0 : ∀ χ : aux_sym_5508 K M m →* ℂˣ, (aux_sym_10301 hm χ).toFun v.asIdeal ^ k = 0 := by
      intro χ
      change auxDef_113 χ v.asIdeal ^ k = 0
      rw [(iff_of_ideal_complex_lem χ _ v.ne_bot).mpr hc, zero_pow (by omega)]
    rw [finsum_congr h0, finsum_zero, if_neg (fun e => hc e.1)]

end aux_sym_28

end AuxNs3766

end AuxNs288
