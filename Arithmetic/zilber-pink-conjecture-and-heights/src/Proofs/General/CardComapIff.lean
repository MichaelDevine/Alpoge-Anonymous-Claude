import Mathlib
import Proofs.Finset.FinsetCardSum87
import Proofs.General.CardEq5
import Proofs.General.CardEq2
import Proofs.Finset.FinsetSumDefs3
import Proofs.General.CardEq3

namespace AuxNs288

namespace AuxNs3766

namespace AuxNs3193

variable {A : Type*} [AddCommGroup A]

private lemma card_iff_lem_2 (G : Type*) [AddCommGroup G] :
    Nat.card G = 0 ↔ ¬ Finite G := by
  constructor
  · intro h hG
    have := Nat.card_pos (α := G)
    omega
  · intro h
    have := not_finite_iff_infinite.mp h
    exact Nat.card_eq_zero_of_infinite

theorem aux_iff_lem_559 (σ : AddMonoid.End A) (n : ℕ) (hσ : σ ^ n = 1) (H : AddSubgroup A)
    [H.FiniteIndex] (h_step_23502 : AddMonoid.End H) (h_step_13608 : ∀ h : H, (h_step_23502 h : A) = σ h) :
    (auxDef_12612 h_step_23502 n ↔ auxDef_12612 σ n) ∧ cardDef_7 h_step_23502 n = cardDef_7 σ n := by
  have hle : H ≤ H.comap σ := by
    intro x hx
    have := (h_step_23502 ⟨x, hx⟩).2
    rw [h_step_13608] at this
    exact this
  let h_step_28629 : AddMonoid.End (A ⧸ H) := QuotientAddGroup.map H H σ hle
  have h_step_18640 : ∀ a : A, h_step_28629 (QuotientAddGroup.mk a) = QuotientAddGroup.mk (σ a) := fun a => rfl
  have h_step_41295 : Function.Semiconj (QuotientAddGroup.mk : A → A ⧸ H) σ h_step_28629 :=
    fun a => (h_step_18640 a).symm
  have h_step_16834 : Function.Semiconj (Subtype.val : H → A) h_step_23502 σ := fun h => h_step_13608 h
  have hQ : h_step_28629 ^ n = 1 := by
    ext x
    induction x using QuotientAddGroup.induction_on with
    | H a =>
      show (⇑(h_step_28629 ^ n)) (QuotientAddGroup.mk a) = QuotientAddGroup.mk a
      rw [AddMonoid.End.coe_pow, ← (h_step_41295.iterate_right n) a, ← AddMonoid.End.coe_pow, hσ]
      rfl
  have h_step_38948 : h_step_23502 ^ n = 1 := by
    ext h
    show ((⇑(h_step_23502 ^ n)) h : A) = h
    rw [AddMonoid.End.coe_pow, (h_step_16834.iterate_right n) h, ← AddMonoid.End.coe_pow, hσ]
    rfl
  have h_step_49974 : Function.Exact H.subtype (QuotientAddGroup.mk' H) := by
    intro y
    simp [QuotientAddGroup.eq_zero_iff]
  have hinj : Function.Injective H.subtype := Subtype.val_injective
  have hsurj : Function.Surjective (QuotientAddGroup.mk' H) := QuotientAddGroup.mk'_surjective H
  have hfσ : ∀ a : H, H.subtype (h_step_23502 a) = σ (H.subtype a) := fun a => h_step_13608 a
  have h_step_27942 : ∀ b : A, QuotientAddGroup.mk' H (σ b) = h_step_28629 (QuotientAddGroup.mk' H b) := fun b => rfl
  obtain ⟨h_step_2767, hQq⟩ := aux_eq_lem_8756 h_step_28629 n hQ
  obtain ⟨h_step_17208, h_step_8187⟩ := h_step_2767
  obtain ⟨f₀, f₁, f₂, f₃, f₄, f₅, e₀, e₁, e₂, e₃, e₄, e₅⟩ :=
    aux_exists_lem_140 h_step_23502 σ h_step_28629 n H.subtype (QuotientAddGroup.mk' H) hinj hsurj h_step_49974 hfσ h_step_27942 h_step_38948 hσ hQ
  have ex := aux_eq_lem_7582 h_step_23502 σ h_step_28629 n H.subtype (QuotientAddGroup.mk' H) hinj hsurj h_step_49974 hfσ h_step_27942
    h_step_38948 hσ hQ
  have i0 : Finite (auxDef_6 h_step_23502 n) ↔ Finite (auxDef_6 σ n) := by
    constructor
    · intro h
      exact aux_lem_30263 f₀ f₁ e₀
    · intro h
      exact aux_lem_30263 f₅ f₀ e₅
  have aux_sym_7635 : Finite (auxDef_12638 h_step_23502 n) ↔ Finite (auxDef_12638 σ n) := by
    constructor
    · intro h
      exact aux_lem_30263 f₃ f₄ e₃
    · intro h
      exact aux_lem_30263 f₂ f₃ e₂
  have iff : auxDef_12612 h_step_23502 n ↔ auxDef_12612 σ n := by
    unfold auxDef_12612
    rw [i0, aux_sym_7635]
  refine ⟨iff, ?_⟩
  by_cases hfin : auxDef_12612 h_step_23502 n
  · obtain ⟨_, heq⟩ := ex.1 hfin ⟨h_step_17208, h_step_8187⟩
    rw [heq, hQq, mul_one]
  · have h_step_30417 : ¬ auxDef_12612 σ n := fun h => hfin (iff.mpr h)
    unfold auxDef_12612 at hfin h_step_30417
    unfold cardDef_7
    by_cases h0 : Finite (auxDef_6 h_step_23502 n)
    · have h1 : ¬ Finite (auxDef_12638 h_step_23502 n) := fun h => hfin ⟨h0, h⟩
      have h_step_48525 : ¬ Finite (auxDef_12638 σ n) := fun h => h1 (aux_sym_7635.mpr h)
      rw [(card_iff_lem_2 _).mpr h1, (card_iff_lem_2 _).mpr h_step_48525]
      simp
    · have h_step_51736 : ¬ Finite (auxDef_6 σ n) := fun h => h0 (i0.mpr h)
      rw [(card_iff_lem_2 _).mpr h0, (card_iff_lem_2 _).mpr h_step_51736]
      simp

end AuxNs3193

end AuxNs3766

end AuxNs288
