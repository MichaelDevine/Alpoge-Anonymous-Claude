import Mathlib
import Proofs.CoreArithmetic.DeductionSum608
import Proofs.CoreArithmetic.DeductionCoreArithmetic1248
import Proofs.CoreArithmetic.DeductionCardEq606
import Proofs.CoreArithmetic.DeductionCoreArithmeticNs104
import Proofs.CoreArithmetic.DeductionCardEq238

namespace Deduction

namespace ArtinGaloisNs1706

namespace CoreArithmeticNs1882

variable {A : Type*} [AddCommGroup A]

private lemma card_iff_lem_16 (G : Type*) [AddCommGroup G] :
    Nat.card G = 0 ↔ ¬ Finite G := by
  constructor
  · intro h hG
    have := Nat.card_pos (α := G)
    omega
  · intro h
    have := not_finite_iff_infinite.mp h
    exact Nat.card_eq_zero_of_infinite

theorem core_arithmetic_iff_lem_316 (σ : AddMonoid.End A) (n : ℕ) (hσ : σ ^ n = 1) (H : AddSubgroup A)
    [H.FiniteIndex] (h_step_hyp_26572 : AddMonoid.End H) (h_mem_hyp_1098 : ∀ h : H, (h_step_hyp_26572 h : A) = σ h) :
    (IsCoreArithmeticEqPred2728 h_step_hyp_26572 n ↔ IsCoreArithmeticEqPred2728 σ n) ∧ cardDef_8 h_step_hyp_26572 n = cardDef_8 σ n := by
  have hle : H ≤ H.comap σ := by
    intro x hx
    have := (h_step_hyp_26572 ⟨x, hx⟩).2
    rw [h_mem_hyp_1098] at this
    exact this
  let h_eq_hyp_4952 : AddMonoid.End (A ⧸ H) := QuotientAddGroup.map H H σ hle
  have h_step_hyp_21060 : ∀ a : A, h_eq_hyp_4952 (QuotientAddGroup.mk a) = QuotientAddGroup.mk (σ a) := fun a => rfl
  have h_step_hyp_46732 : Function.Semiconj (QuotientAddGroup.mk : A → A ⧸ H) σ h_eq_hyp_4952 :=
    fun a => (h_step_hyp_21060 a).symm
  have h_step_hyp_19032 : Function.Semiconj (Subtype.val : H → A) h_step_hyp_26572 σ := fun h => h_mem_hyp_1098 h
  have hQ : h_eq_hyp_4952 ^ n = 1 := by
    ext x
    induction x using QuotientAddGroup.induction_on with
    | H a =>
      show (⇑(h_eq_hyp_4952 ^ n)) (QuotientAddGroup.mk a) = QuotientAddGroup.mk a
      rw [AddMonoid.End.coe_pow, ← (h_step_hyp_46732.iterate_right n) a, ← AddMonoid.End.coe_pow, hσ]
      rfl
  have h_le_hyp_10888 : h_step_hyp_26572 ^ n = 1 := by
    ext h
    show ((⇑(h_step_hyp_26572 ^ n)) h : A) = h
    rw [AddMonoid.End.coe_pow, (h_step_hyp_19032.iterate_right n) h, ← AddMonoid.End.coe_pow, hσ]
    rfl
  have h_step_hyp_56470 : Function.Exact H.subtype (QuotientAddGroup.mk' H) := by
    intro y
    simp [QuotientAddGroup.eq_zero_iff]
  have hinj : Function.Injective H.subtype := Subtype.val_injective
  have hsurj : Function.Surjective (QuotientAddGroup.mk' H) := QuotientAddGroup.mk'_surjective H
  have hfσ : ∀ a : H, H.subtype (h_step_hyp_26572 a) = σ (H.subtype a) := fun a => h_mem_hyp_1098 a
  have h_step_hyp_31686 : ∀ b : A, QuotientAddGroup.mk' H (σ b) = h_eq_hyp_4952 (QuotientAddGroup.mk' H b) := fun b => rfl
  obtain ⟨h_finite_hyp_12, hQq⟩ := core_arithmetic_eq_lem_13598 h_eq_hyp_4952 n hQ
  obtain ⟨h_ne_zero_hyp_604, h_step_hyp_9322⟩ := h_finite_hyp_12
  obtain ⟨f₀, f₁, f₂, f₃, f₄, f₅, e₀, e₁, e₂, e₃, e₄, e₅⟩ :=
    core_arithmetic_exists_of_inj_surj_lem h_step_hyp_26572 σ h_eq_hyp_4952 n H.subtype (QuotientAddGroup.mk' H) hinj hsurj h_step_hyp_56470 hfσ h_step_hyp_31686 h_le_hyp_10888 hσ hQ
  have ex := core_arithmetic_prop_of_inj_surj_lem h_step_hyp_26572 σ h_eq_hyp_4952 n H.subtype (QuotientAddGroup.mk' H) hinj hsurj h_step_hyp_56470 hfσ h_step_hyp_31686
    h_le_hyp_10888 hσ hQ
  have i0 : Finite (CardStruct h_step_hyp_26572 n) ↔ Finite (CardStruct σ n) := by
    constructor
    · intro h
      exact core_arithmetic_finite_lem_12 f₀ f₁ e₀
    · intro h
      exact core_arithmetic_finite_lem_12 f₅ f₀ e₅
  have core_arithmetic_le_lem_4728 : Finite (CoreArithmeticStruct458 h_step_hyp_26572 n) ↔ Finite (CoreArithmeticStruct458 σ n) := by
    constructor
    · intro h
      exact core_arithmetic_finite_lem_12 f₃ f₄ e₃
    · intro h
      exact core_arithmetic_finite_lem_12 f₂ f₃ e₂
  have iff : IsCoreArithmeticEqPred2728 h_step_hyp_26572 n ↔ IsCoreArithmeticEqPred2728 σ n := by
    unfold IsCoreArithmeticEqPred2728
    rw [i0, core_arithmetic_le_lem_4728]
  refine ⟨iff, ?_⟩
  by_cases hfin : IsCoreArithmeticEqPred2728 h_step_hyp_26572 n
  · obtain ⟨_, heq⟩ := ex.1 hfin ⟨h_ne_zero_hyp_604, h_step_hyp_9322⟩
    rw [heq, hQq, mul_one]
  · have h_prod_hyp_16 : ¬ IsCoreArithmeticEqPred2728 σ n := fun h => hfin (iff.mpr h)
    unfold IsCoreArithmeticEqPred2728 at hfin h_prod_hyp_16
    unfold cardDef_8
    by_cases h0 : Finite (CardStruct h_step_hyp_26572 n)
    · have h1 : ¬ Finite (CoreArithmeticStruct458 h_step_hyp_26572 n) := fun h => hfin ⟨h0, h⟩
      have h_eq_hyp_8490 : ¬ Finite (CoreArithmeticStruct458 σ n) := fun h => h1 (core_arithmetic_le_lem_4728.mpr h)
      rw [(card_iff_lem_16 _).mpr h1, (card_iff_lem_16 _).mpr h_eq_hyp_8490]
      simp
    · have h_deriv_hyp_28 : ¬ Finite (CardStruct σ n) := fun h => h0 (i0.mpr h)
      rw [(card_iff_lem_16 _).mpr h0, (card_iff_lem_16 _).mpr h_deriv_hyp_28]
      simp

end CoreArithmeticNs1882

end ArtinGaloisNs1706

end Deduction
