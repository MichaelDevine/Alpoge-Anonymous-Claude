import Proofs.NumberField.NumberFieldMvpolyFinset15

noncomputable section
namespace aux_sym_5167.AuxNs409.AuxNs279
open NumberField Height MvPolynomial Module AuxNs2565

namespace AuxNs4225

theorem log_le_lem_384 (F : Type) [Field F] [NumberField F] : 0 ≤ Real.log |(discr F : ℝ)| := by
  apply Real.log_nonneg
  have h : (1 : ℤ) ≤ |discr F| := Int.one_le_abs (discr_ne_zero F)
  exact_mod_cast h

theorem le_of_mvpoly_lem_29 {ι τ F : Type} [Fintype ι] [Field F] [NumberField F] (ρ : ι → MvPolynomial τ F) :
    0 ≤ aux_decl_970 ρ :=
  logHeight_nonneg _

theorem aux_iff_lem_1575 {τ : Type} {P : τ → Prop} (s : Fin 1 ≃ {t : τ // ¬ P t}) (t : τ) :
    P t ↔ t ≠ (s 0).1 := by
  constructor
  · intro h he
    exact (s 0).2 (he ▸ h)
  · intro h
    by_contra hP
    apply h
    have he := s.apply_symm_apply ⟨t, hP⟩
    rw [Subsingleton.elim (s.symm ⟨t, hP⟩) 0] at he
    exact (congrArg Subtype.val he).symm

theorem aux_le_lem_5567 {k U q a b hc hz P L bN bL cN aux_sym_9065 : ℝ} (hc0 : 0 ≤ hc) (h_step_18726 : 0 ≤ hz) (hL : 0 ≤ L)
    (hk : k ≤ U) (aux_sym_4153 : a ≤ 1) (hab : a ≤ b) (hB : bN ≤ bL) (hC : cN ≤ aux_sym_9065) :
    k * hc + (q + 1) * hz + a * (hc + hz) + P + bN * L + cN ≤
      (q + 1 + b) * hz + (U + 1) * hc + P + bL * L + aux_sym_9065 := by
  have h1 : k * hc ≤ U * hc := mul_le_mul_of_nonneg_right hk hc0
  have h2 : a * hc ≤ hc := mul_le_of_le_one_left hc0 aux_sym_4153
  have h3 : a * hz ≤ b * hz := mul_le_mul_of_nonneg_right hab h_step_18726
  have h4 : bN * L ≤ bL * L := mul_le_mul_of_nonneg_right hB hL
  linarith

end AuxNs4225

open AuxNs4225 in
theorem aux_lem_26068 : AuxNs4225 := by
  intro hDE h_step_8360 h_step_39906 h_step_35481 h_step_37681 hUS h_step_37940 h_step_38876 h_step_49295 h_step_2522 aux_sym_3059 h_step_26114 aux_sym_889 𝒟 e B C h_step_16681 n ι τ F _ _ _ _ Λ ρ z aux_sym_8921 h_step_12109 hι hτ hhom hΛ aux_sym_6647
  classical
  obtain ⟨h_step_45540, h_step_41736⟩ := hUS n ι τ F ρ hι hτ hhom
  obtain ⟨j, S, h_step_16336, hmax⟩ := aux_sym_3059 _ F Sum.isLeft (Sum.elim (coeffDef_3 ρ) z) e (auxDef_4517 n)
  obtain ⟨v, aux_sym_6589⟩ := hDE _ F _ _ _ S
  have h_step_18426 : j ≤ auxDef_4517 n := h_step_16336 ▸ S.D.card_le_univ.trans h_step_45540
  have h_step_38400 : auxDef_4517 n ≤ auxDef_12808 e (auxDef_4517 n) j := h_step_2522.1 _ _ _
  have h_step_49349 : ∀ i, aeval (Sum.elim (coeffDef_3 ρ) z) (aux_sym_10631 ρ i) = 0 := fun i =>
    (h_step_37940 ι τ F ρ z 0 i).1.trans (aux_sym_6647 i)
  obtain ⟨htan, h_step_6473⟩ := h_step_26114 _ F Sum.isLeft _ e (auxDef_4517 n) j S v ι (aux_sym_10631 ρ) aux_sym_6589 h_step_16336 hmax h_step_41736 h_step_49349
  have h_step_38659 := (h_step_39906 aux_sym_889 𝒟 e B C h_step_16681 _ F Sum.isLeft (Sum.elim (coeffDef_3 ρ) z) _ S v (Sum.inr '' Λ) aux_sym_6589
    (h_step_12109.imp_right fun h => by rw [h, Set.image_empty]) (h_step_45540.trans h_step_38400) aux_sym_8921
    (by rintro _ ⟨t, ht, rfl⟩; exact hΛ t ht)).resolve_left h_step_6473
  by_cases hz : z = 0
  · left
    rw [hz, logHeight_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (add_nonneg (le_of_mvpoly_lem_29 ρ) (Nat.cast_nonneg _))
  obtain ⟨q, s, hs0, hind, h_step_26873⟩ := h_step_35481 h_step_8360 _ τ F (coeffDef_3 ρ) z _ S v Λ aux_sym_6589 hz
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · left
    have hiso := h_step_37681 _ τ F (coeffDef_3 ρ) z _ S (s 0) (h_step_45540.trans h_step_38400) hs0 (fun t => aux_iff_lem_1575 s t)
    refine hiso.trans (mul_le_mul_of_nonneg_right ?_ (add_nonneg (le_of_mvpoly_lem_29 ρ) (Nat.cast_nonneg _)))
    exact_mod_cast h_step_2522.2.2.1 _ _ (h_step_2522.2.1 e _ j _ h_step_18426)
  · right
    refine ⟨q, fun k => v (.inr (s k.succ)) ∘ .inr, hq, ?_, hind, ?_⟩
    · intro k i
      have h_step_31574 : Sum.inr (s k.succ).1 ∉ S.D := (s k.succ).2
      have h_step_20501 := (h_step_8360 _ F Sum.isLeft _ _ S v aux_sym_6589).1 _ h_step_31574 rfl
      have h := (h_step_37940 ι τ F ρ z (v (.inr (s k.succ))) i).2 (fun k' => h_step_20501 _ rfl)
      rw [htan _ h_step_31574 rfl i] at h
      exact h.symm
    · have aux_sym_6822 := h_step_49295 _ τ F (coeffDef_3 ρ) z S.D q s
      obtain ⟨h1, h2, h3⟩ := h_step_38876 _ τ F (coeffDef_3 ρ) z Λ
      rw [Fintype.sum_bool, h1, h2, h3] at h_step_38659
      refine h_step_26873.trans (h_step_38659.trans ?_)
      have hκ : (Fintype.card (Σ i, (ρ i).support) : ℝ) ≤ auxDef_4517 n := by
        rw [Fintype.card_sum] at h_step_45540
        exact_mod_cast (Nat.le_add_right _ _).trans h_step_45540
      have hnN : (n : ℝ) ≤ auxDef_12808 e (auxDef_4517 n) j := by
        exact_mod_cast (Nat.le_add_right n 3).trans ((h_step_2522.2.2.2.2 n).trans h_step_38400)
      have hab : (1 / (auxDef_12808 e (auxDef_4517 n) j + 1) : ℝ) ≤ 1 / (n + 1) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      have aux_sym_4153 : (1 / (auxDef_12808 e (auxDef_4517 n) j + 1) : ℝ) ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith [(Nat.cast_nonneg (auxDef_12808 e (auxDef_4517 n) j) : (0 : ℝ) ≤ _)]
      have hB : (B (auxDef_12808 e (auxDef_4517 n) j) (finrank ℚ F) : ℝ) ≤ lift e B n (finrank ℚ F) := by
        exact_mod_cast h_step_2522.2.2.2.1 e B n _ j h_step_18426
      have hC : (C (auxDef_12808 e (auxDef_4517 n) j) (finrank ℚ F) : ℝ) ≤ lift e C n (finrank ℚ F) := by
        exact_mod_cast h_step_2522.2.2.2.1 e C n _ j h_step_18426
      have key := aux_le_lem_5567 (q := q) (P := numberFieldIdealLogDef_6 (fun _ => ()) Λ z) (logHeight_nonneg (coeffDef_3 ρ))
        (logHeight_nonneg z) (log_le_lem_384 F) hκ aux_sym_4153 hab hB hC
      have hc : logHeight (coeffDef_3 ρ) = aux_decl_970 ρ := rfl
      rw [hc] at key aux_sym_6822 ⊢
      linarith

end aux_sym_5167.AuxNs409.AuxNs279
