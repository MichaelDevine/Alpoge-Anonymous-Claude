import Proofs.AbelianHeights.PolynomialRingsNs70MvpolyPoly92

noncomputable section
namespace Arithmetic2.AbelianHeightsStateNs.PolynomialRingsNs70
open NumberField Height MvPolynomial Module WittSubspaceNs424

namespace AbelianHeightsNs346

theorem discr_abs_le_lem_22 (F : Type) [Field F] [NumberField F] : 0 ≤ Real.log |(discr F : ℝ)| := by
  apply Real.log_nonneg
  have h : (1 : ℤ) ≤ |discr F| := Int.one_le_abs (discr_ne_zero F)
  exact_mod_cast h

theorem log_height_le_of_mvpoly_poly_lem {ι τ F : Type} [Fintype ι] [Field F] [NumberField F] (ρ : ι → MvPolynomial τ F) :
    0 ≤ coeffHeight ρ :=
  logHeight_nonneg _

theorem abelian_heights_iff_lem_136 {τ : Type} {P : τ → Prop} (s : Fin 1 ≃ {t : τ // ¬ P t}) (t : τ) :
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

theorem abelian_heights_le_lem_602 {k U q a b hc hz P L bN bL cN artinGaloisDef_1328 : ℝ} (hc0 : 0 ≤ hc) (h_step_hyp_21172 : 0 ≤ hz) (hL : 0 ≤ L)
    (hk : k ≤ U) (polynomial_rings_lt_lem_106 : a ≤ 1) (hab : a ≤ b) (hB : bN ≤ bL) (hC : cN ≤ artinGaloisDef_1328) :
    k * hc + (q + 1) * hz + a * (hc + hz) + P + bN * L + cN ≤
      (q + 1 + b) * hz + (U + 1) * hc + P + bL * L + artinGaloisDef_1328 := by
  have h1 : k * hc ≤ U * hc := mul_le_mul_of_nonneg_right hk hc0
  have h2 : a * hc ≤ hc := mul_le_of_le_one_left hc0 polynomial_rings_lt_lem_106
  have h3 : a * hz ≤ b * hz := mul_le_mul_of_nonneg_right hab h_step_hyp_21172
  have h4 : bN * L ≤ bL * L := mul_le_mul_of_nonneg_right hB hL
  linarith

end AbelianHeightsNs346

open AbelianHeightsNs346 in
theorem abelian_heights_eq_lem_2504 : AbelianHeightsNs346 := by
  intro hDE h_step_hyp_9514 h_step_hyp_45194 h_le_hyp_9956 h_step_hyp_42678 hUS h_step_hyp_42946 h_lt_hyp_1598 h_mem_hyp_3848 h_mem_hyp_232 val_fld_1746 h_step_hyp_29554 combinatoricsGraphDef_72 𝒟 e B C h_step_hyp_18880 n ι τ F _ _ _ _ Λ ρ z IsPolyCoeffNatDegLePred6 h_norm_mem_hyp_2 hι hτ hhom hΛ witt_subspace_eq_zero_lem_174
  classical
  obtain ⟨h_card_eq_hyp_72, h_step_hyp_47216⟩ := hUS n ι τ F ρ hι hτ hhom
  obtain ⟨j, S, h_le_hyp_4488, hmax⟩ := val_fld_1746 _ F Sum.isLeft (Sum.elim (mvpolyPolyDef_92 ρ) z) e (abelianHeightsDef_302 n)
  obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := hDE _ F _ _ _ S
  have h_lt_hyp_728 : j ≤ abelianHeightsDef_302 n := h_le_hyp_4488 ▸ S.D.card_le_univ.trans h_card_eq_hyp_72
  have h_le_hyp_10746 : abelianHeightsDef_302 n ≤ abelianHeightsDef_772 e (abelianHeightsDef_302 n) j := h_mem_hyp_232.1 _ _ _
  have h_step_hyp_55726 : ∀ i, aeval (Sum.elim (mvpolyPolyDef_92 ρ) z) (mvpolyPolyDef_1390 ρ i) = 0 := fun i =>
    (h_step_hyp_42946 ι τ F ρ z 0 i).1.trans (witt_subspace_eq_zero_lem_174 i)
  obtain ⟨htan, h_step_hyp_7380⟩ := h_step_hyp_29554 _ F Sum.isLeft _ e (abelianHeightsDef_302 n) j S v ι (mvpolyPolyDef_1390 ρ) core_arithmetic_eq_lem_15176 h_le_hyp_4488 hmax h_step_hyp_47216 h_step_hyp_55726
  have h_step_hyp_43754 := (h_step_hyp_45194 combinatoricsGraphDef_72 𝒟 e B C h_step_hyp_18880 _ F Sum.isLeft (Sum.elim (mvpolyPolyDef_92 ρ) z) _ S v (Sum.inr '' Λ) core_arithmetic_eq_lem_15176
    (h_norm_mem_hyp_2.imp_right fun h => by rw [h, Set.image_empty]) (h_card_eq_hyp_72.trans h_le_hyp_10746) IsPolyCoeffNatDegLePred6
    (by rintro _ ⟨t, ht, rfl⟩; exact hΛ t ht)).resolve_left h_step_hyp_7380
  by_cases hz : z = 0
  · left
    rw [hz, logHeight_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (add_nonneg (log_height_le_of_mvpoly_poly_lem ρ) (Nat.cast_nonneg _))
  obtain ⟨q, s, hs0, hind, h_mem_hyp_2074⟩ := h_le_hyp_9956 h_step_hyp_9514 _ τ F (mvpolyPolyDef_92 ρ) z _ S v Λ core_arithmetic_eq_lem_15176 hz
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · left
    have hiso := h_step_hyp_42678 _ τ F (mvpolyPolyDef_92 ρ) z _ S (s 0) (h_card_eq_hyp_72.trans h_le_hyp_10746) hs0 (fun t => abelian_heights_iff_lem_136 s t)
    refine hiso.trans (mul_le_mul_of_nonneg_right ?_ (add_nonneg (log_height_le_of_mvpoly_poly_lem ρ) (Nat.cast_nonneg _)))
    exact_mod_cast h_mem_hyp_232.2.2.1 _ _ (h_mem_hyp_232.2.1 e _ j _ h_lt_hyp_728)
  · right
    refine ⟨q, fun k => v (.inr (s k.succ)) ∘ .inr, hq, ?_, hind, ?_⟩
    · intro k i
      have h_supp_mem_hyp_54 : Sum.inr (s k.succ).1 ∉ S.D := (s k.succ).2
      have h_step_hyp_23160 := (h_step_hyp_9514 _ F Sum.isLeft _ _ S v core_arithmetic_eq_lem_15176).1 _ h_supp_mem_hyp_54 rfl
      have h := (h_step_hyp_42946 ι τ F ρ z (v (.inr (s k.succ))) i).2 (fun k' => h_step_hyp_23160 _ rfl)
      rw [htan _ h_supp_mem_hyp_54 rfl i] at h
      exact h.symm
    · have matrix_eq_lem_1888 := h_mem_hyp_3848 _ τ F (mvpolyPolyDef_92 ρ) z S.D q s
      obtain ⟨h1, h2, h3⟩ := h_lt_hyp_1598 _ τ F (mvpolyPolyDef_92 ρ) z Λ
      rw [Fintype.sum_bool, h1, h2, h3] at h_step_hyp_43754
      refine h_mem_hyp_2074.trans (h_step_hyp_43754.trans ?_)
      have hκ : (Fintype.card (Σ i, (ρ i).support) : ℝ) ≤ abelianHeightsDef_302 n := by
        rw [Fintype.card_sum] at h_card_eq_hyp_72
        exact_mod_cast (Nat.le_add_right _ _).trans h_card_eq_hyp_72
      have hnN : (n : ℝ) ≤ abelianHeightsDef_772 e (abelianHeightsDef_302 n) j := by
        exact_mod_cast (Nat.le_add_right n 3).trans ((h_mem_hyp_232.2.2.2.2 n).trans h_le_hyp_10746)
      have hab : (1 / (abelianHeightsDef_772 e (abelianHeightsDef_302 n) j + 1) : ℝ) ≤ 1 / (n + 1) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      have polynomial_rings_lt_lem_106 : (1 / (abelianHeightsDef_772 e (abelianHeightsDef_302 n) j + 1) : ℝ) ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith [(Nat.cast_nonneg (abelianHeightsDef_772 e (abelianHeightsDef_302 n) j) : (0 : ℝ) ≤ _)]
      have hB : (B (abelianHeightsDef_772 e (abelianHeightsDef_302 n) j) (finrank ℚ F) : ℝ) ≤ lift e B n (finrank ℚ F) := by
        exact_mod_cast h_mem_hyp_232.2.2.2.1 e B n _ j h_lt_hyp_728
      have hC : (C (abelianHeightsDef_772 e (abelianHeightsDef_302 n) j) (finrank ℚ F) : ℝ) ≤ lift e C n (finrank ℚ F) := by
        exact_mod_cast h_mem_hyp_232.2.2.2.1 e C n _ j h_lt_hyp_728
      have key := abelian_heights_le_lem_602 (q := q) (P := IsMvpolyPolyFinPlaceExistsPred2 (fun _ => ()) Λ z) (logHeight_nonneg (mvpolyPolyDef_92 ρ))
        (logHeight_nonneg z) (discr_abs_le_lem_22 F) hκ polynomial_rings_lt_lem_106 hab hB hC
      have hc : logHeight (mvpolyPolyDef_92 ρ) = coeffHeight ρ := rfl
      rw [hc] at key matrix_eq_lem_1888 ⊢
      linarith

end Arithmetic2.AbelianHeightsStateNs.PolynomialRingsNs70
