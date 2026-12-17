module

public import Proofs.Integration.IntegralGaloisNumberField

@[expose] public section

namespace aux_sym_10207.AuxNs404

open aux_sym_9833 aux_sym_9833.Field.AuxNs305

variable (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {ι : Type} [Fintype ι] [DecidableEq ι]

theorem sum_le_lem_441 {ι β : Type} [Fintype ι] [Fintype β]
    (a aux_sym_5653 aux_sym_10091 aux_sym_9774 W n e c : ι → ℝ) (pf em ms : β → ℝ)
    {aux_sym_6941 G T lq aux_sym_9065 hx CC aux_sym_5273 β₀ aux_sym_7729 h_step_17056 Mf E aux_sym_7322 J : ℝ}
    (hFc : 0 < aux_sym_6941) (hG : 1 ≤ G) (hhx : 0 < hx) (h_step_27643 : 0 ≤ CC) (hCB : 0 ≤ aux_sym_5273)
    (h_step_45916 : 0 ≤ β₀) (h_step_10953 : β₀ ≤ 1)
    (ha : ∀ k, 0 ≤ a k) (h_step_48542 : ∀ k, 0 ≤ aux_sym_5653 k) (hbc : ∀ k, 0 ≤ aux_sym_10091 k) (hn : ∀ k, 0 ≤ n k)
    (he : ∀ k, 0 ≤ e k) (hc : ∀ k, 0 ≤ c k)
    (h_step_12247 : ∀ k, a k * aux_sym_5653 k ≤ aux_sym_6941 ^ 2) (h_step_39697 : ∀ k, aux_sym_10091 k ≤ aux_sym_5273 * aux_sym_5653 k)
    (hML : ∀ k, aux_sym_9774 k ≤ hx * e k)
    (h_step_55255 : ∑ b, pf b = aux_sym_6941 ^ 2 * aux_sym_7729) (hS : ∑ k, a k * (aux_sym_9774 k * W k) = hx * ∑ b, em b)
    (h_step_43074 : ∑ b, em b = aux_sym_6941 ^ 2 * h_step_17056 + E) (hE : E ≤ ∑ k, a k * aux_sym_10091 k * n k * β₀ * e k * G)
    (h_step_21099 : ∑ b, em b * ms b ≤
      aux_sym_6941 ^ 2 * (h_step_17056 * Mf) + ∑ k, a k * (aux_sym_5653 k + G ^ 2 * aux_sym_10091 k) * n k ^ 2 * β₀ ^ 2 * e k)
    (h_step_44574 : aux_sym_7322 = ∑ k, a k * (aux_sym_5653 k + aux_sym_10091 k) * (n k ^ 2 * e k))
    (h_step_11342 : ∑ b, pf b ≤
      (∑ k, a k * (aux_sym_9774 k * W k * lq + aux_sym_5653 k * aux_sym_9774 k * n k ^ 2 * c k) + aux_sym_9065) / hx -
        lq * ∑ b, em b + ∑ b, (em b * ms b / G + T ^ 2 * em b) + CC * aux_sym_7322 + J) :
    aux_sym_7729 ≤ h_step_17056 * Mf / G + T ^ 2 * h_step_17056 +
      ∑ k, (n k ^ 2 * e k * (c k + (1 + aux_sym_5273) * (CC + G ^ 2)) + G * aux_sym_5273 * T ^ 2 * n k * e k) +
      (aux_sym_9065 / hx + J) / aux_sym_6941 ^ 2 := by
  have h_step_41509 : 0 < G := by linarith
  have aux_sym_4641 : 0 < aux_sym_6941 ^ 2 := by positivity
  have h_step_33024 : hx ≠ 0 := hhx.ne'
  have hN : ∑ k, a k * (aux_sym_9774 k * W k * lq + aux_sym_5653 k * aux_sym_9774 k * n k ^ 2 * c k) =
      lq * ∑ k, a k * (aux_sym_9774 k * W k) + ∑ k, a k * aux_sym_5653 k * aux_sym_9774 k * n k ^ 2 * c k := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  have h_step_36715 : (∑ k, a k * (aux_sym_9774 k * W k * lq + aux_sym_5653 k * aux_sym_9774 k * n k ^ 2 * c k) + aux_sym_9065) / hx -
      lq * ∑ b, em b = (∑ k, a k * aux_sym_5653 k * aux_sym_9774 k * n k ^ 2 * c k) / hx + aux_sym_9065 / hx := by
    rw [hN, hS]
    field_simp
    ring
  have hsplit : ∑ b, (em b * ms b / G + T ^ 2 * em b) =
      (∑ b, em b * ms b) / G + T ^ 2 * ∑ b, em b := by
    rw [Finset.sum_add_distrib, Finset.sum_div, Finset.mul_sum]
  have habc : ∀ k, a k * aux_sym_10091 k ≤ aux_sym_5273 * aux_sym_6941 ^ 2 := fun k => by
    linarith [mul_le_mul_of_nonneg_left (h_step_39697 k) (ha k), mul_le_mul_of_nonneg_left (h_step_12247 k) hCB]
  have hP : ∀ k, 0 ≤ n k ^ 2 * e k := fun k => mul_nonneg (pow_nonneg (hn k) 2) (he k)
  have hR : (∑ k, a k * aux_sym_5653 k * aux_sym_9774 k * n k ^ 2 * c k) / hx ≤ aux_sym_6941 ^ 2 * ∑ k, n k ^ 2 * e k * c k := by
    rw [div_le_iff₀ hhx, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun k _ => ?_
    have h1 : 0 ≤ a k * aux_sym_5653 k := mul_nonneg (ha k) (h_step_48542 k)
    have h2 : 0 ≤ n k ^ 2 * c k := mul_nonneg (pow_nonneg (hn k) 2) (hc k)
    have h3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hML k) h1) h2
    have h4 := mul_le_mul_of_nonneg_right (h_step_12247 k) (mul_nonneg (mul_nonneg hhx.le (he k)) h2)
    linarith [h3, h4]
  have aux_sym_7114 : 1 + G ^ 2 * aux_sym_5273 ≤ (1 + aux_sym_5273) * G ^ 2 * G := by
    have g2 : 1 ≤ G ^ 2 := by nlinarith
    have aux_sym_8244 : G ^ 2 ≤ G ^ 2 * G := le_mul_of_one_le_right (by positivity) hG
    linarith [mul_le_mul_of_nonneg_left aux_sym_8244 hCB]
  have h_step_6421 : (∑ k, a k * (aux_sym_5653 k + G ^ 2 * aux_sym_10091 k) * n k ^ 2 * β₀ ^ 2 * e k) / G ≤
      aux_sym_6941 ^ 2 * ∑ k, (1 + aux_sym_5273) * G ^ 2 * (n k ^ 2 * e k) := by
    rw [div_le_iff₀ h_step_41509, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun k _ => ?_
    have hX : a k * (aux_sym_5653 k + G ^ 2 * aux_sym_10091 k) ≤ aux_sym_6941 ^ 2 * (1 + G ^ 2 * aux_sym_5273) := by
      linarith [h_step_12247 k, mul_le_mul_of_nonneg_left (habc k) (sq_nonneg G)]
    have h_step_54353 : 0 ≤ a k * (aux_sym_5653 k + G ^ 2 * aux_sym_10091 k) :=
      mul_nonneg (ha k) (add_nonneg (h_step_48542 k) (mul_nonneg (sq_nonneg G) (hbc k)))
    have h_step_6493 : β₀ ^ 2 ≤ 1 := by nlinarith
    have s1 := mul_le_mul_of_nonneg_left h_step_6493 (mul_nonneg h_step_54353 (hP k))
    have s2 := mul_le_mul_of_nonneg_right hX (hP k)
    have aux_sym_7098 := mul_le_mul_of_nonneg_left aux_sym_7114 (mul_nonneg aux_sym_4641.le (hP k))
    linarith [s1, s2, aux_sym_7098]
  have h_step_42058 : T ^ 2 * E ≤ aux_sym_6941 ^ 2 * ∑ k, G * aux_sym_5273 * T ^ 2 * n k * e k := by
    refine (mul_le_mul_of_nonneg_left hE (sq_nonneg T)).trans ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    have hQ : 0 ≤ T ^ 2 * n k * e k * G :=
      mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg T) (hn k)) (he k)) h_step_41509.le
    have q := mul_le_mul_of_nonneg_right (habc k) hQ
    have r := mul_le_mul_of_nonneg_left h_step_10953 (mul_nonneg (mul_nonneg (ha k) (hbc k)) hQ)
    linarith [q, r]
  have h_step_26688 : CC * aux_sym_7322 ≤ aux_sym_6941 ^ 2 * ∑ k, CC * (1 + aux_sym_5273) * (n k ^ 2 * e k) := by
    rw [h_step_44574, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    have hY : a k * (aux_sym_5653 k + aux_sym_10091 k) ≤ aux_sym_6941 ^ 2 * (1 + aux_sym_5273) := by linarith [h_step_12247 k, habc k]
    have := mul_le_mul_of_nonneg_right hY (mul_nonneg h_step_27643 (hP k))
    linarith [this]
  have h_step_3074 : (∑ b, em b * ms b) / G ≤ aux_sym_6941 ^ 2 * (h_step_17056 * Mf / G) +
      (∑ k, a k * (aux_sym_5653 k + G ^ 2 * aux_sym_10091 k) * n k ^ 2 * β₀ ^ 2 * e k) / G := by
    calc (∑ b, em b * ms b) / G
        ≤ (aux_sym_6941 ^ 2 * (h_step_17056 * Mf) + ∑ k, a k * (aux_sym_5653 k + G ^ 2 * aux_sym_10091 k) * n k ^ 2 * β₀ ^ 2 * e k) / G :=
          (div_le_div_iff_of_pos_right h_step_41509).mpr h_step_21099
      _ = _ := by ring
  have hsum : ∑ k, n k ^ 2 * e k * c k + ∑ k, (1 + aux_sym_5273) * G ^ 2 * (n k ^ 2 * e k) +
      ∑ k, G * aux_sym_5273 * T ^ 2 * n k * e k + ∑ k, CC * (1 + aux_sym_5273) * (n k ^ 2 * e k) =
      ∑ k, (n k ^ 2 * e k * (c k + (1 + aux_sym_5273) * (CC + G ^ 2)) + G * aux_sym_5273 * T ^ 2 * n k * e k) := by
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  have h_step_10244 := congrArg (fun s => aux_sym_6941 ^ 2 * s) hsum
  have hl := h_step_11342
  rw [h_step_36715, hsplit, h_step_43074] at hl
  have h_step_7688 : aux_sym_6941 ^ 2 * aux_sym_7729 ≤ aux_sym_6941 ^ 2 * (h_step_17056 * Mf / G + T ^ 2 * h_step_17056 +
      ∑ k, (n k ^ 2 * e k * (c k + (1 + aux_sym_5273) * (CC + G ^ 2)) + G * aux_sym_5273 * T ^ 2 * n k * e k)) +
      (aux_sym_9065 / hx + J) := by
    rw [← h_step_55255]
    linarith [hl, hR, h_step_3074, h_step_6421, h_step_42058, h_step_26688, h_step_10244]
  rw [← sub_le_iff_le_add', le_div_iff₀ aux_sym_4641]
  linarith [h_step_7688]

theorem alg_hom_exp_le_lem_8 (D : AuxNs6532 F) (e : ι → F) (he : Function.Injective e)
    (aux_sym_5829 : ι → (L ≃ₐ[ℚ] L)) (num start : ι → ℕ) {h_step_9047 K0 K : ℕ} {η β₀ x h lq aux_sym_5538 CC aux_sym_5273 δ aux_sym_9065 : ℝ}
    (h_step_6258 : LogStruct10 D h_step_9047 K0 η β₀) (hx : 1 < x) (hK : (K : ℝ) * η = Real.log x)
    (hs : ∀ k, start k + h_step_9047 ≤ K) (hh : 0 < h) (aux_sym_7773 : 0 ≤ aux_sym_5538) (h_step_27643 : 0 ≤ CC) (hCB : 0 ≤ aux_sym_5273)
    (hδ : 0 ≤ δ) (hnum : ∀ k, 1 ≤ num k)
    (h_step_21179 : ∀ k, D.Q (num k) * D.aux_sym_2312 (num k) ≤ Fintype.card F)
    (hB : ∀ k, (D.aux_sym_7990 (num k) : ℝ) ≤ aux_sym_5273 * D.aux_sym_2312 (num k))
    (h_step_11342 : ∑ b, integralPrimeLogDef_2 (idealAlgHomPrimeDef L) K0 (Real.log x)
             (algHomFinsetSumDef_9 L η (auxDef_4218 D e num) (fun n => start n.1) (algHomDef_137 L D num aux_sym_5829 h_step_9047) b) ≤
        (∑ k, (Fintype.card F * D.Q (num k) : ℕ) *
            (expDef_44 h η K (start k) h_step_9047 *
                (∑ ν : Fin (D.aux_sym_2312 (num k)) ⊕ Fin (D.aux_sym_7990 (num k)), ∑ τ' : L ≃ₐ[ℚ] L,
                  aux_sym_2427.wt (aux_sym_2427.aux_decl_583 (algHomDef_45 L (D.g (num k)) (D.g' (num k)) (aux_sym_5829 k) ν τ'))
                    η (num k) 0 h_step_9047) * lq +
              D.aux_sym_2312 (num k) * expDef_44 h η K (start k) h_step_9047 * (num k : ℝ) ^ 2 *
                (aux_sym_5538 * Real.log (num k) + δ * Real.log x)) + aux_sym_9065) / (h * x) -
          lq * ∑ b, integralSumDef_3 (Real.log x)
            (algHomFinsetSumDef_9 L η (auxDef_4218 D e num) (fun n => start n.1) (algHomDef_137 L D num aux_sym_5829 h_step_9047) b) +
          ∑ b, (integralSumDef_3 (Real.log x)
              (algHomFinsetSumDef_9 L η (auxDef_4218 D e num) (fun n => start n.1) (algHomDef_137 L D num aux_sym_5829 h_step_9047) b) *
              aux_sym_127 (Real.log x)
                (algHomFinsetSumDef_9 L η (auxDef_4218 D e num) (fun n => start n.1) (algHomDef_137 L D num aux_sym_5829 h_step_9047) b) /
                Fintype.card (L ≃ₐ[ℚ] L) +
            Real.log x ^ 2 * integralSumDef_3 (Real.log x)
              (algHomFinsetSumDef_9 L η (auxDef_4218 D e num) (fun n => start n.1) (algHomDef_137 L D num aux_sym_5829 h_step_9047) b)) +
          CC * ∑ n : auxDef_5289 D num, (num n.1 : ℝ) ^ 2 * Real.exp (-((start n.1 : ℝ) * η)) +
          Fintype.card (auxDef_7959 D num) / Real.sqrt x) :
    integralPrimeLogDef_2 (idealAlgHomPrimeDef L) K0 (Real.log x) (algHomDef_151 L D h_step_9047 η aux_sym_5829 num start) ≤
      integralSumDef_3 (Real.log x) (algHomDef_151 L D h_step_9047 η aux_sym_5829 num start) *
          aux_sym_127 (Real.log x) (algHomDef_151 L D h_step_9047 η aux_sym_5829 num start) / Fintype.card (L ≃ₐ[ℚ] L) +
        Real.log x ^ 2 * integralSumDef_3 (Real.log x) (algHomDef_151 L D h_step_9047 η aux_sym_5829 num start) +
        ∑ k, ((num k : ℝ) ^ 2 * Real.exp (-((start k : ℝ) * η)) *
            (aux_sym_5538 * Real.log (num k) + δ * Real.log x +
              (1 + aux_sym_5273) * (CC + Fintype.card (L ≃ₐ[ℚ] L) ^ 2)) +
          Fintype.card (L ≃ₐ[ℚ] L) * aux_sym_5273 * Real.log x ^ 2 * num k *
            Real.exp (-((start k : ℝ) * η))) +
        (aux_sym_9065 / (h * x) + Fintype.card (auxDef_7959 D num) / Real.sqrt x) / (Fintype.card F : ℝ) ^ 2 := by
  have hxpos : 0 < x := by linarith
  have hT : 0 ≤ Real.log x := (Real.log_pos hx).le
  have h_step_45916 : 0 ≤ β₀ := le_trans (mul_nonneg (Nat.cast_nonneg _) h_step_6258.fld_2681.le) h_step_6258.aux_sym_6851
  have hFc : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  have hG : (1 : ℝ) ≤ Fintype.card (L ≃ₐ[ℚ] L) := Nat.one_le_cast.mpr Fintype.card_pos
  obtain ⟨E, -, h_step_29637, h_step_28614⟩ := alg_hom_exp_le_lem_3 L D e he aux_sym_5829 num start h_step_6258 hT
  refine sum_le_lem_441
    (fun k => ((Fintype.card F * D.Q (num k) : ℕ) : ℝ)) (fun k => (D.aux_sym_2312 (num k) : ℝ))
    (fun k => (D.aux_sym_7990 (num k) : ℝ)) (fun k => expDef_44 h η K (start k) h_step_9047)
    (fun k => ∑ ν : Fin (D.aux_sym_2312 (num k)) ⊕ Fin (D.aux_sym_7990 (num k)), ∑ τ' : L ≃ₐ[ℚ] L,
      aux_sym_2427.wt (aux_sym_2427.aux_decl_583 (algHomDef_45 L (D.g (num k)) (D.g' (num k)) (aux_sym_5829 k) ν τ')) η (num k) 0 h_step_9047)
    (fun k => (num k : ℝ)) (fun k => Real.exp (-((start k : ℝ) * η)))
    (fun k => aux_sym_5538 * Real.log (num k) + δ * Real.log x)
    (fun b => integralPrimeLogDef_2 (idealAlgHomPrimeDef L) K0 (Real.log x) (algHomFinsetSumDef_9 L η (auxDef_4218 D e num) (fun n => start n.1) (algHomDef_137 L D num aux_sym_5829 h_step_9047) b))
    (fun b => integralSumDef_3 (Real.log x) (algHomFinsetSumDef_9 L η (auxDef_4218 D e num) (fun n => start n.1) (algHomDef_137 L D num aux_sym_5829 h_step_9047) b)) (fun b => aux_sym_127 (Real.log x) (algHomFinsetSumDef_9 L η (auxDef_4218 D e num) (fun n => start n.1) (algHomDef_137 L D num aux_sym_5829 h_step_9047) b))
    (E := E) hFc hG (mul_pos hh hxpos) h_step_27643 hCB h_step_45916 h_step_6258.fld_786
    (fun k => Nat.cast_nonneg _) (fun k => Nat.cast_nonneg _) (fun k => Nat.cast_nonneg _)
    (fun k => Nat.cast_nonneg _) (fun k => (Real.exp_pos _).le) ?_ ?_ hB ?_
    (card_sum_of_alg_hom_lem L D e he aux_sym_5829 num start h_step_6258 (idealAlgHomPrimeDef L)) ?_ h_step_28614 ?_ ?_ ?_ h_step_11342
  · intro k
    exact add_nonneg (mul_nonneg aux_sym_7773 (Real.log_nonneg (Nat.one_le_cast.mpr (hnum k))))
      (mul_nonneg hδ hT)
  · intro k
    have h1 : Fintype.card F * D.Q (num k) * D.aux_sym_2312 (num k) ≤ Fintype.card F ^ 2 := by
      rw [mul_assoc, sq]
      exact Nat.mul_le_mul_left _ (h_step_21179 k)
    exact_mod_cast h1
  · intro k
    unfold expDef_44
    have hxe : x = Real.exp ((K : ℝ) * η) := by rw [hK, Real.exp_log hxpos]
    rw [hxe, mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hh.le
    push_cast
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) h_step_9047) h_step_6258.fld_2681.le]
  · rw [integral_alg_hom_lem_2 L D e aux_sym_5829 num start h_step_6258 (T := Real.log x), Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hw := fun (a : F) (r : Fin (D.Q (num k))) =>
      integral_alg_hom_lem L D aux_sym_5829 num start (h := h) h_step_6258 hxpos hK hs k a r
    conv_rhs => rw [Finset.mul_sum]; enter [2, a]; rw [Finset.mul_sum]
    simp only [← hw, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  · refine h_step_29637.trans (le_of_eq (Finset.sum_congr rfl fun k _ => ?_))
    push_cast
    ring
  · refine (alg_hom_exp_le_lem_7 L D e he aux_sym_5829 num start h_step_6258 hT).trans (le_of_eq ?_)
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    push_cast
    ring
  · rw [exp_card_lem D num start η]
    refine Finset.sum_congr rfl fun k _ => ?_
    push_cast
    ring

end aux_sym_10207.AuxNs404
