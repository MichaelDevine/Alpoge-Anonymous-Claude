import Proofs.MvPolynomial.MvpolyLogCoeff
import Proofs.MvPolynomial.MvpolyLe5
import Proofs.MvPolynomial.MvpolyLogFinsetLe10

section

noncomputable section
namespace aux_sym_4781.AuxNs6450
open aux_sym_5167 aux_sym_5167.AuxNs191 aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial Liouville

theorem aux_lem_10289 : mvpolyDef_60 := by
  intro n d k K h e t₀ J₀ Q κ _ hG hN hC F hF h_step_31313 x y hx hy hxy hxH h_step_8828 hm hT
  by_contra hcon
  push_neg at hcon
  have hG' := hG
  obtain ⟨_, hh, aux_sym_5082, _, _, hhk, h_step_16872, hdk, hκ, _, _⟩ := hG'
  have aux_sym_6640 : 1 ≤ k := by omega
  have h_step_28154 : d ≤ k := by omega
  have h_step_53081 : 4 * ((d : ℝ) + 2) ≤ k := by exact_mod_cast hdk
  have aux_sym_6653 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have aux_sym_6142 : (0 : ℝ) < k := by linarith
  have h_step_5141 : ((K : ℝ) + e) ≤ k := by exact_mod_cast h_step_16872
  have h_step_11991 : (4 : ℝ) ≤ (K : ℝ) + e := by exact_mod_cast aux_sym_5082
  have hF0 : F ≠ 0 := by
    rintro rfl
    exact h_step_31313 (by simp [aux_sym_2598])
  have aux_sym_9303 : 1 ≤ aux_sym_9593 F := AuxNs6682.le_of_mvpoly_lem_173 hF0
  have h_step_13697 : 0 ≤ Real.log (aux_sym_9593 F) := Real.log_nonneg aux_sym_9303
  obtain ⟨H, h_step_46829⟩ : ∃ H : ℝ, H = min (x : ℝ) (y : ℝ) := ⟨_, rfl⟩
  rw [← h_step_46829] at hT hcon
  have hx1 : (1 : ℝ) ≤ x := by exact_mod_cast hx
  have hy1 : (1 : ℝ) ≤ y := by exact_mod_cast hy
  have h_step_39941 : H ≤ x := h_step_46829 ▸ min_le_left _ _
  have h_step_26561 : H ≤ y := h_step_46829 ▸ min_le_right _ _
  have h_step_6656 : 1 ≤ H := h_step_46829 ▸ le_min hx1 hy1
  have h_step_8519 : 0 < H := by linarith
  have h_step_29271 : (x : ℝ) ≤ ((d : ℝ) + 2) * H := by
    have h1 : (x : ℝ) ≤ ((d : ℝ) + 2) * y := by exact_mod_cast hxH
    rcases min_cases (x : ℝ) (y : ℝ) with ⟨h2, _⟩ | ⟨h2, _⟩
    · rw [h_step_46829, h2]
      nlinarith
    · rw [h_step_46829, h2]
      exact h1
  have h_step_4772 : (y : ℝ) ≤ ((d : ℝ) + 2) * H := by
    have h1 : (y : ℝ) ≤ ((d : ℝ) + 2) * x := by exact_mod_cast h_step_8828
    rcases min_cases (x : ℝ) (y : ℝ) with ⟨h2, _⟩ | ⟨h2, _⟩
    · rw [h_step_46829, h2]
      exact h1
    · rw [h_step_46829, h2]
      nlinarith
  obtain ⟨aux_sym_9436, h_step_15325⟩ : ∃ aux_sym_9436 : ℝ, aux_sym_9436 = Real.log H := ⟨_, rfl⟩
  rw [← h_step_15325] at hT hcon
  unfold auxDef_4321 at hT
  push_cast at hT
  have hA1 : (1 : ℝ) ≤ 1 + Real.log (aux_sym_9593 F) := by linarith
  have h_step_47369 : ((k : ℝ) + 1) ^ 2 ≤ ((J₀ : ℝ) + Q + 1) * ((k : ℝ) + 1) ^ 2 := by
    have : (1 : ℝ) ≤ (J₀ : ℝ) + Q + 1 := by
      have h1 : (0 : ℝ) ≤ J₀ := Nat.cast_nonneg _
      have h2 : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
      linarith
    exact le_mul_of_one_le_left (sq_nonneg _) this
  have h_step_23322 : (J₀ : ℝ) + Q + 1 ≤ ((J₀ : ℝ) + Q + 1) * ((k : ℝ) + 1) ^ 2 := by
    have : (1 : ℝ) ≤ ((k : ℝ) + 1) ^ 2 := one_le_pow₀ (by linarith)
    exact le_mul_of_one_le_right (by positivity) this
  have aux_sym_9176 : (0 : ℝ) ≤ ((J₀ : ℝ) + Q + 1) * ((k : ℝ) + 1) ^ 2 := by positivity
  have hCA : ((J₀ : ℝ) + Q + 1) * ((k : ℝ) + 1) ^ 2 ≤ aux_sym_9436 := by
    have := mul_le_mul_of_nonneg_left hA1 aux_sym_9176
    linarith
  have hJ₀ : (J₀ : ℝ) ≤ aux_sym_9436 := by
    have : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
    linarith
  have hQl : (Q : ℝ) * Real.log (aux_sym_9593 F) ≤ aux_sym_9436 := by
    have h1 : (Q : ℝ) * Real.log (aux_sym_9593 F) ≤ ((J₀ : ℝ) + Q + 1) * (1 + Real.log (aux_sym_9593 F)) := by
      have h0 : (0 : ℝ) ≤ ((J₀ : ℝ) + 1) * (1 + Real.log (aux_sym_9593 F)) :=
        mul_nonneg (by positivity) (by linarith)
      have hq : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
      have e : ((J₀ : ℝ) + Q + 1) * (1 + Real.log (aux_sym_9593 F)) =
          Q * Real.log (aux_sym_9593 F) + (((J₀ : ℝ) + 1) * (1 + Real.log (aux_sym_9593 F)) + Q) := by ring
      rw [e]
      linarith
    have h2 : ((J₀ : ℝ) + Q + 1) * (1 + Real.log (aux_sym_9593 F)) ≤
        ((J₀ : ℝ) + Q + 1) * ((k : ℝ) + 1) ^ 2 * (1 + Real.log (aux_sym_9593 F)) :=
      mul_le_mul_of_nonneg_right h_step_23322 (by linarith)
    linarith
  have h_step_22207 : (k : ℝ) * (1 + Real.log (aux_sym_9593 F)) ≤ aux_sym_9436 := by
    have h1 : (k : ℝ) ≤ ((J₀ : ℝ) + Q + 1) * ((k : ℝ) + 1) ^ 2 := by linarith [sq_nonneg (k : ℝ)]
    have h2 := mul_le_mul_of_nonneg_right h1 (by linarith : (0 : ℝ) ≤ 1 + Real.log (aux_sym_9593 F))
    linarith
  have h_step_3248 : (k : ℝ) * k ≤ aux_sym_9436 := by linarith
  have h_step_18430 : 1 ≤ aux_sym_9436 := by
    have : (0 : ℝ) ≤ J₀ := Nat.cast_nonneg _
    have : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
    linarith
  have h_step_18255 : 0 < aux_sym_9436 := by linarith
  have hdl : (d : ℝ) + 1 ≤ ((d : ℝ) + 1) * aux_sym_9436 := le_mul_of_one_le_right (by linarith) h_step_18430
  have h_step_46814 : 0 ≤ (d : ℝ) * aux_sym_9436 := mul_nonneg aux_sym_6653 h_step_18255.le
  have h_step_3707 : 0 ≤ κ * aux_sym_9436 := mul_nonneg hκ h_step_18255.le
  have h_step_42921 : Real.log ((d : ℝ) + 2) ≤ (d : ℝ) + 1 := by
    have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (d : ℝ) + 2)
    linarith
  have h_step_39531 : ∀ v : ℤ, 1 ≤ (v : ℝ) → (v : ℝ) ≤ ((d : ℝ) + 2) * H → aux_sym_17 v ≤ Real.log ((d : ℝ) + 2) +
      aux_sym_9436 := by
    intro v hv1 h_step_738
    have aux_sym_10642 : (0 : ℝ) < v := by linarith
    have h_step_49562 : v ≠ 0 := by exact_mod_cast aux_sym_10642.ne'
    have aux_sym_5488 : ((d : ℝ) + 2) ≠ 0 := by positivity
    rw [AuxNs6682.Liouville.log_eq_lem_35 h_step_49562, abs_of_pos aux_sym_10642, h_step_15325, ← Real.log_mul aux_sym_5488
        h_step_8519.ne']
    exact Real.log_le_log aux_sym_10642 h_step_738
  have h_step_36486 : ∀ v : ℤ, H ≤ (v : ℝ) → aux_sym_9436 ≤ aux_sym_17 v := by
    intro v aux_sym_6589
    have aux_sym_10642 : (0 : ℝ) < v := by linarith
    have h_step_49562 : v ≠ 0 := by exact_mod_cast aux_sym_10642.ne'
    rw [AuxNs6682.Liouville.log_eq_lem_35 h_step_49562, abs_of_pos aux_sym_10642, h_step_15325]
    exact Real.log_le_log h_step_8519 aux_sym_6589
  have h_step_13788 := h_step_39531 x hx1 h_step_29271
  have h_step_18595 := h_step_39531 y hy1 h_step_4772
  have h_step_45971 := h_step_36486 x h_step_39941
  have h_step_44340 := h_step_36486 y h_step_26561
  have h_step_31303 : ((K : ℝ) + e) * Real.log ((d : ℝ) + 2) ≤ aux_sym_9436 := by
    have h1 : Real.log ((d : ℝ) + 2) ≤ k := by linarith
    have h2 : 0 ≤ Real.log ((d : ℝ) + 2) := Real.log_nonneg (by linarith)
    have h3 : ((K : ℝ) + e) * Real.log ((d : ℝ) + 2) ≤ k * Real.log ((d : ℝ) + 2) :=
        mul_le_mul_of_nonneg_right h_step_5141 h2
    have h4 : (k : ℝ) * Real.log ((d : ℝ) + 2) ≤ k * k := mul_le_mul_of_nonneg_left h1 aux_sym_6142.le
    linarith
  have hlm : aux_sym_17 (aux_sym_2598 F x y) = Real.log |(aux_sym_2598 F x y : ℝ)| :=
      AuxNs6682.Liouville.log_eq_lem_35 hm
  have h_step_24082 : 0 ≤ aux_sym_17 (aux_sym_2598 F x y) := Real.log_nonneg (le_max_left _ _)
  rw [← hlm] at hcon
  obtain ⟨J, h_step_27322⟩ : ∃ J : ℝ, J = 4 * ((d : ℝ) + 2) * aux_sym_9436 := ⟨_, rfl⟩
  have h_step_35628 : 0 < J := by
    rw [h_step_27322]
    have : (0 : ℝ) < 4 * ((d : ℝ) + 2) := by positivity
    exact mul_pos this h_step_18255
  have aux_sym_10873 : J / 4 = ((d : ℝ) + 2) * aux_sym_9436 := by rw [h_step_27322]; ring
  have h_step_55646 : aux_sym_9436 ≤ J := by rw [h_step_27322]; linarith
  obtain ⟨lam, h_step_4363⟩ : ∃ lam : ℝ, lam = aux_sym_9436 / J := ⟨_, rfl⟩
  obtain ⟨s, aux_sym_4289⟩ : ∃ s : ℝ, s = 1 / ((K : ℝ) + e) := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := by rw [aux_sym_4289]; positivity
  have h_step_41741 : 0 ≤ lam := by
    rw [h_step_4363]
    exact div_nonneg h_step_18255.le h_step_35628.le
  obtain ⟨τ, h_step_3369⟩ : ∃ τ : Fin 3 → ℝ, τ = fun l => aux_sym_17 (aux_sym_833 F x y l) / J := ⟨_, rfl⟩
  have h_step_47702 : ∀ l, τ l * J = aux_sym_17 (aux_sym_833 F x y l) := fun l => by rw [h_step_3369, div_mul_cancel₀ _ h_step_35628.ne']
  have h_step_31128 : ∀ l, 0 ≤ τ l := fun l => by
    rw [h_step_3369]
    exact div_nonneg (Real.log_nonneg (le_max_left _ _)) h_step_35628.le
  have h_step_18726 : aux_sym_833 F x y 0 = x := rfl
  have aux_sym_10234 : aux_sym_833 F x y 1 = y := rfl
  have hz2 : aux_sym_833 F x y 2 = aux_sym_2598 F x y := rfl
  have hzJ : ∀ l, aux_sym_17 (aux_sym_833 F x y l) ≤ J / 4 := by
    intro l
    rw [aux_sym_10873]
    fin_cases l
    · show aux_sym_17 x ≤ _
      linarith
    · show aux_sym_17 y ≤ _
      linarith
    · show aux_sym_17 (aux_sym_2598 F x y) ≤ _
      linarith
  have aux_sym_2075 : ∀ a c : ℝ, a ≤ c * aux_sym_9436 → a / J ≤ c * lam := fun a c h => by
    rw [h_step_4363, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right h h_step_35628.le
  have aux_sym_8119 : Real.log ((d : ℝ) + 2) ≤ s * aux_sym_9436 := by
    rw [aux_sym_4289, one_div, inv_mul_eq_div, le_div_iff₀ (show (0 : ℝ) < (K : ℝ) + e by linarith)]
    linarith
  obtain ⟨D, hD0, h_step_44293, h_step_22190⟩ := hN F hF h_step_31313
  have aux_sym_7333 : x * y * D ≠ 0 := mul_ne_zero (mul_ne_zero hx.ne' hy.ne') hD0
  have h_step_7713 : aux_sym_17 (x * y * D) ≤ k * J := by
    have h1 := AuxNs6682.Liouville.aux_le_lem_5133 (x * y) D
    have h2 := AuxNs6682.Liouville.aux_le_lem_5133 x y
    have h_step_52335 : (1 : ℝ) ≤ k := by exact_mod_cast aux_sym_6640
    have h3 : J ≤ (k : ℝ) * J := le_mul_of_one_le_left h_step_35628.le h_step_52335
    linarith
  have h_step_1097 : ∀ l, τ l = aux_sym_17 (aux_sym_833 F x y l) / J := fun l => by rw [h_step_3369]
  obtain ⟨p, hp, h_step_41104, hkp, h_step_17180⟩ := hC J (aux_sym_833 F x y) (mvpolyDef_72 F) mvpolyDef_280 (auxDef_7907 K (3 * h)) τ
    (auxDef_3299 (lam * ((1 + s) * (K + e) - κ * ((t₀ : ℝ) - 1))) (lam * (4 * h * (1 + s)))) (x * y * D)
    (by linarith)
    (fun l => ⟨(h_step_47702 l).ge, le_of_mul_le_mul_right (by rw [h_step_47702 l]; linarith [hzJ l]) h_step_35628⟩)
    (fun i => ⟨of_mvpoly_log_lem_3 hF.1 h_step_28154 aux_sym_6640 aux_sym_9303 (hQl.trans h_step_55646) i, eval_eq_zero_of_mvpoly_lem_13 F x y
        i⟩)
    (by
      intro j hj
      rcases j with _ | _ | j
      · obtain ⟨h_step_29846, h_step_9689⟩ := aux_le_lem_10302 hG h_step_18255 h_step_44340 h_step_27322 h_step_4363 aux_sym_4289
        refine ⟨fun f => ⟨aux_lem_12757 aux_sym_6640 h_step_35628.le 0 f, ?_, ?_, ?_⟩, ?_, h_step_29846, ?_⟩
        · fin_cases f
          · show K ≤ k
            omega
          · show 0 ≤ k
            omega
        · rw [eval_eq_of_mvpoly_lem_28]
          fin_cases f
          · exact hy
          · exact one_pos
        · rw [eval_eq_of_mvpoly_lem_28]
          fin_cases f
          · exact hzJ 1
          · show aux_sym_17 1 ≤ J / 4
            rw [AuxNs6682.Liouville.aux_eq_zero_lem_1788 (by norm_num)]
            positivity
        · intro f f' hff
          rw [eval_eq_of_mvpoly_lem_28, eval_eq_of_mvpoly_lem_28]
          fin_cases f <;> fin_cases f' <;> simp at hff ⊢ <;> first | exact isCoprime_one_right |
              exact isCoprime_one_left
        · rw [Fin.sum_univ_two, eval_eq_of_mvpoly_lem_28, eval_eq_of_mvpoly_lem_28]
          show _ ≤ ((K : ℕ) : ℝ) * (aux_sym_17 y / J) + ((0 : ℕ) : ℝ) * (aux_sym_17 1 / J)
          rw [Nat.cast_zero, zero_mul, add_zero]
          exact h_step_9689
      · obtain ⟨h_step_33313, h_step_17653⟩ := aux_le_lem_5476 hG h_step_18255 h_step_45971 h_step_44340 h_step_27322 h_step_4363 aux_sym_4289
        refine ⟨fun f => ⟨aux_lem_12757 aux_sym_6640 h_step_35628.le (0 + 1) f, ?_, ?_, ?_⟩, ?_, h_step_33313, ?_⟩
        · fin_cases f
          · show 3 * h ≤ k
            omega
          · show 3 * h ≤ k
            omega
        · rw [eval_eq_of_mvpoly_lem_27]
          fin_cases f
          · exact hx
          · exact hy
        · rw [eval_eq_of_mvpoly_lem_27]
          fin_cases f
          · exact hzJ 0
          · exact hzJ 1
        · intro f f' hff
          rw [eval_eq_of_mvpoly_lem_27, eval_eq_of_mvpoly_lem_27]
          fin_cases f <;> fin_cases f' <;> simp at hff ⊢ <;> first | exact hxy | exact hxy.symm
        · rw [Fin.sum_univ_two, eval_eq_of_mvpoly_lem_27, eval_eq_of_mvpoly_lem_27]
          exact h_step_17653
      · omega)
    aux_sym_7333 h_step_7713
  have h_step_2274 : τ 0 ≤ (1 + s) * lam := by
    rw [h_step_1097 0]
    exact aux_sym_2075 _ _ (by rw [h_step_18726]; linarith)
  have h_step_41015 : τ 1 ≤ (1 + s) * lam := by
    rw [h_step_1097 1]
    exact aux_sym_2075 _ _ (by rw [aux_sym_10234]; linarith)
  have h_step_43447 : τ 2 ≤ ((d : ℝ) * (1 + s) - κ) * lam := by
    rw [h_step_1097 2]
    refine aux_sym_2075 _ _ ?_
    rw [hz2]
    have := mul_nonneg (mul_nonneg aux_sym_6653 hs0) h_step_18255.le
    linarith
  obtain ⟨P, hP, h_step_22978⟩ := h_step_22190 x y hx hy hxy hm p hp hkp h_step_41104 lam s τ h_step_41741 hs0 (h_step_31128 0) h_step_2274 (h_step_31128 1)
      h_step_41015 (h_step_31128 2) h_step_43447
  exact h_step_22978 (h_step_17180 P hP)

end aux_sym_4781.AuxNs6450
