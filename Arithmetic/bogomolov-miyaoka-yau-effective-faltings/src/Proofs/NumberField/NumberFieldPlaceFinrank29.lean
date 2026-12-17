import Proofs.Integration.IntegralIntermediateFieldNumberField
import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace71
import Proofs.NumberField.NumberFieldPlaceFinrankLe50

noncomputable section

namespace aux_sym_5167.aux_sym_7037

open AuxNs6225 AuxNs6225.AuxNs9 Module NumberField AuxNs5946
open scoped Classical

theorem aux_sym_6533 : AuxNs6397 := by
  intro aux_sym_5374
  have h_step_10861 := aux_sym_5374.plain
  have aux_sym_9300 := aux_sym_5374.rel
  have h_step_29718 := aux_sym_5374.aux_sym_5528
  obtain ⟨c₀, aux_sym_6077, h_step_28572⟩ := AuxNs6397.aux_lem_30297
  refine ⟨fun d => 2 + |c₀ d|, by fun_prop, fun d => ?_⟩
  obtain ⟨CA, h_step_10688, hCA⟩ := h_step_28572 d
  refine ⟨2 + |CA|, by rw [h_step_10688], by positivity, ?_⟩
  intro F _ _ _ hd ι _ S t κ hS
  obtain ⟨P⟩ := h_step_29718 F
  have h_step_42921 : 0 ≤ aux_decl_142 F := (h_step_10861 F).2.2.2.1
  set k : FinitePlace F → ℕ := fun l => ⌊κ l / Real.log (P.p l)⌋₊ + 1 with hk
  set Q : ℕ := ∏ l ∈ S, P.p l ^ k l with hQ
  have h_step_17208 : Q ≠ 0 := Finset.prod_ne_zero_iff.2 fun l _ => pow_ne_zero _ (P.prime l).ne_zero
  have hQF : (Q : F) ≠ 0 := Nat.cast_ne_zero.2 h_step_17208
  have h_step_18664 : ∀ l : FinitePlace F, 0 < l (Q : F) := fun l => FinitePlace.pos_iff.2 hQF
  have hQl : ∀ l ∈ S, l (Q : F) < Real.exp (-κ l) := by
    intro l hl
    have hsplit : l (Q : F) =
        l ((P.p l : F) ^ k l) * ∏ l' ∈ S.erase l, l ((P.p l' : F) ^ k l') := by
      rw [hQ, Nat.cast_prod, map_prod, ← Finset.mul_prod_erase S _ hl]
      push_cast
      rfl
    rw [hsplit]
    have h_step_12352 : ∏ l' ∈ S.erase l, l ((P.p l' : F) ^ k l') ≤ 1 := by
      refine Finset.prod_le_one₀ (fun _ _ => by positivity) (fun l' _ => ?_)
      rw [map_pow]
      exact pow_le_one₀ (by positivity) (AuxNs3071.aux_sym_10893 l _)
    calc _ ≤ l ((P.p l : F) ^ k l) * 1 := mul_le_mul_of_nonneg_left h_step_12352 (by positivity)
      _ = _ := mul_one _
      _ < _ := (AuxNs3071.exp_log_le_of_number_field_lem P l (κ l) (hS l hl).1).1
  have hT : ∀ i, ∀ l ∈ S, l ((Q : F) * t l i) ≤ 1 := by
    intro i l hl
    rw [map_mul]
    calc l (Q : F) * l (t l i) ≤ Real.exp (-κ l) * Real.exp (κ l) :=
          mul_le_mul (hQl l hl).le ((hS l hl).2 i) (by positivity) (by positivity)
      _ = 1 := by rw [← Real.exp_add]; simp
  choose z' h_step_31173 h_step_28806 h_step_4527 using fun i =>
    hCA F hd S (fun l => (Q : F) * t l i) (Q ^ 2) (pow_ne_zero 2 h_step_17208) (hT i)
  refine ⟨fun i => z' i / Q, ?_, ?_⟩
  · intro l hl i
    have he : z' i / Q - t l i = (z' i - Q * t l i) / Q := by field_simp
    rw [he, map_div₀, div_lt_iff₀ (h_step_18664 l)]
    have h1 := h_step_28806 i l hl
    push_cast at h1
    rw [map_pow] at h1
    calc l (z' i - Q * t l i) ≤ l (Q : F) ^ 2 := h1
      _ = l (Q : F) * l (Q : F) := sq _
      _ < Real.exp (-κ l) * l (Q : F) := mul_lt_mul_of_pos_right (hQl l hl) (h_step_18664 l)
  · set n : ℝ := (finrank ℚ F : ℝ) with hn
    have hnpos : 0 < n := by rw [hn]; exact_mod_cast Module.finrank_pos
    set a : Option ι → F := fun o => o.elim 1 (fun i => z' i / Q) with ha
    set w : Option ι → F := fun o => o.elim (Q : F) z' with hw
    have haw : a = (Q : F)⁻¹ • w := by
      funext o
      cases o with
      | none => simp [a, w, hQF]
      | some i => simp [a, w, div_eq_inv_mul]
    have hw0 : w ≠ 0 := fun h => hQF (by simpa [w] using congrFun h none)
    have aux_sym_10764 : (fun o => up (a o)) = fun o : Option ι => o.elim 1 (fun i => up (z' i / Q)) := by
      funext o
      cases o <;> simp [a, up]
    have hrel := aux_sym_9300 F (Option ι) a
    rw [aux_sym_10764] at hrel
    have h_step_43670 : ht (fun i => up (z' i / (Q : F))) = Height.logHeight w / n := by
      have h_step_45958 : Height.logHeight a = Height.logHeight w := by
        rw [haw, Height.logHeight_eq_log_mulHeight, Height.mulHeight_smul_eq_mulHeight _
          (inv_ne_zero hQF), ← Height.logHeight_eq_log_mulHeight]
      rw [ht, ← h_step_45958, hrel, ← hn, mul_div_cancel_left₀ _ hnpos.ne']
    set B : ℝ := (Q : ℝ) ^ 2 * Real.exp (|CA| * (aux_decl_142 F + 1)) with hB
    have h_step_8187 : (1 : ℝ) ≤ Q := by exact_mod_cast Nat.one_le_iff_ne_zero.2 h_step_17208
    have aux_sym_4735 : 1 ≤ Real.exp (|CA| * (aux_decl_142 F + 1)) := Real.one_le_exp (by positivity)
    have h_step_35682 : 0 < B := by positivity
    have hwB : Height.logHeight w ≤ n * Real.log B := by
      refine AuxNs3071.aux_lem_1237 w hw0 B h_step_35682 (fun l o => ?_) (fun v o => ?_)
      · cases o with
        | none => exact AuxNs3071.aux_sym_10893 l Q
        | some i => exact h_step_31173 i l
      · cases o with
        | none =>
          show v (Q : F) ≤ B
          rw [AuxNs3071.eq_of_number_field_place_lem_14]
          nlinarith
        | some i =>
          show v (z' i) ≤ B
          refine (h_step_4527 i v).trans ?_
          push_cast
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2
            (mul_le_mul_of_nonneg_right (le_abs_self CA) (by linarith))) (by nlinarith [h_step_8187])
    have h_step_6634 : Real.log Q ≤ ∑ l ∈ S, (κ l + aux_sym_225 l) := by
      rw [hQ, Nat.cast_prod, Real.log_prod (fun l _ => by simp [(P.prime l).ne_zero])]
      refine Finset.sum_le_sum fun l hl => ?_
      push_cast
      rw [Real.log_pow]
      exact (AuxNs3071.exp_log_le_of_number_field_lem P l (κ l) (hS l hl).1).2
    have hsum : 0 ≤ ∑ l ∈ S, (κ l + aux_sym_225 l) := by
      refine Finset.sum_nonneg fun l hl => ?_
      have hp1 : (1 : ℝ) < P.p l := by exact_mod_cast (P.prime l).one_lt
      linarith [(hS l hl).1, P.le l, Real.log_pos hp1]
    have h_step_47213 : Real.log B = 2 * Real.log Q + |CA| * (aux_decl_142 F + 1) := by
      rw [hB, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_exp]
      push_cast
      ring
    rw [h_step_43670, div_le_iff₀ hnpos]
    have hfin : Real.log B ≤ (2 + |CA|) * (∑ l ∈ S, (κ l + aux_sym_225 l) + aux_decl_142 F + 1) := by
      rw [h_step_47213]
      nlinarith [abs_nonneg CA, mul_nonneg (abs_nonneg CA) hsum]
    calc Height.logHeight w ≤ n * Real.log B := hwB
      _ ≤ _ := by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hfin hnpos.le

end aux_sym_5167.aux_sym_7037
