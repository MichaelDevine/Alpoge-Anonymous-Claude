import Proofs.Computability.Computable74
import Proofs.NumberField.NumberFieldLogFinset5

namespace aux_sym_5167.AuxNs191

def ridoutExplicitInternal (d t : ℕ) : ℕ := 2 ^ ((d + t + 2) ^ (2 * d + 4) ^ (24 * (t + 1) ^ 2 + 2) + 2) ^ 16000

theorem log_le_of_poly_lem_6 (f : Polynomial ℤ) : 0 ≤ Real.log (AuxNs382 f) := by
  rcases f.support.eq_empty_or_nonempty with h | ⟨i, hi⟩
  · simp [AuxNs382, h]
  · refine Real.log_nonneg ((show (1 : ℝ) ≤ |(f.coeff i : ℝ)| by
      exact_mod_cast Int.one_le_abs (Polynomial.mem_support_iff.1 hi)).trans ?_)
    exact Finset.single_le_sum (f := fun j => |(f.coeff j : ℝ)|) (fun j _ => abs_nonneg _) hi

theorem aux_lem_12564 {C C' : ℕ → ℕ → ℕ} (h : ∀ d t, 2 ≤ d → C d t ≤ C' d t) (hC : RidoutWithInternal C) :
    RidoutWithInternal C' := fun d t hd f hf hirr α hα S hS x y hx hy hxy hY =>
  hC d t hd f hf hirr α hα S hS x y hx hy hxy <| le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (h d t hd)) (by
    have h₁ := log_le_of_poly_lem_6 f
    have h₂ : 0 ≤ aux_decl_1018 S := Finset.sum_nonneg fun l _ => Real.log_natCast_nonneg l
    linarith)) hY

theorem aux_lem_9195 (d t : ℕ) : D.AuxNs2861.Poly (d + t) 30 (auxDef_12719 (logDef_85 (d + 2) t) (d + 2) (auxDef_2416 t) + 1) := by
  have aux_sym_5417 : Nat.log 2 (d + 2) < d + 2 := Nat.lt_two_pow_self.trans_le (Nat.pow_log_le_self 2 (by omega))
  have hd : D.AuxNs2861.Poly (d + t) 1 d := by rw [D.AuxNs2861.Poly, pow_one]; omega
  have ht : D.AuxNs2861.Poly (d + t) 1 t := by rw [D.AuxNs2861.Poly, pow_one]; omega
  have hl : D.AuxNs2861.Poly (d + t) 1 (Nat.log 2 (d + 2)) := by rw [D.AuxNs2861.Poly, pow_one]; omega
  generalize d + t = y at hd ht hl ⊢
  delta auxDef_12719 logDef_85 auxDef_2416
  apply D.AuxNs2861.Poly.mono
  case h =>
    repeat' with_reducible first
        | assumption | apply D.AuxNs2861.Poly.add | apply D.AuxNs2861.Poly.mul | apply D.AuxNs2861.Poly.aux_sym_60
        | apply D.AuxNs2861.Poly.pow | apply D.AuxNs2861.AuxNs4489.add | apply D.AuxNs2861.AuxNs4489.mul | apply D.AuxNs2861.AuxNs4489.aux_sym_60
        | apply D.AuxNs2861.AuxNs4489.pow | apply D.AuxNs2861.Poly.aux_sym_10904
        | exact D.AuxNs2861.Poly.const 1 (by decide) | exact D.AuxNs2861.Poly.const 3 (by decide)
        | exact D.AuxNs2861.Poly.const 5 (by decide)
  decide

theorem aux_le_lem_5026 (d t : ℕ) : 2 ^ (2 * (logDef_85 (d + 2) t - 1)) ≤ (2 * d + 4) ^ (24 * (t + 1) ^ 2 + 2) := by
  have hL : 2 ^ (Nat.log 2 (d + 2) + 1) ≤ 2 * d + 4 := by
    rw [pow_succ]
    have := Nat.pow_log_le_self 2 (show d + 2 ≠ 0 by omega)
    omega
  have hn : 2 * (logDef_85 (d + 2) t - 1) = (Nat.log 2 (d + 2) + 1) * (24 * (t + 1) ^ 2) + 2 := by
    have : logDef_85 (d + 2) t - 1 = 12 * (Nat.log 2 (d + 2) + 1) * (t + 1) ^ 2 + 1 := by unfold logDef_85; omega
    rw [this]
    ring
  rw [hn, pow_add 2, pow_mul 2, pow_add (2 * d + 4)]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left hL _) (Nat.pow_le_pow_left (by omega) _)

theorem aux_lem_25304 (d t : ℕ) : D.AuxNs2861.Poly ((d + t + 2) ^ (2 * d + 4) ^ (24 * (t + 1) ^ 2 + 2)) 30
    (aux_decl_936 (2 * (logDef_85 (d + 2) t - 1)) (auxDef_12719 (logDef_85 (d + 2) t) (d + 2) (auxDef_2416 t))) := by
  rw [D.AuxNs2861.Poly, aux_decl_936]
  exact (((Nat.pow_le_pow_left (aux_lem_9195 d t) _).trans
    (Nat.pow_le_pow_right (by positivity) (aux_le_lem_5026 d t))).trans_eq (pow_right_comm _ _ _)).trans
    (Nat.pow_le_pow_left (by omega) _)

theorem aux_le_lem_8208 (d t : ℕ) : auxDef_8614 (auxDef_8970 aux_sym_319.auxDef_26) d t ≤ ridoutExplicitInternal d t := by
  have aux_sym_5417 : Nat.log 2 (d + 2) < d + 2 := Nat.lt_two_pow_self.trans_le (Nat.pow_log_le_self 2 (by omega))
  have hz : d + t + 2 ≤ (d + t + 2) ^ (2 * d + 4) ^ (24 * (t + 1) ^ 2 + 2) :=
    (pow_one (d + t + 2)).symm.le.trans (Nat.pow_le_pow_right (by omega) (Nat.one_le_iff_ne_zero.2 (pow_ne_zero _ (by omega))))
  have h_step_16731 := aux_lem_25304 d t
  show D.AuxNs2861.AuxNs4489 ((d + t + 2) ^ (2 * d + 4) ^ (24 * (t + 1) ^ 2 + 2)) 16000 _
  generalize (d + t + 2) ^ (2 * d + 4) ^ (24 * (t + 1) ^ 2 + 2) = z at hz h_step_16731 ⊢
  have hd : D.AuxNs2861.Poly z 1 d := by rw [D.AuxNs2861.Poly, pow_one]; omega
  have ht : D.AuxNs2861.Poly z 1 t := by rw [D.AuxNs2861.Poly, pow_one]; omega
  have hl : D.AuxNs2861.Poly z 1 (Nat.log 2 (d + 2)) := by rw [D.AuxNs2861.Poly, pow_one]; omega
  delta auxDef_8614 auxDef_8970 auxDef_12041 auxDef_4321 aux_sym_319.auxDef_26 auxDef_1964 auxDef_8466 aux_sym_2643
  generalize aux_decl_936 (2 * (logDef_85 (d + 2) t - 1)) (auxDef_12719 (logDef_85 (d + 2) t) (d + 2) (auxDef_2416 t)) = m at h_step_16731 ⊢
  delta auxDef_5366 auxDef_12719 auxDef_4531 auxDef_11119 logDef_85 auxDef_2416
  apply D.AuxNs2861.AuxNs4489.mono
  case h =>
    repeat' with_reducible first
        | assumption | apply D.AuxNs2861.Poly.add | apply D.AuxNs2861.Poly.mul | apply D.AuxNs2861.Poly.aux_sym_60
        | apply D.AuxNs2861.Poly.pow | apply D.AuxNs2861.AuxNs4489.add | apply D.AuxNs2861.AuxNs4489.mul | apply D.AuxNs2861.AuxNs4489.aux_sym_60
        | apply D.AuxNs2861.AuxNs4489.pow | apply D.AuxNs2861.Poly.aux_sym_10904
        | exact D.AuxNs2861.Poly.const 1 (by decide) | exact D.AuxNs2861.Poly.const 3 (by decide)
        | exact D.AuxNs2861.Poly.const 5 (by decide)
  decide

theorem effectiveRidout : RidoutWithInternal ridoutExplicitInternal :=
  aux_lem_12564 (fun d t _ => aux_le_lem_8208 d t) (aux_lem_31012 aux_sym_319.aux_lem_16770).2.2.2.1

end aux_sym_5167.AuxNs191
