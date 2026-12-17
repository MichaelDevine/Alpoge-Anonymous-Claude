module

public import Proofs.Measure.MeasureZmodLog4
public import Proofs.General.AuxModule151
public import Proofs.Measure.MeasureMatrixDet16
public import Proofs.Measure.MeasureZmodLog10
public import Proofs.Measure.MeasureZmodDistLe61
public import Proofs.Measure.MeasureDistNnrealLe5
public import Proofs.Measure.MeasureDistSqrt2
public import Proofs.Measure.MeasureZmodLog24
public import Proofs.Measure.MeasureZmodDist37
public import Proofs.Measure.MeasureZmodDistLe45
public import Proofs.Measure.MeasureZmodDistLe43

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.aux_sym_7357

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207

variable {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ}
  [∀ α, NeZero (q α)] {p : σ → ℕ → ℝ → ℝ≥0} {lo U δ : ℝ}

private theorem aux_bijective_lem_11 {Q₀ q' : σ → ℕ} (d : ∀ α, ZMod (q' α)) :
    Function.Bijective fun a : (∀ α, ZMod (Q₀ α)) => zmodDef_292 a d := by
  have e : (fun a : (∀ α, ZMod (Q₀ α)) => zmodDef_292 a d) =
      ⇑(Equiv.addRight (fun α => ((d α).val : ZMod (Q₀ α)))) := by
    funext a; rfl
  rw [e]; exact Equiv.bijective _


private theorem card_of_zmod_log_lem_6 (hT : auxDef_12108 sc) (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    {q' : σ → ℕ} [∀ α, NeZero (q' α)] (hq : ∀ α, (q' α : ℝ) * sc.T ^ 4 ≤ q α)
    (y : AuxStruct302 w (∀ α, ZMod (q α))) {Q₀ Q : σ → ℕ} [∀ α, NeZero (Q₀ α)] [∀ α, NeZero (Q α)]
    (h_step_38679 : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q₀ α) (hQ : ∀ α, (Q α : ℝ) * sc.T ^ 4 ≤ Q₀ α)
    (h_step_46539 : ∀ α, (q' α : ℝ) * sc.T ^ 4 ≤ Q α) (h_step_183 : ∀ α, Real.log (Q₀ α) ≤ sc.T ^ (1 / 1000 : ℝ))
    (J₀ : ∀ α, w.AuxNs3805 sc (Q₀ α) (p α)) (J : ∀ α, w.AuxNs3805 sc (Q α) (p α))
    (h₀ : Le zmodDef_292 (AuxStruct302.aux_decl_151 fun α => (J₀ α).toAuxStruct96.toAuxStruct302) y (δ * √(Fintype.card σ))) :
    Le zmodDef_292 (AuxStruct302.aux_decl_151 fun α => (J α).toAuxStruct96.toAuxStruct302) (aux_decl_105 1 q' y)
      ((δ + aux_decl_302 sc 1) * √(Fintype.card σ)) := by
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 10)) hT.1
  have aux_sym_4786 : (0 : ℝ) < sc.T := by linarith
  have aux_sym_10464 : (4 : ℝ) ≤ sc.T ^ 10 :=
    le_trans (le_trans (le_trans (by norm_num : (4 : ℝ) ≤ 10 ^ 1)
      (pow_le_pow_right₀ (by norm_num) (by norm_num : 1 ≤ 5000))) hT.1) (le_self_pow₀ aux_sym_9572 (by norm_num))
  have aux_sym_7333 : (0 : ℝ) ≤ Fintype.card σ := Nat.cast_nonneg _
  have h_step_30010 : (0 : ℝ) ≤ (sc.T ^ 10)⁻¹ := by positivity
  have h_step_6031 : (sc.T ^ 10)⁻¹ ≤ 1 / 4 := by
    rw [one_div]; exact inv_anti₀ (by norm_num) aux_sym_10464
  have h_step_3981 : ∀ α, (q α : ℝ) ≤ (sc.T ^ 10)⁻¹ * Q₀ α := fun α => by
    rw [inv_mul_eq_div, le_div_iff₀ (by positivity)]; exact h_step_38679 α
  have h_step_51316 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
    calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
      _ = sc.T := Real.rpow_one _
  have h_step_27044 : ∀ α, (0 : ℝ) < q α := fun α => by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (q α))
  have h_step_20239 : ∀ α, (0 : ℝ) < Q₀ α := fun α => by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (Q₀ α))
  have h_step_38262 : ∀ α, Real.log (q α) ≤ sc.T := fun α => by
    have h_step_40118 : (q α : ℝ) ≤ Q₀ α :=
      le_trans (le_mul_of_one_le_right (h_step_27044 α).le (one_le_pow₀ aux_sym_9572)) (h_step_38679 α)
    exact le_trans (Real.log_le_log (h_step_27044 α) h_step_40118) (le_trans (h_step_183 α) h_step_51316)
  have h₁ := AuxNs6586.zmod_card_of_log_lem (sc := sc) q' J₀ y h₀ h_step_6031 h_step_30010 h_step_3981 h_step_38262
  have hn := AuxNs6586.card_of_log_nnreal_lem_7 hT hσ hQ h_step_183 J₀ J
  have hMod := AuxNs6586.card_of_log_nnreal_lem_12 hT hσ h_step_183 J₀ (S := ∑ α, Real.log (Q₀ α)) le_rfl
  have hw := AuxNs6586.finset_card_lem_4 (Q₀ := Q₀) aux_sym_9572 hq h_step_46539
  have h_step_31128 : (0 : ℝ) ≤ 2 * Fintype.card σ * (sc.T ^ 4)⁻¹ := by positivity
  have hτ1 : 2 * (Fintype.card σ : ℝ) * (sc.T ^ 4)⁻¹ ≤ 1 := by
    have h2 : (2 : ℝ) ≤ sc.T := le_trans (le_trans (by norm_num : (2 : ℝ) ≤ 10 ^ 1)
      (pow_le_pow_right₀ (by norm_num) (by norm_num : 1 ≤ 5000))) hT.1
    have h3 : (2 : ℝ) ≤ sc.T ^ 3 := le_trans h2 (le_self_pow₀ aux_sym_9572 (by norm_num))
    have h4 : 2 * sc.T ≤ sc.T ^ 4 := by
      calc 2 * sc.T ≤ sc.T ^ 3 * sc.T := mul_le_mul_of_nonneg_right h3 aux_sym_4786.le
        _ = sc.T ^ 4 := by ring
    have h_step_26114 : (Fintype.card σ : ℝ) ≤ sc.T := le_trans hσ h_step_51316
    rw [mul_inv_le_iff₀ (by positivity), one_mul]
    linarith
  have h₂ := AuxNs207.aux_lem_32676 (act' := fun B (V : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) => zmodDef_292 B V.1)
    (fun d => aux_bijective_lem_11 (Q₀ := Q) d.1) (AuxNs6586.zmod_lem_119 (Q₀ := Q₀) (Q := Q)) 1 hn hMod h_step_31128 hτ1
    (by simpa only using hw) h₁
  have h₃ := aux_lem_29895 (h_step_36240 := zmodDef_292) (fun _ _ => rfl) h₂
  refine aux_lem_29511 h₃ ?_
  have hS0 : 0 ≤ ∑ α, Real.log (Q₀ α) := Finset.sum_nonneg fun α _ =>
    Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne (Q₀ α)))
  have hS : ∑ α, Real.log (Q₀ α) ≤ sc.T := by
    calc ∑ α, Real.log (Q₀ α) ≤ ∑ _α : σ, sc.T ^ (1 / 1000 : ℝ) := Finset.sum_le_sum fun α _ => h_step_183 α
      _ = Fintype.card σ * sc.T ^ (1 / 1000 : ℝ) := by simp
      _ ≤ sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (1 / 1000 : ℝ) := mul_le_mul_of_nonneg_right hσ (by positivity)
      _ = sc.T ^ (1 / 1000 + 1 / 1000 : ℝ) := (Real.rpow_add aux_sym_4786 _ _).symm
      _ ≤ sc.T := by
        calc sc.T ^ (1 / 1000 + 1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
          _ = sc.T := Real.rpow_one _
  have hb := AuxNs6586.aux_sym_3816 hT aux_sym_7333 hσ h_step_31128 (by rw [mul_assoc]) hS0 hS
  nlinarith [hb]

theorem log_of_zmod_card_lem (hT : auxDef_12108 sc) (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) (hU : U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ)) {q' : σ → ℕ} [∀ α, NeZero (q' α)]
    (hq : ∀ α, (q' α : ℝ) * sc.T ^ 4 ≤ q α) (h_step_51167 : ∀ α, Real.log (q α) + 30 * Real.log sc.T ≤ U)
    (y : AuxStruct302 w (∀ α, ZMod (q α)))
    (hex : ∀ (Q : σ → ℕ) [∀ α, NeZero (Q α)], (∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α) →
      (∀ α, lo ≤ Real.log (Q α) ∧ Real.log (Q α) ≤ U + 30 * Real.log sc.T) →
      ∀ α, Nonempty (w.AuxNs3805 sc (Q α) (p α)))
    (h : AuxNs6750 sc p y lo U δ) : AuxNs6750 sc p (aux_decl_105 1 q' y) lo (U - 10 * Real.log sc.T) (δ + aux_decl_302 sc 2) := by
  intro Q _ hQq h_step_7095 J
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 10)) hT.1
  have aux_sym_4786 : (0 : ℝ) < sc.T := by linarith
  have h_step_10141 : 0 ≤ Real.log sc.T := Real.log_nonneg aux_sym_9572
  have h_step_27044 : ∀ α, (0 : ℝ) < q α := fun α => by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (q α))
  have h_step_18664 : ∀ α, (0 : ℝ) < Q α := fun α => by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (Q α))
  set Q₀ : σ → ℕ := fun α => ⌈max ((q α : ℝ) * sc.T ^ 10) ((Q α : ℝ) * sc.T ^ 4)⌉₊ with h_step_4449
  have h_step_37708 : ∀ α, max ((q α : ℝ) * sc.T ^ 10) ((Q α : ℝ) * sc.T ^ 4) ≤ Q₀ α := fun α => Nat.le_ceil _
  have h_step_20239 : ∀ α, (0 : ℝ) < Q₀ α := fun α =>
    lt_of_lt_of_le (lt_of_lt_of_le (mul_pos (h_step_27044 α) (pow_pos aux_sym_4786 10)) (le_max_left _ _)) (h_step_37708 α)
  have h_step_43644 : ∀ α, NeZero (Q₀ α) := fun α => ⟨by exact_mod_cast (h_step_20239 α).ne'⟩
  have h_step_28835 : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q₀ α := fun α => le_trans (le_max_left _ _) (h_step_37708 α)
  have h_step_53135 : ∀ α, (Q α : ℝ) * sc.T ^ 4 ≤ Q₀ α := fun α => le_trans (le_max_right _ _) (h_step_37708 α)
  have aux_sym_5665 : ∀ k : ℕ, sc.T ^ k = Real.exp (k * Real.log sc.T) := fun k => by
    rw [Real.exp_nat_mul, Real.exp_log aux_sym_4786]
  have h_step_54957 : ∀ α, Real.log (Q₀ α) ≤ U := fun α => by
    have hlq : 0 ≤ Real.log (q α) :=
      Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne (q α)))
    have e1 : (q α : ℝ) ≤ Real.exp (U - 30 * Real.log sc.T) :=
      (Real.log_le_iff_le_exp (h_step_27044 α)).mp (by linarith [h_step_51167 α])
    have e2 : (Q α : ℝ) ≤ Real.exp (U - 10 * Real.log sc.T) :=
      (Real.log_le_iff_le_exp (h_step_18664 α)).mp (by linarith [(h_step_7095 α).2])
    have hm1 : (q α : ℝ) * sc.T ^ 10 ≤ Real.exp (U - 6 * Real.log sc.T) := by
      rw [aux_sym_5665 10]
      calc (q α : ℝ) * Real.exp ((10 : ℕ) * Real.log sc.T)
          ≤ Real.exp (U - 30 * Real.log sc.T) * Real.exp ((10 : ℕ) * Real.log sc.T) :=
            mul_le_mul_of_nonneg_right e1 (Real.exp_pos _).le
        _ = Real.exp (U - 20 * Real.log sc.T) := by rw [← Real.exp_add]; congr 1; push_cast; ring
        _ ≤ Real.exp (U - 6 * Real.log sc.T) := Real.exp_le_exp.mpr (by linarith)
    have aux_sym_3668 : (Q α : ℝ) * sc.T ^ 4 ≤ Real.exp (U - 6 * Real.log sc.T) := by
      rw [aux_sym_5665 4]
      calc (Q α : ℝ) * Real.exp ((4 : ℕ) * Real.log sc.T)
          ≤ Real.exp (U - 10 * Real.log sc.T) * Real.exp ((4 : ℕ) * Real.log sc.T) :=
            mul_le_mul_of_nonneg_right e2 (Real.exp_pos _).le
        _ = Real.exp (U - 6 * Real.log sc.T) := by rw [← Real.exp_add]; congr 1; push_cast; ring
    have aux_sym_4735 : 1 ≤ Real.exp (U - 6 * Real.log sc.T) := Real.one_le_exp (by linarith [h_step_51167 α])
    have aux_sym_10464 : (2 : ℝ) ≤ sc.T ^ 6 :=
      le_trans (le_trans (le_trans (by norm_num : (2 : ℝ) ≤ 10 ^ 1)
        (pow_le_pow_right₀ (by norm_num) (by norm_num : 1 ≤ 5000))) hT.1) (le_self_pow₀ aux_sym_9572 (by norm_num))
    have h_step_2323 : Real.exp U = Real.exp (U - 6 * Real.log sc.T) * sc.T ^ 6 := by
      rw [aux_sym_5665 6, ← Real.exp_add]; congr 1; push_cast; ring
    have hlt : (Q₀ α : ℝ) < max ((q α : ℝ) * sc.T ^ 10) ((Q α : ℝ) * sc.T ^ 4) + 1 :=
      Nat.ceil_lt_add_one (le_trans (mul_pos (h_step_27044 α) (pow_pos aux_sym_4786 10)).le (le_max_left _ _))
    have hmax := max_le hm1 aux_sym_3668
    refine (Real.log_le_iff_le_exp (h_step_20239 α)).mpr ?_
    rw [h_step_2323]
    nlinarith
  have h_step_43500 : ∀ α, lo ≤ Real.log (Q₀ α) := fun α => by
    refine le_trans (h_step_7095 α).1 (Real.log_le_log (h_step_18664 α) ?_)
    refine le_trans ?_ (h_step_53135 α)
    exact le_mul_of_one_le_right (h_step_18664 α).le (one_le_pow₀ aux_sym_9572)
  have h_step_34666 := hex Q₀ h_step_28835 (fun α => ⟨h_step_43500 α, by linarith [h_step_54957 α]⟩)
  let J₀ : ∀ α, w.AuxNs3805 sc (Q₀ α) (p α) := fun α => (h_step_34666 α).some
  have h₀ := h Q₀ h_step_28835 (fun α => ⟨h_step_43500 α, h_step_54957 α⟩) J₀
  have h_step_183 : ∀ α, Real.log (Q₀ α) ≤ sc.T ^ (1 / 1000 : ℝ) := fun α => by linarith [h_step_54957 α]
  have h_step_46539 : ∀ α, (q' α : ℝ) * sc.T ^ 4 ≤ Q α := fun α => by
    have h_step_27720 : (0 : ℝ) ≤ q' α := Nat.cast_nonneg _
    calc (q' α : ℝ) * sc.T ^ 4 ≤ (q' α : ℝ) * sc.T ^ 10 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ aux_sym_9572 (by norm_num)) h_step_27720
      _ ≤ Q α := hQq α
  have he : aux_decl_302 sc 1 ≤ aux_decl_302 sc 2 := by
    unfold aux_decl_302; exact Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
  exact aux_lem_29511 (card_of_zmod_log_lem_6 hT hσ hq y h_step_28835 h_step_53135 h_step_46539 h_step_183 J₀ J h₀)
    (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _))

end aux_sym_10207.aux_sym_7357
