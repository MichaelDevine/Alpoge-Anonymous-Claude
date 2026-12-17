module

public import Proofs.Measure.MeasureGaloisNumberField26

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964.AuxNs6805
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem aux_le_lem_141 (E : AuxNs3964 L) : 1 ≤ E.sc.lo := by
  obtain ⟨⟨-, -, -, hβ, hlo, -⟩, -⟩ := E.aux_sym_7415
  have hT : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.aux_sym_5686
  have h_step_10953 : 1 ≤ E.g.β := le_trans (one_le_pow₀ hT) hβ
  have h_step_45884 : 1 ≤ E.g.β * E.sc.T := by nlinarith
  exact le_trans (one_le_pow₀ h_step_45884) hlo

theorem aux_le_lem_5276 : ∃ c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c → ∀ m r : ℕ, 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n →
    (r : ℝ) ≤ E.Z ^ 3 → ∃ e : ℕ, E.AuxNs421 m r (E.P ^ e) ∧ E.AuxNs421 m r (E.P ^ e * E.Υ ^ 2) ∧
      E.AuxNs421 m r (E.P ^ e * E.Υ ^ 4) := by
  refine ⟨0, fun E _ m r hm h_step_38147 _ hr => ?_⟩
  have aux_sym_5944 := E.aux_sym_5516
  have h_step_25930 : 5 ≤ E.P := E.aux_sym_10850
  have h_step_38716 : (5 : ℝ) ≤ E.P := by exact_mod_cast h_step_25930
  have hP0 : (0 : ℝ) < E.P := by linarith
  have h_step_660 : 1 ≤ Real.log E.P := by
    have h := Real.log_le_log (Real.exp_pos 1)
      (show Real.exp 1 ≤ (E.P : ℝ) by linarith [Real.exp_one_lt_d9])
    rwa [Real.log_exp] at h
  have h_step_26097 : √E.Z ≤ E.Z := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
  have h_step_27875 : 0 ≤ √E.Z := Real.sqrt_nonneg _
  have h_step_11548 := aux_le_lem_141 E
  have h_step_11329 : (E.υ : ℝ) ≤ 1 + 2 * √E.Z := by
    have h1 : (E.P : ℝ) ^ E.υ ≤ E.P * E.sc.lo ^ 2 := E.fld_189
    have h2 := Real.log_le_log (pow_pos hP0 _) h1
    rw [Real.log_pow, Real.log_mul hP0.ne' (pow_pos (by linarith) 2).ne', Real.log_pow] at h2
    push_cast at h2
    have h3 := E.aux_sym_8071
    by_contra hc
    push_neg at hc
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ E.υ - 1 by linarith) (show (0 : ℝ) ≤ Real.log E.P - 1 by linarith)]
  obtain ⟨s, hs⟩ : ∃ s : ℕ, s = ⌈E.Z ^ 3⌉₊ := ⟨_, rfl⟩
  have h_step_1054 : (0 : ℝ) ≤ E.Z := by linarith
  have h_step_49251 : E.Z ^ 3 ≤ s := by rw [hs]; exact Nat.le_ceil _
  have h_step_29490 : (s : ℝ) < E.Z ^ 3 + 1 := by rw [hs]; exact Nat.ceil_lt_add_one (pow_nonneg h_step_1054 3)
  have h_step_47961 : E.Z ≤ E.Z ^ 3 :=
    calc E.Z = E.Z * 1 := by ring
      _ ≤ E.Z * E.Z ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) h_step_1054
      _ = E.Z ^ 3 := by ring
  have h_step_19331 : E.Z * E.Z ≤ E.Z ^ 3 :=
    calc E.Z * E.Z = E.Z * E.Z * 1 := by ring
      _ ≤ E.Z * E.Z * E.Z := mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg h_step_1054 h_step_1054)
      _ = E.Z ^ 3 := by ring
  have hY : E.sc.Y ^ m ≤ (E.P : ℝ) ^ s := by
    refine (le_abs_self _).trans ?_
    rw [abs_pow]
    rcases eq_or_ne E.sc.Y 0 with h0 | h0
    · rw [h0, abs_zero, zero_pow (by omega)]
      exact (pow_pos hP0 _).le
    · have hA : 0 < |E.sc.Y| := abs_pos.2 h0
      rw [← Real.log_le_log_iff (pow_pos hA _) (pow_pos hP0 _), Real.log_pow, Real.log_pow, Real.log_abs]
      have h1 := E.aux_sym_433
      have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
      have h2 : (m : ℝ) * Real.log E.sc.Y ≤ m * √E.Z := mul_le_mul_of_nonneg_left h1 hm0
      have h3 : (m : ℝ) * √E.Z ≤ E.Z * E.Z := mul_le_mul h_step_38147 h_step_26097 h_step_27875 h_step_1054
      have h4 : (s : ℝ) ≤ s * Real.log E.P := by
        nlinarith [mul_nonneg (Nat.cast_nonneg s : (0 : ℝ) ≤ s) (show (0 : ℝ) ≤ Real.log E.P - 1 by linarith)]
      linarith
  have aux_sym_4200 : s + 7 * E.υ ≤ ⌈E.Z ^ 5⌉₊ := by
    have h5 : E.Z ^ 5 ≤ (⌈E.Z ^ 5⌉₊ : ℝ) := Nat.le_ceil _
    have h_step_52626 : 1 ≤ E.Z ^ 3 := one_le_pow₀ (by linarith)
    have h_step_41528 : 100 ^ 2 * E.Z ^ 3 ≤ E.Z ^ 5 := by
      have e : E.Z ^ 5 = E.Z ^ 2 * E.Z ^ 3 := by ring
      rw [e]
      exact mul_le_mul_of_nonneg_right (by nlinarith) (by linarith)
    have h : ((s + 7 * E.υ : ℕ) : ℝ) ≤ ⌈E.Z ^ 5⌉₊ := by push_cast; linarith
    exact_mod_cast h
  have hrs : r ≤ s := by exact_mod_cast hr.trans h_step_49251
  have h_step_2954 : E.Υ = E.P ^ E.υ := rfl
  have key : ∀ e', s + 2 * E.υ ≤ e' → e' + E.υ ≤ ⌈E.Z ^ 5⌉₊ → E.AuxNs421 m r (E.P ^ e') := by
    intro e' h1 h2
    refine ⟨?_, ?_, Or.inl ?_⟩
    · have h_step_44419 : ((E.Υ : ℕ) : ℝ) ^ 2 = (E.P : ℝ) ^ (2 * E.υ) := by
        rw [h_step_2954]
        push_cast
        rw [← pow_mul, mul_comm]
      rw [h_step_44419]
      push_cast
      calc E.sc.Y ^ m * (E.P : ℝ) ^ (2 * E.υ) ≤ (E.P : ℝ) ^ s * (E.P : ℝ) ^ (2 * E.υ) :=
            mul_le_mul_of_nonneg_right hY (by positivity)
        _ = (E.P : ℝ) ^ (s + 2 * E.υ) := by rw [pow_add]
        _ ≤ (E.P : ℝ) ^ e' := pow_le_pow_right₀ (by linarith) h1
    · rw [h_step_2954, ← pow_mul, ← pow_add]
      exact Nat.pow_le_pow_right (by omega) (by omega)
    · show E.P ^ e' * E.Υ ≤ E.P ^ ⌈E.Z ^ 5⌉₊
      rw [h_step_2954, ← pow_add]
      exact Nat.pow_le_pow_right (by omega) h2
  refine ⟨s + 2 * E.υ, key (s + 2 * E.υ) le_rfl (by omega), ?_, ?_⟩
  · have e2 : E.P ^ (s + 2 * E.υ) * E.Υ ^ 2 = E.P ^ (s + 4 * E.υ) := by
      rw [h_step_2954, ← pow_mul, ← pow_add]
      congr 1
      ring
    rw [e2]
    exact key (s + 4 * E.υ) (by omega) (by omega)
  · have aux_sym_755 : E.P ^ (s + 2 * E.υ) * E.Υ ^ 4 = E.P ^ (s + 6 * E.υ) := by
      rw [h_step_2954, ← pow_mul, ← pow_add]
      congr 1
      ring
    rw [aux_sym_755]
    exact key (s + 6 * E.υ) (by omega) (by omega)

theorem aux_lem_21933 : ∃ c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c → ∀ m r q : ℕ, 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n →
    (r : ℝ) ≤ E.Z ^ 3 → E.AuxNs421 m r q → aux_sym_7570 E.w E.sc m q := by
  refine ⟨7, fun E hE m r q _ _ _ _ hS => ?_⟩
  obtain ⟨hS1, hS2, aux_sym_6639⟩ := hS
  have aux_sym_5944 := E.aux_sym_5516
  have h_step_1054 : (0 : ℝ) ≤ E.Z := by linarith
  have h_step_25930 : 5 ≤ E.P := E.aux_sym_10850
  have hP0 : (0 : ℝ) < E.P := by exact_mod_cast (show 0 < E.P by omega)
  have h_step_11548 := aux_le_lem_141 E
  have h_step_42166 : (1 : ℝ) ≤ E.Υ := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne E.Υ)
  have aux_sym_1386 : 1 ≤ q := by
    have h : 1 ≤ E.P ^ r * E.Υ ^ 2 :=
      Nat.one_le_iff_ne_zero.2 (mul_ne_zero (pow_ne_zero _ (by omega)) (pow_ne_zero _ (NeZero.ne _)))
    omega
  have h_step_20738 : q ≤ E.top := by
    rcases aux_sym_6639 with h | h
    · exact le_trans (Nat.le_mul_of_pos_right q (Nat.pos_of_ne_zero (NeZero.ne E.Υ))) h
    · exact h.le
  refine ⟨?_, ?_⟩
  · have h_step_55298 : E.sc.lo ≤ (E.Υ : ℝ) ^ 2 := by
      have h1 : E.sc.lo ^ 2 ≤ (E.Υ : ℝ) := by
        have h := E.fld_1571
        show E.sc.lo ^ 2 ≤ ((E.P ^ E.υ : ℕ) : ℝ)
        push_cast
        exact h
      nlinarith [mul_nonneg (show (0 : ℝ) ≤ E.sc.lo - 1 by linarith) (show (0 : ℝ) ≤ E.sc.lo by linarith),
        mul_nonneg (show (0 : ℝ) ≤ (E.Υ : ℝ) - 1 by linarith) (show (0 : ℝ) ≤ (E.Υ : ℝ) by linarith)]
    rcases lt_or_ge (E.sc.Y ^ m) 0 with hneg | hnn
    · have h : E.sc.Y ^ m * E.sc.lo < 0 := mul_neg_of_neg_of_pos hneg (by linarith)
      have aux_sym_2439 : (0 : ℝ) ≤ q := Nat.cast_nonneg _
      linarith
    · exact le_trans (mul_le_mul_of_nonneg_left h_step_55298 hnn) hS1
  · have h_step_14299 : (1 : ℝ) ≤ q := by exact_mod_cast aux_sym_1386
    have h_step_7959 : Real.log q ≤ ⌈E.Z  ^ 5⌉₊ * Real.log E.P := by
      have h : (q : ℝ) ≤ (E.P : ℝ)    ^ ⌈E.Z ^ 5⌉₊ := by exact_mod_cast h_step_20738
      calc Real.log q ≤ Real.log ((E.P : ℝ) ^ ⌈E.Z ^ 5⌉₊) := Real.log_le_log (by linarith) h
        _ = _ := Real.log_pow _ _
    have hdP : (Fintype.card E.w.D    : ℝ) * Real.log E.P ≤ E.Z := by
      have h1 : (E.P : ℝ) ^ Fintype.card E.w.D ≤ E.Z := E.pow_le
      have h2 := Real.log_le_log (pow_pos hP0 _) h1
      rw [Real.log_pow] at h2
      have h3 := Real.log_le_sub_one_of_pos (show 0 < E.Z by linarith)
      linarith
    have h_step_32110 : 0 ≤ Real.log E.P   := Real.log_nonneg (by linarith [show (5 : ℝ) ≤ E.P by exact_mod_cast h_step_25930])
    have h_step_44724 : 0 ≤ E.Z ^ 5 := pow_nonneg h_step_1054 5
    have h_step_21260 : (⌈E.Z ^ 5⌉₊ : ℝ) ≤ E.Z ^ 5 + 1 := (Nat.ceil_lt_add_one h_step_44724).le
    have hT : E.Z ^ 7 ≤ E.sc.T :=     hE.2.1
    have aux_sym_6653 : (0 : ℝ) ≤ Fintype.card E.w.D := Nat.cast_nonneg _
    have aux_sym_10106 : E.Z ≤ E.Z ^ 6 := le_self_pow₀ (by linarith) (by norm_num)
    have h7 : 2 * E.Z ^ 6 ≤ E.Z ^     7 := by
      rw [pow_succ]
      nlinarith [pow_nonneg h_step_1054 6]
    calc (Fintype.card E.w.D : ℝ)     * Real.log q ≤ Fintype.card E.w.D * (⌈E.Z ^ 5⌉₊ * Real.log E.P) :=
          mul_le_mul_of_nonneg_left   h_step_7959 aux_sym_6653
      _ = ⌈E.Z ^ 5⌉₊ * (Fintype.card  E.w.D * Real.log E.P) := by ring
      _ ≤ (E.Z ^ 5 + 1) * E.Z := mul_le_mul h_step_21260 hdP (mul_nonneg aux_sym_6653 h_step_32110) (by linarith)
      _ = E.Z ^ 6 + E.Z := by ring
      _ ≤ E.Z ^ 7 := by linarith
      _ ≤ E.sc.T := hT

end aux_sym_10207.AuxNs3964.AuxNs6805

end
