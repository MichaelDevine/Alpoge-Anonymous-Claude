module

public import Proofs.Measure.MeasureGaloisNumberField244
public import Proofs.General.CardEq

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964.MeasureGaloisNs132
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field aux_sym_10207.aux_sym_141.AuxNs5544

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem exp_le_of_log_lem_19 {x B : ℝ} (h : Real.log x ≤ B) : |x| ≤ Real.exp B := by
  rcases eq_or_ne x 0 with rfl | hx
  · simpa using (Real.exp_pos B).le
  · rw [← Real.exp_log_eq_abs hx]
    exact Real.exp_le_exp.mpr h

theorem aux_le_lem_3489 (q d : ℕ) (hd : 0 < d) : q ≤ d * (q / d + 1) ∧ d * (q / d + 1) ≤ q + d := by
  have h1 := Nat.div_add_mod q d
  have h2 := Nat.mod_lt q hd
  rw [mul_add, mul_one]
  generalize d * (q / d) = t at h1 ⊢
  generalize q % d = s at h1 h2
  omega

theorem aux_le_lem_447 (u Ω P : ℕ) (hP : 1 < P) (h_step_54887 : 1 ≤ Ω) (h_step_41113 : Ω ≤ u) :
    ∃ a : ℕ, u ≤ Ω * P ^ a ∧ Ω * P ^ a ≤ P * u := by
  have hex : ∃ a : ℕ, u ≤ Ω * P ^ a :=
    ⟨u, (Nat.lt_pow_self hP : u < P ^ u).le.trans (le_mul_of_one_le_left (Nat.zero_le _) h_step_54887)⟩
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
  · rw [h0, pow_zero, mul_one]
    exact h_step_41113.trans (le_mul_of_one_le_left (Nat.zero_le _) hP.le)
  · have aux_sym_2099 : ¬ u ≤ Ω * P ^ (Nat.find hex - 1) := Nat.find_min hex (by omega)
    have hs : Nat.find hex = Nat.find hex - 1 + 1 := by omega
    rw [hs, pow_succ, ← mul_assoc, mul_comm P u]
    exact Nat.mul_le_mul_right P (not_le.mp aux_sym_2099).le

set_option maxHeartbeats 800000 in
theorem exp_le_lem_332 : ∃ c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c →
    ∀ (m m' r q : ℕ), 1 ≤ m → m ≤ m' → 1 ≤ r → r ≤ m' → (m' : ℝ) ≤ E.Z → m' ≤ E.sc.n →
      aux_sym_7570 E.w E.sc m q → E.AuxNs421 m r q → (q : ℝ) * E.Υ ≤ Real.exp (E.Z ^ 2) →
      ∃ S : AuxNs6424, S.P = E.P ∧ S.υ = E.υ ∧ S.r = r ∧ q ≤ S.Ω ∧ (S.Ω : ℝ) - q ≤ (E.P : ℝ) ^ r ∧
        aux_sym_7570 E.w E.sc m (S.N 0) ∧ aux_sym_7570 E.w E.sc m S.Ω ∧ (∀ j ≤ r, aux_sym_7570 E.w E.sc m' (S.N j)) ∧
        aux_sym_7570 E.w E.sc m' S.aux_sym_3030 ∧ (∀ j ≤ r, E.AuxNs421 m r (S.N j)) ∧ E.AuxNs421 m r S.Ω ∧ E.Υ * S.aux_sym_3030 ≤ S.N r ∧
        E.sc.Y ^ m' * (E.P : ℝ) ^ r * (E.Υ : ℝ) ^ 2 ≤ S.aux_sym_3030 ∧ E.Υ * S.Ω ≤ S.aux_sym_3030 ∧ S.N 0 * E.Υ ≤ E.top ∧
        (S.Ω : ℝ) * E.Υ ≤ 2 * Real.exp (E.Z ^ 2) := by
  refine ⟨7, ?_⟩
  intro E hE m m' r q hm hmm' hr h_step_33433 h_step_38147 hmn h_step_12497 h_step_52402 hqX
  obtain ⟨hS1, hS2, -⟩ := h_step_52402
  have h_step_25930 : 5 ≤ E.P := E.aux_sym_10850
  have h_step_5230 : 0 < E.P := by omega
  have hP1 : 1 < E.P := by omega
  have h_step_18621 : (5 : ℝ) ≤ E.P := by exact_mod_cast h_step_25930
  have h_step_1015 : (1 : ℝ) < E.P := by linarith
  have h_step_4657 : (0 : ℝ) < E.P := by linarith
  have aux_sym_5944 : (100 : ℝ) ≤ E.Z := E.aux_sym_5516
  have h_step_1054 : (0 : ℝ) ≤ E.Z := by linarith
  have h_step_29256 : 2 * E.Z ≤ E.Z ^ 2 := by nlinarith
  have h_step_20916 : 0 < E.Υ := pow_pos h_step_5230 _
  have h_step_42166 : 1 ≤ E.Υ := h_step_20916
  have h_step_44419 : (E.Υ : ℝ) = (E.P : ℝ) ^ E.υ := by simp [AuxNs3964.Υ]
  have h_step_25473 : (1 : ℝ) ≤ E.Υ := by exact_mod_cast h_step_42166
  have h_step_39778 : 1 ≤ E.P ^ r := Nat.one_le_pow _ _ h_step_5230
  have h_step_22913 : E.P ^ r ≤ q := le_trans (le_mul_of_one_le_right (Nat.zero_le _) (Nat.one_le_pow _ _ h_step_20916)) hS2
  have aux_sym_1386 : 1 ≤ q := h_step_39778.trans h_step_22913
  set K : ℕ := ⌈E.Z ^ 2⌉₊ with h_step_23840
  have h_step_27326 : E.Z ^ 2 ≤ K := Nat.le_ceil _
  have hKr : (K : ℝ) ≤ E.Z ^ 2 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
  have h_step_48637 : Real.sqrt E.Z ≤ E.Z := by
    calc Real.sqrt E.Z ≤ Real.sqrt (E.Z ^ 2) := Real.sqrt_le_sqrt (by linarith)
      _ = E.Z := Real.sqrt_sq h_step_1054
  have hs0 : 0 ≤ Real.sqrt E.Z := Real.sqrt_nonneg _
  have hB : Real.exp (E.Z ^ 2) ≤ (E.P : ℝ) ^ K := by
    calc Real.exp (E.Z ^ 2) ≤ Real.exp (K : ℝ) := Real.exp_le_exp.mpr h_step_27326
      _ = Real.exp 1 ^ K := by rw [← Real.exp_nat_mul, mul_one]
      _ ≤ (E.P : ℝ) ^ K :=
        pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) K
  have h_step_40234 : (q : ℝ) ≤ Real.exp (E.Z ^ 2) :=
    (le_mul_of_one_le_right (Nat.cast_nonneg q) h_step_25473).trans hqX
  have h_step_26473 : q ≤ E.P ^ K := by
    have h : (q : ℝ) ≤ (E.P : ℝ) ^ K := h_step_40234.trans hB
    exact_mod_cast h
  have h_step_49671 : |E.sc.Y| ^ m' ≤ Real.exp (E.Z ^ 2) := by
    calc |E.sc.Y| ^ m' ≤ Real.exp (Real.sqrt E.Z) ^ m' :=
          pow_le_pow_left₀ (abs_nonneg _) (exp_le_of_log_lem_19 E.aux_sym_433) _
      _ = Real.exp (m' * Real.sqrt E.Z) := (Real.exp_nat_mul _ _).symm
      _ ≤ Real.exp (E.Z ^ 2) := Real.exp_le_exp.mpr (by
          rw [sq]; exact mul_le_mul h_step_38147 h_step_48637 hs0 h_step_1054)
  have hlo : |E.sc.lo| ≤ Real.exp (Real.sqrt E.Z) := exp_le_of_log_lem_19 E.aux_sym_8071
  have h_step_11329 : E.υ ≤ K + 1 := by
    have h_step_21650 : E.sc.lo ^ 2 ≤ Real.exp (E.Z ^ 2) := by
      calc E.sc.lo ^ 2 = |E.sc.lo| * |E.sc.lo| := by rw [← sq_abs, sq]
        _ ≤ Real.exp (Real.sqrt E.Z) * Real.exp (Real.sqrt E.Z) :=
          mul_le_mul hlo hlo (abs_nonneg _) (Real.exp_pos _).le
        _ = Real.exp (Real.sqrt E.Z + Real.sqrt E.Z) := (Real.exp_add _ _).symm
        _ ≤ Real.exp (E.Z ^ 2) := Real.exp_le_exp.mpr (by linarith)
    have h1 : (E.P : ℝ) ^ E.υ ≤ (E.P : ℝ) ^ (K + 1) := by
      calc (E.P : ℝ) ^ E.υ ≤ E.P * E.sc.lo ^ 2 := E.fld_189
        _ ≤ E.P * (E.P : ℝ) ^ K := by gcongr; exact h_step_21650.trans hB
        _ = (E.P : ℝ) ^ (K + 1) := by ring
    exact (pow_le_pow_iff_right₀ h_step_1015).mp h1
  have h_step_51941 : r ≤ K := by
    have h : (r : ℝ) ≤ K := by
      have : (r : ℝ) ≤ m' := by exact_mod_cast h_step_33433
      linarith
    exact_mod_cast h
  have h_step_55298 : |E.sc.lo| ≤ E.Υ := by
    have h2 : E.sc.lo ^ 2 ≤ E.Υ := by rw [h_step_44419]; exact E.fld_1571
    rcases le_or_gt |E.sc.lo| 1 with h | h
    · linarith
    · calc |E.sc.lo| ≤ |E.sc.lo| ^ 2 := le_self_pow₀ h.le two_ne_zero
        _ = E.sc.lo ^ 2 := sq_abs _
        _ ≤ E.Υ := h2
  obtain ⟨w, hw⟩ : ∃ w : ℕ, w = q / E.P ^ r + 1 := ⟨_, rfl⟩
  have h_step_22472 : 0 < w := by rw [hw]; exact Nat.succ_pos _
  obtain ⟨h_step_27023, h_step_27604⟩ := aux_le_lem_3489 q (E.P ^ r) (by omega)
  rw [← hw] at h_step_27023 h_step_27604
  obtain ⟨Ω, h_step_54887⟩ : ∃ Ω : ℕ, Ω = E.P ^ r * w := ⟨_, rfl⟩
  rw [← h_step_54887] at h_step_27023 h_step_27604
  have h_step_14907 : Ω ≤ 2 * q := by omega
  have h_step_12600 : 1 ≤ Ω := aux_sym_1386.trans h_step_27023
  have h_step_4440 : Ω ≤ E.P ^ (K + 1) := by
    calc Ω ≤ 2 * q := h_step_14907
      _ ≤ E.P * E.P ^ K := Nat.mul_le_mul (by omega) h_step_26473
      _ = E.P ^ (K + 1) := by ring
  have h_step_14155 : E.Υ ≤ E.P ^ (K + 1) := Nat.pow_le_pow_right h_step_5230 h_step_11329
  obtain ⟨aux_sym_3030, h_step_38269⟩ : ∃ aux_sym_3030 : ℕ,
      aux_sym_3030 = ⌈max (|E.sc.Y| ^ m' * (E.P : ℝ) ^ r * (E.Υ : ℝ) ^ 2) ((E.Υ : ℝ) * Ω)⌉₊ := ⟨_, rfl⟩
  have h_step_50838 : |E.sc.Y| ^ m' * (E.P : ℝ) ^ r * (E.Υ : ℝ) ^ 2 ≤ aux_sym_3030 :=
    h_step_38269 ▸ (le_max_left _ _).trans (Nat.le_ceil _)
  have h_step_750 : (E.Υ : ℝ) * Ω ≤ aux_sym_3030 := h_step_38269 ▸ (le_max_right _ _).trans (Nat.le_ceil _)
  have h_step_9212 : E.Υ * Ω ≤ aux_sym_3030 := by exact_mod_cast h_step_750
  have h_step_17026 : 1 ≤ aux_sym_3030 := le_trans (Nat.mul_le_mul h_step_42166 h_step_12600) h_step_9212
  have h_step_6240 : aux_sym_3030 ≤ E.P ^ (4 * K + 2) := by
    rw [h_step_38269, Nat.ceil_le]
    have h_step_32869 : (E.P : ℝ) ^ r ≤ (E.P : ℝ) ^ K := pow_le_pow_right₀ h_step_1015.le h_step_51941
    have h_step_9967 : (E.Υ : ℝ) ≤ (E.P : ℝ) ^ (K + 1) := by exact_mod_cast h_step_14155
    have h_step_37556 : (Ω : ℝ) ≤ (E.P : ℝ) ^ (K + 1) := by exact_mod_cast h_step_4440
    push_cast
    apply max_le
    · calc |E.sc.Y| ^ m' * (E.P : ℝ) ^ r * (E.Υ : ℝ) ^ 2
          ≤ (E.P : ℝ) ^ K * (E.P : ℝ) ^ K * ((E.P : ℝ) ^ (K + 1)) ^ 2 := by
            gcongr
            exact h_step_49671.trans hB
        _ = (E.P : ℝ) ^ (4 * K + 2) := by ring
    · calc (E.Υ : ℝ) * Ω ≤ (E.P : ℝ) ^ (K + 1) * (E.P : ℝ) ^ (K + 1) := by gcongr
        _ = (E.P : ℝ) ^ (2 * K + 2) := by ring
        _ ≤ (E.P : ℝ) ^ (4 * K + 2) := pow_le_pow_right₀ h_step_1015.le (by omega)
  obtain ⟨a, h_step_53403, h_step_2577⟩ := aux_le_lem_447 (E.Υ * aux_sym_3030) Ω E.P hP1 h_step_12600
    ((le_mul_of_one_le_left (Nat.zero_le _) h_step_42166).trans (h_step_9212.trans (le_mul_of_one_le_left (Nat.zero_le _) h_step_42166)))
  let S : AuxNs6424 := ⟨E.P, w, E.υ, a, r, aux_sym_3030, by omega, h_step_22472, hr, h_step_17026⟩
  have h_step_17338 : S.Ω = Ω := by rw [h_step_54887]; rfl
  have h_step_34918 : ∀ j, S.N j = Ω * E.P ^ (a + (r - j) * (E.υ + 1)) := fun j => by rw [← h_step_17338]; rfl
  have h_step_32555 : S.aux_sym_3030 = aux_sym_3030 := rfl
  have h_step_51392 : K ^ 2 + 8 * K + 5 ≤ ⌈E.Z ^ 5⌉₊ := by
    have h : ((K ^ 2 + 8 * K + 5 : ℕ) : ℝ) ≤ E.Z ^ 5 := by
      push_cast
      have h1 : (K : ℝ) ^ 2 ≤ (E.Z ^ 2 + 1) ^ 2 := pow_le_pow_left₀ hK0 hKr 2
      have hy : (1 : ℝ) ≤ E.Z ^ 2 := by linarith
      have h_step_17688 : E.Z ^ 2 ≤ (E.Z ^ 2) ^ 2 := le_self_pow₀ hy two_ne_zero
      have h5 : (E.Z ^ 2) ^ 2 * 100 ≤ E.Z ^ 5 := by
        have : E.Z ^ 5 = (E.Z ^ 2) ^ 2 * E.Z := by ring
        rw [this]; exact mul_le_mul_of_nonneg_left aux_sym_5944 (by positivity)
      linarith
    exact_mod_cast h.trans (Nat.le_ceil _)
  have h_step_47282 : S.N 0 * E.Υ ≤ E.top := by
    have aux_sym_4200 : r * (E.υ + 1) ≤ K * (K + 2) := Nat.mul_le_mul h_step_51941 (by omega)
    rw [h_step_34918]
    calc Ω * E.P ^ (a + (r - 0) * (E.υ + 1)) * E.Υ
        = Ω * E.P ^ a * E.P ^ (r * (E.υ + 1)) * E.Υ := by rw [Nat.sub_zero, pow_add]; ring
      _ ≤ E.P * (E.Υ * aux_sym_3030) * E.P ^ (K * (K + 2)) * E.P ^ (K + 1) :=
          Nat.mul_le_mul (Nat.mul_le_mul h_step_2577 (Nat.pow_le_pow_right h_step_5230 aux_sym_4200)) h_step_14155
      _ ≤ E.P * (E.P ^ (K + 1) * E.P ^ (4 * K + 2)) * E.P ^ (K * (K + 2)) * E.P ^ (K + 1) := by
          gcongr
      _ = E.P ^ (K ^ 2 + 8 * K + 5) := by ring
      _ ≤ E.P ^ ⌈E.Z ^ 5⌉₊ := Nat.pow_le_pow_right h_step_5230 h_step_51392
  have h_step_13616 : ∀ j, S.N j ≤ S.N 0 := fun j => by
    rw [h_step_34918, h_step_34918]
    exact Nat.mul_le_mul_left Ω (Nat.pow_le_pow_right h_step_5230
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) a))
  have h_step_44224 : ∀ j, S.N r ≤ S.N j := fun j => by
    rw [h_step_34918, h_step_34918]
    exact Nat.mul_le_mul_left Ω (Nat.pow_le_pow_right h_step_5230
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) a))
  have h_step_55656 : ∀ j, Ω ≤ S.N j := fun j => by
    rw [h_step_34918]; exact le_mul_of_one_le_right (Nat.zero_le _) (Nat.one_le_pow _ _ h_step_5230)
  have h_step_14791 : S.N 0 ≤ E.top := (le_mul_of_one_le_right (Nat.zero_le _) h_step_42166).trans h_step_47282
  have aux_sym_3331 : E.Υ * aux_sym_3030 ≤ S.N r := by
    rw [h_step_34918, Nat.sub_self, zero_mul, add_zero]; exact h_step_53403
  have aux_sym_5417 : ∀ N : ℕ, 1 ≤ N → N ≤ E.top → (Fintype.card E.w.D : ℝ) * Real.log N ≤ E.sc.T := by
    intro N hN1 h_step_41961
    have h_step_35174 : (1 : ℝ) ≤ N := by exact_mod_cast hN1
    have h_step_52805 : (N : ℝ) ≤ (E.P : ℝ) ^ ⌈E.Z ^ 5⌉₊ := by
      have : N ≤ E.P ^ ⌈E.Z ^ 5⌉₊ := h_step_41961
      exact_mod_cast this
    have aux_sym_6653 : (0 : ℝ) ≤ Fintype.card E.w.D := Nat.cast_nonneg _
    have h_step_660 : (Fintype.card E.w.D : ℝ) * Real.log E.P ≤ Real.log E.Z := by
      rw [← Real.log_pow]
      exact Real.log_le_log (pow_pos h_step_4657 _) E.pow_le
    have h_step_55398 : Real.log E.Z ≤ E.Z := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
    have h_step_21020 : 0 ≤ (Fintype.card E.w.D : ℝ) * Real.log E.P :=
      mul_nonneg aux_sym_6653 (Real.log_nonneg h_step_1015.le)
    have hu : (1 : ℝ) ≤ E.Z ^ 5 := one_le_pow₀ (by linarith)
    calc (Fintype.card E.w.D : ℝ) * Real.log N
        ≤ (Fintype.card E.w.D : ℝ) * Real.log ((E.P : ℝ) ^ ⌈E.Z ^ 5⌉₊) :=
          mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) h_step_52805) aux_sym_6653
      _ = (⌈E.Z ^ 5⌉₊ : ℝ) * ((Fintype.card E.w.D : ℝ) * Real.log E.P) := by
          rw [Real.log_pow]; ring
      _ ≤ (E.Z ^ 5 + 1) * E.Z :=
          mul_le_mul (Nat.ceil_lt_add_one (by positivity)).le (h_step_660.trans h_step_55398) h_step_21020 (by positivity)
      _ ≤ E.Z ^ 7 := by
          linarith [mul_nonneg (mul_nonneg h_step_1054 (by linarith : (0 : ℝ) ≤ E.Z ^ 5)) (by linarith : (0 : ℝ) ≤ E.Z - 2),
            le_mul_of_one_le_right h_step_1054 hu]
      _ ≤ E.sc.T := hE.2.1
  have h_step_14201 : aux_sym_3030 ≤ E.top :=
    (le_mul_of_one_le_left (Nat.zero_le _) h_step_42166).trans (aux_sym_3331.trans ((h_step_44224 0).trans h_step_14791))
  have h_step_54713 : E.sc.Y ^ m' * E.sc.lo ≤ aux_sym_3030 := by
    have h_step_33655 : 0 ≤ |E.sc.Y| ^ m' := pow_nonneg (abs_nonneg _) _
    have h_step_38332 : (1 : ℝ) ≤ (E.P : ℝ) ^ r * E.Υ := one_le_mul_of_one_le_of_one_le (one_le_pow₀ h_step_1015.le) h_step_25473
    calc E.sc.Y ^ m' * E.sc.lo ≤ |E.sc.Y ^ m' * E.sc.lo| := le_abs_self _
      _ = |E.sc.Y| ^ m' * |E.sc.lo| := by rw [abs_mul, abs_pow]
      _ ≤ |E.sc.Y| ^ m' * E.Υ := mul_le_mul_of_nonneg_left h_step_55298 h_step_33655
      _ ≤ |E.sc.Y| ^ m' * E.Υ * ((E.P : ℝ) ^ r * E.Υ) :=
          le_mul_of_one_le_right (mul_nonneg h_step_33655 (by positivity)) h_step_38332
      _ = |E.sc.Y| ^ m' * (E.P : ℝ) ^ r * (E.Υ : ℝ) ^ 2 := by ring
      _ ≤ aux_sym_3030 := h_step_50838
  have h_step_33292 : ∀ N : ℕ, q ≤ N → N ≤ S.N 0 → E.AuxNs421 m r N := fun N h1 h2 =>
    And.intro (hS1.trans (by exact_mod_cast h1)) (And.intro (hS2.trans h1)
      (Or.inl ((Nat.mul_le_mul_right _ h2).trans h_step_47282)))
  refine ⟨S, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, h_step_47282, ?_⟩
  · rw [h_step_17338]; exact h_step_27023
  · rw [h_step_17338]
    have : (Ω : ℝ) ≤ q + (E.P ^ r : ℕ) := by exact_mod_cast h_step_27604
    push_cast at this
    linarith
  · exact And.intro (h_step_12497.1.trans (by exact_mod_cast h_step_27023.trans (h_step_55656 0)))
      (aux_sym_5417 _ (aux_sym_1386.trans (h_step_27023.trans (h_step_55656 0))) h_step_14791)
  · rw [h_step_17338]
    exact And.intro (h_step_12497.1.trans (by exact_mod_cast h_step_27023))
      (aux_sym_5417 _ h_step_12600 ((h_step_55656 0).trans h_step_14791))
  · intro j _
    have h_step_8074 : aux_sym_3030 ≤ S.N j :=
      (le_mul_of_one_le_left (Nat.zero_le _) h_step_42166).trans (aux_sym_3331.trans (h_step_44224 j))
    exact And.intro (h_step_54713.trans (by exact_mod_cast h_step_8074))
      (aux_sym_5417 _ (h_step_12600.trans (h_step_55656 j)) ((h_step_13616 j).trans h_step_14791))
  · rw [h_step_32555]
    exact And.intro h_step_54713 (aux_sym_5417 _ h_step_17026 h_step_14201)
  · intro j _
    exact h_step_33292 _ (h_step_27023.trans (h_step_55656 j)) (h_step_13616 j)
  · rw [h_step_17338]
    exact h_step_33292 _ h_step_27023 (h_step_55656 0)
  · rw [h_step_32555]; exact aux_sym_3331
  · rw [h_step_32555]
    have hY : E.sc.Y ^ m' ≤ |E.sc.Y| ^ m' := (le_abs_self _).trans (abs_pow _ _).le
    calc E.sc.Y ^ m' * (E.P : ℝ) ^ r * (E.Υ : ℝ) ^ 2
        ≤ |E.sc.Y| ^ m' * (E.P : ℝ) ^ r * (E.Υ : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hY (by positivity)) (by positivity)
      _ ≤ (aux_sym_3030 : ℝ) := h_step_50838
  · rw [h_step_32555, h_step_17338]; exact h_step_9212
  · rw [h_step_17338]
    have h2 : (Ω : ℝ) ≤ 2 * q := by exact_mod_cast h_step_14907
    calc (Ω : ℝ) * E.Υ ≤ 2 * q * E.Υ := by gcongr
      _ = 2 * ((q : ℝ) * E.Υ) := by ring
      _ ≤ 2 * Real.exp (E.Z ^ 2) := by linarith

end aux_sym_10207.AuxNs3964.MeasureGaloisNs132

end
