module
public import Proofs.Measure.MeasureGaloisNumberField143

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace AuxNs4475

private theorem aux_le_lem_9323 (E : AuxNs3964 L) : (7 : ℝ) ≤ E.sc.Y := by
  have aux_sym_8036 : E.sc.ω.S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have h1 := E.sc.ω.aux_sym_7409
    rw [h, Finset.sum_empty] at h1
    exact zero_ne_one h1
  obtain ⟨P, hP⟩ := aux_sym_8036
  obtain ⟨-, h2⟩ := E.sc.aux_sym_7862 P hP
  have h7 : (7 : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast E.sc.ω.aux_sym_9979 P hP
  exact h7.trans h2

private theorem log_card_le_lem_108 (E : AuxNs3964 L) (hE : E.AuxNs149 7) :
    (Fintype.card E.w.D : ℝ) * Real.log (E.top : ℝ) ≤ E.sc.T := by
  have aux_sym_1266 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.aux_sym_5516
  have h_step_1054 : (0 : ℝ) < E.Z := lt_of_lt_of_le (by norm_num) E.aux_sym_5516
  have hP1 : (1 : ℝ) ≤ (E.P : ℝ) := by exact_mod_cast E.p.1.P.prop.one_lt.le
  have hP0 : (0 : ℝ) < (E.P : ℝ) := lt_of_lt_of_le one_pos hP1
  have htop : ((E.top : ℕ) : ℝ) = (E.P : ℝ) ^ ⌈E.Z ^ 5⌉₊ := by simp [AuxNs3964.top]
  rw [htop, Real.log_pow]
  have h_step_660 : (Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ) ≤ Real.log E.Z := by
    rw [← Real.log_pow]
    exact Real.log_le_log (pow_pos hP0 _) E.pow_le
  have h_step_55398 : Real.log E.Z ≤ E.Z := (Real.log_le_sub_one_of_pos h_step_1054).trans (by linarith)
  have hceil : (⌈E.Z ^ 5⌉₊ : ℝ) ≤ E.Z ^ 5 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have h_step_45699 : E.Z ≤ E.Z ^ 6 := by
    calc E.Z = E.Z ^ 1 := (pow_one _).symm
      _ ≤ E.Z ^ 6 := pow_le_pow_right₀ aux_sym_1266 (by norm_num)
  calc (Fintype.card E.w.D : ℝ) * (⌈E.Z ^ 5⌉₊ * Real.log (E.P : ℝ))
        = (⌈E.Z ^ 5⌉₊ : ℝ) * ((Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ)) := by ring
    _ ≤ (E.Z ^ 5 + 1) * E.Z := by
        apply mul_le_mul hceil (h_step_660.trans h_step_55398) _ (by positivity)
        exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hP1)
    _ ≤ E.Z ^ 7 := by
        nlinarith [mul_nonneg (sub_nonneg.2 h_step_45699) (by linarith : (0 : ℝ) ≤ E.Z - 1),
          mul_nonneg h_step_1054.le (by linarith [E.aux_sym_5516] : (0 : ℝ) ≤ E.Z - 2)]
    _ ≤ E.sc.T := hE.2.1

private theorem sqrt_le_lem_48 (E : AuxNs3964 L) : (E.υ : ℝ) ≤ 1 + 2 * Real.sqrt E.Z := by
  have hP1 : (1 : ℝ) < (E.P : ℝ) := by exact_mod_cast E.p.1.P.prop.one_lt
  have hP0 : (0 : ℝ) < (E.P : ℝ) := by linarith
  have h_step_26212 : 1 ≤ Real.log (E.P : ℝ) := by
    rw [Real.le_log_iff_exp_le hP0]
    have h5 : (5 : ℝ) ≤ (E.P : ℝ) := by exact_mod_cast E.aux_sym_10850
    have := Real.exp_one_lt_d9
    linarith
  have hpos : (0 : ℝ) < (E.P : ℝ) ^ E.υ := pow_pos hP0 _
  have hle : (E.P : ℝ) ^ E.υ ≤ (E.P : ℝ) * E.sc.lo ^ 2 := E.fld_189
  have h_step_21650 : E.sc.lo ^ 2 ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hle
    linarith
  have aux_sym_5417 := Real.log_le_log hpos hle
  rw [Real.log_pow, Real.log_mul hP0.ne' h_step_21650, Real.log_pow] at aux_sym_5417
  have hs : 0 ≤ Real.sqrt E.Z := Real.sqrt_nonneg _
  have h1 : (E.υ : ℝ) * Real.log (E.P : ℝ) ≤ (1 + 2 * Real.sqrt E.Z) * Real.log (E.P : ℝ) := by
    have := E.aux_sym_8071
    push_cast at aux_sym_5417
    nlinarith
  exact le_of_mul_le_mul_right h1 (by linarith)


theorem aux_sym_244 : ∃ c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c → ∀ m r : ℕ, (m : ℝ) ≤ E.Z → (r : ℝ) ≤ E.Z ^ 3 →
    E.AuxNs421 m r (auxDef_13921 E 2) ∧ E.AuxNs421 m r (auxDef_13921 E 3) ∧ E.AuxNs421 m r E.top ∧
      E.P ^ r ∣ auxDef_13921 E 2 ∧ E.P ^ r ∣ auxDef_13921 E 3 ∧ E.P ^ r ∣ E.top ∧
      auxDef_13921 E 3 * E.Υ ≤ auxDef_13921 E 2 ∧ auxDef_13921 E 2 * E.Υ ≤ E.top ∧ auxDef_13921 E 2 ≤ E.top ∧
      auxDef_13921 E 3 ≤ E.top ∧ r ≤ ⌈E.Z ^ 5⌉₊ := by
  refine ⟨7, fun E hE m r hm hr => ?_⟩
  have aux_sym_1266 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.aux_sym_5516
  have h_step_34391 : (100 : ℝ) ≤ E.Z := E.aux_sym_5516
  have hP1 : (1 : ℝ) < (E.P : ℝ) := by exact_mod_cast E.p.1.P.prop.one_lt
  have hP0 : (0 : ℝ) < (E.P : ℝ) := by linarith
  have h_step_43576 : 1 ≤ E.P := E.p.1.P.prop.one_lt.le
  have h_step_26212 : 1 ≤ Real.log (E.P : ℝ) := by
    rw [Real.le_log_iff_exp_le hP0]
    have h5 : (5 : ℝ) ≤ (E.P : ℝ) := by exact_mod_cast E.aux_sym_10850
    have := Real.exp_one_lt_d9
    linarith
  set N := ⌈E.Z ^ 5⌉₊ with hN
  have h_step_25364 : E.Z ^ 5 ≤ (N : ℝ) := Nat.le_ceil _
  have hs0 : 0 ≤ Real.sqrt E.Z := Real.sqrt_nonneg _
  have hss : Real.sqrt E.Z * Real.sqrt E.Z = E.Z := Real.mul_self_sqrt (by linarith)
  have hs1 : 1 ≤ Real.sqrt E.Z := by nlinarith
  have h_step_48637 : Real.sqrt E.Z ≤ E.Z := by nlinarith
  have h_step_11329 := sqrt_le_lem_48 E
  have hZ2 : (15 : ℝ) ≤ E.Z ^ 2 := by nlinarith
  have h_step_52626 : E.Z ^ 3 = E.Z * E.Z ^ 2 := by ring
  have h_step_41528 : E.Z ^ 5 = E.Z ^ 3 * E.Z ^ 2 := by ring
  have h_step_10151 : 15 * E.Z ≤ E.Z ^ 3 := by nlinarith
  have h_step_19331 : E.Z ^ 2 ≤ E.Z ^ 3 := by nlinarith
  have h_step_5031 : E.Z ^ 3 * 15 ≤ E.Z ^ 5 := by rw [h_step_41528]; exact mul_le_mul_of_nonneg_left hZ2 (by positivity)
  have h_step_25585 : E.Z ^ 2 + 10 * E.Z + 5 ≤ E.Z ^ 5 := by nlinarith
  have h_step_23136 : 2 * E.Z ^ 3 ≤ E.Z ^ 5 := by nlinarith
  have h_step_38270 : (r : ℝ) + 5 * (E.υ : ℝ) + 5 ≤ (N : ℝ) := by nlinarith
  have aux_sym_4200 : r + 5 * E.υ + 5 ≤ N := by exact_mod_cast h_step_38270
  have h_step_2954 : ((E.Υ : ℕ) : ℝ) = (E.P : ℝ) ^ E.υ := by simp [AuxNs3964.Υ]
  have aux_sym_4289 : ∀ j, ((AuxNs4475.auxDef_13921 E j : ℕ) : ℝ) = (E.P : ℝ) ^ (N - j * E.υ) := fun j => by
    simp [AuxNs4475.auxDef_13921, hN]
  have htop : E.top = E.P ^ N := rfl
  have h_step_10118 := aux_le_lem_9323 E
  have h_step_45257 : Real.log E.sc.Y ≤ Real.sqrt E.Z := E.aux_sym_433
  have h_step_31370 : E.sc.Y ^ m * ((E.Υ : ℕ) : ℝ) ^ 2 ≤ (E.P : ℝ) ^ (N - 3 * E.υ) := by
    rw [h_step_2954, ← Real.log_le_log_iff (mul_pos (pow_pos (by linarith) _) (pow_pos (pow_pos hP0 _) _)) (pow_pos hP0 _),
      Real.log_mul (pow_pos (by linarith) _).ne' (pow_pos (pow_pos hP0 _) _).ne']
    simp only [Real.log_pow]
    rw [Nat.cast_sub (by omega)]
    push_cast
    have h_step_5984 : 0 ≤ Real.log E.sc.Y := Real.log_nonneg (by linarith)
    have h_step_50965 : (m : ℝ) * Real.log E.sc.Y ≤ E.Z * Real.sqrt E.Z :=
      mul_le_mul hm h_step_45257 h_step_5984 (by linarith)
    have h_step_2175 : (E.υ : ℝ) * Real.log (E.P : ℝ) ≤ (1 + 2 * Real.sqrt E.Z) * Real.log (E.P : ℝ) :=
      mul_le_mul_of_nonneg_right h_step_11329 (by linarith)
    have h_step_2030 : E.Z * Real.sqrt E.Z + 5 + 10 * Real.sqrt E.Z ≤ (N : ℝ) := by nlinarith
    have aux_sym_969 : (E.Z * Real.sqrt E.Z + 5 + 10 * Real.sqrt E.Z) * Real.log (E.P : ℝ) ≤ N * Real.log (E.P : ℝ) :=
      mul_le_mul_of_nonneg_right h_step_2030 (by linarith)
    have aux_sym_9068 : E.Z * Real.sqrt E.Z ≤ E.Z * Real.sqrt E.Z * Real.log (E.P : ℝ) :=
      le_mul_of_one_le_right (by positivity) h_step_26212
    nlinarith
  have h_step_32609 : ∀ j, 2 ≤ j → j ≤ 3 → E.AuxNs421 m r (AuxNs4475.auxDef_13921 E j) := fun j hj2 h_step_16832 => by
    have h_step_37306 : j * E.υ ≤ 3 * E.υ := Nat.mul_le_mul_right _ h_step_16832
    have h_step_37610 : 2 * E.υ ≤ j * E.υ := Nat.mul_le_mul_right _ hj2
    refine ⟨?_, ?_, Or.inl ?_⟩
    · rw [aux_sym_4289 j]
      refine h_step_31370.trans (pow_le_pow_right₀ hP1.le (by omega))
    · change E.P ^ r * (E.P ^ E.υ) ^ 2 ≤ E.P ^ (N - j * E.υ)
      rw [← pow_mul, ← pow_add]
      exact Nat.pow_le_pow_right h_step_43576 (by omega)
    · change E.P ^ (N - j * E.υ) * E.P ^ E.υ ≤ E.P ^ N
      rw [← pow_add]
      exact Nat.pow_le_pow_right h_step_43576 (by omega)
  have h_step_43518 : AuxNs4475.auxDef_13921 E 3 ≤ E.top := Nat.pow_le_pow_right h_step_43576 (by omega)
  have h_step_31538 : AuxNs4475.auxDef_13921 E 2 ≤ E.top := Nat.pow_le_pow_right h_step_43576 (by omega)
  have aux_sym_6639 : E.AuxNs421 m r (AuxNs4475.auxDef_13921 E 3) := h_step_32609 3 (by norm_num) le_rfl
  have hS2 : E.AuxNs421 m r (AuxNs4475.auxDef_13921 E 2) := h_step_32609 2 le_rfl (by norm_num)
  have hST : E.AuxNs421 m r E.top := by
    refine ⟨?_, ?_, Or.inr rfl⟩
    · exact aux_sym_6639.1.trans (by exact_mod_cast h_step_43518)
    · exact aux_sym_6639.2.1.trans h_step_43518
  refine ⟨hS2, aux_sym_6639, hST, pow_dvd_pow _ (by omega), pow_dvd_pow _ (by omega), pow_dvd_pow _ (by omega), ?_, ?_, h_step_31538,
    h_step_43518, by omega⟩
  · change E.P ^ (N - 3 * E.υ) * E.P ^ E.υ ≤ E.P ^ (N - 2 * E.υ)
    rw [← pow_add]
    exact Nat.pow_le_pow_right h_step_43576 (by omega)
  · change E.P ^ (N - 2 * E.υ) * E.P ^ E.υ ≤ E.P ^ N
    rw [← pow_add]
    exact Nat.pow_le_pow_right h_step_43576 (by omega)

theorem aux_le_lem_1625 : ∃ c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c → ∀ (m r q q' : ℕ) (a : aux_sym_4209 L), E.AuxNs2627 m a q →
    E.AuxNs421 m r q' → q' ≤ E.top → E.AuxNs2627 m a q' := by
  refine ⟨7, fun E hE m r q q' a h_step_20527 h_step_52402 hle => ?_⟩
  obtain ⟨h1, h2, h3, h4, -, -⟩ := h_step_20527
  have h_step_10118 := aux_le_lem_9323 E
  have h_step_22646 : ((E.Υ : ℕ) : ℝ) = (E.P : ℝ) ^ E.υ := by simp [AuxNs3964.Υ]
  have h_step_42166 : (1 : ℝ) ≤ ((E.Υ : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)
  have hlo : E.sc.lo ≤ ((E.Υ : ℕ) : ℝ) ^ 2 := by
    rcases le_total E.sc.lo 1 with hl | hl
    · nlinarith
    · have hsq : E.sc.lo ^ 2 ≤ (E.P : ℝ) ^ E.υ := E.fld_1571
      rw [← h_step_22646] at hsq
      nlinarith
  have h_step_14814 : (1 : ℝ) ≤ E.sc.Y ^ m := one_le_pow₀ (by linarith)
  have hq' : (0 : ℝ) < q' := by
    have := h_step_52402.1
    nlinarith
  refine ⟨h1, h2, h3, h4, ?_, ?_⟩
  · exact (mul_le_mul_of_nonneg_left hlo (by linarith)).trans h_step_52402.1
  · refine (mul_le_mul_of_nonneg_left (Real.log_le_log hq' (show (q' : ℝ) ≤ ((E.top : ℕ) : ℝ) by exact_mod_cast hle)) (Nat.cast_nonneg _)).trans ?_
    exact log_card_le_lem_108 E hE

end AuxNs4475

end aux_sym_10207.AuxNs3964

end
