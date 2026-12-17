module

public import Proofs.Scheme.MeasureSchemeGalois2

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964.AuxNs2764.AuxNs1879
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem card_le_lem_24 (E : AuxNs3964 L) : (Fintype.card E.w.D : ℝ) ≤ E.Z := by
  have aux_sym_5944 : (100 : ℝ) ≤ E.Z := E.aux_sym_5516
  have h1 : (1 : ℝ) + Fintype.card E.w.D * 1 ≤ (1 + 1) ^ Fintype.card E.w.D :=
    one_add_mul_le_pow (by norm_num) _
  have hP : (2 : ℝ) ≤ (E.p.1.P : ℕ) := by exact_mod_cast le_trans (by norm_num) E.aux_sym_10850
  have h2 : (2 : ℝ) ^ Fintype.card E.w.D ≤ ((E.p.1.P : ℕ) : ℝ) ^ Fintype.card E.w.D :=
    pow_le_pow_left₀ (by norm_num) hP _
  have h3 := E.pow_le
  norm_num at h1
  linarith

theorem exp_card_le_lem {E : AuxNs3964 L} (F : E.AuxNs1635) {k : ℕ} (hk : k < F.r) (h_step_26009 : E.Z ^ 10 ≤ E.sc.T) :
    (Fintype.card (aux_sym_8659 F k) : ℝ) ≤ Real.exp E.sc.T := by
  have hr := F.r_eq
  have aux_sym_5944 : (100 : ℝ) ≤ E.Z := E.aux_sym_5516
  have aux_sym_1266 : (1 : ℝ) ≤ E.Z := by linarith
  have hd := card_le_lem_24 E
  have h_step_25315 : (F.S.r : ℝ) ≤ E.Z := by rw [hr]; exact (Nat.cast_le.2 F.r_le).trans F.fld_2145
  have h_step_25930 : (5 : ℝ) ≤ ((E.p.1.P : ℕ) : ℝ) := by exact_mod_cast E.aux_sym_10850
  have h_step_32201 : ∀ (q : ℕ) [NeZero q],
      (Fintype.card (aux_sym_8728 E.w.D q) : ℝ) = Real.exp ((Fintype.card E.w.D : ℝ) * Real.log q) := by
    intro q _
    have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
    rw [← Real.log_pow, Real.exp_log (pow_pos hq _)]
    simp [aux_sym_8728, Fintype.card_pi, ZMod.card]
  have h_step_18557 : ∀ (q : ℕ) [NeZero q], (Fintype.card (aux_sym_8728 E.w.D q) : ℝ) = (q : ℝ) ^ Fintype.card E.w.D := by
    intro q _
    have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
    rw [h_step_32201, ← Real.log_pow, Real.exp_log (pow_pos hq _)]
  have h_step_20634 : ∀ j, j ≤ F.r → (F.S.N j : ℝ) ≤ E.top := by
    intro j hj
    rcases (F.side j hj).2.2 with h | h
    · have h_step_42166 : 1 ≤ E.Υ := Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
      exact_mod_cast (Nat.le_mul_of_pos_right _ h_step_42166).trans h
    · exact_mod_cast h.le
  set t : ℝ := (E.top : ℝ) ^ Fintype.card E.w.D with ht
  have h_step_19147 : (1 : ℝ) ≤ E.top := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne E.top)
  have aux_sym_799 : 1 ≤ t := one_le_pow₀ h_step_19147
  have h_step_30459 : (Fintype.card ((i : Fin k) → aux_sym_8728 E.w.D (F.S.N i)) : ℝ) ≤ t ^ k := by
    rw [Fintype.card_pi]; push_cast
    calc (∏ i : Fin k, (Fintype.card (aux_sym_8728 E.w.D (F.S.N i)) : ℝ)) ≤ ∏ _i : Fin k, t :=
          Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun i _ => by
            rw [h_step_18557]
            exact pow_le_pow_left₀ (Nat.cast_nonneg _) (h_step_20634 i (by have := i.isLt; omega)) _)
      _ = t ^ k := by simp
  have hBc : (Fintype.card ((i : Fin (F.S.r - k - 1)) → aux_sym_8728 E.w.D (F.S.N (k + (i + 2)))) : ℝ) ≤
      t ^ (F.S.r - k - 1) := by
    rw [Fintype.card_pi]; push_cast
    calc (∏ i : Fin (F.S.r - k - 1), (Fintype.card (aux_sym_8728 E.w.D (F.S.N (k + (i + 2)))) : ℝ)) ≤
          ∏ _i : Fin (F.S.r - k - 1), t :=
          Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun i _ => by
            rw [h_step_18557]
            exact pow_le_pow_left₀ (Nat.cast_nonneg _) (h_step_20634 _ (by have := i.isLt; omega)) _)
      _ = t ^ (F.S.r - k - 1) := by simp
  have hsum : t ^ k * t ^ (F.S.r - k - 1) ≤ t ^ F.S.r := by
    rw [← pow_add]; exact pow_le_pow_right₀ aux_sym_799 (by omega)
  have h_step_32406 : (Fintype.card (aux_sym_8659 F k) : ℝ) ≤ t ^ F.S.r := by
    simp only [aux_sym_8659, Fintype.card_prod, Nat.cast_mul]
    exact (mul_le_mul h_step_30459 hBc (Nat.cast_nonneg _) (by positivity)).trans hsum
  have h_step_660 : 0 ≤ Real.log ((E.p.1.P : ℕ) : ℝ) := Real.log_nonneg (by linarith)
  have h_step_41887 : (Fintype.card E.w.D : ℝ) * Real.log ((E.p.1.P : ℕ) : ℝ) ≤ Real.log E.Z := by
    rw [← Real.log_pow]; exact Real.log_le_log (by positivity) E.pow_le
  have h_step_55398 : Real.log E.Z ≤ E.Z := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hceil : (⌈E.Z ^ 5⌉₊ : ℝ) ≤ 2 * E.Z ^ 5 := by
    have := Nat.ceil_lt_add_one (pow_nonneg (by linarith : (0 : ℝ) ≤ E.Z) 5)
    have h1 : (1 : ℝ) ≤ E.Z ^ 5 := one_le_pow₀ aux_sym_1266
    linarith
  have h_step_30806 : ((E.top : ℕ) : ℝ) = ((E.p.1.P : ℕ) : ℝ) ^ ⌈E.Z ^ 5⌉₊ := by
    simp [AuxNs3964.top]
  have h_step_2030 : (F.S.r : ℝ) * Real.log t ≤ E.sc.T := by
    rw [ht, Real.log_pow, h_step_30806, Real.log_pow]
    have h0 : 0 ≤ (Fintype.card E.w.D : ℝ) * Real.log ((E.p.1.P : ℕ) : ℝ) :=
      mul_nonneg (Nat.cast_nonneg _) h_step_660
    have e1 : (F.S.r : ℝ) * ((Fintype.card E.w.D : ℝ) * ((⌈E.Z ^ 5⌉₊ : ℝ) * Real.log ((E.p.1.P : ℕ) : ℝ))) =
        (F.S.r : ℝ) * ((⌈E.Z ^ 5⌉₊ : ℝ) * ((Fintype.card E.w.D : ℝ) * Real.log ((E.p.1.P : ℕ) : ℝ))) := by ring
    rw [e1]
    have h_step_20387 : 2 * E.Z ^ 7 ≤ E.Z ^ 10 := by
      have h7 : 0 < E.Z ^ 7 := pow_pos (by linarith) 7
      have h23 : (2 : ℝ) ≤ E.Z ^ 3 := by linarith [le_self_pow₀ aux_sym_1266 (by norm_num : (3 : ℕ) ≠ 0)]
      calc 2 * E.Z ^ 7 ≤ E.Z ^ 3 * E.Z ^ 7 := mul_le_mul_of_nonneg_right h23 h7.le
        _ = E.Z ^ 10 := by ring
    calc (F.S.r : ℝ) * ((⌈E.Z ^ 5⌉₊ : ℝ) * ((Fintype.card E.w.D : ℝ) * Real.log ((E.p.1.P : ℕ) : ℝ)))
        ≤ E.Z * (2 * E.Z ^ 5 * E.Z) := by
          apply mul_le_mul h_step_25315 _ (by positivity) (by linarith)
          exact mul_le_mul hceil (h_step_41887.trans h_step_55398) h0 (by positivity)
      _ = 2 * E.Z ^ 7 := by ring
      _ ≤ E.sc.T := h_step_20387.trans h_step_26009
  calc (Fintype.card (aux_sym_8659 F k) : ℝ) ≤ t ^ F.S.r := h_step_32406
    _ = Real.exp (F.S.r * Real.log t) := by rw [← Real.log_pow, Real.exp_log (by positivity)]
    _ ≤ Real.exp E.sc.T := Real.exp_le_exp.2 h_step_2030

end aux_sym_10207.AuxNs3964.AuxNs2764.AuxNs1879

end
