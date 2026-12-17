import Proofs.Metric.DistLogSqrt2
import Proofs.Measure.MeasureMatrixTendstoDefs2

namespace aux_sym_4781.AuxNs4896
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_4249.AuxNs4096 aux_sym_10020 AuxStruct315

theorem aux_lem_7914 : auxDef_1439 := by
  intro A d U U' hU hU'
  have h := d.aux_lem_171 hU hU'
  rw [Fintype.card_unit, Nat.cast_one] at h
  have hs := d.nonpos _ (aux_sym_279.aux_lem_28282 hU hU')
  have hi := d.nonpos _ (aux_sym_279.aux_lem_2807 hU hU')
  have h0 : 0 ≤ logSumDef_32 A U U' :=
    tsum_nonneg fun _ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
  unfold logSumDef_32 at h0 ⊢
  exact ⟨h0, by linarith, by linarith, by linarith⟩

theorem aux_lem_23247 : evalDef_5 := by
  intro A d α f D x hx
  induction x with
  | atom a =>
    obtain ⟨aux_sym_4203, ha⟩ := hx
    refine ⟨aux_sym_4203, ?_⟩
    change -d.deg (f a) + 4 ≤ ((1 : ℕ) : ℝ) * (D + 4)
    rw [Nat.cast_one, one_mul]
    linarith
  | sup y z ih ih' =>
    obtain ⟨aux_sym_10634, aux_sym_8322⟩ := ih hx.1
    obtain ⟨wz, aux_sym_9322⟩ := ih' hx.2
    obtain ⟨-, -, h, -⟩ := aux_lem_7914 A d _ _ aux_sym_10634 wz
    refine ⟨aux_sym_279.aux_lem_28282 aux_sym_10634 wz, ?_⟩
    change -d.deg (y.eval f ⊔ z.eval f) + 4 ≤ ((aux_sym_8553 y + aux_sym_8553 z : ℕ) : ℝ) * (D + 4)
    push_cast
    linarith
  | inf y z ih ih' =>
    obtain ⟨aux_sym_10634, aux_sym_8322⟩ := ih hx.1
    obtain ⟨wz, aux_sym_9322⟩ := ih' hx.2
    obtain ⟨-, -, -, h⟩ := aux_lem_7914 A d _ _ aux_sym_10634 wz
    refine ⟨aux_sym_279.aux_lem_2807 aux_sym_10634 wz, ?_⟩
    change -d.deg (y.eval f ⊓ z.eval f) + 4 ≤ ((aux_sym_8553 y + aux_sym_8553 z : ℕ) : ℝ) * (D + 4)
    push_cast
    linarith

private theorem log_le_lem_320 (P : Nat.Primes) : Real.log 2 ≤ Real.log (P : ℕ) :=
  Real.log_le_log two_pos (mod_cast P.2.two_le)

private theorem log_le_lem_145 {f : Nat.Primes → ℝ} {η : ℝ} (hη : 0 < η) (P : Nat.Primes)
    (h : η < f P) : η * Real.log 2 ≤ Real.log (P : ℕ) * f P := by
  rw [mul_comm η]
  exact mul_le_mul (log_le_lem_320 P) h.le hη.le (Real.log_natCast_nonneg _)

theorem aux_lem_19970 : logFinsetCardDef := by
  classical
  intro s f X η hf hX hη
  refine ⟨s.filter (η < f ·), Finset.filter_subset _ _, ?_, fun P hPs hP => ?_⟩
  · rw [le_div_iff₀ (mul_pos hη (Real.log_pos one_lt_two)), ← nsmul_eq_mul, ← Finset.sum_const]
    refine (Finset.sum_le_sum fun P hP => log_le_lem_145 hη P (Finset.mem_filter.1 hP).2).trans
      (le_trans ?_ hX)
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun P hP _ =>
      mul_nonneg (Real.log_natCast_nonneg _) (hf P hP)
  · exact not_lt.1 fun h => hP (Finset.mem_filter.2 ⟨hPs, h⟩)

theorem aux_lem_4277 : logFinsetCardDef_12 := by
  intro f X η hf hs hX hη
  have hc : 0 < η * Real.log 2 := mul_pos hη (Real.log_pos one_lt_two)
  have hfin : {P : Nat.Primes | η < f P}.Finite :=
    (Filter.eventually_cofinite.1 (hs.tendsto_cofinite_zero.eventually (gt_mem_nhds hc))).subset
      fun P hP => not_lt.2 (log_le_lem_145 hη P hP)
  obtain ⟨B, -, hB, hP⟩ := aux_lem_19970 hfin.toFinset f X η (fun P _ => hf P)
    ((hs.sum_le_tsum _ fun P _ => mul_nonneg (Real.log_natCast_nonneg _) (hf P)).trans hX) hη
  exact ⟨B, hB, fun P h_step_55255 => not_lt.1 fun h => not_lt.2 (hP P (hfin.mem_toFinset.2 h) h_step_55255) h⟩

private theorem aux_exists_lem_67 {α : Type} {q : α → Prop} : ∀ {x : aux_sym_7815 α}, x.AuxNs366 q → ∃ a, q a
  | .atom a, h => ⟨a, h⟩
  | .sup x _, h => aux_exists_lem_67 (x := x) h.1
  | .inf x _, h => aux_exists_lem_67 (x := x) h.1

private theorem log_finset_le_lem_4 (A : aux_sym_279) (d : AuxNs273 A) {α : Type} (f : α → A.M.Sub Unit)
    (D η N : ℝ) (hη : 0 < η) (hD : 0 ≤ D + 4) (y z : aux_sym_7815 α)
    (hy : y.AuxNs366 (fun a => A.AuxNs457 (f a) ∧ -D ≤ d.deg (f a)))
    (hz : z.AuxNs366 (fun a => A.AuxNs457 (f a) ∧ -D ≤ d.deg (f a)))
    (hN : ((aux_sym_8553 y + aux_sym_8553 z : ℕ) : ℝ) ≤ N)
    (ihy : (aux_sym_8553 y : ℝ) ≤ N → ∃ B : Finset Nat.Primes,
      (B.card : ℝ) ≤ ((aux_sym_8553 y : ℝ) - 1) * ((4 + N * (D + 4)) / (η * Real.log 2)) ∧
      ∀ P, P ∉ B → evalDef_7 A P f y ≤ ((aux_sym_8553 y : ℝ) - 1) * η)
    (ihz : (aux_sym_8553 z : ℝ) ≤ N → ∃ B : Finset Nat.Primes,
      (B.card : ℝ) ≤ ((aux_sym_8553 z : ℝ) - 1) * ((4 + N * (D + 4)) / (η * Real.log 2)) ∧
      ∀ P, P ∉ B → evalDef_7 A P f z ≤ ((aux_sym_8553 z : ℝ) - 1) * η) :
    ∃ B : Finset Nat.Primes, (B.card : ℝ) ≤
        (((aux_sym_8553 y + aux_sym_8553 z : ℕ) : ℝ) - 1) * ((4 + N * (D + 4)) / (η * Real.log 2)) ∧
      ∀ P, P ∉ B → evalDef_7 A P f y + evalDef_7 A P f z +
        A.auxDef_9267 P (y.eval f) (z.eval f) ≤ (((aux_sym_8553 y + aux_sym_8553 z : ℕ) : ℝ) - 1) * η := by
  push_cast at hN ⊢
  have ny : (0 : ℝ) ≤ aux_sym_8553 y := Nat.cast_nonneg _
  have nz : (0 : ℝ) ≤ aux_sym_8553 z := Nat.cast_nonneg _
  obtain ⟨h_step_3768, h_step_19676, hy'⟩ := ihy (by linarith)
  obtain ⟨aux_sym_7419, h_step_37778, hz'⟩ := ihz (by linarith)
  obtain ⟨aux_sym_10634, aux_sym_8322⟩ := aux_lem_23247 A d α f D y hy
  obtain ⟨wz, aux_sym_9322⟩ := aux_lem_23247 A d α f D z hz
  obtain ⟨-, hi, -, -⟩ := aux_lem_7914 A d _ _ aux_sym_10634 wz
  have h_step_22190 := mul_le_mul_of_nonneg_right hN hD
  obtain ⟨aux_sym_594, h_step_1106, ho⟩ := aux_lem_4277 (fun P => A.auxDef_9267 P (y.eval f) (z.eval f))
    (4 + N * (D + 4)) η (fun P => ENNReal.toReal_nonneg) (AuxNs6456.log_lem_21 d aux_sym_10634 wz)
    (by unfold logSumDef_32 at hi; linarith) hη
  refine ⟨h_step_3768 ∪ aux_sym_7419 ∪ aux_sym_594, ?_, fun P hP => ?_⟩
  · have hc : ((h_step_3768 ∪ aux_sym_7419 ∪ aux_sym_594).card : ℝ) ≤ h_step_3768.card + aux_sym_7419.card + aux_sym_594.card := by
      exact_mod_cast (Finset.card_union_le _ _).trans
        (Nat.add_le_add_right (Finset.card_union_le _ _) _)
    linarith
  · simp only [Finset.mem_union, not_or] at hP
    linarith [hy' P hP.1.1, hz' P hP.1.2, ho P hP.2]

private theorem log_finset_le_lem_25 (A : aux_sym_279) (d : AuxNs273 A) {α : Type}
    (f : α → A.M.Sub Unit) (D η N : ℝ) (hη : 0 < η) (hD : 0 ≤ D + 4) (x : aux_sym_7815 α)
    (hx : x.AuxNs366 (fun a => A.AuxNs457 (f a) ∧ -D ≤ d.deg (f a))) (hN : (aux_sym_8553 x : ℝ) ≤ N) :
    ∃ B : Finset Nat.Primes,
      (B.card : ℝ) ≤ ((aux_sym_8553 x : ℝ) - 1) * ((4 + N * (D + 4)) / (η * Real.log 2)) ∧
      ∀ P, P ∉ B → evalDef_7 A P f x ≤ ((aux_sym_8553 x : ℝ) - 1) * η := by
  induction x with
  | atom a => exact ⟨∅, by simp [aux_sym_8553], fun P _ => by simp [aux_sym_8553, evalDef_7]⟩
  | sup y z ih ih' =>
    exact log_finset_le_lem_4 A d f D η N hη hD y z hx.1 hx.2 hN (ih hx.1) (ih' hx.2)
  | inf y z ih ih' =>
    exact log_finset_le_lem_4 A d f D η N hη hD y z hx.1 hx.2 hN (ih hx.1) (ih' hx.2)

theorem aux_lem_6093 : logFinsetCardDef_13 := by
  intro A d α f D η x hx hη
  obtain ⟨a, aux_sym_4203, ha⟩ := aux_exists_lem_67 hx
  have hD : 0 ≤ D := by linarith [d.nonpos _ aux_sym_4203]
  obtain ⟨B, hB, hP⟩ :=
    log_finset_le_lem_25 A d f D η _ hη (by linarith) x hx le_rfl
  have hn : (0 : ℝ) ≤ aux_sym_8553 x := Nat.cast_nonneg _
  have hK : 0 ≤ (4 + (aux_sym_8553 x : ℝ) * (D + 4)) / (η * Real.log 2) :=
    div_nonneg (by positivity) (mul_pos hη (Real.log_pos one_lt_two)).le
  refine ⟨B, ?_, fun P h => (hP P h).trans (by linarith)⟩
  rw [mul_div_assoc]
  linarith

end aux_sym_4781.AuxNs4896
