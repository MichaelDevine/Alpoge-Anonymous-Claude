import Proofs.Metric.DistSqrtNnreal

section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_5167.E.AuxNs1675
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_4249.AuxNs4096 aux_sym_10020 AuxStruct315

theorem aux_lem_15700 : aux_sym_8671 := by
  intro A d U U' hU hU'
  have sup := d.aux_lem_171 hU hU'
  rw [Fintype.card_unit, Nat.cast_one] at sup
  have h0 : 0 ≤ ∑' ℓ : Nat.Primes, Real.log ℓ * A.auxDef_9267 ℓ U U' :=
    tsum_nonneg fun _ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
  have hs := d.nonpos _ (aux_sym_279.aux_lem_28282 hU hU')
  have hi := d.nonpos _ (aux_sym_279.aux_lem_2807 hU hU')
  unfold logSumDef_10
  exact ⟨h0, by linarith, by linarith, by linarith⟩

theorem aux_lem_16134 : auxDef_11158 := by
  intro hI A d α f D x hx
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
    obtain ⟨-, -, h, -⟩ := hI A d _ _ aux_sym_10634 wz
    refine ⟨aux_sym_279.aux_lem_28282 aux_sym_10634 wz, ?_⟩
    change -d.deg (y.eval f ⊔ z.eval f) + 4 ≤ ((aux_sym_6548 y + aux_sym_6548 z : ℕ) : ℝ) * (D + 4)
    push_cast
    linarith
  | inf y z ih ih' =>
    obtain ⟨aux_sym_10634, aux_sym_8322⟩ := ih hx.1
    obtain ⟨wz, aux_sym_9322⟩ := ih' hx.2
    obtain ⟨-, -, -, h⟩ := hI A d _ _ aux_sym_10634 wz
    refine ⟨aux_sym_279.aux_lem_2807 aux_sym_10634 wz, ?_⟩
    change -d.deg (y.eval f ⊓ z.eval f) + 4 ≤ ((aux_sym_6548 y + aux_sym_6548 z : ℕ) : ℝ) * (D + 4)
    push_cast
    linarith

private theorem log_le_lem_320 (P : Nat.Primes) : Real.log 2 ≤ Real.log (P : ℕ) :=
  Real.log_le_log two_pos (by exact_mod_cast P.2.two_le)

private theorem log_le_lem_145 {f : Nat.Primes → ℝ} {η : ℝ} (hη : 0 < η) (P : Nat.Primes)
    (h : η < f P) :
    η * Real.log 2 ≤ Real.log (P : ℕ) * f P := by
  rw [mul_comm η]
  exact mul_le_mul (log_le_lem_320 P) h.le hη.le ((Real.log_pos one_lt_two).le.trans (log_le_lem_320 P))

theorem aux_lem_20587 : aux_sym_2206 := by
  intro f X η hf hs hX hη
  have hc : 0 < η * Real.log 2 := mul_pos hη (Real.log_pos one_lt_two)
  have ev := hs.tendsto_cofinite_zero.eventually (gt_mem_nhds hc)
  have hfin : {P : Nat.Primes | η < f P}.Finite :=
    (Filter.eventually_cofinite.1 ev).subset fun P hP => not_lt.2 (log_le_lem_145 hη P hP)
  refine ⟨hfin.toFinset, ?_, fun P hP => ?_⟩
  · rw [le_div_iff₀ hc]
    calc (hfin.toFinset.card : ℝ) * (η * Real.log 2) = ∑ P ∈ hfin.toFinset, η * Real.log 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ P ∈ hfin.toFinset, Real.log (P : ℕ) * f P :=
          Finset.sum_le_sum fun P hP => log_le_lem_145 hη P (hfin.mem_toFinset.1 hP)
      _ ≤ ∑' P : Nat.Primes, Real.log (P : ℕ) * f P :=
          hs.sum_le_tsum _ fun P _ => mul_nonneg
              ((Real.log_pos one_lt_two).le.trans (log_le_lem_320 P)) (hf P)
      _ ≤ X := hX
  · by_contra h
    exact hP (hfin.mem_toFinset.2 (not_le.1 h))

theorem aux_lem_20527 : auxDef_8778 := by
  classical
  intro s f X η hf hX hη
  have hc : 0 < η * Real.log 2 := mul_pos hη (Real.log_pos one_lt_two)
  refine ⟨s.filter fun P => η < f P, Finset.filter_subset _ _, ?_, fun P hPs hP => ?_⟩
  · rw [le_div_iff₀ hc]
    calc ((s.filter fun P => η < f P).card : ℝ) * (η * Real.log 2)
          = ∑ P ∈ s.filter fun P => η < f P, η * Real.log 2 := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ P ∈ s.filter fun P => η < f P, Real.log (P : ℕ) * f P :=
          Finset.sum_le_sum fun P hP => log_le_lem_145 hη P (Finset.mem_filter.1 hP).2
      _ ≤ ∑ P ∈ s, Real.log (P : ℕ) * f P :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun P hP _ =>
            mul_nonneg ((Real.log_pos one_lt_two).le.trans (log_le_lem_320 P)) (hf P hP)
      _ ≤ X := hX
  · by_contra h
    exact hP (Finset.mem_filter.2 ⟨hPs, not_le.1 h⟩)

private theorem aux_exists_lem_67 {α : Type} {q : α → Prop} : ∀ {x : aux_sym_7815 α}, x.AuxNs366 q → ∃ a, q a
  | .atom a, h => ⟨a, h⟩
  | .sup x _, h => aux_exists_lem_67 (x := x) h.1
  | .inf x _, h => aux_exists_lem_67 (x := x) h.1

private theorem log_finset_le_lem_54 (h_step_17673 : aux_sym_2206) (hI : aux_sym_8671) (hW : aux_sym_4170) (A : aux_sym_279) (d : AuxNs273 A)
    {α : Type}
    (f : α → A.M.Sub Unit) (D η N : ℝ) (hη : 0 < η) (hD : 0 ≤ D + 4) (x : aux_sym_7815 α)
    (hx : x.AuxNs366 (fun a => A.AuxNs457 (f a) ∧ -D ≤ d.deg (f a))) (hN : (aux_sym_6548 x : ℝ) ≤ N) :
    ∃ B : Finset Nat.Primes, (B.card : ℝ) ≤
        ((aux_sym_6548 x : ℝ) - 1) * ((4 + N * (D + 4)) / (η * Real.log 2)) ∧
      ∀ P, P ∉ B → evalDef_8 A P f x ≤ ((aux_sym_6548 x : ℝ) - 1) * η := by
  classical
  induction x with
  | atom a =>
    refine ⟨∅, ?_, fun P _ => ?_⟩
    · change ((∅ : Finset Nat.Primes).card : ℝ) ≤ (((1 : ℕ) : ℝ) - 1) * _
      simp
    · change (0 : ℝ) ≤ (((1 : ℕ) : ℝ) - 1) * η
      simp
  | sup y z ih ih' =>
    have en : ((aux_sym_6548 (aux_sym_7815.sup y z) : ℕ) : ℝ) = aux_sym_6548 y + aux_sym_6548 z := by
      change ((aux_sym_6548 y + aux_sym_6548 z : ℕ) : ℝ) = _
      push_cast; rfl
    have hN' : (aux_sym_6548 y : ℝ) + aux_sym_6548 z ≤ N := en ▸ hN
    have h_step_49010 : (0 : ℝ) ≤ aux_sym_6548 y := Nat.cast_nonneg _
    have aux_sym_8549 : (0 : ℝ) ≤ aux_sym_6548 z := Nat.cast_nonneg _
    obtain ⟨h_step_3768, h_step_19676, hy⟩ := ih hx.1 (by linarith)
    obtain ⟨aux_sym_7419, h_step_37778, hz⟩ := ih' hx.2 (by linarith)
    obtain ⟨aux_sym_10634, aux_sym_8322⟩ := hW A d α f D y hx.1
    obtain ⟨wz, aux_sym_9322⟩ := hW A d α f D z hx.2
    obtain ⟨-, hi, -, -⟩ := hI A d _ _ aux_sym_10634 wz
    unfold logSumDef_10 at hi
    have h_step_22190 : ((aux_sym_6548 y : ℝ) + aux_sym_6548 z) * (D + 4) ≤ N * (D + 4) := mul_le_mul_of_nonneg_right hN' hD
    obtain ⟨aux_sym_594, h_step_1106, ho⟩ := h_step_17673 (fun P => A.auxDef_9267 P (y.eval f) (z.eval f)) (4 + N * (D + 4)) η
      (fun P => ENNReal.toReal_nonneg) (AuxNs6456.log_lem_21 d aux_sym_10634 wz) (by
        show ∑' P : Nat.Primes, Real.log (P : ℕ) * A.auxDef_9267 P (y.eval f) (z.eval f) ≤ _
        linarith) hη
    refine ⟨h_step_3768 ∪ aux_sym_7419 ∪ aux_sym_594, ?_, fun P hP => ?_⟩
    · have c1 := Finset.card_union_le (h_step_3768 ∪ aux_sym_7419) aux_sym_594
      have c2 := Finset.card_union_le h_step_3768 aux_sym_7419
      have hc : ((h_step_3768 ∪ aux_sym_7419 ∪ aux_sym_594).card : ℝ) ≤ h_step_3768.card + aux_sym_7419.card + aux_sym_594.card := by
        exact_mod_cast c1.trans (Nat.add_le_add_right c2 _)
      rw [en]
      linarith
    · simp only [Finset.mem_union, not_or] at hP
      have e1 := hy P hP.1.1
      have e2 := hz P hP.1.2
      have aux_sym_7858 : A.auxDef_9267 P (y.eval f) (z.eval f) ≤ η := ho P hP.2
      change evalDef_8 A P f y + evalDef_8 A P f z + A.auxDef_9267 P (y.eval f) (z.eval f) ≤ _
      rw [en]
      linarith
  | inf y z ih ih' =>
    have en : ((aux_sym_6548 (aux_sym_7815.inf y z) : ℕ) : ℝ) = aux_sym_6548 y + aux_sym_6548 z := by
      change ((aux_sym_6548 y + aux_sym_6548 z : ℕ) : ℝ) = _
      push_cast; rfl
    have hN' : (aux_sym_6548 y : ℝ) + aux_sym_6548 z ≤ N := en ▸ hN
    have h_step_49010 : (0 : ℝ) ≤ aux_sym_6548 y := Nat.cast_nonneg _
    have aux_sym_8549 : (0 : ℝ) ≤ aux_sym_6548 z := Nat.cast_nonneg _
    obtain ⟨h_step_3768, h_step_19676, hy⟩ := ih hx.1 (by linarith)
    obtain ⟨aux_sym_7419, h_step_37778, hz⟩ := ih' hx.2 (by linarith)
    obtain ⟨aux_sym_10634, aux_sym_8322⟩ := hW A d α f D y hx.1
    obtain ⟨wz, aux_sym_9322⟩ := hW A d α f D z hx.2
    obtain ⟨-, hi, -, -⟩ := hI A d _ _ aux_sym_10634 wz
    unfold logSumDef_10 at hi
    have h_step_22190 : ((aux_sym_6548 y : ℝ) + aux_sym_6548 z) * (D + 4) ≤ N * (D + 4) := mul_le_mul_of_nonneg_right hN' hD
    obtain ⟨aux_sym_594, h_step_1106, ho⟩ := h_step_17673 (fun P => A.auxDef_9267 P (y.eval f) (z.eval f)) (4 + N * (D + 4)) η
      (fun P => ENNReal.toReal_nonneg) (AuxNs6456.log_lem_21 d aux_sym_10634 wz) (by
        show ∑' P : Nat.Primes, Real.log (P : ℕ) * A.auxDef_9267 P (y.eval f) (z.eval f) ≤ _
        linarith) hη
    refine ⟨h_step_3768 ∪ aux_sym_7419 ∪ aux_sym_594, ?_, fun P hP => ?_⟩
    · have c1 := Finset.card_union_le (h_step_3768 ∪ aux_sym_7419) aux_sym_594
      have c2 := Finset.card_union_le h_step_3768 aux_sym_7419
      have hc : ((h_step_3768 ∪ aux_sym_7419 ∪ aux_sym_594).card : ℝ) ≤ h_step_3768.card + aux_sym_7419.card + aux_sym_594.card := by
        exact_mod_cast c1.trans (Nat.add_le_add_right c2 _)
      rw [en]
      linarith
    · simp only [Finset.mem_union, not_or] at hP
      have e1 := hy P hP.1.1
      have e2 := hz P hP.1.2
      have aux_sym_7858 : A.auxDef_9267 P (y.eval f) (z.eval f) ≤ η := ho P hP.2
      change evalDef_8 A P f y + evalDef_8 A P f z + A.auxDef_9267 P (y.eval f) (z.eval f) ≤ _
      rw [en]
      linarith

theorem aux_lem_11027 : aux_decl_723 := by
  intro h_step_17673 hI hW A d α f D η x hx hη
  obtain ⟨a, aux_sym_4203, ha⟩ := aux_exists_lem_67 hx
  have hD : 0 ≤ D := by linarith [d.nonpos _ aux_sym_4203]
  obtain ⟨B, hB, hP⟩ := log_finset_le_lem_54 h_step_17673 hI hW A d f D η (aux_sym_6548 x) hη (by linarith) x hx le_rfl
  have hn : (0 : ℝ) ≤ aux_sym_6548 x := Nat.cast_nonneg _
  have hK : 0 ≤ (4 + (aux_sym_6548 x : ℝ) * (D + 4)) / (η * Real.log 2) :=
    div_nonneg (add_nonneg (by norm_num) (mul_nonneg hn (by linarith)))
      (mul_pos hη (Real.log_pos one_lt_two)).le
  refine ⟨B, ?_, fun P h => (hP P h).trans (by linarith)⟩
  rw [mul_div_assoc]
  linarith

end aux_sym_5167.E.AuxNs1675
