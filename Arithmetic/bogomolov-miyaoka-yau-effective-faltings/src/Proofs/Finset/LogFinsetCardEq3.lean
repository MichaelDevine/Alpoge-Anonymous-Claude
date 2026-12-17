module

public import Proofs.Matrix.MatrixFinset

@[expose] public section

open Finset
noncomputable section
namespace aux_sym_4249.AuxNs65.aux_sym_9906
variable {B Z W V : Type} [Fintype B] [DecidableEq B] [Fintype V] [DecidableEq V] {D : AuxNs6751 B}
  (t : AuxNs5457 D Z W)

theorem log_card_eq_lem_15 : ∑ b, t.aux_decl_60 b = ∑ b, aux_sym_8658 (D.aux_sym_31 b) * Real.log (Fintype.card t.aux_sym_1288) +
    ∑ j, D.aux_sym_272 j * Real.log (Fintype.card t.aux_sym_9049) := by
  simp only [AuxNs5457.aux_decl_60, sum_add_distrib, ← mul_sum, ← sum_mul, sum_fiberwise]
  ring

theorem aux_eq_lem_6216 :
    AuxNs451 (aux_sym_6806 (aux_sym_10171 (fun _ : B => t.aux_sym_1288) fun b => finsetDef_348 V fun q : Q D => q.isLeft ∧ aux_sym_115 D q = b)
      (aux_sym_10171 (fun _ : D.J => t.aux_sym_9049) fun j => finsetDef_348 V fun q : Q D => q = .inr (.inl j) ∨ q = .inr (.inr j)))
      (aux_sym_201 t V ∅) := by
  rw [aux_sym_10171, aux_sym_10171, aux_lem_7245]
  refine aux_lem_17056 (Equiv.refl _) (fun _ => one_mul _) ?_
  rintro (v | q)
  · exact Loc.aux_lem_26584 (fun _ => Classical.arbitrary _) fun h _ x => by simp [finsetDef_135, AuxNs3807]
  have hf : ∀ (h : aux_sym_10343 t) (k : aux_sym_7172 t), finsetDef_135 t V ∅ (.inr q) h (k, Classical.arbitrary _) = aux_sym_294 (k = aux_sym_6007 t q h) :=
    fun h k => aux_eq_lem_16528 t (aux_lem_26954 q) ..
  rcases q with a | j | j
  · exact Loc.aux_sym_6007 (aux_sym_6007 t (.inl a)) _ (fun x k => aux_sym_294 (x.1 (D.node a) = k.1)) (fun h _ => hf h)
      fun h _ x => by simp [aux_sym_6007, aux_sym_115, AuxNs3807]
  · exact Loc.aux_sym_6007 (aux_sym_6007 t (.inr (.inl j))) _ (fun x k => aux_sym_294 (x.2 j = k.2)) (fun h _ => hf h)
      fun h _ x => by simp [aux_sym_6007, AuxNs3807]
  · exact Loc.aux_sym_6007 (aux_sym_6007 t (.inr (.inr j))) _ (fun x k => aux_sym_294 (x.2 j = k.2)) (fun h _ => hf h)
      fun h _ x => by simp [aux_sym_6007, AuxNs3807]

theorem aux_ne_zero_lem_1051 : aux_sym_201 t V ∅ ≠ 0 :=
  (aux_eq_lem_6216 t).aux_sym_356 (aux_ne_zero_lem_132 (aux_ne_zero_lem_991 _ _) (aux_ne_zero_lem_991 _ _))

theorem sum_le_lem_350 (F : Flat) (y : V → AuxNs119) :
    ∑ b, t.aux_decl_60 b ≤ F.val (aux_sym_2072 (aux_sym_201 t V ∅) (D.auxDef_5393 y)) := by
  have h := F.aux_sym_81 (aux_eq_lem_6216 t) (D.auxDef_5393 y)
  rw [F.mul _ _ _ (aux_ne_zero_lem_991 _ _) (aux_ne_zero_lem_991 _ _), log_card_eq_lem_18, log_card_eq_lem_18] at h
  simpa only [finset_eq_lem_145, aux_eq_lem_323, aux_eq_lem_8496, log_card_eq_lem_15] using h

def AuxNs5301 (H : Finset D.C) : Q D → Prop
  | .inr (.inr j) => D.fld_1598 j ∈ H
  | q => ¬finsetDef_273 H q

def finsetDef_80 (H : Finset D.C) : V ⊕ Q D → aux_sym_10343 t × AuxStruct21 t → aux_sym_7172 t × AuxStruct21 t → ℚ
  | .inl _, _, _ => 1
  | .inr (.inl a), h, x => aux_sym_2944 t (finsetDef_273 H (.inl a)) (.inl a) (aux_sym_6007 t (.inl a) h.1) x.1 x.2
  | .inr (.inr (.inl j)), h, x =>
    aux_sym_294 (x.2 j = h.2 j) * if D.fld_1598 j ∈ H then 1 else aux_sym_294 (x.1 = aux_sym_6007 t (.inr (.inl j)) h.1)
  | .inr (.inr (.inr j)), h, x => aux_sym_294 (x.1 = aux_sym_6007 t (.inr (.inr j)) h.1) *
    if D.fld_1598 j ∈ H then t.η j (h.1.1 (D.auxDef_12353 j)) (h.2 j) (h.1.2 j) else 1

omit [Fintype B] [DecidableEq B] in
theorem iff_of_finset_lem_11 {H : Finset D.C} {j : D.J} : finsetDef_273 H (.inr (.inl j)) ↔ D.fld_1598 j ∈ H := by simp [finsetDef_273, optionDef_62]

omit [Fintype B] [DecidableEq B] in
theorem of_finset_lem_382 {H : Finset D.C} {j : D.J} : ¬finsetDef_273 H (.inr (.inr j)) := by simp [finsetDef_273, optionDef_62]

omit [DecidableEq V] in
theorem aux_eq_lem_3600 (H : Finset D.C) : aux_sym_201 t V H = aux_decl_381 (fun _ => 1) (finsetDef_80 t H) := by
  funext x
  simp only [aux_sym_201, aux_decl_381, one_mul, Fintype.sum_prod_type (α₁ := aux_sym_10343 t)]
  refine sum_congr rfl fun e _ => ?_
  rw [Fintype.sum_eq_single (fun j => (x (.inr (.inr (.inl j)))).2 j) fun o ho => ?_]
  · simp only [Fintype.prod_sum_type, finsetDef_135, finsetDef_80, Sum.elim_inl, Sum.elim_inr, ← prod_mul_distrib]
    congr 2
    refine prod_congr rfl fun j _ => ?_
    rw [aux_eq_lem_16528 t of_finset_lem_382]
    by_cases hj : D.fld_1598 j ∈ H
    · simp [aux_eq_lem_9310 t (iff_of_finset_lem_11.2 hj), hj, post, aux_sym_6007, mul_comm]
    · simp [aux_eq_lem_16528 t (mt iff_of_finset_lem_11.1 hj), hj]
  · obtain ⟨j, hj⟩ := Function.ne_iff.1 ho
    exact prod_eq_zero (mem_univ (.inr (.inr (.inl j)))) (by simp [finsetDef_80, aux_sym_7818 hj.symm])

theorem eq_of_finset_lem_157 (H : Finset D.C) :
    AuxNs451 (aux_sym_201 t V H) (aux_sym_6806 (aux_sym_6806 (aux_sym_10171 (fun _ : B => t.aux_sym_1288) fun b => finsetDef_348 V fun q : Q D => AuxNs5301 H q ∧ aux_sym_115 D q = b)
      (aux_sym_10171 (fun _ : D.J => t.aux_sym_9049) fun j => finsetDef_348 V fun q : Q D =>
        q = .inr (.inr j) ∨ (D.fld_1598 j ∉ H ∧ q = .inr (.inl j))))
      (aux_sym_10171 t.Dc fun j => finsetDef_348 V fun q : Q D => q = .inr (.inl j) ∨ (D.fld_1598 j ∈ H ∧ q = .inr (.inr j)))) := by
  rw [aux_eq_lem_3600, aux_sym_10171, aux_sym_10171, aux_sym_10171, aux_lem_7245, aux_lem_7245]
  refine aux_lem_17056 (Equiv.refl _) (fun _ => by simp) fun p => ?_
  refine Loc.aux_lem_13291 (aux_lem_8910 (aux_lem_8910 (of_finset_lem_263 _ p) (of_finset_lem_263 _ p))
    (of_finset_lem_263 _ p)) id (finsetDef_80 t H p) ?_ (fun h _ y => by rw [aux_eq_lem_15625, aux_eq_lem_15625]; rfl) fun _ _ _ => rfl
  rintro h h' ⟨⟨hl, hm⟩, hc⟩
  funext x
  rcases p with v | a | j | j
  · rfl
  · by_cases ha : finsetDef_273 H (.inl a)
    · simp [finsetDef_80, aux_eq_lem_9310 t ha, post]
    · simp [finsetDef_80, aux_sym_6007, hl (D.node a) (aux_iff_lem_160.2 ⟨ha, rfl⟩)]
  · have hcj := hc j (by simp)
    by_cases hj : D.fld_1598 j ∈ H
    · simp [finsetDef_80, hj, hcj]
    · simp [finsetDef_80, aux_sym_6007, hj, hcj, hm j (by simp [hj]), hl (D.auxDef_12353 j) (aux_iff_lem_160.2 ⟨mt iff_of_finset_lem_11.1 hj, rfl⟩)]
  · have h_step_13601 := hm j (by simp)
    by_cases hj : D.fld_1598 j ∈ H
    · simp [finsetDef_80, aux_sym_6007, hj, h_step_13601, hc j (by simp [hj]), hl (D.auxDef_12353 j) (aux_iff_lem_160.2 ⟨hj, rfl⟩)]
    · simp [finsetDef_80, aux_sym_6007, hj, h_step_13601]

theorem log_card_le_of_finset_lem_27 (F : Flat) (y : V → AuxNs119) (H : Finset D.C) :
    F.val (aux_sym_2072 (aux_sym_201 t V H) (D.auxDef_5393 y)) ≤
      ∑ b, aux_sym_8658 (aux_decl_1016 D '' {q | AuxNs5301 H q ∧ aux_sym_115 D q = b}) * Real.log (Fintype.card t.aux_sym_1288) +
        ∑ j, D.aux_sym_272 j * Real.log (Fintype.card t.aux_sym_9049) - ∑ j with D.fld_1598 j ∈ H,
          D.aux_sym_272 j * (Real.log (Fintype.card t.aux_sym_9049) - Real.log (Fintype.card (t.Dc j))) := by
  refine (F.aux_sym_81 (eq_of_finset_lem_157 t H) _).trans ?_
  rw [F.mul _ _ _ (aux_ne_zero_lem_132 (aux_ne_zero_lem_991 _ _) (aux_ne_zero_lem_991 _ _)) (aux_ne_zero_lem_991 _ _),
    F.mul _ _ _ (aux_ne_zero_lem_991 _ _) (aux_ne_zero_lem_991 _ _), log_card_eq_lem_18, log_card_eq_lem_18, log_card_eq_lem_18, add_assoc, add_sub_assoc,
    sum_filter, ← sum_add_distrib, ← sum_sub_distrib]
  simp only [finset_eq_lem_145]
  refine add_le_add le_rfl (sum_le_sum fun j _ => le_of_eq ?_)
  by_cases hj : D.fld_1598 j ∈ H
  · simp only [hj, not_true, false_and, or_false, true_and, aux_eq_zero_lem_2116, aux_eq_lem_8496, ite_true]
    ring
  · simp only [hj, not_false_iff, false_and, or_false, true_and, aux_eq_zero_lem_2116, or_comm (a := _ = Sum.inr (Sum.inr j)),
      aux_eq_lem_8496, ite_false]
    ring

variable {ε γ₀ : ℝ} (hD : D.aux_sym_8606 ε γ₀)
include hD

theorem sum_le_lem_384 (F : Flat) (y : V → AuxNs119) :
    F.val (aux_sym_2072 (aux_sym_201 t V ∅) (D.auxDef_5393 y)) ≤ ∑ b, t.aux_decl_60 b := by
  refine (log_card_le_of_finset_lem_27 t F y ∅).trans ?_
  simp only [notMem_empty, filter_false, sum_empty, sub_zero, log_card_eq_lem_15]
  exact add_le_add (sum_le_sum fun b _ => mul_le_mul_of_nonneg_right (aux_le_lem_4098 hD fun _ h => h.2)
    (Real.log_natCast_nonneg _)) le_rfl

omit [Fintype B] in
theorem aux_le_lem_8206 (i : D.C) :
    aux_sym_8658 (aux_decl_1016 D '' {q | AuxNs5301 {i} q ∧ aux_sym_115 D q = D.aux_sym_1657 i}) ≤ aux_sym_8658 (D.aux_sym_31 (D.aux_sym_1657 i)) - D.sumDef_127 i := by
  refine le_trans (aux_le_lem_2406 ?_ ((Set.toFinite _).union (Set.toFinite _)).isBounded) (hD.rem i)
  rintro _ ⟨a | j | j, hq, rfl⟩
  · exact .inl ⟨a, ⟨hq.2, fun h => hq.1 (aux_iff_lem_917.2 h)⟩, rfl⟩
  · exact .inl ⟨D.aux_sym_4640 j, ⟨hq.2, fun h => hq.1 (aux_iff_lem_917.2 ((hD.fld_1352 j).symm.trans h))⟩, rfl⟩
  · exact .inr ⟨j, mem_singleton.1 hq.1, rfl⟩

theorem sum_le_lem_433 (F : Flat) (y : V → AuxNs119) (i : D.C) :
    F.val (aux_sym_2072 (aux_sym_201 t V {i}) (D.auxDef_5393 y)) ≤ ∑ b, t.aux_decl_60 b - t.aux_decl_754 i := by
  refine (log_card_le_of_finset_lem_27 t F y {i}).trans ?_
  have h : ∑ b, aux_sym_8658 (aux_decl_1016 D '' {q | AuxNs5301 {i} q ∧ aux_sym_115 D q = b}) ≤ ∑ b, aux_sym_8658 (D.aux_sym_31 b) - D.sumDef_127 i := by
    rw [← add_sum_erase _ _ (mem_univ (D.aux_sym_1657 i)), ← add_sum_erase _ _ (mem_univ (D.aux_sym_1657 i))]
    have := sum_le_sum (s := univ.erase (D.aux_sym_1657 i)) fun b _ =>
      aux_le_lem_4098 (r := fun q => AuxNs5301 {i} q ∧ aux_sym_115 D q = b) hD fun _ h => h.2
    linarith [aux_le_lem_8206 hD i]
  have := mul_le_mul_of_nonneg_right h (Real.log_natCast_nonneg (Fintype.card t.aux_sym_1288))
  simp only [mem_singleton, log_card_eq_lem_15, AuxNs5457.aux_decl_754, ← sum_mul]
  linarith

end aux_sym_4249.AuxNs65.aux_sym_9906
