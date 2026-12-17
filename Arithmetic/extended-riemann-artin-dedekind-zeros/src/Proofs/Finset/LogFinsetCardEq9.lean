module

public import Proofs.Matrix.MatrixFinset8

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
      (aux_sym_10171 (fun _ : D.J => t.aux_sym_9049) fun j =>
        finsetDef_348 V fun q : Q D => q = .inr (.inl j) ∨ q = .inr (.inr j)))
      (aux_sym_201 t V ∅) := by
  rw [aux_sym_10171, aux_sym_10171, aux_lem_7245, aux_sym_201]
  refine aux_lem_17056 (Equiv.refl _) (fun _ => mul_one 1) fun p => ?_
  rcases p with v | a | j | j
  · exact Loc.aux_lem_26584 (fun _ => Classical.arbitrary (aux_sym_7172 t × AuxStruct21 t)) fun h _ y => by
      simp [AuxNs3807, finsetDef_135]
  · exact Loc.aux_sym_6007 (aux_sym_6007 t _) (fun k => (k, Classical.arbitrary (AuxStruct21 t)))
      (fun y k => aux_sym_294 (y.1 (D.node a) = k.1)) (fun h _ k => aux_eq_lem_16528 t (aux_lem_26954 _) _ _ _ _)
      fun h _ y => by simp [AuxNs3807, aux_sym_6007, aux_sym_115]
  all_goals
    exact Loc.aux_sym_6007 (aux_sym_6007 t _) (fun k => (k, Classical.arbitrary (AuxStruct21 t)))
      (fun y k => aux_sym_294 (y.2 j = k.2)) (fun h _ k => aux_eq_lem_16528 t (aux_lem_26954 _) _ _ _ _)
      fun h _ y => by simp [AuxNs3807, aux_sym_6007, aux_sym_115]

theorem aux_ne_zero_lem_1051 : aux_sym_201 t V ∅ ≠ 0 :=
  (aux_eq_lem_6216 t).aux_sym_356 (aux_ne_zero_lem_132 (aux_ne_zero_lem_991 _ _) (aux_ne_zero_lem_991 _ _))

theorem sum_le_lem_350 (F : Flat) (y : V → AuxNs119) :
    ∑ b, t.aux_decl_60 b ≤ F.val (aux_sym_2072 (aux_sym_201 t V ∅) (D.auxDef_5393 y)) := by
  refine Eq.trans_le ?_ (F.aux_sym_81 (aux_eq_lem_6216 t) _)
  rw [F.mul _ _ _ (aux_ne_zero_lem_991 _ _) (aux_ne_zero_lem_991 _ _), log_card_eq_lem_18, log_card_eq_lem_18, log_card_eq_lem_15]
  simp only [finset_eq_lem_145, aux_eq_lem_323, aux_eq_lem_8496]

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
theorem iff_of_finset_lem_11 {H : Finset D.C} {j : D.J} : finsetDef_273 H (.inr (.inl j)) ↔ D.fld_1598 j ∈ H := by
  simp [finsetDef_273, optionDef_62]

omit [Fintype B] [DecidableEq B] in
theorem of_finset_lem_382 {H : Finset D.C} {j : D.J} : ¬finsetDef_273 H (.inr (.inr j)) := by
  simp [finsetDef_273, optionDef_62]

omit [DecidableEq V] in
theorem aux_eq_lem_3600 (H : Finset D.C) : aux_sym_201 t V H = aux_decl_381 (fun _ => 1) (finsetDef_80 t H) := by
  funext x
  simp only [aux_sym_201, aux_decl_381, Fintype.sum_prod_type, one_mul]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  rw [Fintype.sum_eq_single fun j => (x (.inr (.inr (.inl j)))).2 j]
  · simp only [Fintype.prod_sum_type, ← prod_mul_distrib]
    refine congrArg₂ _ rfl (congrArg₂ _ rfl (prod_congr rfl fun j _ => ?_))
    dsimp only [finsetDef_135, finsetDef_80, Sum.elim_inr]
    by_cases hj : D.fld_1598 j ∈ H
    · rw [aux_eq_lem_9310 t (iff_of_finset_lem_11.2 hj), aux_eq_lem_16528 t of_finset_lem_382, if_pos hj, if_pos hj]
      simp [post, aux_sym_6007, mul_comm]
    · rw [aux_eq_lem_16528 t (mt iff_of_finset_lem_11.1 hj), aux_eq_lem_16528 t of_finset_lem_382, if_neg hj, if_neg hj]
      simp
  · intro o ho
    obtain ⟨j, hj⟩ := Function.ne_iff.1 ho
    exact prod_eq_zero (mem_univ (.inr (.inr (.inl j))))
      (mul_eq_zero_of_left (aux_sym_7818 (Ne.symm hj)) _)

theorem eq_of_finset_lem_157 (H : Finset D.C) :
    AuxNs451 (aux_sym_201 t V H) (aux_sym_6806 (aux_sym_6806 (aux_sym_10171 (fun _ : B => t.aux_sym_1288) fun b =>
            finsetDef_348 V fun q : Q D => AuxNs5301 H q ∧ aux_sym_115 D q = b)
      (aux_sym_10171 (fun _ : D.J => t.aux_sym_9049) fun j => finsetDef_348 V fun q : Q D =>
        q = .inr (.inr j) ∨ (D.fld_1598 j ∉ H ∧ q = .inr (.inl j))))
      (aux_sym_10171 t.Dc fun j =>
        finsetDef_348 V fun q : Q D => q = .inr (.inl j) ∨ (D.fld_1598 j ∈ H ∧ q = .inr (.inr j)))) := by
  rw [aux_eq_lem_3600, aux_sym_10171, aux_sym_10171, aux_sym_10171, aux_lem_7245, aux_lem_7245]
  refine aux_lem_17056 (Equiv.refl _) (fun _ => by simp) fun p => Loc.aux_lem_13291
    (aux_lem_8910 (aux_lem_8910 (of_finset_lem_263 _ p) (of_finset_lem_263 _ p))
      (of_finset_lem_263 _ p)) id (finsetDef_80 t H p) ?_ (fun h _ y => by rw [aux_eq_lem_15625, aux_eq_lem_15625] <;> rfl)
    fun _ _ _ => rfl
  rintro a b ⟨⟨h1, h2⟩, h3⟩
  funext x
  rcases p with v | c | j | j
  · rfl
  · by_cases hA : finsetDef_273 H (.inl c)
    · simp only [finsetDef_80, aux_eq_lem_9310 t hA]; rfl
    · simp only [finsetDef_80, aux_sym_6007, h1 (D.node c) (aux_iff_lem_160.2 ⟨hA, rfl⟩)]
  · have aux_sym_7858 := h3 j (aux_iff_lem_160.2 (Or.inl rfl))
    by_cases hj : D.fld_1598 j ∈ H
    · simp only [finsetDef_80, if_pos hj, aux_sym_7858]
    · simp only [finsetDef_80, if_neg hj, aux_sym_6007, aux_sym_7858,
        h1 (D.auxDef_12353 j) (aux_iff_lem_160.2 ⟨mt iff_of_finset_lem_11.1 hj, rfl⟩),
        h2 j (aux_iff_lem_160.2 (Or.inr ⟨hj, rfl⟩))]
  · have e2 := h2 j (aux_iff_lem_160.2 (Or.inl rfl))
    by_cases hj : D.fld_1598 j ∈ H
    · simp only [finsetDef_80, if_pos hj, aux_sym_6007, e2, h1 (D.auxDef_12353 j) (aux_iff_lem_160.2 ⟨hj, rfl⟩),
        h3 j (aux_iff_lem_160.2 (Or.inr ⟨hj, rfl⟩))]
    · simp only [finsetDef_80, if_neg hj, aux_sym_6007, e2]

theorem log_card_le_of_finset_lem_27 (F : Flat) (y : V → AuxNs119) (H : Finset D.C) :
    F.val (aux_sym_2072 (aux_sym_201 t V H) (D.auxDef_5393 y)) ≤
      ∑ b, aux_sym_8658 (aux_decl_1016 D '' {q | AuxNs5301 H q ∧ aux_sym_115 D q = b}) * Real.log (Fintype.card t.aux_sym_1288) +
        ∑ j, D.aux_sym_272 j * Real.log (Fintype.card t.aux_sym_9049) - ∑ j with D.fld_1598 j ∈ H,
          D.aux_sym_272 j * (Real.log (Fintype.card t.aux_sym_9049) - Real.log (Fintype.card (t.Dc j))) := by
  refine (F.aux_sym_81 (eq_of_finset_lem_157 t H) _).trans_eq ?_
  rw [F.mul _ _ _ (aux_ne_zero_lem_132 (aux_ne_zero_lem_991 _ _) (aux_ne_zero_lem_991 _ _)) (aux_ne_zero_lem_991 _ _),
    F.mul _ _ _ (aux_ne_zero_lem_991 _ _) (aux_ne_zero_lem_991 _ _), log_card_eq_lem_18, log_card_eq_lem_18, log_card_eq_lem_18, sum_filter,
    add_assoc, add_sub_assoc, ← sum_sub_distrib, ← sum_add_distrib]
  simp only [finset_eq_lem_145]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  by_cases hj : D.fld_1598 j ∈ H <;>
    simp only [hj, not_true_eq_false, not_false_eq_true, true_and, false_and, or_false, false_or,
      or_comm, aux_eq_zero_lem_2116, aux_eq_lem_8496, ↓reduceIte] <;> ring

variable {ε γ₀ : ℝ} (hD : D.aux_sym_8606 ε γ₀)
include hD

theorem sum_le_lem_384 (F : Flat) (y : V → AuxNs119) :
    F.val (aux_sym_2072 (aux_sym_201 t V ∅) (D.auxDef_5393 y)) ≤ ∑ b, t.aux_decl_60 b := by
  refine (log_card_le_of_finset_lem_27 t F y ∅).trans ?_
  simp only [log_card_eq_lem_15, notMem_empty, filter_false, sum_empty, sub_zero, add_le_add_iff_right]
  exact sum_le_sum fun b _ => mul_le_mul_of_nonneg_right (aux_le_lem_4098 hD fun q h => h.2)
    (Real.log_nonneg (by exact_mod_cast Fintype.card_pos))

omit [Fintype B] in
theorem aux_le_lem_8206 (i : D.C) :
    aux_sym_8658 (aux_decl_1016 D '' {q | AuxNs5301 {i} q ∧ aux_sym_115 D q = D.aux_sym_1657 i}) ≤
      aux_sym_8658 (D.aux_sym_31 (D.aux_sym_1657 i)) - D.sumDef_127 i := by
  have hR : (D.aux_sym_5108 i).Finite := (Set.toFinite _).union (Set.toFinite _)
  refine (aux_le_lem_2406 ?_ hR.isBounded).trans (hD.rem i)
  rintro _ ⟨a | j | j, ⟨hk, hn⟩, rfl⟩
  · exact Or.inl ⟨a, ⟨hn, fun h => hk ⟨i, mem_singleton_self i, h⟩⟩, rfl⟩
  · exact Or.inl ⟨D.aux_sym_4640 j,
      ⟨hn, fun h => hk ⟨i, mem_singleton_self i, (hD.fld_1352 j).symm.trans h⟩⟩, rfl⟩
  · exact Or.inr ⟨j, mem_singleton.1 hk, rfl⟩

theorem sum_le_lem_433 (F : Flat) (y : V → AuxNs119) (i : D.C) :
    F.val (aux_sym_2072 (aux_sym_201 t V {i}) (D.auxDef_5393 y)) ≤ ∑ b, t.aux_decl_60 b - t.aux_decl_754 i := by
  have hL : 0 ≤ Real.log (Fintype.card t.aux_sym_1288) :=
    Real.log_nonneg (by exact_mod_cast Fintype.card_pos)
  refine (log_card_le_of_finset_lem_27 t F y {i}).trans ?_
  rw [log_card_eq_lem_15, AuxNs5457.aux_decl_754, ← add_sum_erase _ _ (mem_univ (D.aux_sym_1657 i)),
    ← add_sum_erase _ _ (mem_univ (D.aux_sym_1657 i))]
  simp only [mem_singleton]
  linarith [mul_le_mul_of_nonneg_right (aux_le_lem_8206 hD i) hL,
    sum_le_sum fun b (_ : b ∈ univ.erase (D.aux_sym_1657 i)) => mul_le_mul_of_nonneg_right
      (aux_le_lem_4098 hD (r := fun q => AuxNs5301 {i} q ∧ aux_sym_115 D q = b) fun q h => h.2) hL]

end aux_sym_4249.AuxNs65.aux_sym_9906
