module

public import Proofs.Finset.LogFinsetCardEq9

@[expose] public section

open Finset
noncomputable section
namespace aux_sym_4249.AuxNs65.aux_sym_9906
variable {B Z W V Z₀ W₀ : Type} {X X₀ : V → Type} [Fintype B] [DecidableEq B] [Fintype Z]
  [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (X₀ v)] [Fintype Z₀]
  [DecidableEq Z₀] [Fintype W₀] {D : AuxNs6751 B} (t : AuxNs5457 D Z W) (T : AuxStruct302 B Z W V X)
  (T₀ : AuxStruct302 B Z₀ W₀ V X₀) (s : B → Finset Z₀) (H : Finset D.C) (i : D.C)

def aux_sym_3201 (ι : Z₀) :
    ∀ p, AuxNs3734 Z₀ W₀ X X₀ t → aux_sym_10363 (fun v => X v × X₀ v) (fun _ : Q D => aux_sym_1797 Z₀ W₀ t) p → ℚ :=
  auxDef_11549 t (AuxNs1608 (insert i H)) (finsetDef_273 (insert i H)) fun q z => if optionDef_62 D q = some i then ι else z
    (aux_sym_115 D q)

def aux_decl_226 : (∀ p, aux_sym_10363 (fun v => X v × X₀ v) (fun _ : Q D => aux_sym_1797 Z₀ W₀ t) p) → ℚ :=
  aux_decl_381 (fun h : AuxNs3734 Z₀ W₀ X X₀ t × Z₀ => wt t T T₀ s h.1) fun p h => aux_sym_3201 t H i h.2 p h.1

def drop (b : B) (ι : Z₀) : B → Finset Z₀ := Function.update s b ((s b).erase ι)

def only (b : B) (ι : Z₀) (b' : B) : Option Z₀ := if b' = b then some ι else none

def auxDef_1052 (ι : Z₀) : (∀ p, aux_sym_10363 (fun v => X v × X₀ v) (fun _ : Q D => aux_sym_1797 Z₀ W₀ t) p) → ℚ :=
  aux_decl_381 (wt t T T₀ (drop s (D.aux_sym_1657 i) ι)) (aux_sym_3201 t H i ι)

omit [Fintype V][DecidableEq V][∀ v, Fintype (X v)][∀ v, Fintype (X₀ v)][Fintype Z₀][Fintype W₀] in
theorem aux_ne_lem_152 (b : B) (ι : Z₀) (h : AuxNs3734 Z₀ W₀ X X₀ t) :
    wt t T T₀ (drop s b ι) h = aux_sym_294 (h.1.2.1 b ≠ ι) * wt t T T₀ s h := by
  simp only [wt, ← mul_assoc, ← aux_eq_lem_15625]
  congr 2
  refine aux_eq_lem_4920 ?_
  rw [drop, Function.forall_update_iff s fun b' S => h.1.2.1 b' ∈ S, mem_erase]
  exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, fun b' => if e : b' = b then e ▸ h2 else h3 b' e⟩,
    fun ⟨h1, h2⟩ => ⟨⟨h1, h2 b⟩, fun b' _ => h2 b'⟩⟩

omit [Fintype B] [DecidableEq B] in
theorem iff_of_finset_lem_16 {H : Finset D.C} {i : D.C} {q : Q D} :
    AuxNs1608 (insert i H) q ↔ optionDef_62 D q = some i ∨ AuxNs1608 H q := by
  rw [AuxNs1608, AuxNs1608, iff_of_finset_lem_10, or_assoc]

omit [Fintype B] [DecidableEq B] [Fintype Z] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (X₀ v)] [Fintype Z₀] [DecidableEq Z₀] [Fintype W₀] in
theorem aux_lem_13529 (ι : Z₀) {q : Q D} (hq : optionDef_62 D q ≠ some i) (h : AuxNs3734 Z₀ W₀ X X₀ t)
    (x : aux_sym_1797 Z₀ W₀ t) :
    aux_sym_3201 t H i ι (.inr q) h x =
      auxDef_11549 t (AuxNs1608 H) (finsetDef_273 H) (fun q z => z (aux_sym_115 D q)) (.inr q) h x := by
  simp [aux_sym_3201, auxDef_11549, iff_of_finset_lem_16, iff_of_finset_lem_10, hq]

omit [Fintype B] [DecidableEq B] [Fintype Z] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (X₀ v)] [Fintype Z₀] [DecidableEq Z₀] [Fintype W₀] in
theorem aux_ne_lem_129 (ι : Z₀) {q : Q D} (hq : optionDef_62 D q = some i) (h : AuxNs3734 Z₀ W₀ X X₀ t)
    (x : aux_sym_1797 Z₀ W₀ t) :
    aux_sym_3201 t H i ι (.inr q) h x = aux_sym_294 (q.isLeft → x.1.2 = h.1.2.2 (aux_sym_115 D q)) * aux_sym_294 (x.1.1 = ι) *
      (post t q (aux_sym_6007 t q (h.2 ι)) x.2.2 *
        aux_sym_294 (∀ ι', ι' ≠ ι → x.2.1 ι' = aux_sym_6007 t q (h.2 ι'))) := by
  simp [aux_sym_3201, auxDef_11549, gen, aux_sym_69, aux_eq_lem_9310 t (iff_of_finset_lem_10.2 (.inl hq)), hq, iff_of_finset_lem_16]

variable {ε γ₀ : ℝ} (hD : D.aux_sym_8606 ε γ₀)
include hD

theorem sum_eq_lem_12 : aux_decl_226 t T T₀ s H i = finsetDef_249 t T T₀ s (insert i H) + ∑ ι, auxDef_1052 t T T₀ s H i ι := by
  funext x
  simp only [aux_decl_226, finsetDef_249, auxDef_1052, aux_decl_381, Pi.add_apply, Finset.sum_apply, aux_ne_lem_152,
    Fintype.sum_prod_type (α₁ := AuxNs3734 Z₀ W₀ X X₀ t)]
  conv_rhs => rw [sum_comm]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun h _ => ?_
  have hn : ∏ p, aux_sym_3201 t H i (h.1.2.1 (D.aux_sym_1657 i)) p h (x p) =
      ∏ p, auxDef_11549 t (AuxNs1608 (insert i H)) (finsetDef_273 (insert i H)) (fun q z => z (aux_sym_115 D q)) p h (x p) := by
    refine prod_congr rfl fun p _ => ?_
    rcases p with v | q
    · rfl
    simp only [aux_sym_3201, auxDef_11549]
    split_ifs with hq <;> simp [aux_eq_lem_1109 hD, hq]
  rw
    [← hn, ← sum_eq_lem_633 (h.1.2.1 (D.aux_sym_1657 i)) fun ι => wt t T T₀ s h * ∏ p, aux_sym_3201 t H i ι p h (x
      p),
    ← sum_add_distrib]
  refine sum_congr rfl fun ι _ => ?_
  by_cases e : h.1.2.1 (D.aux_sym_1657 i) = ι <;> simp [e]

variable {H i} (hi : i ∉ H)
include hi

omit [Fintype B] [Fintype Z] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (X₀ v)] [Fintype Z₀] [DecidableEq Z₀] [Fintype W₀] in
theorem aux_eq_lem_1882 {q : Q D} (hq : optionDef_62 D q = some i) (h : AuxNs3734 Z₀ W₀ X X₀ t) (x : aux_sym_1797 Z₀ W₀ t) :
    auxDef_11549 t (AuxNs1608 H) (finsetDef_273 H) (fun q z => z (aux_sym_115 D q)) (.inr q) h x =
      aux_sym_294 (q.isLeft → x.1.2 = h.1.2.2 (aux_sym_115 D q)) * aux_sym_294 (x.2.1 = fun ι => aux_sym_6007 t q (h.2 ι)) := by
  simp only [auxDef_11549, gen]
  rw [aux_eq_lem_5992 t (of_finset_lem_38 hi hq),
    aux_eq_lem_2840 fun h' => absurd h' (of_finset_lem_209 hD hi hq), mul_one]

theorem aux_eq_lem_16342 [Nonempty Z₀] :
    AuxNs451 (aux_decl_226 t T T₀ s H i)
      (aux_sym_6806 (finsetDef_249 t T T₀ s H) (auxDef_15 Z₀ (finsetDef_348 V fun q => optionDef_62 D q = some i))) := by
  rw [aux_decl_226, finsetDef_249, auxDef_15, aux_lem_7245]
  refine aux_lem_17056 (Equiv.refl _) (fun _ => (mul_one _).symm) fun p => ?_
  rcases p with v | q
  · exact Loc.aux_lem_26584 (fun y => (y, Classical.arbitrary Z₀)) fun h _ y => by simp [aux_sym_3201, auxDef_11549]
  by_cases hq : optionDef_62 D q = some i
  · refine Loc.aux_sym_39 (fun y (k : aux_sym_7172 t) => post t q k y.2.2)
      (fun y k => ((y.1, Function.update y.2.1 y.1.1 k, y.2.2), y.1.1)) fun h _ y => ?_
    simp only [Equiv.refl_apply, aux_ne_lem_129 t H i _ hq, aux_eq_lem_1882 t hD hi hq, aux_iff_lem_160, hq,
      true_implies, aux_ne_lem_70]
    by_cases hy : y.1.1 = h.2
    · rw [Fintype.sum_eq_single (aux_sym_6007 t q (h.1.2 y.1.1))]
      · simp [hy]
        ring
      · intro k hk
        simp [aux_sym_7818 hk]
    · simp [aux_sym_7818 hy]
  · exact Loc.aux_lem_26584 (fun y => (y, Classical.arbitrary Z₀)) fun h _ y => by
      simp [aux_lem_13529 t H i h.2 hq, hq]

theorem aux_lem_12920 (ι : Z₀) : AuxNs451 (aux_sym_6806 (auxDef_1052 t T T₀ s H i ι) (aux_sym_201 t V ∅))
    (aux_sym_6806 (aux_sym_201 t V {i}) (finsetDef_249 t T T₀ (drop s (D.aux_sym_1657 i) ι) H)) := by
  rw [auxDef_1052, aux_sym_201, aux_sym_201, finsetDef_249, aux_lem_7245, aux_lem_7245]
  refine aux_lem_17056 (optionDef_66 t fun _ => only (D.aux_sym_1657 i) ι) (fun h => ?_) fun p => ?_
  · simp only [optionDef_66, Equiv.coe_fn_mk, mul_one, one_mul, aux_ne_lem_152]
    by_cases hz : h.1.1.2.1 (D.aux_sym_1657 i) = ι
    · simp [hz]
    have hl : ∀ b, only (D.aux_sym_1657 i) ι b ≠ some (h.1.1.2.1 b) := fun b => by
      unfold only; split_ifs with hb
      exacts [fun e => hz (by subst hb; exact (Option.some.inj e).symm), nofun]
    simp [wt, aux_sym_6844, hl]
  rcases p with v | q
  · exact Loc.aux_lem_26584 (fun x => (x.2, x.1)) fun h _ x => by simp [aux_sym_3201, auxDef_11549, finsetDef_135, optionDef_66]
  by_cases hn : aux_sym_115 D q = D.aux_sym_1657 i
  · have hc : only (D.aux_sym_1657 i) ι (aux_sym_115 D q) = some ι := by simp [only, hn]
    refine Loc.subst (fun x => aux_sym_294 (optionDef_62 D q = some i → x.1.1.1 = ι))
      (fun x => ((x.1.2.1 ι, x.1.2.2), (x.1.1, Function.update   x.1.2.1 ι x.2.1, x.1.2.2)))
      fun h hS x => ?_
    by_cases hq : optionDef_62 D q = some i
    · simp [aux_ne_lem_129 t H i ι hq, finsetDef_135, optionDef_66, hq, aux_eq_lem_1882    t hD hi hq, aux_eq_lem_993, hc,
        aux_lem_29492 t _ _ q hc, aux_ne_lem_212, aux_eq_lem_16528                     t (aux_lem_26954 q),
        aux_eq_lem_9310 t (aux_iff_lem_917.2 hq)]
      ring
    have aux_sym_8036 : h.1.1.2.1 (aux_sym_115 D q) ≠ ι := by
      rw [hn]; exact aux_lem_6364 (left_ne_zero_of_mul (by            rwa [mul_one, aux_ne_lem_152] at hS))
    have key := aux_eq_lem_14997 t (finsetDef_273 H q) q aux_sym_8036 (fun ι' =>     aux_sym_6007 t q (h.1.2 ι')) x.1.2.1 x.2.1
      (aux_sym_6007 t q h.2) x.1.2.2
    beta_reduce at key
    simp [aux_lem_13529 t H i ι hq, finsetDef_135, optionDef_66, auxDef_11549, gen,    hq, aux_eq_lem_993, hc,
      aux_lem_29492 t _ _ q hc, aux_eq_lem_16528 t (aux_lem_26954                     q), aux_eq_lem_16528 t
        (hq ∘ aux_iff_lem_917.1)]
    linear_combination (-(aux_sym_294 (q.isLeft → x.1.1.2 = h.1.1.2.2 (aux_sym_115 D q)) *
      aux_sym_294 (AuxNs1608 H q → x.1.1.1 = h.1.1.2.1 (aux_sym_115 D q)))) * key
  · have hq : optionDef_62 D q ≠ some i := fun e => hn (aux_eq_lem_1109 hD e)
    have hc : only (D.aux_sym_1657 i) ι (aux_sym_115 D q) = none := by simp [only, hn]
    exact Loc.aux_lem_26584 (fun x => (x.2, x.1)) fun h _ x => by
      simp [aux_lem_13529 t H i ι hq, finsetDef_135, optionDef_66, auxDef_11549, aux_eq_lem_993, hc,
        aux_eq_lem_6712 t _ _ q hc, aux_eq_lem_16528 t (aux_lem_26954 q), aux_eq_lem_16528 t
          (hq ∘ aux_iff_lem_917.1)]
      ring

variable (F : Flat) (y : V → AuxNs119) {U : ℝ}
  (hU : ∀ s, finsetDef_249 t T T₀ s H ≠ 0 → F.val (aux_sym_2072 (finsetDef_249 t T T₀ s H) (D.auxDef_5393 y)) ≤ U)
include hU

theorem log_card_le_lem_55 [Nonempty Z₀] (h0 : aux_decl_226 t T T₀ s H i ≠ 0) :
    F.val (aux_sym_2072 (aux_decl_226 t T T₀ s H i) (D.auxDef_5393 y)) ≤
      U + aux_sym_8658 (D.pos '' {a | D.aux_sym_3239 a = some i}) * Real.log (Fintype.card Z₀) := by
  have hr := aux_eq_lem_16342 t T T₀ s hD hi
  have hn : finsetDef_249 t T T₀ s H ≠ 0 := fun e => hr.aux_sym_356 h0 (by rw [e]; funext; simp [aux_sym_6806])
  refine (F.aux_sym_81 hr _).trans ((F.aux_sym_351 _ _ _).trans (add_le_add (hU s hn) ?_))
  rw [log_card_eq_of_finset_lem_7, finset_eq_lem_145]
  exact mul_le_mul_of_nonneg_right (aux_le_lem_7929 hD i) (Real.log_natCast_nonneg _)

theorem aux_le_lem_4235 (ι : Z₀) (h0 : auxDef_1052 t T T₀ s H i ι ≠ 0) :
    F.val (aux_sym_2072 (auxDef_1052 t T T₀ s H i ι) (D.auxDef_5393 y)) ≤ U - t.aux_decl_754 i := by
  have hr := aux_lem_12920 t T T₀ s hD hi ι
  have he := aux_ne_zero_lem_1051 (V := V) t
  have h1 := (F.aux_sym_81 hr (D.auxDef_5393 y)).trans (F.aux_sym_351 _ _ _)
  rw [F.mul _ _ _ h0 he] at h1
  linarith [sum_le_lem_433 t hD F y i, sum_le_lem_350 t F y,
    hU _ fun e => hr.aux_sym_356 (aux_ne_zero_lem_132 h0 he) (by rw [e]; funext; simp [aux_sym_6806])]

theorem aux_lem_33439 [Nonempty V] [Nonempty Z₀] {G : ℝ} (hG : Flat.aux_sym_9435 (D.auxDef_5393 y) ≤ G)
    (hs : G * Real.log (Fintype.card Z₀) ≤ t.aux_decl_754 i) (h0 : finsetDef_249 t T T₀ s (insert i H) ≠ 0) :
    F.val (aux_sym_2072 (finsetDef_249 t T T₀ s (insert i H)) (D.auxDef_5393 y)) ≤
      U + aux_sym_8658 (D.pos '' {a | D.aux_sym_3239 a = some i}) * Real.log (Fintype.card Z₀) + G * Real.log 2 := by
  have h_step_47354 : F.g (D.auxDef_5393 y) ≤ G := (F.aux_le_lem_1953 _).trans hG
  have h2 := Real.log_nonneg one_le_two
  have hL := Real.log_natCast_nonneg (Fintype.card Z₀)
  have hV := mul_nonneg (aux_le_lem_9185 (Set.toFinite (D.pos '' {a | D.aux_sym_3239 a = some i})).isBounded) hL
  have aux_sym_7803 := mul_nonneg ((F.aux_sym_342 _).trans h_step_47354) h2
  have hI := log_card_le_lem_55 t T T₀ s hD hi F y hU
  have hR : ∑ ι, auxDef_1052 t T T₀ s H i ι ≠ 0 →
      F.val (aux_sym_2072 (-∑ ι, auxDef_1052 t T T₀ s H i ι) (D.auxDef_5393 y)) ≤ U := fun hw => by
    rw [← neg_one_smul ℚ, F.smul (by norm_num)]
    refine (F.aux_lem_504 _ _ (aux_le_lem_4235 t T T₀ s hD hi F y hU) hw).trans ?_
    linarith [mul_le_mul_of_nonneg_right h_step_47354 hL]
  rw [← add_neg_cancel_right (finsetDef_249 t T T₀ s (insert i H)) (∑ ι, auxDef_1052 t T T₀ s H i ι),
    ← sum_eq_lem_12 t T T₀ s H i hD] at h0 ⊢
  by_cases aux_sym_8999 : aux_decl_226 t T T₀ s H i = 0
  · rw [aux_sym_8999, zero_add] at h0 ⊢
    linarith [hR fun e => h0 (by rw [e, neg_zero])]
  by_cases hw : ∑ ι, auxDef_1052 t T T₀ s H i ι = 0
  · rw [hw, neg_zero, add_zero]
    linarith [hI aux_sym_8999]
  exact (F.add _ _ _ aux_sym_8999 (neg_ne_zero.2 hw) h0).trans (add_le_add (max_le (hI aux_sym_8999)
    ((hR hw).trans (by linarith))) ((div_mul_cancel₀ _ (Real.log_pos one_lt_two).ne').symm.trans_le
    (mul_le_mul_of_nonneg_right h_step_47354 h2)))

end aux_sym_4249.AuxNs65.aux_sym_9906
