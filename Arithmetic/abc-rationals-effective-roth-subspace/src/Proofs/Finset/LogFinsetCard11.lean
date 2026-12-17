module

public import Proofs.Finset.LogFinsetCardEq3

@[expose] public section

open Finset
noncomputable section
namespace aux_sym_4249.AuxNs65.aux_sym_9906
variable {B Z W V Z₀ W₀ : Type} {X X₀ : V → Type} [Fintype B] [DecidableEq B] [Fintype Z] [Fintype V]
  [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (X₀ v)] [Fintype Z₀] [DecidableEq Z₀] [Fintype W₀]
  {D : AuxNs6751 B} (t : AuxNs5457 D Z W) (T : AuxStruct302 B Z W V X) (T₀ : AuxStruct302 B Z₀ W₀ V X₀) (s : B → Finset Z₀)
  (H : Finset D.C) (i : D.C)

def aux_sym_3201 (ι : Z₀) :
    ∀ p, AuxNs3734 Z₀ W₀ X X₀ t → aux_sym_10363 (fun v => X v × X₀ v) (fun _ : Q D => aux_sym_1797 Z₀ W₀ t) p → ℚ :=
  auxDef_11549 t (AuxNs1608 (insert i H)) (finsetDef_273 (insert i H)) fun q z => if optionDef_62 D q = some i then ι else z (aux_sym_115 D q)

def aux_decl_226 : (∀ p, aux_sym_10363 (fun v => X v × X₀ v) (fun _ : Q D => aux_sym_1797 Z₀ W₀ t) p) → ℚ :=
  aux_decl_381 (fun h : AuxNs3734 Z₀ W₀ X X₀ t × Z₀ => wt t T T₀ s h.1) fun p h => aux_sym_3201 t H i h.2 p h.1

def drop (b : B) (ι : Z₀) : B → Finset Z₀ := Function.update s b ((s b).erase ι)

def only (b : B) (ι : Z₀) (b' : B) : Option Z₀ := if b' = b then some ι else none

def auxDef_1052 (ι : Z₀) : (∀ p, aux_sym_10363 (fun v => X v × X₀ v) (fun _ : Q D => aux_sym_1797 Z₀ W₀ t) p) → ℚ :=
  aux_decl_381 (wt t T T₀ (drop s (D.aux_sym_1657 i) ι)) (aux_sym_3201 t H i ι)

omit [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (X₀ v)] [Fintype Z₀] [Fintype W₀] in
theorem aux_ne_lem_152 (b : B) (ι : Z₀) (h : AuxNs3734 Z₀ W₀ X X₀ t) :
    wt t T T₀ (drop s b ι) h = aux_sym_294 (h.1.2.1 b ≠ ι) * wt t T T₀ s h := by
  rw [wt, wt, ← mul_assoc (aux_sym_294 (_ ≠ ι)), ← aux_eq_lem_15625]
  congr 1
  refine aux_eq_lem_4920 ((Function.forall_update_iff s fun b' S => h.1.2.1 b' ∈ S).trans ?_)
  rw [mem_erase, and_assoc]
  refine and_congr_right fun _ => ⟨fun k b' => ?_, fun k => ⟨k b, fun b' _ => k b'⟩⟩
  by_cases e : b' = b
  exacts [e ▸ k.1, k.2 b' e]

omit [Fintype B] [DecidableEq B] in
theorem iff_of_finset_lem_16 {H : Finset D.C} {i : D.C} {q : Q D} :
    AuxNs1608 (insert i H) q ↔ optionDef_62 D q = some i ∨ AuxNs1608 H q := by
  rw [AuxNs1608, AuxNs1608, iff_of_finset_lem_10, or_assoc]

omit [Fintype B] [DecidableEq B] [Fintype Z] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (X₀ v)] [Fintype Z₀] [DecidableEq Z₀] [Fintype W₀] in
theorem aux_lem_13529 (ι : Z₀) {q : Q D} (hq : optionDef_62 D q ≠ some i) (h : AuxNs3734 Z₀ W₀ X X₀ t) (x : aux_sym_1797 Z₀ W₀ t) :
    aux_sym_3201 t H i ι (.inr q) h x = auxDef_11549 t (AuxNs1608 H) (finsetDef_273 H) (fun q z => z (aux_sym_115 D q)) (.inr q) h x := by
  simp only [aux_sym_3201, auxDef_11549, iff_of_finset_lem_16, iff_of_finset_lem_10, hq, false_or, ite_false]

omit [Fintype B] [DecidableEq B] [Fintype Z] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (X₀ v)] [Fintype Z₀] [DecidableEq Z₀] [Fintype W₀] in
theorem aux_ne_lem_129 (ι : Z₀) {q : Q D} (hq : optionDef_62 D q = some i) (h : AuxNs3734 Z₀ W₀ X X₀ t) (x : aux_sym_1797 Z₀ W₀ t) :
    aux_sym_3201 t H i ι (.inr q) h x = aux_sym_294 (q.isLeft → x.1.2 = h.1.2.2 (aux_sym_115 D q)) * aux_sym_294 (x.1.1 = ι) *
      (post t q (aux_sym_6007 t q (h.2 ι)) x.2.2 * aux_sym_294 (∀ ι', ι' ≠ ι → x.2.1 ι' = aux_sym_6007 t q (h.2 ι'))) := by
  simp only [aux_sym_3201, auxDef_11549, gen, aux_sym_69, iff_of_finset_lem_16, iff_of_finset_lem_10, hq, true_or, ite_true, aux_eq_lem_9310 t trivial,
    forall_true_left]

variable {ε γ₀ : ℝ} (hD : D.aux_sym_8606 ε γ₀)
include hD

theorem sum_eq_lem_12 : aux_decl_226 t T T₀ s H i = finsetDef_249 t T T₀ s (insert i H) + ∑ ι, auxDef_1052 t T T₀ s H i ι := by
  funext x
  simp only [aux_decl_226, finsetDef_249, auxDef_1052, aux_decl_381, Fintype.sum_prod_type (α₂ := Z₀), Pi.add_apply, Finset.sum_apply, aux_ne_lem_152]
  rw [sum_comm (γ := Z₀), ← sum_add_distrib]
  refine sum_congr rfl fun h _ => ?_
  have right : ∀ p, auxDef_11549 t (AuxNs1608 (insert i H)) (finsetDef_273 (insert i H)) (fun q z => z (aux_sym_115 D q)) p h (x p) =
      aux_sym_3201 t H i (h.1.2.1 (D.aux_sym_1657 i)) p h (x p) := by
    rintro (v | q)
    · rfl
    · by_cases hq : optionDef_62 D q = some i <;> simp only [aux_sym_3201, auxDef_11549, hq, ite_true, ite_false]
      rw [aux_eq_lem_1109 hD hq]
  simp only [right]
  rw [← sum_eq_lem_633 (h.1.2.1 (D.aux_sym_1657 i)) fun ι => wt t T T₀ s h * ∏ p, aux_sym_3201 t H i ι p h (x p),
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
  simp only [auxDef_11549, gen, aux_eq_lem_5992 t (of_finset_lem_38 hi hq), of_finset_lem_209 hD hi hq, IsEmpty.forall_iff,
    aux_eq_lem_14101, mul_one]

theorem aux_eq_lem_16342 [Nonempty Z₀] :
    AuxNs451 (aux_decl_226 t T T₀ s H i) (aux_sym_6806 (finsetDef_249 t T T₀ s H) (auxDef_15 Z₀ (finsetDef_348 V fun q => optionDef_62 D q = some i))) := by
  rw [finsetDef_249, auxDef_15, aux_lem_7245]
  refine aux_lem_17056 (Equiv.refl _) (fun _ => (mul_one _).symm) ?_
  rintro (v | q)
  · exact Loc.aux_lem_26584 (fun x => (x, Classical.arbitrary _)) fun h _ x => by simp [aux_sym_3201, auxDef_11549]
  by_cases hq : optionDef_62 D q = some i
  · refine Loc.aux_sym_39 (fun (x : aux_sym_1797 Z₀ W₀ t) k => post t q k x.2.2)
      (fun x k => ((x.1, Function.update x.2.1 x.1.1 k, x.2.2), x.1.1)) fun h _ x => ?_
    simp only [aux_ne_lem_129 t H i _ hq, aux_eq_lem_1882 t hD hi hq, Equiv.refl_apply, aux_iff_lem_160, hq,
      forall_true_left, aux_ne_lem_70]
    by_cases e : x.1.1 = h.2
    · rw [← e, ← sum_eq_lem_500 (aux_sym_6007 t q (h.1.2 x.1.1)) fun k => post t q k x.2.2, sum_mul, mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    · simp [e]
  · exact Loc.aux_lem_26584 (fun x => (x, Classical.arbitrary _)) fun h _ x => by simp [aux_lem_13529 t H i _ hq, hq]

theorem aux_lem_12920 (ι : Z₀) : AuxNs451 (aux_sym_6806 (auxDef_1052 t T T₀ s H i ι) (aux_sym_201 t V ∅))
    (aux_sym_6806 (aux_sym_201 t V {i}) (finsetDef_249 t T T₀ (drop s (D.aux_sym_1657 i) ι) H)) := by
  rw [auxDef_1052, aux_sym_201, aux_sym_201, finsetDef_249, aux_lem_7245, aux_lem_7245]
  refine aux_lem_17056 (optionDef_66 t fun _ => only (D.aux_sym_1657 i) ι) (fun h => ?_) ?_
  · rw [mul_one, one_mul, aux_ne_lem_152, aux_ne_lem_152]
    by_cases e : h.1.1.2.1 (D.aux_sym_1657 i) = ι
    · simp [optionDef_66, e]
    have key : ∀ b, ¬only (D.aux_sym_1657 i) ι b = some (h.1.1.2.1 b) := fun b => by
      rw [only]
      split_ifs with hb
      · exact fun k => e (hb ▸ (Option.some.inj k).symm)
      · simp
    simp only [wt, optionDef_66, aux_sym_6844, Equiv.coe_fn_mk, key, ite_false]
  rintro (v | q)
  · exact Loc.aux_lem_26584 (fun x => (x.2, x.1)) fun h _ x => by simp [aux_sym_3201, auxDef_11549, finsetDef_135, optionDef_66]
  by_cases hb : aux_sym_115 D q = D.aux_sym_1657 i
  · refine Loc.subst (fun x : aux_sym_1797 Z₀ W₀ t × aux_sym_7172 t × AuxStruct21 t => aux_sym_294 (optionDef_62 D q = some i → x.1.1.1 = ι))
      (fun x => ((x.1.2.1 ι, x.1.2.2), x.1.1, Function.update x.1.2.1 ι x.2.1, x.1.2.2)) fun h hh x => ?_
    have hc : only (D.aux_sym_1657 i) ι (aux_sym_115 D q) = some ι := ite_eq_left hb
    have hz : h.1.1.2.1 (aux_sym_115 D q) ≠ ι := by
      rw [mul_one, aux_ne_lem_152] at hh
      exact hb ▸ aux_lem_6364 (left_ne_zero_of_mul hh)
    by_cases hq : optionDef_62 D q = some i
    · simp only [aux_ne_lem_129 t H i _ hq, aux_eq_lem_1882 t hD hi hq, finsetDef_135, Sum.elim_inr, optionDef_66, Equiv.coe_fn_mk,
        aux_eq_lem_993, aux_lem_29492 t _ _ q hc, hc, aux_eq_lem_16528 t (aux_lem_26954 q),
        aux_eq_lem_9310 t (aux_iff_lem_917.2 hq), aux_ne_lem_212, hq, forall_true_left, Option.elim_some]
      ring
    · simp only [aux_lem_13529 t H i _ hq, auxDef_11549, gen, finsetDef_135, Sum.elim_inr, optionDef_66, Equiv.coe_fn_mk,
        aux_eq_lem_993, aux_lem_29492 t _ _ q hc, hc, aux_eq_lem_16528 t (aux_lem_26954 q),
        aux_eq_lem_16528 t (mt aux_iff_lem_917.1 hq), hq, IsEmpty.forall_iff, aux_eq_lem_14101, one_mul, Option.elim_some]
      rw [mul_left_comm, aux_eq_lem_14997 t _ q hz fun ι => aux_sym_6007 t q (h.1.2 ι), mul_assoc]
  · have hq : optionDef_62 D q ≠ some i := mt (aux_eq_lem_1109 hD) hb
    have hc : only (D.aux_sym_1657 i) ι (aux_sym_115 D q) = none := ite_eq_right hb
    refine Loc.aux_lem_26584 (fun x => (x.2, x.1)) fun h _ x => ?_
    simp only [aux_lem_13529 t H i _ hq, auxDef_11549, finsetDef_135, Sum.elim_inr, optionDef_66, Equiv.coe_fn_mk,
      aux_eq_lem_993, aux_eq_lem_6712 t _ _ q hc, hc, aux_eq_lem_16528 t (aux_lem_26954 q),
      aux_eq_lem_16528 t (mt aux_iff_lem_917.1 hq), Option.elim_none, mul_comm]

variable (F : Flat) (y : V → AuxNs119) {U : ℝ}
  (hU : ∀ s, finsetDef_249 t T T₀ s H ≠ 0 → F.val (aux_sym_2072 (finsetDef_249 t T T₀ s H) (D.auxDef_5393 y)) ≤ U)
include hU

theorem log_card_le_lem_55 [Nonempty Z₀] (h0 : aux_decl_226 t T T₀ s H i ≠ 0) :
    F.val (aux_sym_2072 (aux_decl_226 t T T₀ s H i) (D.auxDef_5393 y)) ≤
      U + aux_sym_8658 (D.pos '' {a | D.aux_sym_3239 a = some i}) * Real.log (Fintype.card Z₀) := by
  have hres := aux_eq_lem_16342 t T T₀ s hD hi
  have hN : finsetDef_249 t T T₀ s H ≠ 0 := fun h => hres.aux_sym_356 h0 (by rw [h]; exact funext fun _ => zero_mul _)
  refine (F.aux_sym_81 hres _).trans ((F.aux_sym_351 ..).trans (add_le_add (hU s hN) ?_))
  rw [log_card_eq_of_finset_lem_7, finset_eq_lem_145]
  exact mul_le_mul_of_nonneg_right (aux_le_lem_7929 hD i) (Real.log_natCast_nonneg _)

theorem aux_le_lem_4235 (ι : Z₀) (h0 : auxDef_1052 t T T₀ s H i ι ≠ 0) :
    F.val (aux_sym_2072 (auxDef_1052 t T T₀ s H i ι) (D.auxDef_5393 y)) ≤ U - t.aux_decl_754 i := by
  have hres := aux_lem_12920 t T T₀ s hD hi ι
  have hN : finsetDef_249 t T T₀ (drop s (D.aux_sym_1657 i) ι) H ≠ 0 := fun h =>
    hres.aux_sym_356 (aux_ne_zero_lem_132 h0 (aux_ne_zero_lem_1051 t)) (by rw [h]; exact funext fun _ => mul_zero _)
  have h := (F.aux_sym_81 hres (D.auxDef_5393 y)).trans (F.aux_sym_351 ..)
  rw [F.mul _ _ _ h0 (aux_ne_zero_lem_1051 t)] at h
  linarith [hU _ hN, sum_le_lem_350 t F y, sum_le_lem_433 t hD F y i]

theorem aux_lem_33439 [Nonempty V] [Nonempty Z₀] {G : ℝ} (hG : Flat.aux_sym_9435 (D.auxDef_5393 y) ≤ G)
    (hs : G * Real.log (Fintype.card Z₀) ≤ t.aux_decl_754 i) (h0 : finsetDef_249 t T T₀ s (insert i H) ≠ 0) :
    F.val (aux_sym_2072 (finsetDef_249 t T T₀ s (insert i H)) (D.auxDef_5393 y)) ≤
      U + aux_sym_8658 (D.pos '' {a | D.aux_sym_3239 a = some i}) * Real.log (Fintype.card Z₀) + G * Real.log 2 := by
  have hg : F.g (D.auxDef_5393 y) ≤ G := (F.aux_le_lem_1953 _).trans hG
  have aux_sym_5417 := Real.log_natCast_nonneg (Fintype.card Z₀)
  have h_step_11388 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have aux_sym_7803 : 0 ≤ G * Real.log 2 := mul_nonneg ((F.aux_sym_342 _).trans hg) h_step_11388.le
  have hV : 0 ≤ aux_sym_8658 (D.pos '' {a | D.aux_sym_3239 a = some i}) * Real.log (Fintype.card Z₀) :=
    mul_nonneg (aux_le_lem_9185 (Set.toFinite _).isBounded) aux_sym_5417
  set R := (-1 : ℚ) • ∑ ι, auxDef_1052 t T T₀ s H i ι with hR
  have hsum : finsetDef_249 t T T₀ s (insert i H) = aux_decl_226 t T T₀ s H i + R := by
    rw [sum_eq_lem_12 t T T₀ s H i hD, hR, neg_one_smul, add_neg_cancel_right]
  have h_step_14766 : R ≠ 0 → F.val (aux_sym_2072 R (D.auxDef_5393 y)) ≤ U := fun h => by
    have := F.aux_lem_504 _ (D.auxDef_5393 y) (aux_le_lem_4235 t T T₀ s hD hi F y hU) (right_ne_zero_of_smul h)
    rw [hR, F.smul (by norm_num)]
    linarith [mul_le_mul_of_nonneg_right hg aux_sym_5417]
  rw [hsum] at h0 ⊢
  by_cases hI : aux_decl_226 t T T₀ s H i = 0
  · rw [hI, zero_add] at h0 ⊢
    linarith [h_step_14766 h0]
  have h_step_6577 := log_card_le_lem_55 t T T₀ s hD hi F y hU hI
  by_cases h_step_12408 : R = 0
  · rw [h_step_12408, add_zero]
    linarith
  have hunit : F.val (aux_sym_2072 (finset_aux (A := Bool) univ) (D.auxDef_5393 y)) ≤ G * Real.log 2 := (div_le_iff₀ h_step_11388).1 hg
  exact (F.add _ _ _ hI h_step_12408 h0).trans (add_le_add (max_le h_step_6577 (by linarith [h_step_14766 h_step_12408])) hunit)

end aux_sym_4249.AuxNs65.aux_sym_9906
