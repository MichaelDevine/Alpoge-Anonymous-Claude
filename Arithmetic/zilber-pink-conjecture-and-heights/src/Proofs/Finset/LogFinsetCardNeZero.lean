module

public import Proofs.Finset.FinsetOption4
import Proofs.Finset.FinsetCardSumEq9

@[expose] public section

open Finset
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs4664
variable {V X I J P G : Type} [Fintype V] [DecidableEq V] [Fintype X] [Fintype I] [DecidableEq I] [Fintype J]
  [DecidableEq J] [Group G] [MulAction G I]
variable (F : AuxStruct18 P) (w : J → G) {T : (V → X) → ℚ} (u : V) (c : X → I) (y : V → P) (p : P)

omit [Fintype V] [DecidableEq V] [Fintype X] [Fintype I] in
theorem aux_ne_zero_lem_564 (h0 : T ≠ 0) : optionDef_22 T u c ≠ 0 := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 h0
  refine Function.ne_iff.2 ⟨fun o => (o.elim (x u) x, c (x u)), ?_⟩
  simpa [optionDef_22] using hx

theorem log_card_le_of_finset_lem_8 [Nonempty J] (A : J → Finset I)
    (hinj : ∀ j j' i, i ∈ A j → i ∈ A j' → w j • i = w j' • i → j = j') {s : ℝ}
    (h : ∀ j, optionDef_22 (aux_decl_445 (A j) T u c) u c ≠ 0 ∧
      s ≤ F.val (aux_sym_2072 (optionDef_22 (aux_decl_445 (A j) T u c) u c) (optionDef_142 p y))) :
    s + F.g (optionDef_142 p y) * Real.log (Fintype.card J) ≤ F.val (aux_sym_2072 (aux_decl_96 w T u c) (optionDef_27 p p y)) := by
  have chain := F.aux_decl_49 (X := fun _ => X × I) (fun j => optionDef_22 (aux_decl_445 (A j) T u c) u c) (optionDef_142 p y) univ
    univ_nonempty h (Classical.arbitrary J)
  have hg : (F.g fun v : (univ : Finset (Option V)) => optionDef_142 p y v) = F.g (optionDef_142 p y) :=
    F.aux_eq_lem_2826 (by ext b; simp)
  have hy : optionDef_27 p p y = optionDef_142 p y ∘ Option.join := by
    ext (_ | _ | v) <;> rfl
  rw [hg] at chain
  rw [hy]
  refine chain.trans (F.le_of_prod_lem_5 (X := fun _ => (X × I) × J) Option.join _ _
    (fun o a => o.elim (if a.1.2 ∈ A a.2 then 1 else 0) fun v => if v = u ∧ c a.1.1 ∉ A a.2 then 0 else 1)
    (fun o a => o.elim ((a.1.1, w a.2 • a.1.2), a.2) fun _ => a) (fun z => ?_) _)
  have prod : (∏ v : V, if v = u ∧ c (z (some v)).1.1 ∉ A (z (some v)).2 then (0 : ℚ) else 1) =
      if c (z (some u)).1.1 ∈ A (z (some u)).2 then 1 else 0 := by
    rw [prod_eq_single u (fun v _ aux_sym_6589 => by simp [aux_sym_6589]) (by simp)]
    simp
  rw [sum_eq_single (z (some u)).2 (fun j _ hj => ite_eq_right fun hz => hj (hz.1 _ (mem_univ _)).symm) (by simp)]
  simp only [Fintype.prod_option, Option.elim, prod, aux_decl_96, optionDef_22, aux_decl_445, Option.join_some, Option.join_none,
    mem_univ, forall_const, Option.forall, not_true_eq_false, IsEmpty.forall_iff, and_true]
  by_cases hi : c (z (some u)).1.1 = (z none).1.2
  · by_cases hj : (z none).2 = (z (some u)).2
    · simp only [hi, hj, true_and, and_true, ite_true]
      split_ifs <;> simp
    · have := hinj (z (some u)).2 (z none).2 (z none).1.2
      simp only [hi, hj, false_and, ite_false, true_and]
      split_ifs with h₁ h₂ h₃ <;> first | exact absurd (this h₂ h₁ h₃.2).symm hj | simp
  · simp [hi]

theorem log_ne_zero_of_finset_card_lem [Nonempty I] [MulAction.IsPretransitive G I] (hG : AuxNs3684 G T u c) (h0 : T ≠ 0) {A : Finset I}
    (hA : 2 * #Aᶜ ≤ Fintype.card I) {R : ℕ} (hR : Fintype.card I < 2 ^ R) (y' : Option V → P) :
    optionDef_22 (aux_decl_445 A T u c) u c ≠ 0 ∧ F.val (aux_sym_2072 (optionDef_22 T u c) y') - F.g y' * Real.log R ≤
      F.val (aux_sym_2072 (optionDef_22 (aux_decl_445 A T u c) u c) y') := by
  obtain ⟨g, κ, hκ⟩ := aux_lem_19667 G hA hR
  choose r hT hc using hG
  let part (k : Fin R) := optionDef_22 (aux_decl_445 {i | κ i = k} T u c) u c
  have hsum : ∑ k, part k = optionDef_22 T u c := by
    ext z
    simp only [part, optionDef_22, aux_decl_445, Finset.sum_apply, mem_filter, mem_univ, true_and]
    split_ifs <;> simp
  have hres : ∀ k, AuxNs451 (part k) (optionDef_22 (aux_decl_445 A T u c) u c) := by
    intro k
    refine AuxNs451.aux_sym_60 (fun o a => o.elim 1 fun v => if v = u ∧ κ (c a.1) ≠ k then 0 else 1)
      (fun o a => o.elim (a.1, g k • a.2) fun v => (r (g k) v a.1, a.2)) fun z => ?_
    have prod : (∏ v : V, if v = u ∧ κ (c (z (some v)).1) ≠ k then (0 : ℚ) else 1) =
        if κ (c (z (some u)).1) = k then 1 else 0 := by
      rw [prod_eq_single u (fun v _ aux_sym_6589 => by simp [aux_sym_6589]) (by simp)]
      simp
    simp only [Fintype.prod_option, Option.elim, prod, part, optionDef_22, aux_decl_445, mem_filter, mem_univ, true_and, hc,
      hT, smul_left_cancel_iff, one_mul]
    by_cases hk : κ (c (z (some u)).1) = k
    · simp [hk, hk ▸ hκ (c (z (some u)).1)]
    · simp [hk]
  have aux_sym_8036 : ∑ k, part k ≠ 0 := hsum ▸ aux_ne_zero_lem_564 u c h0
  obtain ⟨k, -, hk⟩ := exists_ne_zero_of_sum_ne_zero aux_sym_8036
  refine ⟨(hres k).aux_sym_356 hk, ?_⟩
  have := F.aux_lem_504 part y' (fun k _ => F.aux_sym_81 (hres k) y') aux_sym_8036
  rw [hsum, Fintype.card_fin] at this
  linarith

end aux_sym_4249.AuxNs65.AuxNs4664
