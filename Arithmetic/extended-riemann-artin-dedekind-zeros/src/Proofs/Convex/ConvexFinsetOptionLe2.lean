module

public import Proofs.Finset.FinsetOption4

@[expose] public section

open Finset
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs4664
variable {V X I P : Type} [Fintype V] [DecidableEq V] [Fintype X] [Fintype I] [DecidableEq I]
variable (T : (V → X) → ℚ) (u : V) (c : X → I)

section h_step_52070
variable (F : AuxStruct18 P) (y : V → P) (q p : P)

theorem aux_le_lem_1524 :
    F.val (aux_sym_2072 T y) ≤ F.val (aux_sym_2072 (optionDef_22 T u c) (optionDef_142 (y u) y)) := by
  have e : optionDef_142 (y u) y = y ∘ fun o => o.getD u := by funext o; cases o <;> rfl
  rw [e]
  exact F.le_of_prod_lem_5 _ T _ (fun _ _ => 1) (fun _ x => (x, c x)) (fun z => by simp [optionDef_22]) y

theorem aux_lem_10216 :
    F.val (aux_sym_2072 (aux_sym_105 T u c) (optionDef_27 q p y)) ≤ F.val (aux_sym_2072 (aux_sym_105 T u c) (optionDef_27 p q y)) := by
  have e :
      optionDef_27 p q y = optionDef_27 q p y ∘ fun o => o.elim (some none) (·.elim none (some ∘ some)) := by
    funext o; rcases o with _ | _ | v <;> rfl
  rw [e]
  exact F.le_of_prod_lem_5 _ _ _ (fun _ _ => 1) (fun _ x => x) (fun z => by
    simp only [aux_sym_105, prod_const_one, one_mul]; exact if_congr and_comm rfl rfl) _

theorem aux_le_lem_502 :
    F.val (aux_sym_2072 (aux_sym_105 T u c) (optionDef_27 (y u) p y)) ≤ F.val (aux_sym_2072 (optionDef_22 T u c) (optionDef_142 p y)) := by
  have e : optionDef_27 (y u) p y = optionDef_142 p y ∘ fun o => o.elim (some u) id := by
    funext o; rcases o with _ | _ | v <;> rfl
  rw [e, ← F.push']
  refine F.le_of_prod_lem_5 id _ _ (fun o w => if o = some u ∧ c (w (some (some u))).1 ≠ (w none).2
    then 0 else 1) (fun o w => w (some o)) (fun w => ?_) _
  rw [Fintype.prod_eq_single (some u) (fun o h => by simp [h])]
  simp only [push, aux_sym_105, optionDef_22, id]
  split_ifs <;> simp_all

theorem aux_le_lem_1724 :
    F.val (aux_sym_2072 (aux_sym_105 T u c) (optionDef_27 p p y)) ≤ F.val (aux_sym_2072 (optionDef_22 T u c) (optionDef_142 p y)) := by
  have e : optionDef_27 p p y = optionDef_142 p y ∘ fun o => o.elim none id := by
    funext o; rcases o with _ | _ | v <;> rfl
  rw [e, ← F.push']
  refine F.le_of_prod_lem_5 id _ _ (fun o w => if o = none ∧ (w (some none)).2 ≠ (w none).2
    then 0 else 1) (fun o w => w (some o)) (fun w => ?_) _
  rw [Fintype.prod_eq_single none (fun o h => by simp [h])]
  simp only [push, aux_sym_105, optionDef_22, id]
  split_ifs <;> simp_all
end h_step_52070

variable (F : Flat)

theorem convex_of_option_lem {W : Type} {Y : Option W → Type} [Fintype W] [DecidableEq W]
    [∀ o, Fintype (Y o)] (S : (∀ o, Y o) → ℚ) (y : W → AuxNs119) :
    ConvexOn ℝ Set.univ fun q => F.val (aux_sym_2072 S (optionDef_142 q y)) := by
  refine ⟨convex_univ, fun a _ b _ s t hs ht hst => ?_⟩
  have e : optionDef_142 (s • a + t • b) y = s • optionDef_142 a y + t • optionDef_142 b y := by
    funext o; cases o <;> simp [Convex.combo_self hst]
  simpa only [e] using (F.convex_lem S).2 trivial trivial hs ht hst

theorem aux_le_lem_115 {y : V → AuxNs119} {a b : AuxNs119} (ha : a ∈ segment ℝ (y u) b) :
    F.val (aux_sym_2072 (aux_sym_105 T u c) (optionDef_27 a b y)) ≤ F.val (aux_sym_2072 (optionDef_22 T u c) (optionDef_142 b y)) :=
  ((convex_of_option_lem F (aux_sym_105 T u c) (optionDef_142 b y)).le_on_segment trivial trivial ha).trans
    (max_le (aux_le_lem_502 T u c F.toAuxStruct18 y b) (aux_le_lem_1724 T u c F.toAuxStruct18 y b))

end aux_sym_4249.AuxNs65.AuxNs4664
