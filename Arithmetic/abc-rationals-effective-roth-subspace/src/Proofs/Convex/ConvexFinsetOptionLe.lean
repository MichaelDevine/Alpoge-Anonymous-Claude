module

public import Proofs.Finset.FinsetOption2

@[expose] public section

open Finset
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs4664
variable {V X I P : Type} [Fintype V] [DecidableEq V] [Fintype X] [Fintype I] [DecidableEq I]
variable (T : (V → X) → ℚ) (u : V) (c : X → I)

section h_step_52070
variable (F : AuxStruct18 P) (y : V → P) (q p : P)

theorem aux_le_lem_1524 : F.val (aux_sym_2072 T y) ≤ F.val (aux_sym_2072 (optionDef_22 T u c) (optionDef_142 (y u) y)) := by
  have hy : optionDef_142 (y u) y = y ∘ fun o : Option V => o.getD u := by
    ext (_ | v) <;> rfl
  rw [hy]
  exact F.le_of_prod_lem_5 (X := fun _ => X × I) (fun o : Option V => o.getD u) _ _ (fun _ _ => 1)
    (fun _ a => (a, c a)) (fun z => by simp [optionDef_22]) y

theorem aux_lem_10216 : F.val (aux_sym_2072 (aux_sym_105 T u c) (optionDef_27 q p y)) ≤ F.val (aux_sym_2072 (aux_sym_105 T u c) (optionDef_27 p q y)) := by
  let h : Option (Option V) → Option (Option V) := fun o => o.elim (some none) fun o' => o'.elim none (some ∘ some)
  have hy : optionDef_27 p q y = optionDef_27 q p y ∘ h := by
    ext (_ | _ | v) <;> rfl
  rw [hy]
  exact F.le_of_prod_lem_5 (X := fun _ => X × I) h _ _ (fun _ _ => 1) (fun _ a => a)
    (fun z => by rw [prod_const_one, one_mul]; exact if_congr and_comm rfl rfl) _

theorem aux_le_lem_502 :
    F.val (aux_sym_2072 (aux_sym_105 T u c) (optionDef_27 (y u) p y)) ≤ F.val (aux_sym_2072 (optionDef_22 T u c) (optionDef_142 p y)) := by
  have hy : optionDef_27 (y u) p y = optionDef_142 p y ∘ fun o => o.getD (some u) := by
    ext (_ | _ | v) <;> rfl
  rw [hy, ← F.push']
  refine F.aux_sym_81 (AuxNs451.aux_sym_60 (fun o a => if o = some u ∧ c (a (some (some u))).1 ≠ (a none).2 then 0 else 1)
    (fun o a => a (some o)) fun z => ?_) _
  rw [prod_eq_single (some u) (fun v _ aux_sym_6589 => by simp [aux_sym_6589]) (by simp)]
  simp only [push, aux_sym_105, optionDef_22, Option.getD_some, Option.getD_none, true_and, ne_eq, ite_not]
  split_ifs <;> simp_all

theorem aux_le_lem_1724 :
    F.val (aux_sym_2072 (aux_sym_105 T u c) (optionDef_27 p p y)) ≤ F.val (aux_sym_2072 (optionDef_22 T u c) (optionDef_142 p y)) := by
  have hy : optionDef_27 p p y = optionDef_142 p y ∘ fun o => o.getD none := by
    ext (_ | _ | v) <;> rfl
  rw [hy, ← F.push']
  refine F.aux_sym_81 (AuxNs451.aux_sym_60 (fun o a => if o = none ∧ (a (some none)).2 ≠ (a none).2 then 0 else 1)
    (fun o a => a (some o)) fun z => ?_) _
  rw [prod_eq_single none (fun v _ aux_sym_6589 => by simp [aux_sym_6589]) (by simp)]
  simp only [push, aux_sym_105, optionDef_22, Option.getD_some, Option.getD_none, true_and, ne_eq, ite_not]
  by_cases h : c (z (some u) (some (some u))).1 = (z none (some none)).2
  · simp [h]
  · simp [h]
end h_step_52070

variable (F : Flat)

theorem convex_of_option_lem {W : Type} {Y : Option W → Type} [Fintype W] [DecidableEq W] [∀ o, Fintype (Y o)]
    (S : (∀ o, Y o) → ℚ) (y : W → AuxNs119) : ConvexOn ℝ Set.univ fun q => F.val (aux_sym_2072 S (optionDef_142 q y)) := by
  refine ⟨convex_univ, fun q _ q' _ a b ha hb hab => ?_⟩
  have : optionDef_142 (a • q + b • q') y = a • optionDef_142 q y + b • optionDef_142 q' y := by
    funext o
    rcases o with _ | v
    · rfl
    · exact (Convex.combo_self hab (y v)).symm
  simp only [this]
  exact (F.convex_lem S).2 trivial trivial ha hb hab

theorem aux_le_lem_115 {y : V → AuxNs119} {a b : AuxNs119} (ha : a ∈ segment ℝ (y u) b) :
    F.val (aux_sym_2072 (aux_sym_105 T u c) (optionDef_27 a b y)) ≤ F.val (aux_sym_2072 (optionDef_22 T u c) (optionDef_142 b y)) :=
  ((convex_of_option_lem F (aux_sym_105 T u c) (optionDef_142 b y)).le_on_segment trivial trivial ha).trans
    (max_le (aux_le_lem_502 T u c F.toAuxStruct18 y b) (aux_le_lem_1724 T u c F.toAuxStruct18 y b))

end aux_sym_4249.AuxNs65.AuxNs4664
