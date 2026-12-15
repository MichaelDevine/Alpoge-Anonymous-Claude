module

public import Proofs.CoreArithmetic.CoreArithmeticNs2722CoreArithmetic448Part2

@[expose] public section

open Finset
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs2722
variable {V X I P : Type} [Fintype V] [DecidableEq V] [Fintype X] [Fintype I] [DecidableEq I]
variable (T : (V → X) → ℚ) (u : V) (c : X → I)

section h_step_hyp_58824
variable (F : LogPlacedTensorCost P) (y : V → P) (q p : P)

theorem convex_measure_le_lem_608 :
    F.val (core_arithmetic_eq_lem_4396 T y) ≤ F.val (core_arithmetic_eq_lem_4396 (coreArithmeticDef_448 T u c) (coreArithmeticDef_2770 (y u) y)) := by
  have e : coreArithmeticDef_2770 (y u) y = y ∘ fun o => o.getD u := by funext o; cases o <;> rfl
  rw [e]
  exact F.tensor_liouville_le_of_prod_lem _ T _ (fun _ _ => 1) (fun _ x => (x, c x)) (fun z => by simp [coreArithmeticDef_448]) y

theorem core_arithmetic_eq_lem_7954 :
    F.val (core_arithmetic_eq_lem_4396 (IsCoreArithmeticEqPred2 T u c) (coreArithmeticDef_588 q p y)) ≤ F.val (core_arithmetic_eq_lem_4396 (IsCoreArithmeticEqPred2 T u c) (coreArithmeticDef_588 p q y)) := by
  have e :
      coreArithmeticDef_588 p q y = coreArithmeticDef_588 q p y ∘ fun o => o.elim (some none) (·.elim none (some ∘ some)) := by
    funext o; rcases o with _ | _ | v <;> rfl
  rw [e]
  exact F.tensor_liouville_le_of_prod_lem _ _ _ (fun _ _ => 1) (fun _ x => x) (fun z => by
    simp only [IsCoreArithmeticEqPred2, prod_const_one, one_mul]; exact if_congr and_comm rfl rfl) _

theorem convex_measure_le_lem_238 :
    F.val (core_arithmetic_eq_lem_4396 (IsCoreArithmeticEqPred2 T u c) (coreArithmeticDef_588 (y u) p y)) ≤ F.val (core_arithmetic_eq_lem_4396 (coreArithmeticDef_448 T u c) (coreArithmeticDef_2770 p y)) := by
  have e : coreArithmeticDef_588 (y u) p y = coreArithmeticDef_2770 p y ∘ fun o => o.elim (some u) id := by
    funext o; rcases o with _ | _ | v <;> rfl
  rw [e, ← F.push']
  refine F.tensor_liouville_le_of_prod_lem id _ _ (fun o w => if o = some u ∧ c (w (some (some u))).1 ≠ (w none).2
    then 0 else 1) (fun o w => w (some o)) (fun w => ?_) _
  rw [Fintype.prod_eq_single (some u) (fun o h => by simp [h])]
  simp only [push, IsCoreArithmeticEqPred2, coreArithmeticDef_448, id]
  split_ifs <;> simp_all

theorem convex_measure_le_lem_696 :
    F.val (core_arithmetic_eq_lem_4396 (IsCoreArithmeticEqPred2 T u c) (coreArithmeticDef_588 p p y)) ≤ F.val (core_arithmetic_eq_lem_4396 (coreArithmeticDef_448 T u c) (coreArithmeticDef_2770 p y)) := by
  have e : coreArithmeticDef_588 p p y = coreArithmeticDef_2770 p y ∘ fun o => o.elim none id := by
    funext o; rcases o with _ | _ | v <;> rfl
  rw [e, ← F.push']
  refine F.tensor_liouville_le_of_prod_lem id _ _ (fun o w => if o = none ∧ (w (some none)).2 ≠ (w none).2
    then 0 else 1) (fun o w => w (some o)) (fun w => ?_) _
  rw [Fintype.prod_eq_single none (fun o h => by simp [h])]
  simp only [push, IsCoreArithmeticEqPred2, coreArithmeticDef_448, id]
  split_ifs <;> simp_all
end h_step_hyp_58824

variable (F : Flat)

theorem convex_eq_lem_6 {W : Type} {Y : Option W → Type} [Fintype W] [DecidableEq W]
    [∀ o, Fintype (Y o)] (S : (∀ o, Y o) → ℚ) (y : W → EuclideanPlaneR2) :
    ConvexOn ℝ Set.univ fun q => F.val (core_arithmetic_eq_lem_4396 S (coreArithmeticDef_2770 q y)) := by
  refine ⟨convex_univ, fun a _ b _ s t hs ht hst => ?_⟩
  have e : coreArithmeticDef_2770 (s • a + t • b) y = s • coreArithmeticDef_2770 a y + t • coreArithmeticDef_2770 b y := by
    funext o; cases o <;> simp [Convex.combo_self hst]
  simpa only [e] using (F.convex_measure_eq_of_convex_lem S).2 trivial trivial hs ht hst

theorem polynomial_rings_le_lem_14 {y : V → EuclideanPlaneR2} {a b : EuclideanPlaneR2} (ha : a ∈ segment ℝ (y u) b) :
    F.val (core_arithmetic_eq_lem_4396 (IsCoreArithmeticEqPred2 T u c) (coreArithmeticDef_588 a b y)) ≤ F.val (core_arithmetic_eq_lem_4396 (coreArithmeticDef_448 T u c) (coreArithmeticDef_2770 b y)) :=
  ((convex_eq_lem_6 F (IsCoreArithmeticEqPred2 T u c) (coreArithmeticDef_2770 b y)).le_on_segment trivial trivial ha).trans
    (max_le (convex_measure_le_lem_238 T u c F.toLogPlacedTensorCost y b) (convex_measure_le_lem_696 T u c F.toLogPlacedTensorCost y b))

end PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs2722
