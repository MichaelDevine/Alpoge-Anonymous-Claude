module

public import Proofs.CoreArithmetic.CoreArithmeticNs2722CoreArithmetic448

@[expose] public section

open Finset
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs2722
variable {V X I P : Type} [Fintype V] [DecidableEq V] [Fintype X] [Fintype I] [DecidableEq I]
variable (T : (V → X) → ℚ) (u : V) (c : X → I)

section h_step_hyp_58824
variable (F : LogPlacedTensorCost P) (y : V → P) (q p : P)

theorem convex_measure_le_lem_608 : F.val (core_arithmetic_eq_lem_4396 T y) ≤ F.val (core_arithmetic_eq_lem_4396 (coreArithmeticDef_448 T u c) (coreArithmeticDef_2770 (y u) y)) := by
  have hy : coreArithmeticDef_2770 (y u) y = y ∘ fun o : Option V => o.getD u := by
    ext (_ | v) <;> rfl
  rw [hy]
  exact F.tensor_liouville_le_of_prod_lem (X := fun _ => X × I) (fun o : Option V => o.getD u) _ _ (fun _ _ => 1)
    (fun _ a => (a, c a)) (fun z => by simp [coreArithmeticDef_448]) y

theorem core_arithmetic_eq_lem_7954 : F.val (core_arithmetic_eq_lem_4396 (IsCoreArithmeticEqPred2 T u c) (coreArithmeticDef_588 q p y)) ≤ F.val (core_arithmetic_eq_lem_4396 (IsCoreArithmeticEqPred2 T u c) (coreArithmeticDef_588 p q y)) := by
  let h : Option (Option V) → Option (Option V) := fun o => o.elim (some none) fun o' => o'.elim none (some ∘ some)
  have hy : coreArithmeticDef_588 p q y = coreArithmeticDef_588 q p y ∘ h := by
    ext (_ | _ | v) <;> rfl
  rw [hy]
  exact F.tensor_liouville_le_of_prod_lem (X := fun _ => X × I) h _ _ (fun _ _ => 1) (fun _ a => a)
    (fun z => by rw [prod_const_one, one_mul]; exact if_congr and_comm rfl rfl) _

theorem convex_measure_le_lem_238 :
    F.val (core_arithmetic_eq_lem_4396 (IsCoreArithmeticEqPred2 T u c) (coreArithmeticDef_588 (y u) p y)) ≤ F.val (core_arithmetic_eq_lem_4396 (coreArithmeticDef_448 T u c) (coreArithmeticDef_2770 p y)) := by
  have hy : coreArithmeticDef_588 (y u) p y = coreArithmeticDef_2770 p y ∘ fun o => o.getD (some u) := by
    ext (_ | _ | v) <;> rfl
  rw [hy, ← F.push']
  refine F.tensor_liouville_le_lem_2 (TensorRestricts.core_arithmetic_prop_lem_12 (fun o a => if o = some u ∧ c (a (some (some u))).1 ≠ (a none).2 then 0 else 1)
    (fun o a => a (some o)) fun z => ?_) _
  rw [prod_eq_single (some u) (fun v _ core_arithmetic_eq_lem_15176 => by simp [core_arithmetic_eq_lem_15176]) (by simp)]
  simp only [push, IsCoreArithmeticEqPred2, coreArithmeticDef_448, Option.getD_some, Option.getD_none, true_and, ne_eq, ite_not]
  split_ifs <;> simp_all

theorem convex_measure_le_lem_696 :
    F.val (core_arithmetic_eq_lem_4396 (IsCoreArithmeticEqPred2 T u c) (coreArithmeticDef_588 p p y)) ≤ F.val (core_arithmetic_eq_lem_4396 (coreArithmeticDef_448 T u c) (coreArithmeticDef_2770 p y)) := by
  have hy : coreArithmeticDef_588 p p y = coreArithmeticDef_2770 p y ∘ fun o => o.getD none := by
    ext (_ | _ | v) <;> rfl
  rw [hy, ← F.push']
  refine F.tensor_liouville_le_lem_2 (TensorRestricts.core_arithmetic_prop_lem_12 (fun o a => if o = none ∧ (a (some none)).2 ≠ (a none).2 then 0 else 1)
    (fun o a => a (some o)) fun z => ?_) _
  rw [prod_eq_single none (fun v _ core_arithmetic_eq_lem_15176 => by simp [core_arithmetic_eq_lem_15176]) (by simp)]
  simp only [push, IsCoreArithmeticEqPred2, coreArithmeticDef_448, Option.getD_some, Option.getD_none, true_and, ne_eq, ite_not]
  by_cases h : c (z (some u) (some (some u))).1 = (z none (some none)).2
  · simp [h]
  · simp [h]
end h_step_hyp_58824

variable (F : Flat)

theorem convex_eq_lem_6 {W : Type} {Y : Option W → Type} [Fintype W] [DecidableEq W] [∀ o, Fintype (Y o)]
    (S : (∀ o, Y o) → ℚ) (y : W → EuclideanPlaneR2) : ConvexOn ℝ Set.univ fun q => F.val (core_arithmetic_eq_lem_4396 S (coreArithmeticDef_2770 q y)) := by
  refine ⟨convex_univ, fun q _ q' _ a b ha hb hab => ?_⟩
  have : coreArithmeticDef_2770 (a • q + b • q') y = a • coreArithmeticDef_2770 q y + b • coreArithmeticDef_2770 q' y := by
    funext o
    rcases o with _ | v
    · rfl
    · exact (Convex.combo_self hab (y v)).symm
  simp only [this]
  exact (F.convex_measure_eq_of_convex_lem S).2 trivial trivial ha hb hab

theorem polynomial_rings_le_lem_14 {y : V → EuclideanPlaneR2} {a b : EuclideanPlaneR2} (ha : a ∈ segment ℝ (y u) b) :
    F.val (core_arithmetic_eq_lem_4396 (IsCoreArithmeticEqPred2 T u c) (coreArithmeticDef_588 a b y)) ≤ F.val (core_arithmetic_eq_lem_4396 (coreArithmeticDef_448 T u c) (coreArithmeticDef_2770 b y)) :=
  ((convex_eq_lem_6 F (IsCoreArithmeticEqPred2 T u c) (coreArithmeticDef_2770 b y)).le_on_segment trivial trivial ha).trans
    (max_le (convex_measure_le_lem_238 T u c F.toLogPlacedTensorCost y b) (convex_measure_le_lem_696 T u c F.toLogPlacedTensorCost y b))

end PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs2722
