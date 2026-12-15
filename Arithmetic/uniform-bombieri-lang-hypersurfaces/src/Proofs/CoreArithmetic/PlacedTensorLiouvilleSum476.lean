module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLe

@[expose] public section

noncomputable section
namespace PlacedTensorLiouville
namespace CoreArithmeticNs176
variable {X : Type*} [MetricSpace X]

def sumDef_476 {q : ℕ} (x : (Fin q → Bool) → X) : ℝ := ∑ s, dist (x s) (x fun i => !s i) ^ 2

def sumDef_480 {q : ℕ} (x : (Fin q → Bool) → X) : ℝ :=
  ∑ s, ∑ i, dist (x s) (x (Function.update s i (!s i))) ^ 2

def sumDef_102 {q : ℕ} (x : (Fin (q + 1) → Bool) → X) (b : Bool) (s : Fin q → Bool) : X := x (Fin.cons b s)

variable {q : ℕ}

theorem core_arithmetic_prop_of_sum_lem_30 (f : (Fin (q + 1) → Bool) → ℝ) :
    ∑ s, f s = ∑ s : Fin q → Bool, (f (Fin.cons true s) + f (Fin.cons false s)) := by
  rw [← (Fin.consEquiv fun _ => Bool).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool, Finset.sum_add_distrib]
  rfl

theorem sum_eq_lem_1892 (f : (Fin q → Bool) → ℝ) : ∑ s : Fin q → Bool, f (fun i => !s i) = ∑ s, f s :=
  (Equiv.piCongrRight fun _ : Fin q => Equiv.boolNot).sum_comp f

theorem core_arithmetic_eq_lem_1510 (b : Bool) (s : Fin q → Bool) :
    (fun i => !(Fin.cons b s : Fin (q + 1) → Bool) i) = Fin.cons (!b) fun i => !s i := by
  funext i
  refine Fin.cases rfl (fun _ => rfl) i

theorem core_arithmetic_eq_of_sum_lem_26 (x : (Fin (q + 1) → Bool) → X) : sumDef_476 x = ∑ s : Fin q → Bool,
    (dist (sumDef_102 x true s) (sumDef_102 x false fun i => !s i) ^ 2 +
      dist (sumDef_102 x false s) (sumDef_102 x true fun i => !s i) ^ 2) := by
  simp only [sumDef_476, core_arithmetic_prop_of_sum_lem_30, core_arithmetic_eq_lem_1510, sumDef_102, Bool.not_true, Bool.not_false]

theorem sum_eq_lem_1498 (x : (Fin (q + 1) → Bool) → X) : sumDef_480 x = sumDef_480 (sumDef_102 x true) +
    sumDef_480 (sumDef_102 x false) + 2 * ∑ s, dist (sumDef_102 x true s) (sumDef_102 x false s) ^ 2 := by
  simp only [sumDef_480, core_arithmetic_prop_of_sum_lem_30, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Fin.update_cons_zero,
    ← Fin.cons_update, sumDef_102, Bool.not_true, Bool.not_false, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [dist_comm (x (Fin.cons false s)) (x (Fin.cons true s)), Finset.sum_add_distrib]
  ring

variable [CoreArithmeticNs176 X]

theorem sum_le_lem_1082 (x : (Fin (q + 1) → Bool) → X) : sumDef_476 x ≤ sumDef_476 (sumDef_102 x true) +
    sumDef_476 (sumDef_102 x false) + 2 * ∑ s, dist (sumDef_102 x true s) (sumDef_102 x false s) ^ 2 := by
  have flip := sum_eq_lem_1892 fun s => dist (sumDef_102 x true s) (sumDef_102 x false s) ^ 2
  rw [core_arithmetic_eq_of_sum_lem_26, two_mul]
  nth_rewrite 1 [← flip]
  simp only [sumDef_476, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun s _ => ?_
  have four := convex_measure_le_lem_1256 (sumDef_102 x true s) (sumDef_102 x false s) (sumDef_102 x false fun i => !s i)
    (sumDef_102 x true fun i => !s i)
  rw [dist_comm (sumDef_102 x false fun i => !s i), dist_comm (sumDef_102 x true fun i => !s i) (sumDef_102 x true s)]
    at four
  linarith

theorem abs_le_lem_1376 (x : (Fin q → Bool) → X) : sumDef_476 x ≤ sumDef_480 x := by
  induction q with
  | zero =>
    have statement_type_bridge (s : Fin 0 → Bool) : (fun i => !s i) = s := Subsingleton.elim _ _
    simp [sumDef_476, sumDef_480, statement_type_bridge]
  | succ q ih =>
    have step := sum_le_lem_1082 x
    rw [sum_eq_lem_1498]
    linarith [ih (sumDef_102 x true), ih (sumDef_102 x false)]

end CoreArithmeticNs176
end PlacedTensorLiouville
