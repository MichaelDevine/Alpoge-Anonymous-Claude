module

public import Proofs.Measure.MeasureInnerProdTendstoLe2

@[expose] public section

noncomputable section
namespace aux_sym_4249
namespace AuxNs355
variable {X : Type*} [MetricSpace X]

def distSumDef_2 {q : ℕ} (x : (Fin q → Bool) → X) : ℝ := ∑ s, dist (x s) (x fun i => !s i) ^ 2

def distSumDef_3 {q : ℕ} (x : (Fin q → Bool) → X) : ℝ :=
  ∑ s, ∑ i, dist (x s) (x (Function.update s i (!s i))) ^ 2

def auxDef_1855 {q : ℕ} (x : (Fin (q + 1) → Bool) → X) (b : Bool) (s : Fin q → Bool) : X :=
  x (Fin.cons b s)

variable {q : ℕ}

theorem sum_eq_lem_159 (f : (Fin (q + 1) → Bool) → ℝ) :
    ∑ s, f s = ∑ s : Fin q → Bool, (f (Fin.cons true s) + f (Fin.cons false s)) := by
  rw [← (Fin.consEquiv fun _ => Bool).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool,
    ← Finset.sum_add_distrib]
  rfl

theorem sum_eq_lem_666 (f : (Fin q → Bool) → ℝ) : ∑ s : Fin q → Bool, f (fun i => !s i) = ∑ s, f s :=
  Fintype.sum_equiv ⟨fun s i => !s i, fun s i => !s i, fun s => by simp, fun s => by simp⟩
    _ _ fun _ => rfl

theorem aux_eq_lem_1088 (b : Bool) (s : Fin q → Bool) :
    (fun i => !(Fin.cons b s : Fin (q + 1) → Bool) i) = Fin.cons (!b) fun i => !s i := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp

theorem dist_sum_eq_lem_2 (x : (Fin (q + 1) → Bool) → X) : distSumDef_2 x = ∑ s : Fin q → Bool,
    (dist (auxDef_1855 x true s) (auxDef_1855 x false fun i => !s i) ^ 2 +
      dist (auxDef_1855 x false s) (auxDef_1855 x true fun i => !s i) ^ 2) := by
  rw [distSumDef_2, sum_eq_lem_159]
  simp only [aux_eq_lem_1088, Bool.not_true, Bool.not_false, auxDef_1855]

theorem dist_sum_eq_lem_5 (x : (Fin (q + 1) → Bool) → X) : distSumDef_3 x = distSumDef_3 (auxDef_1855 x true) +
    distSumDef_3 (auxDef_1855 x false) + 2 * ∑ s, dist (auxDef_1855 x true s) (auxDef_1855 x false s) ^ 2 := by
  simp only [distSumDef_3, sum_eq_lem_159, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
    Fin.update_cons_zero, ← Fin.cons_update, auxDef_1855, Bool.not_true, Bool.not_false]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [dist_comm (x (Fin.cons false s))]
  ring

variable [AuxNs355 X]

theorem dist_sum_le_lem_27 (x : (Fin (q + 1) → Bool) → X) : distSumDef_2 x ≤ distSumDef_2 (auxDef_1855 x true) +
    distSumDef_2 (auxDef_1855 x false) + 2 * ∑ s, dist (auxDef_1855 x true s) (auxDef_1855 x false s) ^ 2 := by
  rw [dist_sum_eq_lem_2]
  have key := Finset.sum_le_sum fun s (_ : s ∈ Finset.univ) =>
    aux_sym_3439 (auxDef_1855 x true s) (auxDef_1855 x false s) (auxDef_1855 x false fun i => !s i)
      (auxDef_1855 x true fun i => !s i)
  simp only [Finset.sum_add_distrib] at key
  have h1 := sum_eq_lem_666 fun s => dist (auxDef_1855 x true s) (auxDef_1855 x false s) ^ 2
  have h2 : ∑ s, dist (auxDef_1855 x true fun i => !s i) (auxDef_1855 x true s) ^ 2 =
      distSumDef_2 (auxDef_1855 x true) := Finset.sum_congr rfl fun _ _ => by rw [dist_comm]
  have h3 : ∑ s : Fin q → Bool,
      dist (auxDef_1855 x false fun i => !s i) (auxDef_1855 x true fun i => !s i) ^ 2 =
      ∑ s, dist (auxDef_1855 x true s) (auxDef_1855 x false s) ^ 2 := by
    rw [← h1]; exact Finset.sum_congr rfl fun _ _ => by rw [dist_comm]
  have h4 : ∑ s : Fin q → Bool, dist (auxDef_1855 x false s) (auxDef_1855 x false fun i => !s i) ^ 2 =
      distSumDef_2 (auxDef_1855 x false) := rfl
  rw [Finset.sum_add_distrib]
  linarith

theorem aux_le_lem_6038 (x : (Fin q → Bool) → X) : distSumDef_2 x ≤ distSumDef_3 x := by
  induction q with
  | zero =>
    have h : ∀ s : Fin 0 → Bool, (fun i => !s i) = s := fun s => funext fun i => i.elim0
    simp [distSumDef_2, distSumDef_3, h]
  | succ q ih =>
    have := dist_sum_le_lem_27 x
    have := ih (auxDef_1855 x true)
    have := ih (auxDef_1855 x false)
    rw [dist_sum_eq_lem_5]
    linarith

end AuxNs355
end aux_sym_4249
