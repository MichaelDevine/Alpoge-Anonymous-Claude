module

public import Mathlib

@[expose] public section

open Finset
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction
variable {V : Type} {MatrixLinearNs2716 Wo h_step_hyp_9390 h_step_hyp_10630 : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (MatrixLinearNs2716 v)]
  [∀ v, Fintype (Wo v)] [∀ v, Fintype (h_step_hyp_9390 v)] [∀ v, Fintype (h_step_hyp_10630 v)]

def CoreArithmeticNs1902 (T : (∀ v, MatrixLinearNs2716 v × Wo v) → ℚ) (ord : V → ℕ) (h : ℝ) : Prop :=
  ∃ p : V → (∀ v, MatrixLinearNs2716 v × Wo v) → ℝ, (∀ v x, 0 ≤ p v x) ∧
    (∀ v x x', (x v).1 = (x' v).1 → (∀ u, ord u < ord v → x u = x' u) → p v x = p v x') ∧
    (∀ v x, ∑ a : MatrixLinearNs2716 v, p v (Function.update x v (a, (x v).2)) ≤ 1) ∧
    ∀ x, |(T x : ℝ)| ≤ Real.exp h * ∏ v, p v x

def coreArithmeticDef_1680 (S : (∀ v, MatrixLinearNs2716 v × Wo v) → ℚ) (T : (∀ v, h_step_hyp_9390 v × h_step_hyp_10630 v) → ℚ)
    (x : ∀ v, (MatrixLinearNs2716 v × h_step_hyp_9390 v) × (Wo v × h_step_hyp_10630 v)) : ℚ :=
  S (fun v => ((x v).1.1, (x v).2.1)) * T fun v => ((x v).1.2, (x v).2.2)

def IsProdEqPred10 (n : ℕ) (T : (∀ v, MatrixLinearNs2716 v × Wo v) → ℚ) (x : ∀ v, (Fin n → MatrixLinearNs2716 v) × (Fin n → Wo v)) : ℚ :=
  ∏ i, T fun v => ((x v).1 i, (x v).2 i)

namespace CoreArithmeticNs2166
set_option linter.unusedSectionVars false

private theorem core_arithmetic_eq_lem_20394 {X Y : V → Type} (g : ∀ v, X v → Y v) (x : ∀ v, X v) (v : V) (a : X v) :
    (fun w => g w (Function.update x v a w)) = Function.update (fun w => g w (x w)) v (g v a) :=
  funext fun w => Function.apply_update g x v a w

theorem core_arithmetic_prop_lem_3488 {S : (∀ v, MatrixLinearNs2716 v × Wo v) → ℚ} {T : (∀ v, h_step_hyp_9390 v × h_step_hyp_10630 v) → ℚ} {ord : V → ℕ} {h h' : ℝ}
    (hS : CoreArithmeticNs1902 S ord h) (hT : CoreArithmeticNs1902 T ord h') : CoreArithmeticNs1902 (coreArithmeticDef_1680 S T) ord (h + h') := by
  obtain ⟨p, p0, coreArithmeticDef_552, psum, pS⟩ := hS
  obtain ⟨q, q0, h_step_hyp_43336, matrix_det_card_mem_lem_4, polynomialRingsDef_220⟩ := hT
  refine ⟨fun v x => p v (fun w => ((x w).1.1, (x w).2.1)) * q v fun w => ((x w).1.2, (x w).2.2),
    fun v x => mul_nonneg (p0 ..) (q0 ..), fun v x x' h1 h2 => ?_, fun v x => ?_, fun x => ?_⟩
  · exact congrArg₂ _ (coreArithmeticDef_552 v _ _ (by simp only [h1]) fun u hu => by simp only [h2 u hu])
      (h_step_hyp_43336 v _ _ (by simp only [h1]) fun u hu => by simp only [h2 u hu])
  · simp only [core_arithmetic_eq_lem_20394 (X := fun w => (MatrixLinearNs2716 w × h_step_hyp_9390 w) × (Wo w × h_step_hyp_10630 w)) fun w a => (a.1.1, a.2.1),
      core_arithmetic_eq_lem_20394 (X := fun w => (MatrixLinearNs2716 w × h_step_hyp_9390 w) × (Wo w × h_step_hyp_10630 w)) fun w a => (a.1.2, a.2.2)]
    simp only [Fintype.sum_prod_type, ← sum_mul_sum]
    exact (mul_le_of_le_one_left (sum_nonneg fun _ _ => q0 ..) (psum v _)).trans (matrix_det_card_mem_lem_4 v _)
  · rw [coreArithmeticDef_1680, Rat.cast_mul, abs_mul, Real.exp_add, prod_mul_distrib, mul_mul_mul_comm]
    exact mul_le_mul (pS _) (polynomialRingsDef_220 _) (abs_nonneg _) ((abs_nonneg _).trans (pS _))

theorem core_arithmetic_prop_lem_1752 {T : (∀ v, MatrixLinearNs2716 v × Wo v) → ℚ} {ord : V → ℕ} {h : ℝ} (hT : CoreArithmeticNs1902 T ord h) (n : ℕ) :
    CoreArithmeticNs1902 (IsProdEqPred10 n T) ord (n * h) := by
  obtain ⟨p, p0, coreArithmeticDef_552, psum, mvpolyPolyIdealDef_116⟩ := hT
  refine ⟨fun v x => ∏ i, p v fun w => ((x w).1 i, (x w).2 i), fun v x => prod_nonneg fun _ _ => p0 ..,
    fun v x x' h1 h2 => ?_, fun v x => ?_, fun x => ?_⟩
  · exact prod_congr rfl fun i _ => coreArithmeticDef_552 v _ _ (congrFun h1 i) fun u hu => by simp only [h2 u hu]
  · have e (i : Fin n) := core_arithmetic_eq_lem_20394 (X := fun w => (Fin n → MatrixLinearNs2716 w) × (Fin n → Wo w)) fun w a => (a.1 i, a.2 i)
    simp only [e]
    rw [← Fintype.prod_sum fun i a => p v (Function.update (fun w => ((x w).1 i, (x w).2 i)) v (a, (x v).2 i))]
    exact prod_le_one₀ (fun i _ => sum_nonneg fun _ _ => p0 ..) fun i _ => psum v _
  · rw [IsProdEqPred10, Rat.cast_prod, abs_prod, Real.exp_nat_mul, prod_comm, ← Fin.prod_const, ← prod_mul_distrib]
    exact prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => mvpolyPolyIdealDef_116 _

section polynomial_rings_eq_lem_4394
variable (T : (∀ v, MatrixLinearNs2716 v × Wo v) → ℚ) (ord : V → ℕ)

open Classical in
private def mass_2 (k : ℕ) (x : ∀ v, MatrixLinearNs2716 v × Wo v) : ℝ := ∑ x' with ∀ u, ord u < k → x' u = x u, |(T x' : ℝ)|

private theorem fin_place_log_le_lem (k : ℕ) (x : ∀ v, MatrixLinearNs2716 v × Wo v) : 0 ≤ mass_2 T ord k x :=
  sum_nonneg fun _ _ => abs_nonneg _

private theorem core_arithmetic_eq_lem_23912 {k k' : ℕ} {x y : ∀ v, MatrixLinearNs2716 v × Wo v} (hk : ∀ u, ord u < k ↔ ord u < k')
    (h : ∀ u, ord u < k → x u = y u) : mass_2 T ord k x = mass_2 T ord k' y := by
  classical
  unfold mass_2
  refine sum_congr (filter_congr fun x' _ => forall_congr' fun u => ?_) fun _ _ => rfl
  rw [← hk]
  exact forall_congr' fun hu => by rw [h u hu]

private theorem sum_le_lem_1050 (k : ℕ) (x : ∀ v, MatrixLinearNs2716 v × Wo v) : mass_2 T ord (k + 1) x ≤ mass_2 T ord k x := by
  refine sum_le_sum_of_subset_of_nonneg (fun x' hx' => ?_) fun _ _ _ => abs_nonneg _
  simp only [mem_filter, mem_univ, true_and] at hx' ⊢
  exact fun u hu => hx' u (Nat.lt_succ_of_lt hu)

private theorem core_arithmetic_le_of_sum_lem_34 (v : V) (x : ∀ v, MatrixLinearNs2716 v × Wo v) :
    ∑ a : MatrixLinearNs2716 v, mass_2 T ord (ord v + 1) (Function.update x v (a, (x v).2)) ≤ mass_2 T ord (ord v) x := by
  classical
  rw [mass_2, ← sum_fiberwise _ fun x' : ∀ v, MatrixLinearNs2716 v × Wo v => (x' v).1]
  refine sum_le_sum fun a _ => sum_le_sum_of_subset_of_nonneg (fun x' hx' => ?_) fun _ _ _ => abs_nonneg _
  simp only [mem_filter, mem_univ, true_and] at hx' ⊢
  refine ⟨fun u hu => ?_, by simp [hx' v (Nat.lt_succ_self _)]⟩
  rw [hx' u (Nat.lt_succ_of_lt hu), Function.update_of_ne (ne_of_apply_ne ord hu.ne)]

private theorem abs_le_lem_474 (k : ℕ) (x : ∀ v, MatrixLinearNs2716 v × Wo v) : |(T x : ℝ)| ≤ mass_2 T ord k x :=
  single_le_sum (f := fun x' => |(T x' : ℝ)|) (fun _ _ => abs_nonneg _) (by simp)

variable {T ord}

theorem core_arithmetic_prop_of_exp_inj_lem (h_step_hyp_30152 : Function.Injective ord) (t : V)
    (ht : ∀ v ≠ t, ord t < ord v) [Subsingleton (MatrixLinearNs2716 t)] (hW : ∀ v ≠ t, Subsingleton (Wo v)) {h : ℝ}
    (hh : ∀ a, open Classical in ∑ x with x t = a, |(T x : ℝ)| ≤ Real.exp h) : CoreArithmeticNs1902 T ord h := by
  let p : V → (∀ v, MatrixLinearNs2716 v × Wo v) → ℝ := fun v x =>
    if v = t then 1 else mass_2 T ord (ord v + 1) x / mass_2 T ord (ord v) x
  have p0 (v x) : 0 ≤ p v x := by
    simp only [p]
    split_ifs
    exacts [zero_le_one, div_nonneg (fin_place_log_le_lem ..) (fin_place_log_le_lem ..)]
  refine ⟨p, p0, fun v x x' h1 h2 => ?_, fun v x => ?_, fun x => ?_⟩
  · by_cases core_arithmetic_eq_lem_15176 : v = t
    · simp only [p, core_arithmetic_eq_lem_15176, ite_true]
    have := hW v core_arithmetic_eq_lem_15176
    have h3 : ∀ u, ord u < ord v + 1 → x u = x' u := fun u hu => by
      rcases (Nat.le_of_lt_succ hu).eq_or_lt with e | e
      · obtain rfl := h_step_hyp_30152 e
        exact Prod.ext h1 (Subsingleton.elim ..)
      · exact h2 u e
    simp only [p, core_arithmetic_eq_lem_23912 T ord (fun _ => Iff.rfl) h2, core_arithmetic_eq_lem_23912 T ord (fun _ => Iff.rfl) h3]
  · by_cases core_arithmetic_eq_lem_15176 : v = t
    · subst core_arithmetic_eq_lem_15176
      simpa [p] using Fintype.card_le_one_iff_subsingleton.2 ‹_›
    have e (a : MatrixLinearNs2716 v) : mass_2 T ord (ord v) (Function.update x v (a, (x v).2)) = mass_2 T ord (ord v) x :=
      core_arithmetic_eq_lem_23912 T ord (fun _ => Iff.rfl) fun u hu => Function.update_of_ne (ne_of_apply_ne ord hu.ne) ..
    simp only [p, core_arithmetic_eq_lem_15176, ite_false, e, ← sum_div]
    exact div_le_one_of_le₀ (core_arithmetic_le_of_sum_lem_34 T ord v x) (fin_place_log_le_lem ..)
  have matrix_linear_mem_lem_122 : ∀ k, ord t + 1 ≤ k → mass_2 T ord k x ≤ Real.exp h * ∏ v with ord v < k, p v x := fun k hk => by
    induction k, hk using Nat.le_induction with
    | base =>
      have only (v : V) : ord v < ord t + 1 ↔ v = t :=
        ⟨fun core_arithmetic_eq_lem_15176 => by_contra fun coeff_ne_zero_of_val_lem => (ht v coeff_ne_zero_of_val_lem).not_ge (Nat.le_of_lt_succ core_arithmetic_eq_lem_15176), fun e => e ▸ Nat.lt_succ_self _⟩
      rw [prod_eq_one fun v core_arithmetic_eq_lem_15176 => ite_eq_left ((only v).1 (mem_filter.1 core_arithmetic_eq_lem_15176).2), mul_one]
      refine le_trans (le_of_eq ?_) (hh (x t))
      exact sum_congr (by ext x'; simp [only]) fun _ _ => rfl
    | succ k hk ih =>
      by_cases core_arithmetic_eq_lem_15176 : ∃ v, ord v = k
      · obtain ⟨v, rfl⟩ := core_arithmetic_eq_lem_15176
        have hvt : v ≠ t := fun e => by simp [e] at hk
        have hs : (univ.filter fun u => ord u < ord v + 1) = insert v (univ.filter fun u => ord u < ord v) := by
          ext u
          simp [le_iff_eq_or_lt, h_step_hyp_30152.eq_iff]
        rw [hs, prod_insert (by simp), mul_left_comm]
        refine le_trans ?_ (mul_le_mul_of_nonneg_left ih (p0 v x))
        simp only [p, hvt, ite_false]
        rcases (fin_place_log_le_lem T ord (ord v) x).eq_or_lt with e | e
        · rw [← e, mul_zero]
          exact e ▸ sum_le_lem_1050 T ord (ord v) x
        · rw [div_mul_cancel₀ _ e.ne']
      · have statement_type_bridge (u : V) : ord u < k + 1 ↔ ord u < k := by
          have := not_exists.1 core_arithmetic_eq_lem_15176 u
          omega
        simp only [statement_type_bridge]
        exact (sum_le_lem_1050 T ord k x).trans ih
  obtain ⟨k, hk⟩ := Finite.exists_le ord
  have := (abs_le_lem_474 T ord _ x).trans (matrix_linear_mem_lem_122 (k + 1) (Nat.succ_le_succ (hk t)))
  rwa [filter_true_of_mem fun v _ => Nat.lt_succ_of_le (hk v)] at this

end polynomial_rings_eq_lem_4394
end CoreArithmeticNs2166
end PlacedTensorLiouville.LiouvilleMeasureExtraction
