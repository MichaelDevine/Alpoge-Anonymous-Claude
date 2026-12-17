module

public import Mathlib

@[expose] public section

open Finset
noncomputable section
namespace aux_sym_4249.AuxNs65
variable {V : Type} {aux_sym_10136 Wo h_step_8244 h_step_9348 : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (aux_sym_10136 v)]
  [∀ v, Fintype (Wo v)] [∀ v, Fintype (h_step_8244 v)] [∀ v, Fintype (h_step_9348 v)]

def AuxNs3219 (T : (∀ v, aux_sym_10136 v × Wo v) → ℚ) (ord : V → ℕ) (h : ℝ) : Prop :=
  ∃ p : V → (∀ v, aux_sym_10136 v × Wo v) → ℝ, (∀ v x, 0 ≤ p v x) ∧
    (∀ v x x', (x v).1 = (x' v).1 → (∀ u, ord u < ord v → x u = x' u) → p v x = p v x') ∧
    (∀ v x, ∑ a : aux_sym_10136 v, p v (Function.update x v (a, (x v).2)) ≤ 1) ∧
    ∀ x, |(T x : ℝ)| ≤ Real.exp h * ∏ v, p v x

def aux_decl_757 (S : (∀ v, aux_sym_10136 v × Wo v) → ℚ) (T : (∀ v, h_step_8244 v × h_step_9348 v) → ℚ)
    (x : ∀ v, (aux_sym_10136 v × h_step_8244 v) × (Wo v × h_step_9348 v)) : ℚ :=
  S (fun v => ((x v).1.1, (x v).2.1)) * T fun v => ((x v).1.2, (x v).2.2)

def aux_decl_788 (n : ℕ) (T : (∀ v, aux_sym_10136 v × Wo v) → ℚ) (x : ∀ v, (Fin n → aux_sym_10136 v) × (Fin n → Wo v)) : ℚ :=
  ∏ i, T fun v => ((x v).1 i, (x v).2 i)

namespace AuxNs3701
set_option linter.unusedSectionVars false

private theorem aux_eq_lem_13151 {X Y : V → Type} (g : ∀ v, X v → Y v) (x : ∀ v, X v) (v : V) (a : X v) :
    (fun w => g w (Function.update x v a w)) = Function.update (fun w => g w (x w)) v (g v a) :=
  funext fun w => Function.apply_update g x v a w

theorem aux_lem_29696 {S : (∀ v, aux_sym_10136 v × Wo v) → ℚ} {T : (∀ v, h_step_8244 v × h_step_9348 v) → ℚ} {ord : V → ℕ} {h h' : ℝ}
    (hS : AuxNs3219 S ord h) (hT : AuxNs3219 T ord h') : AuxNs3219 (aux_decl_757 S T) ord (h + h') := by
  obtain ⟨p, p0, aux_sym_2046, psum, pS⟩ := hS
  obtain ⟨q, q0, h_step_38267, aux_sym_4824, aux_sym_1981⟩ := hT
  refine ⟨fun v x => p v (fun w => ((x w).1.1, (x w).2.1)) * q v fun w => ((x w).1.2, (x w).2.2),
    fun v x => mul_nonneg (p0 ..) (q0 ..), fun v x x' h1 h2 => ?_, fun v x => ?_, fun x => ?_⟩
  · exact congrArg₂ _ (aux_sym_2046 v _ _ (by simp only [h1]) fun u hu => by simp only [h2 u hu])
      (h_step_38267 v _ _ (by simp only [h1]) fun u hu => by simp only [h2 u hu])
  · simp only [aux_eq_lem_13151 (X := fun w => (aux_sym_10136 w × h_step_8244 w) × (Wo w × h_step_9348 w)) fun w a => (a.1.1, a.2.1),
      aux_eq_lem_13151 (X := fun w => (aux_sym_10136 w × h_step_8244 w) × (Wo w × h_step_9348 w)) fun w a => (a.1.2, a.2.2)]
    simp only [Fintype.sum_prod_type, ← sum_mul_sum]
    exact (mul_le_of_le_one_left (sum_nonneg fun _ _ => q0 ..) (psum v _)).trans (aux_sym_4824 v _)
  · rw [aux_decl_757, Rat.cast_mul, abs_mul, Real.exp_add, prod_mul_distrib, mul_mul_mul_comm]
    exact mul_le_mul (pS _) (aux_sym_1981 _) (abs_nonneg _) ((abs_nonneg _).trans (pS _))

theorem aux_lem_14891 {T : (∀ v, aux_sym_10136 v × Wo v) → ℚ} {ord : V → ℕ} {h : ℝ} (hT : AuxNs3219 T ord h) (n : ℕ) :
    AuxNs3219 (aux_decl_788 n T) ord (n * h) := by
  obtain ⟨p, p0, aux_sym_2046, psum, aux_sym_5665⟩ := hT
  refine ⟨fun v x => ∏ i, p v fun w => ((x w).1 i, (x w).2 i), fun v x => prod_nonneg fun _ _ => p0 ..,
    fun v x x' h1 h2 => ?_, fun v x => ?_, fun x => ?_⟩
  · exact prod_congr rfl fun i _ => aux_sym_2046 v _ _ (congrFun h1 i) fun u hu => by simp only [h2 u hu]
  · have e (i : Fin n) := aux_eq_lem_13151 (X := fun w => (Fin n → aux_sym_10136 w) × (Fin n → Wo w)) fun w a => (a.1 i, a.2 i)
    simp only [e]
    rw [← Fintype.prod_sum fun i a => p v (Function.update (fun w => ((x w).1 i, (x w).2 i)) v (a, (x v).2 i))]
    exact prod_le_one₀ (fun i _ => sum_nonneg fun _ _ => p0 ..) fun i _ => psum v _
  · rw [aux_decl_788, Rat.cast_prod, abs_prod, Real.exp_nat_mul, prod_comm, ← Fin.prod_const, ← prod_mul_distrib]
    exact prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => aux_sym_5665 _

section aux_sym_6674
variable (T : (∀ v, aux_sym_10136 v × Wo v) → ℚ) (ord : V → ℕ)

open Classical in
private def aux_sym_127 (k : ℕ) (x : ∀ v, aux_sym_10136 v × Wo v) : ℝ := ∑ x' with ∀ u, ord u < k → x' u = x u, |(T x' : ℝ)|

private theorem aux_sym_505 (k : ℕ) (x : ∀ v, aux_sym_10136 v × Wo v) : 0 ≤ aux_sym_127 T ord k x :=
  sum_nonneg fun _ _ => abs_nonneg _

private theorem aux_sym_10235 {k k' : ℕ} {x y : ∀ v, aux_sym_10136 v × Wo v} (hk : ∀ u, ord u < k ↔ ord u < k')
    (h : ∀ u, ord u < k → x u = y u) : aux_sym_127 T ord k x = aux_sym_127 T ord k' y := by
  classical
  unfold aux_sym_127
  refine sum_congr (filter_congr fun x' _ => forall_congr' fun u => ?_) fun _ _ => rfl
  rw [← hk]
  exact forall_congr' fun hu => by rw [h u hu]

private theorem aux_le_lem_7308 (k : ℕ) (x : ∀ v, aux_sym_10136 v × Wo v) : aux_sym_127 T ord (k + 1) x ≤ aux_sym_127 T ord k x := by
  refine sum_le_sum_of_subset_of_nonneg (fun x' hx' => ?_) fun _ _ _ => abs_nonneg _
  simp only [mem_filter, mem_univ, true_and] at hx' ⊢
  exact fun u hu => hx' u (Nat.lt_succ_of_lt hu)

private theorem aux_le_lem_6245 (v : V) (x : ∀ v, aux_sym_10136 v × Wo v) :
    ∑ a : aux_sym_10136 v, aux_sym_127 T ord (ord v + 1) (Function.update x v (a, (x v).2)) ≤ aux_sym_127 T ord (ord v) x := by
  classical
  rw [aux_sym_127, ← sum_fiberwise _ fun x' : ∀ v, aux_sym_10136 v × Wo v => (x' v).1]
  refine sum_le_sum fun a _ => sum_le_sum_of_subset_of_nonneg (fun x' hx' => ?_) fun _ _ _ => abs_nonneg _
  simp only [mem_filter, mem_univ, true_and] at hx' ⊢
  refine ⟨fun u hu => ?_, by simp [hx' v (Nat.lt_succ_self _)]⟩
  rw [hx' u (Nat.lt_succ_of_lt hu), Function.update_of_ne (ne_of_apply_ne ord hu.ne)]

private theorem aux_le_lem_2145 (k : ℕ) (x : ∀ v, aux_sym_10136 v × Wo v) : |(T x : ℝ)| ≤ aux_sym_127 T ord k x :=
  single_le_sum (f := fun x' => |(T x' : ℝ)|) (fun _ _ => abs_nonneg _) (by simp)

variable {T ord}

theorem of_exp_sum_lem (h_step_26621 : Function.Injective ord) (t : V)
    (ht : ∀ v ≠ t, ord t < ord v) [Subsingleton (aux_sym_10136 t)] (hW : ∀ v ≠ t, Subsingleton (Wo v)) {h : ℝ}
    (hh : ∀ a, open Classical in ∑ x with x t = a, |(T x : ℝ)| ≤ Real.exp h) : AuxNs3219 T ord h := by
  let p : V → (∀ v, aux_sym_10136 v × Wo v) → ℝ := fun v x =>
    if v = t then 1 else aux_sym_127 T ord (ord v + 1) x / aux_sym_127 T ord (ord v) x
  have p0 (v x) : 0 ≤ p v x := by
    simp only [p]
    split_ifs
    exacts [zero_le_one, div_nonneg (aux_sym_505 ..) (aux_sym_505 ..)]
  refine ⟨p, p0, fun v x x' h1 h2 => ?_, fun v x => ?_, fun x => ?_⟩
  · by_cases aux_sym_6589 : v = t
    · simp only [p, aux_sym_6589, ite_true]
    have := hW v aux_sym_6589
    have h3 : ∀ u, ord u < ord v + 1 → x u = x' u := fun u hu => by
      rcases (Nat.le_of_lt_succ hu).eq_or_lt with e | e
      · obtain rfl := h_step_26621 e
        exact Prod.ext h1 (Subsingleton.elim ..)
      · exact h2 u e
    simp only [p, aux_sym_10235 T ord (fun _ => Iff.rfl) h2, aux_sym_10235 T ord (fun _ => Iff.rfl) h3]
  · by_cases aux_sym_6589 : v = t
    · subst aux_sym_6589
      simpa [p] using Fintype.card_le_one_iff_subsingleton.2 ‹_›
    have e (a : aux_sym_10136 v) : aux_sym_127 T ord (ord v) (Function.update x v (a, (x v).2)) = aux_sym_127 T ord (ord v) x :=
      aux_sym_10235 T ord (fun _ => Iff.rfl) fun u hu => Function.update_of_ne (ne_of_apply_ne ord hu.ne) ..
    simp only [p, aux_sym_6589, ite_false, e, ← sum_div]
    exact div_le_one_of_le₀ (aux_le_lem_6245 T ord v x) (aux_sym_505 ..)
  have aux_sym_749 : ∀ k, ord t + 1 ≤ k → aux_sym_127 T ord k x ≤ Real.exp h * ∏ v with ord v < k, p v x := fun k hk => by
    induction k, hk using Nat.le_induction with
    | base =>
      have only (v : V) : ord v < ord t + 1 ↔ v = t :=
        ⟨fun aux_sym_6589 => by_contra fun aux_sym_8036 => (ht v aux_sym_8036).not_ge (Nat.le_of_lt_succ aux_sym_6589), fun e => e ▸ Nat.lt_succ_self _⟩
      rw [prod_eq_one fun v aux_sym_6589 => ite_eq_left ((only v).1 (mem_filter.1 aux_sym_6589).2), mul_one]
      refine le_trans (le_of_eq ?_) (hh (x t))
      exact sum_congr (by ext x'; simp [only]) fun _ _ => rfl
    | succ k hk ih =>
      by_cases aux_sym_6589 : ∃ v, ord v = k
      · obtain ⟨v, rfl⟩ := aux_sym_6589
        have hvt : v ≠ t := fun e => by simp [e] at hk
        have hs : (univ.filter fun u => ord u < ord v + 1) = insert v (univ.filter fun u => ord u < ord v) := by
          ext u
          simp [le_iff_eq_or_lt, h_step_26621.eq_iff]
        rw [hs, prod_insert (by simp), mul_left_comm]
        refine le_trans ?_ (mul_le_mul_of_nonneg_left ih (p0 v x))
        simp only [p, hvt, ite_false]
        rcases (aux_sym_505 T ord (ord v) x).eq_or_lt with e | e
        · rw [← e, mul_zero]
          exact e ▸ aux_le_lem_7308 T ord (ord v) x
        · rw [div_mul_cancel₀ _ e.ne']
      · have aux_sym_1626 (u : V) : ord u < k + 1 ↔ ord u < k := by
          have := not_exists.1 aux_sym_6589 u
          omega
        simp only [aux_sym_1626]
        exact (aux_le_lem_7308 T ord k x).trans ih
  obtain ⟨k, hk⟩ := Finite.exists_le ord
  have := (aux_le_lem_2145 T ord _ x).trans (aux_sym_749 (k + 1) (Nat.succ_le_succ (hk t)))
  rwa [filter_true_of_mem fun v _ => Nat.lt_succ_of_le (hk v)] at this

end aux_sym_6674
end AuxNs3701
end aux_sym_4249.AuxNs65
