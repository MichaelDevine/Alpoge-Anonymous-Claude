module

public import Proofs.Measure.MeasureIntegrableIntegralLt7

@[expose] public section

open scoped NNReal BigOperators
noncomputable section

namespace aux_sym_4249.AuxNs1028.AuxNs4032
open aux_sym_1256 Finset

variable {n : ℕ}

theorem aux_lem_8687 (a b : Fin n → ℝ≥0) (m : ℕ) : aux_sym_5807 (fun j => a j + b j) m = aux_sym_5807 a m + aux_sym_5807 b m := by
  unfold aux_sym_5807; rw [← sum_add_distrib]; refine sum_congr rfl fun j _ => ?_; by_cases h : m ≤ (j : ℕ) <;> simp [h]

theorem aux_lem_25241 (t : ℝ≥0) (a : Fin n → ℝ≥0) (m : ℕ) : aux_sym_5807 (fun j => t * a j) m = t * aux_sym_5807 a m := by
  unfold aux_sym_5807; rw [mul_sum]; refine sum_congr rfl fun j _ => ?_; by_cases h : m ≤ (j : ℕ) <;> simp [h]

theorem sum_eq_of_finset_lem_100 {ι : Type} (S : Finset ι) (a : ι → Fin n → ℝ≥0) (m : ℕ) :
    aux_sym_5807 (fun j => ∑ i ∈ S, a i j) m = ∑ i ∈ S, aux_sym_5807 (a i) m := by
  unfold aux_sym_5807; rw [sum_comm (s := S)]; refine sum_congr rfl fun j _ => ?_; by_cases h : m ≤ (j : ℕ) <;> simp [h]

theorem aux_sym_9642 (a : Fin n → ℝ≥0) (j : Fin n) : aux_sym_5807 a j = a j + aux_sym_5807 a (j + 1) := by
  have split : ∀ i : Fin n, (if (j : ℕ) ≤ i then a i else 0) =
      (if i = j then a i else 0) + if (j : ℕ) + 1 ≤ i then a i else 0 := by
    intro i; by_cases hij : i = j
    · subst hij; simp
    · have aux_sym_6589 : (j : ℕ) + 1 ≤ i ↔ (j : ℕ) ≤ i := by have := Fin.val_ne_of_ne hij; omega
      simp [hij, aux_sym_6589]
  unfold aux_sym_5807; rw [sum_congr rfl fun i _ => split i, sum_add_distrib]; simp

theorem eq_zero_of_nnreal_lem_38 (a : Fin n → ℝ≥0) {m : ℕ} (h : n ≤ m) : aux_sym_5807 a m = 0 := by
  unfold aux_sym_5807; exact sum_eq_zero fun j _ => by have := j.2; simp only [ite_eq_right_iff]; intro; omega

def aux_sym_1611 (n m : ℕ) (j : Fin n) : ℝ≥0 := if (j : ℕ) + 1 = m then 1 else 0

theorem sum_eq_lem_908 {m : ℕ} (hm : m ≤ n) (f : ℕ → ℝ) (h0 : f 0 = 0) :
    ∑ j : Fin n, (aux_sym_1611 n m j : ℝ) * f (j + 1) = f m := by
  cases m with
  | zero => simp [aux_sym_1611, h0]
  | succ k =>
    rw [sum_eq_single_of_mem (⟨k, hm⟩ : Fin n) (mem_univ _)]
    · simp [aux_sym_1611]
    · intro j _ hj; have : (j : ℕ) ≠ k := fun e => hj (Fin.ext e); simp [aux_sym_1611, this]

theorem aux_lt_lem_866 {m : ℕ} (hm : m ≤ n) (i : ℕ) : aux_sym_5807 (aux_sym_1611 n m) i = if i < m then 1 else 0 := by
  cases m with
  | zero => simp [aux_sym_5807, aux_sym_1611]
  | succ k =>
    rw [aux_sym_5807, sum_eq_single_of_mem (⟨k, hm⟩ : Fin n) (mem_univ _)]
    · simp [aux_sym_1611]
    · intro j _ hj; have : (j : ℕ) ≠ k := fun e => hj (Fin.ext e); simp [aux_sym_1611, this]

theorem aux_lem_32523 {a a' : Fin n → ℝ≥0} (h : aux_sym_437 a a') : ∃ b c : Fin n → ℝ≥0, (∀ j, c j ≤ 1) ∧
    (∀ i, a i = b i + ∑ j, c j * aux_sym_1611 n (j + 1) i) ∧ ∀ i, a' i = b i + ∑ j, c j * aux_sym_1611 n j i := by
  have hi : ∀ i : Fin n, ∑ j : Fin n, (aux_sym_5807 a j - aux_sym_5807 a' j) * aux_sym_1611 n (j + 1) i = aux_sym_5807 a i - aux_sym_5807 a' i := by
    intro i; rw [sum_eq_single_of_mem i (mem_univ _)]
    · simp [aux_sym_1611]
    · intro j _ hj; have : (i : ℕ) ≠ j := fun e => hj (Fin.ext e.symm); simp [aux_sym_1611, this]
  have hi' : ∀ i : Fin n, ∑ j : Fin n, (aux_sym_5807 a j - aux_sym_5807 a' j) * aux_sym_1611 n j i = aux_sym_5807 a (i + 1) - aux_sym_5807 a' (i + 1) := by
    intro i; by_cases hn : (i : ℕ) + 1 < n
    · rw [sum_eq_single_of_mem (⟨i + 1, hn⟩ : Fin n) (mem_univ _)]
      · simp [aux_sym_1611]
      · intro j _ hj; have : (i : ℕ) + 1 ≠ j := fun e => hj (Fin.ext e.symm); simp [aux_sym_1611, this]
    · rw [eq_zero_of_nnreal_lem_38 a (by omega), eq_zero_of_nnreal_lem_38 a' (by omega), tsub_self]
      exact sum_eq_zero fun j _ => by have := j.2; simp [aux_sym_1611, show (i : ℕ) + 1 ≠ j by omega]
  refine ⟨fun j => aux_sym_5807 a' j - aux_sym_5807 a (j + 1), fun j => aux_sym_5807 a j - aux_sym_5807 a' j,
    fun j => tsub_le_iff_left.2 (h j).2.1, fun i => ?_, fun i => ?_⟩
  · rw [hi, add_comm (aux_sym_5807 a' (i : ℕ) - aux_sym_5807 a ((i : ℕ) + 1)), tsub_add_tsub_cancel (h i).1 (h i).2.2, aux_sym_9642 a i, add_tsub_cancel_right]
  · rw [hi', tsub_add_tsub_cancel (h i).2.2 (h (i + 1)).1, aux_sym_9642 a' i, add_tsub_cancel_right]

theorem sum_eq_of_nnreal_lem_11 {a a' b c : Fin n → ℝ≥0} (h : ∀ i, a i = b i + ∑ j, c j * aux_sym_1611 n (j + 1) i)
    (h' : ∀ i, a' i = b i + ∑ j, c j * aux_sym_1611 n j i) (κ : ℝ) : aux_sym_127 n κ a - aux_sym_127 n κ a' = (∑ j, c j : ℝ) * κ := by
  have row : ∀ j : Fin n, ∑ i : Fin n, ((aux_sym_1611 n (j + 1) i : ℝ) - aux_sym_1611 n j i) * ((i : ℕ) + 1) = 1 := fun j => by
    have up := sum_eq_lem_908 (m := j + 1) j.2 (fun k => (k : ℝ)) (by simp)
    have down := sum_eq_lem_908 (m := j) j.2.le (fun k => (k : ℝ)) (by simp)
    push_cast at up down; simp only [sub_mul, sum_sub_distrib, up, down]; ring
  have diff : ∀ i, (a i : ℝ) - a' i = ∑ j, (c j : ℝ) * ((aux_sym_1611 n (j + 1) i : ℝ) - aux_sym_1611 n j i) := fun i => by
    rw [h i, h' i]; push_cast; simp only [mul_sub, sum_sub_distrib]; ring
  calc aux_sym_127 n κ a - aux_sym_127 n κ a' = ∑ i : Fin n, ((a i : ℝ) - a' i) * ((i : ℕ) + 1) * κ := by
        rw [aux_sym_127, aux_sym_127, ← sum_sub_distrib]; exact sum_congr rfl fun i _ => by ring
    _ = ∑ j, (c j : ℝ) * (∑ i : Fin n, ((aux_sym_1611 n (j + 1) i : ℝ) - aux_sym_1611 n j i) * ((i : ℕ) + 1)) * κ := by
        simp only [diff, sum_mul, mul_sum]; rw [sum_comm]
        exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by ring
    _ = (∑ j, c j : ℝ) * κ := by simp only [row, mul_one, ← sum_mul]

variable {σ : Type} [DecidableEq σ] {Λ : Finset ℝ} {α γ : σ}

open Classical in
def gen (δ : σ) (l : Λ) (m : ℕ) (q : σ × Λ × Fin n) : ℝ≥0 := if q.1 = δ ∧ q.2.1 = l then aux_sym_1611 n m q.2.2 else 0
def aux_decl_26 (α γ : σ) (l : Λ) (j : Fin n) : σ × Λ × Fin n → ℝ≥0 := gen α l (j + 1) + gen γ l j

theorem aux_eq_lem_10704 (l : Λ) (j : Fin n) : (fun q => aux_decl_26 α γ l j (Equiv.swap α γ q.1, q.2)) = aux_decl_26 γ α l j := by
  funext ⟨δ, q⟩
  simp only [aux_decl_26, gen, Pi.add_apply, Equiv.swap_apply_eq_iff, Equiv.swap_apply_left, Equiv.swap_apply_right]

theorem aux_eq_lem_16412 (aux_sym_8036 : α ≠ γ) (l l' : Λ) (j i : Fin n) :
    aux_decl_26 α γ l j (α, l', i) = if l' = l then aux_sym_1611 n (j + 1) i else 0 := by
  simp [aux_decl_26, gen, aux_sym_8036]

theorem aux_eq_lem_7717 (aux_sym_8036 : α ≠ γ) (l l' : Λ) (j i : Fin n) :
    aux_decl_26 α γ l j (γ, l', i) = if l' = l then aux_sym_1611 n j i else 0 := by
  simp [aux_decl_26, gen, aux_sym_8036.symm]

theorem aux_eq_zero_lem_1904 {δ : σ} (h : δ ≠ α) (h' : δ ≠ γ) (l l' : Λ) (j i : Fin n) : aux_decl_26 α γ l j (δ, l', i) = 0 := by
  simp [aux_decl_26, gen, h, h']

def aux_sym_10411 (α γ : σ) (w : σ × Λ × Fin n → ℝ≥0) (l : Λ) (m : ℕ) : ℝ :=
  (aux_sym_5807 (fun j => w (α, l, j)) m : ℝ) - aux_sym_5807 (fun j => w (γ, l, j)) m

omit [DecidableEq σ] in
theorem aux_eq_lem_9647 (w w' : σ × Λ × Fin n → ℝ≥0) (l : Λ) (m : ℕ) :
    aux_sym_10411 α γ (w + w') l m = aux_sym_10411 α γ w l m + aux_sym_10411 α γ w' l m := by
  unfold aux_sym_10411; simp only [Pi.add_apply, aux_lem_8687, NNReal.coe_add]; ring

omit [DecidableEq σ] in
theorem eq_of_nnreal_lem_432 (t : ℝ≥0) (w : σ × Λ × Fin n → ℝ≥0) (l : Λ) (m : ℕ) :
    aux_sym_10411 α γ (t • w) l m = t * aux_sym_10411 α γ w l m := by
  unfold aux_sym_10411; simp only [Pi.smul_apply, smul_eq_mul, aux_lem_25241, NNReal.coe_mul]; ring

omit [DecidableEq σ] in
theorem sum_eq_of_nnreal_finset_lem_2 {ι : Type} (S : Finset ι) (w : ι → σ × Λ × Fin n → ℝ≥0) (l : Λ) (m : ℕ) :
    aux_sym_10411 α γ (∑ i ∈ S, w i) l m = ∑ i ∈ S, aux_sym_10411 α γ (w i) l m := by
  unfold aux_sym_10411; simp only [Finset.sum_apply, sum_eq_of_finset_lem_100, NNReal.coe_sum, sum_sub_distrib]

omit [DecidableEq σ] in
theorem iff_of_nnreal_lem_2 {w : σ × Λ × Fin n → ℝ≥0} {l : Λ} {m : ℕ} :
    0 ≤ aux_sym_10411 α γ w l m ↔ aux_sym_5807 (fun j => w (γ, l, j)) m ≤ aux_sym_5807 (fun j => w (α, l, j)) m := by
  rw [aux_sym_10411, sub_nonneg, NNReal.coe_le_coe]

theorem aux_eq_lem_1832 (aux_sym_8036 : α ≠ γ) (l l' : Λ) (j : Fin n) (m : ℕ) :
    aux_sym_10411 α γ (aux_decl_26 α γ l j) l' m = if l' = l ∧ m = j then 1 else 0 := by
  by_cases hl : l' = l
  · subst hl; simp only [aux_sym_10411, aux_eq_lem_16412 aux_sym_8036, aux_eq_lem_7717 aux_sym_8036, ite_true, true_and]
    rw [aux_lt_lem_866 (m := j + 1) j.2, aux_lt_lem_866 j.2.le]; rcases lt_trichotomy m j with h | h | h
    · simp [h, show m < (j : ℕ) + 1 by omega, show m ≠ (j : ℕ) by omega]
    · simp [h]
    · simp [show ¬ m < (j : ℕ) + 1 by omega, show ¬ m < (j : ℕ) by omega, show m ≠ (j : ℕ) by omega]
  · simp [aux_sym_10411, aux_eq_lem_16412 aux_sym_8036, aux_eq_lem_7717 aux_sym_8036, hl, aux_sym_5807]

variable [Fintype σ] {η : ℝ}

def aux_sym_198 (η : ℝ) (w w' : σ × Λ × Fin n → ℝ≥0) : ℝ :=
  ∑ α, ∑ l, ∑ j, ∑ j', (w (α, l, j) * w' (α, l, j') : ℝ) * (min (j : ℕ) j' + 1) * aux_sym_197 η

omit [DecidableEq σ] in
theorem eq_of_nnreal_lem_235 (w w' u : σ × Λ × Fin n → ℝ≥0) : aux_sym_198 η (w + w') u = aux_sym_198 η w u + aux_sym_198 η w' u := by
  unfold aux_sym_198; simp only [Pi.add_apply, NNReal.coe_add, add_mul, sum_add_distrib]

omit [DecidableEq σ] in
theorem eq_of_nnreal_lem_440 (t : ℝ≥0) (w u : σ × Λ × Fin n → ℝ≥0) : aux_sym_198 η (t • w) u = t * aux_sym_198 η w u := by
  unfold aux_sym_198; simp only [mul_sum]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]; ring

omit [DecidableEq σ] in
theorem eq_of_nnreal_lem_267 (w u : σ × Λ × Fin n → ℝ≥0) : aux_sym_198 η w u = aux_sym_198 η u w := by
  unfold aux_sym_198; refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_; rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun j' _ => ?_; rw [min_comm]; ring

omit [DecidableEq σ] in
theorem sum_eq_of_nnreal_finset_lem_18 {ι : Type} (S : Finset ι) (w : ι → σ × Λ × Fin n → ℝ≥0) (u : σ × Λ × Fin n → ℝ≥0) :
    aux_sym_198 η (∑ i ∈ S, w i) u = ∑ i ∈ S, aux_sym_198 η (w i) u := by
  induction S using Finset.cons_induction with
  | empty => simp [aux_sym_198]
  | cons i S hi ih => rw [sum_cons, sum_cons, eq_of_nnreal_lem_235, ih]

theorem aux_sym_4163 (δ : σ) (l : Λ) {m : ℕ} (hm : m ≤ n) (u : σ × Λ × Fin n → ℝ≥0) :
    aux_sym_198 η (gen δ l m) u = ∑ j : Fin n, (u (δ, l, j) : ℝ) * (min m (j + 1) : ℕ) * aux_sym_197 η := by
  unfold aux_sym_198; rw [Fintype.sum_eq_single δ fun β hβ => by simp [gen, hβ],
    Fintype.sum_eq_single l fun l' hl => by simp [gen, hl], sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [← sum_eq_lem_908 hm (fun k => (u (δ, l, j) : ℝ) * (min k (j + 1) : ℕ) * aux_sym_197 η) (by simp)]
  refine sum_congr rfl fun i _ => ?_; simp only [gen, and_self, ite_true, Nat.succ_min_succ]; push_cast; ring

theorem eq_of_nnreal_lem_49 (l : Λ) (j : Fin n) (u : σ × Λ × Fin n → ℝ≥0) :
    aux_sym_198 η (aux_decl_26 γ α l j) u = aux_sym_198 η (aux_decl_26 α γ l j) u - aux_sym_10411 α γ u l j * aux_sym_197 η := by
  have step : ∀ δ, aux_sym_198 η (gen δ l (j + 1)) u = aux_sym_198 η (gen δ l j) u + aux_sym_5807 (fun i => u (δ, l, i)) j * aux_sym_197 η := by
    intro δ; rw [aux_sym_4163 δ l (m := j + 1) j.2, aux_sym_4163 δ l j.2.le, aux_sym_5807, NNReal.coe_sum, sum_mul, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_; by_cases h : (j : ℕ) ≤ i
    · simp only [h, ↓reduceIte]; rw [min_eq_left (by omega), min_eq_left (by omega)]
      push_cast; ring
    · simp only [h, ↓reduceIte]; rw [min_eq_right (by omega), min_eq_right (by omega)]
      simp
  rw [aux_decl_26, aux_decl_26, eq_of_nnreal_lem_235, eq_of_nnreal_lem_235, step, step, aux_sym_10411]; ring

theorem aux_eq_lem_1900 (aux_sym_8036 : α ≠ γ) (l : Λ) (j : Fin n) :
    aux_sym_198 η (aux_decl_26 α γ l j) (aux_decl_26 α γ l j) = (2 * j + 1) * aux_sym_197 η := by
  have up := sum_eq_lem_908 (m := j + 1) j.2 (fun k => (min ((j : ℕ) + 1) k : ℕ) * aux_sym_197 η) (by simp)
  have down := sum_eq_lem_908 (m := j) j.2.le (fun k => (min (j : ℕ) k : ℕ) * aux_sym_197 η) (by simp)
  nth_rw 1 [aux_decl_26]; rw [eq_of_nnreal_lem_235, aux_sym_4163 α l (m := j + 1) j.2, aux_sym_4163 γ l j.2.le]
  simp only [aux_eq_lem_16412 aux_sym_8036, aux_eq_lem_7717 aux_sym_8036, ite_true, mul_assoc, up, down, min_self]; push_cast; ring

omit [DecidableEq σ] in
theorem aux_lem_621 (h0 : 0 ≤ aux_sym_197 η) (h1 : aux_sym_197 η ≤ 1) (w : σ × Λ × Fin n → ℝ≥0) :
    aux_sym_198 η w w ≤ (n * ∑ q, (w q : ℝ)) ^ 2 := by
  have aux_sym_545 : ∑ q, (w q : ℝ) = ∑ α, ∑ l : Λ, ∑ j : Fin n, (w (α, l, j) : ℝ) := by simp only [Fintype.sum_prod_type]
  have part : ∀ α (l : Λ), ∑ j : Fin n, (w (α, l, j) : ℝ) ≤ ∑ q, (w q : ℝ) := fun α l => by
    rw [aux_sym_545]; refine le_trans ?_ (single_le_sum (f := fun β => ∑ l' : Λ, ∑ j : Fin n, (w (β, l', j) : ℝ))
      (fun _ _ => by positivity) (mem_univ α))
    exact single_le_sum (f := fun l' : Λ => ∑ j : Fin n, (w (α, l', j) : ℝ)) (fun _ _ => by positivity) (mem_univ l)
  have term : ∀ α l (j j' : Fin n), (w (α, l, j) * w (α, l, j') : ℝ) * (min (j : ℕ) j' + 1) * aux_sym_197 η ≤
      w (α, l, j) * (n * w (α, l, j')) := fun α l j j' => by
    have aux_sym_2099 : ((min (j : ℕ) j' : ℕ) : ℝ) + 1 ≤ n := by
      have : min (j : ℕ) j' + 1 ≤ n := by have := j.2; omega
      exact_mod_cast this
    calc (w (α, l, j) * w (α, l, j') : ℝ) * (min (j : ℕ) j' + 1) * aux_sym_197 η ≤ (w (α, l, j) * w (α, l, j') : ℝ) * n * 1 := by
          gcongr
      _ = _ := by ring
  calc aux_sym_198 η w w ≤ ∑ α, ∑ l : Λ, ∑ j : Fin n, (w (α, l, j) : ℝ) * (n * ∑ j' : Fin n, (w (α, l, j') : ℝ)) := by
        unfold aux_sym_198; refine sum_le_sum fun α _ => sum_le_sum fun l _ => sum_le_sum fun j _ => ?_
        rw [mul_sum, mul_sum]; exact sum_le_sum fun j' _ => term α l j j'
    _ ≤ ∑ α, ∑ l : Λ, ∑ j : Fin n, (w (α, l, j) : ℝ) * (n * (n * ∑ q, (w q : ℝ))) := by
        refine sum_le_sum fun α _ => sum_le_sum fun l _ => sum_le_sum fun j _ => ?_
        have hn : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_of_lt j.2
        have hS : (0 : ℝ) ≤ ∑ q, (w q : ℝ) := by positivity
        gcongr; exact (part α l).trans (le_mul_of_one_le_left hS hn)
    _ = (n * ∑ q, (w q : ℝ)) ^ 2 := by
        simp only [← sum_mul, ← aux_sym_545]; ring

theorem sum_le_lem_114 (l : Λ) (j : Fin n) : ∑ q, (aux_decl_26 α γ l j q : ℝ) ≤ 2 := by
  have one : ∀ (δ : σ) (m : ℕ), m ≤ n → ∑ q : σ × Λ × Fin n, (gen δ l m q : ℝ) ≤ 1 := by
    intro δ m hm; have key := sum_eq_lem_908 hm (fun k => if k = 0 then (0 : ℝ) else 1) (by simp)
    simp only [Nat.add_one_ne_zero, ite_false, mul_one] at key
    rw [Fintype.sum_prod_type, Fintype.sum_eq_single δ fun β h => by simp [gen, h], Fintype.sum_prod_type,
      Fintype.sum_eq_single l fun l' h => by simp [gen, h]]
    simp only [gen, and_self, ite_true]; rw [key]; split_ifs <;> norm_num
  simp only [aux_decl_26, Pi.add_apply, NNReal.coe_add, sum_add_distrib]; linarith [one α (j + 1) j.2, one γ j j.2.le]

omit [Fintype σ] in
theorem nnreal_finset_le_lem_8 (aux_sym_8036 : α ≠ γ) {a : σ × Fin n → ℝ≥0}
    (ha : aux_sym_437 (fun j => a (α, j)) fun j => a (γ, j)) : ∃ (b : σ × Fin n → ℝ≥0) (c : Fin n → ℝ≥0),
    (∀ j, c j ≤ 1) ∧ (∀ j, b (α, j) = b (γ, j)) ∧
    (∀ κ, aux_sym_127 n κ (fun j => a (α, j)) - aux_sym_127 n κ (fun j => a (γ, j)) = (∑ j, c j : ℝ) * κ) ∧
    ∀ (η : ℝ) (Λ : Finset ℝ), aux_sym_10485 η Λ a =
      aux_sym_10485 η Λ b + ∑ x : Λ × Fin n, c x.2 • (lo η x.1).toNNReal • aux_decl_26 α γ x.1 x.2 := by
  obtain ⟨b, c, hc, hb, hb'⟩ := aux_lem_32523 ha
  refine ⟨fun q => if q.1 = α ∨ q.1 = γ then b q.2 else a q, c, hc, fun j => by simp, sum_eq_of_nnreal_lem_11 hb hb',
    fun η Λ => ?_⟩
  have aux_sym_6851 : ∀ (l : Λ) (d : Fin n → ℝ≥0), ∑ l' : Λ, ∑ j, c j * ((lo η l').toNNReal * if l = l' then d j else 0) =
      (∑ j, c j * d j) * (lo η l).toNNReal := fun l d => by
    rw [Fintype.sum_eq_single l fun l' h => by simp [Ne.symm h], sum_mul]
    exact sum_congr rfl fun j _ => by simp only [ite_true]; ring
  funext ⟨δ, l, i⟩
  simp only [aux_sym_10485, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fintype.sum_prod_type]
  by_cases hα : δ = α
  · subst hα
    simp only [aux_eq_lem_16412 aux_sym_8036, aux_sym_6851, true_or, ite_true, hb, add_mul]
  by_cases hγ : δ = γ
  · subst hγ
    simp only [aux_eq_lem_7717 aux_sym_8036, aux_sym_6851, or_true, ite_true, hb', add_mul]
  simp [aux_eq_zero_lem_1904 hα hγ, hα, hγ]

end aux_sym_4249.AuxNs1028.AuxNs4032
