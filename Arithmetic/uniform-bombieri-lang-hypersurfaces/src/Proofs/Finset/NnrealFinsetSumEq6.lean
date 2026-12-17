module

public import Proofs.Measure.MeasureIntegrableIntegralLt3

@[expose] public section

open scoped NNReal BigOperators
noncomputable section

namespace aux_sym_4249.AuxNs1028.AuxNs4032
open aux_sym_1256 Finset

variable {n : ℕ}

theorem aux_lem_8687 (a b : Fin n → ℝ≥0) (m : ℕ) : aux_sym_5807 (fun j => a j + b j) m = aux_sym_5807 a m + aux_sym_5807 b m := by
  simp only [aux_sym_5807, ← sum_add_distrib]
  exact sum_congr rfl fun j _ => by split_ifs <;> simp

theorem aux_lem_25241 (t : ℝ≥0) (a : Fin n → ℝ≥0) (m : ℕ) : aux_sym_5807 (fun j => t * a j) m = t * aux_sym_5807 a m := by
  simp only [aux_sym_5807, mul_sum, mul_ite, mul_zero]

theorem sum_eq_of_finset_lem_100 {ι : Type} (S : Finset ι) (a : ι → Fin n → ℝ≥0) (m : ℕ) :
    aux_sym_5807 (fun j => ∑ i ∈ S, a i j) m = ∑ i ∈ S, aux_sym_5807 (a i) m := by
  simp only [aux_sym_5807]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => by split_ifs <;> simp

theorem aux_sym_9642 (a : Fin n → ℝ≥0) (j : Fin n) : aux_sym_5807 a j = a j + aux_sym_5807 a (j + 1) := by
  have single : a j = ∑ i : Fin n, if i = j then a i else 0 := by simp
  rw [single, aux_sym_5807, aux_sym_5807, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [Fin.ext_iff]
  split_ifs <;> first | omega | simp

theorem eq_zero_of_nnreal_lem_38 (a : Fin n → ℝ≥0) {m : ℕ} (h : n ≤ m) : aux_sym_5807 a m = 0 :=
  sum_eq_zero fun j _ => ite_eq_right (by omega)

def aux_sym_1611 (n m : ℕ) (j : Fin n) : ℝ≥0 := if (j : ℕ) + 1 = m then 1 else 0

theorem sum_eq_lem_908 {m : ℕ} (hm : m ≤ n) (f : ℕ → ℝ) (h0 : f 0 = 0) :
    ∑ j : Fin n, (aux_sym_1611 n m j : ℝ) * f (j + 1) = f m := by
  rcases m with _ | m
  · simp [aux_sym_1611, h0]
  · rw [Fintype.sum_eq_single (⟨m, hm⟩ : Fin n)]
    · simp [aux_sym_1611]
    · intro j hj
      simp [aux_sym_1611, Fin.val_ne_of_ne hj]

theorem aux_lt_lem_866 {m : ℕ} (hm : m ≤ n) (i : ℕ) : aux_sym_5807 (aux_sym_1611 n m) i = if i < m then 1 else 0 := by
  have := sum_eq_lem_908 hm (fun k => if i < k then 1 else 0) (by simp)
  apply NNReal.coe_injective
  rw [aux_sym_5807, NNReal.coe_sum, apply_ite NNReal.toReal, NNReal.coe_one, NNReal.coe_zero, ← this]
  refine sum_congr rfl fun j _ => ?_
  simp only [Nat.lt_succ_iff]
  split_ifs <;> simp

theorem aux_lem_32523 {a a' : Fin n → ℝ≥0} (h : aux_sym_437 a a') : ∃ b c : Fin n → ℝ≥0, (∀ j, c j ≤ 1) ∧
    (∀ i, a i = b i + ∑ j, c j * aux_sym_1611 n (j + 1) i) ∧ ∀ i, a' i = b i + ∑ j, c j * aux_sym_1611 n j i := by
  have hc : ∀ m, aux_sym_5807 a m = aux_sym_5807 a' m + (aux_sym_5807 a m - aux_sym_5807 a' m) := fun m => (add_tsub_cancel_of_le (h m).1).symm
  have hb : ∀ m, aux_sym_5807 a' m = aux_sym_5807 a (m + 1) + (aux_sym_5807 a' m - aux_sym_5807 a (m + 1)) := fun m =>
    (add_tsub_cancel_of_le (h m).2.2).symm
  refine ⟨fun j => aux_sym_5807 a' j - aux_sym_5807 a (j + 1), fun j => aux_sym_5807 a j - aux_sym_5807 a' j, fun j => tsub_le_iff_left.2 (h j).2.1,
    fun i => ?_, fun i => ?_⟩
  · have single : ∑ j : Fin n, (aux_sym_5807 a j - aux_sym_5807 a' j) * aux_sym_1611 n (j + 1) i = aux_sym_5807 a i - aux_sym_5807 a' i := by
      rw [Fintype.sum_eq_single i]
      · simp [aux_sym_1611]
      · intro j hj
        simp [aux_sym_1611, Fin.val_ne_of_ne hj.symm]
    rw [single]
    refine add_right_cancel (b := aux_sym_5807 a (i + 1)) ?_
    rw [← aux_sym_9642, add_right_comm, add_comm _ (aux_sym_5807 a (i + 1)), ← hb, ← hc]
  · have single : ∑ j : Fin n, (aux_sym_5807 a j - aux_sym_5807 a' j) * aux_sym_1611 n j i = aux_sym_5807 a (i + 1) - aux_sym_5807 a' (i + 1) := by
      rcases lt_or_ge ((i : ℕ) + 1) n with hi | hi
      · rw [Fintype.sum_eq_single (⟨i + 1, hi⟩ : Fin n)]
        · simp [aux_sym_1611]
        · intro j hj
          simp [aux_sym_1611, Fin.val_ne_of_ne hj.symm]
      · rw [eq_zero_of_nnreal_lem_38 a hi, zero_tsub]
        exact sum_eq_zero fun j _ => by rw [aux_sym_1611, ite_eq_right (by omega), mul_zero]
    rw [single]
    refine add_right_cancel (b := aux_sym_5807 a' (i + 1)) ?_
    rw [← aux_sym_9642, add_assoc, add_comm _ (aux_sym_5807 a' (i + 1)), ← hc, add_comm, ← hb]

theorem sum_eq_of_nnreal_lem_11 {a a' b c : Fin n → ℝ≥0} (h : ∀ i, a i = b i + ∑ j, c j * aux_sym_1611 n (j + 1) i)
    (h' : ∀ i, a' i = b i + ∑ j, c j * aux_sym_1611 n j i) (κ : ℝ) : aux_sym_127 n κ a - aux_sym_127 n κ a' = (∑ j, c j : ℝ) * κ := by
  have up : ∀ j : Fin n, ∑ i : Fin n, (aux_sym_1611 n (j + 1) i : ℝ) * ((i : ℕ) + 1) = (j : ℕ) + 1 := fun j => by
    simpa using sum_eq_lem_908 (m := j + 1) j.2 (fun k => (k : ℝ)) (by simp)
  have down : ∀ j : Fin n, ∑ i : Fin n, (aux_sym_1611 n j i : ℝ) * ((i : ℕ) + 1) = (j : ℕ) := fun j => by
    simpa using sum_eq_lem_908 (m := j) j.2.le (fun k => (k : ℝ)) (by simp)
  have split : ∀ d : Fin n → Fin n → ℝ≥0, ∑ i : Fin n, ((b i + ∑ j, c j * d j i : ℝ≥0) : ℝ) * ((i : ℕ) + 1) =
      ∑ i : Fin n, (b i : ℝ) * ((i : ℕ) + 1) + ∑ j, (c j : ℝ) * ∑ i : Fin n, (d j i : ℝ) * ((i : ℕ) + 1) := by
    intro d
    push_cast
    simp only [add_mul (b _ : ℝ), sum_add_distrib, sum_mul, mul_sum, mul_assoc]
    rw [sum_comm]
  simp only [aux_sym_127, ← sum_mul, h, h', split, up, down]
  simp only [mul_add, sum_add_distrib, mul_one]
  ring

variable {σ : Type} [DecidableEq σ] {Λ : Finset ℝ} {α γ : σ}

open Classical in
def gen (δ : σ) (l : Λ) (m : ℕ) (q : σ × Λ × Fin n) : ℝ≥0 := if q.1 = δ ∧ q.2.1 = l then aux_sym_1611 n m q.2.2 else 0
def aux_decl_26 (α γ : σ) (l : Λ) (j : Fin n) : σ × Λ × Fin n → ℝ≥0 := gen α l (j + 1) + gen γ l j

theorem aux_eq_lem_10704 (l : Λ) (j : Fin n) : (fun q => aux_decl_26 α γ l j (Equiv.swap α γ q.1, q.2)) = aux_decl_26 γ α l j := by
  funext q
  simp only [aux_decl_26, gen, Pi.add_apply, Equiv.swap_apply_eq_iff, Equiv.swap_apply_left, Equiv.swap_apply_right]

theorem aux_eq_lem_16412 (aux_sym_8036 : α ≠ γ) (l l' : Λ) (j i : Fin n) :
    aux_decl_26 α γ l j (α, l', i) = if l' = l then aux_sym_1611 n (j + 1) i else 0 := by simp [aux_decl_26, gen, aux_sym_8036]

theorem aux_eq_lem_7717 (aux_sym_8036 : α ≠ γ) (l l' : Λ) (j i : Fin n) :
    aux_decl_26 α γ l j (γ, l', i) = if l' = l then aux_sym_1611 n j i else 0 := by simp [aux_decl_26, gen, aux_sym_8036.symm]

theorem aux_eq_zero_lem_1904 {δ : σ} (h : δ ≠ α) (h' : δ ≠ γ) (l l' : Λ) (j i : Fin n) : aux_decl_26 α γ l j (δ, l', i) = 0 := by
  simp [aux_decl_26, gen, h, h']

def aux_sym_10411 (α γ : σ) (w : σ × Λ × Fin n → ℝ≥0) (l : Λ) (m : ℕ) : ℝ :=
  (aux_sym_5807 (fun j => w (α, l, j)) m : ℝ) - aux_sym_5807 (fun j => w (γ, l, j)) m

omit [DecidableEq σ] in
theorem aux_eq_lem_9647 (w w' : σ × Λ × Fin n → ℝ≥0) (l : Λ) (m : ℕ) :
    aux_sym_10411 α γ (w + w') l m = aux_sym_10411 α γ w l m + aux_sym_10411 α γ w' l m := by
  simp only [aux_sym_10411, Pi.add_apply, aux_lem_8687, NNReal.coe_add]
  ring

omit [DecidableEq σ] in
theorem eq_of_nnreal_lem_432 (t : ℝ≥0) (w : σ × Λ × Fin n → ℝ≥0) (l : Λ) (m : ℕ) :
    aux_sym_10411 α γ (t • w) l m = t * aux_sym_10411 α γ w l m := by
  simp only [aux_sym_10411, Pi.smul_apply, smul_eq_mul, aux_lem_25241, NNReal.coe_mul, mul_sub]

omit [DecidableEq σ] in
theorem sum_eq_of_nnreal_finset_lem_2 {ι : Type} (S : Finset ι) (w : ι → σ × Λ × Fin n → ℝ≥0) (l : Λ) (m : ℕ) :
    aux_sym_10411 α γ (∑ i ∈ S, w i) l m = ∑ i ∈ S, aux_sym_10411 α γ (w i) l m := by
  simp only [aux_sym_10411, Finset.sum_apply, sum_eq_of_finset_lem_100, NNReal.coe_sum, sum_sub_distrib]

omit [DecidableEq σ] in
theorem iff_of_nnreal_lem_2 {w : σ × Λ × Fin n → ℝ≥0} {l : Λ} {m : ℕ} :
    0 ≤ aux_sym_10411 α γ w l m ↔ aux_sym_5807 (fun j => w (γ, l, j)) m ≤ aux_sym_5807 (fun j => w (α, l, j)) m := by
  rw [aux_sym_10411, sub_nonneg, NNReal.coe_le_coe]

theorem aux_eq_lem_1832 (aux_sym_8036 : α ≠ γ) (l l' : Λ) (j : Fin n) (m : ℕ) :
    aux_sym_10411 α γ (aux_decl_26 α γ l j) l' m = if l' = l ∧ m = j then 1 else 0 := by
  simp only [aux_sym_10411, aux_eq_lem_16412 aux_sym_8036, aux_eq_lem_7717 aux_sym_8036]
  rcases eq_or_ne l' l with rfl | hl
  · simp only [ite_true, true_and]
    rw [aux_lt_lem_866 (m := j + 1) j.2, aux_lt_lem_866 j.2.le]
    split_ifs <;> first | omega | simp
  · simp [hl, aux_sym_5807]

variable [Fintype σ] {η : ℝ}

def aux_sym_198 (η : ℝ) (w w' : σ × Λ × Fin n → ℝ≥0) : ℝ :=
  ∑ α, ∑ l, ∑ j, ∑ j', (w (α, l, j) * w' (α, l, j') : ℝ) * (min (j : ℕ) j' + 1) * aux_sym_197 η

omit [DecidableEq σ] in
theorem eq_of_nnreal_lem_235 (w w' u : σ × Λ × Fin n → ℝ≥0) : aux_sym_198 η (w + w') u = aux_sym_198 η w u + aux_sym_198 η w' u := by
  simp only [aux_sym_198, Pi.add_apply, NNReal.coe_add, add_mul _ _ (u _ : ℝ), add_mul (_ * (u _ : ℝ)),
    add_mul (_ * (u _ : ℝ) * _), sum_add_distrib]

omit [DecidableEq σ] in
theorem eq_of_nnreal_lem_440 (t : ℝ≥0) (w u : σ × Λ × Fin n → ℝ≥0) : aux_sym_198 η (t • w) u = t * aux_sym_198 η w u := by
  simp only [aux_sym_198, Pi.smul_apply, smul_eq_mul, NNReal.coe_mul, mul_sum, mul_assoc]

omit [DecidableEq σ] in
theorem eq_of_nnreal_lem_267 (w u : σ × Λ × Fin n → ℝ≥0) : aux_sym_198 η w u = aux_sym_198 η u w := by
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_comm.trans ?_
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by rw [min_comm, mul_comm (w _ : ℝ)]

omit [DecidableEq σ] in
theorem sum_eq_of_nnreal_finset_lem_18 {ι : Type} (S : Finset ι) (w : ι → σ × Λ × Fin n → ℝ≥0) (u : σ × Λ × Fin n → ℝ≥0) :
    aux_sym_198 η (∑ i ∈ S, w i) u = ∑ i ∈ S, aux_sym_198 η (w i) u := by
  induction S using Finset.cons_induction with
  | empty => simp [aux_sym_198]
  | cons i S hi ih => rw [sum_cons, sum_cons, eq_of_nnreal_lem_235, ih]

theorem aux_sym_4163 (δ : σ) (l : Λ) {m : ℕ} (hm : m ≤ n) (u : σ × Λ × Fin n → ℝ≥0) :
    aux_sym_198 η (gen δ l m) u = ∑ j : Fin n, (u (δ, l, j) : ℝ) * (min m (j + 1) : ℕ) * aux_sym_197 η := by
  rw [aux_sym_198, Fintype.sum_eq_single δ fun _ h => by simp [gen, h], Fintype.sum_eq_single l fun _ h => by simp [gen, h],
    sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [← sum_eq_lem_908 hm (fun k => (u (δ, l, j) : ℝ) * (min k (j + 1) : ℕ) * aux_sym_197 η) (by simp)]
  refine sum_congr rfl fun i _ => ?_
  simp only [gen, and_self, ite_true, Nat.succ_min_succ]
  push_cast
  ring

theorem eq_of_nnreal_lem_49 (l : Λ) (j : Fin n) (u : σ × Λ × Fin n → ℝ≥0) :
    aux_sym_198 η (aux_decl_26 γ α l j) u = aux_sym_198 η (aux_decl_26 α γ l j) u - aux_sym_10411 α γ u l j * aux_sym_197 η := by
  have step : ∀ δ, aux_sym_198 η (gen δ l (j + 1)) u = aux_sym_198 η (gen δ l j) u + aux_sym_5807 (fun i => u (δ, l, i)) j * aux_sym_197 η := by
    intro δ
    rw [aux_sym_4163 δ l (m := j + 1) j.2, aux_sym_4163 δ l j.2.le, aux_sym_5807, NNReal.coe_sum, sum_mul, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    split_ifs with h
    · rw [min_eq_left (by omega), min_eq_left (by omega)]
      push_cast
      ring
    · rw [min_eq_right (by omega), min_eq_right (by omega)]
      simp
  rw [aux_decl_26, aux_decl_26, eq_of_nnreal_lem_235, eq_of_nnreal_lem_235, step, step, aux_sym_10411]
  ring

theorem aux_eq_lem_1900 (aux_sym_8036 : α ≠ γ) (l : Λ) (j : Fin n) :
    aux_sym_198 η (aux_decl_26 α γ l j) (aux_decl_26 α γ l j) = (2 * j + 1) * aux_sym_197 η := by
  have up := sum_eq_lem_908 (m := j + 1) j.2 (fun k => (min ((j : ℕ) + 1) k : ℕ) * aux_sym_197 η) (by simp)
  have down := sum_eq_lem_908 (m := j) j.2.le (fun k => (min (j : ℕ) k : ℕ) * aux_sym_197 η) (by simp)
  nth_rw 1 [aux_decl_26]
  rw [eq_of_nnreal_lem_235, aux_sym_4163 α l (m := j + 1) j.2, aux_sym_4163 γ l j.2.le]
  simp only [aux_eq_lem_16412 aux_sym_8036, aux_eq_lem_7717 aux_sym_8036, ite_true, mul_assoc, up, down, min_self]
  push_cast
  ring

omit [DecidableEq σ] in
theorem aux_lem_621 (h0 : 0 ≤ aux_sym_197 η) (h1 : aux_sym_197 η ≤ 1) (w : σ × Λ × Fin n → ℝ≥0) :
    aux_sym_198 η w w ≤ (n * ∑ q, (w q : ℝ)) ^ 2 := by
  have row : ∀ α l (j : Fin n), ∑ j' : Fin n, (w (α, l, j) * w (α, l, j') : ℝ) * (min (j : ℕ) j' + 1) * aux_sym_197 η ≤
      w (α, l, j) * (n ^ 2 * ∑ q, (w q : ℝ)) := by
    intro α l j
    have part : ∑ j', (w (α, l, j') : ℝ) ≤ ∑ q, (w q : ℝ) :=
      (sum_map univ ⟨fun j' => (α, l, j'), fun _ _ h => by simpa using h⟩ fun q => (w q : ℝ)).ge.trans
        (sum_le_univ_sum_of_nonneg fun q => (w q).2)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left part (sq_nonneg (n : ℝ))) (w _).2)
    rw [mul_sum, mul_sum]
    refine sum_le_sum fun j' _ => ?_
    have hm : ((min (j : ℕ) j' + 1 : ℕ) : ℝ) ≤ (n ^ 2 : ℕ) :=
      Nat.cast_le.2 ((Nat.succ_le_of_lt ((min_le_left _ _).trans_lt j.2)).trans (Nat.le_self_pow two_ne_zero n))
    push_cast at hm ⊢
    have hw : (0 : ℝ) ≤ w (α, l, j) * w (α, l, j') := by positivity
    have := mul_le_mul hm h1 h0 (sq_nonneg _)
    nlinarith [mul_le_mul_of_nonneg_left this hw]
  refine (sum_le_sum fun α _ => sum_le_sum fun l _ => sum_le_sum fun j _ => row α l j).trans_eq ?_
  simp only [← sum_mul, ← Fintype.sum_prod_type' (fun l j => (w (_, l, j) : ℝ)),
    ← Fintype.sum_prod_type' (fun α q => (w (α, q) : ℝ))]
  ring

theorem sum_le_lem_114 (l : Λ) (j : Fin n) : ∑ q, (aux_decl_26 α γ l j q : ℝ) ≤ 2 := by
  have one : ∀ (δ : σ) {m : ℕ}, m ≤ n → ∑ q : σ × Λ × Fin n, (gen δ l m q : ℝ) ≤ 1 := by
    intro δ m hm
    rw [Fintype.sum_prod_type, Fintype.sum_eq_single δ fun _ h => by simp [gen, h], Fintype.sum_prod_type,
      Fintype.sum_eq_single l fun _ h => by simp [gen, h]]
    have := sum_eq_lem_908 hm (fun k => if k = 0 then 0 else 1) (by simp)
    simp only [gen, and_self, ite_true]
    simp only [Nat.succ_ne_zero, ite_false, mul_one] at this
    rw [this]
    split_ifs <;> simp
  simp only [aux_decl_26, Pi.add_apply, NNReal.coe_add, sum_add_distrib]
  linarith [one α (m := j + 1) j.2, one γ j.2.le]

omit [Fintype σ] in
theorem nnreal_finset_le_lem_8 (aux_sym_8036 : α ≠ γ) {a : σ × Fin n → ℝ≥0}
    (ha : aux_sym_437 (fun j => a (α, j)) fun j => a (γ, j)) : ∃ (b : σ × Fin n → ℝ≥0) (c : Fin n → ℝ≥0),
    (∀ j, c j ≤ 1) ∧ (∀ j, b (α, j) = b (γ, j)) ∧
    (∀ κ, aux_sym_127 n κ (fun j => a (α, j)) - aux_sym_127 n κ (fun j => a (γ, j)) = (∑ j, c j : ℝ) * κ) ∧
    ∀ (η : ℝ) (Λ : Finset ℝ), aux_sym_10485 η Λ a =
      aux_sym_10485 η Λ b + ∑ x : Λ × Fin n, c x.2 • (lo η x.1).toNNReal • aux_decl_26 α γ x.1 x.2 := by
  obtain ⟨b, c, hc, h, h'⟩ := aux_lem_32523 ha
  refine ⟨fun q => if q.1 = α ∨ q.1 = γ then b q.2 else a q, c, hc, by simp, sum_eq_of_nnreal_lem_11 h h', fun η Λ => ?_⟩
  funext ⟨δ, l, i⟩
  have aux_sym_6851 : ∀ d : Fin n → ℝ≥0, ∑ l' : Λ, ∑ j, c j * ((lo η l').toNNReal * if l = l' then d j else 0) =
      (∑ j, c j * d j) * (lo η l).toNNReal := fun d => by
    rw [Fintype.sum_eq_single l fun _ h => by simp [h.symm], sum_mul]
    exact sum_congr rfl fun j _ => by rw [ite_eq_left rfl]; ring
  simp only [aux_sym_10485, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fintype.sum_prod_type]
  rcases eq_or_ne δ α with rfl | hα
  · simp only [aux_eq_lem_16412 aux_sym_8036, aux_sym_6851, true_or, ite_true, h, add_mul]
  rcases eq_or_ne δ γ with rfl | hγ
  · simp only [aux_eq_lem_7717 aux_sym_8036, aux_sym_6851, or_true, ite_true, h', add_mul]
  · simp [aux_eq_zero_lem_1904 hα hγ, hα, hγ]

end aux_sym_4249.AuxNs1028.AuxNs4032
