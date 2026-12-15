module

public import Proofs.ConvexMeasure.CombinatoricsGraphNs638WindowsConvexMeasureLe

@[expose] public section

open scoped NNReal BigOperators
noncomputable section

namespace PlacedTensorLiouville.Heights.CombinatoricsGraphNs638
open MatrixLinearNs370 Finset

variable {n : ℕ}

theorem convex_measure_eq_lem_2026 (a b : Fin n → ℝ≥0) (m : ℕ) : core_arithmetic_eq_of_matrix_lem_476 (fun j => a j + b j) m = core_arithmetic_eq_of_matrix_lem_476 a m + core_arithmetic_eq_of_matrix_lem_476 b m := by
  simp only [core_arithmetic_eq_of_matrix_lem_476, ← sum_add_distrib]
  exact sum_congr rfl fun j _ => by split_ifs <;> simp

theorem convex_measure_eq_lem_5734 (t : ℝ≥0) (a : Fin n → ℝ≥0) (m : ℕ) : core_arithmetic_eq_of_matrix_lem_476 (fun j => t * a j) m = t * core_arithmetic_eq_of_matrix_lem_476 a m := by
  simp only [core_arithmetic_eq_of_matrix_lem_476, mul_sum, mul_ite, mul_zero]

theorem sum_mem_lem_1280 {ι : Type} (S : Finset ι) (a : ι → Fin n → ℝ≥0) (m : ℕ) :
    core_arithmetic_eq_of_matrix_lem_476 (fun j => ∑ i ∈ S, a i j) m = ∑ i ∈ S, core_arithmetic_eq_of_matrix_lem_476 (a i) m := by
  simp only [core_arithmetic_eq_of_matrix_lem_476]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => by split_ifs <;> simp

theorem abs_lt_lem_486 (a : Fin n → ℝ≥0) (j : Fin n) : core_arithmetic_eq_of_matrix_lem_476 a j = a j + core_arithmetic_eq_of_matrix_lem_476 a (j + 1) := by
  have single : a j = ∑ i : Fin n, if i = j then a i else 0 := by simp
  rw [single, core_arithmetic_eq_of_matrix_lem_476, core_arithmetic_eq_of_matrix_lem_476, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [Fin.ext_iff]
  split_ifs <;> first | omega | simp

theorem convex_measure_eq_zero_lem_812 (a : Fin n → ℝ≥0) {m : ℕ} (h : n ≤ m) : core_arithmetic_eq_of_matrix_lem_476 a m = 0 :=
  sum_eq_zero fun j _ => ite_eq_right (by omega)

def zmodZmodDef_58 (n m : ℕ) (j : Fin n) : ℝ≥0 := if (j : ℕ) + 1 = m then 1 else 0

theorem core_arithmetic_eq_of_sum_lem_80 {m : ℕ} (hm : m ≤ n) (f : ℕ → ℝ) (h0 : f 0 = 0) :
    ∑ j : Fin n, (zmodZmodDef_58 n m j : ℝ) * f (j + 1) = f m := by
  rcases m with _ | m
  · simp [zmodZmodDef_58, h0]
  · rw [Fintype.sum_eq_single (⟨m, hm⟩ : Fin n)]
    · simp [zmodZmodDef_58]
    · intro j hj
      simp [zmodZmodDef_58, Fin.val_ne_of_ne hj]

theorem core_arithmetic_lt_lem_582 {m : ℕ} (hm : m ≤ n) (i : ℕ) : core_arithmetic_eq_of_matrix_lem_476 (zmodZmodDef_58 n m) i = if i < m then 1 else 0 := by
  have := core_arithmetic_eq_of_sum_lem_80 hm (fun k => if i < k then 1 else 0) (by simp)
  apply NNReal.coe_injective
  rw [core_arithmetic_eq_of_matrix_lem_476, NNReal.coe_sum, apply_ite NNReal.toReal, NNReal.coe_one, NNReal.coe_zero, ← this]
  refine sum_congr rfl fun j _ => ?_
  simp only [Nat.lt_succ_iff]
  split_ifs <;> simp

theorem MvpolyPolyCoeffStruct68 {a a' : Fin n → ℝ≥0} (h : IsConvexMeasureLePred8 a a') : ∃ b c : Fin n → ℝ≥0, (∀ j, c j ≤ 1) ∧
    (∀ i, a i = b i + ∑ j, c j * zmodZmodDef_58 n (j + 1) i) ∧ ∀ i, a' i = b i + ∑ j, c j * zmodZmodDef_58 n j i := by
  have hc : ∀ m, core_arithmetic_eq_of_matrix_lem_476 a m = core_arithmetic_eq_of_matrix_lem_476 a' m + (core_arithmetic_eq_of_matrix_lem_476 a m - core_arithmetic_eq_of_matrix_lem_476 a' m) := fun m => (add_tsub_cancel_of_le (h m).1).symm
  have hb : ∀ m, core_arithmetic_eq_of_matrix_lem_476 a' m = core_arithmetic_eq_of_matrix_lem_476 a (m + 1) + (core_arithmetic_eq_of_matrix_lem_476 a' m - core_arithmetic_eq_of_matrix_lem_476 a (m + 1)) := fun m =>
    (add_tsub_cancel_of_le (h m).2.2).symm
  refine ⟨fun j => core_arithmetic_eq_of_matrix_lem_476 a' j - core_arithmetic_eq_of_matrix_lem_476 a (j + 1), fun j => core_arithmetic_eq_of_matrix_lem_476 a j - core_arithmetic_eq_of_matrix_lem_476 a' j, fun j => tsub_le_iff_left.2 (h j).2.1,
    fun i => ?_, fun i => ?_⟩
  · have single : ∑ j : Fin n, (core_arithmetic_eq_of_matrix_lem_476 a j - core_arithmetic_eq_of_matrix_lem_476 a' j) * zmodZmodDef_58 n (j + 1) i = core_arithmetic_eq_of_matrix_lem_476 a i - core_arithmetic_eq_of_matrix_lem_476 a' i := by
      rw [Fintype.sum_eq_single i]
      · simp [zmodZmodDef_58]
      · intro j hj
        simp [zmodZmodDef_58, Fin.val_ne_of_ne hj.symm]
    rw [single]
    refine add_right_cancel (b := core_arithmetic_eq_of_matrix_lem_476 a (i + 1)) ?_
    rw [← abs_lt_lem_486, add_right_comm, add_comm _ (core_arithmetic_eq_of_matrix_lem_476 a (i + 1)), ← hb, ← hc]
  · have single : ∑ j : Fin n, (core_arithmetic_eq_of_matrix_lem_476 a j - core_arithmetic_eq_of_matrix_lem_476 a' j) * zmodZmodDef_58 n j i = core_arithmetic_eq_of_matrix_lem_476 a (i + 1) - core_arithmetic_eq_of_matrix_lem_476 a' (i + 1) := by
      rcases lt_or_ge ((i : ℕ) + 1) n with hi | hi
      · rw [Fintype.sum_eq_single (⟨i + 1, hi⟩ : Fin n)]
        · simp [zmodZmodDef_58]
        · intro j hj
          simp [zmodZmodDef_58, Fin.val_ne_of_ne hj.symm]
      · rw [convex_measure_eq_zero_lem_812 a hi, zero_tsub]
        exact sum_eq_zero fun j _ => by rw [zmodZmodDef_58, ite_eq_right (by omega), mul_zero]
    rw [single]
    refine add_right_cancel (b := core_arithmetic_eq_of_matrix_lem_476 a' (i + 1)) ?_
    rw [← abs_lt_lem_486, add_assoc, add_comm _ (core_arithmetic_eq_of_matrix_lem_476 a' (i + 1)), ← hc, add_comm, ← hb]

theorem sum_eq_lem_906 {a a' b c : Fin n → ℝ≥0} (h : ∀ i, a i = b i + ∑ j, c j * zmodZmodDef_58 n (j + 1) i)
    (h' : ∀ i, a' i = b i + ∑ j, c j * zmodZmodDef_58 n j i) (κ : ℝ) : mass_2 n κ a - mass_2 n κ a' = (∑ j, c j : ℝ) * κ := by
  have up : ∀ j : Fin n, ∑ i : Fin n, (zmodZmodDef_58 n (j + 1) i : ℝ) * ((i : ℕ) + 1) = (j : ℕ) + 1 := fun j => by
    simpa using core_arithmetic_eq_of_sum_lem_80 (m := j + 1) j.2 (fun k => (k : ℝ)) (by simp)
  have down : ∀ j : Fin n, ∑ i : Fin n, (zmodZmodDef_58 n j i : ℝ) * ((i : ℕ) + 1) = (j : ℕ) := fun j => by
    simpa using core_arithmetic_eq_of_sum_lem_80 (m := j) j.2.le (fun k => (k : ℝ)) (by simp)
  have split : ∀ d : Fin n → Fin n → ℝ≥0, ∑ i : Fin n, ((b i + ∑ j, c j * d j i : ℝ≥0) : ℝ) * ((i : ℕ) + 1) =
      ∑ i : Fin n, (b i : ℝ) * ((i : ℕ) + 1) + ∑ j, (c j : ℝ) * ∑ i : Fin n, (d j i : ℝ) * ((i : ℕ) + 1) := by
    intro d
    push_cast
    simp only [add_mul (b _ : ℝ), sum_add_distrib, sum_mul, mul_sum, mul_assoc]
    rw [sum_comm]
  simp only [mass_2, ← sum_mul, h, h', split, up, down]
  simp only [mul_add, sum_add_distrib, mul_one]
  ring

variable {σ : Type} [DecidableEq σ] {Λ : Finset ℝ} {α γ : σ}

open Classical in
def gen (δ : σ) (l : Λ) (m : ℕ) (q : σ × Λ × Fin n) : ℝ≥0 := if q.1 = δ ∧ q.2.1 = l then zmodZmodDef_58 n m q.2.2 else 0
def val_exists_lem (α γ : σ) (l : Λ) (j : Fin n) : σ × Λ × Fin n → ℝ≥0 := gen α l (j + 1) + gen γ l j

theorem witt_subspace_eq_lem_2298 (l : Λ) (j : Fin n) : (fun q => val_exists_lem α γ l j (Equiv.swap α γ q.1, q.2)) = val_exists_lem γ α l j := by
  funext q
  simp only [val_exists_lem, gen, Pi.add_apply, Equiv.swap_apply_eq_iff, Equiv.swap_apply_left, Equiv.swap_apply_right]

theorem core_arithmetic_eq_lem_25416 (coeff_ne_zero_of_val_lem : α ≠ γ) (l l' : Λ) (j i : Fin n) :
    val_exists_lem α γ l j (α, l', i) = if l' = l then zmodZmodDef_58 n (j + 1) i else 0 := by simp [val_exists_lem, gen, coeff_ne_zero_of_val_lem]

theorem core_arithmetic_eq_lem_12022 (coeff_ne_zero_of_val_lem : α ≠ γ) (l l' : Λ) (j i : Fin n) :
    val_exists_lem α γ l j (γ, l', i) = if l' = l then zmodZmodDef_58 n j i else 0 := by simp [val_exists_lem, gen, coeff_ne_zero_of_val_lem.symm]

theorem core_arithmetic_eq_zero_lem_942 {δ : σ} (h : δ ≠ α) (h' : δ ≠ γ) (l l' : Λ) (j i : Fin n) : val_exists_lem α γ l j (δ, l', i) = 0 := by
  simp [val_exists_lem, gen, h, h']

def abelian_heights_eq_lem_3072 (α γ : σ) (w : σ × Λ × Fin n → ℝ≥0) (l : Λ) (m : ℕ) : ℝ :=
  (core_arithmetic_eq_of_matrix_lem_476 (fun j => w (α, l, j)) m : ℝ) - core_arithmetic_eq_of_matrix_lem_476 (fun j => w (γ, l, j)) m

omit [DecidableEq σ] in
theorem convex_measure_eq_of_disjoint_lem_38 (w w' : σ × Λ × Fin n → ℝ≥0) (l : Λ) (m : ℕ) :
    abelian_heights_eq_lem_3072 α γ (w + w') l m = abelian_heights_eq_lem_3072 α γ w l m + abelian_heights_eq_lem_3072 α γ w' l m := by
  simp only [abelian_heights_eq_lem_3072, Pi.add_apply, convex_measure_eq_lem_2026, NNReal.coe_add]
  ring

omit [DecidableEq σ] in
theorem core_arithmetic_eq_lem_20648 (t : ℝ≥0) (w : σ × Λ × Fin n → ℝ≥0) (l : Λ) (m : ℕ) :
    abelian_heights_eq_lem_3072 α γ (t • w) l m = t * abelian_heights_eq_lem_3072 α γ w l m := by
  simp only [abelian_heights_eq_lem_3072, Pi.smul_apply, smul_eq_mul, convex_measure_eq_lem_5734, NNReal.coe_mul, mul_sub]

omit [DecidableEq σ] in
theorem sum_mem_lem_292 {ι : Type} (S : Finset ι) (w : ι → σ × Λ × Fin n → ℝ≥0) (l : Λ) (m : ℕ) :
    abelian_heights_eq_lem_3072 α γ (∑ i ∈ S, w i) l m = ∑ i ∈ S, abelian_heights_eq_lem_3072 α γ (w i) l m := by
  simp only [abelian_heights_eq_lem_3072, Finset.sum_apply, sum_mem_lem_1280, NNReal.coe_sum, sum_sub_distrib]

omit [DecidableEq σ] in
theorem core_arithmetic_iff_lem_86 {w : σ × Λ × Fin n → ℝ≥0} {l : Λ} {m : ℕ} :
    0 ≤ abelian_heights_eq_lem_3072 α γ w l m ↔ core_arithmetic_eq_of_matrix_lem_476 (fun j => w (γ, l, j)) m ≤ core_arithmetic_eq_of_matrix_lem_476 (fun j => w (α, l, j)) m := by
  rw [abelian_heights_eq_lem_3072, sub_nonneg, NNReal.coe_le_coe]

theorem core_arithmetic_eq_lem_2638 (coeff_ne_zero_of_val_lem : α ≠ γ) (l l' : Λ) (j : Fin n) (m : ℕ) :
    abelian_heights_eq_lem_3072 α γ (val_exists_lem α γ l j) l' m = if l' = l ∧ m = j then 1 else 0 := by
  simp only [abelian_heights_eq_lem_3072, core_arithmetic_eq_lem_25416 coeff_ne_zero_of_val_lem, core_arithmetic_eq_lem_12022 coeff_ne_zero_of_val_lem]
  rcases eq_or_ne l' l with rfl | hl
  · simp only [ite_true, true_and]
    rw [core_arithmetic_lt_lem_582 (m := j + 1) j.2, core_arithmetic_lt_lem_582 j.2.le]
    split_ifs <;> first | omega | simp
  · simp [hl, core_arithmetic_eq_of_matrix_lem_476]

variable [Fintype σ] {η : ℝ}

def sum_eq_lem_32 (η : ℝ) (w w' : σ × Λ × Fin n → ℝ≥0) : ℝ :=
  ∑ α, ∑ l, ∑ j, ∑ j', (w (α, l, j) * w' (α, l, j') : ℝ) * (min (j : ℕ) j' + 1) * absDef_16 η

omit [DecidableEq σ] in
theorem core_arithmetic_eq_lem_11610 (w w' u : σ × Λ × Fin n → ℝ≥0) : sum_eq_lem_32 η (w + w') u = sum_eq_lem_32 η w u + sum_eq_lem_32 η w' u := by
  simp only [sum_eq_lem_32, Pi.add_apply, NNReal.coe_add, add_mul _ _ (u _ : ℝ), add_mul (_ * (u _ : ℝ)),
    add_mul (_ * (u _ : ℝ) * _), sum_add_distrib]

omit [DecidableEq σ] in
theorem core_arithmetic_eq_lem_20946 (t : ℝ≥0) (w u : σ × Λ × Fin n → ℝ≥0) : sum_eq_lem_32 η (t • w) u = t * sum_eq_lem_32 η w u := by
  simp only [sum_eq_lem_32, Pi.smul_apply, smul_eq_mul, NNReal.coe_mul, mul_sum, mul_assoc]

omit [DecidableEq σ] in
theorem sum_mem_lem_1064 (w u : σ × Λ × Fin n → ℝ≥0) : sum_eq_lem_32 η w u = sum_eq_lem_32 η u w := by
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_comm.trans ?_
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by rw [min_comm, mul_comm (w _ : ℝ)]

omit [DecidableEq σ] in
theorem sum_mem_lem_2008 {ι : Type} (S : Finset ι) (w : ι → σ × Λ × Fin n → ℝ≥0) (u : σ × Λ × Fin n → ℝ≥0) :
    sum_eq_lem_32 η (∑ i ∈ S, w i) u = ∑ i ∈ S, sum_eq_lem_32 η (w i) u := by
  induction S using Finset.cons_induction with
  | empty => simp [sum_eq_lem_32]
  | cons i S hi ih => rw [sum_cons, sum_cons, core_arithmetic_eq_lem_11610, ih]

theorem core_arithmetic_prop_of_sum_lem_56 (δ : σ) (l : Λ) {m : ℕ} (hm : m ≤ n) (u : σ × Λ × Fin n → ℝ≥0) :
    sum_eq_lem_32 η (gen δ l m) u = ∑ j : Fin n, (u (δ, l, j) : ℝ) * (min m (j + 1) : ℕ) * absDef_16 η := by
  rw [sum_eq_lem_32, Fintype.sum_eq_single δ fun _ h => by simp [gen, h], Fintype.sum_eq_single l fun _ h => by simp [gen, h],
    sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [← core_arithmetic_eq_of_sum_lem_80 hm (fun k => (u (δ, l, j) : ℝ) * (min k (j + 1) : ℕ) * absDef_16 η) (by simp)]
  refine sum_congr rfl fun i _ => ?_
  simp only [gen, and_self, ite_true, Nat.succ_min_succ]
  push_cast
  ring

theorem core_arithmetic_eq_lem_1992 (l : Λ) (j : Fin n) (u : σ × Λ × Fin n → ℝ≥0) :
    sum_eq_lem_32 η (val_exists_lem γ α l j) u = sum_eq_lem_32 η (val_exists_lem α γ l j) u - abelian_heights_eq_lem_3072 α γ u l j * absDef_16 η := by
  have step : ∀ δ, sum_eq_lem_32 η (gen δ l (j + 1)) u = sum_eq_lem_32 η (gen δ l j) u + core_arithmetic_eq_of_matrix_lem_476 (fun i => u (δ, l, i)) j * absDef_16 η := by
    intro δ
    rw [core_arithmetic_prop_of_sum_lem_56 δ l (m := j + 1) j.2, core_arithmetic_prop_of_sum_lem_56 δ l j.2.le, core_arithmetic_eq_of_matrix_lem_476, NNReal.coe_sum, sum_mul, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    split_ifs with h
    · rw [min_eq_left (by omega), min_eq_left (by omega)]
      push_cast
      ring
    · rw [min_eq_right (by omega), min_eq_right (by omega)]
      simp
  rw [val_exists_lem, val_exists_lem, core_arithmetic_eq_lem_11610, core_arithmetic_eq_lem_11610, step, step, abelian_heights_eq_lem_3072]
  ring

theorem core_arithmetic_eq_lem_2760 (coeff_ne_zero_of_val_lem : α ≠ γ) (l : Λ) (j : Fin n) :
    sum_eq_lem_32 η (val_exists_lem α γ l j) (val_exists_lem α γ l j) = (2 * j + 1) * absDef_16 η := by
  have up := core_arithmetic_eq_of_sum_lem_80 (m := j + 1) j.2 (fun k => (min ((j : ℕ) + 1) k : ℕ) * absDef_16 η) (by simp)
  have down := core_arithmetic_eq_of_sum_lem_80 (m := j) j.2.le (fun k => (min (j : ℕ) k : ℕ) * absDef_16 η) (by simp)
  nth_rw 1 [val_exists_lem]
  rw [core_arithmetic_eq_lem_11610, core_arithmetic_prop_of_sum_lem_56 α l (m := j + 1) j.2, core_arithmetic_prop_of_sum_lem_56 γ l j.2.le]
  simp only [core_arithmetic_eq_lem_25416 coeff_ne_zero_of_val_lem, core_arithmetic_eq_lem_12022 coeff_ne_zero_of_val_lem, ite_true, mul_assoc, up, down, min_self]
  push_cast
  ring

omit [DecidableEq σ] in
theorem combinatorics_graph_le_lem_38 (h0 : 0 ≤ absDef_16 η) (h1 : absDef_16 η ≤ 1) (w : σ × Λ × Fin n → ℝ≥0) :
    sum_eq_lem_32 η w w ≤ (n * ∑ q, (w q : ℝ)) ^ 2 := by
  have row : ∀ α l (j : Fin n), ∑ j' : Fin n, (w (α, l, j) * w (α, l, j') : ℝ) * (min (j : ℕ) j' + 1) * absDef_16 η ≤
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

theorem sum_le_lem_394 (l : Λ) (j : Fin n) : ∑ q, (val_exists_lem α γ l j q : ℝ) ≤ 2 := by
  have one : ∀ (δ : σ) {m : ℕ}, m ≤ n → ∑ q : σ × Λ × Fin n, (gen δ l m q : ℝ) ≤ 1 := by
    intro δ m hm
    rw [Fintype.sum_prod_type, Fintype.sum_eq_single δ fun _ h => by simp [gen, h], Fintype.sum_prod_type,
      Fintype.sum_eq_single l fun _ h => by simp [gen, h]]
    have := core_arithmetic_eq_of_sum_lem_80 hm (fun k => if k = 0 then 0 else 1) (by simp)
    simp only [gen, and_self, ite_true]
    simp only [Nat.succ_ne_zero, ite_false, mul_one] at this
    rw [this]
    split_ifs <;> simp
  simp only [val_exists_lem, Pi.add_apply, NNReal.coe_add, sum_add_distrib]
  linarith [one α (m := j + 1) j.2, one γ j.2.le]

omit [Fintype σ] in
theorem core_arithmetic_prop_of_sum_lem_94 (coeff_ne_zero_of_val_lem : α ≠ γ) {a : σ × Fin n → ℝ≥0}
    (ha : IsConvexMeasureLePred8 (fun j => a (α, j)) fun j => a (γ, j)) : ∃ (b : σ × Fin n → ℝ≥0) (c : Fin n → ℝ≥0),
    (∀ j, c j ≤ 1) ∧ (∀ j, b (α, j) = b (γ, j)) ∧
    (∀ κ, mass_2 n κ (fun j => a (α, j)) - mass_2 n κ (fun j => a (γ, j)) = (∑ j, c j : ℝ) * κ) ∧
    ∀ (η : ℝ) (Λ : Finset ℝ), MatrixLinearNs2798 η Λ a =
      MatrixLinearNs2798 η Λ b + ∑ x : Λ × Fin n, c x.2 • (lo η x.1).toNNReal • val_exists_lem α γ x.1 x.2 := by
  obtain ⟨b, c, hc, h, h'⟩ := MvpolyPolyCoeffStruct68 ha
  refine ⟨fun q => if q.1 = α ∨ q.1 = γ then b q.2 else a q, c, hc, by simp, sum_eq_lem_906 h h', fun η Λ => ?_⟩
  funext ⟨δ, l, i⟩
  have contNormDef : ∀ d : Fin n → ℝ≥0, ∑ l' : Λ, ∑ j, c j * ((lo η l').toNNReal * if l = l' then d j else 0) =
      (∑ j, c j * d j) * (lo η l).toNNReal := fun d => by
    rw [Fintype.sum_eq_single l fun _ h => by simp [h.symm], sum_mul]
    exact sum_congr rfl fun j _ => by rw [ite_eq_left rfl]; ring
  simp only [MatrixLinearNs2798, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fintype.sum_prod_type]
  rcases eq_or_ne δ α with rfl | hα
  · simp only [core_arithmetic_eq_lem_25416 coeff_ne_zero_of_val_lem, contNormDef, true_or, ite_true, h, add_mul]
  rcases eq_or_ne δ γ with rfl | hγ
  · simp only [core_arithmetic_eq_lem_12022 coeff_ne_zero_of_val_lem, contNormDef, or_true, ite_true, h', add_mul]
  · simp [core_arithmetic_eq_zero_lem_942 hα hγ, hα, hγ]

end PlacedTensorLiouville.Heights.CombinatoricsGraphNs638
