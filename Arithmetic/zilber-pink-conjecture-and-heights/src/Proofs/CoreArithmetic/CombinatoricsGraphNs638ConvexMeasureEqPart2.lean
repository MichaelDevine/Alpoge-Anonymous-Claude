module

public import Proofs.ConvexMeasure.CombinatoricsGraphNs638WindowsConvexMeasureLePart2

@[expose] public section

open scoped NNReal BigOperators
noncomputable section

namespace PlacedTensorLiouville.Heights.CombinatoricsGraphNs638
open MatrixLinearNs370 Finset

variable {n : ℕ}

theorem convex_measure_eq_lem_2026 (a b : Fin n → ℝ≥0) (m : ℕ) : core_arithmetic_eq_of_matrix_lem_476 (fun j => a j + b j) m = core_arithmetic_eq_of_matrix_lem_476 a m + core_arithmetic_eq_of_matrix_lem_476 b m := by
  unfold core_arithmetic_eq_of_matrix_lem_476; rw [← sum_add_distrib]; refine sum_congr rfl fun j _ => ?_; by_cases h : m ≤ (j : ℕ) <;> simp [h]

theorem convex_measure_eq_lem_5734 (t : ℝ≥0) (a : Fin n → ℝ≥0) (m : ℕ) : core_arithmetic_eq_of_matrix_lem_476 (fun j => t * a j) m = t * core_arithmetic_eq_of_matrix_lem_476 a m := by
  unfold core_arithmetic_eq_of_matrix_lem_476; rw [mul_sum]; refine sum_congr rfl fun j _ => ?_; by_cases h : m ≤ (j : ℕ) <;> simp [h]

theorem sum_mem_lem_1280 {ι : Type} (S : Finset ι) (a : ι → Fin n → ℝ≥0) (m : ℕ) :
    core_arithmetic_eq_of_matrix_lem_476 (fun j => ∑ i ∈ S, a i j) m = ∑ i ∈ S, core_arithmetic_eq_of_matrix_lem_476 (a i) m := by
  unfold core_arithmetic_eq_of_matrix_lem_476; rw [sum_comm (s := S)]; refine sum_congr rfl fun j _ => ?_; by_cases h : m ≤ (j : ℕ) <;> simp [h]

theorem abs_lt_lem_486 (a : Fin n → ℝ≥0) (j : Fin n) : core_arithmetic_eq_of_matrix_lem_476 a j = a j + core_arithmetic_eq_of_matrix_lem_476 a (j + 1) := by
  have split : ∀ i : Fin n, (if (j : ℕ) ≤ i then a i else 0) =
      (if i = j then a i else 0) + if (j : ℕ) + 1 ≤ i then a i else 0 := by
    intro i; by_cases hij : i = j
    · subst hij; simp
    · have core_arithmetic_eq_lem_15176 : (j : ℕ) + 1 ≤ i ↔ (j : ℕ) ≤ i := by have := Fin.val_ne_of_ne hij; omega
      simp [hij, core_arithmetic_eq_lem_15176]
  unfold core_arithmetic_eq_of_matrix_lem_476; rw [sum_congr rfl fun i _ => split i, sum_add_distrib]; simp

theorem convex_measure_eq_zero_lem_812 (a : Fin n → ℝ≥0) {m : ℕ} (h : n ≤ m) : core_arithmetic_eq_of_matrix_lem_476 a m = 0 := by
  unfold core_arithmetic_eq_of_matrix_lem_476; exact sum_eq_zero fun j _ => by have := j.2; simp only [ite_eq_right_iff]; intro; omega

def zmodZmodDef_58 (n m : ℕ) (j : Fin n) : ℝ≥0 := if (j : ℕ) + 1 = m then 1 else 0

theorem core_arithmetic_eq_of_sum_lem_80 {m : ℕ} (hm : m ≤ n) (f : ℕ → ℝ) (h0 : f 0 = 0) :
    ∑ j : Fin n, (zmodZmodDef_58 n m j : ℝ) * f (j + 1) = f m := by
  cases m with
  | zero => simp [zmodZmodDef_58, h0]
  | succ k =>
    rw [sum_eq_single_of_mem (⟨k, hm⟩ : Fin n) (mem_univ _)]
    · simp [zmodZmodDef_58]
    · intro j _ hj; have : (j : ℕ) ≠ k := fun e => hj (Fin.ext e); simp [zmodZmodDef_58, this]

theorem core_arithmetic_lt_lem_582 {m : ℕ} (hm : m ≤ n) (i : ℕ) : core_arithmetic_eq_of_matrix_lem_476 (zmodZmodDef_58 n m) i = if i < m then 1 else 0 := by
  cases m with
  | zero => simp [core_arithmetic_eq_of_matrix_lem_476, zmodZmodDef_58]
  | succ k =>
    rw [core_arithmetic_eq_of_matrix_lem_476, sum_eq_single_of_mem (⟨k, hm⟩ : Fin n) (mem_univ _)]
    · simp [zmodZmodDef_58]
    · intro j _ hj; have : (j : ℕ) ≠ k := fun e => hj (Fin.ext e); simp [zmodZmodDef_58, this]

theorem MvpolyPolyCoeffStruct68 {a a' : Fin n → ℝ≥0} (h : IsConvexMeasureLePred8 a a') : ∃ b c : Fin n → ℝ≥0, (∀ j, c j ≤ 1) ∧
    (∀ i, a i = b i + ∑ j, c j * zmodZmodDef_58 n (j + 1) i) ∧ ∀ i, a' i = b i + ∑ j, c j * zmodZmodDef_58 n j i := by
  have hi : ∀ i : Fin n, ∑ j : Fin n, (core_arithmetic_eq_of_matrix_lem_476 a j - core_arithmetic_eq_of_matrix_lem_476 a' j) * zmodZmodDef_58 n (j + 1) i = core_arithmetic_eq_of_matrix_lem_476 a i - core_arithmetic_eq_of_matrix_lem_476 a' i := by
    intro i; rw [sum_eq_single_of_mem i (mem_univ _)]
    · simp [zmodZmodDef_58]
    · intro j _ hj; have : (i : ℕ) ≠ j := fun e => hj (Fin.ext e.symm); simp [zmodZmodDef_58, this]
  have hi' : ∀ i : Fin n, ∑ j : Fin n, (core_arithmetic_eq_of_matrix_lem_476 a j - core_arithmetic_eq_of_matrix_lem_476 a' j) * zmodZmodDef_58 n j i = core_arithmetic_eq_of_matrix_lem_476 a (i + 1) - core_arithmetic_eq_of_matrix_lem_476 a' (i + 1) := by
    intro i; by_cases hn : (i : ℕ) + 1 < n
    · rw [sum_eq_single_of_mem (⟨i + 1, hn⟩ : Fin n) (mem_univ _)]
      · simp [zmodZmodDef_58]
      · intro j _ hj; have : (i : ℕ) + 1 ≠ j := fun e => hj (Fin.ext e.symm); simp [zmodZmodDef_58, this]
    · rw [convex_measure_eq_zero_lem_812 a (by omega), convex_measure_eq_zero_lem_812 a' (by omega), tsub_self]
      exact sum_eq_zero fun j _ => by have := j.2; simp [zmodZmodDef_58, show (i : ℕ) + 1 ≠ j by omega]
  refine ⟨fun j => core_arithmetic_eq_of_matrix_lem_476 a' j - core_arithmetic_eq_of_matrix_lem_476 a (j + 1), fun j => core_arithmetic_eq_of_matrix_lem_476 a j - core_arithmetic_eq_of_matrix_lem_476 a' j,
    fun j => tsub_le_iff_left.2 (h j).2.1, fun i => ?_, fun i => ?_⟩
  · rw [hi, add_comm (core_arithmetic_eq_of_matrix_lem_476 a' (i : ℕ) - core_arithmetic_eq_of_matrix_lem_476 a ((i : ℕ) + 1)), tsub_add_tsub_cancel (h i).1 (h i).2.2, abs_lt_lem_486 a i, add_tsub_cancel_right]
  · rw [hi', tsub_add_tsub_cancel (h i).2.2 (h (i + 1)).1, abs_lt_lem_486 a' i, add_tsub_cancel_right]

theorem sum_eq_lem_906 {a a' b c : Fin n → ℝ≥0} (h : ∀ i, a i = b i + ∑ j, c j * zmodZmodDef_58 n (j + 1) i)
    (h' : ∀ i, a' i = b i + ∑ j, c j * zmodZmodDef_58 n j i) (κ : ℝ) : mass_2 n κ a - mass_2 n κ a' = (∑ j, c j : ℝ) * κ := by
  have row : ∀ j : Fin n, ∑ i : Fin n, ((zmodZmodDef_58 n (j + 1) i : ℝ) - zmodZmodDef_58 n j i) * ((i : ℕ) + 1) = 1 := fun j => by
    have up := core_arithmetic_eq_of_sum_lem_80 (m := j + 1) j.2 (fun k => (k : ℝ)) (by simp)
    have down := core_arithmetic_eq_of_sum_lem_80 (m := j) j.2.le (fun k => (k : ℝ)) (by simp)
    push_cast at up down; simp only [sub_mul, sum_sub_distrib, up, down]; ring
  have diff : ∀ i, (a i : ℝ) - a' i = ∑ j, (c j : ℝ) * ((zmodZmodDef_58 n (j + 1) i : ℝ) - zmodZmodDef_58 n j i) := fun i => by
    rw [h i, h' i]; push_cast; simp only [mul_sub, sum_sub_distrib]; ring
  calc mass_2 n κ a - mass_2 n κ a' = ∑ i : Fin n, ((a i : ℝ) - a' i) * ((i : ℕ) + 1) * κ := by
        rw [mass_2, mass_2, ← sum_sub_distrib]; exact sum_congr rfl fun i _ => by ring
    _ = ∑ j, (c j : ℝ) * (∑ i : Fin n, ((zmodZmodDef_58 n (j + 1) i : ℝ) - zmodZmodDef_58 n j i) * ((i : ℕ) + 1)) * κ := by
        simp only [diff, sum_mul, mul_sum]; rw [sum_comm]
        exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by ring
    _ = (∑ j, c j : ℝ) * κ := by simp only [row, mul_one, ← sum_mul]

variable {σ : Type} [DecidableEq σ] {Λ : Finset ℝ} {α γ : σ}

open Classical in
def gen (δ : σ) (l : Λ) (m : ℕ) (q : σ × Λ × Fin n) : ℝ≥0 := if q.1 = δ ∧ q.2.1 = l then zmodZmodDef_58 n m q.2.2 else 0
def val_exists_lem (α γ : σ) (l : Λ) (j : Fin n) : σ × Λ × Fin n → ℝ≥0 := gen α l (j + 1) + gen γ l j

theorem witt_subspace_eq_lem_2298 (l : Λ) (j : Fin n) : (fun q => val_exists_lem α γ l j (Equiv.swap α γ q.1, q.2)) = val_exists_lem γ α l j := by
  funext ⟨δ, q⟩
  simp only [val_exists_lem, gen, Pi.add_apply, Equiv.swap_apply_eq_iff, Equiv.swap_apply_left, Equiv.swap_apply_right]

theorem core_arithmetic_eq_lem_25416 (coeff_ne_zero_of_val_lem : α ≠ γ) (l l' : Λ) (j i : Fin n) :
    val_exists_lem α γ l j (α, l', i) = if l' = l then zmodZmodDef_58 n (j + 1) i else 0 := by
  simp [val_exists_lem, gen, coeff_ne_zero_of_val_lem]

theorem core_arithmetic_eq_lem_12022 (coeff_ne_zero_of_val_lem : α ≠ γ) (l l' : Λ) (j i : Fin n) :
    val_exists_lem α γ l j (γ, l', i) = if l' = l then zmodZmodDef_58 n j i else 0 := by
  simp [val_exists_lem, gen, coeff_ne_zero_of_val_lem.symm]

theorem core_arithmetic_eq_zero_lem_942 {δ : σ} (h : δ ≠ α) (h' : δ ≠ γ) (l l' : Λ) (j i : Fin n) : val_exists_lem α γ l j (δ, l', i) = 0 := by
  simp [val_exists_lem, gen, h, h']

def abelian_heights_eq_lem_3072 (α γ : σ) (w : σ × Λ × Fin n → ℝ≥0) (l : Λ) (m : ℕ) : ℝ :=
  (core_arithmetic_eq_of_matrix_lem_476 (fun j => w (α, l, j)) m : ℝ) - core_arithmetic_eq_of_matrix_lem_476 (fun j => w (γ, l, j)) m

omit [DecidableEq σ] in
theorem convex_measure_eq_of_disjoint_lem_38 (w w' : σ × Λ × Fin n → ℝ≥0) (l : Λ) (m : ℕ) :
    abelian_heights_eq_lem_3072 α γ (w + w') l m = abelian_heights_eq_lem_3072 α γ w l m + abelian_heights_eq_lem_3072 α γ w' l m := by
  unfold abelian_heights_eq_lem_3072; simp only [Pi.add_apply, convex_measure_eq_lem_2026, NNReal.coe_add]; ring

omit [DecidableEq σ] in
theorem core_arithmetic_eq_lem_20648 (t : ℝ≥0) (w : σ × Λ × Fin n → ℝ≥0) (l : Λ) (m : ℕ) :
    abelian_heights_eq_lem_3072 α γ (t • w) l m = t * abelian_heights_eq_lem_3072 α γ w l m := by
  unfold abelian_heights_eq_lem_3072; simp only [Pi.smul_apply, smul_eq_mul, convex_measure_eq_lem_5734, NNReal.coe_mul]; ring

omit [DecidableEq σ] in
theorem sum_mem_lem_292 {ι : Type} (S : Finset ι) (w : ι → σ × Λ × Fin n → ℝ≥0) (l : Λ) (m : ℕ) :
    abelian_heights_eq_lem_3072 α γ (∑ i ∈ S, w i) l m = ∑ i ∈ S, abelian_heights_eq_lem_3072 α γ (w i) l m := by
  unfold abelian_heights_eq_lem_3072; simp only [Finset.sum_apply, sum_mem_lem_1280, NNReal.coe_sum, sum_sub_distrib]

omit [DecidableEq σ] in
theorem core_arithmetic_iff_lem_86 {w : σ × Λ × Fin n → ℝ≥0} {l : Λ} {m : ℕ} :
    0 ≤ abelian_heights_eq_lem_3072 α γ w l m ↔ core_arithmetic_eq_of_matrix_lem_476 (fun j => w (γ, l, j)) m ≤ core_arithmetic_eq_of_matrix_lem_476 (fun j => w (α, l, j)) m := by
  rw [abelian_heights_eq_lem_3072, sub_nonneg, NNReal.coe_le_coe]

theorem core_arithmetic_eq_lem_2638 (coeff_ne_zero_of_val_lem : α ≠ γ) (l l' : Λ) (j : Fin n) (m : ℕ) :
    abelian_heights_eq_lem_3072 α γ (val_exists_lem α γ l j) l' m = if l' = l ∧ m = j then 1 else 0 := by
  by_cases hl : l' = l
  · subst hl; simp only [abelian_heights_eq_lem_3072, core_arithmetic_eq_lem_25416 coeff_ne_zero_of_val_lem, core_arithmetic_eq_lem_12022 coeff_ne_zero_of_val_lem, ite_true, true_and]
    rw [core_arithmetic_lt_lem_582 (m := j + 1) j.2, core_arithmetic_lt_lem_582 j.2.le]; rcases lt_trichotomy m j with h | h | h
    · simp [h, show m < (j : ℕ) + 1 by omega, show m ≠ (j : ℕ) by omega]
    · simp [h]
    · simp [show ¬ m < (j : ℕ) + 1 by omega, show ¬ m < (j : ℕ) by omega, show m ≠ (j : ℕ) by omega]
  · simp [abelian_heights_eq_lem_3072, core_arithmetic_eq_lem_25416 coeff_ne_zero_of_val_lem, core_arithmetic_eq_lem_12022 coeff_ne_zero_of_val_lem, hl, core_arithmetic_eq_of_matrix_lem_476]

variable [Fintype σ] {η : ℝ}

def sum_eq_lem_32 (η : ℝ) (w w' : σ × Λ × Fin n → ℝ≥0) : ℝ :=
  ∑ α, ∑ l, ∑ j, ∑ j', (w (α, l, j) * w' (α, l, j') : ℝ) * (min (j : ℕ) j' + 1) * absDef_16 η

omit [DecidableEq σ] in
theorem core_arithmetic_eq_lem_11610 (w w' u : σ × Λ × Fin n → ℝ≥0) : sum_eq_lem_32 η (w + w') u = sum_eq_lem_32 η w u + sum_eq_lem_32 η w' u := by
  unfold sum_eq_lem_32; simp only [Pi.add_apply, NNReal.coe_add, add_mul, sum_add_distrib]

omit [DecidableEq σ] in
theorem core_arithmetic_eq_lem_20946 (t : ℝ≥0) (w u : σ × Λ × Fin n → ℝ≥0) : sum_eq_lem_32 η (t • w) u = t * sum_eq_lem_32 η w u := by
  unfold sum_eq_lem_32; simp only [mul_sum]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]; ring

omit [DecidableEq σ] in
theorem sum_mem_lem_1064 (w u : σ × Λ × Fin n → ℝ≥0) : sum_eq_lem_32 η w u = sum_eq_lem_32 η u w := by
  unfold sum_eq_lem_32; refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_; rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun j' _ => ?_; rw [min_comm]; ring

omit [DecidableEq σ] in
theorem sum_mem_lem_2008 {ι : Type} (S : Finset ι) (w : ι → σ × Λ × Fin n → ℝ≥0) (u : σ × Λ × Fin n → ℝ≥0) :
    sum_eq_lem_32 η (∑ i ∈ S, w i) u = ∑ i ∈ S, sum_eq_lem_32 η (w i) u := by
  induction S using Finset.cons_induction with
  | empty => simp [sum_eq_lem_32]
  | cons i S hi ih => rw [sum_cons, sum_cons, core_arithmetic_eq_lem_11610, ih]

theorem core_arithmetic_prop_of_sum_lem_56 (δ : σ) (l : Λ) {m : ℕ} (hm : m ≤ n) (u : σ × Λ × Fin n → ℝ≥0) :
    sum_eq_lem_32 η (gen δ l m) u = ∑ j : Fin n, (u (δ, l, j) : ℝ) * (min m (j + 1) : ℕ) * absDef_16 η := by
  unfold sum_eq_lem_32; rw [Fintype.sum_eq_single δ fun β hβ => by simp [gen, hβ],
    Fintype.sum_eq_single l fun l' hl => by simp [gen, hl], sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [← core_arithmetic_eq_of_sum_lem_80 hm (fun k => (u (δ, l, j) : ℝ) * (min k (j + 1) : ℕ) * absDef_16 η) (by simp)]
  refine sum_congr rfl fun i _ => ?_; simp only [gen, and_self, ite_true, Nat.succ_min_succ]; push_cast; ring

theorem core_arithmetic_eq_lem_1992 (l : Λ) (j : Fin n) (u : σ × Λ × Fin n → ℝ≥0) :
    sum_eq_lem_32 η (val_exists_lem γ α l j) u = sum_eq_lem_32 η (val_exists_lem α γ l j) u - abelian_heights_eq_lem_3072 α γ u l j * absDef_16 η := by
  have step : ∀ δ, sum_eq_lem_32 η (gen δ l (j + 1)) u = sum_eq_lem_32 η (gen δ l j) u + core_arithmetic_eq_of_matrix_lem_476 (fun i => u (δ, l, i)) j * absDef_16 η := by
    intro δ; rw [core_arithmetic_prop_of_sum_lem_56 δ l (m := j + 1) j.2, core_arithmetic_prop_of_sum_lem_56 δ l j.2.le, core_arithmetic_eq_of_matrix_lem_476, NNReal.coe_sum, sum_mul, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_; by_cases h : (j : ℕ) ≤ i
    · simp only [h, ↓reduceIte]; rw [min_eq_left (by omega), min_eq_left (by omega)]
      push_cast; ring
    · simp only [h, ↓reduceIte]; rw [min_eq_right (by omega), min_eq_right (by omega)]
      simp
  rw [val_exists_lem, val_exists_lem, core_arithmetic_eq_lem_11610, core_arithmetic_eq_lem_11610, step, step, abelian_heights_eq_lem_3072]; ring

theorem core_arithmetic_eq_lem_2760 (coeff_ne_zero_of_val_lem : α ≠ γ) (l : Λ) (j : Fin n) :
    sum_eq_lem_32 η (val_exists_lem α γ l j) (val_exists_lem α γ l j) = (2 * j + 1) * absDef_16 η := by
  have up := core_arithmetic_eq_of_sum_lem_80 (m := j + 1) j.2 (fun k => (min ((j : ℕ) + 1) k : ℕ) * absDef_16 η) (by simp)
  have down := core_arithmetic_eq_of_sum_lem_80 (m := j) j.2.le (fun k => (min (j : ℕ) k : ℕ) * absDef_16 η) (by simp)
  nth_rw 1 [val_exists_lem]; rw [core_arithmetic_eq_lem_11610, core_arithmetic_prop_of_sum_lem_56 α l (m := j + 1) j.2, core_arithmetic_prop_of_sum_lem_56 γ l j.2.le]
  simp only [core_arithmetic_eq_lem_25416 coeff_ne_zero_of_val_lem, core_arithmetic_eq_lem_12022 coeff_ne_zero_of_val_lem, ite_true, mul_assoc, up, down, min_self]; push_cast; ring

omit [DecidableEq σ] in
theorem combinatorics_graph_le_lem_38 (h0 : 0 ≤ absDef_16 η) (h1 : absDef_16 η ≤ 1) (w : σ × Λ × Fin n → ℝ≥0) :
    sum_eq_lem_32 η w w ≤ (n * ∑ q, (w q : ℝ)) ^ 2 := by
  have matrix_linear_mem_lem_64 : ∑ q, (w q : ℝ) = ∑ α, ∑ l : Λ, ∑ j : Fin n, (w (α, l, j) : ℝ) := by simp only [Fintype.sum_prod_type]
  have part : ∀ α (l : Λ), ∑ j : Fin n, (w (α, l, j) : ℝ) ≤ ∑ q, (w q : ℝ) := fun α l => by
    rw [matrix_linear_mem_lem_64]; refine le_trans ?_ (single_le_sum (f := fun β => ∑ l' : Λ, ∑ j : Fin n, (w (β, l', j) : ℝ))
      (fun _ _ => by positivity) (mem_univ α))
    exact single_le_sum (f := fun l' : Λ => ∑ j : Fin n, (w (α, l', j) : ℝ)) (fun _ _ => by positivity) (mem_univ l)
  have term : ∀ α l (j j' : Fin n), (w (α, l, j) * w (α, l, j') : ℝ) * (min (j : ℕ) j' + 1) * absDef_16 η ≤
      w (α, l, j) * (n * w (α, l, j')) := fun α l j j' => by
    have artin_galois_exists_of_submodule_matrix_lem : ((min (j : ℕ) j' : ℕ) : ℝ) + 1 ≤ n := by
      have : min (j : ℕ) j' + 1 ≤ n := by have := j.2; omega
      exact_mod_cast this
    calc (w (α, l, j) * w (α, l, j') : ℝ) * (min (j : ℕ) j' + 1) * absDef_16 η ≤ (w (α, l, j) * w (α, l, j') : ℝ) * n * 1 := by
          gcongr
      _ = _ := by ring
  calc sum_eq_lem_32 η w w ≤ ∑ α, ∑ l : Λ, ∑ j : Fin n, (w (α, l, j) : ℝ) * (n * ∑ j' : Fin n, (w (α, l, j') : ℝ)) := by
        unfold sum_eq_lem_32; refine sum_le_sum fun α _ => sum_le_sum fun l _ => sum_le_sum fun j _ => ?_
        rw [mul_sum, mul_sum]; exact sum_le_sum fun j' _ => term α l j j'
    _ ≤ ∑ α, ∑ l : Λ, ∑ j : Fin n, (w (α, l, j) : ℝ) * (n * (n * ∑ q, (w q : ℝ))) := by
        refine sum_le_sum fun α _ => sum_le_sum fun l _ => sum_le_sum fun j _ => ?_
        have hn : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_of_lt j.2
        have hS : (0 : ℝ) ≤ ∑ q, (w q : ℝ) := by positivity
        gcongr; exact (part α l).trans (le_mul_of_one_le_left hS hn)
    _ = (n * ∑ q, (w q : ℝ)) ^ 2 := by
        simp only [← sum_mul, ← matrix_linear_mem_lem_64]; ring

theorem sum_le_lem_394 (l : Λ) (j : Fin n) : ∑ q, (val_exists_lem α γ l j q : ℝ) ≤ 2 := by
  have one : ∀ (δ : σ) (m : ℕ), m ≤ n → ∑ q : σ × Λ × Fin n, (gen δ l m q : ℝ) ≤ 1 := by
    intro δ m hm; have key := core_arithmetic_eq_of_sum_lem_80 hm (fun k => if k = 0 then (0 : ℝ) else 1) (by simp)
    simp only [Nat.add_one_ne_zero, ite_false, mul_one] at key
    rw [Fintype.sum_prod_type, Fintype.sum_eq_single δ fun β h => by simp [gen, h], Fintype.sum_prod_type,
      Fintype.sum_eq_single l fun l' h => by simp [gen, h]]
    simp only [gen, and_self, ite_true]; rw [key]; split_ifs <;> norm_num
  simp only [val_exists_lem, Pi.add_apply, NNReal.coe_add, sum_add_distrib]; linarith [one α (j + 1) j.2, one γ j j.2.le]

omit [Fintype σ] in
theorem core_arithmetic_prop_of_sum_lem_94 (coeff_ne_zero_of_val_lem : α ≠ γ) {a : σ × Fin n → ℝ≥0}
    (ha : IsConvexMeasureLePred8 (fun j => a (α, j)) fun j => a (γ, j)) : ∃ (b : σ × Fin n → ℝ≥0) (c : Fin n → ℝ≥0),
    (∀ j, c j ≤ 1) ∧ (∀ j, b (α, j) = b (γ, j)) ∧
    (∀ κ, mass_2 n κ (fun j => a (α, j)) - mass_2 n κ (fun j => a (γ, j)) = (∑ j, c j : ℝ) * κ) ∧
    ∀ (η : ℝ) (Λ : Finset ℝ), MatrixLinearNs2798 η Λ a =
      MatrixLinearNs2798 η Λ b + ∑ x : Λ × Fin n, c x.2 • (lo η x.1).toNNReal • val_exists_lem α γ x.1 x.2 := by
  obtain ⟨b, c, hc, hb, hb'⟩ := MvpolyPolyCoeffStruct68 ha
  refine ⟨fun q => if q.1 = α ∨ q.1 = γ then b q.2 else a q, c, hc, fun j => by simp, sum_eq_lem_906 hb hb',
    fun η Λ => ?_⟩
  have contNormDef : ∀ (l : Λ) (d : Fin n → ℝ≥0), ∑ l' : Λ, ∑ j, c j * ((lo η l').toNNReal * if l = l' then d j else 0) =
      (∑ j, c j * d j) * (lo η l).toNNReal := fun l d => by
    rw [Fintype.sum_eq_single l fun l' h => by simp [Ne.symm h], sum_mul]
    exact sum_congr rfl fun j _ => by simp only [ite_true]; ring
  funext ⟨δ, l, i⟩
  simp only [MatrixLinearNs2798, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fintype.sum_prod_type]
  by_cases hα : δ = α
  · subst hα
    simp only [core_arithmetic_eq_lem_25416 coeff_ne_zero_of_val_lem, contNormDef, true_or, ite_true, hb, add_mul]
  by_cases hγ : δ = γ
  · subst hγ
    simp only [core_arithmetic_eq_lem_12022 coeff_ne_zero_of_val_lem, contNormDef, or_true, ite_true, hb', add_mul]
  simp [core_arithmetic_eq_zero_lem_942 hα hγ, hα, hγ]

end PlacedTensorLiouville.Heights.CombinatoricsGraphNs638
