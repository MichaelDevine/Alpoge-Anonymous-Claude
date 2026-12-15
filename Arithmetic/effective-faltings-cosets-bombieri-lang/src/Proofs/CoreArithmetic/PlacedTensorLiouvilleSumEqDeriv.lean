module

public import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticEqPart15

@[expose] public section

open Finset Filter Topology

namespace PlacedTensorLiouville

set_option linter.unusedSectionVars false

variable {V V' : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (Z v)]

def sum_eq_of_has_deriv_lem {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → V → Type} (T : ∀ i, (∀ v, X i v) → ℚ)
    (z : ∀ v, Σ i, X i v) : ℚ :=
  ∑ i, if h : ∀ v, (z v).1 = i then T i fun v => h v ▸ (z v).2 else 0

variable {ι : Type} [Fintype ι] [DecidableEq ι] {W : ι → V → Type}

def IsSumEqPred8 (T : ∀ i, (∀ v, W i v) → ℚ) (i : ι) (z : ∀ v, Σ i, W i v) : ℚ :=
  if h : ∀ v, (z v).1 = i then T i fun v => h v ▸ (z v).2 else 0

theorem sum_eq_lem_1718 (T : ∀ i, (∀ v, W i v) → ℚ) : sum_eq_of_has_deriv_lem T = ∑ i, IsSumEqPred8 T i := by
  funext z
  simp only [sum_eq_of_has_deriv_lem, IsSumEqPred8, Finset.sum_apply]

theorem core_arithmetic_eq_lem_8446 (T : ∀ i, (∀ v, W i v) → ℚ) (i : ι) (x : ∀ v, W i v) :
    IsSumEqPred8 T i (fun v => ⟨i, x v⟩) = T i x :=
  dite_eq_left fun _ => rfl

theorem core_arithmetic_eq_lem_5368 {T : ∀ i, (∀ v, W i v) → ℚ} {i : ι} {z : ∀ v, Σ i, W i v} (h : IsSumEqPred8 T i z ≠ 0) (v : V) :
    (z v).1 = i := by
  by_contra core_arithmetic_eq_lem_15176
  exact h (dite_eq_right fun core_arithmetic_eq_lem_7230 => core_arithmetic_eq_lem_15176 (core_arithmetic_eq_lem_7230 v))

theorem core_arithmetic_mem_lem_684 {T : ∀ i, (∀ v, W i v) → ℚ} {i : ι} {z : ∀ v, Σ i, W i v} (h : IsSumEqPred8 T i z ≠ 0)
    (v : V) : z v ∈ Set.range (Sigma.mk (β := fun i => W i v) i) := by
  obtain rfl := core_arithmetic_eq_lem_5368 h v
  exact ⟨(z v).2, rfl⟩

theorem core_arithmetic_eq_lem_13054 [Nonempty V] (T : ∀ i, (∀ v, W i v) → ℚ) (i : ι) (x : ∀ v, W i v) :
    sum_eq_of_has_deriv_lem T (fun v => ⟨i, x v⟩) = T i x := by
  rw [sum_eq_lem_1718, Finset.sum_apply, Fintype.sum_eq_single i, core_arithmetic_eq_lem_8446]
  intro j hj
  by_contra coeff_ne_zero_of_val_lem
  exact hj (core_arithmetic_eq_lem_5368 coeff_ne_zero_of_val_lem (Classical.arbitrary V)).symm

theorem core_arithmetic_exists_lem_468 {T : ∀ i, (∀ v, W i v) → ℚ} {z : ∀ v, Σ i, W i v} (h : sum_eq_of_has_deriv_lem T z ≠ 0) :
    ∃ (i : ι) (x : ∀ v, W i v), z = fun v => ⟨i, x v⟩ := by
  rw [sum_eq_lem_1718, Finset.sum_apply] at h
  obtain ⟨i, -, hi⟩ := exists_ne_zero_of_sum_ne_zero h
  choose x hx using core_arithmetic_mem_lem_684 hi
  exact ⟨i, x, funext fun v => (hx v).symm⟩

theorem sum_eq_lem_876 [∀ i v, Fintype (W i v)] (A : ∀ v, X v → (Σ i, W i v) → ℚ) (T : ∀ i, (∀ v, W i v) → ℚ) :
    tensorLiouvilleDef_120 A (sum_eq_of_has_deriv_lem T) = ∑ i, tensorLiouvilleDef_120 (fun v x y => A v x ⟨i, y⟩) (T i) := by
  classical
  rw [sum_eq_lem_1718, sum_mem_lem_1684]
  refine sum_congr rfl fun i _ => ?_
  rw [core_arithmetic_eq_of_inj_lem_18 A (fun v => Sigma.mk (β := fun i => W i v) i) (fun _ => sigma_mk_injective)
    fun _ => core_arithmetic_mem_lem_684]
  simp only [core_arithmetic_eq_lem_8446]

end PlacedTensorLiouville
