module

public import Proofs.Topology.FilterFinsetCardEq

@[expose] public section

open Finset Filter Topology

namespace aux_sym_4249

set_option linter.unusedSectionVars false

variable {V V' : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (Z v)]

def aux_sym_3244 {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → V → Type} (T : ∀ i, (∀ v, X i v) → ℚ)
    (z : ∀ v, Σ i, X i v) : ℚ :=
  ∑ i, if h : ∀ v, (z v).1 = i then T i fun v => h v ▸ (z v).2 else 0

variable {ι : Type} [Fintype ι] [DecidableEq ι] {W : ι → V → Type}

def auxDef_2204 (T : ∀ i, (∀ v, W i v) → ℚ) (i : ι) (z : ∀ v, Σ i, W i v) : ℚ :=
  if h : ∀ v, (z v).1 = i then T i fun v => h v ▸ (z v).2 else 0

theorem sum_eq_lem_596 (T : ∀ i, (∀ v, W i v) → ℚ) : aux_sym_3244 T = ∑ i, auxDef_2204 T i := by
  funext z
  simp only [aux_sym_3244, auxDef_2204, Finset.sum_apply]

theorem aux_eq_lem_5440 (T : ∀ i, (∀ v, W i v) → ℚ) (i : ι) (x : ∀ v, W i v) :
    auxDef_2204 T i (fun v => ⟨i, x v⟩) = T i x :=
  dite_eq_left fun _ => rfl

theorem aux_eq_lem_3569 {T : ∀ i, (∀ v, W i v) → ℚ} {i : ι} {z : ∀ v, Σ i, W i v} (h : auxDef_2204 T i z ≠ 0) (v : V) :
    (z v).1 = i := by
  by_contra aux_sym_6589
  exact h (dite_eq_right fun aux_sym_3246 => aux_sym_6589 (aux_sym_3246 v))

theorem aux_mem_lem_1434 {T : ∀ i, (∀ v, W i v) → ℚ} {i : ι} {z : ∀ v, Σ i, W i v} (h : auxDef_2204 T i z ≠ 0)
    (v : V) : z v ∈ Set.range (Sigma.mk (β := fun i => W i v) i) := by
  obtain rfl := aux_eq_lem_3569 h v
  exact ⟨(z v).2, rfl⟩

theorem aux_eq_lem_8394 [Nonempty V] (T : ∀ i, (∀ v, W i v) → ℚ) (i : ι) (x : ∀ v, W i v) :
    aux_sym_3244 T (fun v => ⟨i, x v⟩) = T i x := by
  rw [sum_eq_lem_596, Finset.sum_apply, Fintype.sum_eq_single i, aux_eq_lem_5440]
  intro j hj
  by_contra aux_sym_8036
  exact hj (aux_eq_lem_3569 aux_sym_8036 (Classical.arbitrary V)).symm

theorem aux_eq_lem_5582 {T : ∀ i, (∀ v, W i v) → ℚ} {z : ∀ v, Σ i, W i v} (h : aux_sym_3244 T z ≠ 0) :
    ∃ (i : ι) (x : ∀ v, W i v), z = fun v => ⟨i, x v⟩ := by
  rw [sum_eq_lem_596, Finset.sum_apply] at h
  obtain ⟨i, -, hi⟩ := exists_ne_zero_of_sum_ne_zero h
  choose x hx using aux_mem_lem_1434 hi
  exact ⟨i, x, funext fun v => (hx v).symm⟩

theorem sum_eq_lem_309 [∀ i v, Fintype (W i v)] (A : ∀ v, X v → (Σ i, W i v) → ℚ) (T : ∀ i, (∀ v, W i v) → ℚ) :
    aux_decl_727 A (aux_sym_3244 T) = ∑ i, aux_decl_727 (fun v x y => A v x ⟨i, y⟩) (T i) := by
  classical
  rw [sum_eq_lem_596, sum_eq_of_finset_lem_136]
  refine sum_congr rfl fun i _ => ?_
  rw [aux_eq_lem_2927 A (fun v => Sigma.mk (β := fun i => W i v) i) (fun _ => sigma_mk_injective)
    fun _ => aux_mem_lem_1434]
  simp only [aux_eq_lem_5440]

end aux_sym_4249
