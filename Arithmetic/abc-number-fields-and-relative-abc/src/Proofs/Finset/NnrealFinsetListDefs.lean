module

public import Proofs.Topology.TendstoNhdsFilter4
public import Proofs.Finset.NnrealFinsetListEqZero

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
open aux_sym_10020
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K}

inductive Span (S : M.F → M.F → Prop) : M.F → M.F → Prop
  | gen {x y} : S x y → Span S x y
  | zero : Span S 0 0
  | smul (c : ℝ≥0) {x y} : Span S x y → Span S (c • x) (c • y)
  | box {x y x' y'} : Span S x y → Span S x' y' → Span S (x ⊞₂ x') (y ⊞₂ y')

structure AuxNs6542 (Ξ h_step_14826 : M.F) (ℬ : Set M.F) (S : M.F → M.F → Prop) : Prop where
  aux_sym_2786 : aux_sym_6440.aux_sym_9799 Ξ h_step_14826
  flat : AuxNs938 ℬ
  aux_sym_10934 : ∀ y ∈ ℬ, aux_sym_6440.AuxNs5301 Ξ h_step_14826 y
  mem : ∀ x y, S x y → y ∈ ℬ
  aux_sym_3679 : ∀ x y, S x y → aux_sym_7087 Ξ x y
  ge : ∀ x y x' y', S x y → S x' y' → aux_sym_6129 y y' ≤ aux_sym_6129 x x'

variable {Ξ h_step_14826 : M.F} {ℬ : Set M.F} {S : M.F → M.F → Prop} {x y x' y' : M.F}

theorem Span.aux_sym_4518 {σ : Type} {s : Finset σ} {u v : σ → M.F} (h : ∀ i ∈ s, Span S (u i) (v i)) :
    Span S (aux_sym_4518 s u) (aux_sym_4518 s v) := by
  have list : ∀ l : List σ, (∀ i ∈ l, Span S (u i) (v i)) →
      Span S ((l.map u).foldr (· ⊞₂ ·) 0) ((l.map v).foldr (· ⊞₂ ·) 0) := fun l hl => by
    induction l with
    | nil => exact .zero
    | cons a l ih => exact .box (hl a List.mem_cons_self) (ih fun i hi => hl i (List.mem_cons_of_mem a hi))
  exact list _ fun i hi => h i (Finset.mem_toList.1 hi)

theorem Span.aux_sym_10355 {𝒦 : Set M.F} (h_step_11735 : AuxNs5943 𝒦) (hS : ∀ x y, S x y → x ∈ 𝒦) (h : Span S x y) : x ∈ 𝒦 := by
  induction h with
  | gen h => exact hS _ _ h
  | zero => exact h_step_11735.zero
  | smul c _ ih => exact h_step_11735.smul c _ ih
  | box _ _ ih ih' => exact h_step_11735.box _ ih _ ih'

namespace AuxNs6542
variable (G : AuxNs6542 Ξ h_step_14826 ℬ S)
include G

theorem aux_lem_4523 (h : Span S x y) : y ∈ ℬ := by
  induction h with
  | gen h => exact G.mem _ _ h
  | zero => exact G.flat.zero
  | smul c _ ih => exact G.flat.smul c _ ih
  | box _ _ ih ih' => exact G.flat.box _ ih _ ih'

private theorem aux_le_lem_8610 {u v : M.F} (aux_sym_6589 : v ∈ ℬ) (huv : ∀ x y, S x y → aux_sym_6129 v y ≤ aux_sym_6129 u x) (h : Span S x y) :
    aux_sym_6129 v y ≤ aux_sym_6129 u x := by
  induction h with
  | gen h => exact huv _ _ h
  | zero => simp
  | smul c _ ih => rw [eq_of_nnreal_lem_359, eq_of_nnreal_lem_359]; exact mul_le_mul_of_nonneg_left ih c.2
  | box h h' ih ih' =>
    rw [G.flat.add _ (G.aux_lem_4523 h) _ (G.aux_lem_4523 h') v aux_sym_6589]
    exact (add_le_add ih ih').trans (aux_lem_27896 _ _ _)

theorem aux_le_lem_4540 (h : Span S x y) (h' : Span S x' y') : aux_sym_6129 y y' ≤ aux_sym_6129 x x' :=
  G.aux_le_lem_8610 (G.aux_lem_4523 h) (fun a b hab => by
    rw [aux_sym_876 y, aux_sym_876 x]
    exact G.aux_le_lem_8610 (G.mem a b hab) (fun c d hcd => G.ge a b c d hab hcd) h) h'

theorem aux_lem_29589 (h : Span S x y) : aux_sym_7087 Ξ x y := by
  induction h with
  | gen h => exact G.aux_sym_3679 _ _ h
  | zero => exact aux_sym_7087.aux_sym_169 Ξ 0
  | smul c _ ih => exact ih.smul c
  | box h h' ih ih' =>
    exact (aux_le_lem_9550 G.aux_sym_2786 (G.aux_sym_10934 _ (G.aux_lem_4523 h)) (G.aux_sym_10934 _ (G.aux_lem_4523 h')) ih ih').2 (G.aux_le_lem_4540 h h')

theorem aux_eq_lem_5742 (h : Span S x y) (h' : Span S x' y') : aux_sym_6129 x x' = aux_sym_6129 y y' :=
  le_antisymm (aux_le_lem_9550 G.aux_sym_2786 (G.aux_sym_10934 _ (G.aux_lem_4523 h)) (G.aux_sym_10934 _ (G.aux_lem_4523 h')) (G.aux_lem_29589 h) (G.aux_lem_29589 h')).1
    (G.aux_le_lem_4540 h h')

theorem aux_eq_lem_950 (h : Span S x y) (h' : Span S x' y) : x = x' := by
  refine dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 ?_)
  rw [dist_lem, ← aux_sym_2604, ← aux_sym_2604, G.aux_eq_lem_5742 h h, G.aux_eq_lem_5742 h' h', G.aux_eq_lem_5742 h h']
  ring

theorem aux_exists_lem_135 : AuxNs938 {x | ∃ y, Span S x y} where
  zero := ⟨0, .zero⟩
  smul := fun c _ ⟨_, h⟩ => ⟨_, h.smul c⟩
  box := fun _ ⟨_, h⟩ _ ⟨_, h'⟩ => ⟨_, h.box h'⟩
  add := fun _ ⟨_, h⟩ _ ⟨_, h'⟩ _ ⟨_, hz⟩ => by
    rw [G.aux_eq_lem_5742 hz (h.box h'), G.aux_eq_lem_5742 hz h, G.aux_eq_lem_5742 hz h',
      G.flat.add _ (G.aux_lem_4523 h) _ (G.aux_lem_4523 h') _ (G.aux_lem_4523 hz)]
end AuxNs6542

end aux_sym_4249.aux_sym_1256
