import Mathlib
import Proofs.Convex.ConvexIntermediateFieldMatrix
import Proofs.Matrix.MatrixFinsetCardEq5
set_option autoImplicit false
namespace aux_sym_6671.Lie
open Matrix

section
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem of_matrix_lem_157 {A : Matrix ι ι ℤ} {ϖ m : ι → ℤ} (h : aux_decl_482 A ϖ m) (i : ι) (m' : ι → ℤ)
    (e : m + Pi.single i ((ϖ - m ᵥ* A) i) = m') : aux_decl_482 A ϖ m' := e ▸ aux_decl_482.s m i h

theorem of_matrix_lem_265 (A : Matrix ι ι ℤ) (i : ι) : AuxNs153 A (Pi.single i 1) :=
  ⟨i, 0, aux_decl_482.z, by simp⟩

theorem of_matrix_lem_173 {M : Matrix ι ι ℤ} {X : Matrix κ κ ℤ} (e : ι ≃ κ) (hX : ∀ a b, X (e a) (e b) = M a b)
    {ϖ m : ι → ℤ} (h : aux_decl_482 M ϖ m) : aux_decl_482 X (ϖ ∘ e.symm) (m ∘ e.symm) := by
  induction h with
  | z => exact aux_decl_482.z
  | s m i h ih =>
    have aux_sym_6589 : ∀ j, ((m ∘ e.symm) ᵥ* X) (e j) = (m ᵥ* M) j := by
      intro j
      simp only [vecMul, dotProduct, Function.comp_apply]
      rw [← e.sum_comp]
      simp [hX]
    have key : (m + Pi.single i ((ϖ - m ᵥ* M) i)) ∘ e.symm
        = m ∘ e.symm + Pi.single (e i) ((ϖ ∘ e.symm - (m ∘ e.symm) ᵥ* X) (e i)) := by
      funext a
      obtain ⟨j, rfl⟩ := e.surjective a
      by_cases hj : j = i
      · subst hj; simp [aux_sym_6589]
      · simp [Pi.single_apply, hj, e.injective.ne hj]
    rw [key]; exact aux_decl_482.s _ _ ih

theorem of_matrix_lem_278 {M : Matrix ι ι ℤ} {X : Matrix κ κ ℤ} (e : ι ≃ κ) (hX : ∀ a b, X (e a) (e b) = M a b)
    {v : ι → ℤ} (h : AuxNs153 M v) : AuxNs153 X (v ∘ e.symm) := by
  obtain ⟨i, m, hm, rfl⟩ := h
  refine ⟨e i, m ∘ e.symm, ?_, ?_⟩
  · have h1 := of_matrix_lem_173 e hX hm
    have h2 : M i ∘ e.symm = X (e i) := by
      funext a; obtain ⟨j, rfl⟩ := e.surjective a; simp [hX]
    rwa [h2] at h1
  · funext a; obtain ⟨j, rfl⟩ := e.surjective a
    by_cases hj : j = i
    · subst hj; simp
    · simp [Pi.single_apply, hj, e.injective.ne hj]

theorem aux_eq_lem_8390 (e : ι ≃ κ) (v μ : κ → ℤ) : (v ∘ e) ⬝ᵥ (μ ∘ e) = v ⬝ᵥ μ := by
  simp only [dotProduct, Function.comp_apply]
  exact e.sum_comp (fun a => v a * μ a)

theorem of_matrix_lem_167 {M : Matrix ι ι ℤ} {X : Matrix κ κ ℤ} (e : ι ≃ κ) (hX : ∀ a b, X (e a) (e b) = M a b)
    {μ : κ → ℤ} (h : auxDef_4564 X μ) : auxDef_4564 M (μ ∘ e) := by
  intro v aux_sym_6589
  have h1 := h _ (of_matrix_lem_278 e hX aux_sym_6589)
  have h2 : (v ∘ e.symm) ⬝ᵥ μ = v ⬝ᵥ (μ ∘ e) := by
    rw [← aux_eq_lem_8390 e (v ∘ e.symm) μ]; simp [Function.comp_def]
  rwa [h2] at h1

theorem of_matrix_nhds_lem {M : Matrix ι ι ℤ} {X : Matrix κ κ ℤ} (e : ι ≃ κ) (hX : ∀ a b, X (e a) (e b) = M a b)
    {𝓜 : Set (ι → ℤ)} {𝓝 : Set (κ → ℤ)} (h_step_16069 : ∀ μ ∈ 𝓜, μ ∘ e.symm ∈ 𝓝) (h : Ab X 𝓝) : Ab M 𝓜 := by
  obtain ⟨ϖ, ⟨h0, hW⟩, hT⟩ := h
  refine ⟨ϖ ∘ e, ⟨?_, ?_⟩, ?_⟩
  · intro hz; apply h0; funext a
    simpa using congrFun hz (e.symm a)
  · exact of_matrix_lem_167 e (fun a b => by simp [hX]) hW
  · intro μ hμ m m' hm hm'
    have e1 : (ϖ ∘ e) ∘ e.symm = ϖ := by funext a; simp
    have h1 := of_matrix_lem_173 e hX hm
    have h2 := of_matrix_lem_173 e hX hm'
    rw [e1] at h1 h2
    have t := hT _ (h_step_16069 μ hμ) _ _ h1 h2
    have e2 : (m ∘ e.symm - m' ∘ e.symm) ⬝ᵥ (μ ∘ e.symm) = (m - m') ⬝ᵥ μ := by
      rw [← aux_eq_lem_8390 e.symm (m - m') μ]; rfl
    rwa [e2] at t
end

open CartanMatrix

theorem aux_eq_zero_lem_753 (μ : Fin 2 → ℤ) (h : auxDef_4564 G₂ μ) : μ = 0 := by
  have s0 := h _ (of_matrix_lem_265 G₂ 0)
  have s1 := h _ (of_matrix_lem_265 G₂ 1)
  have aux_sym_6612 := h ![2, 3] ⟨0, ![-1, -3], of_matrix_lem_157 (of_matrix_lem_157 (aux_decl_482.z) 1 ![0, -3] (by decide)) 0 ![-1, -3] (by decide), by decide⟩
  have r1 := h ![1, 3] ⟨0, ![0, -3], of_matrix_lem_157 (aux_decl_482.z) 1 ![0, -3] (by decide), by decide⟩
  simp only [dotProduct, Fin.sum_univ_succ, Fin.sum_univ_zero, abs_le] at s0 s1 aux_sym_6612 r1
  simp at s0 s1 aux_sym_6612 r1
  obtain ⟨z0, aux_sym_7014⟩ : μ 0 = 0 ∧ μ 1 = 0 := by
    rcases (show μ 0 = -1 ∨ μ 0 = 0 ∨ μ 0 = 1 by omega) with aux_sym_3389 | aux_sym_3389 | aux_sym_3389 <;>
    rcases (show μ 1 = -1 ∨ μ 1 = 0 ∨ μ 1 = 1 by omega) with aux_sym_8407 | aux_sym_8407 | aux_sym_8407 <;>
    omega
  funext j
  fin_cases j <;> simp [z0, aux_sym_7014]

theorem aux_eq_zero_lem_657 (μ : Fin 4 → ℤ) (h : auxDef_4564 F₄ μ) : μ = 0 := by
  have s0 := h _ (of_matrix_lem_265 F₄ 0)
  have s1 := h _ (of_matrix_lem_265 F₄ 1)
  have s2 := h _ (of_matrix_lem_265 F₄ 2)
  have aux_sym_7098 := h _ (of_matrix_lem_265 F₄ 3)
  have aux_sym_6612 := h ![1, 3, 4, 2] ⟨0, ![0, -3, -4, -2], of_matrix_lem_157 (of_matrix_lem_157 (of_matrix_lem_157 (of_matrix_lem_157 (of_matrix_lem_157 (of_matrix_lem_157 (aux_decl_482.z) 1 ![0, -1, 0, 0] (by decide)) 2 ![0, -1, -2, 0] (by decide)) 1 ![0, -2, -2, 0] (by decide)) 3 ![0, -2, -2, -2] (by decide)) 2 ![0, -2, -4, -2] (by decide)) 1 ![0, -3, -4, -2] (by decide), by decide⟩
  have r1 := h ![2, 3, 4, 2] ⟨0, ![-1, -3, -4, -2], of_matrix_lem_157 (of_matrix_lem_157 (of_matrix_lem_157 (of_matrix_lem_157 (of_matrix_lem_157 (of_matrix_lem_157 (of_matrix_lem_157 (aux_decl_482.z) 1 ![0, -1, 0, 0] (by decide)) 2 ![0, -1, -2, 0] (by decide)) 1 ![0, -2, -2, 0] (by decide)) 3 ![0, -2, -2, -2] (by decide)) 2 ![0, -2, -4, -2] (by decide)) 1 ![0, -3, -4, -2] (by decide)) 0 ![-1, -3, -4, -2] (by decide), by decide⟩
  have r2 := h ![1, 2, 4, 2] ⟨0, ![0, -2, -4, -2], of_matrix_lem_157 (of_matrix_lem_157 (of_matrix_lem_157 (of_matrix_lem_157 (of_matrix_lem_157 (aux_decl_482.z) 1 ![0, -1, 0, 0] (by decide)) 2 ![0, -1, -2, 0] (by decide)) 1 ![0, -2, -2, 0] (by decide)) 3 ![0, -2, -2, -2] (by decide)) 2 ![0, -2, -4, -2] (by decide), by decide⟩
  have aux_sym_1252 := h ![1, 2, 2, 2] ⟨0, ![0, -2, -2, -2], of_matrix_lem_157 (of_matrix_lem_157 (of_matrix_lem_157 (of_matrix_lem_157 (aux_decl_482.z) 1 ![0, -1, 0, 0] (by decide)) 2 ![0, -1, -2, 0] (by decide)) 1 ![0, -2, -2, 0] (by decide)) 3 ![0, -2, -2, -2] (by decide), by decide⟩
  have aux_sym_8663 := h ![1, 1, 2, 2] ⟨0, ![0, -1, -2, -2], of_matrix_lem_157 (of_matrix_lem_157 (of_matrix_lem_157 (aux_decl_482.z) 1 ![0, -1, 0, 0] (by decide)) 2 ![0, -1, -2, 0] (by decide)) 3 ![0, -1, -2, -2] (by decide), by decide⟩
  have aux_sym_1726 := h ![0, 1, 2, 2] ⟨1, ![0, 0, -2, -2], of_matrix_lem_157 (of_matrix_lem_157 (aux_decl_482.z) 2 ![0, 0, -2, 0] (by decide)) 3 ![0, 0, -2, -2] (by decide), by decide⟩
  have aux_sym_9842 := h ![1, 2, 2, 0] ⟨0, ![0, -2, -2, 0], of_matrix_lem_157 (of_matrix_lem_157 (of_matrix_lem_157 (aux_decl_482.z) 1 ![0, -1, 0, 0] (by decide)) 2 ![0, -1, -2, 0] (by decide)) 1 ![0, -2, -2, 0] (by decide), by decide⟩
  have aux_sym_6830 := h ![1, 1, 2, 0] ⟨0, ![0, -1, -2, 0], of_matrix_lem_157 (of_matrix_lem_157 (aux_decl_482.z) 1 ![0, -1, 0, 0] (by decide)) 2 ![0, -1, -2, 0] (by decide), by decide⟩
  have aux_sym_10713 := h ![0, 1, 2, 0] ⟨1, ![0, 0, -2, 0], of_matrix_lem_157 (aux_decl_482.z) 2 ![0, 0, -2, 0] (by decide), by decide⟩
  have h_step_47472 := h ![1, 1, 0, 0] ⟨0, ![0, -1, 0, 0], of_matrix_lem_157 (aux_decl_482.z) 1 ![0, -1, 0, 0] (by decide), by decide⟩
  simp only [dotProduct, Fin.sum_univ_succ, Fin.sum_univ_zero, abs_le] at s0 s1 s2 aux_sym_7098 aux_sym_6612 r1 r2 aux_sym_1252 aux_sym_8663 aux_sym_1726 aux_sym_9842 aux_sym_6830 aux_sym_10713 h_step_47472
  simp at s0 s1 s2 aux_sym_7098 aux_sym_6612 r1 r2 aux_sym_1252 aux_sym_8663 aux_sym_1726 aux_sym_9842 aux_sym_6830 aux_sym_10713 h_step_47472
  obtain ⟨z0, aux_sym_7014, aux_sym_619, aux_sym_2634⟩ : μ 0 = 0 ∧ μ 1 = 0 ∧ μ 2 = 0 ∧ μ 3 = 0 := by
    rcases (show μ 0 = -1 ∨ μ 0 = 0 ∨ μ 0 = 1 by omega) with aux_sym_3389 | aux_sym_3389 | aux_sym_3389 <;>
    rcases (show μ 1 = -1 ∨ μ 1 = 0 ∨ μ 1 = 1 by omega) with aux_sym_8407 | aux_sym_8407 | aux_sym_8407 <;>
    rcases (show μ 2 = -1 ∨ μ 2 = 0 ∨ μ 2 = 1 by omega) with aux_sym_6691 | aux_sym_6691 | aux_sym_6691 <;>
    rcases (show μ 3 = -1 ∨ μ 3 = 0 ∨ μ 3 = 1 by omega) with aux_sym_5404 | aux_sym_5404 | aux_sym_5404 <;>
    omega
  funext j
  fin_cases j <;> simp [z0, aux_sym_7014, aux_sym_619, aux_sym_2634]

section aux_sym_9778
open CartanMatrix

theorem eq_of_matrix_lem_654 {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℤ) (i : ι) :
    Pi.single i 1 ᵥ* M = M i := by
  funext j; simp [vecMul, dotProduct, Pi.single_apply]

theorem of_matrix_lem_359 {ι : Type} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℤ} {v : ι → ℤ}
    (h : AuxNs153 M v) (k : ι) : AuxNs153 M (v - Pi.single k ((v ᵥ* M) k)) := by
  obtain ⟨i, m, hm, rfl⟩ := h
  refine ⟨i, _, aux_decl_482.s m k hm, ?_⟩
  rw [sub_vecMul, eq_of_matrix_lem_654, sub_sub]

def aux_sym_10387 {N : ℕ} (v : Fin N → ℤ) (p : ℕ) : ℤ := if h : p < N then v ⟨p, h⟩ else 0

theorem aux_sym_7897 {N : ℕ} (v : Fin N → ℤ) (j : Fin N) : v j = aux_sym_10387 v j.val := by
  simp [aux_sym_10387, j.isLt]

theorem sum_eq_lem_618 {N : ℕ} (v : Fin N → ℤ) (p : ℕ) :
    ∑ j : Fin N, (if j.val = p then v j else 0) = aux_sym_10387 v p := by
  unfold aux_sym_10387
  split_ifs with h
  · rw [Finset.sum_eq_single_of_mem ⟨p, h⟩ (Finset.mem_univ _)]
    · simp
    · intro b _ hb; simp only [ite_eq_right_iff]; intro hb'; exact absurd (Fin.ext hb') hb
  · apply Finset.sum_eq_zero; intro j _; have := j.isLt
    simp only [ite_eq_right_iff]; intro hj; omega

theorem aux_eq_lem_5729 {N : ℕ} (v : Fin N → ℤ) (k : Fin N) (c : ℤ) (p : ℕ) :
    aux_sym_10387 (v - Pi.single k c) p = aux_sym_10387 v p - if p = k.val then c else 0 := by
  have hk := k.isLt
  unfold aux_sym_10387
  by_cases h1 : p < N
  · simp [h1, Pi.single_apply, Fin.ext_iff]
  · simp only [h1, dite_false]; rw [if_neg (by omega)]; simp

theorem aux_eq_lem_15211 {N : ℕ} (v : Fin N → ℤ) (k : Fin N) (c : ℤ) (p : ℕ) :
    aux_sym_10387 (v + Pi.single k c) p = aux_sym_10387 v p + if p = k.val then c else 0 := by
  have hk := k.isLt
  unfold aux_sym_10387
  by_cases h1 : p < N
  · simp [h1, Pi.single_apply, Fin.ext_iff]
  · simp only [h1, dite_false]; rw [if_neg (by omega)]; simp

theorem aux_le_lem_4917 {N : ℕ} (s : ℤ) (a b p : ℕ) :
    aux_sym_10387 (fun j : Fin N => if a ≤ j.val ∧ j.val < b then s else 0) p
      = if a ≤ p ∧ p < b ∧ p < N then s else 0 := by
  unfold aux_sym_10387; by_cases h : p < N <;> simp [h]

theorem aux_lt_lem_607 {N : ℕ} (v : Fin N → ℤ) (k : Fin N) :
    (v ᵥ* A N) k = 2 * aux_sym_10387 v k.val - (if 0 < k.val then aux_sym_10387 v (k.val - 1) else 0)
      - aux_sym_10387 v (k.val + 1) := by
  have e : (v ᵥ* A N) k = ∑ j : Fin N, (2 * (if j.val = k.val then v j else 0)
      - (if 0 < k.val then (if j.val = k.val - 1 then v j else 0) else 0)
      - (if j.val = k.val + 1 then v j else 0)) := by
    simp only [vecMul, dotProduct]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [A, of_apply, Fin.ext_iff]
    split_ifs <;> omega
  have e2 : (∑ j : Fin N, (if 0 < k.val then (if j.val = k.val - 1 then v j else 0) else 0))
      = (if 0 < k.val then aux_sym_10387 v (k.val - 1) else 0) := by
    by_cases h : 0 < k.val <;> simp [h, sum_eq_lem_618]
  rw [e, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_eq_lem_618, sum_eq_lem_618, e2]

def auxDef_11041 (N : ℕ) (x : ℕ → ℤ) : Prop := ∃ a b : ℕ, ∃ s : ℤ, a < b ∧ b ≤ N ∧ (s = 1 ∨ s = -1) ∧
  ∀ p, x p = if a ≤ p ∧ p < b then s else 0

theorem aux_lt_lem_993 {N : ℕ} {x : ℕ → ℤ} (h : auxDef_11041 N x) (k : ℕ) (hk : k < N) :
    auxDef_11041 N (fun p => x p - if p = k then 2 * x k - (if 0 < k then x (k - 1) else 0) - x (k + 1) else 0) := by
  obtain ⟨a, b, s, hab, h_step_20824, hs, hx⟩ := h
  simp only [hx]
  by_cases c1 : k + 1 = a
  · exact ⟨a - 1, b, s, by omega, h_step_20824, hs, fun p => by dsimp only; split_ifs <;> omega⟩
  by_cases c2 : k = b
  · exact ⟨a, b + 1, s, by omega, by omega, hs, fun p => by dsimp only; split_ifs <;> omega⟩
  by_cases aux_sym_10146 : k = a ∧ k + 1 = b
  · exact ⟨a, b, -s, hab, h_step_20824, by omega, fun p => by dsimp only; split_ifs <;> omega⟩
  by_cases aux_sym_10046 : k = a
  · exact ⟨a + 1, b, s, by omega, h_step_20824, hs, fun p => by dsimp only; split_ifs <;> omega⟩
  by_cases aux_sym_4544 : k + 1 = b
  · exact ⟨a, b - 1, s, by omega, by omega, hs, fun p => by dsimp only; split_ifs <;> omega⟩
  · exact ⟨a, b, s, hab, h_step_20824, hs, fun p => by dsimp only; split_ifs <;> omega⟩

theorem aux_lem_11351 {N : ℕ} {v : Fin N → ℤ} (h : AuxNs153 (A N) v) : auxDef_11041 N (aux_sym_10387 v) := by
  obtain ⟨i, m, hm, rfl⟩ := h
  induction hm with
  | z =>
    have := i.isLt
    refine ⟨i.val, i.val + 1, 1, by omega, by omega, by omega, fun p => ?_⟩
    unfold aux_sym_10387
    by_cases h1 : p < N <;> simp [h1, Pi.single_apply, Fin.ext_iff] <;> (try split_ifs) <;> omega
  | s m k hm ih =>
    have e1 : A N i - m ᵥ* A N = (Pi.single i 1 - m) ᵥ* A N := by rw [sub_vecMul, eq_of_matrix_lem_654]
    rw [e1, ← sub_sub]
    have := aux_lt_lem_993 ih k.val k.isLt
    convert this using 1; funext p; rw [aux_eq_lem_5729, aux_lt_lem_607]

def auxDef_2718 (N : ℕ) (y : ℕ → ℤ) : Prop := ∃ b ≤ N, ∀ p, y p = if p < b then 1 else 0

theorem aux_eq_zero_lem_687 {N : ℕ} {y : ℕ → ℤ} (h : auxDef_2718 N y) (k : ℕ) (hk : k < N) :
    auxDef_2718 N (fun p => y p + if p = k then ((if k = 0 then 1 else 0)
      - (2 * y k - (if 0 < k then y (k - 1) else 0) - y (k + 1))) else 0) := by
  obtain ⟨b, hb, hy⟩ := h
  simp only [hy]
  by_cases c1 : k = b
  · exact ⟨b + 1, by omega, fun p => by dsimp only; split_ifs <;> omega⟩
  by_cases c2 : k + 1 = b
  · exact ⟨b - 1, by omega, fun p => by dsimp only; split_ifs <;> omega⟩
  · exact ⟨b, hb, fun p => by dsimp only; split_ifs <;> omega⟩

theorem aux_lem_15964 {N : ℕ} {m : Fin N → ℤ}
    (h : aux_decl_482 (A N) (fun j : Fin N => if j.val = 0 then 1 else 0) m) : auxDef_2718 N (aux_sym_10387 m) := by
  induction h with
  | z => exact ⟨0, by omega, fun p => by simp [aux_sym_10387]⟩
  | s m k hm ih =>
    have := aux_eq_zero_lem_687 ih k.val k.isLt
    convert this using 1; funext p
    simp only [aux_eq_lem_15211, Pi.sub_apply, aux_lt_lem_607]

theorem aux_le_lem_2019 {N : ℕ} (a : ℕ) : ∀ d : ℕ, a + 1 + d ≤ N →
    AuxNs153 (A N) (fun j : Fin N => if a ≤ j.val ∧ j.val < a + 1 + d then 1 else 0)
  | 0, hN => by
    have := of_matrix_lem_265 (A N) ⟨a, by omega⟩
    convert this using 1; funext j
    simp only [Pi.single_apply, Fin.ext_iff, Fin.val_mk]; split_ifs <;> omega
  | d + 1, hN => by
    have := of_matrix_lem_359 (aux_le_lem_2019 (N := N) a d (by omega)) ⟨a + 1 + d, by omega⟩
    convert this using 1; funext j
    rw [Pi.sub_apply, aux_lt_lem_607]
    simp only [aux_le_lem_4917, Pi.single_apply, Fin.ext_iff, Fin.val_mk]
    split_ifs <;> omega

theorem aux_le_lem_2174 {N : ℕ} (a b : ℕ) (hab : a < b) (hb : b ≤ N) :
    AuxNs153 (A N) (fun j : Fin N => if a ≤ j.val ∧ j.val < b then 1 else 0) := by
  obtain ⟨d, rfl⟩ : ∃ d, b = a + 1 + d := ⟨b - a - 1, by omega⟩
  exact aux_le_lem_2019 a d hb

theorem aux_lem_5085 (N : ℕ) (hN : 0 < N) (𝓜 : Set (Fin N → ℤ)) (h_step_55611 : ∀ μ ∈ 𝓜, auxDef_4564 (A N) μ) :
    Ab (A N) 𝓜 := by
  refine ⟨fun j => if j.val = 0 then 1 else 0, ⟨?_, ?_⟩, ?_⟩
  · intro h; have := congrFun h ⟨0, hN⟩; simp at this
  · rw [A_transpose]
    intro v aux_sym_6589
    obtain ⟨a, b, s, hab, h_step_20824, hs, hx⟩ := aux_lem_11351 aux_sym_6589
    simp only [dotProduct, mul_ite, mul_one, mul_zero]
    rw [sum_eq_lem_618, hx, abs_le]; split_ifs <;> omega
  · intro μ hμ m m' hm hm'
    obtain ⟨b, hb, hx⟩ := aux_lem_15964 hm
    obtain ⟨b', hb', hx'⟩ := aux_lem_15964 hm'
    have hM := h_step_55611 μ hμ
    rcases lt_trichotomy b' b with hlt | heq | hgt
    · have e : m - m' = fun j : Fin N => if b' ≤ j.val ∧ j.val < b then 1 else 0 := by
        funext j; rw [Pi.sub_apply, aux_sym_7897 m, aux_sym_7897 m', hx, hx']; split_ifs <;> omega
      rw [e]; exact (le_abs_self _).trans (hM _ (aux_le_lem_2174 b' b hlt hb))
    · subst heq
      have e : m - m' = 0 := by
        funext j; rw [Pi.sub_apply, aux_sym_7897 m, aux_sym_7897 m', hx, hx']; simp
      rw [e, zero_dotProduct]; norm_num
    · have e : m - m' = -(fun j : Fin N => if b ≤ j.val ∧ j.val < b' then 1 else 0) := by
        funext j; rw [Pi.sub_apply, Pi.neg_apply, aux_sym_7897 m, aux_sym_7897 m', hx, hx']
        split_ifs <;> omega
      rw [e, neg_dotProduct]; exact (neg_le_abs _).trans (hM _ (aux_le_lem_2174 b b' hgt hb'))

end aux_sym_9778

section aux_sym_8464
open CartanMatrix

theorem aux_lt_lem_583 {N : ℕ} (f : ℕ → ℤ) (p : ℕ) :
    aux_sym_10387 (fun j : Fin N => f j.val) p = if p < N then f p else 0 := by
  unfold aux_sym_10387; split_ifs <;> rfl

theorem aux_lt_lem_478 {N : ℕ} (v : Fin N → ℤ) (k : Fin N) :
    (v ᵥ* C N) k = 2 * aux_sym_10387 v k.val - (if 0 < k.val then aux_sym_10387 v (k.val - 1) else 0)
      - (if k.val + 2 = N then 2 * aux_sym_10387 v (k.val + 1) else aux_sym_10387 v (k.val + 1)) := by
  have hk := k.isLt
  have e : (v ᵥ* C N) k = ∑ j : Fin N, (2 * (if j.val = k.val then v j else 0)
      - (if 0 < k.val then (if j.val = k.val - 1 then v j else 0) else 0)
      - (if k.val + 2 = N then 2 else 1) * (if j.val = k.val + 1 then v j else 0)) := by
    simp only [vecMul, dotProduct]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj := j.isLt
    simp only [C, of_apply, Fin.ext_iff]
    split_ifs <;> omega
  have e2 : (∑ j : Fin N, (if 0 < k.val then (if j.val = k.val - 1 then v j else 0) else 0))
      = (if 0 < k.val then aux_sym_10387 v (k.val - 1) else 0) := by
    by_cases h : 0 < k.val <;> simp [h, sum_eq_lem_618]
  rw [e, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    sum_eq_lem_618, sum_eq_lem_618, e2]
  split_ifs <;> ring

theorem aux_lt_lem_1178 {N : ℕ} (v : Fin N → ℤ) (k : Fin N) :
    (v ᵥ* B N) k = 2 * aux_sym_10387 v k.val
      - (if 0 < k.val then (if k.val + 1 = N then 2 * aux_sym_10387 v (k.val - 1) else aux_sym_10387 v (k.val - 1)) else 0)
      - aux_sym_10387 v (k.val + 1) := by
  have hk := k.isLt
  have e : (v ᵥ* B N) k = ∑ j : Fin N, (2 * (if j.val = k.val then v j else 0)
      - (if 0 < k.val then (if k.val + 1 = N then 2 else 1) * (if j.val = k.val - 1 then v j else 0) else 0)
      - (if j.val = k.val + 1 then v j else 0)) := by
    simp only [vecMul, dotProduct]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj := j.isLt
    simp only [B, of_apply, Fin.ext_iff]
    split_ifs <;> omega
  have e2 : (∑ j : Fin N, (if 0 < k.val then (if k.val + 1 = N then 2 else 1) * (if j.val = k.val - 1 then v j else 0) else 0))
      = (if 0 < k.val then (if k.val + 1 = N then 2 * aux_sym_10387 v (k.val - 1) else aux_sym_10387 v (k.val - 1)) else 0) := by
    by_cases h : 0 < k.val
    · simp only [h, if_true]; rw [← Finset.mul_sum, sum_eq_lem_618]; split_ifs <;> ring
    · simp [h]
  rw [e, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_eq_lem_618, sum_eq_lem_618, e2]

theorem of_matrix_lem_313 {N : ℕ} {X : Matrix (Fin N) (Fin N) ℤ} {f g : ℕ → ℤ}
    (h : AuxNs153 X (fun j : Fin N => f j.val)) (k : Fin N)
    (e : (fun j : Fin N => g j.val) = (fun j : Fin N => f j.val) - Pi.single k (((fun j : Fin N => f j.val) ᵥ* X) k)) :
    AuxNs153 X (fun j : Fin N => g j.val) := e ▸ of_matrix_lem_359 h k

def auxDef_6573 (N : ℕ) (y : ℕ → ℤ) : Prop := (∀ p, N ≤ p → y p = 0) ∧
  ∀ p < N, -1 ≤ y p - (if 0 < p then y (p - 1) else 0) ∧ y p - (if 0 < p then y (p - 1) else 0) ≤ 1

theorem aux_lt_lem_635 {N : ℕ} {y : ℕ → ℤ} (h : auxDef_6573 N y) (k : ℕ) (hk : k < N) :
    auxDef_6573 N (fun p => y p - if p = k then 2 * y k
      - (if 0 < k then (if k + 1 = N then 2 * y (k - 1) else y (k - 1)) else 0) - y (k + 1) else 0) := by
  obtain ⟨hz, hd⟩ := h
  refine ⟨fun p hp => ?_, fun p hp => ?_⟩
  · dsimp only; rw [hz p hp, if_neg (by omega)]; ring
  · dsimp only
    have h2 := hd k hk
    by_cases c1 : p = k
    · subst c1
      by_cases aux_sym_6640 : p + 1 < N
      · have h3 := hd (p + 1) aux_sym_6640
        simp only [Nat.add_sub_cancel, show 0 < p + 1 from by omega, if_true] at h3
        split_ifs at h2 ⊢ <;> omega
      · have h4 := hz (p + 1) (by omega)
        rw [h4]; split_ifs at h2 ⊢ <;> omega
    by_cases c2 : p = k + 1
    · subst c2
      simp only [Nat.add_sub_cancel, show 0 < k + 1 from by omega, if_true]
      split_ifs at h2 ⊢ <;> omega
    · have h1 := hd p hp
      rw [if_neg c1]
      by_cases c0 : 0 < p
      · rw [if_pos c0, if_neg (show p - 1 ≠ k by omega)]; rw [if_pos c0] at h1; omega
      · rw [if_neg c0]; rw [if_neg c0] at h1; omega

theorem aux_lem_5240 {N : ℕ} {v : Fin N → ℤ} (h : AuxNs153 (B N) v) : auxDef_6573 N (aux_sym_10387 v) := by
  obtain ⟨i, m, hm, rfl⟩ := h
  induction hm with
  | z =>
    have := i.isLt
    refine ⟨fun p hp => ?_, fun p hp => ?_⟩
    · unfold aux_sym_10387; rw [dif_neg (by omega)]
    · have e : ∀ q, aux_sym_10387 (Pi.single i 1 - 0 : Fin N → ℤ) q = if q = i.val then 1 else 0 := by
        intro q; unfold aux_sym_10387
        by_cases h1 : q < N
        · simp [h1, Pi.single_apply, Fin.ext_iff]
        · simp only [h1, dite_false]; rw [if_neg (by omega)]
      rw [e, e]; split_ifs <;> omega
  | s m k hm ih =>
    have e1 : B N i - m ᵥ* B N = (Pi.single i 1 - m) ᵥ* B N := by rw [sub_vecMul, eq_of_matrix_lem_654]
    rw [e1, ← sub_sub]
    have := aux_lt_lem_635 ih k.val k.isLt
    convert this using 1; funext p; rw [aux_eq_lem_5729, aux_lt_lem_1178]

def auxDef_1399 (N : ℕ) (y : ℕ → ℤ) : Prop :=
  (∃ a, a + 1 ≤ N ∧ ∀ p, y p = if p < a then 1 else 0) ∨
  (∃ a, a + 1 ≤ N ∧ ∀ p, y p = (if p < a then 1 else 2) - (if N ≤ p + 1 then 1 else 0) - (if N ≤ p then 1 else 0))

theorem aux_eq_zero_lem_326 {N : ℕ} {y : ℕ → ℤ} (h : auxDef_1399 N y) (k : ℕ) (hk : k < N) :
    auxDef_1399 N (fun p => y p + if p = k then ((if k = 0 then 1 else 0)
      - (2 * y k - (if 0 < k then y (k - 1) else 0)
        - (if k + 2 = N then 2 * y (k + 1) else y (k + 1)))) else 0) := by
  rcases h with ⟨a, ha, hy⟩ | ⟨a, ha, hy⟩
  · have aux_sym_3129 := hy k; have aux_sym_2778 := hy (k - 1); have y2 := hy (k + 1)
    by_cases c1 : k = a ∧ a + 1 < N
    · exact Or.inl ⟨a + 1, by omega, fun p => by have := hy p; dsimp only; omega⟩
    by_cases c2 : k = a
    · exact Or.inr ⟨a, ha, fun p => by have := hy p; dsimp only; omega⟩
    by_cases aux_sym_10146 : k + 1 = a
    · exact Or.inl ⟨a - 1, by omega, fun p => by have := hy p; dsimp only; omega⟩
    · exact Or.inl ⟨a, ha, fun p => by have := hy p; dsimp only; omega⟩
  · have aux_sym_3129 := hy k; have aux_sym_2778 := hy (k - 1); have y2 := hy (k + 1)
    by_cases c1 : k + 1 = N ∧ a + 1 = N
    · exact Or.inl ⟨a, ha, fun p => by have := hy p; dsimp only; omega⟩
    by_cases c2 : k + 1 = a
    · exact Or.inr ⟨a - 1, by omega, fun p => by have := hy p; dsimp only; omega⟩
    by_cases aux_sym_10146 : k = a ∧ a + 1 < N
    · exact Or.inr ⟨a + 1, by omega, fun p => by have := hy p; dsimp only; omega⟩
    · exact Or.inr ⟨a, ha, fun p => by have := hy p; dsimp only; omega⟩

theorem aux_sym_8440 {N : ℕ} (hN : 0 < N) {m : Fin N → ℤ}
    (h : aux_decl_482 (C N) (fun j : Fin N => if j.val = 0 then 1 else 0) m) : auxDef_1399 N (aux_sym_10387 m) := by
  induction h with
  | z => exact Or.inl ⟨0, by omega, fun p => by simp [aux_sym_10387]⟩
  | s m k hm ih =>
    have := aux_eq_zero_lem_326 ih k.val k.isLt
    convert this using 1; funext p
    simp only [aux_eq_lem_15211, Pi.sub_apply, aux_lt_lem_478]

theorem of_matrix_lem_371 {N : ℕ} {X : Matrix (Fin N) (Fin N) ℤ} {f : ℕ → ℤ} (g : ℕ → ℤ)
    (h : AuxNs153 X (fun j : Fin N => f j.val)) (k : Fin N)
    (e : ∀ p, p < N → g p = f p - if p = k.val then ((fun j : Fin N => f j.val) ᵥ* X) k else 0) :
    AuxNs153 X (fun j : Fin N => g j.val) := by
  have := of_matrix_lem_359 h k
  convert this using 1
  funext j; rw [e j.val j.isLt]; simp [Pi.single_apply, Fin.ext_iff]

theorem of_matrix_lem_388 {N : ℕ} {X : Matrix (Fin N) (Fin N) ℤ} {f : ℕ → ℤ} (g : ℕ → ℤ)
    (h : AuxNs153 X (fun j : Fin N => f j.val)) (e : ∀ p, p < N → f p = g p) :
    AuxNs153 X (fun j : Fin N => g j.val) := by
  convert h using 1; funext j; exact (e j.val j.isLt).symm

def auxDef_14045 (i p : ℕ) : ℤ := if p = i then 1 else 0

def auxDef_933 (a b p : ℕ) : ℤ := if a ≤ p ∧ p < b then 1 else 0

theorem of_matrix_lem_122 {N : ℕ} (X : Matrix (Fin N) (Fin N) ℤ) (i : ℕ) (hi : i < N) :
    AuxNs153 X (fun j : Fin N => auxDef_14045 i j.val) := by
  convert of_matrix_lem_265 X ⟨i, hi⟩ using 1; funext j; simp [auxDef_14045, Pi.single_apply, Fin.ext_iff]

theorem aux_le_lem_6219 {N : ℕ} (a : ℕ) : ∀ d : ℕ, a + 2 + d ≤ N →
    AuxNs153 (C N) (fun j : Fin N => auxDef_933 a (a + 1 + d) j.val)
  | 0, hN => of_matrix_lem_388 _ (of_matrix_lem_122 (C N) a (by omega)) (fun p _ => by simp only [auxDef_14045, auxDef_933]; omega)
  | d + 1, hN => of_matrix_lem_371 (N := N) (f := auxDef_933 a (a + 1 + d)) _ (aux_le_lem_6219 (N := N) a d (by omega)) ⟨a + 1 + d, by omega⟩
      (fun p hp => by rw [aux_lt_lem_478]; simp only [aux_lt_lem_583]; simp only [Fin.val_mk, auxDef_933]; omega)

theorem aux_lem_17092 {N : ℕ} (a b : ℕ) (hab : a < b) (hb : b + 1 ≤ N) :
    AuxNs153 (C N) (fun j : Fin N => auxDef_933 a b j.val) := by
  obtain ⟨d, rfl⟩ : ∃ d, b = a + 1 + d := ⟨b - a - 1, by omega⟩
  exact aux_le_lem_6219 a d (by omega)

def auxDef_11877 (N a b : ℕ) (p : ℕ) : ℤ :=
  (if a ≤ p then 1 else 0) + (if b ≤ p then 1 else 0) - (if N ≤ p + 1 then 1 else 0) - (if N ≤ p then 1 else 0)

theorem aux_lem_4056 {N : ℕ} (hN : 2 ≤ N) : AuxNs153 (C N) (fun j : Fin N => auxDef_11877 N (N - 2) (N - 1) j.val) :=
  of_matrix_lem_371 (N := N) (f := auxDef_14045 (N - 2)) _ (of_matrix_lem_122 (C N) (N - 2) (by omega)) ⟨N - 1, by omega⟩
    (fun p hp => by rw [aux_lt_lem_478]; simp only [aux_lt_lem_583]; simp only [Fin.val_mk, auxDef_11877, auxDef_14045]; omega)

theorem aux_le_lem_6846 {N : ℕ} : ∀ d : ℕ, d + 2 ≤ N →
    AuxNs153 (C N) (fun j : Fin N => auxDef_11877 N (N - 2 - d) (N - 1) j.val)
  | 0, hN => of_matrix_lem_388 _ (aux_lem_4056 (N := N) hN) (fun p _ => by simp only [auxDef_11877, auxDef_14045]; omega)
  | d + 1, hN => of_matrix_lem_371 (N := N) (f := auxDef_11877 N (N - 2 - d) (N - 1)) _ (aux_le_lem_6846 (N := N) d (by omega)) ⟨N - 2 - (d + 1), by omega⟩
      (fun p hp => by rw [aux_lt_lem_478]; simp only [aux_lt_lem_583]; simp only [Fin.val_mk, auxDef_11877]; omega)

theorem aux_le_lem_1860 {N : ℕ} (a : ℕ) : ∀ d : ℕ, a + 2 + d ≤ N →
    AuxNs153 (C N) (fun j : Fin N => auxDef_11877 N a (N - 1 - d) j.val)
  | 0, hN => of_matrix_lem_388 _ (aux_le_lem_6846 (N := N) (N - 2 - a) (by omega)) (fun p _ => by simp only [auxDef_11877, auxDef_14045]; omega)
  | d + 1, hN => of_matrix_lem_371 (N := N) (f := auxDef_11877 N a (N - 1 - d)) _ (aux_le_lem_1860 (N := N) a d (by omega)) ⟨N - 1 - (d + 1), by omega⟩
      (fun p hp => by rw [aux_lt_lem_478]; simp only [aux_lt_lem_583]; simp only [Fin.val_mk, auxDef_11877]; omega)

theorem aux_le_lem_4262 {N : ℕ} : ∀ d : ℕ, d + 1 ≤ N →
    AuxNs153 (C N) (fun j : Fin N => auxDef_11877 N (N - 1 - d) (N - 1 - d) j.val)
  | 0, hN => of_matrix_lem_388 _ (of_matrix_lem_122 (C N) (N - 1) (by omega)) (fun p _ => by simp only [auxDef_11877, auxDef_14045]; omega)
  | d + 1, hN => of_matrix_lem_371 (N := N) (f := auxDef_11877 N (N - 1 - d) (N - 1 - d)) _ (aux_le_lem_4262 (N := N) d (by omega)) ⟨N - 1 - (d + 1), by omega⟩
      (fun p hp => by rw [aux_lt_lem_478]; simp only [aux_lt_lem_583]; simp only [Fin.val_mk, auxDef_11877]; omega)

theorem aux_lem_27206 {N : ℕ} (a b : ℕ) (ha : a + 1 ≤ N) (hb : b + 1 ≤ N) :
    AuxNs153 (C N) (fun j : Fin N => auxDef_11877 N a b j.val) := by
  rcases lt_trichotomy a b with h | h | h
  · exact of_matrix_lem_388 _ (aux_le_lem_1860 (N := N) a (N - 1 - b) (by omega)) (fun p _ => by simp only [auxDef_11877, auxDef_14045]; omega)
  · subst h
    exact of_matrix_lem_388 _ (aux_le_lem_4262 (N := N) (N - 1 - a) (by omega)) (fun p _ => by simp only [auxDef_11877, auxDef_14045]; omega)
  · exact of_matrix_lem_388 _ (aux_le_lem_1860 (N := N) b (N - 1 - a) (by omega)) (fun p _ => by simp only [auxDef_11877, auxDef_14045]; omega)

theorem aux_lem_22215 (N : ℕ) (hN : 0 < N) (𝓜 : Set (Fin N → ℤ)) (h_step_55611 : ∀ μ ∈ 𝓜, auxDef_4564 (C N) μ) :
    Ab (C N) 𝓜 := by
  refine ⟨fun j => if j.val = 0 then 1 else 0, ⟨?_, ?_⟩, ?_⟩
  · intro h; have := congrFun h ⟨0, hN⟩; simp at this
  · rw [C_transpose]
    intro v aux_sym_6589
    obtain ⟨_, hd⟩ := aux_lem_5240 aux_sym_6589
    have := hd 0 hN
    simp only [dotProduct, mul_ite, mul_one, mul_zero]
    rw [sum_eq_lem_618, abs_le]; simpa using this
  · intro μ hμ m m' hm hm'
    have hM := h_step_55611 μ hμ
    have use : ∀ f : ℕ → ℤ, AuxNs153 (C N) (fun j : Fin N => f j.val) →
        (m - m' = (fun j : Fin N => f j.val) ∨ m - m' = -(fun j : Fin N => f j.val)) → (m - m') ⬝ᵥ μ ≤ 1 := by
      intro f hf h
      rcases h with h | h
      · rw [h]; exact (le_abs_self _).trans (hM _ hf)
      · rw [h, neg_dotProduct]; exact (neg_le_abs _).trans (hM _ hf)
    have zero : m - m' = 0 → (m - m') ⬝ᵥ μ ≤ 1 := fun h => by rw [h, zero_dotProduct]; norm_num
    have ex : ∀ f : ℕ → ℤ, (∀ p, p < N → aux_sym_10387 m p - aux_sym_10387 m' p = f p) → m - m' = fun j : Fin N => f j.val := by
      intro f hf; funext j; rw [Pi.sub_apply, aux_sym_7897 m, aux_sym_7897 m', hf _ j.isLt]
    have aux_sym_1523 : ∀ f : ℕ → ℤ, (∀ p, p < N → aux_sym_10387 m p - aux_sym_10387 m' p = -f p) →
        m - m' = -(fun j : Fin N => f j.val) := by
      intro f hf; funext j; rw [Pi.sub_apply, Pi.neg_apply, aux_sym_7897 m, aux_sym_7897 m', hf _ j.isLt]
    rcases aux_sym_8440 hN hm with ⟨a, ha, hx⟩ | ⟨a, ha, hx⟩ <;>
      rcases aux_sym_8440 hN hm' with ⟨b, hb, hx'⟩ | ⟨b, hb, hx'⟩
    · rcases lt_trichotomy b a with h | h | h
      · exact use _ (aux_lem_17092 b a h (by omega)) (Or.inl (ex _ fun p _ => by rw [hx, hx']; unfold auxDef_933; omega))
      · subst h; exact zero (by funext j; rw [Pi.sub_apply, aux_sym_7897 m, aux_sym_7897 m', hx, hx']; simp)
      · exact use _ (aux_lem_17092 a b h (by omega)) (Or.inr (aux_sym_1523 _ fun p _ => by rw [hx, hx']; unfold auxDef_933; omega))
    · exact use _ (aux_lem_27206 b a hb ha) (Or.inr (aux_sym_1523 _ fun p _ => by rw [hx, hx']; unfold auxDef_11877; omega))
    · exact use _ (aux_lem_27206 a b ha hb) (Or.inl (ex _ fun p _ => by rw [hx, hx']; unfold auxDef_11877; omega))
    · rcases lt_trichotomy a b with h | h | h
      · exact use _ (aux_lem_17092 a b h (by omega)) (Or.inl (ex _ fun p _ => by rw [hx, hx']; unfold auxDef_933; omega))
      · subst h; exact zero (by funext j; rw [Pi.sub_apply, aux_sym_7897 m, aux_sym_7897 m', hx, hx']; simp)
      · exact use _ (aux_lem_17092 b a h (by omega)) (Or.inr (aux_sym_1523 _ fun p _ => by rw [hx, hx']; unfold auxDef_933; omega))

end aux_sym_8464

section h_step_41
open CartanMatrix

theorem aux_eq_lem_11228 {N : ℕ} (v w : Fin N → ℤ) (p : ℕ) : aux_sym_10387 (v - w) p = aux_sym_10387 v p - aux_sym_10387 w p := by
  unfold aux_sym_10387; split_ifs <;> simp

def auxDef_12566 (N : ℕ) (y : ℕ → ℤ) : Prop := ∃ a b : ℕ, ∃ aux_sym_6198 aux_sym_6682 : ℤ, a < N ∧ b < N ∧ (aux_sym_6198 = 1 ∨ aux_sym_6198 = -1) ∧
  (aux_sym_6682 = 1 ∨ aux_sym_6682 = -1) ∧ (a ≠ b ∨ aux_sym_6198 = aux_sym_6682) ∧ ∀ p, y p = if p + 1 < N then
    (if a ≤ p then aux_sym_6198 else 0) + (if b ≤ p then aux_sym_6682 else 0) else if p + 1 = N then (aux_sym_6198 + aux_sym_6682) / 2 else 0

theorem aux_lt_lem_834 {N : ℕ} {y : ℕ → ℤ} (h : auxDef_12566 N y) (k : ℕ) (hk : k < N) :
    auxDef_12566 N (fun p => y p - if p = k then 2 * y k - (if 0 < k then y (k - 1) else 0)
      - (if k + 2 = N then 2 * y (k + 1) else y (k + 1)) else 0) := by
  obtain ⟨a, b, aux_sym_6198, aux_sym_6682, ha, hb, hsa, aux_sym_8090, hab, hy⟩ := h
  have aux_sym_3129 := hy k; have aux_sym_2778 := hy (k - 1); have y2 := hy (k + 1)
  have aux_sym_2220 : ∀ c : ℕ, ∃ c', (c = k ∧ c' = k + 1) ∨ (c = k + 1 ∧ c' = k) ∨ (c ≠ k ∧ c ≠ k + 1 ∧ c' = c) := by
    intro c
    by_cases h1 : c = k
    · exact ⟨k + 1, Or.inl ⟨h1, rfl⟩⟩
    by_cases h2 : c = k + 1
    · exact ⟨k, Or.inr (Or.inl ⟨h2, rfl⟩)⟩
    exact ⟨c, Or.inr (Or.inr ⟨h1, h2, rfl⟩)⟩
  have aux_sym_6568 : ∀ (c : ℕ) (s : ℤ), ∃ s' : ℤ, (c = k ∧ s' = -s) ∨ (c ≠ k ∧ s' = s) := by
    intro c s
    by_cases h1 : c = k
    · exact ⟨-s, Or.inl ⟨h1, rfl⟩⟩
    · exact ⟨s, Or.inr ⟨h1, rfl⟩⟩
  by_cases aux_sym_6640 : k + 1 < N
  · obtain ⟨a', ha'⟩ := aux_sym_2220 a
    obtain ⟨b', hb'⟩ := aux_sym_2220 b
    refine ⟨a', b', aux_sym_6198, aux_sym_6682, by omega, by omega, hsa, aux_sym_8090, by omega, fun p => ?_⟩
    have := hy p; dsimp only; omega
  · obtain ⟨sa', h_step_48612⟩ := aux_sym_6568 a aux_sym_6198
    obtain ⟨aux_sym_5164, h_step_14982⟩ := aux_sym_6568 b aux_sym_6682
    refine ⟨a, b, sa', aux_sym_5164, ha, hb, by omega, by omega, by omega, fun p => ?_⟩
    have := hy p; dsimp only; omega

theorem aux_lem_16609 {N : ℕ} {v : Fin N → ℤ} (h : AuxNs153 (C N) v) : auxDef_12566 N (aux_sym_10387 v) := by
  obtain ⟨i, m, hm, rfl⟩ := h
  induction hm with
  | z =>
    have := i.isLt
    have e : ∀ q, aux_sym_10387 (Pi.single i 1 - 0 : Fin N → ℤ) q = if q = i.val then 1 else 0 := by
      intro q; unfold aux_sym_10387
      by_cases h1 : q < N
      · simp [h1, Pi.single_apply, Fin.ext_iff]
      · simp only [h1, dite_false]; rw [if_neg (by omega)]
    by_cases h1 : i.val + 1 < N
    · exact ⟨i.val, i.val + 1, 1, -1, by omega, h1, by omega, by omega, by omega, fun p => by rw [e]; omega⟩
    · exact ⟨i.val, i.val, 1, 1, by omega, by omega, by omega, by omega, by omega, fun p => by rw [e]; omega⟩
  | s m k hm ih =>
    have e1 : C N i - m ᵥ* C N = (Pi.single i 1 - m) ᵥ* C N := by rw [sub_vecMul, eq_of_matrix_lem_654]
    rw [e1, ← sub_sub]
    have := aux_lt_lem_834 ih k.val k.isLt
    convert this using 1; funext p; rw [aux_eq_lem_5729, aux_lt_lem_478]

def auxDef_13061 (N : ℕ) (y : ℕ → ℤ) : Prop := (∀ p, N ≤ p → y p = 0) ∧
  ∀ p < N, 0 ≤ y p - (if 0 < p then y (p - 1) else 0) ∧ y p - (if 0 < p then y (p - 1) else 0) ≤ 1

theorem aux_lt_lem_1165 {N : ℕ} {y : ℕ → ℤ} (h : auxDef_13061 N y) (k : ℕ) (hk : k < N) :
    auxDef_13061 N (fun p => y p + if p = k then ((if k + 1 = N then 1 else 0) - (2 * y k
      - (if 0 < k then (if k + 1 = N then 2 * y (k - 1) else y (k - 1)) else 0) - y (k + 1))) else 0) := by
  obtain ⟨hz, hd⟩ := h
  refine ⟨fun p hp => ?_, fun p hp => ?_⟩
  · dsimp only; rw [hz p hp, if_neg (by omega)]; ring
  · dsimp only
    have h2 := hd k hk
    by_cases c1 : p = k
    · subst c1
      by_cases aux_sym_6640 : p + 1 < N
      · have h3 := hd (p + 1) aux_sym_6640
        simp only [Nat.add_sub_cancel, show 0 < p + 1 from by omega, if_true] at h3
        split_ifs at h2 ⊢ <;> omega
      · have h4 := hz (p + 1) (by omega)
        rw [h4]; split_ifs at h2 ⊢ <;> omega
    by_cases c2 : p = k + 1
    · subst c2
      simp only [Nat.add_sub_cancel, show 0 < k + 1 from by omega, if_true]
      split_ifs at h2 ⊢ <;> omega
    · have h1 := hd p hp
      rw [if_neg c1]
      by_cases c0 : 0 < p
      · rw [if_pos c0, if_neg (show p - 1 ≠ k by omega)]; rw [if_pos c0] at h1; omega
      · rw [if_neg c0]; rw [if_neg c0] at h1; omega

theorem aux_lem_29731 {N : ℕ} {m : Fin N → ℤ}
    (h : aux_decl_482 (B N) (fun j : Fin N => if j.val + 1 = N then 1 else 0) m) : auxDef_13061 N (aux_sym_10387 m) := by
  induction h with
  | z => exact ⟨fun p _ => by simp [aux_sym_10387], fun p _ => by simp [aux_sym_10387]⟩
  | s m k hm ih =>
    have := aux_lt_lem_1165 ih k.val k.isLt
    convert this using 1; funext p
    simp only [aux_eq_lem_15211, Pi.sub_apply, aux_lt_lem_1178]

def auxDef_12694 (N a b p : ℕ) : ℤ := auxDef_933 a N p + auxDef_933 b N p

theorem aux_le_lem_6655 {N : ℕ} : ∀ d : ℕ, d + 1 ≤ N → AuxNs153 (B N) (fun j : Fin N => auxDef_933 (N - 1 - d) N j.val)
  | 0, hN => of_matrix_lem_388 _ (of_matrix_lem_122 (B N) (N - 1) (by omega)) (fun p _ => by simp only [auxDef_14045, auxDef_933]; omega)
  | d + 1, hN => of_matrix_lem_371 (N := N) (f := auxDef_933 (N - 1 - d) N) _ (aux_le_lem_6655 (N := N) d (by omega)) ⟨N - 1 - (d + 1), by omega⟩
      (fun p hp => by rw [aux_lt_lem_1178]; simp only [aux_lt_lem_583]; simp only [Fin.val_mk, auxDef_933]; omega)

theorem aux_lem_30830 {N : ℕ} (i : ℕ) (hi : i < N) : AuxNs153 (B N) (fun j : Fin N => auxDef_933 i N j.val) :=
  of_matrix_lem_388 _ (aux_le_lem_6655 (N := N) (N - 1 - i) (by omega)) (fun p _ => by simp only [auxDef_933]; omega)

theorem aux_le_lem_4480 {N : ℕ} (a : ℕ) : ∀ d : ℕ, a + 2 + d ≤ N → AuxNs153 (B N) (fun j : Fin N => auxDef_933 a (a + 1 + d) j.val)
  | 0, hN => of_matrix_lem_388 _ (of_matrix_lem_122 (B N) a (by omega)) (fun p _ => by simp only [auxDef_14045, auxDef_933]; omega)
  | d + 1, hN => of_matrix_lem_371 (N := N) (f := auxDef_933 a (a + 1 + d)) _ (aux_le_lem_4480 (N := N) a d (by omega)) ⟨a + 1 + d, by omega⟩
      (fun p hp => by rw [aux_lt_lem_1178]; simp only [aux_lt_lem_583]; simp only [Fin.val_mk, auxDef_933]; omega)

theorem aux_lem_3582 {N : ℕ} (a b : ℕ) (hab : a < b) (hb : b + 1 ≤ N) : AuxNs153 (B N) (fun j : Fin N => auxDef_933 a b j.val) := by
  obtain ⟨d, rfl⟩ : ∃ d, b = a + 1 + d := ⟨b - a - 1, by omega⟩
  exact aux_le_lem_4480 a d (by omega)

theorem aux_le_lem_619 {N : ℕ} (a : ℕ) : ∀ d : ℕ, a + 2 + d ≤ N → AuxNs153 (B N) (fun j : Fin N => auxDef_12694 N a (N - 1 - d) j.val)
  | 0, hN => of_matrix_lem_371 (N := N) (f := auxDef_933 a (N - 1)) _ (aux_lem_3582 (N := N) a (N - 1) (by omega) (by omega)) ⟨N - 1, by omega⟩
      (fun p hp => by rw [aux_lt_lem_1178]; simp only [aux_lt_lem_583]; simp only [Fin.val_mk, auxDef_933, auxDef_12694]; omega)
  | d + 1, hN => of_matrix_lem_371 (N := N) (f := auxDef_12694 N a (N - 1 - d)) _ (aux_le_lem_619 (N := N) a d (by omega)) ⟨N - 1 - (d + 1), by omega⟩
      (fun p hp => by rw [aux_lt_lem_1178]; simp only [aux_lt_lem_583]; simp only [Fin.val_mk, auxDef_933, auxDef_12694]; omega)

theorem aux_lem_20562 {N : ℕ} (a b : ℕ) (hab : a < b) (hb : b < N) : AuxNs153 (B N) (fun j : Fin N => auxDef_12694 N a b j.val) :=
  of_matrix_lem_388 _ (aux_le_lem_619 (N := N) a (N - 1 - b) (by omega)) (fun p _ => by simp only [auxDef_12694, auxDef_933]; omega)

theorem aux_lem_9083 (N : ℕ) (hN : 0 < N) (𝓜 : Set (Fin N → ℤ)) (h_step_55611 : ∀ μ ∈ 𝓜, auxDef_4564 (B N) μ) :
    Ab (B N) 𝓜 := by
  refine ⟨fun j => if j.val + 1 = N then 1 else 0, ⟨?_, ?_⟩, ?_⟩
  · intro h; have := congrFun h ⟨N - 1, by omega⟩; simp [show N - 1 + 1 = N by omega] at this
  · rw [B_transpose]
    intro v aux_sym_6589
    obtain ⟨a, b, aux_sym_6198, aux_sym_6682, ha, hb, hsa, aux_sym_8090, hab, hy⟩ := aux_lem_16609 aux_sym_6589
    have e : v ⬝ᵥ (fun j : Fin N => if j.val + 1 = N then (1 : ℤ) else 0) = aux_sym_10387 v (N - 1) := by
      rw [← sum_eq_lem_618]
      simp only [dotProduct, mul_ite, mul_one, mul_zero]
      refine Finset.sum_congr rfl fun j _ => ?_
      have := j.isLt
      by_cases h : j.val + 1 = N
      · rw [if_pos h, if_pos (by omega)]
      · rw [if_neg h, if_neg (by omega)]
    rw [e, hy, abs_le]; omega
  · intro μ hμ m m' hm hm'
    have hM := h_step_55611 μ hμ
    set F : ℕ → ℤ := fun i => (fun j : Fin N => auxDef_933 i N j.val) ⬝ᵥ μ with h_step_29193
    have hE : ∀ i, i < N → |F i| ≤ 1 := fun i hi => hM _ (aux_lem_30830 i hi)
    have hD : ∀ i j, i < j → j < N → |F i - F j| ≤ 1 := by
      intro i j hij hj
      have e : F i - F j = (fun q : Fin N => auxDef_933 i j q.val) ⬝ᵥ μ := by
        simp only [h_step_29193]; rw [← sub_dotProduct]; congr 1; funext q
        have := q.isLt; simp only [Pi.sub_apply, auxDef_933]; omega
      rw [e]; exact hM _ (aux_lem_3582 i j hij (by omega))
    have hP : ∀ i j, i < j → j < N → |F i + F j| ≤ 1 := by
      intro i j hij hj
      have e : F i + F j = (fun q : Fin N => auxDef_12694 N i j q.val) ⬝ᵥ μ := by
        simp only [h_step_29193]; rw [← add_dotProduct]; rfl
      rw [e]; exact hM _ (aux_lem_20562 i j hij hj)
    have aux_sym_5944 : ∀ p, N ≤ p → F p = 0 := by
      intro p hp
      have e : (fun q : Fin N => auxDef_933 p N q.val) = 0 := by
        funext q; have := q.isLt; simp only [Pi.zero_apply, auxDef_933]; omega
      simp only [h_step_29193]; rw [e, zero_dotProduct]
    have hμ' : ∀ j : Fin N, μ j = F j.val - F (j.val + 1) := by
      intro j
      have e : (fun q : Fin N => auxDef_933 j.val N q.val) - (fun q : Fin N => auxDef_933 (j.val + 1) N q.val) = Pi.single j 1 := by
        funext q; have := q.isLt; have := j.isLt
        simp only [Pi.sub_apply, auxDef_933, Pi.single_apply, Fin.ext_iff]; omega
      simp only [h_step_29193]; rw [← sub_dotProduct, e, single_dotProduct, one_mul]
    obtain ⟨_, hd⟩ := aux_lem_29731 hm
    obtain ⟨_, hd'⟩ := aux_lem_29731 hm'
    by_cases aux_sym_3246 : ∀ i, i < N → F i = 0
    · have e : μ = 0 := by
        funext j; rw [hμ' j, aux_sym_3246 j.val j.isLt]
        by_cases h : j.val + 1 < N
        · rw [aux_sym_3246 _ h]; simp
        · rw [aux_sym_5944 _ (by omega)]; simp
      rw [e, dotProduct_zero]; norm_num
    · push_neg at aux_sym_3246
      obtain ⟨i0, aux_sym_8999, aux_sym_8036⟩ := aux_sym_3246
      have hε : F i0 = 1 ∨ F i0 = -1 := by have := hE i0 aux_sym_8999; rw [abs_le] at this; omega
      have h_step_12431 : ∀ j, j < N → j ≠ i0 → F j = 0 := by
        intro j hj hji
        rcases lt_or_gt_of_ne hji with h | h
        · have h1 := hD j i0 h aux_sym_8999; have h2 := hP j i0 h aux_sym_8999; rw [abs_le] at h1 h2; omega
        · have h1 := hD i0 j h hj; have h2 := hP i0 j h hj; rw [abs_le] at h1 h2; omega
      have h_step_33782 : ∀ p, F p = if p = i0 then F i0 else 0 := by
        intro p
        by_cases hp : p < N
        · by_cases h : p = i0
          · subst h; simp
          · rw [if_neg h]; exact h_step_12431 p hp h
        · rw [aux_sym_5944 p (by omega), if_neg (by omega)]
      have h_step_23756 : μ = fun j : Fin N => (if j.val = i0 then F i0 else 0) - (if j.val + 1 = i0 then F i0 else 0) := by
        funext j; rw [hμ' j, h_step_33782 j.val, h_step_33782 (j.val + 1)]
      have key : (m - m') ⬝ᵥ (fun j : Fin N => (if j.val = i0 then F i0 else 0) - (if j.val + 1 = i0 then F i0 else 0))
          = F i0 * (aux_sym_10387 (m - m') i0 - (if 0 < i0 then aux_sym_10387 (m - m') (i0 - 1) else 0)) := by
        have t1 : (m - m') ⬝ᵥ (fun j : Fin N => if j.val = i0 then F i0 else 0) = F i0 * aux_sym_10387 (m - m') i0 := by
          simp only [dotProduct, mul_ite, mul_zero]
          rw [← sum_eq_lem_618, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
        have t2 : (m - m') ⬝ᵥ (fun j : Fin N => if j.val + 1 = i0 then F i0 else 0)
            = F i0 * (if 0 < i0 then aux_sym_10387 (m - m') (i0 - 1) else 0) := by
          simp only [dotProduct, mul_ite, mul_zero]
          by_cases h0 : 0 < i0
          · rw [if_pos h0, ← sum_eq_lem_618, Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ => by
              by_cases h : j.val + 1 = i0
              · rw [if_pos h, if_pos (by omega)]; ring
              · rw [if_neg h, if_neg (by omega), mul_zero]
          · simp only [h0, if_false, mul_zero]
            exact Finset.sum_eq_zero fun j _ => by rw [if_neg (by omega)]
        have e : (fun j : Fin N => (if j.val = i0 then F i0 else 0) - (if j.val + 1 = i0 then F i0 else 0))
            = (fun j : Fin N => if j.val = i0 then F i0 else 0) - (fun j : Fin N => if j.val + 1 = i0 then F i0 else 0) := rfl
        rw [e, dotProduct_sub, t1, t2]; ring
      have a1 := hd i0 aux_sym_8999
      have a2 := hd' i0 aux_sym_8999
      rw [h_step_23756, key, aux_eq_lem_11228, aux_eq_lem_11228]
      rcases hε with h | h <;> rw [h] <;> omega

end h_step_41

section aux_sym_5379
open CartanMatrix

theorem of_matrix_lem_236 {ι : Type} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℤ} {μ : ι → ℤ}
    (h : auxDef_4564 M μ) (k : ι) : auxDef_4564 M (μ - μ k • fun j => M j k) := by
  intro v aux_sym_6589
  have h1 := h _ (of_matrix_lem_359 aux_sym_6589 k)
  have e : (v - Pi.single k ((v ᵥ* M) k)) ⬝ᵥ μ = v ⬝ᵥ (μ - μ k • fun j => M j k) := by
    simp only [sub_dotProduct, dotProduct_sub, dotProduct_smul, single_dotProduct, smul_eq_mul, vecMul]
    ring
  rwa [e] at h1

theorem aux_eq_zero_lem_941 (μ : Fin 8 → ℤ) (h : auxDef_4564 E₈ μ) : μ = 0 := by
  have aux_sym_6682 : ∀ μ : Fin 8 → ℤ, auxDef_4564 E₈ μ → ∀ i, |μ i| ≤ 1 := fun μ h i => by
    simpa [single_dotProduct] using h _ (of_matrix_lem_265 E₈ i)
  have hθ : AuxNs153 E₈ ![2, 3, 4, 6, 5, 4, 3, 2] := ⟨0, ![-1, -3, -4, -6, -5, -4, -3, -2], of_matrix_lem_157 (of_matrix_lem_157 (of_matrix_lem_157 (of_matrix_lem_157 (of_matrix_lem_157 (of_matrix_lem_157 (of_matrix_lem_157 (of_matrix_lem_157 (of_matrix_lem_157 (of_matrix_lem_157 (of_matrix_lem_157 (of_matrix_lem_157 (of_matrix_lem_157 (of_matrix_lem_157 (of_matrix_lem_157 (of_matrix_lem_157 (of_matrix_lem_157 (of_matrix_lem_157 (of_matrix_lem_157 (of_matrix_lem_157 (of_matrix_lem_157 (of_matrix_lem_157 (of_matrix_lem_157 (of_matrix_lem_157 (of_matrix_lem_157 (of_matrix_lem_157 (of_matrix_lem_157 (of_matrix_lem_157 (aux_decl_482.z) 2 ![0, 0, -1, 0, 0, 0, 0, 0] (by decide)) 3 ![0, 0, -1, -1, 0, 0, 0, 0] (by decide)) 1 ![0, -1, -1, -1, 0, 0, 0, 0] (by decide)) 4 ![0, -1, -1, -1, -1, 0, 0, 0] (by decide)) 3 ![0, -1, -1, -2, -1, 0, 0, 0] (by decide)) 2 ![0, -1, -2, -2, -1, 0, 0, 0] (by decide)) 5 ![0, -1, -2, -2, -1, -1, 0, 0] (by decide)) 4 ![0, -1, -2, -2, -2, -1, 0, 0] (by decide)) 3 ![0, -1, -2, -3, -2, -1, 0, 0] (by decide)) 1 ![0, -2, -2, -3, -2, -1, 0, 0] (by decide)) 6 ![0, -2, -2, -3, -2, -1, -1, 0] (by decide)) 5 ![0, -2, -2, -3, -2, -2, -1, 0] (by decide)) 4 ![0, -2, -2, -3, -3, -2, -1, 0] (by decide)) 3 ![0, -2, -2, -4, -3, -2, -1, 0] (by decide)) 2 ![0, -2, -3, -4, -3, -2, -1, 0] (by decide)) 0 ![-1, -2, -3, -4, -3, -2, -1, 0] (by decide)) 7 ![-1, -2, -3, -4, -3, -2, -1, -1] (by decide)) 6 ![-1, -2, -3, -4, -3, -2, -2, -1] (by decide)) 5 ![-1, -2, -3, -4, -3, -3, -2, -1] (by decide)) 4 ![-1, -2, -3, -4, -4, -3, -2, -1] (by decide)) 3 ![-1, -2, -3, -5, -4, -3, -2, -1] (by decide)) 1 ![-1, -3, -3, -5, -4, -3, -2, -1] (by decide)) 2 ![-1, -3, -4, -5, -4, -3, -2, -1] (by decide)) 3 ![-1, -3, -4, -6, -4, -3, -2, -1] (by decide)) 4 ![-1, -3, -4, -6, -5, -3, -2, -1] (by decide)) 5 ![-1, -3, -4, -6, -5, -4, -2, -1] (by decide)) 6 ![-1, -3, -4, -6, -5, -4, -3, -1] (by decide)) 7 ![-1, -3, -4, -6, -5, -4, -3, -2] (by decide), by decide⟩
  have hw : ∀ k : Fin 8, (![46, 68, 91, 135, 110, 84, 57, 29] ⬝ᵥ fun j => E₈ j k) = 1 := by decide
  have bound : ∀ μ : Fin 8 → ℤ, auxDef_4564 E₈ μ → ![46, 68, 91, 135, 110, 84, 57, 29] ⬝ᵥ μ ≤ 620 := by
    intro μ hμ
    have := aux_sym_6682 μ hμ
    have t0 := this 0; have t1 := this 1; have t2 := this 2; have aux_sym_9222 := this 3
    have aux_sym_8421 := this 4; have aux_sym_9739 := this 5; have aux_sym_7625 := this 6; have aux_sym_1493 := this 7
    rw [abs_le] at t0 t1 t2 aux_sym_9222 aux_sym_8421 aux_sym_9739 aux_sym_7625 aux_sym_1493
    simp only [dotProduct, Fin.sum_univ_succ, Fin.sum_univ_zero]
    simp
    omega
  have step : ∀ μ : Fin 8 → ℤ, auxDef_4564 E₈ μ → μ ≠ 0 → ∃ μ' : Fin 8 → ℤ, auxDef_4564 E₈ μ' ∧ μ' ≠ 0 ∧
      ![46, 68, 91, 135, 110, 84, 57, 29] ⬝ᵥ μ' = ![46, 68, 91, 135, 110, 84, 57, 29] ⬝ᵥ μ + 1 := by
    intro μ hμ aux_sym_8036
    by_cases hdom : ∀ k, 0 ≤ μ k
    · exfalso
      obtain ⟨k, hk⟩ := Function.ne_iff.mp aux_sym_8036
      have r := hμ _ hθ
      have := aux_sym_6682 μ hμ
      have t0 := this 0; have t1 := this 1; have t2 := this 2; have aux_sym_9222 := this 3
      have aux_sym_8421 := this 4; have aux_sym_9739 := this 5; have aux_sym_7625 := this 6; have aux_sym_1493 := this 7
      have d0 := hdom 0; have d1 := hdom 1; have d2 := hdom 2; have d3 := hdom 3
      have aux_sym_5663 := hdom 4; have aux_sym_6133 := hdom 5; have aux_sym_7310 := hdom 6; have h_step_52562 := hdom 7
      rw [abs_le] at t0 t1 t2 aux_sym_9222 aux_sym_8421 aux_sym_9739 aux_sym_7625 aux_sym_1493 r
      simp only [dotProduct, Fin.sum_univ_succ, Fin.sum_univ_zero] at r
      simp at r
      fin_cases k <;> simp at hk <;> omega
    · push_neg at hdom
      obtain ⟨k, hk⟩ := hdom
      have aux_sym_6640 := aux_sym_6682 μ hμ k
      rw [abs_le] at aux_sym_6640
      refine ⟨μ - μ k • fun j => E₈ j k, of_matrix_lem_236 hμ k, ?_, ?_⟩
      · intro h0
        have h1 := congrFun h0 k
        have h2 : E₈ k k = 2 := E_diag 8 k
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, h2, Pi.zero_apply] at h1
        omega
      · rw [dotProduct_sub, dotProduct_smul, hw k, smul_eq_mul]; omega
  have key : ∀ d : ℕ, ∀ μ : Fin 8 → ℤ, auxDef_4564 E₈ μ → μ ≠ 0 →
      620 - ![46, 68, 91, 135, 110, 84, 57, 29] ⬝ᵥ μ ≤ d → False := by
    intro d
    induction d with
    | zero =>
      intro μ hμ aux_sym_8036 hd
      obtain ⟨μ', h1, _, h3⟩ := step μ hμ aux_sym_8036
      have := bound μ' h1
      omega
    | succ d ih =>
      intro μ hμ aux_sym_8036 hd
      obtain ⟨μ', h1, h2, h3⟩ := step μ hμ aux_sym_8036
      exact ih μ' h1 h2 (by push_cast at hd ⊢; omega)
  by_contra aux_sym_8036
  exact key (620 - ![46, 68, 91, 135, 110, 84, 57, 29] ⬝ᵥ μ).toNat μ h aux_sym_8036 (Int.self_le_toNat _)

end aux_sym_5379

section aux_sym_4230
open CartanMatrix

theorem aux_lem_25236 (hD : matrixDef_135)
    (hB : ∀ N, 0 < N → ∀ 𝓜 : Set (Fin N → ℤ), (∀ μ ∈ 𝓜, auxDef_4564 (B N) μ) → Ab (B N) 𝓜)
    (hC : ∀ N, 0 < N → ∀ 𝓜 : Set (Fin N → ℤ), (∀ μ ∈ 𝓜, auxDef_4564 (C N) μ) → Ab (C N) 𝓜) : matrixDef_312 := by
  intro r M 𝓜 hM h_step_55611 ⟨aux_sym_3731, hμ0, aux_sym_8036⟩
  cases r with
  | zero => exact absurd (funext fun i => i.elim0) aux_sym_8036
  | succ k =>
    have pull : ∀ {s : ℕ} (X : Matrix (Fin s) (Fin s) ℤ) (e : Fin (k + 1) ≃ Fin s), reindex e e M = X →
        ∀ a b, X (e a) (e b) = M a b := by
      intro s X e he a b; subst he; simp [reindex_apply]
    have push : ∀ {s : ℕ} (X : Matrix (Fin s) (Fin s) ℤ) (e : Fin (k + 1) ≃ Fin s),
        (∀ a b, X (e a) (e b) = M a b) → ∀ μ, auxDef_4564 M μ → auxDef_4564 X (μ ∘ e.symm) := by
      intro s X e hX μ hμ
      exact of_matrix_lem_167 (M := X) (X := M) e.symm (fun a b => by rw [← hX (e.symm a) (e.symm b)]; simp) hμ
    have aux_sym_1303 : ∀ {s : ℕ} (X : Matrix (Fin s) (Fin s) ℤ) (e : Fin (k + 1) ≃ Fin s), reindex e e M = X →
        (∀ 𝓝 : Set (Fin s → ℤ), (∀ μ ∈ 𝓝, auxDef_4564 X μ) → Ab X 𝓝) → Ab M 𝓜 := by
      intro s X e he hX
      have hX' := pull X e he
      exact of_matrix_nhds_lem e hX' (𝓝 := (fun μ => μ ∘ e.symm) '' 𝓜) (fun μ hμ => ⟨μ, hμ, rfl⟩)
        (hX _ (by rintro _ ⟨μ, hμ, rfl⟩; exact push X e hX' μ (h_step_55611 μ hμ)))
    have aux_sym_9180 : ∀ {s : ℕ} (X : Matrix (Fin s) (Fin s) ℤ) (e : Fin (k + 1) ≃ Fin s), reindex e e M = X →
        (∀ μ, auxDef_4564 X μ → μ = 0) → False := by
      intro s X e he hX
      apply aux_sym_8036
      have h0 := hX _ (push X e (pull X e he) aux_sym_3731 (h_step_55611 aux_sym_3731 hμ0))
      funext a; simpa using congrFun h0 (e a)
    rcases hD k M hM with ⟨e, he⟩ | ⟨e, he⟩ | ⟨e, he⟩ | ⟨h3, e, he⟩ | aux_sym_10106 | h7 | ⟨e, he⟩ | ⟨e, he⟩ | ⟨e, he⟩
    · exact Or.inl (aux_sym_1303 _ e he (aux_lem_5085 _ (by omega)))
    · exact Or.inl (aux_sym_1303 _ e he (hB _ (by omega)))
    · exact Or.inl (aux_sym_1303 _ e he (hC _ (by omega)))
    · exact Or.inr (Or.inr (Or.inr ⟨by omega, e, he⟩))
    · exact Or.inr (Or.inl aux_sym_10106)
    · exact Or.inr (Or.inr (Or.inl h7))
    · exact (aux_sym_9180 _ e he aux_eq_zero_lem_941).elim
    · exact (aux_sym_9180 _ e he aux_eq_zero_lem_657).elim
    · exact (aux_sym_9180 _ e he aux_eq_zero_lem_753).elim

theorem aux_lem_9730 (hD : matrixDef_135) : matrixDef_312 := aux_lem_25236 hD aux_lem_9083 aux_lem_22215

theorem aux_lem_26354 : matrixDef_312 := aux_lem_9730 aux_sym_6671.LT.aux_sym_1934

end aux_sym_4230

end aux_sym_6671.Lie
