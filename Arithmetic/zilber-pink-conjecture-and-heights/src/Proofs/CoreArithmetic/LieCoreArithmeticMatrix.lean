import Mathlib
import Proofs.MatrixLinear.LieMatrixLinearLe
import Proofs.CoreArithmetic.LTLinIndepExists
set_option autoImplicit false
namespace PureShimura.Lie
open Matrix

section
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem core_arithmetic_prop_of_matrix_lem_50 {A : Matrix ι ι ℤ} {ϖ m : ι → ℤ} (h : AbsVariant A ϖ m) (i : ι) (m' : ι → ℤ)
    (e : m + Pi.single i ((ϖ - m ᵥ* A) i) = m') : AbsVariant A ϖ m' := e ▸ AbsVariant.s m i h

theorem matrix_eq_lem_2108 (A : Matrix ι ι ℤ) (i : ι) : ComplexAnalyticNs2 A (Pi.single i 1) :=
  ⟨i, 0, AbsVariant.z, by simp⟩

theorem core_arithmetic_prop_of_matrix_lem_66 {M : Matrix ι ι ℤ} {X : Matrix κ κ ℤ} (e : ι ≃ κ) (hX : ∀ a b, X (e a) (e b) = M a b)
    {ϖ m : ι → ℤ} (h : AbsVariant M ϖ m) : AbsVariant X (ϖ ∘ e.symm) (m ∘ e.symm) := by
  induction h with
  | z => exact AbsVariant.z
  | s m i h ih =>
    have core_arithmetic_eq_lem_15176 : ∀ j, ((m ∘ e.symm) ᵥ* X) (e j) = (m ᵥ* M) j := by
      intro j
      simp only [vecMul, dotProduct, Function.comp_apply]
      rw [← e.sum_comp]
      simp [hX]
    have key : (m + Pi.single i ((ϖ - m ᵥ* M) i)) ∘ e.symm
        = m ∘ e.symm + Pi.single (e i) ((ϖ ∘ e.symm - (m ∘ e.symm) ᵥ* X) (e i)) := by
      funext a
      obtain ⟨j, rfl⟩ := e.surjective a
      by_cases hj : j = i
      · subst hj; simp [core_arithmetic_eq_lem_15176]
      · simp [Pi.single_apply, hj, e.injective.ne hj]
    rw [key]; exact AbsVariant.s _ _ ih

theorem core_arithmetic_prop_of_matrix_lem_92 {M : Matrix ι ι ℤ} {X : Matrix κ κ ℤ} (e : ι ≃ κ) (hX : ∀ a b, X (e a) (e b) = M a b)
    {v : ι → ℤ} (h : ComplexAnalyticNs2 M v) : ComplexAnalyticNs2 X (v ∘ e.symm) := by
  obtain ⟨i, m, hm, rfl⟩ := h
  refine ⟨e i, m ∘ e.symm, ?_, ?_⟩
  · have h1 := core_arithmetic_prop_of_matrix_lem_66 e hX hm
    have h2 : M i ∘ e.symm = X (e i) := by
      funext a; obtain ⟨j, rfl⟩ := e.surjective a; simp [hX]
    rwa [h2] at h1
  · funext a; obtain ⟨j, rfl⟩ := e.surjective a
    by_cases hj : j = i
    · subst hj; simp
    · simp [Pi.single_apply, hj, e.injective.ne hj]

theorem matrix_eq_lem_1548 (e : ι ≃ κ) (v μ : κ → ℤ) : (v ∘ e) ⬝ᵥ (μ ∘ e) = v ⬝ᵥ μ := by
  simp only [dotProduct, Function.comp_apply]
  exact e.sum_comp (fun a => v a * μ a)

theorem core_arithmetic_prop_of_matrix_lem_62 {M : Matrix ι ι ℤ} {X : Matrix κ κ ℤ} (e : ι ≃ κ) (hX : ∀ a b, X (e a) (e b) = M a b)
    {μ : κ → ℤ} (h : IsAbsLePred64 X μ) : IsAbsLePred64 M (μ ∘ e) := by
  intro v core_arithmetic_eq_lem_15176
  have h1 := h _ (core_arithmetic_prop_of_matrix_lem_92 e hX core_arithmetic_eq_lem_15176)
  have h2 : (v ∘ e.symm) ⬝ᵥ μ = v ⬝ᵥ (μ ∘ e) := by
    rw [← matrix_eq_lem_1548 e (v ∘ e.symm) μ]; simp [Function.comp_def]
  rwa [h2] at h1

theorem core_arithmetic_prop_of_matrix_lem_74 {M : Matrix ι ι ℤ} {X : Matrix κ κ ℤ} (e : ι ≃ κ) (hX : ∀ a b, X (e a) (e b) = M a b)
    {𝓜 : Set (ι → ℤ)} {𝓝 : Set (κ → ℤ)} (h_mem_hyp_1324 : ∀ μ ∈ 𝓜, μ ∘ e.symm ∈ 𝓝) (h : Ab X 𝓝) : Ab M 𝓜 := by
  obtain ⟨ϖ, ⟨h0, hW⟩, hT⟩ := h
  refine ⟨ϖ ∘ e, ⟨?_, ?_⟩, ?_⟩
  · intro hz; apply h0; funext a
    simpa using congrFun hz (e.symm a)
  · exact core_arithmetic_prop_of_matrix_lem_62 e (fun a b => by simp [hX]) hW
  · intro μ hμ m m' hm hm'
    have e1 : (ϖ ∘ e) ∘ e.symm = ϖ := by funext a; simp
    have h1 := core_arithmetic_prop_of_matrix_lem_66 e hX hm
    have h2 := core_arithmetic_prop_of_matrix_lem_66 e hX hm'
    rw [e1] at h1 h2
    have t := hT _ (h_mem_hyp_1324 μ hμ) _ _ h1 h2
    have e2 : (m ∘ e.symm - m' ∘ e.symm) ⬝ᵥ (μ ∘ e.symm) = (m - m') ⬝ᵥ μ := by
      rw [← matrix_eq_lem_1548 e.symm (m - m') μ]; rfl
    rwa [e2] at t
end

open CartanMatrix

theorem core_arithmetic_eq_zero_lem_386 (μ : Fin 2 → ℤ) (h : IsAbsLePred64 G₂ μ) : μ = 0 := by
  have s0 := h _ (matrix_eq_lem_2108 G₂ 0)
  have s1 := h _ (matrix_eq_lem_2108 G₂ 1)
  have abelianHeightsDef_526 := h ![2, 3] ⟨0, ![-1, -3], core_arithmetic_prop_of_matrix_lem_50 (core_arithmetic_prop_of_matrix_lem_50 (AbsVariant.z) 1 ![0, -3] (by decide)) 0 ![-1, -3] (by decide), by decide⟩
  have r1 := h ![1, 3] ⟨0, ![0, -3], core_arithmetic_prop_of_matrix_lem_50 (AbsVariant.z) 1 ![0, -3] (by decide), by decide⟩
  simp only [dotProduct, Fin.sum_univ_succ, Fin.sum_univ_zero, abs_le] at s0 s1 abelianHeightsDef_526 r1
  simp at s0 s1 abelianHeightsDef_526 r1
  obtain ⟨z0, matrix_linear_mem_lem_1776⟩ : μ 0 = 0 ∧ μ 1 = 0 := by
    rcases (show μ 0 = -1 ∨ μ 0 = 0 ∨ μ 0 = 1 by omega) with matrix_linear_eq_lem_4104 | matrix_linear_eq_lem_4104 | matrix_linear_eq_lem_4104 <;>
    rcases (show μ 1 = -1 ∨ μ 1 = 0 ∨ μ 1 = 1 by omega) with mvpoly_poly_eq_lem_1986 | mvpoly_poly_eq_lem_1986 | mvpoly_poly_eq_lem_1986 <;>
    omega
  funext j
  fin_cases j <;> simp [z0, matrix_linear_mem_lem_1776]

theorem core_arithmetic_eq_zero_lem_336 (μ : Fin 4 → ℤ) (h : IsAbsLePred64 F₄ μ) : μ = 0 := by
  have s0 := h _ (matrix_eq_lem_2108 F₄ 0)
  have s1 := h _ (matrix_eq_lem_2108 F₄ 1)
  have s2 := h _ (matrix_eq_lem_2108 F₄ 2)
  have witt_subspace_eq_lem_2272 := h _ (matrix_eq_lem_2108 F₄ 3)
  have abelianHeightsDef_526 := h ![1, 3, 4, 2] ⟨0, ![0, -3, -4, -2], core_arithmetic_prop_of_matrix_lem_50 (core_arithmetic_prop_of_matrix_lem_50 (core_arithmetic_prop_of_matrix_lem_50 (core_arithmetic_prop_of_matrix_lem_50 (core_arithmetic_prop_of_matrix_lem_50 (core_arithmetic_prop_of_matrix_lem_50 (AbsVariant.z) 1 ![0, -1, 0, 0] (by decide)) 2 ![0, -1, -2, 0] (by decide)) 1 ![0, -2, -2, 0] (by decide)) 3 ![0, -2, -2, -2] (by decide)) 2 ![0, -2, -4, -2] (by decide)) 1 ![0, -3, -4, -2] (by decide), by decide⟩
  have r1 := h ![2, 3, 4, 2] ⟨0, ![-1, -3, -4, -2], core_arithmetic_prop_of_matrix_lem_50 (core_arithmetic_prop_of_matrix_lem_50 (core_arithmetic_prop_of_matrix_lem_50 (core_arithmetic_prop_of_matrix_lem_50 (core_arithmetic_prop_of_matrix_lem_50 (core_arithmetic_prop_of_matrix_lem_50 (core_arithmetic_prop_of_matrix_lem_50 (AbsVariant.z) 1 ![0, -1, 0, 0] (by decide)) 2 ![0, -1, -2, 0] (by decide)) 1 ![0, -2, -2, 0] (by decide)) 3 ![0, -2, -2, -2] (by decide)) 2 ![0, -2, -4, -2] (by decide)) 1 ![0, -3, -4, -2] (by decide)) 0 ![-1, -3, -4, -2] (by decide), by decide⟩
  have r2 := h ![1, 2, 4, 2] ⟨0, ![0, -2, -4, -2], core_arithmetic_prop_of_matrix_lem_50 (core_arithmetic_prop_of_matrix_lem_50 (core_arithmetic_prop_of_matrix_lem_50 (core_arithmetic_prop_of_matrix_lem_50 (core_arithmetic_prop_of_matrix_lem_50 (AbsVariant.z) 1 ![0, -1, 0, 0] (by decide)) 2 ![0, -1, -2, 0] (by decide)) 1 ![0, -2, -2, 0] (by decide)) 3 ![0, -2, -2, -2] (by decide)) 2 ![0, -2, -4, -2] (by decide), by decide⟩
  have matrix_linear_le_lem_238 := h ![1, 2, 2, 2] ⟨0, ![0, -2, -2, -2], core_arithmetic_prop_of_matrix_lem_50 (core_arithmetic_prop_of_matrix_lem_50 (core_arithmetic_prop_of_matrix_lem_50 (core_arithmetic_prop_of_matrix_lem_50 (AbsVariant.z) 1 ![0, -1, 0, 0] (by decide)) 2 ![0, -1, -2, 0] (by decide)) 1 ![0, -2, -2, 0] (by decide)) 3 ![0, -2, -2, -2] (by decide), by decide⟩
  have matrix_linear_le_lem_1950 := h ![1, 1, 2, 2] ⟨0, ![0, -1, -2, -2], core_arithmetic_prop_of_matrix_lem_50 (core_arithmetic_prop_of_matrix_lem_50 (core_arithmetic_prop_of_matrix_lem_50 (AbsVariant.z) 1 ![0, -1, 0, 0] (by decide)) 2 ![0, -1, -2, 0] (by decide)) 3 ![0, -1, -2, -2] (by decide), by decide⟩
  have val_fld_864 := h ![0, 1, 2, 2] ⟨1, ![0, 0, -2, -2], core_arithmetic_prop_of_matrix_lem_50 (core_arithmetic_prop_of_matrix_lem_50 (AbsVariant.z) 2 ![0, 0, -2, 0] (by decide)) 3 ![0, 0, -2, -2] (by decide), by decide⟩
  have prop_fld_2136 := h ![1, 2, 2, 0] ⟨0, ![0, -2, -2, 0], core_arithmetic_prop_of_matrix_lem_50 (core_arithmetic_prop_of_matrix_lem_50 (core_arithmetic_prop_of_matrix_lem_50 (AbsVariant.z) 1 ![0, -1, 0, 0] (by decide)) 2 ![0, -1, -2, 0] (by decide)) 1 ![0, -2, -2, 0] (by decide), by decide⟩
  have prop_fld_1418 := h ![1, 1, 2, 0] ⟨0, ![0, -1, -2, 0], core_arithmetic_prop_of_matrix_lem_50 (core_arithmetic_prop_of_matrix_lem_50 (AbsVariant.z) 1 ![0, -1, 0, 0] (by decide)) 2 ![0, -1, -2, 0] (by decide), by decide⟩
  have prop_fld_2338 := h ![0, 1, 2, 0] ⟨1, ![0, 0, -2, 0], core_arithmetic_prop_of_matrix_lem_50 (AbsVariant.z) 2 ![0, 0, -2, 0] (by decide), by decide⟩
  have h_step_hyp_53632 := h ![1, 1, 0, 0] ⟨0, ![0, -1, 0, 0], core_arithmetic_prop_of_matrix_lem_50 (AbsVariant.z) 1 ![0, -1, 0, 0] (by decide), by decide⟩
  simp only [dotProduct, Fin.sum_univ_succ, Fin.sum_univ_zero, abs_le] at s0 s1 s2 witt_subspace_eq_lem_2272 abelianHeightsDef_526 r1 r2 matrix_linear_le_lem_238 matrix_linear_le_lem_1950 val_fld_864 prop_fld_2136 prop_fld_1418 prop_fld_2338 h_step_hyp_53632
  simp at s0 s1 s2 witt_subspace_eq_lem_2272 abelianHeightsDef_526 r1 r2 matrix_linear_le_lem_238 matrix_linear_le_lem_1950 val_fld_864 prop_fld_2136 prop_fld_1418 prop_fld_2338 h_step_hyp_53632
  obtain ⟨z0, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38, matrix_linear_mem_lem_616⟩ : μ 0 = 0 ∧ μ 1 = 0 ∧ μ 2 = 0 ∧ μ 3 = 0 := by
    rcases (show μ 0 = -1 ∨ μ 0 = 0 ∨ μ 0 = 1 by omega) with matrix_linear_eq_lem_4104 | matrix_linear_eq_lem_4104 | matrix_linear_eq_lem_4104 <;>
    rcases (show μ 1 = -1 ∨ μ 1 = 0 ∨ μ 1 = 1 by omega) with mvpoly_poly_eq_lem_1986 | mvpoly_poly_eq_lem_1986 | mvpoly_poly_eq_lem_1986 <;>
    rcases (show μ 2 = -1 ∨ μ 2 = 0 ∨ μ 2 = 1 by omega) with polynomial_rings_eq_lem_4406 | polynomial_rings_eq_lem_4406 | polynomial_rings_eq_lem_4406 <;>
    rcases (show μ 3 = -1 ∨ μ 3 = 0 ∨ μ 3 = 1 by omega) with polynomial_rings_eq_lem_3516 | polynomial_rings_eq_lem_3516 | polynomial_rings_eq_lem_3516 <;>
    omega
  funext j
  fin_cases j <;> simp [z0, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38, matrix_linear_mem_lem_616]

section combinatoricsGraphDef_604
open CartanMatrix

theorem core_arithmetic_eq_of_matrix_lem_624 {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℤ) (i : ι) :
    Pi.single i 1 ᵥ* M = M i := by
  funext j; simp [vecMul, dotProduct, Pi.single_apply]

theorem core_arithmetic_prop_of_matrix_lem_132 {ι : Type} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℤ} {v : ι → ℤ}
    (h : ComplexAnalyticNs2 M v) (k : ι) : ComplexAnalyticNs2 M (v - Pi.single k ((v ᵥ* M) k)) := by
  obtain ⟨i, m, hm, rfl⟩ := h
  refine ⟨i, _, AbsVariant.s m k hm, ?_⟩
  rw [sub_vecMul, core_arithmetic_eq_of_matrix_lem_624, sub_sub]

def IsCoreArithmeticLtPred92 {N : ℕ} (v : Fin N → ℤ) (p : ℕ) : ℤ := if h : p < N then v ⟨p, h⟩ else 0

theorem sum_eq_lem_1866 {N : ℕ} (v : Fin N → ℤ) (j : Fin N) : v j = IsCoreArithmeticLtPred92 v j.val := by
  simp [IsCoreArithmeticLtPred92, j.isLt]

theorem core_arithmetic_eq_of_sum_lem_54 {N : ℕ} (v : Fin N → ℤ) (p : ℕ) :
    ∑ j : Fin N, (if j.val = p then v j else 0) = IsCoreArithmeticLtPred92 v p := by
  unfold IsCoreArithmeticLtPred92
  split_ifs with h
  · rw [Finset.sum_eq_single_of_mem ⟨p, h⟩ (Finset.mem_univ _)]
    · simp
    · intro b _ hb; simp only [ite_eq_right_iff]; intro hb'; exact absurd (Fin.ext hb') hb
  · apply Finset.sum_eq_zero; intro j _; have := j.isLt
    simp only [ite_eq_right_iff]; intro hj; omega

theorem core_arithmetic_eq_lem_8920 {N : ℕ} (v : Fin N → ℤ) (k : Fin N) (c : ℤ) (p : ℕ) :
    IsCoreArithmeticLtPred92 (v - Pi.single k c) p = IsCoreArithmeticLtPred92 v p - if p = k.val then c else 0 := by
  have hk := k.isLt
  unfold IsCoreArithmeticLtPred92
  by_cases h1 : p < N
  · simp [h1, Pi.single_apply, Fin.ext_iff]
  · simp only [h1, dite_false]; rw [if_neg (by omega)]; simp

theorem core_arithmetic_eq_lem_23578 {N : ℕ} (v : Fin N → ℤ) (k : Fin N) (c : ℤ) (p : ℕ) :
    IsCoreArithmeticLtPred92 (v + Pi.single k c) p = IsCoreArithmeticLtPred92 v p + if p = k.val then c else 0 := by
  have hk := k.isLt
  unfold IsCoreArithmeticLtPred92
  by_cases h1 : p < N
  · simp [h1, Pi.single_apply, Fin.ext_iff]
  · simp only [h1, dite_false]; rw [if_neg (by omega)]; simp

theorem core_arithmetic_le_lem_3194 {N : ℕ} (s : ℤ) (a b p : ℕ) :
    IsCoreArithmeticLtPred92 (fun j : Fin N => if a ≤ j.val ∧ j.val < b then s else 0) p
      = if a ≤ p ∧ p < b ∧ p < N then s else 0 := by
  unfold IsCoreArithmeticLtPred92; by_cases h : p < N <;> simp [h]

theorem core_arithmetic_lt_lem_400 {N : ℕ} (v : Fin N → ℤ) (k : Fin N) :
    (v ᵥ* A N) k = 2 * IsCoreArithmeticLtPred92 v k.val - (if 0 < k.val then IsCoreArithmeticLtPred92 v (k.val - 1) else 0)
      - IsCoreArithmeticLtPred92 v (k.val + 1) := by
  have e : (v ᵥ* A N) k = ∑ j : Fin N, (2 * (if j.val = k.val then v j else 0)
      - (if 0 < k.val then (if j.val = k.val - 1 then v j else 0) else 0)
      - (if j.val = k.val + 1 then v j else 0)) := by
    simp only [vecMul, dotProduct]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [A, of_apply, Fin.ext_iff]
    split_ifs <;> omega
  have e2 : (∑ j : Fin N, (if 0 < k.val then (if j.val = k.val - 1 then v j else 0) else 0))
      = (if 0 < k.val then IsCoreArithmeticLtPred92 v (k.val - 1) else 0) := by
    by_cases h : 0 < k.val <;> simp [h, core_arithmetic_eq_of_sum_lem_54]
  rw [e, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, core_arithmetic_eq_of_sum_lem_54, core_arithmetic_eq_of_sum_lem_54, e2]

def IsCoreArithmeticExistsPred422 (N : ℕ) (x : ℕ → ℤ) : Prop := ∃ a b : ℕ, ∃ s : ℤ, a < b ∧ b ≤ N ∧ (s = 1 ∨ s = -1) ∧
  ∀ p, x p = if a ≤ p ∧ p < b then s else 0

theorem core_arithmetic_lt_lem_678 {N : ℕ} {x : ℕ → ℤ} (h : IsCoreArithmeticExistsPred422 N x) (k : ℕ) (hk : k < N) :
    IsCoreArithmeticExistsPred422 N (fun p => x p - if p = k then 2 * x k - (if 0 < k then x (k - 1) else 0) - x (k + 1) else 0) := by
  obtain ⟨a, b, s, hab, h_le_hyp_5800, hs, hx⟩ := h
  simp only [hx]
  by_cases c1 : k + 1 = a
  · exact ⟨a - 1, b, s, by omega, h_le_hyp_5800, hs, fun p => by dsimp only; split_ifs <;> omega⟩
  by_cases c2 : k = b
  · exact ⟨a, b + 1, s, by omega, by omega, hs, fun p => by dsimp only; split_ifs <;> omega⟩
  by_cases matrix_linear_eq_lem_12938 : k = a ∧ k + 1 = b
  · exact ⟨a, b, -s, hab, h_le_hyp_5800, by omega, fun p => by dsimp only; split_ifs <;> omega⟩
  by_cases combinatoricsGraphDef_634 : k = a
  · exact ⟨a + 1, b, s, by omega, h_le_hyp_5800, hs, fun p => by dsimp only; split_ifs <;> omega⟩
  by_cases combinatoricsGraphDef_290 : k + 1 = b
  · exact ⟨a, b - 1, s, by omega, by omega, hs, fun p => by dsimp only; split_ifs <;> omega⟩
  · exact ⟨a, b, s, hab, h_le_hyp_5800, hs, fun p => by dsimp only; split_ifs <;> omega⟩

theorem core_arithmetic_eq_lem_8746 {N : ℕ} {v : Fin N → ℤ} (h : ComplexAnalyticNs2 (A N) v) : IsCoreArithmeticExistsPred422 N (IsCoreArithmeticLtPred92 v) := by
  obtain ⟨i, m, hm, rfl⟩ := h
  induction hm with
  | z =>
    have := i.isLt
    refine ⟨i.val, i.val + 1, 1, by omega, by omega, by omega, fun p => ?_⟩
    unfold IsCoreArithmeticLtPred92
    by_cases h1 : p < N <;> simp [h1, Pi.single_apply, Fin.ext_iff] <;> (try split_ifs) <;> omega
  | s m k hm ih =>
    have e1 : A N i - m ᵥ* A N = (Pi.single i 1 - m) ᵥ* A N := by rw [sub_vecMul, core_arithmetic_eq_of_matrix_lem_624]
    rw [e1, ← sub_sub]
    have := core_arithmetic_lt_lem_678 ih k.val k.isLt
    convert this using 1; funext p; rw [core_arithmetic_eq_lem_8920, core_arithmetic_lt_lem_400]

def IsCoreArithmeticExistsPred106 (N : ℕ) (y : ℕ → ℤ) : Prop := ∃ b ≤ N, ∀ p, y p = if p < b then 1 else 0

theorem core_arithmetic_eq_zero_lem_356 {N : ℕ} {y : ℕ → ℤ} (h : IsCoreArithmeticExistsPred106 N y) (k : ℕ) (hk : k < N) :
    IsCoreArithmeticExistsPred106 N (fun p => y p + if p = k then ((if k = 0 then 1 else 0)
      - (2 * y k - (if 0 < k then y (k - 1) else 0) - y (k + 1))) else 0) := by
  obtain ⟨b, hb, hy⟩ := h
  simp only [hy]
  by_cases c1 : k = b
  · exact ⟨b + 1, by omega, fun p => by dsimp only; split_ifs <;> omega⟩
  by_cases c2 : k + 1 = b
  · exact ⟨b - 1, by omega, fun p => by dsimp only; split_ifs <;> omega⟩
  · exact ⟨b, hb, fun p => by dsimp only; split_ifs <;> omega⟩

theorem core_arithmetic_prop_lem_1882 {N : ℕ} {m : Fin N → ℤ}
    (h : AbsVariant (A N) (fun j : Fin N => if j.val = 0 then 1 else 0) m) : IsCoreArithmeticExistsPred106 N (IsCoreArithmeticLtPred92 m) := by
  induction h with
  | z => exact ⟨0, by omega, fun p => by simp [IsCoreArithmeticLtPred92]⟩
  | s m k hm ih =>
    have := core_arithmetic_eq_zero_lem_356 ih k.val k.isLt
    convert this using 1; funext p
    simp only [core_arithmetic_eq_lem_23578, Pi.sub_apply, core_arithmetic_lt_lem_400]

theorem abs_le_lem_450 {N : ℕ} (a : ℕ) : ∀ d : ℕ, a + 1 + d ≤ N →
    ComplexAnalyticNs2 (A N) (fun j : Fin N => if a ≤ j.val ∧ j.val < a + 1 + d then 1 else 0)
  | 0, hN => by
    have := matrix_eq_lem_2108 (A N) ⟨a, by omega⟩
    convert this using 1; funext j
    simp only [Pi.single_apply, Fin.ext_iff, Fin.val_mk]; split_ifs <;> omega
  | d + 1, hN => by
    have := core_arithmetic_prop_of_matrix_lem_132 (abs_le_lem_450 (N := N) a d (by omega)) ⟨a + 1 + d, by omega⟩
    convert this using 1; funext j
    rw [Pi.sub_apply, core_arithmetic_lt_lem_400]
    simp only [core_arithmetic_le_lem_3194, Pi.single_apply, Fin.ext_iff, Fin.val_mk]
    split_ifs <;> omega

theorem core_arithmetic_le_lem_1492 {N : ℕ} (a b : ℕ) (hab : a < b) (hb : b ≤ N) :
    ComplexAnalyticNs2 (A N) (fun j : Fin N => if a ≤ j.val ∧ j.val < b then 1 else 0) := by
  obtain ⟨d, rfl⟩ : ∃ d, b = a + 1 + d := ⟨b - a - 1, by omega⟩
  exact abs_le_lem_450 a d hb

theorem core_arithmetic_prop_lem_614 (N : ℕ) (hN : 0 < N) (𝓜 : Set (Fin N → ℤ)) (h_step_hyp_62824 : ∀ μ ∈ 𝓜, IsAbsLePred64 (A N) μ) :
    Ab (A N) 𝓜 := by
  refine ⟨fun j => if j.val = 0 then 1 else 0, ⟨?_, ?_⟩, ?_⟩
  · intro h; have := congrFun h ⟨0, hN⟩; simp at this
  · rw [A_transpose]
    intro v core_arithmetic_eq_lem_15176
    obtain ⟨a, b, s, hab, h_le_hyp_5800, hs, hx⟩ := core_arithmetic_eq_lem_8746 core_arithmetic_eq_lem_15176
    simp only [dotProduct, mul_ite, mul_one, mul_zero]
    rw [core_arithmetic_eq_of_sum_lem_54, hx, abs_le]; split_ifs <;> omega
  · intro μ hμ m m' hm hm'
    obtain ⟨b, hb, hx⟩ := core_arithmetic_prop_lem_1882 hm
    obtain ⟨b', hb', hx'⟩ := core_arithmetic_prop_lem_1882 hm'
    have hM := h_step_hyp_62824 μ hμ
    rcases lt_trichotomy b' b with hlt | heq | hgt
    · have e : m - m' = fun j : Fin N => if b' ≤ j.val ∧ j.val < b then 1 else 0 := by
        funext j; rw [Pi.sub_apply, sum_eq_lem_1866 m, sum_eq_lem_1866 m', hx, hx']; split_ifs <;> omega
      rw [e]; exact (le_abs_self _).trans (hM _ (core_arithmetic_le_lem_1492 b' b hlt hb))
    · subst heq
      have e : m - m' = 0 := by
        funext j; rw [Pi.sub_apply, sum_eq_lem_1866 m, sum_eq_lem_1866 m', hx, hx']; simp
      rw [e, zero_dotProduct]; norm_num
    · have e : m - m' = -(fun j : Fin N => if b ≤ j.val ∧ j.val < b' then 1 else 0) := by
        funext j; rw [Pi.sub_apply, Pi.neg_apply, sum_eq_lem_1866 m, sum_eq_lem_1866 m', hx, hx']
        split_ifs <;> omega
      rw [e, neg_dotProduct]; exact (neg_le_abs _).trans (hM _ (core_arithmetic_le_lem_1492 b b' hgt hb'))

end combinatoricsGraphDef_604

section IsDiffOnDiffCardEqZeroPred
open CartanMatrix

theorem core_arithmetic_lt_lem_380 {N : ℕ} (f : ℕ → ℤ) (p : ℕ) :
    IsCoreArithmeticLtPred92 (fun j : Fin N => f j.val) p = if p < N then f p else 0 := by
  unfold IsCoreArithmeticLtPred92; split_ifs <;> rfl

theorem core_arithmetic_lt_lem_288 {N : ℕ} (v : Fin N → ℤ) (k : Fin N) :
    (v ᵥ* C N) k = 2 * IsCoreArithmeticLtPred92 v k.val - (if 0 < k.val then IsCoreArithmeticLtPred92 v (k.val - 1) else 0)
      - (if k.val + 2 = N then 2 * IsCoreArithmeticLtPred92 v (k.val + 1) else IsCoreArithmeticLtPred92 v (k.val + 1)) := by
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
      = (if 0 < k.val then IsCoreArithmeticLtPred92 v (k.val - 1) else 0) := by
    by_cases h : 0 < k.val <;> simp [h, core_arithmetic_eq_of_sum_lem_54]
  rw [e, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    core_arithmetic_eq_of_sum_lem_54, core_arithmetic_eq_of_sum_lem_54, e2]
  split_ifs <;> ring

theorem core_arithmetic_lt_lem_798 {N : ℕ} (v : Fin N → ℤ) (k : Fin N) :
    (v ᵥ* B N) k = 2 * IsCoreArithmeticLtPred92 v k.val
      - (if 0 < k.val then (if k.val + 1 = N then 2 * IsCoreArithmeticLtPred92 v (k.val - 1) else IsCoreArithmeticLtPred92 v (k.val - 1)) else 0)
      - IsCoreArithmeticLtPred92 v (k.val + 1) := by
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
      = (if 0 < k.val then (if k.val + 1 = N then 2 * IsCoreArithmeticLtPred92 v (k.val - 1) else IsCoreArithmeticLtPred92 v (k.val - 1)) else 0) := by
    by_cases h : 0 < k.val
    · simp only [h, if_true]; rw [← Finset.mul_sum, core_arithmetic_eq_of_sum_lem_54]; split_ifs <;> ring
    · simp [h]
  rw [e, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, core_arithmetic_eq_of_sum_lem_54, core_arithmetic_eq_of_sum_lem_54, e2]

theorem core_arithmetic_eq_of_matrix_lem_726 {N : ℕ} {X : Matrix (Fin N) (Fin N) ℤ} {f g : ℕ → ℤ}
    (h : ComplexAnalyticNs2 X (fun j : Fin N => f j.val)) (k : Fin N)
    (e : (fun j : Fin N => g j.val) = (fun j : Fin N => f j.val) - Pi.single k (((fun j : Fin N => f j.val) ᵥ* X) k)) :
    ComplexAnalyticNs2 X (fun j : Fin N => g j.val) := e ▸ core_arithmetic_prop_of_matrix_lem_132 h k

def IsCoreArithmeticEqZeroPred24 (N : ℕ) (y : ℕ → ℤ) : Prop := (∀ p, N ≤ p → y p = 0) ∧
  ∀ p < N, -1 ≤ y p - (if 0 < p then y (p - 1) else 0) ∧ y p - (if 0 < p then y (p - 1) else 0) ≤ 1

theorem core_arithmetic_lt_lem_418 {N : ℕ} {y : ℕ → ℤ} (h : IsCoreArithmeticEqZeroPred24 N y) (k : ℕ) (hk : k < N) :
    IsCoreArithmeticEqZeroPred24 N (fun p => y p - if p = k then 2 * y k
      - (if 0 < k then (if k + 1 = N then 2 * y (k - 1) else y (k - 1)) else 0) - y (k + 1) else 0) := by
  obtain ⟨hz, hd⟩ := h
  refine ⟨fun p hp => ?_, fun p hp => ?_⟩
  · dsimp only; rw [hz p hp, if_neg (by omega)]; ring
  · dsimp only
    have h2 := hd k hk
    by_cases c1 : p = k
    · subst c1
      by_cases schemes_curves_mem_lem_272 : p + 1 < N
      · have h3 := hd (p + 1) schemes_curves_mem_lem_272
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

theorem core_arithmetic_eq_lem_4034 {N : ℕ} {v : Fin N → ℤ} (h : ComplexAnalyticNs2 (B N) v) : IsCoreArithmeticEqZeroPred24 N (IsCoreArithmeticLtPred92 v) := by
  obtain ⟨i, m, hm, rfl⟩ := h
  induction hm with
  | z =>
    have := i.isLt
    refine ⟨fun p hp => ?_, fun p hp => ?_⟩
    · unfold IsCoreArithmeticLtPred92; rw [dif_neg (by omega)]
    · have e : ∀ q, IsCoreArithmeticLtPred92 (Pi.single i 1 - 0 : Fin N → ℤ) q = if q = i.val then 1 else 0 := by
        intro q; unfold IsCoreArithmeticLtPred92
        by_cases h1 : q < N
        · simp [h1, Pi.single_apply, Fin.ext_iff]
        · simp only [h1, dite_false]; rw [if_neg (by omega)]
      rw [e, e]; split_ifs <;> omega
  | s m k hm ih =>
    have e1 : B N i - m ᵥ* B N = (Pi.single i 1 - m) ᵥ* B N := by rw [sub_vecMul, core_arithmetic_eq_of_matrix_lem_624]
    rw [e1, ← sub_sub]
    have := core_arithmetic_lt_lem_418 ih k.val k.isLt
    convert this using 1; funext p; rw [core_arithmetic_eq_lem_8920, core_arithmetic_lt_lem_798]

def IsCoreArithmeticExistsPred70 (N : ℕ) (y : ℕ → ℤ) : Prop :=
  (∃ a, a + 1 ≤ N ∧ ∀ p, y p = if p < a then 1 else 0) ∨
  (∃ a, a + 1 ≤ N ∧ ∀ p, y p = (if p < a then 1 else 2) - (if N ≤ p + 1 then 1 else 0) - (if N ≤ p then 1 else 0))

theorem core_arithmetic_eq_zero_lem_172 {N : ℕ} {y : ℕ → ℤ} (h : IsCoreArithmeticExistsPred70 N y) (k : ℕ) (hk : k < N) :
    IsCoreArithmeticExistsPred70 N (fun p => y p + if p = k then ((if k = 0 then 1 else 0)
      - (2 * y k - (if 0 < k then y (k - 1) else 0)
        - (if k + 2 = N then 2 * y (k + 1) else y (k + 1)))) else 0) := by
  rcases h with ⟨a, ha, hy⟩ | ⟨a, ha, hy⟩
  · have sumDef_200 := hy k; have core_arithmetic_le_lem_1694 := hy (k - 1); have y2 := hy (k + 1)
    by_cases c1 : k = a ∧ a + 1 < N
    · exact Or.inl ⟨a + 1, by omega, fun p => by have := hy p; dsimp only; omega⟩
    by_cases c2 : k = a
    · exact Or.inr ⟨a, ha, fun p => by have := hy p; dsimp only; omega⟩
    by_cases matrix_linear_eq_lem_12938 : k + 1 = a
    · exact Or.inl ⟨a - 1, by omega, fun p => by have := hy p; dsimp only; omega⟩
    · exact Or.inl ⟨a, ha, fun p => by have := hy p; dsimp only; omega⟩
  · have sumDef_200 := hy k; have core_arithmetic_le_lem_1694 := hy (k - 1); have y2 := hy (k + 1)
    by_cases c1 : k + 1 = N ∧ a + 1 = N
    · exact Or.inl ⟨a, ha, fun p => by have := hy p; dsimp only; omega⟩
    by_cases c2 : k + 1 = a
    · exact Or.inr ⟨a - 1, by omega, fun p => by have := hy p; dsimp only; omega⟩
    by_cases matrix_linear_eq_lem_12938 : k = a ∧ a + 1 < N
    · exact Or.inr ⟨a + 1, by omega, fun p => by have := hy p; dsimp only; omega⟩
    · exact Or.inr ⟨a, ha, fun p => by have := hy p; dsimp only; omega⟩

theorem core_arithmetic_prop_lem_2976 {N : ℕ} (hN : 0 < N) {m : Fin N → ℤ}
    (h : AbsVariant (C N) (fun j : Fin N => if j.val = 0 then 1 else 0) m) : IsCoreArithmeticExistsPred70 N (IsCoreArithmeticLtPred92 m) := by
  induction h with
  | z => exact Or.inl ⟨0, by omega, fun p => by simp [IsCoreArithmeticLtPred92]⟩
  | s m k hm ih =>
    have := core_arithmetic_eq_zero_lem_172 ih k.val k.isLt
    convert this using 1; funext p
    simp only [core_arithmetic_eq_lem_23578, Pi.sub_apply, core_arithmetic_lt_lem_288]

theorem core_arithmetic_eq_of_matrix_lem_848 {N : ℕ} {X : Matrix (Fin N) (Fin N) ℤ} {f : ℕ → ℤ} (g : ℕ → ℤ)
    (h : ComplexAnalyticNs2 X (fun j : Fin N => f j.val)) (k : Fin N)
    (e : ∀ p, p < N → g p = f p - if p = k.val then ((fun j : Fin N => f j.val) ᵥ* X) k else 0) :
    ComplexAnalyticNs2 X (fun j : Fin N => g j.val) := by
  have := core_arithmetic_prop_of_matrix_lem_132 h k
  convert this using 1
  funext j; rw [e j.val j.isLt]; simp [Pi.single_apply, Fin.ext_iff]

theorem core_arithmetic_eq_of_matrix_lem_890 {N : ℕ} {X : Matrix (Fin N) (Fin N) ℤ} {f : ℕ → ℤ} (g : ℕ → ℤ)
    (h : ComplexAnalyticNs2 X (fun j : Fin N => f j.val)) (e : ∀ p, p < N → f p = g p) :
    ComplexAnalyticNs2 X (fun j : Fin N => g j.val) := by
  convert h using 1; funext j; exact (e j.val j.isLt).symm

def coreArithmeticDef_2908 (i p : ℕ) : ℤ := if p = i then 1 else 0

def IsMatrixLePred (a b p : ℕ) : ℤ := if a ≤ p ∧ p < b then 1 else 0

theorem core_arithmetic_eq_of_matrix_lem_282 {N : ℕ} (X : Matrix (Fin N) (Fin N) ℤ) (i : ℕ) (hi : i < N) :
    ComplexAnalyticNs2 X (fun j : Fin N => coreArithmeticDef_2908 i j.val) := by
  convert matrix_eq_lem_2108 X ⟨i, hi⟩ using 1; funext j; simp [coreArithmeticDef_2908, Pi.single_apply, Fin.ext_iff]

theorem abs_le_lem_1430 {N : ℕ} (a : ℕ) : ∀ d : ℕ, a + 2 + d ≤ N →
    ComplexAnalyticNs2 (C N) (fun j : Fin N => IsMatrixLePred a (a + 1 + d) j.val)
  | 0, hN => core_arithmetic_eq_of_matrix_lem_890 _ (core_arithmetic_eq_of_matrix_lem_282 (C N) a (by omega)) (fun p _ => by simp only [coreArithmeticDef_2908, IsMatrixLePred]; omega)
  | d + 1, hN => core_arithmetic_eq_of_matrix_lem_848 (N := N) (f := IsMatrixLePred a (a + 1 + d)) _ (abs_le_lem_1430 (N := N) a d (by omega)) ⟨a + 1 + d, by omega⟩
      (fun p hp => by rw [core_arithmetic_lt_lem_288]; simp only [core_arithmetic_lt_lem_380]; simp only [Fin.val_mk, IsMatrixLePred]; omega)

theorem core_arithmetic_eq_lem_13204 {N : ℕ} (a b : ℕ) (hab : a < b) (hb : b + 1 ≤ N) :
    ComplexAnalyticNs2 (C N) (fun j : Fin N => IsMatrixLePred a b j.val) := by
  obtain ⟨d, rfl⟩ : ∃ d, b = a + 1 + d := ⟨b - a - 1, by omega⟩
  exact abs_le_lem_1430 a d (by omega)

def IsCoreArithmeticLePred422 (N a b : ℕ) (p : ℕ) : ℤ :=
  (if a ≤ p then 1 else 0) + (if b ≤ p then 1 else 0) - (if N ≤ p + 1 then 1 else 0) - (if N ≤ p then 1 else 0)

theorem core_arithmetic_eq_lem_3070 {N : ℕ} (hN : 2 ≤ N) : ComplexAnalyticNs2 (C N) (fun j : Fin N => IsCoreArithmeticLePred422 N (N - 2) (N - 1) j.val) :=
  core_arithmetic_eq_of_matrix_lem_848 (N := N) (f := coreArithmeticDef_2908 (N - 2)) _ (core_arithmetic_eq_of_matrix_lem_282 (C N) (N - 2) (by omega)) ⟨N - 1, by omega⟩
    (fun p hp => by rw [core_arithmetic_lt_lem_288]; simp only [core_arithmetic_lt_lem_380]; simp only [Fin.val_mk, IsCoreArithmeticLePred422, coreArithmeticDef_2908]; omega)

theorem abs_le_lem_1536 {N : ℕ} : ∀ d : ℕ, d + 2 ≤ N →
    ComplexAnalyticNs2 (C N) (fun j : Fin N => IsCoreArithmeticLePred422 N (N - 2 - d) (N - 1) j.val)
  | 0, hN => core_arithmetic_eq_of_matrix_lem_890 _ (core_arithmetic_eq_lem_3070 (N := N) hN) (fun p _ => by simp only [IsCoreArithmeticLePred422, coreArithmeticDef_2908]; omega)
  | d + 1, hN => core_arithmetic_eq_of_matrix_lem_848 (N := N) (f := IsCoreArithmeticLePred422 N (N - 2 - d) (N - 1)) _ (abs_le_lem_1536 (N := N) d (by omega)) ⟨N - 2 - (d + 1), by omega⟩
      (fun p hp => by rw [core_arithmetic_lt_lem_288]; simp only [core_arithmetic_lt_lem_380]; simp only [Fin.val_mk, IsCoreArithmeticLePred422]; omega)

theorem abs_le_lem_416 {N : ℕ} (a : ℕ) : ∀ d : ℕ, a + 2 + d ≤ N →
    ComplexAnalyticNs2 (C N) (fun j : Fin N => IsCoreArithmeticLePred422 N a (N - 1 - d) j.val)
  | 0, hN => core_arithmetic_eq_of_matrix_lem_890 _ (abs_le_lem_1536 (N := N) (N - 2 - a) (by omega)) (fun p _ => by simp only [IsCoreArithmeticLePred422, coreArithmeticDef_2908]; omega)
  | d + 1, hN => core_arithmetic_eq_of_matrix_lem_848 (N := N) (f := IsCoreArithmeticLePred422 N a (N - 1 - d)) _ (abs_le_lem_416 (N := N) a d (by omega)) ⟨N - 1 - (d + 1), by omega⟩
      (fun p hp => by rw [core_arithmetic_lt_lem_288]; simp only [core_arithmetic_lt_lem_380]; simp only [Fin.val_mk, IsCoreArithmeticLePred422]; omega)

theorem abs_le_lem_964 {N : ℕ} : ∀ d : ℕ, d + 1 ≤ N →
    ComplexAnalyticNs2 (C N) (fun j : Fin N => IsCoreArithmeticLePred422 N (N - 1 - d) (N - 1 - d) j.val)
  | 0, hN => core_arithmetic_eq_of_matrix_lem_890 _ (core_arithmetic_eq_of_matrix_lem_282 (C N) (N - 1) (by omega)) (fun p _ => by simp only [IsCoreArithmeticLePred422, coreArithmeticDef_2908]; omega)
  | d + 1, hN => core_arithmetic_eq_of_matrix_lem_848 (N := N) (f := IsCoreArithmeticLePred422 N (N - 1 - d) (N - 1 - d)) _ (abs_le_lem_964 (N := N) d (by omega)) ⟨N - 1 - (d + 1), by omega⟩
      (fun p hp => by rw [core_arithmetic_lt_lem_288]; simp only [core_arithmetic_lt_lem_380]; simp only [Fin.val_mk, IsCoreArithmeticLePred422]; omega)

theorem core_arithmetic_eq_lem_21064 {N : ℕ} (a b : ℕ) (ha : a + 1 ≤ N) (hb : b + 1 ≤ N) :
    ComplexAnalyticNs2 (C N) (fun j : Fin N => IsCoreArithmeticLePred422 N a b j.val) := by
  rcases lt_trichotomy a b with h | h | h
  · exact core_arithmetic_eq_of_matrix_lem_890 _ (abs_le_lem_416 (N := N) a (N - 1 - b) (by omega)) (fun p _ => by simp only [IsCoreArithmeticLePred422, coreArithmeticDef_2908]; omega)
  · subst h
    exact core_arithmetic_eq_of_matrix_lem_890 _ (abs_le_lem_964 (N := N) (N - 1 - a) (by omega)) (fun p _ => by simp only [IsCoreArithmeticLePred422, coreArithmeticDef_2908]; omega)
  · exact core_arithmetic_eq_of_matrix_lem_890 _ (abs_le_lem_416 (N := N) b (N - 1 - a) (by omega)) (fun p _ => by simp only [IsCoreArithmeticLePred422, coreArithmeticDef_2908]; omega)

theorem core_arithmetic_prop_lem_2594 (N : ℕ) (hN : 0 < N) (𝓜 : Set (Fin N → ℤ)) (h_step_hyp_62824 : ∀ μ ∈ 𝓜, IsAbsLePred64 (C N) μ) :
    Ab (C N) 𝓜 := by
  refine ⟨fun j => if j.val = 0 then 1 else 0, ⟨?_, ?_⟩, ?_⟩
  · intro h; have := congrFun h ⟨0, hN⟩; simp at this
  · rw [C_transpose]
    intro v core_arithmetic_eq_lem_15176
    obtain ⟨_, hd⟩ := core_arithmetic_eq_lem_4034 core_arithmetic_eq_lem_15176
    have := hd 0 hN
    simp only [dotProduct, mul_ite, mul_one, mul_zero]
    rw [core_arithmetic_eq_of_sum_lem_54, abs_le]; simpa using this
  · intro μ hμ m m' hm hm'
    have hM := h_step_hyp_62824 μ hμ
    have use : ∀ f : ℕ → ℤ, ComplexAnalyticNs2 (C N) (fun j : Fin N => f j.val) →
        (m - m' = (fun j : Fin N => f j.val) ∨ m - m' = -(fun j : Fin N => f j.val)) → (m - m') ⬝ᵥ μ ≤ 1 := by
      intro f hf h
      rcases h with h | h
      · rw [h]; exact (le_abs_self _).trans (hM _ hf)
      · rw [h, neg_dotProduct]; exact (neg_le_abs _).trans (hM _ hf)
    have zero : m - m' = 0 → (m - m') ⬝ᵥ μ ≤ 1 := fun h => by rw [h, zero_dotProduct]; norm_num
    have ex : ∀ f : ℕ → ℤ, (∀ p, p < N → IsCoreArithmeticLtPred92 m p - IsCoreArithmeticLtPred92 m' p = f p) → m - m' = fun j : Fin N => f j.val := by
      intro f hf; funext j; rw [Pi.sub_apply, sum_eq_lem_1866 m, sum_eq_lem_1866 m', hf _ j.isLt]
    have core_arithmetic_eq_lem_3202 : ∀ f : ℕ → ℤ, (∀ p, p < N → IsCoreArithmeticLtPred92 m p - IsCoreArithmeticLtPred92 m' p = -f p) →
        m - m' = -(fun j : Fin N => f j.val) := by
      intro f hf; funext j; rw [Pi.sub_apply, Pi.neg_apply, sum_eq_lem_1866 m, sum_eq_lem_1866 m', hf _ j.isLt]
    rcases core_arithmetic_prop_lem_2976 hN hm with ⟨a, ha, hx⟩ | ⟨a, ha, hx⟩ <;>
      rcases core_arithmetic_prop_lem_2976 hN hm' with ⟨b, hb, hx'⟩ | ⟨b, hb, hx'⟩
    · rcases lt_trichotomy b a with h | h | h
      · exact use _ (core_arithmetic_eq_lem_13204 b a h (by omega)) (Or.inl (ex _ fun p _ => by rw [hx, hx']; unfold IsMatrixLePred; omega))
      · subst h; exact zero (by funext j; rw [Pi.sub_apply, sum_eq_lem_1866 m, sum_eq_lem_1866 m', hx, hx']; simp)
      · exact use _ (core_arithmetic_eq_lem_13204 a b h (by omega)) (Or.inr (core_arithmetic_eq_lem_3202 _ fun p _ => by rw [hx, hx']; unfold IsMatrixLePred; omega))
    · exact use _ (core_arithmetic_eq_lem_21064 b a hb ha) (Or.inr (core_arithmetic_eq_lem_3202 _ fun p _ => by rw [hx, hx']; unfold IsCoreArithmeticLePred422; omega))
    · exact use _ (core_arithmetic_eq_lem_21064 a b ha hb) (Or.inl (ex _ fun p _ => by rw [hx, hx']; unfold IsCoreArithmeticLePred422; omega))
    · rcases lt_trichotomy a b with h | h | h
      · exact use _ (core_arithmetic_eq_lem_13204 a b h (by omega)) (Or.inl (ex _ fun p _ => by rw [hx, hx']; unfold IsMatrixLePred; omega))
      · subst h; exact zero (by funext j; rw [Pi.sub_apply, sum_eq_lem_1866 m, sum_eq_lem_1866 m', hx, hx']; simp)
      · exact use _ (core_arithmetic_eq_lem_13204 b a h (by omega)) (Or.inr (core_arithmetic_eq_lem_3202 _ fun p _ => by rw [hx, hx']; unfold IsMatrixLePred; omega))

end IsDiffOnDiffCardEqZeroPred

section h_step_hyp_56
open CartanMatrix

theorem core_arithmetic_lt_lem_616 {N : ℕ} (v w : Fin N → ℤ) (p : ℕ) : IsCoreArithmeticLtPred92 (v - w) p = IsCoreArithmeticLtPred92 v p - IsCoreArithmeticLtPred92 w p := by
  unfold IsCoreArithmeticLtPred92; split_ifs <;> simp

def IsCoreArithmeticExistsPred472 (N : ℕ) (y : ℕ → ℤ) : Prop := ∃ a b : ℕ, ∃ polynomialRingsDef_692 artin_galois_le_lem_2234 : ℤ, a < N ∧ b < N ∧ (polynomialRingsDef_692 = 1 ∨ polynomialRingsDef_692 = -1) ∧
  (artin_galois_le_lem_2234 = 1 ∨ artin_galois_le_lem_2234 = -1) ∧ (a ≠ b ∨ polynomialRingsDef_692 = artin_galois_le_lem_2234) ∧ ∀ p, y p = if p + 1 < N then
    (if a ≤ p then polynomialRingsDef_692 else 0) + (if b ≤ p then artin_galois_le_lem_2234 else 0) else if p + 1 = N then (polynomialRingsDef_692 + artin_galois_le_lem_2234) / 2 else 0

theorem core_arithmetic_lt_lem_554 {N : ℕ} {y : ℕ → ℤ} (h : IsCoreArithmeticExistsPred472 N y) (k : ℕ) (hk : k < N) :
    IsCoreArithmeticExistsPred472 N (fun p => y p - if p = k then 2 * y k - (if 0 < k then y (k - 1) else 0)
      - (if k + 2 = N then 2 * y (k + 1) else y (k + 1)) else 0) := by
  obtain ⟨a, b, polynomialRingsDef_692, artin_galois_le_lem_2234, ha, hb, hsa, finrank_le_lem_260, hab, hy⟩ := h
  have sumDef_200 := hy k; have core_arithmetic_le_lem_1694 := hy (k - 1); have y2 := hy (k + 1)
  have matrix_linear_eq_lem_2540 : ∀ c : ℕ, ∃ c', (c = k ∧ c' = k + 1) ∨ (c = k + 1 ∧ c' = k) ∨ (c ≠ k ∧ c ≠ k + 1 ∧ c' = c) := by
    intro c
    by_cases h1 : c = k
    · exact ⟨k + 1, Or.inl ⟨h1, rfl⟩⟩
    by_cases h2 : c = k + 1
    · exact ⟨k, Or.inr (Or.inl ⟨h2, rfl⟩)⟩
    exact ⟨c, Or.inr (Or.inr ⟨h1, h2, rfl⟩)⟩
  have matrix_linear_eq_lem_8260 : ∀ (c : ℕ) (s : ℤ), ∃ s' : ℤ, (c = k ∧ s' = -s) ∨ (c ≠ k ∧ s' = s) := by
    intro c s
    by_cases h1 : c = k
    · exact ⟨-s, Or.inl ⟨h1, rfl⟩⟩
    · exact ⟨s, Or.inr ⟨h1, rfl⟩⟩
  by_cases schemes_curves_mem_lem_272 : k + 1 < N
  · obtain ⟨a', ha'⟩ := matrix_linear_eq_lem_2540 a
    obtain ⟨b', hb'⟩ := matrix_linear_eq_lem_2540 b
    refine ⟨a', b', polynomialRingsDef_692, artin_galois_le_lem_2234, by omega, by omega, hsa, finrank_le_lem_260, by omega, fun p => ?_⟩
    have := hy p; dsimp only; omega
  · obtain ⟨sa', h_le_hyp_13482⟩ := matrix_linear_eq_lem_8260 a polynomialRingsDef_692
    obtain ⟨core_arithmetic_le_lem_3120, h_eq_hyp_2604⟩ := matrix_linear_eq_lem_8260 b artin_galois_le_lem_2234
    refine ⟨a, b, sa', core_arithmetic_le_lem_3120, ha, hb, by omega, by omega, by omega, fun p => ?_⟩
    have := hy p; dsimp only; omega

theorem core_arithmetic_eq_lem_12814 {N : ℕ} {v : Fin N → ℤ} (h : ComplexAnalyticNs2 (C N) v) : IsCoreArithmeticExistsPred472 N (IsCoreArithmeticLtPred92 v) := by
  obtain ⟨i, m, hm, rfl⟩ := h
  induction hm with
  | z =>
    have := i.isLt
    have e : ∀ q, IsCoreArithmeticLtPred92 (Pi.single i 1 - 0 : Fin N → ℤ) q = if q = i.val then 1 else 0 := by
      intro q; unfold IsCoreArithmeticLtPred92
      by_cases h1 : q < N
      · simp [h1, Pi.single_apply, Fin.ext_iff]
      · simp only [h1, dite_false]; rw [if_neg (by omega)]
    by_cases h1 : i.val + 1 < N
    · exact ⟨i.val, i.val + 1, 1, -1, by omega, h1, by omega, by omega, by omega, fun p => by rw [e]; omega⟩
    · exact ⟨i.val, i.val, 1, 1, by omega, by omega, by omega, by omega, by omega, fun p => by rw [e]; omega⟩
  | s m k hm ih =>
    have e1 : C N i - m ᵥ* C N = (Pi.single i 1 - m) ᵥ* C N := by rw [sub_vecMul, core_arithmetic_eq_of_matrix_lem_624]
    rw [e1, ← sub_sub]
    have := core_arithmetic_lt_lem_554 ih k.val k.isLt
    convert this using 1; funext p; rw [core_arithmetic_eq_lem_8920, core_arithmetic_lt_lem_288]

def IsCoreArithmeticEqZeroPred52 (N : ℕ) (y : ℕ → ℤ) : Prop := (∀ p, N ≤ p → y p = 0) ∧
  ∀ p < N, 0 ≤ y p - (if 0 < p then y (p - 1) else 0) ∧ y p - (if 0 < p then y (p - 1) else 0) ≤ 1

theorem core_arithmetic_lt_lem_792 {N : ℕ} {y : ℕ → ℤ} (h : IsCoreArithmeticEqZeroPred52 N y) (k : ℕ) (hk : k < N) :
    IsCoreArithmeticEqZeroPred52 N (fun p => y p + if p = k then ((if k + 1 = N then 1 else 0) - (2 * y k
      - (if 0 < k then (if k + 1 = N then 2 * y (k - 1) else y (k - 1)) else 0) - y (k + 1))) else 0) := by
  obtain ⟨hz, hd⟩ := h
  refine ⟨fun p hp => ?_, fun p hp => ?_⟩
  · dsimp only; rw [hz p hp, if_neg (by omega)]; ring
  · dsimp only
    have h2 := hd k hk
    by_cases c1 : p = k
    · subst c1
      by_cases schemes_curves_mem_lem_272 : p + 1 < N
      · have h3 := hd (p + 1) schemes_curves_mem_lem_272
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

theorem core_arithmetic_prop_lem_3494 {N : ℕ} {m : Fin N → ℤ}
    (h : AbsVariant (B N) (fun j : Fin N => if j.val + 1 = N then 1 else 0) m) : IsCoreArithmeticEqZeroPred52 N (IsCoreArithmeticLtPred92 m) := by
  induction h with
  | z => exact ⟨fun p _ => by simp [IsCoreArithmeticLtPred92], fun p _ => by simp [IsCoreArithmeticLtPred92]⟩
  | s m k hm ih =>
    have := core_arithmetic_lt_lem_792 ih k.val k.isLt
    convert this using 1; funext p
    simp only [core_arithmetic_eq_lem_23578, Pi.sub_apply, core_arithmetic_lt_lem_798]

def IsAbsLePred186 (N a b p : ℕ) : ℤ := IsMatrixLePred a N p + IsMatrixLePred b N p

theorem abs_le_lem_1500 {N : ℕ} : ∀ d : ℕ, d + 1 ≤ N → ComplexAnalyticNs2 (B N) (fun j : Fin N => IsMatrixLePred (N - 1 - d) N j.val)
  | 0, hN => core_arithmetic_eq_of_matrix_lem_890 _ (core_arithmetic_eq_of_matrix_lem_282 (B N) (N - 1) (by omega)) (fun p _ => by simp only [coreArithmeticDef_2908, IsMatrixLePred]; omega)
  | d + 1, hN => core_arithmetic_eq_of_matrix_lem_848 (N := N) (f := IsMatrixLePred (N - 1 - d) N) _ (abs_le_lem_1500 (N := N) d (by omega)) ⟨N - 1 - (d + 1), by omega⟩
      (fun p hp => by rw [core_arithmetic_lt_lem_798]; simp only [core_arithmetic_lt_lem_380]; simp only [Fin.val_mk, IsMatrixLePred]; omega)

theorem core_arithmetic_eq_lem_23864 {N : ℕ} (i : ℕ) (hi : i < N) : ComplexAnalyticNs2 (B N) (fun j : Fin N => IsMatrixLePred i N j.val) :=
  core_arithmetic_eq_of_matrix_lem_890 _ (abs_le_lem_1500 (N := N) (N - 1 - i) (by omega)) (fun p _ => by simp only [IsMatrixLePred]; omega)

theorem abs_le_lem_1010 {N : ℕ} (a : ℕ) : ∀ d : ℕ, a + 2 + d ≤ N → ComplexAnalyticNs2 (B N) (fun j : Fin N => IsMatrixLePred a (a + 1 + d) j.val)
  | 0, hN => core_arithmetic_eq_of_matrix_lem_890 _ (core_arithmetic_eq_of_matrix_lem_282 (B N) a (by omega)) (fun p _ => by simp only [coreArithmeticDef_2908, IsMatrixLePred]; omega)
  | d + 1, hN => core_arithmetic_eq_of_matrix_lem_848 (N := N) (f := IsMatrixLePred a (a + 1 + d)) _ (abs_le_lem_1010 (N := N) a d (by omega)) ⟨a + 1 + d, by omega⟩
      (fun p hp => by rw [core_arithmetic_lt_lem_798]; simp only [core_arithmetic_lt_lem_380]; simp only [Fin.val_mk, IsMatrixLePred]; omega)

theorem core_arithmetic_exists_lem_152 {N : ℕ} (a b : ℕ) (hab : a < b) (hb : b + 1 ≤ N) : ComplexAnalyticNs2 (B N) (fun j : Fin N => IsMatrixLePred a b j.val) := by
  obtain ⟨d, rfl⟩ : ∃ d, b = a + 1 + d := ⟨b - a - 1, by omega⟩
  exact abs_le_lem_1010 a d (by omega)

theorem abs_le_lem_144 {N : ℕ} (a : ℕ) : ∀ d : ℕ, a + 2 + d ≤ N → ComplexAnalyticNs2 (B N) (fun j : Fin N => IsAbsLePred186 N a (N - 1 - d) j.val)
  | 0, hN => core_arithmetic_eq_of_matrix_lem_848 (N := N) (f := IsMatrixLePred a (N - 1)) _ (core_arithmetic_exists_lem_152 (N := N) a (N - 1) (by omega) (by omega)) ⟨N - 1, by omega⟩
      (fun p hp => by rw [core_arithmetic_lt_lem_798]; simp only [core_arithmetic_lt_lem_380]; simp only [Fin.val_mk, IsMatrixLePred, IsAbsLePred186]; omega)
  | d + 1, hN => core_arithmetic_eq_of_matrix_lem_848 (N := N) (f := IsAbsLePred186 N a (N - 1 - d)) _ (abs_le_lem_144 (N := N) a d (by omega)) ⟨N - 1 - (d + 1), by omega⟩
      (fun p hp => by rw [core_arithmetic_lt_lem_798]; simp only [core_arithmetic_lt_lem_380]; simp only [Fin.val_mk, IsMatrixLePred, IsAbsLePred186]; omega)

theorem core_arithmetic_eq_lem_15906 {N : ℕ} (a b : ℕ) (hab : a < b) (hb : b < N) : ComplexAnalyticNs2 (B N) (fun j : Fin N => IsAbsLePred186 N a b j.val) :=
  core_arithmetic_eq_of_matrix_lem_890 _ (abs_le_lem_144 (N := N) a (N - 1 - b) (by omega)) (fun p _ => by simp only [IsAbsLePred186, IsMatrixLePred]; omega)

theorem core_arithmetic_prop_lem_1076 (N : ℕ) (hN : 0 < N) (𝓜 : Set (Fin N → ℤ)) (h_step_hyp_62824 : ∀ μ ∈ 𝓜, IsAbsLePred64 (B N) μ) :
    Ab (B N) 𝓜 := by
  refine ⟨fun j => if j.val + 1 = N then 1 else 0, ⟨?_, ?_⟩, ?_⟩
  · intro h; have := congrFun h ⟨N - 1, by omega⟩; simp [show N - 1 + 1 = N by omega] at this
  · rw [B_transpose]
    intro v core_arithmetic_eq_lem_15176
    obtain ⟨a, b, polynomialRingsDef_692, artin_galois_le_lem_2234, ha, hb, hsa, finrank_le_lem_260, hab, hy⟩ := core_arithmetic_eq_lem_12814 core_arithmetic_eq_lem_15176
    have e : v ⬝ᵥ (fun j : Fin N => if j.val + 1 = N then (1 : ℤ) else 0) = IsCoreArithmeticLtPred92 v (N - 1) := by
      rw [← core_arithmetic_eq_of_sum_lem_54]
      simp only [dotProduct, mul_ite, mul_one, mul_zero]
      refine Finset.sum_congr rfl fun j _ => ?_
      have := j.isLt
      by_cases h : j.val + 1 = N
      · rw [if_pos h, if_pos (by omega)]
      · rw [if_neg h, if_neg (by omega)]
    rw [e, hy, abs_le]; omega
  · intro μ hμ m m' hm hm'
    have hM := h_step_hyp_62824 μ hμ
    set F : ℕ → ℤ := fun i => (fun j : Fin N => IsMatrixLePred i N j.val) ⬝ᵥ μ with h_step_hyp_33128
    have hE : ∀ i, i < N → |F i| ≤ 1 := fun i hi => hM _ (core_arithmetic_eq_lem_23864 i hi)
    have hD : ∀ i j, i < j → j < N → |F i - F j| ≤ 1 := by
      intro i j hij hj
      have e : F i - F j = (fun q : Fin N => IsMatrixLePred i j q.val) ⬝ᵥ μ := by
        simp only [h_step_hyp_33128]; rw [← sub_dotProduct]; congr 1; funext q
        have := q.isLt; simp only [Pi.sub_apply, IsMatrixLePred]; omega
      rw [e]; exact hM _ (core_arithmetic_exists_lem_152 i j hij (by omega))
    have hP : ∀ i j, i < j → j < N → |F i + F j| ≤ 1 := by
      intro i j hij hj
      have e : F i + F j = (fun q : Fin N => IsAbsLePred186 N i j q.val) ⬝ᵥ μ := by
        simp only [h_step_hyp_33128]; rw [← add_dotProduct]; rfl
      rw [e]; exact hM _ (core_arithmetic_eq_lem_15906 i j hij hj)
    have IsConvexMeasureExistsPred82 : ∀ p, N ≤ p → F p = 0 := by
      intro p hp
      have e : (fun q : Fin N => IsMatrixLePred p N q.val) = 0 := by
        funext q; have := q.isLt; simp only [Pi.zero_apply, IsMatrixLePred]; omega
      simp only [h_step_hyp_33128]; rw [e, zero_dotProduct]
    have hμ' : ∀ j : Fin N, μ j = F j.val - F (j.val + 1) := by
      intro j
      have e : (fun q : Fin N => IsMatrixLePred j.val N q.val) - (fun q : Fin N => IsMatrixLePred (j.val + 1) N q.val) = Pi.single j 1 := by
        funext q; have := q.isLt; have := j.isLt
        simp only [Pi.sub_apply, IsMatrixLePred, Pi.single_apply, Fin.ext_iff]; omega
      simp only [h_step_hyp_33128]; rw [← sub_dotProduct, e, single_dotProduct, one_mul]
    obtain ⟨_, hd⟩ := core_arithmetic_prop_lem_3494 hm
    obtain ⟨_, hd'⟩ := core_arithmetic_prop_lem_3494 hm'
    by_cases core_arithmetic_eq_lem_7230 : ∀ i, i < N → F i = 0
    · have e : μ = 0 := by
        funext j; rw [hμ' j, core_arithmetic_eq_lem_7230 j.val j.isLt]
        by_cases h : j.val + 1 < N
        · rw [core_arithmetic_eq_lem_7230 _ h]; simp
        · rw [IsConvexMeasureExistsPred82 _ (by omega)]; simp
      rw [e, dotProduct_zero]; norm_num
    · push_neg at core_arithmetic_eq_lem_7230
      obtain ⟨i0, matrix_linear_eq_zero_lem_1390, coeff_ne_zero_of_val_lem⟩ := core_arithmetic_eq_lem_7230
      have hε : F i0 = 1 ∨ F i0 = -1 := by have := hE i0 matrix_linear_eq_zero_lem_1390; rw [abs_le] at this; omega
      have h_ne_hyp_92 : ∀ j, j < N → j ≠ i0 → F j = 0 := by
        intro j hj hji
        rcases lt_or_gt_of_ne hji with h | h
        · have h1 := hD j i0 h matrix_linear_eq_zero_lem_1390; have h2 := hP j i0 h matrix_linear_eq_zero_lem_1390; rw [abs_le] at h1 h2; omega
        · have h1 := hD i0 j h hj; have h2 := hP i0 j h hj; rw [abs_le] at h1 h2; omega
      have h_step_hyp_38258 : ∀ p, F p = if p = i0 then F i0 else 0 := by
        intro p
        by_cases hp : p < N
        · by_cases h : p = i0
          · subst h; simp
          · rw [if_neg h]; exact h_ne_hyp_92 p hp h
        · rw [IsConvexMeasureExistsPred82 p (by omega), if_neg (by omega)]
      have h_exp_le_hyp_42 : μ = fun j : Fin N => (if j.val = i0 then F i0 else 0) - (if j.val + 1 = i0 then F i0 else 0) := by
        funext j; rw [hμ' j, h_step_hyp_38258 j.val, h_step_hyp_38258 (j.val + 1)]
      have key : (m - m') ⬝ᵥ (fun j : Fin N => (if j.val = i0 then F i0 else 0) - (if j.val + 1 = i0 then F i0 else 0))
          = F i0 * (IsCoreArithmeticLtPred92 (m - m') i0 - (if 0 < i0 then IsCoreArithmeticLtPred92 (m - m') (i0 - 1) else 0)) := by
        have t1 : (m - m') ⬝ᵥ (fun j : Fin N => if j.val = i0 then F i0 else 0) = F i0 * IsCoreArithmeticLtPred92 (m - m') i0 := by
          simp only [dotProduct, mul_ite, mul_zero]
          rw [← core_arithmetic_eq_of_sum_lem_54, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
        have t2 : (m - m') ⬝ᵥ (fun j : Fin N => if j.val + 1 = i0 then F i0 else 0)
            = F i0 * (if 0 < i0 then IsCoreArithmeticLtPred92 (m - m') (i0 - 1) else 0) := by
          simp only [dotProduct, mul_ite, mul_zero]
          by_cases h0 : 0 < i0
          · rw [if_pos h0, ← core_arithmetic_eq_of_sum_lem_54, Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ => by
              by_cases h : j.val + 1 = i0
              · rw [if_pos h, if_pos (by omega)]; ring
              · rw [if_neg h, if_neg (by omega), mul_zero]
          · simp only [h0, if_false, mul_zero]
            exact Finset.sum_eq_zero fun j _ => by rw [if_neg (by omega)]
        have e : (fun j : Fin N => (if j.val = i0 then F i0 else 0) - (if j.val + 1 = i0 then F i0 else 0))
            = (fun j : Fin N => if j.val = i0 then F i0 else 0) - (fun j : Fin N => if j.val + 1 = i0 then F i0 else 0) := rfl
        rw [e, dotProduct_sub, t1, t2]; ring
      have a1 := hd i0 matrix_linear_eq_zero_lem_1390
      have a2 := hd' i0 matrix_linear_eq_zero_lem_1390
      rw [h_exp_le_hyp_42, key, core_arithmetic_lt_lem_616, core_arithmetic_lt_lem_616]
      rcases hε with h | h <;> rw [h] <;> omega

end h_step_hyp_56

section IsMatrixExistsPred120
open CartanMatrix

theorem core_arithmetic_eq_of_matrix_lem_556 {ι : Type} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℤ} {μ : ι → ℤ}
    (h : IsAbsLePred64 M μ) (k : ι) : IsAbsLePred64 M (μ - μ k • fun j => M j k) := by
  intro v core_arithmetic_eq_lem_15176
  have h1 := h _ (core_arithmetic_prop_of_matrix_lem_132 core_arithmetic_eq_lem_15176 k)
  have e : (v - Pi.single k ((v ᵥ* M) k)) ⬝ᵥ μ = v ⬝ᵥ (μ - μ k • fun j => M j k) := by
    simp only [sub_dotProduct, dotProduct_sub, dotProduct_smul, single_dotProduct, smul_eq_mul, vecMul]
    ring
  rwa [e] at h1

theorem abs_eq_zero_lem_192 (μ : Fin 8 → ℤ) (h : IsAbsLePred64 E₈ μ) : μ = 0 := by
  have artin_galois_le_lem_2234 : ∀ μ : Fin 8 → ℤ, IsAbsLePred64 E₈ μ → ∀ i, |μ i| ≤ 1 := fun μ h i => by
    simpa [single_dotProduct] using h _ (matrix_eq_lem_2108 E₈ i)
  have hθ : ComplexAnalyticNs2 E₈ ![2, 3, 4, 6, 5, 4, 3, 2] := ⟨0, ![-1, -3, -4, -6, -5, -4, -3, -2], core_arithmetic_prop_of_matrix_lem_50 (core_arithmetic_prop_of_matrix_lem_50 (core_arithmetic_prop_of_matrix_lem_50 (core_arithmetic_prop_of_matrix_lem_50 (core_arithmetic_prop_of_matrix_lem_50 (core_arithmetic_prop_of_matrix_lem_50 (core_arithmetic_prop_of_matrix_lem_50 (core_arithmetic_prop_of_matrix_lem_50 (core_arithmetic_prop_of_matrix_lem_50 (core_arithmetic_prop_of_matrix_lem_50 (core_arithmetic_prop_of_matrix_lem_50 (core_arithmetic_prop_of_matrix_lem_50 (core_arithmetic_prop_of_matrix_lem_50 (core_arithmetic_prop_of_matrix_lem_50 (core_arithmetic_prop_of_matrix_lem_50 (core_arithmetic_prop_of_matrix_lem_50 (core_arithmetic_prop_of_matrix_lem_50 (core_arithmetic_prop_of_matrix_lem_50 (core_arithmetic_prop_of_matrix_lem_50 (core_arithmetic_prop_of_matrix_lem_50 (core_arithmetic_prop_of_matrix_lem_50 (core_arithmetic_prop_of_matrix_lem_50 (core_arithmetic_prop_of_matrix_lem_50 (core_arithmetic_prop_of_matrix_lem_50 (core_arithmetic_prop_of_matrix_lem_50 (core_arithmetic_prop_of_matrix_lem_50 (core_arithmetic_prop_of_matrix_lem_50 (core_arithmetic_prop_of_matrix_lem_50 (AbsVariant.z) 2 ![0, 0, -1, 0, 0, 0, 0, 0] (by decide)) 3 ![0, 0, -1, -1, 0, 0, 0, 0] (by decide)) 1 ![0, -1, -1, -1, 0, 0, 0, 0] (by decide)) 4 ![0, -1, -1, -1, -1, 0, 0, 0] (by decide)) 3 ![0, -1, -1, -2, -1, 0, 0, 0] (by decide)) 2 ![0, -1, -2, -2, -1, 0, 0, 0] (by decide)) 5 ![0, -1, -2, -2, -1, -1, 0, 0] (by decide)) 4 ![0, -1, -2, -2, -2, -1, 0, 0] (by decide)) 3 ![0, -1, -2, -3, -2, -1, 0, 0] (by decide)) 1 ![0, -2, -2, -3, -2, -1, 0, 0] (by decide)) 6 ![0, -2, -2, -3, -2, -1, -1, 0] (by decide)) 5 ![0, -2, -2, -3, -2, -2, -1, 0] (by decide)) 4 ![0, -2, -2, -3, -3, -2, -1, 0] (by decide)) 3 ![0, -2, -2, -4, -3, -2, -1, 0] (by decide)) 2 ![0, -2, -3, -4, -3, -2, -1, 0] (by decide)) 0 ![-1, -2, -3, -4, -3, -2, -1, 0] (by decide)) 7 ![-1, -2, -3, -4, -3, -2, -1, -1] (by decide)) 6 ![-1, -2, -3, -4, -3, -2, -2, -1] (by decide)) 5 ![-1, -2, -3, -4, -3, -3, -2, -1] (by decide)) 4 ![-1, -2, -3, -4, -4, -3, -2, -1] (by decide)) 3 ![-1, -2, -3, -5, -4, -3, -2, -1] (by decide)) 1 ![-1, -3, -3, -5, -4, -3, -2, -1] (by decide)) 2 ![-1, -3, -4, -5, -4, -3, -2, -1] (by decide)) 3 ![-1, -3, -4, -6, -4, -3, -2, -1] (by decide)) 4 ![-1, -3, -4, -6, -5, -3, -2, -1] (by decide)) 5 ![-1, -3, -4, -6, -5, -4, -2, -1] (by decide)) 6 ![-1, -3, -4, -6, -5, -4, -3, -1] (by decide)) 7 ![-1, -3, -4, -6, -5, -4, -3, -2] (by decide), by decide⟩
  have hw : ∀ k : Fin 8, (![46, 68, 91, 135, 110, 84, 57, 29] ⬝ᵥ fun j => E₈ j k) = 1 := by decide
  have bound : ∀ μ : Fin 8 → ℤ, IsAbsLePred64 E₈ μ → ![46, 68, 91, 135, 110, 84, 57, 29] ⬝ᵥ μ ≤ 620 := by
    intro μ hμ
    have := artin_galois_le_lem_2234 μ hμ
    have t0 := this 0; have t1 := this 1; have t2 := this 2; have matrix_linear_le_lem_2088 := this 3
    have matrix_linear_lt_lem_352 := this 4; have matrix_linear_eq_lem_12402 := this 5; have matrix_linear_prop_lem_1706 := this 6; have matrix_linear_eq_lem_1684 := this 7
    rw [abs_le] at t0 t1 t2 matrix_linear_le_lem_2088 matrix_linear_lt_lem_352 matrix_linear_eq_lem_12402 matrix_linear_prop_lem_1706 matrix_linear_eq_lem_1684
    simp only [dotProduct, Fin.sum_univ_succ, Fin.sum_univ_zero]
    simp
    omega
  have step : ∀ μ : Fin 8 → ℤ, IsAbsLePred64 E₈ μ → μ ≠ 0 → ∃ μ' : Fin 8 → ℤ, IsAbsLePred64 E₈ μ' ∧ μ' ≠ 0 ∧
      ![46, 68, 91, 135, 110, 84, 57, 29] ⬝ᵥ μ' = ![46, 68, 91, 135, 110, 84, 57, 29] ⬝ᵥ μ + 1 := by
    intro μ hμ coeff_ne_zero_of_val_lem
    by_cases hdom : ∀ k, 0 ≤ μ k
    · exfalso
      obtain ⟨k, hk⟩ := Function.ne_iff.mp coeff_ne_zero_of_val_lem
      have r := hμ _ hθ
      have := artin_galois_le_lem_2234 μ hμ
      have t0 := this 0; have t1 := this 1; have t2 := this 2; have matrix_linear_le_lem_2088 := this 3
      have matrix_linear_lt_lem_352 := this 4; have matrix_linear_eq_lem_12402 := this 5; have matrix_linear_prop_lem_1706 := this 6; have matrix_linear_eq_lem_1684 := this 7
      have d0 := hdom 0; have d1 := hdom 1; have d2 := hdom 2; have d3 := hdom 3
      have core_arithmetic_le_lem_3474 := hdom 4; have combinatorics_graph_eq_lem_3330 := hdom 5; have matrix_eq_zero_lem_198 := hdom 6; have h_eq_hyp_9174 := hdom 7
      rw [abs_le] at t0 t1 t2 matrix_linear_le_lem_2088 matrix_linear_lt_lem_352 matrix_linear_eq_lem_12402 matrix_linear_prop_lem_1706 matrix_linear_eq_lem_1684 r
      simp only [dotProduct, Fin.sum_univ_succ, Fin.sum_univ_zero] at r
      simp at r
      fin_cases k <;> simp at hk <;> omega
    · push_neg at hdom
      obtain ⟨k, hk⟩ := hdom
      have schemes_curves_mem_lem_272 := artin_galois_le_lem_2234 μ hμ k
      rw [abs_le] at schemes_curves_mem_lem_272
      refine ⟨μ - μ k • fun j => E₈ j k, core_arithmetic_eq_of_matrix_lem_556 hμ k, ?_, ?_⟩
      · intro h0
        have h1 := congrFun h0 k
        have h2 : E₈ k k = 2 := E_diag 8 k
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, h2, Pi.zero_apply] at h1
        omega
      · rw [dotProduct_sub, dotProduct_smul, hw k, smul_eq_mul]; omega
  have key : ∀ d : ℕ, ∀ μ : Fin 8 → ℤ, IsAbsLePred64 E₈ μ → μ ≠ 0 →
      620 - ![46, 68, 91, 135, 110, 84, 57, 29] ⬝ᵥ μ ≤ d → False := by
    intro d
    induction d with
    | zero =>
      intro μ hμ coeff_ne_zero_of_val_lem hd
      obtain ⟨μ', h1, _, h3⟩ := step μ hμ coeff_ne_zero_of_val_lem
      have := bound μ' h1
      omega
    | succ d ih =>
      intro μ hμ coeff_ne_zero_of_val_lem hd
      obtain ⟨μ', h1, h2, h3⟩ := step μ hμ coeff_ne_zero_of_val_lem
      exact ih μ' h1 h2 (by push_cast at hd ⊢; omega)
  by_contra coeff_ne_zero_of_val_lem
  exact key (620 - ![46, 68, 91, 135, 110, 84, 57, 29] ⬝ᵥ μ).toNat μ h coeff_ne_zero_of_val_lem (Int.self_le_toNat _)

end IsMatrixExistsPred120

section MatrixLinearNs1090
open CartanMatrix

theorem core_arithmetic_prop_lem_2960 (hD : IsMatrixLePred18)
    (hB : ∀ N, 0 < N → ∀ 𝓜 : Set (Fin N → ℤ), (∀ μ ∈ 𝓜, IsAbsLePred64 (B N) μ) → Ab (B N) 𝓜)
    (hC : ∀ N, 0 < N → ∀ 𝓜 : Set (Fin N → ℤ), (∀ μ ∈ 𝓜, IsAbsLePred64 (C N) μ) → Ab (C N) 𝓜) : IsMatrixExistsPred228 := by
  intro r M 𝓜 hM h_step_hyp_62824 ⟨core_arithmetic_ne_zero_lem_264, hμ0, coeff_ne_zero_of_val_lem⟩
  cases r with
  | zero => exact absurd (funext fun i => i.elim0) coeff_ne_zero_of_val_lem
  | succ k =>
    have pull : ∀ {s : ℕ} (X : Matrix (Fin s) (Fin s) ℤ) (e : Fin (k + 1) ≃ Fin s), reindex e e M = X →
        ∀ a b, X (e a) (e b) = M a b := by
      intro s X e he a b; subst he; simp [reindex_apply]
    have push : ∀ {s : ℕ} (X : Matrix (Fin s) (Fin s) ℤ) (e : Fin (k + 1) ≃ Fin s),
        (∀ a b, X (e a) (e b) = M a b) → ∀ μ, IsAbsLePred64 M μ → IsAbsLePred64 X (μ ∘ e.symm) := by
      intro s X e hX μ hμ
      exact core_arithmetic_prop_of_matrix_lem_62 (M := X) (X := M) e.symm (fun a b => by rw [← hX (e.symm a) (e.symm b)]; simp) hμ
    have matrixLinearDef_184 : ∀ {s : ℕ} (X : Matrix (Fin s) (Fin s) ℤ) (e : Fin (k + 1) ≃ Fin s), reindex e e M = X →
        (∀ 𝓝 : Set (Fin s → ℤ), (∀ μ ∈ 𝓝, IsAbsLePred64 X μ) → Ab X 𝓝) → Ab M 𝓜 := by
      intro s X e he hX
      have hX' := pull X e he
      exact core_arithmetic_prop_of_matrix_lem_74 e hX' (𝓝 := (fun μ => μ ∘ e.symm) '' 𝓜) (fun μ hμ => ⟨μ, hμ, rfl⟩)
        (hX _ (by rintro _ ⟨μ, hμ, rfl⟩; exact push X e hX' μ (h_step_hyp_62824 μ hμ)))
    have deg_prod_eq_lem : ∀ {s : ℕ} (X : Matrix (Fin s) (Fin s) ℤ) (e : Fin (k + 1) ≃ Fin s), reindex e e M = X →
        (∀ μ, IsAbsLePred64 X μ → μ = 0) → False := by
      intro s X e he hX
      apply coeff_ne_zero_of_val_lem
      have h0 := hX _ (push X e (pull X e he) core_arithmetic_ne_zero_lem_264 (h_step_hyp_62824 core_arithmetic_ne_zero_lem_264 hμ0))
      funext a; simpa using congrFun h0 (e a)
    rcases hD k M hM with ⟨e, he⟩ | ⟨e, he⟩ | ⟨e, he⟩ | ⟨h3, e, he⟩ | core_arithmetic_eq_lem_23628 | h7 | ⟨e, he⟩ | ⟨e, he⟩ | ⟨e, he⟩
    · exact Or.inl (matrixLinearDef_184 _ e he (core_arithmetic_prop_lem_614 _ (by omega)))
    · exact Or.inl (matrixLinearDef_184 _ e he (hB _ (by omega)))
    · exact Or.inl (matrixLinearDef_184 _ e he (hC _ (by omega)))
    · exact Or.inr (Or.inr (Or.inr ⟨by omega, e, he⟩))
    · exact Or.inr (Or.inl core_arithmetic_eq_lem_23628)
    · exact Or.inr (Or.inr (Or.inl h7))
    · exact (deg_prod_eq_lem _ e he abs_eq_zero_lem_192).elim
    · exact (deg_prod_eq_lem _ e he core_arithmetic_eq_zero_lem_336).elim
    · exact (deg_prod_eq_lem _ e he core_arithmetic_eq_zero_lem_386).elim

theorem core_arithmetic_eq_lem_7580 (hD : IsMatrixLePred18) : IsMatrixExistsPred228 := core_arithmetic_prop_lem_2960 hD core_arithmetic_prop_lem_1076 core_arithmetic_prop_lem_2594

theorem core_arithmetic_eq_lem_20314 : IsMatrixExistsPred228 := core_arithmetic_eq_lem_7580 PureShimura.LT.core_arithmetic_exists_lem_226

end MatrixLinearNs1090

end PureShimura.Lie
