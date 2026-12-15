module
public import Proofs.MatrixLinear.MatrixLinearNs2264SubmoduleExistsPred32
public import Proofs.MatrixLinear.MatrixLinearNs58MatrixLinear332

@[expose] public section

noncomputable section
namespace Arithmetic2.V.MatrixLinearNs768.MatrixLinearNs2264

open Arithmetic2.V.MatrixLinearNs1664.MatrixLinearNs2264 (abs_sum_exists_of_deg_lem MatrixLinearNs58)
open Arithmetic2.V.MatrixLinearNs1664.MatrixLinearNs2264.MatrixLinearNs58 (matrixLinearDef_770 matrix_linear_prop_lem_332)
open Fintype (card)

variable {K : Type} [Field K] [CharZero K] {r : ℕ} {τ : Type}

private def IsSubmoduleAbsLtPred4 (v : Fin r → Derivation ℚ K K) (x : τ → K) (j : ℕ) : Submodule K (τ → K) :=
  Submodule.span K (matrixLinearDef_770 v x '' {p | p.1 < j})

private def IsMatrixLinearLtPred36 (v : Fin r → Derivation ℚ K K) (x : τ → K) (j : ℕ) : Prop :=
  ∀ a : Fin j → Fin r, matrixLinearDef_770 v x ⟨j, a⟩ ∈ IsSubmoduleAbsLtPred4 v x j

private theorem matrix_linear_mem_lem_656 (v : Fin r → Derivation ℚ K K) (x : τ → K) {j : ℕ}
    (p : Σ m, Fin m → Fin r) (hp : p.1 < j) : matrixLinearDef_770 v x p ∈ IsSubmoduleAbsLtPred4 v x j :=
  Submodule.subset_span ⟨p, hp, rfl⟩

private theorem matrix_linear_le_lem_1618 (v : Fin r → Derivation ℚ K K) (x : τ → K) {j k : ℕ} (h : j ≤ k) :
    IsSubmoduleAbsLtPred4 v x j ≤ IsSubmoduleAbsLtPred4 v x k :=
  Submodule.span_mono (Set.image_mono fun _ hp => lt_of_lt_of_le hp h)

private theorem matrix_linear_mem_lem_1092 (v : Fin r → Derivation ℚ K K) (x : τ → K) {j : ℕ}
    (b : Fin r) {y : τ → K} (hy : y ∈ IsSubmoduleAbsLtPred4 v x j) :
    (fun l => v b (y l)) ∈ IsSubmoduleAbsLtPred4 v x (j + 1) := by
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨⟨m, a⟩, hm, rfl⟩ := hy
    have hm' : m < j := hm
    have artin_galois_le_lem_3434 : (fun l => v b (matrixLinearDef_770 v x ⟨m, a⟩ l)) = matrixLinearDef_770 v x ⟨m + 1, Fin.cons b a⟩ := by
      funext l
      simp only [matrixLinearDef_770, matrix_linear_prop_lem_332]
    rw [artin_galois_le_lem_3434]
    exact matrix_linear_mem_lem_656 v x _ (show m + 1 < j + 1 by omega)
  | zero =>
    convert (IsSubmoduleAbsLtPred4 v x (j + 1)).zero_mem using 1
    funext l
    simp
  | add y z _ _ hy hz =>
    have hsum : (fun l => v b ((y + z) l)) = (fun l => v b (y l)) + fun l => v b (z l) := by
      funext l
      simp
    rw [hsum]
    exact add_mem hy hz
  | smul k y hy' hy =>
    have mvpoly_poly_tot_deg_le_lem_206 : (fun l => v b ((k • y) l)) = k • (fun l => v b (y l)) + v b k • y := by
      funext l
      simp only [Pi.smul_apply, smul_eq_mul, Derivation.leibniz, Pi.add_apply]
      ring
    rw [mvpoly_poly_tot_deg_le_lem_206]
    exact add_mem (Submodule.smul_mem _ _ hy)
      (Submodule.smul_mem _ _ (matrix_linear_le_lem_1618 v x (Nat.le_succ j) hy'))

private theorem matrix_linear_prop_lem_1492 (v : Fin r → Derivation ℚ K K) (x : τ → K) {j : ℕ}
    (h : IsMatrixLinearLtPred36 v x j) : IsMatrixLinearLtPred36 v x (j + 1) := by
  intro a
  have artin_galois_le_lem_3434 : matrixLinearDef_770 v x ⟨j + 1, a⟩ = fun l => v (a 0) (matrixLinearDef_770 v x ⟨j, Fin.tail a⟩ l) := by
    funext l
    conv_lhs => rw [← Fin.cons_self_tail a]
    simp only [matrixLinearDef_770, matrix_linear_prop_lem_332]
  rw [artin_galois_le_lem_3434]
  exact matrix_linear_mem_lem_1092 v x (a 0) (h _)

private theorem matrix_linear_prop_lem_310 (v : Fin r → Derivation ℚ K K) (x : τ → K) {j k : ℕ}
    (h : IsMatrixLinearLtPred36 v x j) (hjk : j ≤ k) : IsMatrixLinearLtPred36 v x k := by
  induction k, hjk using Nat.le_induction with
  | base => exact h
  | succ k _ ih => exact matrix_linear_prop_lem_1492 v x ih

private theorem matrix_linear_le_lem_466 (v : Fin r → Derivation ℚ K K) (x : τ → K) {j : ℕ}
    (h : IsMatrixLinearLtPred36 v x j) : IsSubmoduleAbsLtPred4 v x (j + 1) ≤ IsSubmoduleAbsLtPred4 v x j := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨⟨m, a⟩, hm, rfl⟩
  have hm' : m < j + 1 := hm
  rcases Nat.lt_succ_iff_lt_or_eq.mp hm' with hlt | rfl
  · exact matrix_linear_mem_lem_656 v x _ hlt
  · exact h a

private theorem matrix_linear_eq_of_submodule_lem_54 (v : Fin r → Derivation ℚ K K) (x : τ → K)
    (htop : Submodule.span K (Set.range (matrixLinearDef_770 v x)) = ⊤) {j : ℕ} (h : IsMatrixLinearLtPred36 v x j) :
    IsSubmoduleAbsLtPred4 v x j = ⊤ := by
  have hle : ∀ k, j ≤ k → IsSubmoduleAbsLtPred4 v x k ≤ IsSubmoduleAbsLtPred4 v x j := by
    intro k hjk
    induction k, hjk using Nat.le_induction with
    | base => exact le_rfl
    | succ k hjk ih => exact (matrix_linear_le_lem_466 v x (matrix_linear_prop_lem_310 v x h hjk)).trans ih
  refine eq_top_iff.mpr ?_
  rw [← htop]
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨p, rfl⟩
  exact hle (max j (p.1 + 1)) (le_max_left _ _)
    (matrix_linear_mem_lem_656 v x p (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)))

private theorem finrank_le_of_submodule_lem_14 [Fintype τ] (v : Fin r → Derivation ℚ K K) (x : τ → K)
    (htop : Submodule.span K (Set.range (matrixLinearDef_770 v x)) = ⊤) (j : ℕ) :
    IsSubmoduleAbsLtPred4 v x j = ⊤ ∨ j ≤ Module.finrank K (IsSubmoduleAbsLtPred4 v x j) := by
  induction j with
  | zero => exact Or.inr (Nat.zero_le _)
  | succ j ih =>
    by_cases hs : IsMatrixLinearLtPred36 v x j
    · left
      have hmono := matrix_linear_le_lem_1618 v x (Nat.le_succ j)
      rw [matrix_linear_eq_of_submodule_lem_54 v x htop hs] at hmono
      exact top_le_iff.mp hmono
    · right
      obtain ⟨a, ha⟩ := not_forall.mp hs
      have hlt : IsSubmoduleAbsLtPred4 v x j < IsSubmoduleAbsLtPred4 v x (j + 1) := by
        refine lt_of_le_of_ne (matrix_linear_le_lem_1618 v x (Nat.le_succ j)) fun heq => ha ?_
        rw [heq]
        exact matrix_linear_mem_lem_656 v x ⟨j, a⟩ (Nat.lt_succ_self j)
      rcases ih with h | h
      · exact (ha (by rw [h]; exact Submodule.mem_top)).elim
      · have := Submodule.finrank_lt_finrank_of_lt hlt
        omega

private theorem matrix_linear_eq_of_submodule_lem_56 [Fintype τ] (v : Fin r → Derivation ℚ K K) (x : τ → K)
    (htop : Submodule.span K (Set.range (matrixLinearDef_770 v x)) = ⊤) : IsSubmoduleAbsLtPred4 v x (card τ) = ⊤ := by
  rcases finrank_le_of_submodule_lem_14 v x htop (card τ) with h | h
  · exact h
  · apply Submodule.eq_top_of_finrank_eq
    have hle := Submodule.finrank_le (IsSubmoduleAbsLtPred4 v x (card τ))
    rw [Module.finrank_fintype_fun_eq_card] at hle ⊢
    omega

theorem matrix_linear_eq_lem_2858 : IsMatrixLinearEqPred1350 := by
  intro hW K _ _ r τ _ _ v x hx
  obtain ⟨m₀, a₀, diff_det_eq_of_matrix_lem_6⟩ := hW K r τ v x hx
  have htop : Submodule.span K (Set.range (matrixLinearDef_770 v x)) = ⊤ := by
    have hli : LinearIndependent K fun b => matrixLinearDef_770 v x ⟨m₀ b, a₀ b⟩ :=
      Matrix.linearIndependent_rows_iff_isUnit.mpr
        ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr diff_det_eq_of_matrix_lem_6))
    have h1 := hli.span_eq_top_of_card_eq_finrank' (Module.finrank_fintype_fun_eq_card K).symm
    refine top_le_iff.mp ?_
    rw [← h1]
    exact Submodule.span_mono (Set.range_subset_iff.mpr fun b => ⟨_, rfl⟩)
  obtain ⟨s, hs, h_mem_hyp_2074, hli⟩ := exists_linearIndependent K (matrixLinearDef_770 v x '' {p | p.1 < card τ})
  have h_mem_hyp_2526 : ⊤ ≤ Submodule.span K (Set.range ((↑) : s → τ → K)) := by
    rw [Subtype.range_coe, h_mem_hyp_2074]
    exact (matrix_linear_eq_of_submodule_lem_56 v x htop).ge
  let e : τ ≃ s := (Pi.basisFun K τ).indexEquiv (Module.Basis.mk hli h_mem_hyp_2526)
  have hmem : ∀ b, ∃ p : Σ m, Fin m → Fin r, p.1 < card τ ∧ matrixLinearDef_770 v x p = (e b : τ → K) :=
    fun b => hs (e b).2
  choose p hp hpe using hmem
  refine ⟨fun b => (p b).1, fun b => (p b).2, hp, ?_⟩
  have hM : (Matrix.of fun b l => abs_sum_exists_of_deg_lem (v ∘ (p b).2) (x l)) = Matrix.of fun b => (e b : τ → K) := by
    ext b l
    exact congrFun (hpe b) l
  rw [hM, ← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det,
    ← Matrix.linearIndependent_rows_iff_isUnit]
  exact hli.comp e e.injective

end Arithmetic2.V.MatrixLinearNs768.MatrixLinearNs2264
