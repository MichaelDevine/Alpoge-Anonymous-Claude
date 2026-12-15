import Proofs.MatrixLinear.CoreArithmeticNs3662CoreArithmeticNs3992
import Proofs.CombinatoricsGraph.CoreArithmeticNs3662DenseContAbsLe
import Proofs.CoreArithmetic.MatrixLinearNs86CoreArithmeticEqPart5

namespace Arithmetic2.CoreArithmeticNs3662.MatrixLinearNs2608

open Module MatrixLinearNs86
open scoped Classical NNReal

theorem MatrixLinearNs1088.log_card_sum_le_lem_2 {Ω V : Type} [Field Ω] [AddCommGroup V] [Module Ω V] {b : Valuation Ω ℝ≥0} {ν : V → ℝ≥0}
    {W : Submodule Ω V} (h : AbelianHeightsNs22 b ν W) {κ : Type} [Fintype κ] (c : κ → Ω) (q : κ → V) (s : ℝ≥0)
    (hc : ∀ i, b (c i) ≤ s) (hq : ∀ i, q i ∈ W ∧ ν (q i) ≤ 1) : ν (∑ i, c i • q i) ≤ s := by
  obtain ⟨r, e, rfl, hon⟩ := h
  choose x hx using fun i => (Submodule.mem_span_range_iff_exists_fun Ω).1 (hq i).1
  rw [show ∑ i, c i • q i = ∑ j, (∑ i, c i * x i j) • e j by
    simp only [← hx, Finset.smul_sum, Finset.sum_smul, mul_smul]
    exact Finset.sum_comm, hon]
  refine Finset.sup_le fun j _ => b.map_sum_le fun i _ => ?_
  rw [map_mul]
  exact (mul_le_of_le_one_right' (((sum_le_lem_1456 hon).2 _ j).trans (hx i ▸ (hq i).2))).trans (hc i)

theorem matrix_linear_eq_lem_7574 : IsMatrixLinearEqPred46 := by
  intro PolynomialRingsNs712 polynomial_rings_iff_lem_218 matrixLinearDef_216 hb L Ω F _ _ _ _ _ _ t ht hg C n hn b q hq
  have mvpoly_poly_fld_6 : ∀ γ (a : Ω) f, C.ρ γ (a • f) = γ a • C.ρ γ f := fun γ a f => by
    rw [Algebra.smul_def, map_mul, C.mvpoly_poly_eq_lem_416, Algebra.smul_def]
  have one : ∀ n b, ∀ q ∈ C.X.R n 0, (∀ γ, C.ρ γ q = q) → C.ν n b q ≤ 1 → C.hat n b q ≤ 1 := fun n b q h1 h2 h3 =>
    csInf_le' ⟨1, fun _ => 1, fun _ => q, fun _ => ⟨h1, h2, h3⟩, by simp, by simp⟩
  obtain ⟨r, e, he, inv, witt_subspace_le_of_fin_place_ideal_lem_2, hon, rat⟩ := hb L Ω F t ht hg C b n hn
  have em : ∀ j, e j ∈ C.X.R n 0 := fun j => he ▸ Submodule.subset_span ⟨j, rfl⟩
  obtain ⟨x, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).1 (he.ge hq)
  refine ⟨MatrixLinearNs1088.log_card_sum_le_lem_2 (matrixLinearDef_216 L Ω F t ht hg C b n hn).1 _ _ _ ((sum_le_lem_1456 hon).2 x) fun j => ⟨em j, witt_subspace_le_of_fin_place_ideal_lem_2 j⟩, fun h => ?_,
    fun γ b' h => ?_, fun n' hn' q' hq' => ?_⟩
  · rw [hon]
    rcases (Finset.univ : Finset (Fin r)).eq_empty_or_nonempty with h0 | h0
    · exact ⟨0, zero_mem _, by simp [h0]⟩
    · obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup _ h0 fun j => b.1 (x j)
      exact ⟨_, rat x h j, hj⟩
  · have mv : ∀ q, C.ν n b' q = C.ν n b (C.ρ γ q) :=
      (polynomial_rings_iff_lem_218 Ω F C.X ⟨C.ρ γ, γ.toRingEquiv, C.mvpoly_poly_eq_lem_416 γ⟩ (C.fix γ)).2.2 n b.1 b'.1 h
    obtain ⟨r', e', matrix_linear_eq_zero_lem_1192, inv', h_step_hyp_33094, h_step_hyp_27716, -⟩ := hb L Ω F t ht hg C b' n hn
    refine ⟨mv _, le_antisymm ?_ ?_⟩
    · simp only [map_sum, mvpoly_poly_fld_6, inv]
      exact MatrixLinearNs1088.log_card_sum_le_lem_2 ⟨_, _, matrix_linear_eq_zero_lem_1192, h_step_hyp_27716⟩ _ _ _ (fun j => (h _).le.trans ((sum_le_lem_1456 hon).2 (fun j => γ (x j)) j))
        fun j => ⟨em j, one n b' _ (em j) (inv · j) (by rw [mv, inv]; exact witt_subspace_le_of_fin_place_ideal_lem_2 j)⟩
    · obtain ⟨x', hx'⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).1 (matrix_linear_eq_zero_lem_1192.ge hq)
      have em' : ∀ j, e' j ∈ C.X.R n 0 := fun j => matrix_linear_eq_zero_lem_1192 ▸ Submodule.subset_span ⟨j, rfl⟩
      rw [← hx']
      simp only [map_sum, mvpoly_poly_fld_6, inv']
      exact MatrixLinearNs1088.log_card_sum_le_lem_2 ⟨_, _, he, hon⟩ _ _ _ (fun j => (h _).ge.trans ((sum_le_lem_1456 h_step_hyp_27716).2 x' j))
        fun j => ⟨em' j, one n b _ (em' j) (inv' · j) (by rw [← inv' γ, ← mv]; exact h_step_hyp_33094 j)⟩
  · obtain ⟨r', e', matrix_linear_eq_zero_lem_1192, inv', h_step_hyp_33094, h_step_hyp_27716, -⟩ := hb L Ω F t ht hg C b n' hn'
    obtain ⟨r₂, e₂, he₂, -, -, h_step_hyp_61054, -⟩ := hb L Ω F t ht hg C b (n + n') (by omega)
    obtain ⟨x', rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).1 (matrix_linear_eq_zero_lem_1192.ge hq')
    rw [Finset.sum_mul_sum, ← Fintype.sum_prod_type']
    simp only [smul_mul_smul_comm]
    refine MatrixLinearNs1088.log_card_sum_le_lem_2 ⟨_, _, he₂, h_step_hyp_61054⟩ _ _ _ (fun y => ?_) fun y => ?_
    · rw [map_mul]
      exact mul_le_mul' ((sum_le_lem_1456 hon).2 x _) ((sum_le_lem_1456 h_step_hyp_27716).2 x' _)
    · obtain ⟨h1, h2⟩ := (matrixLinearDef_216 L Ω F t ht hg C b n hn).2 n' hn' _ (em y.1) _
        (matrix_linear_eq_zero_lem_1192 ▸ Submodule.subset_span ⟨y.2, rfl⟩ : e' y.2 ∈ _)
      exact ⟨h1, one _ b _ h1 (fun γ => by rw [map_mul, inv, inv']) (h2.trans (mul_le_one' (witt_subspace_le_of_fin_place_ideal_lem_2 _) (h_step_hyp_33094 _)))⟩

end Arithmetic2.CoreArithmeticNs3662.MatrixLinearNs2608
