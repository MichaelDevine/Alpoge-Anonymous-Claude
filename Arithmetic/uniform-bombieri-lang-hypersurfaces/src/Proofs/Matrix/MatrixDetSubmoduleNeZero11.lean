module
public import Mathlib

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs890.AuxNs5351

theorem matrix_det_ne_zero_of_sum_lem {K ι n : Type} [Field K] [Finite ι] [Fintype n]
    [DecidableEq n]
    (Y : ι → n → K) (h : ∀ c : n → K, (∀ l, ∑ j, Y l j * c j = 0) → c = 0) :
    ∃ σ : n → ι, (Matrix.of fun i j => Y (σ i) j).det ≠ 0 := by
  classical
  set M : Matrix ι n K := Matrix.of Y
  have aux_sym_5181 : LinearMap.ker M.mulVecLin = ⊥ := by
    rw [Matrix.ker_mulVecLin_eq_bot_iff]
    intro c hc
    exact h c fun l => by simpa [Matrix.mulVec, dotProduct, M] using congrFun hc l
  have hrank : M.rank = Fintype.card n := by
    have := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
    rw [aux_sym_5181, finrank_bot, add_zero, Module.finrank_fintype_fun_eq_card] at this
    exact this
  have h_step_26873 : Submodule.span K (Set.range Y) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [Module.finrank_fintype_fun_eq_card, ← hrank, Matrix.rank_eq_finrank_span_row]
    rfl
  obtain ⟨κ, a, -, aux_sym_2720, hli⟩ := exists_linearIndependent' K Y
  let b : Module.Basis κ K (n → K) := Module.Basis.mk hli (aux_sym_2720.trans h_step_26873).ge
  let e : n ≃ κ := (Pi.basisFun K n).indexEquiv b
  refine ⟨a ∘ e, ?_⟩
  rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det,
    ← Matrix.linearIndependent_rows_iff_isUnit]
  exact hli.comp e e.injective

end aux_sym_5167.AuxNs890.AuxNs5351
