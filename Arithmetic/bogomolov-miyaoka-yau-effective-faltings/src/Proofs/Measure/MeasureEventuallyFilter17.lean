module

public import Proofs.Measure.MeasureEventuallyFilterLe28
import Proofs.Measure.MeasureMatrixEventually2

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace aux_sym_4249.AuxNs1028

namespace AuxNs2914
variable {R : AuxNs6363} {a b c : ℕ → ℕ} (W : AuxNs2914 R a b c)
theorem of_eventually_filter_lem_46 (hn : 0 < R.n) {u : ℕ → ℕ} (h : (aux_sym_360.inf u).AuxNs149 R) {w w' : ℕ → ℝ}
    (hw : R.AuxNs2477 w) (hw' : R.AuxNs2477 w')
    (h1 : ∀ᶠ i in (R.U : Filter ℕ), Real.log (u i) + Real.log (R.J i) ≤ w' i)
    (h2 : ∀ᶠ i in (R.U : Filter ℕ), w' i + Real.log (u i) + 5 * Real.log (R.J i) ≤ w i) :
    W.toAuxStruct239.AuxNs57 (.inf u) Set.univ w w' := by
  intro σ _ _ Z z α γ x aux_sym_8036 aux_sym_5944 hα hγ _ hx
  subst hα hγ
  let y : Fin 2 → Fin R.n → ℝ≥0 := ![fun j => x (α, j), fun j => x (γ, j)]
  rw [aux_sym_360.aux_sym_199, one_smul]
  refine dist_le_zero.1 (W.toAuxStruct239.dist_le_of_nnreal_lem_24 h _ _ 0
    √(∑ b, ∑ j : Fin R.n, ∑ j' : Fin R.n, (y b j : ℝ) * y b j' * ((min (j : ℕ) j' + 1) * W.κ)) fun m => ?_)
  obtain ⟨C, -, -, hC⟩ := AuxNs6363.aux_exists_lem_49 aux_sym_5944.1 fun k : Fin m × Fin 2 => AuxNs1547.of_eventually_filter_lem_40 hw hw' h2 k.2
  have aux_sym_662 : R.AuxNs212 (Sum.elim Z C) _ := hC (fun β _ v => v β) z aux_sym_5944
  have h_step_5306 := AuxNs1547.of_eventually_filter_lem_16 aux_sym_662 (Sum.inl_injective.ne aux_sym_8036) (by
    filter_upwards [h2, AuxNs1547.eventually_filter_le_lem_37] with i h₁ h₂
    change z γ i + Real.log (R.J i) ≤ z α i
    linarith [Real.log_natCast_nonneg (u i)])
  have aux_sym_425 := AuxStruct239.AuxStruct302.aux_lem_28384 aux_sym_662
  have h_step_36667 := AuxStruct239.AuxStruct302.aux_lem_28384 h_step_5306
  have clean := @W.aux_lem_26940 R a b c hn _ h (h.2.2 u rfl)
  refine ⟨_, inferInstance, _, _, AuxNs1547.ext m x, AuxNs1547.ext m x, AuxNs1547.aux_decl_2 σ y, AuxNs1547.aux_decl_2 σ y, h_step_36667, aux_sym_425,
    clean _ _ h_step_5306 fun _ => trivial, clean _ _ aux_sym_662 fun _ => trivial, ?_, AuxNs1547.eq_of_nnreal_lem_103 _ aux_sym_425 x,
    AuxNs1547.eq_of_nnreal_lem_463 _ aux_sym_425 h_step_36667 y, fun l => ?_, fun l l' e => ?_, fun l => dist_le_zero.2 ?_⟩
  · rw [AuxNs1547.eq_of_nnreal_lem_103 _ h_step_36667, Function.update_comp_eq_of_injective _ Sum.inl_injective]
    rfl
  · refine Real.le_sqrt_of_sq_le (le_of_eq ?_)
    rw [AuxNs4291.aux_sym_9005, AuxNs1547.sum_eq_of_nnreal_lem_10 _ h_step_36667, ite_eq_left rfl]
  · exact (AuxNs1547.sum_eq_of_nnreal_lem_10 _ h_step_36667 y l l').trans (ite_eq_right e)
  · refine AuxNs1547.aux_eq_lem_5911 W hn h (AuxNs1547.of_eventually_filter_lem_14 aux_sym_8036 h1 h2 l) aux_sym_662 ?_ (fun j => ?_) fun j => ?_
    · simpa [AuxNs1547.ext, AuxNs1547.aux_decl_2, y] using hx
    · simp [AuxNs1547.ext, AuxNs1547.aux_decl_2, y]
    · simp [AuxNs1547.ext, AuxNs1547.aux_decl_2, y]
theorem of_eventually_filter_lem_21 (hn : 0 < R.n) {𝔭 : aux_sym_360} (h : 𝔭.AuxNs149 R) (hd : 0 < 𝔭.depth R) {w w' : ℕ → ℝ} (hw : R.AuxNs2477 w)
    (hw' : R.AuxNs2477 w') (h1 : ∀ᶠ i in (R.U : Filter ℕ), Real.log (𝔭.u i) + Real.log (R.J i) ≤ w' i)
    (h2 : ∀ᶠ i in (R.U : Filter ℕ), w' i + Real.log (𝔭.u i) + 5 * Real.log (R.J i) ≤ w i) :
    W.toAuxStruct239.AuxNs57 𝔭 Set.univ w w' := by
  cases 𝔭 with
  | fin u => exact W.of_eventually_filter_lem_26 hn h hd hw hw' h1 h2
  | inf u => exact W.of_eventually_filter_lem_46 hn h hw hw' h1 h2
end AuxNs2914

end aux_sym_4249.AuxNs1028
