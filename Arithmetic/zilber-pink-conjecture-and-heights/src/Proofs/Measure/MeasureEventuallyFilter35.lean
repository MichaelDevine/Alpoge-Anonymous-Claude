module
public import Proofs.Measure.MeasureEventuallyFilterEq8
import Proofs.Measure.MeasureEventuallyFilter34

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
  intro σ _ _ Z z α γ a aux_sym_8036 aux_sym_5944 h_step_13591 h_step_46157 _ hI
  subst h_step_13591 h_step_46157
  change W.ν _ (W.K (Function.update Z α (Z α + (1 : auxDef_283) • Z γ)) a) = _
  rw [one_smul]
  let y : Fin 2 → Fin R.n → ℝ≥0 := ![fun j => a (α, j), fun j => a (γ, j)]
  refine dist_le_zero.1 (AuxStruct239.dist_le_of_nnreal_lem_24 W.toAuxStruct239 h _ _ 0 (Real.sqrt (∑ b, ∑ j : Fin R.n,
    ∑ j' : Fin R.n, (y b j : ℝ) * y b j' * ((min (j : ℕ) j' + 1) * W.κ))) fun m => ?_)
  obtain ⟨X, -, -, hX⟩ := AuxNs6363.aux_exists_lem_49 (τ := Fin m × Fin 2) aux_sym_5944.1
    (w := fun k => AuxNs1547.logDef_23 R (z γ) k.2) fun k => AuxNs1547.of_eventually_filter_lem_40 hw hw' h2 k.2
  have hV : R.AuxNs212 (Sum.elim Z X) _ := hX (fun δ _ x => x δ) z aux_sym_5944
  have hV' := AuxNs1547.of_eventually_filter_lem_16 hV (Sum.inl_injective.ne aux_sym_8036) (by
    filter_upwards [h2, h.1, AuxNs1547.eventually_filter_le_lem_37] with i hi hu aux_sym_5952
    have : 0 ≤ Real.log (u i) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ (aux_sym_360.inf u).u i))
    change z γ i + _ ≤ z α i
    linarith)
  have hF := AuxStruct239.AuxStruct302.aux_lem_28384 hV
  have hF' := AuxStruct239.AuxStruct302.aux_lem_28384 hV'
  refine ⟨_, inferInstance, _, _, AuxNs1547.ext m a, AuxNs1547.ext m a, AuxNs1547.aux_decl_2 σ y,
    AuxNs1547.aux_decl_2 σ y, hF', hF, aux_lem_26940 W hn h (h.2.2 u rfl) _ _ hV' fun _ => Set.mem_univ _,
    aux_lem_26940 W hn h (h.2.2 u rfl) _ _ hV fun _ => Set.mem_univ _, ?_,
        AuxNs1547.eq_of_nnreal_lem_103 W.toAuxStruct239 hF a,
    fun l => AuxNs1547.eq_of_nnreal_lem_463 W.toAuxStruct239 hF hF' y l, fun l => ?_, fun l l' hl => ?_, fun l => ?_⟩
  · rw [AuxNs1547.eq_of_nnreal_lem_103 W.toAuxStruct239 hF' a, Function.update_comp_eq_of_injective _ Sum.inl_injective]
    rfl
  · refine (le_abs_self _).trans (Real.abs_le_sqrt (le_of_eq ?_))
    rw [AuxNs4291.aux_sym_9005, AuxNs1547.sum_eq_of_nnreal_lem_10 W.toAuxStruct239 hF', ite_eq_left_iff]
    exact fun e => absurd rfl e
  · exact (AuxNs1547.sum_eq_of_nnreal_lem_10 W.toAuxStruct239 hF' y l l').trans (ite_eq_right_iff.2 fun e => absurd e hl)
  · rw [AuxNs1547.aux_eq_lem_5911 W hn h (AuxNs1547.of_eventually_filter_lem_14 aux_sym_8036 h1 h2 l) hV
      (by simpa [y, AuxNs1547.ext, AuxNs1547.aux_decl_2] using hI) (fun j => by simp [y, AuxNs1547.ext,
          AuxNs1547.aux_decl_2])
      fun j => by simp [y, AuxNs1547.ext, AuxNs1547.aux_decl_2]]
    exact (dist_self _).le
theorem of_eventually_filter_lem_21 (hn : 0 < R.n) {𝔭 : aux_sym_360} (h : 𝔭.AuxNs149 R) (hd : 0 < 𝔭.depth R) {w w' : ℕ →
    ℝ} (hw : R.AuxNs2477 w)
    (hw' : R.AuxNs2477 w') (h1 : ∀ᶠ i in (R.U : Filter ℕ), Real.log (𝔭.u i) + Real.log (R.J i) ≤ w' i)
    (h2 : ∀ᶠ i in (R.U : Filter ℕ), w' i + Real.log (𝔭.u i) + 5 * Real.log (R.J i) ≤ w i) :
    W.toAuxStruct239.AuxNs57 𝔭 Set.univ w w' := by
  cases 𝔭 with
  | fin u => exact W.of_eventually_filter_lem_26 hn h hd hw hw' h1 h2
  | inf u => exact W.of_eventually_filter_lem_46 hn h hw hw' h1 h2
end AuxNs2914

end aux_sym_4249.AuxNs1028
