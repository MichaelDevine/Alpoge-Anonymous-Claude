module

public import Proofs.ConvexMeasure.HeightsLogExpEventually
import Proofs.ConvexMeasure.ConvexMeasureNs446Ext

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace PlacedTensorLiouville.Heights

namespace ConvexMeasureNs908
variable {R : ConvexMeasureNs2052} {a b c : ℕ → ℕ} (W : ConvexMeasureNs908 R a b c)
theorem convex_measure_prop_of_log_lem_92 (hn : 0 < R.n) {u : ℕ → ℕ} (h : (CoreArithmeticNs226.inf u).ConvexMeasureSitesNs2 R) {w w' : ℕ → ℝ}
    (hw : R.ConvexMeasureNs764 w) (hw' : R.ConvexMeasureNs764 w')
    (h1 : ∀ᶠ i in (R.U : Filter ℕ), Real.log (u i) + Real.log (R.J i) ≤ w' i)
    (h2 : ∀ᶠ i in (R.U : Filter ℕ), w' i + Real.log (u i) + 5 * Real.log (R.J i) ≤ w i) :
    W.toConvexMeasureNs1562.CoreArithmeticNs24 (.inf u) Set.univ w w' := by
  intro σ _ _ Z z α γ x coeff_ne_zero_of_val_lem IsConvexMeasureExistsPred82 hα hγ _ hx
  subst hα hγ
  let y : Fin 2 → Fin R.n → ℝ≥0 := ![fun j => x (α, j), fun j => x (γ, j)]
  rw [CoreArithmeticNs226.sumDef_10, one_smul]
  refine dist_le_zero.1 (W.toConvexMeasureNs1562.convex_measure_prop_lem_412 h _ _ 0
    √(∑ b, ∑ j : Fin R.n, ∑ j' : Fin R.n, (y b j : ℝ) * y b j' * ((min (j : ℕ) j' + 1) * W.κ)) fun m => ?_)
  obtain ⟨C, -, -, hC⟩ := ConvexMeasureNs2052.convex_measure_eq_lem_696 IsConvexMeasureExistsPred82.1 fun k : Fin m × Fin 2 => ConvexMeasureNs446.convex_measure_prop_of_log_lem_76 hw hw' h2 k.2
  have val_fld_160 : R.ConvexMeasureNs52 (Sum.elim Z C) _ := hC (fun β _ v => v β) z IsConvexMeasureExistsPred82
  have h_eq_hyp_888 := ConvexMeasureNs446.convex_measure_prop_of_log_lem_26 val_fld_160 (Sum.inl_injective.ne coeff_ne_zero_of_val_lem) (by
    filter_upwards [h2, ConvexMeasureNs446.log_eventually_lem_4] with i h₁ h₂
    change z γ i + Real.log (R.J i) ≤ z α i
    linarith [Real.log_natCast_nonneg (u i)])
  have lin_indep_exists_lem := ConvexMeasureNs1562.ConvexMeasureNs1988.convex_measure_eq_lem_6540 val_fld_160
  have prop_fld_1548 := ConvexMeasureNs1562.ConvexMeasureNs1988.convex_measure_eq_lem_6540 h_eq_hyp_888
  have clean := @W.convex_measure_eq_lem_6154 R a b c hn _ h (h.2.2 u rfl)
  refine ⟨_, inferInstance, _, _, ConvexMeasureNs446.ext m x, ConvexMeasureNs446.ext m x, ConvexMeasureNs446.IsSumEqPred σ y, ConvexMeasureNs446.IsSumEqPred σ y, prop_fld_1548, lin_indep_exists_lem,
    clean _ _ h_eq_hyp_888 fun _ => trivial, clean _ _ val_fld_160 fun _ => trivial, ?_, ConvexMeasureNs446.abs_sum_lt_lem_4 _ lin_indep_exists_lem x,
    ConvexMeasureNs446.convex_measure_eq_lem_6508 _ lin_indep_exists_lem prop_fld_1548 y, fun l => ?_, fun l l' e => ?_, fun l => dist_le_zero.2 ?_⟩
  · rw [ConvexMeasureNs446.abs_sum_lt_lem_4 _ prop_fld_1548, Function.update_comp_eq_of_injective _ Sum.inl_injective]
    rfl
  · refine Real.le_sqrt_of_sq_le (le_of_eq ?_)
    rw [ConvexMeasureNs1358.finrank_abs_zmod_eq_lem, ConvexMeasureNs446.convex_measure_prop_of_sum_lem_28 _ prop_fld_1548, ite_eq_left rfl]
  · exact (ConvexMeasureNs446.convex_measure_prop_of_sum_lem_28 _ prop_fld_1548 y l l').trans (ite_eq_right e)
  · refine ConvexMeasureNs446.convex_measure_eq_lem_2730 W hn h (ConvexMeasureNs446.convex_measure_eq_of_log_lem_2 coeff_ne_zero_of_val_lem h1 h2 l) val_fld_160 ?_ (fun j => ?_) fun j => ?_
    · simpa [ConvexMeasureNs446.ext, ConvexMeasureNs446.IsSumEqPred, y] using hx
    · simp [ConvexMeasureNs446.ext, ConvexMeasureNs446.IsSumEqPred, y]
    · simp [ConvexMeasureNs446.ext, ConvexMeasureNs446.IsSumEqPred, y]
theorem convex_measure_prop_of_log_lem_34 (hn : 0 < R.n) {𝔭 : CoreArithmeticNs226} (h : 𝔭.ConvexMeasureSitesNs2 R) (hd : 0 < 𝔭.depth R) {w w' : ℕ → ℝ} (hw : R.ConvexMeasureNs764 w)
    (hw' : R.ConvexMeasureNs764 w') (h1 : ∀ᶠ i in (R.U : Filter ℕ), Real.log (𝔭.u i) + Real.log (R.J i) ≤ w' i)
    (h2 : ∀ᶠ i in (R.U : Filter ℕ), w' i + Real.log (𝔭.u i) + 5 * Real.log (R.J i) ≤ w i) :
    W.toConvexMeasureNs1562.CoreArithmeticNs24 𝔭 Set.univ w w' := by
  cases 𝔭 with
  | fin u => exact W.convex_measure_prop_of_log_lem_52 hn h hd hw hw' h1 h2
  | inf u => exact W.convex_measure_prop_of_log_lem_92 hn h hw hw' h1 h2
end ConvexMeasureNs908

end PlacedTensorLiouville.Heights
