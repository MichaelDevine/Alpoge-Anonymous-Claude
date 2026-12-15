module
public import Proofs.ConvexMeasure.HeightsConvexMeasureEqPart9
import Proofs.ConvexMeasure.ConvexMeasureNs446ExtPart2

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
  intro σ _ _ Z z α γ a coeff_ne_zero_of_val_lem IsConvexMeasureExistsPred82 h_step_hyp_15388 h_eq_hyp_8028 _ hI
  subst h_step_hyp_15388 h_eq_hyp_8028
  change W.ν _ (W.K (Function.update Z α (Z α + (1 : convexMeasureDef_58) • Z γ)) a) = _
  rw [one_smul]
  let y : Fin 2 → Fin R.n → ℝ≥0 := ![fun j => a (α, j), fun j => a (γ, j)]
  refine dist_le_zero.1 (ConvexMeasureNs1562.convex_measure_prop_lem_412 W.toConvexMeasureNs1562 h _ _ 0 (Real.sqrt (∑ b, ∑ j : Fin R.n,
    ∑ j' : Fin R.n, (y b j : ℝ) * y b j' * ((min (j : ℕ) j' + 1) * W.κ))) fun m => ?_)
  obtain ⟨X, -, -, hX⟩ := ConvexMeasureNs2052.convex_measure_eq_lem_696 (τ := Fin m × Fin 2) IsConvexMeasureExistsPred82.1
    (w := fun k => ConvexMeasureNs446.IsLogEventuallyPred R (z γ) k.2) fun k => ConvexMeasureNs446.convex_measure_prop_of_log_lem_76 hw hw' h2 k.2
  have hV : R.ConvexMeasureNs52 (Sum.elim Z X) _ := hX (fun δ _ x => x δ) z IsConvexMeasureExistsPred82
  have hV' := ConvexMeasureNs446.convex_measure_prop_of_log_lem_26 hV (Sum.inl_injective.ne coeff_ne_zero_of_val_lem) (by
    filter_upwards [h2, h.1, ConvexMeasureNs446.log_eventually_lem_4] with i hi hu matrix_eq_zero_lem_168
    have : 0 ≤ Real.log (u i) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ (CoreArithmeticNs226.inf u).u i))
    change z γ i + _ ≤ z α i
    linarith)
  have hF := ConvexMeasureNs1562.ConvexMeasureNs1988.convex_measure_eq_lem_6540 hV
  have hF' := ConvexMeasureNs1562.ConvexMeasureNs1988.convex_measure_eq_lem_6540 hV'
  refine ⟨_, inferInstance, _, _, ConvexMeasureNs446.ext m a, ConvexMeasureNs446.ext m a, ConvexMeasureNs446.IsSumEqPred σ y,
    ConvexMeasureNs446.IsSumEqPred σ y, hF', hF, convex_measure_eq_lem_6154 W hn h (h.2.2 u rfl) _ _ hV' fun _ => Set.mem_univ _,
    convex_measure_eq_lem_6154 W hn h (h.2.2 u rfl) _ _ hV fun _ => Set.mem_univ _, ?_,
        ConvexMeasureNs446.abs_sum_lt_lem_4 W.toConvexMeasureNs1562 hF a,
    fun l => ConvexMeasureNs446.convex_measure_eq_lem_6508 W.toConvexMeasureNs1562 hF hF' y l, fun l => ?_, fun l l' hl => ?_, fun l => ?_⟩
  · rw [ConvexMeasureNs446.abs_sum_lt_lem_4 W.toConvexMeasureNs1562 hF' a, Function.update_comp_eq_of_injective _ Sum.inl_injective]
    rfl
  · refine (le_abs_self _).trans (Real.abs_le_sqrt (le_of_eq ?_))
    rw [ConvexMeasureNs1358.finrank_abs_zmod_eq_lem, ConvexMeasureNs446.convex_measure_prop_of_sum_lem_28 W.toConvexMeasureNs1562 hF', ite_eq_left_iff]
    exact fun e => absurd rfl e
  · exact (ConvexMeasureNs446.convex_measure_prop_of_sum_lem_28 W.toConvexMeasureNs1562 hF' y l l').trans (ite_eq_right_iff.2 fun e => absurd e hl)
  · rw [ConvexMeasureNs446.convex_measure_eq_lem_2730 W hn h (ConvexMeasureNs446.convex_measure_eq_of_log_lem_2 coeff_ne_zero_of_val_lem h1 h2 l) hV
      (by simpa [y, ConvexMeasureNs446.ext, ConvexMeasureNs446.IsSumEqPred] using hI) (fun j => by simp [y, ConvexMeasureNs446.ext,
          ConvexMeasureNs446.IsSumEqPred])
      fun j => by simp [y, ConvexMeasureNs446.ext, ConvexMeasureNs446.IsSumEqPred]]
    exact (dist_self _).le
theorem convex_measure_prop_of_log_lem_34 (hn : 0 < R.n) {𝔭 : CoreArithmeticNs226} (h : 𝔭.ConvexMeasureSitesNs2 R) (hd : 0 < 𝔭.depth R) {w w' : ℕ →
    ℝ} (hw : R.ConvexMeasureNs764 w)
    (hw' : R.ConvexMeasureNs764 w') (h1 : ∀ᶠ i in (R.U : Filter ℕ), Real.log (𝔭.u i) + Real.log (R.J i) ≤ w' i)
    (h2 : ∀ᶠ i in (R.U : Filter ℕ), w' i + Real.log (𝔭.u i) + 5 * Real.log (R.J i) ≤ w i) :
    W.toConvexMeasureNs1562.CoreArithmeticNs24 𝔭 Set.univ w w' := by
  cases 𝔭 with
  | fin u => exact W.convex_measure_prop_of_log_lem_52 hn h hd hw hw' h1 h2
  | inf u => exact W.convex_measure_prop_of_log_lem_92 hn h hw hw' h1 h2
end ConvexMeasureNs908

end PlacedTensorLiouville.Heights
