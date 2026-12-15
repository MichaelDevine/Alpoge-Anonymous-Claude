module

public import Proofs.ArtinGalois.SchemesCurvesNs564Sqrt2
public import Proofs.ArtinGalois.ArtinGaloisNs2470ZmodPred14

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs184
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field ArtinDedekindLSeries.SchemesCurvesNs564

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem card_le_lem_1228 : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r : ℕ) (b : ι → ConvexMeasureNs884 L) (q : ι → ℕ) [∀ i, NeZero (q i)]
      (X : ∀ i, towerBound → convexMeasureDef_696 E.w.D (q i)) (D : ∀ i, towerBound → convexMeasureDef_696 E.w.D (E.P ^ r))
      (H : ∀ i, towerBound → convexMeasureDef_696 E.w.D (E.artinGaloisDef_740 r)), (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 →
      (∀ i, E.ArtinGaloisNs1154 m (b i) (q i)) → (∀ i, E.SchemesCurvesNs40 m r (q i)) → (∀ i, q i * E.Υ ≤ E.top) →
      MatrixLinearNs1134 (fun ω => ((fun i : ι => X i ω), (fun i : ι => D i ω), (fun i : ι => H i ω))) →
      dist (E.artinGaloisDef_332 b q X ⊞₂ IsMvpolyPolyIdealEqZeroPred12 E.w.W (fun ω (i : ι) => D i ω))
        (E.artinGaloisDef_332 b q (fun i ω j => X i ω j - (((D i ω j).val : ℕ) : ZMod (q i))) ⊞₂
          IsMvpolyPolyIdealEqZeroPred12 E.w.W (fun ω (i : ι) => D i ω)) ≤ (E.Z ^ k)⁻¹ := by
  intro κ k
  refine ⟨κ + k + 6, ?_⟩
  intro E hE ι _ _ m r b q _ X D H hι hr h_step_hyp_23190 h_step_hyp_59220 h_step_hyp_54956 hU
  obtain ⟨hcR, hZc, -⟩ := hE
  have val_fld_588 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.prop_fld_1142
  have val_fld_5822 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.artin_galois_le_lem_1846
  have val_fld_2864 : 0 < E.sc.T := by linarith
  have hZT : E.Z ≤ E.sc.T := le_trans (le_self_pow₀ val_fld_588 (by omega)) hZc
  have hc : 1 ≤ E.matrixDef_284 := by omega
  have hXD : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun o (i : ι) => X i o) (fun o (i : ι) => D i o)) := by
    have h2 := CombinatoricsGraphNs104.convex_measure_eq_lem_4042 hU (Equiv.prodAssoc _ _ _).symm
    exact CombinatoricsGraphNs104.convex_measure_eq_lem_6298 (E' := fun o (i : ι) => H i o) h2
  have h_step_hyp_5424 : ∀ i, MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (X i) (D i)) := fun i => by
    have hb := convex_measure_prop_of_surj_lem_8 ((Pi.evalAddMonoidHom (fun i => convexMeasureDef_696 E.w.D (q i)) i).prodMap
      (Pi.evalAddMonoidHom (fun _ : ι => convexMeasureDef_696 E.w.D (E.P ^ r)) i))
      (fun p => ⟨(Pi.single i p.1, Pi.single i p.2), by simp⟩)
    exact PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearNs1134.comp hXD hb
  have hX' : ∀ i, MatrixLinearNs1134 (fun ω j => X i ω j - (((D i ω j).val : ℕ) : ZMod (q i))) := fun i =>
    ArtinGaloisNs2470.convex_measure_eq_lem_1114 (h_step_hyp_5424 i)
  have hH : PlacedTensorLiouville.MatrixLinearNs370.H (fun o (i : ι) => D i o) ≤ E.sc.T ^ 2 := by
    rw [MatrixLinearNs1134.H (CombinatoricsGraphNs104.convex_measure_eq_lem_7358 hXD)]
    have hcard : (Fintype.card (ι → convexMeasureDef_696 E.w.D (E.P ^ r)) : ℝ) =
        (((E.P : ℝ) ^ r) ^ Fintype.card E.w.D) ^ Fintype.card ι := by
      simp [ZMod.card, AnalyticZeroFree.Field.convexMeasureDef_696]
    rw [hcard, Real.log_pow, Real.log_pow, Real.log_pow]
    have hP1 : (1 : ℝ) ≤ (E.P : ℝ) := by
      have : 1 ≤ E.P := le_trans (by norm_num) E.core_arithmetic_le_lem_6742
      exact_mod_cast this
    have h_log_le_hyp_12 : 0 ≤ Real.log (E.P : ℝ) := Real.log_nonneg hP1
    have h_log_abs_le_hyp_6 : (Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ) ≤ E.Z := by
      have h_eq_hyp_6708 : (E.P : ℝ) ^ Fintype.card E.w.D ≤ E.Z := by simpa [SchemesCurvesNs564.P] using E.pow_le
      have h2 : Real.log ((E.P : ℝ) ^ Fintype.card E.w.D) ≤ Real.log E.Z :=
        Real.log_le_log (by positivity) h_eq_hyp_6708
      rw [Real.log_pow] at h2
      exact h2.trans (Real.log_le_self (by linarith))
    calc (Fintype.card ι : ℝ) * ((Fintype.card E.w.D : ℝ) * ((r : ℝ) * Real.log (E.P : ℝ)))
        = (Fintype.card ι : ℝ) * r * ((Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ)) := by ring
      _ ≤ E.Z ^ κ * E.Z ^ 3 * E.Z := by
          have h0 : 0 ≤ (Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ) := by positivity
          have h1 : (Fintype.card ι : ℝ) * r ≤ E.Z ^ κ * E.Z ^ 3 :=
            mul_le_mul hι hr (by positivity) (by positivity)
          exact mul_le_mul h1 h_log_abs_le_hyp_6 h0 (by positivity)
      _ = E.Z ^ (κ + 4) := by ring
      _ ≤ E.Z ^ (κ + k + 6) := pow_le_pow_right₀ val_fld_588 (by omega)
      _ ≤ E.sc.T := hZc
      _ ≤ E.sc.T ^ 2 := le_self_pow₀ val_fld_5822 (by norm_num)
  have h_eq_hyp_636 : ∀ i, card_abs_prod_le_lem (fun o => E.w.artinGaloisDef_1058 1 (fun ω j => X i ω j - (((D i ω j).val : ℕ) : ZMod (q i))) o ≠
      (1 : 𝓞 L) * E.w.artinGaloisDef_1058 1 (X i) o + (fun (i : ι) (z : ι → convexMeasureDef_696 E.w.D (E.P ^ r)) =>
        -(AnalyticZeroFree.Field.core_arithmetic_iff_lem_206 (E.w.matrix_linear_eq_of_mvpoly_poly_lem 1) (z i))) i ((fun o (i : ι) => D i o) o)) ≤ E.sc.τ / 8 := by
    intro i
    have hind : PlacedTensorLiouville.MatrixLinearNs370.Indep (X i) (fun ω => -(AnalyticZeroFree.Field.core_arithmetic_iff_lem_206 (E.w.matrix_linear_eq_of_mvpoly_poly_lem 1) (D i ω))) :=
      (convex_measure_iff_lem_102.1 (h_step_hyp_5424 i)).2.2.mono (fun ω ω' h => h) (fun ω ω' h => by rw [h])
    have hB : ∀ ω j, |(((E.w.matrix_linear_eq_of_mvpoly_poly_lem 1).repr (-(AnalyticZeroFree.Field.core_arithmetic_iff_lem_206 (E.w.matrix_linear_eq_of_mvpoly_poly_lem 1) (D i ω))) j : ℤ) : ℝ)| ≤
        ((E.P ^ r : ℕ) : ℝ) := by
      intro ω j
      rw [map_neg, Finsupp.neg_apply, ArtinGaloisNs2470.artin_galois_eq_lem_4944]
      have := (D i ω j).val_lt
      push_cast
      rw [abs_neg, abs_of_nonneg (by positivity)]
      exact_mod_cast this.le
    have hp := AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs3154.card_ne_lem_10 (E.w.matrix_linear_eq_of_mvpoly_poly_lem 1)
      (CombinatoricsGraphNs104.convex_measure_eq_lem_6298 (h_step_hyp_5424 i)) hind hB
    refine le_trans (le_of_eq ?_) (hp.trans (ArtinGaloisNs2470.core_arithmetic_le_lem_3886 E (h_step_hyp_59220 i) hc hZT))
    congr 1
    funext ω
    simp only [AnalyticZeroFree.Field.Quantitative.CombinatoricsGraphNs232.artinGaloisDef_1058, one_mul, ArtinGaloisNs2470.zmod_eq_lem_1014 (E.w.matrix_linear_eq_of_mvpoly_poly_lem 1), ← sub_eq_add_neg]
  have hν : (Fintype.card ι : ℝ) ≤ E.sc.T :=
    le_trans hι (le_trans (pow_le_pow_right₀ val_fld_588 (by omega : κ ≤ κ + k + 6)) hZc)
  have key := ArtinDedekindLSeries.ArtinGaloisNs36.artin_galois_prop_of_card_lem_66 E.ℛ hν hc
    (fun i => ⟨(h_step_hyp_23190 i).1, (h_step_hyp_23190 i).2.1, E.g, E.exp_eventually_lem_18, E.prop_fld_2382, (h_step_hyp_23190 i).2.2.2.1⟩)
    (fun i => (h_step_hyp_23190 i).2.2.2.2) (fun i => (h_step_hyp_23190 i).2.2.2.2) (X := X)
    (X' := fun i ω j => X i ω j - (((D i ω j).val : ℕ) : ZMod (q i))) hXD hX' hH (fun _ => 1)
    (fun _ => Or.inl rfl) (fun i z => -(AnalyticZeroFree.Field.core_arithmetic_iff_lem_206 (E.w.matrix_linear_eq_of_mvpoly_poly_lem 1) (z i))) h_eq_hyp_636
  unfold SchemesCurvesNs564.artinGaloisDef_332
  rw [dist_comm]
  refine key.trans ?_
  obtain ⟨⟨⟨he, -⟩, -⟩, -⟩ := E.exp_eventually_lem_18
  have h_diff_hyp : 0 ≤ E.Z := by linarith
  have h_mem_hyp_2734 : E.Z ^ k * E.sc.T ^ 2 ≤ E.sc.T ^ E.matrixDef_284 := by
    calc E.Z ^ k * E.sc.T ^ 2 ≤ E.sc.T ^ k * E.sc.T ^ 2 := by gcongr
      _ = E.sc.T ^ (k + 2) := by ring
      _ ≤ E.sc.T ^ E.matrixDef_284 := pow_le_pow_right₀ val_fld_5822 (by omega)
  have h_lt_hyp_1880 : 0 < E.Z ^ k := by positivity
  calc E.sc.e * E.sc.T ^ 2 ≤ (E.sc.T ^ E.matrixDef_284)⁻¹ * E.sc.T ^ 2 := by gcongr
    _ ≤ (E.Z ^ k * E.sc.T ^ 2)⁻¹ * E.sc.T ^ 2 := by gcongr
    _ = (E.Z ^ k)⁻¹ := by field_simp

end ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs184

end
