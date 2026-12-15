module
public import Proofs.ArtinGalois.SchemesCurvesNs564Sqrt2
public import Proofs.ArtinGalois.SchemesCurvesNs564Star
public import Proofs.ArtinGalois.SchemesCurvesNs564ArtinGalois3100
public import Proofs.ArtinGalois.ArtinGaloisNs2598SumExists78
public import Proofs.ArtinGalois.ArtinGaloisNs2036ArtinGaloisEq
public import Proofs.ArtinGalois.ConvexMeasureIncNsArtinGaloisEq
public import Proofs.ArtinGalois.ArtinGaloisNs2302MatrixLinearEq
public import Proofs.ArtinGalois.ArtinGaloisNs36ArtinGalois1838
public import Proofs.ArtinGalois.ArtinGaloisNs816ArtinGalois2154
public import Proofs.ArtinGalois.QuantitativeConvexMeasureEqPart7
public import Proofs.ConvexMeasure.MatrixLinearNs370DiscrMeasurableEqPart2
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureExistsPart16
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleShiftConvexMeasureLePart2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleMetricConvexMeasureEqPart2

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs2472
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem core_arithmetic_prop_of_tendsto_lem_2 : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c →
    ∀ {ν : Type} [Fintype ν] [DecidableEq ν] (m r e : ℕ) (a₁ a₀ s₁ s₀ : ConvexMeasureNs884 L) (a b : ν → ConvexMeasureNs884 L)
      (X : towerBound → convexMeasureDef_696 E.w.D (E.P ^ e * E.Υ ^ 2)) (V : towerBound → convexMeasureDef_696 E.w.D (E.P ^ e * E.Υ ^ 4))
      (T : ν → towerBound → convexMeasureDef_696 E.w.D (E.P ^ e)),
      (Fintype.card ν : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 → r ≤ e →
      E.ArtinGaloisNs1154 m a₁ (E.P ^ e * E.Υ ^ 2) → E.ArtinGaloisNs1154 m a₀ (E.P ^ e * E.Υ ^ 4) → E.ArtinGaloisNs1154 m s₁ (E.P ^ e * E.Υ ^ 4) →
      E.ArtinGaloisNs1154 m s₀ (E.P ^ e * E.Υ ^ 2) → (∀ z, E.ArtinGaloisNs1154 m (a z) (E.P ^ e)) → (∀ z, E.ArtinGaloisNs1154 m (b z) (E.P ^ e)) →
      E.SchemesCurvesNs40 m r (E.P ^ e) → E.SchemesCurvesNs40 m r (E.P ^ e * E.Υ ^ 2) → E.SchemesCurvesNs40 m r (E.P ^ e * E.Υ ^ 4) →
      MatrixLinearNs1134 (fun ω => (X ω, V ω, fun z => T z ω)) →
      tensorLiouvilleDef_126 (E.S.zmodZmodDef (E.ℛ.matrix_linear_exists_lem_470 a₁ _ X ⊞₂ E.ℛ.matrix_linear_exists_lem_470 a₀ _ V ⊞₂ E.artinGaloisDef_332 a (fun _ => E.P ^ e) T))
               (E.S.zmodZmodDef (E.ℛ.matrix_linear_exists_lem_470 s₁ _ (E.mvpoly_poly_deriv_exists_lem_52 V X) ⊞₂ E.ℛ.matrix_linear_exists_lem_470 s₀ _ X ⊞₂ E.artinGaloisDef_332 b (fun _ => E.P ^ e) T)) ≤
        tensorLiouvilleDef_126 (E.S.zmodZmodDef (E.ℛ.matrix_linear_exists_lem_470 a₁ _ X ⊞₂ E.ℛ.matrix_linear_exists_lem_470 a₀ _ V ⊞₂ E.artinGaloisDef_332 a (fun _ => E.P ^ e) T))
          (E.S.zmodZmodDef (E.ℛ.matrix_linear_exists_lem_470 s₁ _ V ⊞₂ E.ℛ.matrix_linear_exists_lem_470 s₀ _ X ⊞₂ E.artinGaloisDef_332 b (fun _ => E.P ^ e) T)) + (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨c₁, hN⟩ := ArtinDedekindLSeries.SchemesCurvesNs564.card_le_lem_878 (L := L) κ
  obtain ⟨c₂, hR⟩ := ArtinDedekindLSeries.SchemesCurvesNs564.artin_galois_le_lem_2974 (L := L)
  obtain ⟨c₃, hW⟩ := ArtinDedekindLSeries.SchemesCurvesNs564.artin_galois_ne_lem_130 (L := L)
  refine ⟨c₁ + c₂ + c₃ + k + κ + 20, ?_⟩
  intro E hE ν _ _ m r e a₁ a₀ s₁ s₀ a b X V T hν hr core_arithmetic_eq_of_has_deriv_lem_2 ha₁ ha₀ hs₁ hs₀ ha hb hS0 hS2 val_fld_1558 hU
  classical
  haveI := E.w.toExt.artin_galois_eq_lem_1964
  have val_fld_588 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.prop_fld_1142
  have h_diff_hyp : (0 : ℝ) < E.Z := by linarith
  have hZT : E.Z ≤ E.sc.T :=
    (le_self_pow₀ val_fld_588 (by omega : c₁ + c₂ + c₃ + k + κ + 20 ≠ 0)).trans hE.2.1
  have hcR : c₁ + c₂ + c₃ + k + κ + 20 ≤ E.matrixDef_284 := hE.1
  have h_step_hyp_36928 : ∀ {p : ConvexMeasureNs884 L} {qq : ℕ}, E.ArtinGaloisNs1154 m p qq → ArtinGaloisNs2378 E.w E.sc E.matrixDef_284 E.B m p :=
    fun hf => ⟨hf.1, hf.2.1, E.g, E.exp_eventually_lem_18, E.prop_fld_2382, hf.2.2.2.1⟩
  set polynomialRingsDef_896 : towerBound → ν → convexMeasureDef_696 E.w.D (E.P ^ e) := fun ω z => T z ω with h_tendsto_hyp_58
  have h_step_hyp_40784 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 X (mvpoly_poly_eq_lem_28 V polynomialRingsDef_896)) := hU
  have h_step_hyp_39754 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 X (mvpoly_poly_eq_lem_28 (E.mvpoly_poly_deriv_exists_lem_52 V X) polynomialRingsDef_896)) := CombinatoricsGraphNs104.convex_measure_eq_lem_4042 hU
    { toFun := fun p => (p.1, fun j => p.2.1 j + (((p.1 j).val : ℕ) : ZMod (E.P ^ e * E.Υ ^ 4)), p.2.2)
      invFun := fun p => (p.1, fun j => p.2.1 j - (((p.1 j).val : ℕ) : ZMod (E.P ^ e * E.Υ ^ 4)), p.2.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  have h_det_hyp_82 : MatrixLinearNs1134 X := CombinatoricsGraphNs104.convex_measure_eq_lem_6298 h_step_hyp_40784
  have h_step_hyp_29572 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 V polynomialRingsDef_896) := CombinatoricsGraphNs104.convex_measure_eq_lem_7358 h_step_hyp_40784
  have h_le_hyp_6386 : MatrixLinearNs1134 V := CombinatoricsGraphNs104.convex_measure_eq_lem_6298 h_step_hyp_29572
  have h_step_hyp_10420 : MatrixLinearNs1134 polynomialRingsDef_896 := CombinatoricsGraphNs104.convex_measure_eq_lem_7358 h_step_hyp_29572
  have hTi : ∀ z, MatrixLinearNs1134 (T z) := fun z => ((PlacedTensorLiouville.MatrixLinearNs370.convex_measure_iff_lem_316 (E := T)).1 h_step_hyp_10420).1 z
  have h_step_hyp_3958 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (E.mvpoly_poly_deriv_exists_lem_52 V X) polynomialRingsDef_896) := CombinatoricsGraphNs104.convex_measure_eq_lem_7358 h_step_hyp_39754
  have h_step_hyp_18742 : MatrixLinearNs1134 (E.mvpoly_poly_deriv_exists_lem_52 V X) := CombinatoricsGraphNs104.convex_measure_eq_lem_6298 h_step_hyp_3958
  have h_step_hyp_5732 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 X V) :=
    CombinatoricsGraphNs104.convex_measure_eq_lem_6298 (E := mvpoly_poly_eq_lem_28 X V) (E' := polynomialRingsDef_896) (CombinatoricsGraphNs104.convex_measure_eq_lem_4042 hU (Equiv.prodAssoc _ _ _).symm)
  have h_le_hyp_10942 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 V X) := CombinatoricsGraphNs104.convex_measure_eq_lem_4042 h_step_hyp_5732 (Equiv.prodComm _ _)
  have combinatorics_graph_mem_lem_228 : ∀ {p : ConvexMeasureNs884 L}, E.ArtinGaloisNs1154 m p (E.P ^ e * E.Υ ^ 2) → PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureConeNs2 X (E.ℛ.matrix_linear_exists_lem_470 p _ X) :=
    fun hf => E.ℛ.fix X (h_step_hyp_36928 hf) hf.2.2.2.2 h_det_hyp_82
  have polynomial_rings_eq_lem_1896 : ∀ {p : ConvexMeasureNs884 L}, E.ArtinGaloisNs1154 m p (E.P ^ e * E.Υ ^ 4) → PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 V polynomialRingsDef_896) (E.ℛ.matrix_linear_exists_lem_470 p _ V) :=
    fun hf => (E.ℛ.fix V (h_step_hyp_36928 hf) hf.2.2.2.2 h_le_hyp_6386).mono (fun o o' h => congrArg Prod.fst h)
  have h_ne_hyp_412 : ∀ {p : ConvexMeasureNs884 L}, E.ArtinGaloisNs1154 m p (E.P ^ e * E.Υ ^ 4) → ConvexMeasureConeNs14 (E.ℛ.matrix_linear_exists_lem_470 p _ V) :=
    fun hf => E.ℛ.coreArithmeticDef_824 V (h_step_hyp_36928 hf) hf.2.2.2.2 h_le_hyp_6386
  have h_step_hyp_54904 : ∀ {p : ConvexMeasureNs884 L}, E.ArtinGaloisNs1154 m p (E.P ^ e * E.Υ ^ 4) →
      PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 (E.mvpoly_poly_deriv_exists_lem_52 V X) polynomialRingsDef_896) (E.ℛ.matrix_linear_exists_lem_470 p _ (E.mvpoly_poly_deriv_exists_lem_52 V X)) :=
    fun hf => (E.ℛ.fix (E.mvpoly_poly_deriv_exists_lem_52 V X) (h_step_hyp_36928 hf) hf.2.2.2.2 h_step_hyp_18742).mono (fun o o' h => congrArg Prod.fst h)
  have h_step_hyp_8832 : ∀ {p : ConvexMeasureNs884 L}, E.ArtinGaloisNs1154 m p (E.P ^ e * E.Υ ^ 4) → ConvexMeasureConeNs14 (E.ℛ.matrix_linear_exists_lem_470 p _ (E.mvpoly_poly_deriv_exists_lem_52 V X)) :=
    fun hf => E.ℛ.coreArithmeticDef_824 (E.mvpoly_poly_deriv_exists_lem_52 V X) (h_step_hyp_36928 hf) hf.2.2.2.2 h_step_hyp_18742
  have h_step_hyp_31190 : ∀ {c : ν → ConvexMeasureNs884 L}, (∀ z, E.ArtinGaloisNs1154 m (c z) (E.P ^ e)) →
      PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 V polynomialRingsDef_896) (E.artinGaloisDef_332 c (fun _ => E.P ^ e) T) :=
    fun hc => AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs816.artin_galois_prop_lem_1974 E.w _ fun z _ =>
      (E.ℛ.fix (T z) (h_step_hyp_36928 (hc z)) (hc z).2.2.2.2 (hTi z)).mono (fun o o' h => congrFun (congrArg Prod.snd h) z)
  have h_step_hyp_17666 : ∀ {c : ν → ConvexMeasureNs884 L}, (∀ z, E.ArtinGaloisNs1154 m (c z) (E.P ^ e)) →
      PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 (E.mvpoly_poly_deriv_exists_lem_52 V X) polynomialRingsDef_896) (E.artinGaloisDef_332 c (fun _ => E.P ^ e) T) :=
    fun hc => AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs816.artin_galois_prop_lem_1974 E.w _ fun z _ =>
      (E.ℛ.fix (T z) (h_step_hyp_36928 (hc z)) (hc z).2.2.2.2 (hTi z)).mono (fun o o' h => congrFun (congrArg Prod.snd h) z)
  have h_step_hyp_33544 : ∀ {c : ν → ConvexMeasureNs884 L}, (∀ z, E.ArtinGaloisNs1154 m (c z) (E.P ^ e)) → ConvexMeasureConeNs14 (E.artinGaloisDef_332 c (fun _ => E.P ^ e) T) :=
    fun hc => AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs816.artin_galois_prop_lem_2154 E.w _ fun z _ =>
      E.ℛ.coreArithmeticDef_824 (T z) (h_step_hyp_36928 (hc z)) (hc z).2.2.2.2 (hTi z)
  have h_step_hyp_16914 : AnalyticZeroFree.Field.Quantitative.CoreArithmeticNs3832 E.w.toConvexMeasureReductionNs (IsMvpolyPolyIdealEqZeroPred12 E.w.W X) := AnalyticZeroFree.Field.Quantitative.core_arithmetic_eq_lem_18084 h_det_hyp_82.1
  obtain ⟨u', hu', ho', h_step_hyp_48030, h_step_hyp_12416⟩ := ArtinDedekindLSeries.ConvexMeasureIncNs.core_arithmetic_eq_lem_19906 (h := E.w.toConvexMeasureReductionNs) h_step_hyp_40784 (1 : ℝ≥0)
  obtain ⟨u'', hu'', h_le_hyp_5374, h_step_hyp_26916, h_step_hyp_14592⟩ := ArtinDedekindLSeries.ConvexMeasureIncNs.core_arithmetic_eq_lem_19906 (h := E.w.toConvexMeasureReductionNs) h_step_hyp_39754 (1 : ℝ≥0)
  simp only [one_smul] at ho' h_step_hyp_48030 h_step_hyp_12416 h_le_hyp_5374 h_step_hyp_26916 h_step_hyp_14592
  have polynomial_rings_eq_lem_3802 := h_step_hyp_14592 _ (h_step_hyp_8832 hs₁) (h_step_hyp_54904 hs₁)
  have polynomial_rings_eq_lem_418 := h_step_hyp_26916 _ (combinatorics_graph_mem_lem_228 hs₀)
  have polynomial_rings_eq_lem_5520 := h_step_hyp_14592 _ (h_step_hyp_33544 hb) (h_step_hyp_17666 hb)
  have h_eq_hyp_2404 := h_step_hyp_12416 _ (h_ne_hyp_412 hs₁) (polynomial_rings_eq_lem_1896 hs₁)
  have h_step_hyp_29124 := h_step_hyp_48030 _ (combinatorics_graph_mem_lem_228 hs₀)
  have h_eq_hyp_6458 := h_step_hyp_12416 _ (h_step_hyp_33544 hb) (h_step_hyp_31190 hb)
  have h_step_hyp_26418 := ho'.convex_measure_eq_lem_6714 (ho'.convex_measure_eq_lem_6714 (h_step_hyp_48030 _ (combinatorics_graph_mem_lem_228 ha₁)) (h_step_hyp_12416 _ (h_ne_hyp_412 ha₀) (polynomial_rings_eq_lem_1896 ha₀))) (h_step_hyp_12416 _ (h_step_hyp_33544 ha) (h_step_hyp_31190 ha))
  have h_step_hyp_7152 := h_le_hyp_5374.convex_measure_eq_lem_6714 (h_le_hyp_5374.convex_measure_eq_lem_6714 polynomial_rings_eq_lem_3802 polynomial_rings_eq_lem_418) polynomial_rings_eq_lem_5520
  have h_eq_hyp_5970 := ho'.convex_measure_eq_lem_6714 (ho'.convex_measure_eq_lem_6714 h_eq_hyp_2404 h_step_hyp_29124) h_eq_hyp_6458
  have h_step_hyp_62604 : E.P ^ e * E.Υ ^ 2 * E.Υ ≤ E.P ^ e * E.Υ ^ 4 := by
    have h_le_hyp_814 : 0 < E.Υ := Nat.pos_of_ne_zero (NeZero.ne E.Υ)
    calc E.P ^ e * E.Υ ^ 2 * E.Υ = E.P ^ e * E.Υ ^ 3 := by ring
      _ ≤ E.P ^ e * E.Υ ^ 4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right h_le_hyp_814 (by norm_num))
  have hw1 := (hW E (hE.mono (by omega)) r (E.P ^ e * E.Υ ^ 4) (E.P ^ e * E.Υ ^ 2) V X h_le_hyp_10942 h_step_hyp_62604).1
  have h_eq_hyp_636 : card_abs_prod_le_lem (fun o => E.w.artinGaloisDef_1058 1 (E.mvpoly_poly_deriv_exists_lem_52 V X) o ≠ 1 * E.w.artinGaloisDef_1058 1 V o + core_arithmetic_iff_lem_206 (E.w.matrix_linear_eq_of_mvpoly_poly_lem 1) (X o)) ≤
      E.sc.τ / 8 := by
    have e0 : (fun o => E.w.artinGaloisDef_1058 1 (E.mvpoly_poly_deriv_exists_lem_52 V X) o ≠ 1 * E.w.artinGaloisDef_1058 1 V o + core_arithmetic_iff_lem_206 (E.w.matrix_linear_eq_of_mvpoly_poly_lem 1) (X o)) =
        fun o => E.w.artinGaloisDef_1058 1 (E.mvpoly_poly_deriv_exists_lem_52 V X) o ≠ E.w.artinGaloisDef_1058 1 V o + E.w.artinGaloisDef_1058 1 X o := by
      funext o
      rw [one_mul]
    rw [e0]
    refine hw1.trans ?_
    have hτ : 0 ≤ E.sc.τ := E.sc.core_arithmetic_lt_lem_244.le
    linarith
  have hH : H X ≤ E.sc.T ^ 2 := by
    rw [PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearNs1134.H h_det_hyp_82, Fintype.card_fun, ZMod.card, Nat.cast_pow, Real.log_pow]
    have h1 := hs₀.2.2.2.2.2
    have val_fld_5822 : 1 ≤ E.sc.T := le_trans val_fld_588 hZT
    nlinarith
  have core_arithmetic_exists_lem_828 := ArtinDedekindLSeries.ArtinGaloisNs36.convex_measure_le_of_abs_zmod_lem E.ℛ (by omega) (h_step_hyp_36928 hs₁) hs₁.2.2.2.2 hs₁.2.2.2.2 h_le_hyp_10942 h_step_hyp_18742 hH 1
    (Or.inl rfl) (fun x => core_arithmetic_iff_lem_206 (E.w.matrix_linear_eq_of_mvpoly_poly_lem 1) x) h_eq_hyp_636
  have e₁ : (E.ℛ.matrix_linear_exists_lem_470 s₁ _ (E.mvpoly_poly_deriv_exists_lem_52 V X) ⊞₂ E.ℛ.matrix_linear_exists_lem_470 s₀ _ X ⊞₂ E.artinGaloisDef_332 b (fun _ => E.P ^ e) T) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 E.w.W X =
      E.artinGaloisDef_332 b (fun _ => E.P ^ e) T ⊞₂ (E.ℛ.matrix_linear_exists_lem_470 s₀ _ X ⊞₂ (E.ℛ.matrix_linear_exists_lem_470 s₁ _ (E.mvpoly_poly_deriv_exists_lem_52 V X) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 E.w.W X)) := by
    rw [convex_measure_eq_lem_5090 (E.ℛ.matrix_linear_exists_lem_470 s₁ _ (E.mvpoly_poly_deriv_exists_lem_52 V X) ⊞₂ E.ℛ.matrix_linear_exists_lem_470 s₀ _ X), h_le_hyp_5374.convex_measure_eq_lem_1594 polynomial_rings_eq_lem_5520 (h_le_hyp_5374.convex_measure_eq_lem_6714 polynomial_rings_eq_lem_3802 polynomial_rings_eq_lem_418),
      convex_measure_eq_lem_5090 (E.ℛ.matrix_linear_exists_lem_470 s₁ _ (E.mvpoly_poly_deriv_exists_lem_52 V X)), h_le_hyp_5374.convex_measure_eq_lem_1594 polynomial_rings_eq_lem_418 polynomial_rings_eq_lem_3802]
  have e₂ : (E.ℛ.matrix_linear_exists_lem_470 s₁ _ V ⊞₂ E.ℛ.matrix_linear_exists_lem_470 s₀ _ X ⊞₂ E.artinGaloisDef_332 b (fun _ => E.P ^ e) T) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 E.w.W X =
      E.artinGaloisDef_332 b (fun _ => E.P ^ e) T ⊞₂ (E.ℛ.matrix_linear_exists_lem_470 s₀ _ X ⊞₂ (E.ℛ.matrix_linear_exists_lem_470 s₁ _ V ⊞₂ IsMvpolyPolyIdealEqZeroPred12 E.w.W X)) := by
    rw [convex_measure_eq_lem_5090 (E.ℛ.matrix_linear_exists_lem_470 s₁ _ V ⊞₂ E.ℛ.matrix_linear_exists_lem_470 s₀ _ X), ho'.convex_measure_eq_lem_1594 h_eq_hyp_6458 (ho'.convex_measure_eq_lem_6714 h_eq_hyp_2404 h_step_hyp_29124),
      convex_measure_eq_lem_5090 (E.ℛ.matrix_linear_exists_lem_470 s₁ _ V), ho'.convex_measure_eq_lem_1594 h_step_hyp_29124 h_eq_hyp_2404]
  have hd : dist ((E.ℛ.matrix_linear_exists_lem_470 s₁ _ (E.mvpoly_poly_deriv_exists_lem_52 V X) ⊞₂ E.ℛ.matrix_linear_exists_lem_470 s₀ _ X ⊞₂ E.artinGaloisDef_332 b (fun _ => E.P ^ e) T) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 E.w.W X)
      ((E.ℛ.matrix_linear_exists_lem_470 s₁ _ V ⊞₂ E.ℛ.matrix_linear_exists_lem_470 s₀ _ X ⊞₂ E.artinGaloisDef_332 b (fun _ => E.P ^ e) T) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 E.w.W X) ≤
        E.sc.e * E.sc.T ^ 2 := by
    rw [e₁, e₂]
    have h1 := convex_measure_eq_lem_7224 (E.artinGaloisDef_332 b (fun _ => E.P ^ e) T) (E.ℛ.matrix_linear_exists_lem_470 s₀ _ X ⊞₂ (E.ℛ.matrix_linear_exists_lem_470 s₁ _ (E.mvpoly_poly_deriv_exists_lem_52 V X) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 E.w.W X))
      (E.artinGaloisDef_332 b (fun _ => E.P ^ e) T) (E.ℛ.matrix_linear_exists_lem_470 s₀ _ X ⊞₂ (E.ℛ.matrix_linear_exists_lem_470 s₁ _ V ⊞₂ IsMvpolyPolyIdealEqZeroPred12 E.w.W X))
    have h2 := convex_measure_eq_lem_7224 (E.ℛ.matrix_linear_exists_lem_470 s₀ _ X) (E.ℛ.matrix_linear_exists_lem_470 s₁ _ (E.mvpoly_poly_deriv_exists_lem_52 V X) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 E.w.W X) (E.ℛ.matrix_linear_exists_lem_470 s₀ _ X)
      (E.ℛ.matrix_linear_exists_lem_470 s₁ _ V ⊞₂ IsMvpolyPolyIdealEqZeroPred12 E.w.W X)
    simp only [dist_self, zero_add] at h1 h2
    linarith
  have h_step_hyp_146 := ArtinDedekindLSeries.ConvexMeasureIncNs.artin_galois_le_lem_1712 E.S h_step_hyp_16914 hu' hu'' ho' h_le_hyp_5374 h_step_hyp_26418 h_eq_hyp_5970 h_step_hyp_7152 hd
  have hr1 : ∀ {p : ConvexMeasureNs884 L} {qq : ℕ} [NeZero qq] (Y : towerBound → convexMeasureDef_696 E.w.D qq), E.ArtinGaloisNs1154 m p qq → MatrixLinearNs1134 Y →
      norm_integral_eq_of_measurable_lem (E.ℛ.matrix_linear_exists_lem_470 p qq Y) ≤ E.Z := by
    intro p qq _ Y hf hY
    have h := hR E (hE.mono (by omega)) m qq p Y hf hY
    exact (pow_le_pow_iff_left₀ (convex_measure_eq_zero_lem_728 _) h_diff_hyp.le two_ne_zero).1 h
  have h_step_hyp_25478 : norm_integral_eq_of_measurable_lem (E.artinGaloisDef_332 a (fun _ => E.P ^ e) T) ≤ E.Z ^ (κ + 1) :=
    hN E (hE.mono (by omega)) m a (fun _ => E.P ^ e) T hν ha hTi
  have h_sqrt_le_hyp_14 : E.Z ≤ E.Z ^ (κ + 1) := le_self_pow₀ val_fld_588 (by omega)
  have hnα : norm_integral_eq_of_measurable_lem (E.ℛ.matrix_linear_exists_lem_470 a₁ _ X ⊞₂ E.ℛ.matrix_linear_exists_lem_470 a₀ _ V ⊞₂ E.artinGaloisDef_332 a (fun _ => E.P ^ e) T) ≤ 3 * E.Z ^ (κ + 1) := by
    have h1 := ArtinDedekindLSeries.ConvexMeasureIncNs.ArtinGaloisNs2302.combinatorics_graph_le_lem_520 (E.ℛ.matrix_linear_exists_lem_470 a₁ _ X ⊞₂ E.ℛ.matrix_linear_exists_lem_470 a₀ _ V) (E.artinGaloisDef_332 a (fun _ => E.P ^ e) T)
    have h2 := ArtinDedekindLSeries.ConvexMeasureIncNs.ArtinGaloisNs2302.combinatorics_graph_le_lem_520 (E.ℛ.matrix_linear_exists_lem_470 a₁ _ X) (E.ℛ.matrix_linear_exists_lem_470 a₀ _ V)
    have h3 := hr1 X ha₁ h_det_hyp_82
    have h4 := hr1 V ha₀ h_le_hyp_6386
    linarith
  have he := ArtinGaloisNs2036.artin_galois_le_lem_1034 E (j := k + κ + 3) (by omega) hZT
  have he0 : 0 ≤ E.sc.e * E.sc.T ^ 2 := mul_nonneg E.sc.polynomial_rings_lt_lem_40.le (by positivity)
  have hm : norm_integral_eq_of_measurable_lem (E.ℛ.matrix_linear_exists_lem_470 a₁ _ X ⊞₂ E.ℛ.matrix_linear_exists_lem_470 a₀ _ V ⊞₂ E.artinGaloisDef_332 a (fun _ => E.P ^ e) T) * (E.sc.e * E.sc.T ^ 2) ≤
      3 * E.Z ^ (κ + 1) * (E.Z ^ (k + κ + 3))⁻¹ := mul_le_mul hnα he he0 (by positivity)
  have hfin : 3 * E.Z ^ (κ + 1) * (E.Z ^ (k + κ + 3))⁻¹ ≤ (E.Z ^ k)⁻¹ := by
    have hB : 0 < E.Z ^ k := pow_pos h_diff_hyp k
    have heq : 3 * E.Z ^ (κ + 1) * (E.Z ^ (k + κ + 3))⁻¹ = 3 / E.Z ^ 2 * (E.Z ^ k)⁻¹ := by
      rw [show k + κ + 3 = (κ + 1) + k + 2 by ring, pow_add, pow_add]
      have hA : E.Z ^ (κ + 1) ≠ 0 := pow_ne_zero _ h_diff_hyp.ne'
      have hB' : E.Z ^ k ≠ 0 := hB.ne'
      have hC : E.Z ^ 2 ≠ 0 := pow_ne_zero _ h_diff_hyp.ne'
      field_simp
      ring
    rw [heq]
    have h2 : 3 / E.Z ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]
      nlinarith [E.prop_fld_1142]
    calc 3 / E.Z ^ 2 * (E.Z ^ k)⁻¹ ≤ 1 * (E.Z ^ k)⁻¹ := mul_le_mul_of_nonneg_right h2 (inv_nonneg.2 hB.le)
      _ = (E.Z ^ k)⁻¹ := one_mul _
  linarith [h_step_hyp_146, hm.trans hfin]

end ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs2472

end
