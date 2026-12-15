module
public import Proofs.ConvexMeasure.CutOutInWeightConvexMeasureNs326
public import Proofs.ConvexMeasure.ConvexMeasureNs398ConvexMeasureLog
public import Proofs.ConvexMeasure.CoreArithmeticNs32VarsArtinGaloisEq
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesOneTensorLiouville10
public import Proofs.CombinatoricsGraph.ConvexMeasureNs440LogLe646
public import Proofs.ConvexMeasure.ConvexMeasureNs146SumExists286
public import Proofs.ConvexMeasure.ArtinGaloisNs2976ConvexMeasure784

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs2226.ConvexMeasureNs146

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.CutOutInWeight

def IsConvexMeasureExistsPred122 : Prop :=
  ∃ c : ℕ, ∃ C : ℝ, ∀ {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {k₀ : ℤ}
    {Θ z lo U h_step_hyp_43606 US zc : ℝ} {MatrixLinearNs900 Q h_step_hyp_55798 Q₂ artinGaloisDef_686 : ℕ} [NeZero MatrixLinearNs900] [NeZero Q] [NeZero h_step_hyp_55798] [NeZero Q₂] [NeZero artinGaloisDef_686],
    CombinatoricsGraphNs h η β r k₀ → ConvexMeasureNs326 c Θ w sc h η β r Φ k₀ z lo U h_step_hyp_43606 US zc 0 0 0 0 0 →
    4 ^ convexMeasureDef_68 β r * (convexMeasureDef_68 β r + 1) * sc.T ^ 10 * Q ≤ MatrixLinearNs900 → 4 ^ convexMeasureDef_68 β r * (convexMeasureDef_68 β r + 1) * sc.T ^ 10 * Q₂ ≤ h_step_hyp_55798 →
    10 * sc.Y ^ sc.n * sc.T ^ 2 ≤ sc.τ * Q → h * sc.T ^ 2 * Q ≤ Q₂ →
    h_step_hyp_43606 ≤ Real.log MatrixLinearNs900 → Real.log MatrixLinearNs900 ≤ US → h_step_hyp_43606 ≤ Real.log h_step_hyp_55798 → Real.log h_step_hyp_55798 + 10 * Real.log sc.T ≤ US →
    ∀ J : ∀ x : ArtinGaloisNs1314 Φ β r, w.ConvexMeasureNs1206 sc MatrixLinearNs900 ((convexMeasureDef_690 (β := β) h η k₀ x).convex_measure_eq_lem_2594 h η), ∀ J₂ : ∀ x : ArtinGaloisNs1314 Φ β r, w.ConvexMeasureNs1206 sc h_step_hyp_55798 ((convexMeasureDef_690 (β := β) h η k₀ x).convex_measure_eq_lem_2594 h η),
      ∀ (v : Fin 3) (A : towerBound → CoreArithmeticNs2200.Box fun _ : ArtinGaloisNs1314 Φ β r => Q₂) (B' : towerBound → CoreArithmeticNs2200.Box fun _ : ArtinGaloisNs1314 Φ β r => Q)
          (Z : towerBound → CoreArithmeticNs2200.Box fun _ : ArtinGaloisNs1314 Φ β r => artinGaloisDef_686), MatrixLinearNs1134 (fun o => (A o, (B' o, Z o))) →
          dist (((convex_measure_eq_lem_6218 (some (primeDef_168 v)) Q₂ (ConvexMeasureNs1988.coreArithmeticDef_34 fun x => (J₂ x).toArtinGaloisNs814.toConvexMeasureNs1988)).Y A) ⊞₂ ((convex_measure_eq_lem_6218 (some (primeDef_168 v)) Q (ConvexMeasureNs1988.coreArithmeticDef_34 fun x => (J x).toArtinGaloisNs814.toConvexMeasureNs1988)).Y (fun o => IsZmodZmodEqPred20 (B' o) (Z o)))) (((convex_measure_eq_lem_6218 (some (primeDef_168 v)) Q₂ (ConvexMeasureNs1988.coreArithmeticDef_34 fun x => (J₂ x).toArtinGaloisNs814.toConvexMeasureNs1988)).Y A) ⊞₂ ((convex_measure_eq_lem_6218 (some (primeDef_168 v)) Q₂ (ConvexMeasureNs1988.coreArithmeticDef_34 fun x => (J₂ x).toArtinGaloisNs814.toConvexMeasureNs1988)).Y (fun o => IsZmodZmodEqPred20 (A o) (IsZmodZmodEqPred20 (B' o) (Z o))))) ≤ C * ConvexMeasureNs1482.tendstoDef sc 5 * Real.sqrt (Fintype.card (ArtinGaloisNs1314 Φ β r) : ℝ)

set_option maxHeartbeats 800000 in
theorem wittSubspaceDef_454 : IsConvexMeasureExistsPred122 := by
  obtain ⟨IsTensorLiouvilleLePred, hK⟩ := ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs398.convex_measure_prop_of_log_lem_50
  obtain ⟨mvpoly_poly_eq_lem_1628, CP, hP⟩ := ArtinGaloisNs2976.convex_measure_eq_lem_1808
  refine ⟨max IsTensorLiouvilleLePred mvpoly_poly_eq_lem_1628, 4 + |CP|, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U h_step_hyp_43606 US zc MatrixLinearNs900 Q h_step_hyp_55798 Q₂ artinGaloisDef_686 _ _ _ _ _ hN hR h_le_hyp_8790 h_step_hyp_27704 hY h_step_hyp_2524 hl h_le_hyp_14004 hl₂ h_step_hyp_1714
    J J₂ v A B' Z hU
  have hRK := hR.mono (le_max_left IsTensorLiouvilleLePred mvpoly_poly_eq_lem_1628)
  have h_step_hyp_37434 := hR.mono (le_max_right IsTensorLiouvilleLePred mvpoly_poly_eq_lem_1628)
  have mvpoly_poly_supp_mem_lem_114 : ConvexMeasureNs1482.IsTendstoEqPred20 sc := hR.env.polynomial_rings_exists_lem_300
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) mvpoly_poly_supp_mem_lem_114.1
  have h_log_height_hyp_12 : 0 ≤ Real.log sc.T := Real.log_nonneg val_fld_5822
  have h_log_le_hyp_856 : Real.log h_step_hyp_55798 ≤ US := by linarith
  set B : towerBound → CoreArithmeticNs2200.Box (fun _ : ArtinGaloisNs1314 Φ β r => Q) := fun o => IsZmodZmodEqPred20 (B' o) (Z o) with h_step_hyp_21066
  have hAB : MatrixLinearNs1134 fun o => (A o, B o) := by
    let e : (CoreArithmeticNs2200.Box (fun _ : ArtinGaloisNs1314 Φ β r => Q₂)) × ((CoreArithmeticNs2200.Box (fun _ : ArtinGaloisNs1314 Φ β r => Q)) ×
        (CoreArithmeticNs2200.Box (fun _ : ArtinGaloisNs1314 Φ β r => artinGaloisDef_686))) ≃
        ((CoreArithmeticNs2200.Box (fun _ : ArtinGaloisNs1314 Φ β r => Q₂)) × (CoreArithmeticNs2200.Box (fun _ : ArtinGaloisNs1314 Φ β r => Q))) ×
          (CoreArithmeticNs2200.Box (fun _ : ArtinGaloisNs1314 Φ β r => artinGaloisDef_686)) :=
      { toFun := fun p => ((p.1, IsZmodZmodEqPred20 p.2.1 p.2.2), p.2.2)
        invFun := fun p => (p.1.1, (fun α => p.1.2 α - ((p.2 α).val : ZMod Q), p.2))
        left_inv := fun p => Prod.ext rfl (Prod.ext (funext fun α => by simp [IsZmodZmodEqPred20]) rfl)
        right_inv := fun p => Prod.ext (Prod.ext rfl (funext fun α => by simp [IsZmodZmodEqPred20])) rfl }
    have h2 : MatrixLinearNs1134 fun o => ((A o, B o), Z o) := MatrixLinearNs1134.comp hU (MatrixLinearNs370.convex_measure_eq_lem_4216 e)
    exact ((convex_measure_iff_lem_102 (E := fun o => (A o, B o)) (E' := Z)).1 h2).1
  have hA : MatrixLinearNs1134 A := ((convex_measure_iff_lem_102 (E := A) (E' := B)).1 hAB).1
  have hB : MatrixLinearNs1134 B := ((convex_measure_iff_lem_102 (E := A) (E' := B)).1 hAB).2.1
  have hAB' : MatrixLinearNs1134 fun o => IsZmodZmodEqPred20 (A o) (B o) :=
    convex_measure_eq_of_zmod_lem_468 hAB (fun b : CoreArithmeticNs2200.Box (fun _ : ArtinGaloisNs1314 Φ β r => Q) => fun α => ((b α).val : ZMod Q₂))
  by_cases prop_fld_1538 : Fintype.card (ArtinGaloisNs1314 Φ β r) = 0
  · haveI : IsEmpty (ArtinGaloisNs1314 Φ β r) := Fintype.card_eq_zero_iff.mp prop_fld_1538
    rw [ConvexMeasureNs440.combinatorics_graph_eq_zero_lem_266 _ A hA, ConvexMeasureNs440.combinatorics_graph_eq_zero_lem_266 _ B hB,
      ConvexMeasureNs440.combinatorics_graph_eq_zero_lem_266 _ _ hAB', dist_self]
    simp [prop_fld_1538]
  have hM1 : (1 : ℝ) ≤ Real.sqrt (Fintype.card (ArtinGaloisNs1314 Φ β r)) := by
    rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    exact Real.sqrt_le_sqrt (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr prop_fld_1538)
  obtain ⟨val_fld_1388, h_step_hyp_40812⟩ := hK hN hRK hl h_le_hyp_14004 J
  obtain ⟨h_step_hyp_15688, h_step_hyp_41232⟩ := hK hN hRK hl₂ h_log_le_hyp_856 J₂
  clear hK
  have hρ : ((convexMeasureDef_276 β r : ℝ≥0) : ℝ) ≠ 0 := by
    have : convexMeasureDef_276 β r ≠ 0 := by
      unfold convexMeasureDef_276
      have := hN.prop_fld_2116
      omega
    exact_mod_cast this
  have h_step_hyp_47996 : ∀ {q h_step_hyp_55202 : ℕ} [NeZero q] [NeZero h_step_hyp_55202]
      (h_step_hyp_23598 : ∀ x : ArtinGaloisNs1314 Φ β r, w.ConvexMeasureNs1206 sc h_step_hyp_55202 ((convexMeasureDef_690 (β := β) h η k₀ x).convex_measure_eq_lem_2594 h η))
      (h_step_hyp_62452 : ∀ x : ArtinGaloisNs1314 Φ β r, w.ConvexMeasureNs1206 sc h_step_hyp_55202 (ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs398.convexMeasureDef_680 h η β r k₀ (x.1.2 : ℕ) (x.2 : ℕ))),
      PolynomialRingsNs52.MatrixLinearExpansionNs (ConvexMeasureNs1988.smul (convexMeasureDef_276 β r : ℝ≥0) (ConvexMeasureNs1988.coreArithmeticDef_34 fun x => (h_step_hyp_23598 x).toArtinGaloisNs814.toConvexMeasureNs1988)) (CoreArithmeticNs32.IsZmodPropPred18 (2 * r : ℝ≥0) h_step_hyp_62452)
          ((convexMeasureDef_276 β r : ℝ) * ConvexMeasureNs1482.tendstoDef sc 1 * Real.sqrt (Fintype.card (ArtinGaloisNs1314 Φ β r))) →
        PolynomialRingsNs52.MatrixLinearExpansionNs (convex_measure_eq_lem_6218 (Φ := Φ) (β := β) (r := r) (some (primeDef_168 v)) q (ConvexMeasureNs1988.coreArithmeticDef_34 fun x => (h_step_hyp_23598 x).toArtinGaloisNs814.toConvexMeasureNs1988))
          (ConvexMeasureNs1988.smul ((convexMeasureDef_276 β r : ℝ≥0)⁻¹)
            (CoreArithmeticNs32.wittSubspaceDef_20 (fun _ : ArtinGaloisNs1314 Φ β r => q) (some (primeDef_168 v)) (2 * r : ℝ≥0) (CoreArithmeticNs32.IsZmodPropPred18 (2 * r : ℝ≥0) h_step_hyp_62452)))
          (ConvexMeasureNs1482.tendstoDef sc 1 * Real.sqrt (Fintype.card (ArtinGaloisNs1314 Φ β r))) := by
    intro q h_step_hyp_55202 _ _ h_step_hyp_23598 h_step_hyp_62452 h_le_hyp_14648 X hX
    have hn := PolynomialRingsNs52.MatrixLinearExpansionNs.smul ((convexMeasureDef_276 β r : ℝ≥0)⁻¹)
      (CoreArithmeticNs32.convex_measure_prop_of_zmod_lem_28 (q' := fun _ : ArtinGaloisNs1314 Φ β r => q) (some (primeDef_168 v)) (2 * r : ℝ≥0) h_le_hyp_14648)
    have h_norm_hyp_176 : (convexMeasureDef_276 β r : ℝ) ≠ 0 := by exact_mod_cast hρ
    refine (hn X hX).trans (le_of_eq ?_)
    rw [NNReal.coe_inv, NNReal.coe_natCast, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ h_norm_hyp_176, one_mul]
  have hS := hP hN h_step_hyp_37434 h_le_hyp_8790 h_step_hyp_27704 hY h_step_hyp_2524 hl h_le_hyp_14004 hl₂ h_log_le_hyp_856 val_fld_1388 h_step_hyp_15688 v A B hAB
  clear hP
  set h_step_hyp_6886 : ℝ≥0 := (convexMeasureDef_276 β r : ℝ≥0)⁻¹ with h_integrable_hyp_104
  set x₂ := (CoreArithmeticNs32.wittSubspaceDef_20 (fun _ : ArtinGaloisNs1314 Φ β r => Q₂) (some (primeDef_168 v)) (2 * r : ℝ≥0) (CoreArithmeticNs32.IsZmodPropPred18 (2 * r : ℝ≥0) h_step_hyp_15688)).Y A
  set y₁ := (CoreArithmeticNs32.wittSubspaceDef_20 (fun _ : ArtinGaloisNs1314 Φ β r => Q) (some (primeDef_168 v)) (2 * r : ℝ≥0) (CoreArithmeticNs32.IsZmodPropPred18 (2 * r : ℝ≥0) val_fld_1388)).Y B
  set y₂ := (CoreArithmeticNs32.wittSubspaceDef_20 (fun _ : ArtinGaloisNs1314 Φ β r => Q₂) (some (primeDef_168 v)) (2 * r : ℝ≥0)
    (CoreArithmeticNs32.IsZmodPropPred18 (2 * r : ℝ≥0) h_step_hyp_15688)).Y (fun o => IsZmodZmodEqPred20 (A o) (B o))
  have h_le_hyp_10326 : (h_step_hyp_6886 : ℝ) ≤ 1 := by
    rw [h_integrable_hyp_104, NNReal.coe_inv]
    refine inv_le_one_of_one_le₀ ?_
    have : 1 ≤ convexMeasureDef_276 β r := by
      unfold convexMeasureDef_276
      have := hN.prop_fld_2116
      omega
    exact_mod_cast this
  have hmid : dist (h_step_hyp_6886 • x₂ ⊞₂ h_step_hyp_6886 • y₁) (h_step_hyp_6886 • x₂ ⊞₂ h_step_hyp_6886 • y₂) ≤ |CP| * ConvexMeasureNs1482.tendstoDef sc 5 := by
    rw [← CoreArithmeticNs3666.convex_measure_eq_lem_5054, ← CoreArithmeticNs3666.convex_measure_eq_lem_5054, CoreArithmeticNs3666.tensor_liouville_eq_lem_858]
    have h0 : 0 ≤ dist (x₂ ⊞₂ y₁) (x₂ ⊞₂ y₂) := dist_nonneg
    calc (h_step_hyp_6886 : ℝ) * dist (x₂ ⊞₂ y₁) (x₂ ⊞₂ y₂) ≤ 1 * dist (x₂ ⊞₂ y₁) (x₂ ⊞₂ y₂) :=
          mul_le_mul_of_nonneg_right h_le_hyp_10326 h0
      _ ≤ CP * ConvexMeasureNs1482.tendstoDef sc 5 := by rw [one_mul]; exact hS
      _ ≤ |CP| * ConvexMeasureNs1482.tendstoDef sc 5 :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg (by linarith) _)
  have h_le_hyp_2036 : ConvexMeasureNs1482.tendstoDef sc 1 ≤ ConvexMeasureNs1482.tendstoDef sc 5 := by
    unfold ConvexMeasureNs1482.tendstoDef
    exact Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
  have h_le_hyp_5278 : 0 ≤ ConvexMeasureNs1482.tendstoDef sc 5 := Real.rpow_nonneg (by linarith) _
  set M := Real.sqrt (Fintype.card (ArtinGaloisNs1314 Φ β r) : ℝ) with hM
  set a := (convex_measure_eq_lem_6218 (Φ := Φ) (β := β) (r := r) (some (primeDef_168 v)) Q₂ (ConvexMeasureNs1988.coreArithmeticDef_34 fun x => (J₂ x).toArtinGaloisNs814.toConvexMeasureNs1988)).Y A
    with ha
  set b := (convex_measure_eq_lem_6218 (Φ := Φ) (β := β) (r := r) (some (primeDef_168 v)) Q (ConvexMeasureNs1988.coreArithmeticDef_34 fun x => (J x).toArtinGaloisNs814.toConvexMeasureNs1988)).Y B
    with hb
  set c := (convex_measure_eq_lem_6218 (Φ := Φ) (β := β) (r := r) (some (primeDef_168 v)) Q₂ (ConvexMeasureNs1988.coreArithmeticDef_34 fun x => (J₂ x).toArtinGaloisNs814.toConvexMeasureNs1988)).Y
    (fun o => IsZmodZmodEqPred20 (A o) (B o)) with hc
  have n₁ : dist b (h_step_hyp_6886 • y₁) ≤ ConvexMeasureNs1482.tendstoDef sc 1 * M := h_step_hyp_47996 J val_fld_1388 h_step_hyp_40812 B hB
  have n₂ : dist a (h_step_hyp_6886 • x₂) ≤ ConvexMeasureNs1482.tendstoDef sc 1 * M := h_step_hyp_47996 J₂ h_step_hyp_15688 h_step_hyp_41232 A hA
  have n₃ : dist c (h_step_hyp_6886 • y₂) ≤ ConvexMeasureNs1482.tendstoDef sc 1 * M := h_step_hyp_47996 J₂ h_step_hyp_15688 h_step_hyp_41232 _ hAB'
  have h_step_hyp_51080 : ConvexMeasureNs1482.tendstoDef sc 1 * M ≤ ConvexMeasureNs1482.tendstoDef sc 5 * M := mul_le_mul_of_nonneg_right h_le_hyp_2036 (Real.sqrt_nonneg _)
  have val_fld_3886 : |CP| * ConvexMeasureNs1482.tendstoDef sc 5 ≤ |CP| * (ConvexMeasureNs1482.tendstoDef sc 5 * M) :=
    mul_le_mul_of_nonneg_left (le_mul_of_one_le_right h_le_hyp_5278 hM1) (abs_nonneg _)
  have hsplit : (4 + |CP|) * ConvexMeasureNs1482.tendstoDef sc 5 * M = 4 * (ConvexMeasureNs1482.tendstoDef sc 5 * M) + |CP| * (ConvexMeasureNs1482.tendstoDef sc 5 * M) := by ring
  calc dist (a ⊞₂ b) (a ⊞₂ c)
      ≤ dist (a ⊞₂ b) (h_step_hyp_6886 • x₂ ⊞₂ h_step_hyp_6886 • y₁) + dist (h_step_hyp_6886 • x₂ ⊞₂ h_step_hyp_6886 • y₁) (h_step_hyp_6886 • x₂ ⊞₂ h_step_hyp_6886 • y₂) +
          dist (h_step_hyp_6886 • x₂ ⊞₂ h_step_hyp_6886 • y₂) (a ⊞₂ c) := dist_triangle4 _ _ _ _
    _ ≤ (dist a (h_step_hyp_6886 • x₂) + dist b (h_step_hyp_6886 • y₁)) + |CP| * ConvexMeasureNs1482.tendstoDef sc 5 +
          (dist (h_step_hyp_6886 • x₂) a + dist (h_step_hyp_6886 • y₂) c) :=
        add_le_add_three (CoreArithmeticNs3666.convex_measure_eq_lem_7224 _ _ _ _) hmid (CoreArithmeticNs3666.convex_measure_eq_lem_7224 _ _ _ _)
    _ ≤ (4 + |CP|) * ConvexMeasureNs1482.tendstoDef sc 5 * M := by
        rw [dist_comm (h_step_hyp_6886 • x₂) a, dist_comm (h_step_hyp_6886 • y₂) c, hsplit]
        linarith

end ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs2226.ConvexMeasureNs146
