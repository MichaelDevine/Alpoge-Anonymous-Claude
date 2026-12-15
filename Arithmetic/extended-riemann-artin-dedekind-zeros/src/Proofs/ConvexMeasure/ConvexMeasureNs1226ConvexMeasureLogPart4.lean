module

public import Proofs.ConvexMeasure.ConvexMeasureNs1482Zmod336
public import Proofs.MatrixLinear.ArtinDedekindLSeriesRelationsMatrix26
public import Proofs.ConvexMeasure.ConvexMeasureNs1482ConvexMeasureLogPart3
public import Proofs.ConvexMeasure.MatrixLinearNs370IntegrableIntegralEqPart2
public import Proofs.ConvexMeasure.MatrixLinearNs370LogLePred30Part2
public import Proofs.ConvexMeasure.MatrixLinearNs370OrderConvexMeasureLePart2
public import Proofs.CoreArithmetic.CoreArithmeticNs2318FlatAbelianHeightsIffPart2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.ConvexMeasureNs1482.ConvexMeasureNs1226

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {q q' Q Q₂ : ℕ} [NeZero q] [NeZero q'] [NeZero Q] [NeZero Q₂]
  {a : ℕ → ℝ → ℝ≥0} {θ : ℝ≥0}

private theorem convex_measure_prop_of_log_lem_4 {s t u : ℕ → ℝ → ℝ≥0} (hu : s + t = u) (hQ : (q : ℝ) * sc.T ^ 10 ≤ Q)
    (h_step_hyp_55370 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ)) (hT : IsTendstoEqPred20 sc) (Js : w.ConvexMeasureNs1206 sc Q s) (ArtinGaloisNs2104 : w.ConvexMeasureNs1206 sc Q t)
    (h_matrix_hyp_68 : w.ConvexMeasureNs1206 sc Q u) (ConvexMeasureNs1902 : w.ConvexMeasureNs1206 sc Q ((1 / 2 : ℝ≥0) • u)) (ConvexMeasureNs1344 : w.ConvexMeasureNs1206 sc Q ((1 / 2 : ℝ≥0) • (u + s)))
    (CoreArithmeticNs820 : w.ConvexMeasureNs1206 sc Q ((1 / 2 : ℝ≥0) • (u + t)))
    {h_step_hyp_46276 : ZmodLogZmodStruct w sc q s} {h_step_hyp_14742 : ZmodLogZmodStruct w sc q t} {h_step_hyp_58660 : ZmodLogZmodStruct w sc q u}
    {h_step_hyp_4124 : ZmodLogZmodStruct w sc q ((1 / 2 : ℝ≥0) • u)} {h_step_hyp_41554 : ZmodLogZmodStruct w sc q ((1 / 2 : ℝ≥0) • (u + s))}
    {h_step_hyp_54080 : ZmodLogZmodStruct w sc q ((1 / 2 : ℝ≥0) • (u + t))} (hs : AbsZmodStruct2 h_step_hyp_46276) (ht : AbsZmodStruct2 h_step_hyp_14742) (hu' : AbsZmodStruct2 h_step_hyp_58660)
    (h0 : AbsZmodStruct2 h_step_hyp_4124) (h1 : AbsZmodStruct2 h_step_hyp_41554) (h2 : AbsZmodStruct2 h_step_hyp_54080) :
    MatrixLinearExpansionNs (add h_step_hyp_46276.toConvexMeasureNs1988 h_step_hyp_14742.toConvexMeasureNs1988) h_step_hyp_58660.toConvexMeasureNs1988 (tendstoDef sc 2) := by
  subst hu
  exact ArtinDedekindLSeries.ConvexMeasureNs1482.convex_measure_prop_of_log_lem_82 hQ h_step_hyp_55370 hT Js ArtinGaloisNs2104 h_matrix_hyp_68 ConvexMeasureNs1902 h0 ConvexMeasureNs1344 h1 CoreArithmeticNs820 h2 hs ht hu'

theorem convex_measure_prop_of_log_lem_2 (hT : IsTendstoEqPred20 sc) (hQ : (q : ℝ) * sc.T ^ 10 ≤ Q) (h_step_hyp_55370 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ)) (hq : (q' : ℝ) * sc.T ^ 4 ≤ q)
    (h_step_hyp_578 : w.ConvexMeasureNs1206 sc Q a) (h_step_hyp_1282 : w.ConvexMeasureNs1206 sc Q (fun m μ => min (a m μ) θ)) (h_step_hyp_7182 : w.ConvexMeasureNs1206 sc Q (fun m μ => a m μ - θ))
    (h_step_hyp_18618 : w.ConvexMeasureNs1206 sc Q ((1 / 2 : ℝ≥0) • a)) (h_step_hyp_61852 : w.ConvexMeasureNs1206 sc Q ((1 / 2 : ℝ≥0) • (a + (fun m μ => min (a m μ) θ))))
    (h_step_hyp_60708 : w.ConvexMeasureNs1206 sc Q ((1 / 2 : ℝ≥0) • (a + (fun m μ => a m μ - θ))))
    {ζ : ZmodLogZmodStruct w sc q a} {h_step_hyp_55514 : ZmodLogZmodStruct w sc q (fun m μ => min (a m μ) θ)} {h_step_hyp_38028 : ZmodLogZmodStruct w sc q (fun m μ => a m μ - θ)}
    {h_step_hyp_44986 : ZmodLogZmodStruct w sc q ((1 / 2 : ℝ≥0) • a)} {h_step_hyp_16724 : ZmodLogZmodStruct w sc q ((1 / 2 : ℝ≥0) • (a + (fun m μ => min (a m μ) θ)))}
    {h_step_hyp_49226 : ZmodLogZmodStruct w sc q ((1 / 2 : ℝ≥0) • (a + (fun m μ => a m μ - θ)))} (hζ : AbsZmodStruct2 ζ) (h_step_hyp_7920 : AbsZmodStruct2 h_step_hyp_55514) (h_step_hyp_43496 : AbsZmodStruct2 h_step_hyp_38028)
    (h_step_hyp_25536 : AbsZmodStruct2 h_step_hyp_44986) (h_step_hyp_48780 : AbsZmodStruct2 h_step_hyp_16724) (h_step_hyp_51512 : AbsZmodStruct2 h_step_hyp_49226)
    {Z : towerBound → ZMod q} {X' : towerBound → ZMod q'} (h_eq_hyp_4346 : MatrixLinearNs1134 fun o => (Z o, X' o)) :
    dist (ζ.Y (fun o => Z o + ((X' o).val : ZMod q)) ⊞₂ θ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X')
      (h_step_hyp_55514.Y (fun o => Z o + ((X' o).val : ZMod q)) ⊞₂ θ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X' ⊞₂ h_step_hyp_38028.Y (fun o => Z o + ((X' o).val : ZMod q))) ≤ 2 * tendstoDef sc 2 := by
  classical
  set W := w.A.toConvexMeasureNs210 with hW
  have IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z := CombinatoricsGraphNs104.convex_measure_eq_lem_6298 h_eq_hyp_4346
  have hX' : MatrixLinearNs1134 X' := CombinatoricsGraphNs104.convex_measure_eq_lem_7358 h_eq_hyp_4346
  have h_step_hyp_29794 : Indep Z X' := ((convex_measure_iff_lem_102).1 h_eq_hyp_4346).2.2
  obtain ⟨h_step_hyp_40914, hDX⟩ := Indep.wittSubspaceDef_454 IsConvexMeasureExistsPred82 h_step_hyp_29794 (fun x : ZMod q' => Equiv.addRight (((x.val : ℕ)) : ZMod q))
  simp only [Equiv.coe_addRight] at h_step_hyp_40914 hDX
  set D : towerBound → ZMod q := fun o => Z o + ((X' o).val : ZMod q) with hD
  have hsum : (fun m μ => min (a m μ) θ) + (fun m μ => a m μ - θ) = a := by
    funext m μ
    simp only [Pi.add_apply]
    rw [add_comm]
    exact tsub_add_min
  have hN := convex_measure_prop_of_log_lem_4 hsum hQ h_step_hyp_55370 hT h_step_hyp_1282 h_step_hyp_7182 h_step_hyp_578 h_step_hyp_18618 h_step_hyp_61852 h_step_hyp_60708 h_step_hyp_7920 h_step_hyp_43496 hζ h_step_hyp_25536 h_step_hyp_48780 h_step_hyp_51512 D h_step_hyp_40914
  change dist (h_step_hyp_55514.Y D ⊞₂ h_step_hyp_38028.Y D) (ζ.Y D) ≤ tendstoDef sc 2 at hN
  have mF : (θ • IsMvpolyPolyIdealEqZeroPred12 W X').integrable_integral_eq_of_tendsto_lem = 0 := ArtinDedekindLSeries.ConvexMeasureNs1988.convex_measure_eq_zero_lem_238 θ X' hX'
  have h_step_hyp_48996 : ConvexMeasureConeNs14 (θ • IsMvpolyPolyIdealEqZeroPred12 W X') := convex_measure_eq_lem_3976 mF
  have IsArtinGaloisExistsPred252 : ConvexMeasureConeNs2 X' (θ • IsMvpolyPolyIdealEqZeroPred12 W X') := ConvexMeasureNs1908.convex_measure_eq_lem_7566 (convex_measure_eq_lem_6708 hX'.1) θ
  have polynomial_rings_iff_lem_218 : ConvexMeasureConeNs2 D (h_step_hyp_55514.Y D) := h_step_hyp_55514.fix D h_step_hyp_40914
  have fr : ConvexMeasureConeNs2 D (h_step_hyp_38028.Y D) := h_step_hyp_38028.fix D h_step_hyp_40914
  have hreg := (convex_measure_eq_lem_3186 (W := W) hDX.symm h_step_hyp_48996 IsArtinGaloisExistsPred252 polynomial_rings_iff_lem_218 fr).2
  have e1 : h_step_hyp_55514.Y D ⊞₂ θ • IsMvpolyPolyIdealEqZeroPred12 W X' ⊞₂ h_step_hyp_38028.Y D = (h_step_hyp_55514.Y D ⊞₂ h_step_hyp_38028.Y D) ⊞₂ θ • IsMvpolyPolyIdealEqZeroPred12 W X' := by
    rw [convex_measure_eq_lem_5090 (h_step_hyp_55514.Y D ⊞₂ h_step_hyp_38028.Y D), hreg, convex_measure_eq_lem_5090 (θ • IsMvpolyPolyIdealEqZeroPred12 W X') (h_step_hyp_55514.Y D)]
  rw [e1]
  have val_fld_2864 : (0 : ℝ) ≤ sc.T := le_trans (by positivity) hT.1
  have he0 : 0 ≤ tendstoDef sc 2 := Real.rpow_nonneg val_fld_2864 _
  calc _ ≤ dist (ζ.Y D) (h_step_hyp_55514.Y D ⊞₂ h_step_hyp_38028.Y D) := ConvexMeasureNs1908.convex_measure_le_lem_2110 _ _ _
    _ ≤ tendstoDef sc 2 := by rw [dist_comm]; exact hN
    _ ≤ 2 * tendstoDef sc 2 := by linarith

end ArtinDedekindLSeries.ConvexMeasureNs1482.ConvexMeasureNs1226
