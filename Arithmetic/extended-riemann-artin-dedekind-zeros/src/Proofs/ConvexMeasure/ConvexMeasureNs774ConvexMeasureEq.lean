module

public import Proofs.WittSubspace.ConvexMeasureNs904MatrixDet14
public import Proofs.MatrixLinear.ConvexMeasureNs188SumMem1672
public import Proofs.MatrixLinear.MatrixLinearNs532DetMatrix44
public import Proofs.ConvexMeasure.ConvexMeasureNs2076ConvexMeasure836
public import Proofs.ConvexMeasure.ConvexMeasureNs794Zmod194

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.ConvexMeasureNs188.ConvexMeasureNs904.ConvexMeasureNs774
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 PlacedTensorLiouville.ConvexMeasureNs2026 Matrix ArtinDedekindLSeries.ConvexMeasureNs188

section Curves
variable {K : Type} [Field K] [Infinite K] {Λ : ConvexMeasureNs412 K} {M : ConvexMeasureNs826.{0} K} [DecidableEq K]

theorem convex_measure_eq_lem_6760 (γ : GL (Fin 2) K) (z : M.F) : (ConvexMeasureNs1422.IsAbelianHeightsLePred24 Λ z).artin_galois_eq_zero_of_mvpoly_poly_lem_20 γ = ConvexMeasureNs1422.IsAbelianHeightsLePred24 Λ z := by
  apply FilteredRingGrading.ext
  funext a
  simp only [ConvexMeasureNs1422.artin_galois_eq_zero_of_mvpoly_poly_lem_20, ConvexMeasureNs1422.IsAbelianHeightsLePred24, FilteredRingGrading.convex_measure_eq_lem_466]
  exact ConvexMeasureNs1758.ext fun s => rfl

theorem convex_measure_eq_lem_7662 (γ : GL (Fin 2) K) (z : M.F) (ξ : ConvexMeasureNs1422 Λ M) :
    tensorLiouvilleDef_126 (ConvexMeasureNs1422.IsAbelianHeightsLePred24 Λ z) (ξ.artin_galois_eq_zero_of_mvpoly_poly_lem_20 γ) = tensorLiouvilleDef_126 (ConvexMeasureNs1422.IsAbelianHeightsLePred24 Λ z) ξ := by
  have h := (ConvexMeasureNs1422.convex_measure_eq_lem_6728 (ConvexMeasureNs1422.IsAbelianHeightsLePred24 Λ z) ξ OnePoint.infty z γ).1
  rwa [convex_measure_eq_lem_6760] at h

theorem convex_measure_eq_lem_6392 (γ : GL (Fin 2) K) (ξ : ConvexMeasureNs1422 Λ M) : norm_integral_eq_of_measurable_lem (ξ.artin_galois_eq_zero_of_mvpoly_poly_lem_20 γ) ^ 2 = norm_integral_eq_of_measurable_lem ξ ^ 2 := by
  rw [← CoreArithmeticNs3666.convex_measure_eq_zero_lem_266, ← CoreArithmeticNs3666.convex_measure_eq_zero_lem_266]
  exact (ConvexMeasureNs1422.convex_measure_eq_lem_6728 ξ ξ OnePoint.infty 0 γ).1

theorem convex_measure_eq_lem_5924 (γ : GL (Fin 2) K) (ξ : ConvexMeasureNs1422 Λ M) : (ξ.artin_galois_eq_zero_of_mvpoly_poly_lem_20 γ).PolynomialRingsNs64 = ξ.PolynomialRingsNs64 :=
  (ConvexMeasureNs1422.convex_measure_eq_lem_6728 ξ ξ OnePoint.infty 0 γ).2.1

theorem convex_measure_eq_lem_2664 (γ : GL (Fin 2) K) (ξ : ConvexMeasureNs1422 Λ M) (s : OnePoint K) (z : M.F) :
    ConvexMeasureNs1422.convex_measure_le_lem_46 s z (ξ.artin_galois_eq_zero_of_mvpoly_poly_lem_20 γ) = ConvexMeasureNs1422.convex_measure_le_lem_46 (γ • s) z ξ :=
  (ConvexMeasureNs1422.convex_measure_eq_lem_6728 ξ ξ s z γ).2.2

end Curves

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (S : WittSubspaceNs1120 D) {n r : ℕ}

theorem convex_measure_eq_lem_7682 (w : ℤ) : Node2.IsConvexMeasureExistsPred2 p (some w) = ((w : AlgClosureLoc6 p) : OnePoint (AlgClosureLoc6 p)) := by
  simp [Node2.IsConvexMeasureExistsPred2, Node2.IsSubmoduleIffPred, linear_recurrence_le_lem]

theorem matrix_eq_lem_632 : Node2.IsConvexMeasureExistsPred2 p none = (OnePoint.infty : OnePoint (AlgClosureLoc6 p)) := by
  simp [Node2.IsConvexMeasureExistsPred2, Node2.IsSubmoduleIffPred, linear_recurrence_le_lem]

theorem matrix_eq_lem_2698 (v : AlgClosureLoc6 p) :
    ((matrixDetDef_14 v : GL (Fin 2) (AlgClosureLoc6 p)) : Matrix (Fin 2) (Fin 2) (AlgClosureLoc6 p)) = !![1, v; 0, 1] := rfl

open Classical in
theorem convex_measure_eq_lem_3036 (v : AlgClosureLoc6 p) : matrixDetDef_14 v • (OnePoint.infty : OnePoint (AlgClosureLoc6 p)) = OnePoint.infty := by
  rw [OnePoint.smul_infty_eq_self_iff, matrix_eq_lem_2698]
  simp

open Classical in
theorem convex_measure_eq_lem_1478 (v₀ w : ℤ) :
    matrixDetDef_14 (-(v₀ : AlgClosureLoc6 p)) • Node2.IsConvexMeasureExistsPred2 p (some w) = Node2.IsConvexMeasureExistsPred2 p (some (w - v₀)) := by
  rw [convex_measure_eq_lem_7682, convex_measure_eq_lem_7682, OnePoint.smul_some_eq_ite, matrix_eq_lem_2698]
  simp [sub_eq_add_neg]

open Classical in
theorem convex_measure_eq_lem_1440 (v₀ : ℤ) (v : Node2) :
    matrixDetDef_14 (-(v₀ : AlgClosureLoc6 p)) • Node2.IsConvexMeasureExistsPred2 p v = Node2.IsConvexMeasureExistsPred2 p (v.map (· - v₀)) := by
  cases v with
  | none => simp only [Option.map_none]; rw [matrix_eq_lem_632]; exact convex_measure_eq_lem_3036 _
  | some w => exact convex_measure_eq_lem_1478 v₀ w

theorem zmod_eq_lem_586 (a : AbsAbsStruct r) (Z : towerBound → Fin (r + 1) → ZMod (p ^ n)) (v₀ w : ℤ) :
    zmodZmodDef_46 S n a (fun ω => sumDef_528 (v₀ : ZMod (p ^ n)) (Z ω)) (w - v₀) = zmodZmodDef_46 S n a Z w := by
  unfold zmodZmodDef_46
  congr 1
  funext ω
  simp only [sumDef_528, Matrix.mulVec_mulVec, matrix_eq_lem_2174]
  congr 2
  push_cast
  ring

theorem convex_measure_eq_of_zmod_lem_662 {a : AbsAbsStruct r} (ha : IsConvexMeasureEqPred56 n a) (matrix_eq_lem_2288 : ConvexMeasureNs1216 p a) {Z : towerBound → Fin (r + 1) → ZMod (p ^ n)}
    (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z) (s : ZMod (p ^ n)) : zmodDef_228 S n a (fun ω => sumDef_528 s (Z ω)) = zmodDef_228 S n a Z := by
  unfold zmodDef_228
  exact convex_measure_eq_of_matrix_zmod_lem_6 S (fun i => ha (Fin.rev i)) (MatrixLinearNs532.prime_eq_lem_48 matrix_eq_lem_2288) (det_lt_lem_18 r s).1
    (fun i => by rw [(det_lt_lem_18 r s).2 i]; exact isUnit_one) IsConvexMeasureExistsPred82

theorem zmod_eq_lem_592 {a : AbsAbsStruct r} (ha : IsConvexMeasureEqPred56 n a) (matrix_eq_lem_2288 : ConvexMeasureNs1216 p a) {Z : towerBound → Fin (r + 1) → ZMod (p ^ n)}
    (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z) (v₀ : ℤ) (v : Node2) :
    IsAbsZmodPropPred8 S n a Z v = IsAbsZmodPropPred8 S n a (fun ω => sumDef_528 (v₀ : ZMod (p ^ n)) (Z ω)) (v.map (· - v₀)) := by
  cases v with
  | none => exact (convex_measure_eq_of_zmod_lem_662 S ha matrix_eq_lem_2288 IsConvexMeasureExistsPred82 _).symm
  | some w => exact (zmod_eq_lem_586 S a Z v₀ w).symm

omit [Fact p.Prime] [W.IsDense] in
theorem sum_eq_zero_lem_254 {a : ℕ → ℝ → ℝ≥0} (ha : AnalyticZeroFree.ConvexMeasureNs1910 n a) (k : ℕ) : AnalyticZeroFree.ConvexMeasureNs1910 n (k • a) := by
  obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := ha
  refine ⟨fun m => ?_, ⟨k • B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm' => ?_⟩
  · simpa [Pi.smul_apply] using (hm m).const_smul k
  · simp only [Pi.smul_apply]
    exact nsmul_le_nsmul_right (hB m μ) k
  · simp only [Pi.smul_apply]
    exact nsmul_le_nsmul_right (hd m μ) k
  · simp [hz m hm']

theorem convex_measure_prop_lem_216 (hW : AnalyticZeroFree.IsConvexMeasureIffPred8) {U : Set ℝ} (hUo : IsOpen U) (hUI : U ⊆ matrix_linear_eq_lem_80 p) :
    IsConvexMeasureEqPred56 n (convexMeasureDef_56 r n (artinGaloisDef_1432 U)) := fun _ =>
  sum_eq_zero_lem_254 (AnalyticZeroFree.Cone.ConvexMeasureNs794.convex_measure_prop_of_measurable_lem_56 hW hUo.measurableSet hUI le_rfl) _

omit [Fact p.Prime] [W.IsDense] in
theorem matrix_prime_eq_lem_2 (γ : ℝ → ℝ≥0) : ConvexMeasureNs1216 p (convexMeasureDef_56 r n γ) := by
  intro i j μ _
  simp only [convexMeasureDef_56, Pi.smul_apply]
  exact nsmul_le_nsmul_left zero_le (by simp; omega)

end ArtinDedekindLSeries.ConvexMeasureNs188.ConvexMeasureNs904.ConvexMeasureNs774

namespace ArtinDedekindLSeries.ConvexMeasureNs188.ConvexMeasureNs904
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 PlacedTensorLiouville.ConvexMeasureNs2026 Matrix ArtinDedekindLSeries.ConvexMeasureNs188

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (S : WittSubspaceNs1120 D) {n r : ℕ}

open Classical in
theorem convex_measure_prop_of_zmod_lem_70 (hW : AnalyticZeroFree.IsConvexMeasureIffPred8) {U : Set ℝ} (hU : IsOpen U) (hUI : U ⊆ matrix_linear_eq_lem_80 p)
    {Z : towerBound → Fin (r + 1) → ZMod (p ^ n)} (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z) {v₀ : ℤ} {c : Fin (r + 1) → ℕ → ℝ≥0} (hc : IsConvexMeasureEqZeroPred4 n c)
    {η : CurveReduction p W.M} (hη : ZmodStruct46 S n U (fun ω => sumDef_528 (v₀ : ZMod (p ^ n)) (Z ω)) 0 c η) :
    ZmodStruct46 S n U Z v₀ c (ConvexMeasureNs1422.artin_galois_eq_zero_of_mvpoly_poly_lem_20 (matrixDetDef_14 (-(v₀ : AlgClosureLoc6 p))) η) := by
  have h_card_hyp_30 : ∀ y : Fin (r + 1) → ℕ → ℝ≥0, IsConvexMeasureEqZeroPred4 n y → IsConvexMeasureEqPred56 n (convexMeasureDef_830 y U) := fun y hy => ConvexMeasureNs2076.convex_measure_prop_of_measurable_lem_98 hy hU.measurableSet hUI
  have hUT : IsConvexMeasureEqPred56 n (convexMeasureDef_56 r n (artinGaloisDef_1432 U)) := ConvexMeasureNs774.convex_measure_prop_lem_216 hW hU hUI
  refine
    { convex_measure_eq_lem_2858 := ?_, fix := ?_, pos := ?_, neg := ?_, finrank_abs_zmod_eq_lem := ?_, con := ?_, fib := ?_, dg := ?_,
      val_fld_3192 := ?_, prop_fld_408 := ?_, gen := ?_, val_fld_6112 := ?_, val_fld_2860 := ?_ }
  · unfold ConvexMeasureNs1422.ConvexMeasureNs310
    rw [ConvexMeasureNs774.convex_measure_eq_lem_5924]
    exact hη.convex_measure_eq_lem_2858
  · intro s g hg
    rw [ConvexMeasureNs1422.convex_measure_eq_lem_1338]
    refine hη.fix _ g ?_
    change (fun ω => sumDef_528 (v₀ : ZMod (p ^ n)) (convex_measure_eq_lem_1760 g Z ω)) = _
    rw [hg]
  · intro u hu
    rw [ConvexMeasureNs774.convex_measure_eq_lem_7662]
    exact hη.pos u hu
  · intro B
    rw [ConvexMeasureNs774.convex_measure_eq_lem_7662]
    exact hη.neg B
  · rw [ConvexMeasureNs774.convex_measure_eq_lem_6392]
    exact hη.finrank_abs_zmod_eq_lem
  · intro y hy hg
    rw [ConvexMeasureNs774.convex_measure_eq_lem_2664, ConvexMeasureNs774.convex_measure_eq_lem_1478, ← ConvexMeasureNs774.zmod_eq_lem_586 S (convexMeasureDef_830 y U) Z v₀ v₀, sub_self]
    exact hη.con y hy hg
  · intro hg
    rw [ConvexMeasureNs1422.convex_measure_eq_lem_1338, ConvexMeasureNs774.convex_measure_eq_lem_1478, ← ConvexMeasureNs774.zmod_eq_lem_586 S (convexMeasureDef_830 c U) Z v₀ v₀, sub_self]
    exact hη.fib hg
  · intro hf
    unfold ConvexMeasureNs1422.matrix_linear_le_lem_12
    rw [ConvexMeasureNs774.convex_measure_eq_lem_5924]
    exact hη.dg hf
  · intro hf x hx
    rw [ConvexMeasureNs774.convex_measure_eq_lem_2664, ConvexMeasureNs774.convex_measure_eq_lem_3036,
      ← ConvexMeasureNs774.convex_measure_eq_of_zmod_lem_662 S hUT (ConvexMeasureNs774.matrix_prime_eq_lem_2 _) IsConvexMeasureExistsPred82 (v₀ : ZMod (p ^ n))]
    exact hη.val_fld_3192 hf x hx
  · intro hf y hy hfy hg
    rw [ConvexMeasureNs774.convex_measure_eq_lem_2664, ConvexMeasureNs774.convex_measure_eq_lem_3036,
      ← ConvexMeasureNs774.convex_measure_eq_of_zmod_lem_662 S (h_card_hyp_30 y hy) hfy IsConvexMeasureExistsPred82 (v₀ : ZMod (p ^ n))]
    exact hη.prop_fld_408 hf y hy hfy hg
  · intro hf y hy hfy v
    rw [ConvexMeasureNs774.convex_measure_eq_lem_7662, ConvexMeasureNs774.zmod_eq_lem_592 S (h_card_hyp_30 y hy) hfy IsConvexMeasureExistsPred82 v₀ v]
    exact hη.gen hf y hy hfy _
  · intro hi v
    rw [ConvexMeasureNs1422.convex_measure_eq_lem_1338, ConvexMeasureNs774.convex_measure_eq_lem_1440, ConvexMeasureNs774.zmod_eq_lem_592 S (h_card_hyp_30 c hc) hi.1 IsConvexMeasureExistsPred82 v₀ v]
    exact hη.val_fld_6112 hi _
  · intro hi w y hy hg
    rw [ConvexMeasureNs774.convex_measure_eq_lem_2664, ConvexMeasureNs774.convex_measure_eq_lem_1478, ← ConvexMeasureNs774.zmod_eq_lem_586 S (convexMeasureDef_830 y U) Z v₀ w]
    exact hη.val_fld_2860 hi _ y hy hg

end ArtinDedekindLSeries.ConvexMeasureNs188.ConvexMeasureNs904

