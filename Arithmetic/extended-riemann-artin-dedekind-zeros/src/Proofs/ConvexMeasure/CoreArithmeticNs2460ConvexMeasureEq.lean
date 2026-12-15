module

public import Proofs.CoreArithmetic.CoreArithmeticNs2460CoreArithmeticEq
import Proofs.ConvexMeasure.ArtinDedekindLSeriesOneTensorLiouville10
import Proofs.ConvexMeasure.ArtinDedekindLSeriesSplitConvexMeasureEq
import Proofs.ConvexMeasure.ConvexMeasureNs1060PiZmodEq1066
import Proofs.CoreArithmetic.AnalyticZeroFreeCoreArithmeticEqPart17
import Proofs.ConvexMeasure.MatrixLinearNs370CoreArithmetic2Part2
import Proofs.ConvexMeasure.MatrixLinearNs370DisjointEq52
import Proofs.ConvexMeasure.MatrixLinearNs370ConeConvexMeasureConePart3
import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureExistsPart16
import Proofs.CombinatoricsGraph.CombinatoricsGraphVarNsVarConvexMeasureExistsPart2
import Proofs.CombinatoricsGraph.CombinatoricsGraphVarNsConeAbsMem326Part2
import Proofs.ConvexMeasure.ConvexMeasureNs878ConvexMeasureBijPart2
import Proofs.CoreArithmetic.CoreArithmeticNs3634ConeCoreArithmeticLePart2
import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureIffPart4
import Proofs.ConvexMeasure.PlacedTensorLiouvilleMetricConvexMeasureEqPart2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleShiftConvexMeasureLePart2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.Filter.CoreArithmeticNs2460

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

namespace ConvexMeasureNs172

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232}

theorem convex_measure_eq_lem_2294 {Γ : Type} (X : towerBound → Γ) (K : ℝ≥0) (z : w.A.M.F) :
    absDef_484 X (K • z) = K • absDef_484 X z := by
  have hc := closed_abs_eq_lem_2 (X := w.A.M.F) X
  have hp := convex_measure_le_of_closed_lem hc.1 hc.2 z
  refine CoreArithmeticNs3634.core_arithmetic_eq_of_closed_lem_2 hc.1 hc.2 (hc.1.smul K _ hp.1) (fun y hy => ?_) ?_
  · rw [convex_measure_eq_lem_1146, convex_measure_eq_lem_1146]
    exact mul_le_mul_of_nonneg_left (hp.2.2.1 y hy) K.2
  · rw [convex_measure_eq_lem_6884, convex_measure_le_lem_1476, show absDef_484 X z = CoreArithmeticNs176.proj {y | ConvexMeasureConeNs2 X y} z from rfl, hp.2.1]
    apply le_of_eq
    ring

theorem convex_measure_eq_lem_5612 {Γ Φ : Type} [Fintype Γ] [Fintype Φ] {y y' : ConvexMeasureNs1988 w (Γ × Φ)} (X : towerBound → Γ)
    (h : ∀ U : towerBound → Φ, MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 X U) → y.Y (mvpoly_poly_eq_lem_28 X U) = y'.Y (mvpoly_poly_eq_lem_28 X U)) :
    (PolynomialRingsNs52.push y).Y X = (PolynomialRingsNs52.push y').Y X := by
  show PolynomialRingsNs52.IsConvexMeasureExistsPred14 y X = PolynomialRingsNs52.IsConvexMeasureExistsPred14 y' X
  unfold PolynomialRingsNs52.IsConvexMeasureExistsPred14
  split_ifs with h1
  · rw [h _ h1.choose_spec]
  · rfl

theorem convex_measure_prop_lem_1772 {Γ Φ : Type} [Fintype Γ] [Fintype Φ] [Nonempty Φ] {X : towerBound → Γ}
    (hX : MatrixLinearNs1134 X) : ∃ U : towerBound → Φ, MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 X U) := by
  obtain ⟨U, hU, hi⟩ := sum_eq_zero_of_submodule_card_lem Φ hX.1
  exact ⟨U, convex_measure_iff_lem_102.2 ⟨hX, hU, hi.symm⟩⟩

theorem zmod_eq_lem_926 {n j : ℕ} (hnj : n ≤ j) (p : ZMod (2 ^ n) × ZMod (2 ^ (j - n))) :
    (((core_arithmetic_eq_lem_224 n j p).val : ℕ) : ZMod (2 ^ n)) = p.1 := by
  rw [core_arithmetic_eq_of_zmod_lem_98 hnj, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero, ZMod.natCast_zmod_val]

theorem convex_measure_eq_of_zmod_lem_246 {n j : ℕ} (hnj : n ≤ j) (p : ZMod (2 ^ n) × ZMod (2 ^ (j - n))) :
    (core_arithmetic_eq_lem_224 n j p).val / 2 ^ n = p.2.val := by
  have hP : 0 < 2 ^ n := by positivity
  rw [core_arithmetic_eq_of_zmod_lem_98 hnj, Nat.add_mul_div_left _ _ hP, Nat.div_eq_of_lt (ZMod.val_lt p.1), zero_add]

def artinGaloisDef_50 {n j : ℕ} (hnj : n ≤ j) (θ ρ : ℝ≥0) (F : ConvexMeasureNs1988 w (ZMod (2 ^ j))) :
    ConvexMeasureNs1988 w (ZMod (2 ^ n) × ZMod (2 ^ (j - n))) :=
  PolynomialRingsNs52.convex_measure_prop_lem_130 ρ Prod.snd
    (PolynomialRingsNs52.tensorLiouvilleDef_10 _ (PolynomialRingsNs52.convex_measure_eq_lem_4216 (Equiv.ofBijective _ (inj_bij_eq_lem_4 hnj))) (ConvexMeasureNs1988.smul θ F))

theorem sqrt_prop_of_zmod_lem {sc : CoreArithmeticNs3364} {j : ℕ} (hj : sc.n ≤ j) (F : ConvexMeasureNs1988 w (ZMod (2 ^ j))) (θ : ℝ≥0) {E : ℝ}
    (htop : ∀ B : towerBound → ZMod (2 ^ j), MatrixLinearNs1134 B →
      dist (absDef_484 (fun o => ((B o).val : ZMod (2 ^ sc.n)))
          (F.Y B ⊞₂ (sc.T ^ 2).toNNReal • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => (B o).val / 2 ^ sc.n))
        (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => ((B o).val : ZMod (2 ^ sc.n))) ^ 2 ≤ E) :
    PolynomialRingsNs52.MatrixLinearExpansionNs (PolynomialRingsNs52.push (artinGaloisDef_50 hj θ (θ * (sc.T ^ 2).toNNReal) F)) (ConvexMeasureNs1988.coreArithmeticDef_2316 θ) (θ * Real.sqrt E) := by
  intro A hA
  have hex := convex_measure_prop_lem_1772 (Φ := ZMod (2 ^ (j - sc.n))) hA
  have hU : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 A hex.choose) := hex.choose_spec
  have h_step_hyp_31246 : (PolynomialRingsNs52.push (artinGaloisDef_50 hj θ (θ * (sc.T ^ 2).toNNReal) F)).Y A =
      absDef_484 A ((artinGaloisDef_50 hj θ (θ * (sc.T ^ 2).toNNReal) F).Y (mvpoly_poly_eq_lem_28 A hex.choose)) := by
    show PolynomialRingsNs52.IsConvexMeasureExistsPred14 _ A = _
    rw [PolynomialRingsNs52.IsConvexMeasureExistsPred14, dif_pos hex]
  have hB : MatrixLinearNs1134 fun o => core_arithmetic_eq_lem_224 sc.n j (A o, hex.choose o) :=
    PolynomialRingsNs52.convex_measure_eq_lem_5558 (PolynomialRingsNs52.convex_measure_eq_lem_4216 (Equiv.ofBijective _ (inj_bij_eq_lem_4 hj))) _ hU
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : (fun o => ((core_arithmetic_eq_lem_224 sc.n j (A o, hex.choose o)).val : ZMod (2 ^ sc.n))) = A :=
    funext fun o => zmod_eq_lem_926 hj (A o, hex.choose o)
  have h_step_hyp_34514 : IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o => (core_arithmetic_eq_lem_224 sc.n j (A o, hex.choose o)).val / 2 ^ sc.n) =
      IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 hex.choose := by
    have e : (fun o => (core_arithmetic_eq_lem_224 sc.n j (A o, hex.choose o)).val / 2 ^ sc.n) = fun o => (hex.choose o).val :=
      funext fun o => convex_measure_eq_of_zmod_lem_246 hj (A o, hex.choose o)
    rw [e]
    exact convex_measure_eq_lem_5488 (fun _ _ h => congrArg ZMod.val h) (fun _ _ h => ZMod.val_injective _ h)
  have h1 := htop _ hB
  rw [polynomial_rings_le_of_mvpoly_poly_lem_152, h_step_hyp_34514] at h1
  have hY : (artinGaloisDef_50 hj θ (θ * (sc.T ^ 2).toNNReal) F).Y (mvpoly_poly_eq_lem_28 A hex.choose) =
      θ • (F.Y (fun o => core_arithmetic_eq_lem_224 sc.n j (A o, hex.choose o)) ⊞₂
        (sc.T ^ 2).toNNReal • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 hex.choose) := by
    rw [convex_measure_eq_lem_5054, ← mul_smul]
    rfl
  rw [h_step_hyp_31246, hY, convex_measure_eq_lem_2294]
  show dist (θ • _) (θ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 A) ≤ _
  rw [CoreArithmeticNs3666.tensor_liouville_eq_lem_858]
  gcongr
  exact (le_abs_self _).trans (Real.abs_le_sqrt h1)

def combinatorics_graph_eq_of_finrank_lem {sc : CoreArithmeticNs3364} {κ m : ℕ} {k : Fin (m + 1) → ℕ} (hk : ∀ i, sc.n ≤ k i) (θ ρ : ℝ≥0)
    (F : ∀ i, ConvexMeasureNs1988 w (ZMod (2 ^ k i))) :
    ∀ α : MatrixLinearNs1586 κ m, ConvexMeasureNs1988 w (ZMod (2 ^ sc.n) × ZMod (2 ^ (k α.2 - sc.n))) :=
  fun α => artinGaloisDef_50 (hk α.2) θ ρ (F α.2)

theorem sqrt_card_sum_eq_lem_4 {σ : Type} [Fintype σ] (θ : ℝ≥0) (E : ℝ) :
    Real.sqrt (∑ _α : σ, ((θ : ℝ) * Real.sqrt E) ^ 2) = θ * Real.sqrt (Fintype.card σ * E) := by
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  by_cases hE : 0 ≤ E
  · rw [mul_pow, Real.sq_sqrt hE, ← mul_assoc, mul_comm (Fintype.card σ : ℝ), mul_assoc,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (NNReal.coe_nonneg θ)]
  · push_neg at hE
    have h2 : (Fintype.card σ : ℝ) * E ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hE.le
    rw [Real.sqrt_eq_zero'.2 hE.le, Real.sqrt_eq_zero'.2 h2]
    simp

end ConvexMeasureNs172

theorem convex_measure_prop_of_zmod_lem_6 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {κ m : ℕ} {k : Fin (m + 1) → ℕ} (hk : ∀ i, sc.n ≤ k i)
    {a : ℕ → ℝ → ℝ≥0} (J : ∀ i, w.ConvexMeasureNs1206 sc (2 ^ k i) a) (θ : ℝ≥0) {E : ℝ}
    (htop : ∀ i, ∀ B : towerBound → ZMod (2 ^ k i), MatrixLinearNs1134 B →
      dist (absDef_484 (fun o => ((B o).val : ZMod (2 ^ sc.n)))
          ((J i).Y B ⊞₂ (sc.T ^ 2).toNNReal • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => (B o).val / 2 ^ sc.n))
        (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => ((B o).val : ZMod (2 ^ sc.n))) ^ 2 ≤ E) :
    PolynomialRingsNs52.MatrixLinearExpansionNs
      (PolynomialRingsNs52.push (PolynomialRingsNs52.add
        (PolynomialRingsNs52.tensorLiouvilleDef_10 (coreArithmeticDef_2298 (κ := κ) hk) (PolynomialRingsNs52.convex_measure_eq_lem_4216 (coreArithmeticDef_2298 (κ := κ) hk))
          (ConvexMeasureNs1988.smul θ (ConvexMeasureNs1988.coreArithmeticDef_34 fun α : MatrixLinearNs1586 κ m => (J α.2).toArtinGaloisNs814.toConvexMeasureNs1988)))
        (PolynomialRingsNs52.convex_measure_prop_lem_130 (θ * (sc.T ^ 2).toNNReal) Prod.snd PolynomialRingsNs52.mvpoly_poly_eq_lem_20)))
      (ConvexMeasureNs1988.coreArithmeticDef_2316 θ) (θ * Real.sqrt (Fintype.card (MatrixLinearNs1586 κ m) * E)) := by
  have hN := PolynomialRingsNs52.MatrixLinearExpansionNs.coreArithmeticDef_34 (F := fun α => PolynomialRingsNs52.push (ConvexMeasureNs172.combinatorics_graph_eq_of_finrank_lem (κ := κ) hk θ (θ * (sc.T ^ 2).toNNReal)
      (fun i => (J i).toArtinGaloisNs814.toConvexMeasureNs1988) α))
    (F' := fun _ : MatrixLinearNs1586 κ m => ConvexMeasureNs1988.coreArithmeticDef_2316 (w := w) (Γ := ZMod (2 ^ sc.n)) θ)
    fun α => ConvexMeasureNs172.sqrt_prop_of_zmod_lem (hk α.2) _ θ (htop α.2)
  rw [ConvexMeasureNs172.sqrt_card_sum_eq_lem_4] at hN
  intro X hX
  obtain ⟨h_step_hyp_7040, h_step_hyp_38152⟩ := (convex_measure_iff_lem_316 (E := fun α o => X o α)).1 hX
  have hR : (ConvexMeasureNs1988.coreArithmeticDef_2316 (w := w) θ).Y X =
      (ConvexMeasureNs1988.coreArithmeticDef_34 fun _ : MatrixLinearNs1586 κ m => ConvexMeasureNs1988.coreArithmeticDef_2316 (w := w) (Γ := ZMod (2 ^ sc.n)) θ).Y X := by
    show θ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X = core_arithmetic_prop_lem_1546 Finset.univ fun α => θ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => X o α
    rw [← MatrixLinearNs370.convex_measure_eq_lem_336, AnalyticZeroFree.artin_galois_eq_lem_10080 w.A h_step_hyp_38152 fun α => (h_step_hyp_7040 α).1]
  rw [ConvexMeasureNs172.convex_measure_eq_lem_5612 (y' := PolynomialRingsNs52.tensorLiouvilleDef_10 PolynomialRingsNs52.IsConvexMeasureEqPred198 (PolynomialRingsNs52.convex_measure_eq_lem_4216 PolynomialRingsNs52.IsConvexMeasureEqPred198)
      (ConvexMeasureNs1988.coreArithmeticDef_34 (ConvexMeasureNs172.combinatorics_graph_eq_of_finrank_lem (κ := κ) hk θ (θ * (sc.T ^ 2).toNNReal) fun i => (J i).toArtinGaloisNs814.toConvexMeasureNs1988))) X ?_,
    PolynomialRingsNs52.convex_measure_eq_lem_2932 _ X hX, hR]
  · exact hN X hX
  intro U hU
  have hV : MatrixLinearNs1134 fun o => PolynomialRingsNs52.IsConvexMeasureEqPred198 (mvpoly_poly_eq_lem_28 X U o) :=
    PolynomialRingsNs52.convex_measure_eq_lem_5558 (PolynomialRingsNs52.convex_measure_eq_lem_4216 PolynomialRingsNs52.IsConvexMeasureEqPred198) _ hU
  have h_eq_hyp_734 : MatrixLinearNs1134 U := (convex_measure_iff_lem_102.1 hU).2.1
  obtain ⟨-, h_step_hyp_61630⟩ := (convex_measure_iff_lem_316 (E := fun α o => U o α)).1 h_eq_hyp_734
  have hP := ConvexMeasureNs1060.convex_measure_eq_lem_5968
    (fun α : MatrixLinearNs1586 κ m => PolynomialRingsNs52.tensorLiouvilleDef_10 _ (PolynomialRingsNs52.convex_measure_eq_lem_4216 (Equiv.ofBijective _ (inj_bij_eq_lem_4 (hk α.2))))
      (ConvexMeasureNs1988.smul θ (J α.2).toArtinGaloisNs814.toConvexMeasureNs1988))
    (fun _ => Prod.snd) (θ * (sc.T ^ 2).toNNReal) _ hV h_step_hyp_61630
  refine Eq.trans ?_ hP.symm
  change (θ • ConvexMeasureNs1988.IsConvexMeasureEqPred134 _ _) ⊞₂ ((0 : w.A.M.F) ⊞₂ (θ * (sc.T ^ 2).toNNReal) • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 _) = _
  rw [convex_measure_eq_lem_2438]
  unfold ConvexMeasureNs1988.IsConvexMeasureEqPred134
  rw [MatrixLinearNs370.convex_measure_eq_lem_336]
  rfl

end ArtinDedekindLSeries.Filter.CoreArithmeticNs2460
