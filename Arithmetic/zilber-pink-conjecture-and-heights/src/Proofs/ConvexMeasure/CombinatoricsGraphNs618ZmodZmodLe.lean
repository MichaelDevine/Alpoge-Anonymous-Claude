module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureNs1050
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618FamilyArtinGalois72
import Proofs.ConvexMeasure.CombinatoricsGraphNs618SubmoduleLe94
import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureNs250Part2
import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureEqPart42
import Proofs.ConvexMeasure.MatrixLinearNs370DiscrMeasurableEqPart2
import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureStruct130Part2
import Proofs.ConvexMeasure.ConvexMeasureNs72ConvexMeasureLePart2
import Proofs.CombinatoricsGraph.ConvexMeasureNs182CombinatoricsGraphIffPart2
import Proofs.CoreArithmetic.CoreArithmeticNs3634ConeCoreArithmeticLePart2
import Proofs.MatrixLinear.MatrixLinearNs370ConjPart3
import Proofs.ConvexMeasure.IndepFramesSurjective
import Proofs.ConvexMeasure.PlacedTensorLiouvilleMetricConvexMeasureEqPart2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart3

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W}

def IsZmodZmodLePred8 (S : WittSubspaceNs1120 D) (n : ℕ) (I₀ : Finset CombinatoricsGraphNs16) (E : Fin 2 → towerBound → ZMod (p ^ n)) (η ϱ : ℝ) : Prop :=
  ∀ a c : ℕ → ℝ → ℝ≥0, ConvexMeasureNs1910 n a → ConvexMeasureNs1910 n c → (∀ i μ, (a i μ : ℝ) ≤ ϱ) → (∀ i μ, (c i μ : ℝ) ≤ ϱ) →
    ∀ v : ℤ, ConvexMeasureNs1050 I₀ η (primeZmodDef_20 S n a (fun o => E 0 o + (v : ZMod (p ^ n)) * E 1 o) ⊞₂ primeZmodDef_20 S n c (E 1))

theorem core_arithmetic_prop_lem_992 {X : Type*} [MetricSpace X] [CoreArithmeticNs176 X] (x : X) {r : ℝ} (hr : 0 ≤ r) :
    CoreArithmeticNs176.ConvexMeasureNs650 (Metric.closedBall x r) := by
  refine ⟨Metric.isClosed_closedBall, ?_, ⟨x, Metric.mem_closedBall_self hr⟩⟩
  intro y hy z hz t ht
  rw [Metric.mem_closedBall] at hy hz ⊢
  have h := CoreArithmeticNs176.convex_measure_le_lem_3406 y z x ht
  have hy2 : dist x y ^ 2 ≤ r ^ 2 := by
    rw [dist_comm]; exact pow_le_pow_left₀ dist_nonneg hy 2
  have hz2 : dist x z ^ 2 ≤ r ^ 2 := by
    rw [dist_comm]; exact pow_le_pow_left₀ dist_nonneg hz 2
  have matrix_linear_exists_lem_1318 : 0 ≤ t := ht.1
  have core_arithmetic_eq_lem_1284 : 0 ≤ 1 - t := sub_nonneg.2 ht.2
  have hm : 0 ≤ t * (1 - t) * dist y z ^ 2 := mul_nonneg (mul_nonneg matrix_linear_exists_lem_1318 core_arithmetic_eq_lem_1284) (sq_nonneg _)
  have hsq : dist x (CoreArithmeticNs176.polynomial_rings_eq_lem_2166 y z t) ^ 2 ≤ r ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hy2 core_arithmetic_eq_lem_1284, mul_le_mul_of_nonneg_left hz2 matrix_linear_exists_lem_1318]
  rw [dist_comm]
  exact (pow_le_pow_iff_left₀ dist_nonneg hr two_ne_zero).1 hsq

theorem log_le_of_zmod_lem_4 {n : ℕ} {CoreArithmeticNs1746 : towerBound → ZMod (p ^ n)} (hD : Loc CoreArithmeticNs1746) {τ : ℝ} (hτ : τ ≤ 1 / 8)
    (hq : card_abs_prod_le_lem (fun o => CoreArithmeticNs1746 o ≠ 0) ≤ 4 * τ) :
    H CoreArithmeticNs1746 ≤ Real.binEntropy (4 * τ) + 4 * τ * (n * Real.log p) := by
  have h := log_card_ne_lem_2 hD (0 : ZMod (p ^ n))
  have polynomial_rings_eq_lem_1442 : 0 ≤ card_abs_prod_le_lem (fun o => CoreArithmeticNs1746 o ≠ 0) := ConvexMeasureNs72.convex_measure_le_lem_3616 _
  have hcard : Real.log (Fintype.card (ZMod (p ^ n)) : ℝ) = n * Real.log p := by
    rw [ZMod.card, Nat.cast_pow, Real.log_pow]
  have hmono : Real.binEntropy (card_abs_prod_le_lem fun o => CoreArithmeticNs1746 o ≠ 0) ≤ Real.binEntropy (4 * τ) :=
    Real.binEntropy_strictMonoOn.monotoneOn ⟨polynomial_rings_eq_lem_1442, by norm_num; linarith⟩ ⟨by linarith, by norm_num; linarith⟩ hq
  have diff_on_diff_exists_lem_8 : 0 ≤ (n : ℝ) * Real.log p :=
    mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast (Fact.out : p.Prime).one_lt.le))
  rw [hcard] at h
  nlinarith [mul_le_mul_of_nonneg_right hq diff_on_diff_exists_lem_8]

theorem log_sqrt_prop_of_zmod_lem (S : WittSubspaceNs1120 D) {n : ℕ} {I₀ : Finset CombinatoricsGraphNs16} {V : Fin 2 → towerBound → ℤ}
    (hV : ∀ i, DependsOn (V i) (I₀ : Set CombinatoricsGraphNs16)) {E : Fin 2 → towerBound → ZMod (p ^ n)} {τ : ℝ} (hE : CombinatoricsGraphNs150 τ E V)
    (hτ : τ ≤ 1 / 8) {ϱ : ℝ} (h_lt_hyp_82 : 0 ≤ ϱ) :
    IsZmodZmodLePred8 S n I₀ E (8 * ϱ * Real.sqrt (Real.binEntropy (4 * τ) + 4 * τ * (n * Real.log p))) ϱ := by
  unfold IsZmodZmodLePred8
  intro a c ha hc hab hcb v
  have h_step_hyp_2324 : (fun o α => E α o) = fun o α => ![E 0, E 1] α o := by
    funext o α; fin_cases α <;> rfl
  have hP : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (E 0) (E 1)) := prime_integral_eq_lem.1 (h_step_hyp_2324 ▸ hE.1)
  set L : towerBound → ZMod (p ^ n) := fun o => E 0 o + (v : ZMod (p ^ n)) * E 1 o with h_log_abs_hyp_20
  have hL : MatrixLinearNs1134 L := (hP.matrix_linear_eq_lem_2346 fun y => (v : ZMod (p ^ n)) * y).computable_eq_lem_10
  have val_fld_2826 : MatrixLinearNs1134 (E 1) := hP.snd
  set B := Real.binEntropy (4 * τ) + 4 * τ * (n * Real.log p)
  have h_le_hyp_3258 : ((ϱ.toNNReal : ℝ≥0) : ℝ) = ϱ := Real.coe_toNNReal _ h_lt_hyp_82
  have h_le_hyp_8702 : 0 ≤ τ := le_trans (ConvexMeasureNs72.convex_measure_le_lem_3616 _) (hE.2 0)
  have h_mem_hyp_1382 : ∀ α, Loc (E α) := fun α => Loc.comp hE.1.1 (fun e : Fin 2 → ZMod (p ^ n) => e α)
  have matrix_linear_mem_of_ideal_lem_42 : ∀ g : convexMeasureDef_312, convex_measure_eq_lem_1760 g (IsPrimeLePred116 I₀) = IsPrimeLePred116 I₀ → ∀ α,
      card_abs_prod_le_lem (fun o => E α o ≠ convex_measure_eq_lem_1760 g (E α) o) ≤ 2 * τ := by
    intro g hg α
    have h_step_hyp_8528 : convex_measure_eq_lem_1760 g (V α) = V α := ConvexMeasureNs182.combinatorics_graph_eq_lem_6082 (ConvexMeasureNs182.combinatorics_graph_eq_lem_6060 (hV α)) hg
    have hV' : ∀ o, V α (g.1.symm o) = V α o := fun o => congrFun h_step_hyp_8528 o
    have hloc : Loc (fun o => E α o ≠ matrixLinearDef_666 (p ^ n) (V α) o) :=
      ConvexMeasureNs72.convex_measure_eq_lem_6678 (h_mem_hyp_1382 α) ⟨I₀, hV α⟩ (fun x y => x ≠ (y : ZMod (p ^ n)))
    have hC : card_abs_prod_le_lem (fun o => convex_measure_eq_lem_1760 g (E α) o ≠ matrixLinearDef_666 (p ^ n) (V α) o) =
        card_abs_prod_le_lem (fun o => E α o ≠ matrixLinearDef_666 (p ^ n) (V α) o) := by
      rw [← convex_measure_eq_lem_3330 g hloc]
      congr 1
      funext o
      simp only [convex_measure_eq_lem_1760, Function.comp_apply, matrixLinearDef_666, hV']
    calc card_abs_prod_le_lem (fun o => E α o ≠ convex_measure_eq_lem_1760 g (E α) o)
        ≤ card_abs_prod_le_lem (fun o => E α o ≠ matrixLinearDef_666 (p ^ n) (V α) o) + card_abs_prod_le_lem (fun o => convex_measure_eq_lem_1760 g (E α) o ≠ matrixLinearDef_666 (p ^ n) (V α) o) :=
          ConvexMeasureNs72.convex_measure_le_lem_1206 fun o h1 h2 h3 => h3 ((not_not.1 h1).trans (not_not.1 h2).symm)
      _ ≤ 2 * τ := by rw [hC]; linarith [hE.2 α]
  have absDef_164 : ∀ {b : ℕ → ℝ → ℝ≥0}, ConvexMeasureNs1910 n b → (∀ i μ, (b i μ : ℝ) ≤ ϱ) →
      ∀ {F F' : towerBound → ZMod (p ^ n)}, MatrixLinearNs1134 F → MatrixLinearNs1134 F' → card_abs_prod_le_lem (fun o => F o - F' o ≠ 0) ≤ 4 * τ →
      dist (primeZmodDef_20 S n b F) (primeZmodDef_20 S n b F') ≤ 4 * ϱ * √B := by
    intro b hb h_le_hyp_8832 F F' hF hF' hq
    have hle : Le (primeZmodDef_20 S n b) fun E => ϱ.toNNReal • IsMvpolyPolyIdealEqZeroPred12 W E :=
      Cone.convex_measure_eq_lem_1924 S hb fun μ _ => by
        rw [← NNReal.coe_le_coe, h_le_hyp_3258]; exact h_le_hyp_8832 0 μ
    have h := TensorLiouvilleNs16 (Cone.convex_measure_eq_lem_180 S hb).eqv (val_iff_lem.1 hle) hF hF'
    have hloc : Loc (fun o => F o - F' o) := ConvexMeasureNs72.convex_measure_eq_lem_6678 hF.1 hF'.1 (fun x y => x - y)
    have hH : √(H fun o => F o - F' o) ≤ √B := Real.sqrt_le_sqrt (log_le_of_zmod_lem_4 hloc hτ hq)
    rw [h_le_hyp_3258] at h
    have := mul_le_mul_of_nonneg_left hH (by linarith : (0 : ℝ) ≤ 4 * ϱ)
    linarith
  have h_eq_hyp_322 : ∀ g : convexMeasureDef_312, convex_measure_eq_lem_1760 g (IsPrimeLePred116 I₀) = IsPrimeLePred116 I₀ →
      dist (primeZmodDef_20 S n a L ⊞₂ primeZmodDef_20 S n c (E 1)) (g • (primeZmodDef_20 S n a L ⊞₂ primeZmodDef_20 S n c (E 1))) ≤
        8 * ϱ * √B := by
    intro g hg
    have h0 := matrix_linear_mem_of_ideal_lem_42 g hg 0
    have h1 := matrix_linear_mem_of_ideal_lem_42 g hg 1
    rw [convex_measure_eq_lem_3814, (Cone.convex_measure_eq_lem_180 S ha).eqv g L hL, (Cone.convex_measure_eq_lem_180 S hc).eqv g (E 1) val_fld_2826]
    have h_ne_zero_hyp_30 : card_abs_prod_le_lem (fun o => L o - convex_measure_eq_lem_1760 g L o ≠ 0) ≤ 4 * τ := by
      calc card_abs_prod_le_lem (fun o => L o - convex_measure_eq_lem_1760 g L o ≠ 0)
          ≤ card_abs_prod_le_lem (fun o => E 0 o ≠ convex_measure_eq_lem_1760 g (E 0) o) + card_abs_prod_le_lem (fun o => E 1 o ≠ convex_measure_eq_lem_1760 g (E 1) o) :=
            ConvexMeasureNs72.convex_measure_le_lem_1206 fun o h_deriv_hyp_28 h_eq_hyp_8490 h => h (by
              have e0 := not_not.1 h_deriv_hyp_28
              have e1 := not_not.1 h_eq_hyp_8490
              simp only [h_log_abs_hyp_20, convex_measure_eq_lem_1760, Function.comp_apply] at e0 e1 ⊢
              rw [← e0, ← e1, sub_self])
        _ ≤ 4 * τ := by linarith
    have polynomial_rings_eq_lem_774 : card_abs_prod_le_lem (fun o => E 1 o - convex_measure_eq_lem_1760 g (E 1) o ≠ 0) ≤ 4 * τ := by
      have e : card_abs_prod_le_lem (fun o => E 1 o - convex_measure_eq_lem_1760 g (E 1) o ≠ 0) = card_abs_prod_le_lem (fun o => E 1 o ≠ convex_measure_eq_lem_1760 g (E 1) o) := by
        congr 1; funext o; simp only [ne_eq, sub_eq_zero]
      rw [e]; linarith
    calc dist (primeZmodDef_20 S n a L ⊞₂ primeZmodDef_20 S n c (E 1))
          (primeZmodDef_20 S n a (convex_measure_eq_lem_1760 g L) ⊞₂ primeZmodDef_20 S n c (convex_measure_eq_lem_1760 g (E 1)))
        ≤ dist (primeZmodDef_20 S n a L) (primeZmodDef_20 S n a (convex_measure_eq_lem_1760 g L)) +
            dist (primeZmodDef_20 S n c (E 1)) (primeZmodDef_20 S n c (convex_measure_eq_lem_1760 g (E 1))) := convex_measure_eq_lem_7224 _ _ _ _
      _ ≤ 4 * ϱ * √B + 4 * ϱ * √B :=
          add_le_add (absDef_164 ha hab hL (hL.convex_measure_eq_lem_1760 g) h_ne_zero_hyp_30) (absDef_164 hc hcb val_fld_2826 (val_fld_2826.convex_measure_eq_lem_1760 g) polynomial_rings_eq_lem_774)
      _ = 8 * ϱ * √B := by ring
  have h_lt_hyp_1032 : 0 ≤ 8 * ϱ * √B := mul_nonneg (by linarith) (Real.sqrt_nonneg _)
  obtain ⟨J, matrix_eq_zero_lem_168⟩ := hE.1.1
  have hJ' : DependsOn (fun o α => E α o) ((I₀ ∪ J : Finset CombinatoricsGraphNs16) : Set CombinatoricsGraphNs16) :=
    matrix_eq_zero_lem_168.mono (Finset.coe_subset.2 Finset.subset_union_right)
  have h_finrank_le_hyp_120 : DependsOn L ((I₀ ∪ J : Finset CombinatoricsGraphNs16) : Set CombinatoricsGraphNs16) := fun x y hxy => by
    have h := congrArg (fun e : Fin 2 → ZMod (p ^ n) => e 0 + (v : ZMod (p ^ n)) * e 1) (hJ' hxy)
    simpa [h_log_abs_hyp_20] using h
  have h_step_hyp_57166 : DependsOn (E 1) ((I₀ ∪ J : Finset CombinatoricsGraphNs16) : Set CombinatoricsGraphNs16) := fun x y hxy =>
    congrFun (hJ' hxy) 1
  have h_step_hyp_60940 : DependsOn (IsPrimeLePred116 I₀) ((I₀ ∪ J : Finset CombinatoricsGraphNs16) : Set CombinatoricsGraphNs16) :=
    (ConvexMeasureNs182.convex_measure_eq_lem_6710 I₀).mono (Finset.coe_subset.2 Finset.subset_union_left)
  have h_step_hyp_23722 : ConvexMeasureConeNs26 (I₀ ∪ J) (primeZmodDef_20 S n a L ⊞₂ primeZmodDef_20 S n c (E 1)) :=
    (closed_disjoint_abs_exists_lem (X := W.M.F) (I₀ ∪ J)).1.box _ (((Cone.convex_measure_eq_lem_180 S ha).eqv.polynomial_rings_exists_lem hL).convex_measure_prop_lem_1182 h_finrank_le_hyp_120) _
      (((Cone.convex_measure_eq_lem_180 S hc).eqv.polynomial_rings_exists_lem val_fld_2826).convex_measure_prop_lem_1182 h_step_hyp_57166)
  have hmem := CoreArithmeticNs3634.core_arithmetic_mem_of_disjoint_lem (I₀ := ∅) (Finset.disjoint_empty_right _) h_step_hyp_60940 h_step_hyp_23722
    (core_arithmetic_prop_lem_992 _ h_lt_hyp_1032) (fun g _ hg _ _ => by
      rw [Metric.mem_closedBall, dist_comm]; exact h_eq_hyp_322 g hg)
  rw [Metric.mem_closedBall] at hmem
  show dist _ _ ≤ _
  rw [dist_comm]
  exact hmem

end AnalyticZeroFree
