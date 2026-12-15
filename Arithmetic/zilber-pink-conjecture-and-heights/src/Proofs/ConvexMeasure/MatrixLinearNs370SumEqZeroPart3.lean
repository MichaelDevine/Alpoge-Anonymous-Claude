module

public import Proofs.MatrixLinear.MatrixLinearNs370ConvexMeasureEqPart5
public import Proofs.MatrixLinear.MatrixLinearNs370PrimeZmodLePart3
import Proofs.MatrixLinear.WittSubspaceNs122MatrixLinearEq

namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
export _root_.PlacedTensorLiouville.MatrixLinearNs370 (convexMeasureDef_746 convex_measure_eq_lem_4244 sum_le_lem_424)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
open _root_.PlacedTensorLiouville _root_.PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666 CoreArithmeticNs176
variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} {j : ℕ}
variable [W.IsDense] {D : ConvexMeasureNs90 W} {η l : ℝ} {G : ConvexMeasureNs1340 W j}

namespace MatrixLinearNs580
omit [W.IsDense] in
theorem sum_eq_zero_lem_144 {M : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)} (C : Finset (OnePoint (ZMod p)))
    (z : OnePoint (ZMod p) → M.F) (s) (u : M.F) : ∑ v ∈ C, tensorLiouvilleDef_126 (z v) u ≤ tensorLiouvilleDef_126 (zmodDef_6 p C z s) u := by
  simpa only [zmodDef_6, Finset.sum_map, Function.leftInverse_invFun (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p).injective _] using
    sum_le_lem_424 p (C.map (linear_recurrence_le_lem p)) (fun v => z (Function.invFun (linear_recurrence_le_lem p) v)) (linear_recurrence_le_lem p s) u
omit [W.IsDense] in
theorem abs_ne_zero_of_zmod_lem (v : OnePoint (ZMod p)) :
    absZmodDef_44 p (Finsupp.single 0 1) (Finsupp.single 1 1) v ≠ 0 := by
  intro e
  cases v with
  | infty => simpa [absZmodDef_44] using DFunLike.congr_fun e 1
  | coe s => simpa [absZmodDef_44] using DFunLike.congr_fun e 0
omit [W.IsDense] in
theorem convex_measure_eq_lem_4440 {M : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)} (B : ConvexMeasureNs198 p M) (c : ℝ≥0) :
    B.convexMeasureDef_736 c = norm_integral_eq_of_measurable_lem (zmodDef_6 p Finset.univ
      (fun v => B.F (c • 1) (absZmodDef_44 p (Finsupp.single 0 1) (Finsupp.single 1 1) v))
      OnePoint.infty) ^ 2 := by
  rw [ConvexMeasureNs198.convexMeasureDef_736, ConvexMeasureNs524.convex_measure_eq_lem_7684 _ fun v _ =>
    (B.convex_measure_eq_lem_2454 (show ConvexMeasureNs1140 p 1 from ConvexMeasureNs1140.const 1) c (abs_ne_zero_of_zmod_lem v)).symm]
omit [W.IsDense] in
theorem matrix_linear_eq_lem_14012 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (artinGaloisDef_1418 (convexMeasureDef_40 0 : IsSubmoduleIffPred42 p j)) (artinGaloisDef_1418 (convexMeasureDef_40 1 : IsSubmoduleIffPred42 p j))) :=
  CombinatoricsGraphNs104.convex_measure_eq_lem_4042 (matrix_linear_eq_lem_5946 (1 : MatrixLinearNs806 p j) Fin.valEmbedding)
    (piFinTwoEquiv fun _ => ZMod (p ^ (j + 1)))
theorem convex_measure_eq_lem_3852 (c : ℝ≥0) {γ : ℝ → ℝ≥0} (hγ : ConvexMeasureNs1140 p γ) {L : towerBound → ZMod (p ^ (j + 1))}
    (hL : MatrixLinearNs1134 L) :
    matrix_linear_le_lem_12 D η l j c (c • γ) L = c • matrix_linear_le_lem_12 D η l j 1 γ L := by
  have hp := convex_measure_eq_lem_7244 (η := η) (l := l) (j := j) (ϱ := 1) hγ
  rw [matrix_linear_le_lem_12, matrix_linear_le_lem_12, ← (sum_integral_mem_of_zmod_lem_6 hp hp c hL).2.1]
  congr 1
  funext i μ
  simp only [IsConvexMeasureEqZeroPred18, Pi.add_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
  split_ifs <;> simp [mul_add, mul_assoc]
def zmodDef_82 (G : ConvexMeasureNs1340 W j) (c : ℝ≥0) : OnePoint (ZMod p) → W.M.F :=
  convexMeasureDef_462 (fun L => c • convexMeasureDef_394 G L) (fun L => c • G.up (j + 1) L) (artinGaloisDef_1418 (convexMeasureDef_40 0)) (artinGaloisDef_1418 (convexMeasureDef_40 1))

omit [W.IsDense] in
theorem convex_measure_eq_of_zmod_lem_388 (c : ℝ≥0) (v : OnePoint (ZMod p)) :
    zmodDef_82 G c v = c • convexMeasureDef_394 G (artinGaloisDef_1418 (primeAbsDef j v)) ⊞₂ c • G.up (j + 1) (artinGaloisDef_1418 (primeAbsDef_2 j v)) := by
  rw [prime_abs_zmod_eq_lem, zmod_lt_lem_42]
  rfl
variable (h : ConvexMeasureNs1122 p η l) (hG : CoreArithmeticNs3170 D η l j G)
include h hG

theorem combinatorics_graph_eventually_of_inj_lem_2 (c : ℝ≥0) : norm_integral_eq_of_measurable_lem (zmodDef_6 p Finset.univ (zmodDef_82 G c) OnePoint.infty) ^ 2 ≤
    2 * ((Finset.univ : Finset (OnePoint (ZMod p))).card * c) ^ 2 * (j * absDef_16 η) +
      (D.B convexMeasureDef_470).convexMeasureDef_736 c := by
  have one : ConvexMeasureNs1140 p (1 : ℝ → ℝ≥0) := ConvexMeasureNs1140.const 1
  have deriv_norm_integral_le_lem : ∀ {Ξ x y : W.M.F}, MatrixLinearExpansionNs Ξ x y → MatrixLinearExpansionNs Ξ (c • x) (c • y) := fun e => by
    rw [MatrixLinearExpansionNs, convex_measure_eq_lem_4244, show convexMeasureDef_746 _ _ _ = 0 from e, mul_zero]
  refine (card_integral_le_of_zmod_lem h (one.smul c)
    (fun g E hE => by beta_reduce; rw [smul_comm, (hG.convex_measure_eq_lem_4822 h).eqv g E hE])
    (fun g E hE => by beta_reduce; rw [smul_comm, (convex_measure_le_lem_3974 h hG).eqv g E hE])
    (fun L hL => by rw [convex_measure_eq_lem_3852 c one hL]; exact deriv_norm_integral_le_lem (hG.convex_measure_prop_lem_672 h hL).1) (fun L hL => by
      have e := convex_measure_eq_lem_3852 (D := D) (η := η) (l := l) c (show ConvexMeasureNs1140 p 0 from ConvexMeasureNs1140.const 0) hL
      rw [_root_.smul_zero] at e
      exact e ▸ deriv_norm_integral_le_lem (hG.convex_measure_prop_lem_672 h hL).2) matrix_linear_eq_lem_14012 _ _).1.trans (add_le_add le_rfl (le_of_eq ?_))
  rw [convex_measure_eq_lem_4440,
    (integrable_lin_indep_eq_zero_of_zmod_lem _).choose_spec.2.2 _ (D.B convexMeasureDef_470) _ _ (lin_indep_zmod_prop_lem_8 zero_ne_one) _ (one.smul c),
    D.matrix_linear_eq_lem_6890, D.convex_measure_eq_lem_2316 (le_trans (by norm_num) h.val_fld_5902)]
theorem convex_measure_prop_lem_168 (g : MatrixLinearNs806 p j) (i : ℕ) (c : ℝ≥0) :
    MatrixLinearNs606 G g (Finsupp.single i c) (c • convexMeasureDef_394 G (artinGaloisDef_1418 (matrix_linear_exists_lem g i))) ∧
    MatrixLinearNs606 G g (Finsupp.single i c) (c • G.up (j + 1) (artinGaloisDef_1418 (matrix_linear_exists_lem g i))) := by
  rw [← (by simp : (c : ℝ) • Finsupp.single i (1 : ℝ) = Finsupp.single i (c : ℝ))]
  constructor <;> refine MatrixLinearNs606.smul h hG ?_ c
  · simpa using matrix_linear_prop_lem_2054 h hG g i (hG.convex_measure_eq_lem_4822 h).eqv (ϱ := 1) (by simpa using hG.zmod_eq_lem_384 h)
      (by simpa using fun _ hL => (hG.convex_measure_prop_lem_636 h hL).1)
  · simpa using matrix_linear_prop_lem_2054 h hG g i (convex_measure_le_lem_3974 h hG).eqv (ϱ := 1)
      (by simpa using (hG.zmod_lt_lem_36 h j.le_succ).2.2.1)
      (by simpa [convex_measure_eq_zero_lem_266] using fun L (hL : MatrixLinearNs1134 L) =>
        hG.finrank_abs_zmod_eq_lem h (hL.comp (inj_zmod_eq_lem_18 j.le_succ)))
theorem convex_measure_prop_of_zmod_lem_292 (c : ℝ≥0) (v : OnePoint (ZMod p)) :
    MatrixLinearNs606 G 1 (Finsupp.single 0 (c : ℝ) + Finsupp.single 1 (c : ℝ)) (zmodDef_82 G c v) := by
  obtain ⟨g, h0, h1, hs⟩ := submodule_zmod_eq_lem_14 (j := j) v
  have hu := (convex_measure_prop_lem_168 h hG g 0 c).1.box h hG (convex_measure_prop_lem_168 h hG g 1 c).2
  rw [h0, h1, ← convex_measure_eq_of_zmod_lem_388] at hu
  refine hu.congr h hG (matrix_linear_eq_of_submodule_zmod_lem_4 h hG g 1 {0, 1} {0, 1} hs c _ _ ?_ ?_) <;>
    intro i <;> rcases i with _ | _ | i <;> simp [Finsupp.single_apply] <;> omega
end MatrixLinearNs580

namespace ConvexMeasureNs1798
variable (O : ConvexMeasureNs1798 D η l G) (h : ConvexMeasureNs1122 p η l) (hG : CoreArithmeticNs3170 D η l j G)
open MatrixLinearNs580
include h hG

omit h hG [W.IsDense] in
def zmodZmodDef_186 (c : ℝ≥0) (v : OnePoint (ZMod p)) : O.T.N.F := c • (O.G' (primeAbsDef_2 j v) ⊞₂ O.G' (primeAbsDef j v))

private theorem convex_measure_eq_of_zmod_lem_290 (c : ℝ≥0) (v : OnePoint (ZMod p)) : O.zmodZmodDef_186 c v = c • O.matrixLinearDef_1292 (convexMeasureDef_100 G 2) := by
  obtain ⟨g, h0, h1, hs⟩ := submodule_zmod_eq_lem_14 (j := j) v
  rw [zmodZmodDef_186, ← h0, ← h1, convex_measure_eq_lem_5054, ← O.T.convex_measure_mem_lem_444, ← O.T.convex_measure_mem_lem_444, ← (matrix_linear_eq_lem_7658 h hG O.T
      (subset_closure ⟨_, (convex_measure_prop_lem_168 h hG g 1 c).2⟩)
      (subset_closure ⟨_, (convex_measure_prop_lem_168 h hG g 0 c).2⟩)).2.1,
    ← convex_measure_eq_lem_5054, O.T.convex_measure_mem_lem_444, convex_measure_eq_lem_5090, convexMeasureDef_100, (by decide : Finset.range 2 = {0, 1}),
    matrix_linear_eq_of_submodule_zmod_lem h hG 1 g _ _ hs.symm, convexMeasureDef_164,
    matrix_linear_eq_lem_2400 g (i := 0) (by simp) fun l => matrix_linear_prop_lem_2292 h hG (matrix_linear_ne_zero_lem_426 g l),
    Finset.erase_insert (by simp), MatrixLinearNs2036.convex_measure_mem_lem_64]

theorem convex_measure_eq_of_zmod_lem_450 (c : ℝ≥0) (v : OnePoint (ZMod p)) : O.Z.ConvexMeasureNs1268 (O.zmodZmodDef_186 c v) ∧ O.matrixLinearDef_1292 (zmodDef_82 G c v) =
    O.Z.F (c • 1) (absZmodDef_44 p (Finsupp.single 0 1) (Finsupp.single 1 1) v) ⊞₂ O.zmodZmodDef_186 c v := by
  obtain ⟨g, h0, h1, -⟩ := submodule_zmod_eq_lem_14 (j := j) v
  have k := fun i => O.matrix_linear_eq_lem_3346 h hG (matrix_linear_ne_zero_lem_426 g i)
  have one : ConvexMeasureNs1140 p (1 : ℝ → ℝ≥0) := ConvexMeasureNs1140.const 1
  obtain ⟨φ, hφ, h_diff_hyp_44⟩ := sum_exists_lem_64 (matrix_linear_ne_zero_lem_426 g 0)
  have cone := O.Z.abs_ne_zero_lem_122.cone
  rw [zmodZmodDef_186, convex_measure_eq_of_zmod_lem_388, ← matrix_linear_eq_of_zmod_lem_36 (j := j), ← h0, ← h1]
  refine ⟨cone.smul c _ (cone.box _ (k 1) _ (k 0)), ?_⟩
  simp only [(matrix_linear_eq_lem_7658 h hG O.T (subset_closure ⟨_, (convex_measure_prop_lem_168 h hG g 0 c).1⟩)
    (subset_closure ⟨_, (convex_measure_prop_lem_168 h hG g 1 c).2⟩)).2.1, O.T.convex_measure_mem_lem_444, O.submodule_zmod_eventually_lem_2 h hG (matrix_linear_ne_zero_lem_426 g 0),
    O.Z.convex_measure_eq_lem_2454 one c (matrix_linear_ne_zero_lem_426 g 0)]
  rw [← convex_measure_eq_lem_5054, ← convex_measure_eq_lem_5054]
  exact congrArg _ ((convex_measure_eq_lem_5090 _ _).trans (((O.Z.matrix_linear_eq_lem_3368 one hφ h_diff_hyp_44).convex_measure_eq_lem_1594 (k 1 _ φ hφ h_diff_hyp_44)
    (k 0 _ φ hφ h_diff_hyp_44)).symm.trans (convex_measure_eq_lem_5090 _ _)))
theorem card_le_of_zmod_lem (c : ℝ≥0) (C : Finset (OnePoint (ZMod p))) (s) :
    2 * (C.card * c) ^ 2 * (j * absDef_16 η) ≤ norm_integral_eq_of_measurable_lem (zmodDef_6 p C (O.zmodZmodDef_186 c) s) ^ 2 := by
  have hP : j * absDef_16 η = norm_integral_eq_of_measurable_lem (O.matrixLinearDef_1292 (convexMeasureDef_100 G 2)) ^ 2 / 2 := by
    rw [O.convex_measure_eq_lem_6682, ← convex_measure_eq_zero_lem_266, submodule_zmod_le_lem_4 h hG]
    norm_num
  have lo := sum_eq_zero_lem_144 C (O.zmodZmodDef_186 c) s (O.matrixLinearDef_1292 (convexMeasureDef_100 G 2))
  simp only [O.convex_measure_eq_of_zmod_lem_290 h hG, convex_measure_eq_lem_1146, convex_measure_eq_zero_lem_266, Finset.sum_const, nsmul_eq_mul] at lo
  rw [hP]
  nlinarith [mul_nonneg (mul_nonneg (Nat.cast_nonneg C.card) c.coe_nonneg)
    (sub_nonneg.2 (lo.trans ((le_abs_self _).trans (abs_le_lem_606 _ _)))),
    sq_nonneg (norm_integral_eq_of_measurable_lem (zmodDef_6 p C (O.zmodZmodDef_186 c) s) - C.card * c * norm_integral_eq_of_measurable_lem (O.matrixLinearDef_1292 (convexMeasureDef_100 G 2)))]
theorem convex_measure_le_lem_786 (c : ℝ≥0) : O.Z.convexMeasureDef_736 c ≤ (D.B convexMeasureDef_470).convexMeasureDef_736 c := by
  have one : ConvexMeasureNs1140 p (1 : ℝ → ℝ≥0) := ConvexMeasureNs1140.const 1
  have sp := O.Z.convex_measure_eq_of_zmod_lem_48 (lin_indep_zmod_prop_lem_8 zero_ne_one) (one.smul c) Finset.univ
    (O.zmodZmodDef_186 c) (fun v _ => (O.convex_measure_eq_of_zmod_lem_450 h hG c v).1) OnePoint.infty
  have up := combinatorics_graph_eventually_of_inj_lem_2 h hG c
  have e := card_eq_of_zmod_lem_22 h hG O.T Finset.univ (fun v _ => convex_measure_prop_of_zmod_lem_292 h hG c v) OnePoint.infty
  rw [← O.convex_measure_eq_lem_6682] at up
  rw [show O.matrixLinearDef_1292 (zmodDef_6 p Finset.univ (zmodDef_82 G c) OnePoint.infty) = _ from e,
    ConvexMeasureNs524.convex_measure_eq_lem_7684 _ (fun v _ => (O.convex_measure_eq_of_zmod_lem_450 h hG c v).2), sp.1, convex_measure_le_lem_3988, sp.2] at up
  rw [convex_measure_eq_lem_4440]
  linarith [O.card_le_of_zmod_lem h hG c Finset.univ OnePoint.infty]
theorem schemes_curves_eq_lem_2 : O.Z.m = zmodDef_38 p := by
  rw [← D.convex_measure_eq_lem_2316 (le_trans (by norm_num) h.val_fld_5902), ← D.matrix_linear_eq_lem_6890 convexMeasureDef_470]
  refine O.Z.convex_measure_eq_lem_5012 (D.B convexMeasureDef_470) ?_ (O.convex_measure_le_lem_786 h hG)
  have log_sum_prod_exists_lem : (D.B convexMeasureDef_470).m.real Set.univ = Real.log p := by
    rw [D.matrix_linear_eq_lem_6890]
    exact D.log_eq_zero_lem_28.2.2
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1
    ((O.log_ne_zero_lem h hG).trans log_sum_prod_exists_lem.symm)
end ConvexMeasureNs1798

end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
