module

public import Proofs.MatrixLinear.MatrixLinearNs370ConvexMeasureEq
public import Proofs.MatrixLinear.MatrixLinearNs370PrimeZmodLe
import Proofs.MatrixLinear.MatrixLinearNs370MatrixLinearEqPart3

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666 CoreArithmeticNs176
variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} {j : ℕ}
variable [W.IsDense] {D : ConvexMeasureNs90 W} {η l : ℝ} {G : ConvexMeasureNs1340 W j}

namespace MatrixLinearNs580
omit [W.IsDense] in
theorem sum_eq_zero_lem_144 {M : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)} (C : Finset (OnePoint (ZMod p))) (z : OnePoint (ZMod p) → M.F) (s) (u : M.F) :
    ∑ v ∈ C, tensorLiouvilleDef_126 (z v) u ≤ tensorLiouvilleDef_126 (zmodDef_6 p C z s) u := by
  refine le_trans (le_of_eq ?_) (sum_le_lem_424 p _ _ _ u)
  rw [Finset.sum_map]
  exact Finset.sum_congr rfl fun v _ => by rw [Function.leftInverse_invFun (linear_recurrence_le_lem p).injective v]

omit [W.IsDense] in
theorem abs_ne_zero_of_zmod_lem (v : OnePoint (ZMod p)) : absZmodDef_44 p (Finsupp.single 0 1) (Finsupp.single 1 1) v ≠ 0 := by
  obtain ⟨g, hg, -⟩ := submodule_zmod_eq_lem_14 (j := 0) v
  rw [← matrix_linear_eq_of_zmod_lem_36 (j := 0), ← hg]
  exact matrix_linear_ne_zero_lem_426 g 0

omit [W.IsDense] in
theorem convex_measure_eq_lem_4440 {M : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)} (B : ConvexMeasureNs198 p M) (c : ℝ≥0) : B.convexMeasureDef_736 c = norm_integral_eq_of_measurable_lem (zmodDef_6 p Finset.univ
    (fun v => B.F (c • 1) (absZmodDef_44 p (Finsupp.single 0 1) (Finsupp.single 1 1) v)) OnePoint.infty) ^ 2 := by
  have one : ConvexMeasureNs1140 p 1 := ConvexMeasureNs1140.const 1
  simp only [B.convex_measure_eq_lem_2454 one c (abs_ne_zero_of_zmod_lem _), ConvexMeasureNs198.convexMeasureDef_736]

omit [W.IsDense] in
theorem matrix_linear_eq_lem_14012 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (artinGaloisDef_1418 (convexMeasureDef_40 0 : IsSubmoduleIffPred42 p j)) (artinGaloisDef_1418 (convexMeasureDef_40 1 : IsSubmoduleIffPred42 p j))) :=
  (matrix_linear_eq_lem_5946 (1 : MatrixLinearNs806 p j) (Fin.valEmbedding (n := 2))).comp (convex_measure_eq_lem_4216 (piFinTwoEquiv fun _ => _))

theorem convex_measure_eq_lem_3852 (c : ℝ≥0) {γ : ℝ → ℝ≥0} (hγ : ConvexMeasureNs1140 p γ) {L : towerBound → ZMod (p ^ (j + 1))} (hL : MatrixLinearNs1134 L) :
    matrix_linear_le_lem_12 D η l j c (c • γ) L = c • matrix_linear_le_lem_12 D η l j 1 γ L := by
  have e : IsConvexMeasureEqZeroPred18 η l j c (c • γ) = c • IsConvexMeasureEqZeroPred18 η l j 1 γ := by
    funext i μ
    simp only [IsConvexMeasureEqZeroPred18, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    split_ifs <;> simp [mul_add, mul_assoc]
  rw [matrix_linear_le_lem_12, e]
  have convex_measure_ne_zero_lem_166 := convex_measure_eq_lem_7244 (η := η) (l := l) (j := j) (ϱ := 1) hγ
  exact (sum_integral_mem_of_zmod_lem_6 convex_measure_ne_zero_lem_166 convex_measure_ne_zero_lem_166 c hL).2.1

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
    2 * ((Finset.univ : Finset (OnePoint (ZMod p))).card * c) ^ 2 * (j * absDef_16 η) + (D.B convexMeasureDef_470).convexMeasureDef_736 c := by
  have one : ConvexMeasureNs1140 p 1 := ConvexMeasureNs1140.const 1
  have eqv : ∀ {x : ConvexMeasureNs1340 W (j + 1)}, Eqv x → Eqv fun L => c • x L := fun hx g L hL => by
    rw [smul_comm, hx g L hL]
  have sum_ne_zero_of_abs_lem : ∀ {Ξ x y : W.M.F}, MatrixLinearExpansionNs Ξ x y → MatrixLinearExpansionNs Ξ (c • x) (c • y) := fun hn => by
    rw [MatrixLinearExpansionNs, convex_measure_eq_lem_4244, hn, mul_zero]
  have zero : ∀ L, MatrixLinearNs1134 L → matrix_linear_le_lem_12 D η l j c 0 L = c • matrix_linear_le_lem_12 D η l j 1 0 L := fun L hL => by
    rw [← convex_measure_eq_lem_3852 (γ := 0) c (ConvexMeasureNs1140.const 0) hL, _root_.smul_zero]
  have := (card_integral_le_of_zmod_lem (D := D) h (one.smul c) (eqv (hG.convex_measure_eq_lem_4822 h).eqv) (eqv (convex_measure_le_lem_3974 h hG).eqv)
    (fun L hL => convex_measure_eq_lem_3852 (D := D) c one hL ▸ sum_ne_zero_of_abs_lem (hG.convex_measure_prop_lem_672 h hL).1)
    (fun L hL => zero L hL ▸ sum_ne_zero_of_abs_lem (hG.convex_measure_prop_lem_672 h hL).2)
    matrix_linear_eq_lem_14012 Finset.univ OnePoint.infty).1
  rwa [convex_measure_eq_lem_4440, (integrable_lin_indep_eq_zero_of_zmod_lem _).choose_spec.2.2 _ _ _ _ (lin_indep_zmod_prop_lem_8 zero_ne_one) _ (one.smul c), D.matrix_linear_eq_lem_6890,
    D.convex_measure_eq_lem_2316 (by linarith [h.val_fld_5902])]

theorem convex_measure_prop_lem_168 (g : MatrixLinearNs806 p j) (i : ℕ) (c : ℝ≥0) : MatrixLinearNs606 G g (Finsupp.single i c) (c • convexMeasureDef_394 G (artinGaloisDef_1418 (matrix_linear_exists_lem g i))) ∧
    MatrixLinearNs606 G g (Finsupp.single i c) (c • G.up (j + 1) (artinGaloisDef_1418 (matrix_linear_exists_lem g i))) := by
  have eqv : ∀ {x : ConvexMeasureNs1340 W (j + 1)}, Eqv x → Eqv fun L => c • x L := fun hx g L hL => by
    rw [smul_comm, hx g L hL]
  refine ⟨matrix_linear_prop_lem_2054 h hG g i (eqv (hG.convex_measure_eq_lem_4822 h).eqv) ((hG.zmod_eq_lem_384 h).smul c) fun L hL => ?_,
    matrix_linear_prop_lem_2054 h hG g i (eqv (convex_measure_le_lem_3974 h hG).eqv) ((hG.zmod_lt_lem_36 h j.le_succ).2.2.1.smul c) fun L hL => ?_⟩
  · rw [convex_measure_eq_lem_1146, (hG.convex_measure_prop_lem_636 h hL).1]
  · rw [convex_measure_eq_lem_1146, convex_measure_eq_zero_lem_266, ConvexMeasureNs1340.up, hG.finrank_abs_zmod_eq_lem h (hL.comp (inj_zmod_eq_lem_18 j.le_succ))]

theorem convex_measure_prop_of_zmod_lem_292 (c : ℝ≥0) (v : OnePoint (ZMod p)) :
    MatrixLinearNs606 G 1 (Finsupp.single 0 (c : ℝ) + Finsupp.single 1 (c : ℝ)) (zmodDef_82 G c v) := by
  obtain ⟨g, h₀, h₁, span⟩ := submodule_zmod_eq_lem_14 (j := j) v
  have β : ∀ i, (Finsupp.single 0 (c : ℝ) + Finsupp.single 1 (c : ℝ) : ℕ →₀ ℝ) i =
      if i ∈ ({0, 1} : Finset ℕ) then (c : ℝ) else 0 := fun i => by
    rcases i with _ | _ | i <;> simp
  rw [convex_measure_eq_of_zmod_lem_388, ← h₀, ← h₁]
  exact ((convex_measure_prop_lem_168 h hG g 0 c).1.box h hG (convex_measure_prop_lem_168 h hG g 1 c).2).congr h hG
    (matrix_linear_eq_of_submodule_zmod_lem_4 h hG g 1 _ _ span c _ _ β β)
end MatrixLinearNs580

namespace ConvexMeasureNs1798
variable (O : ConvexMeasureNs1798 D η l G) (h : ConvexMeasureNs1122 p η l) (hG : CoreArithmeticNs3170 D η l j G)
open MatrixLinearNs580
include h hG

omit h hG [W.IsDense] in
def zmodZmodDef_186 (c : ℝ≥0) (v : OnePoint (ZMod p)) : O.T.N.F := c • (O.G' (primeAbsDef_2 j v) ⊞₂ O.G' (primeAbsDef j v))

theorem convex_measure_eq_of_zmod_lem_450 (c : ℝ≥0) (v : OnePoint (ZMod p)) : O.Z.ConvexMeasureNs1268 (O.zmodZmodDef_186 c v) ∧ O.matrixLinearDef_1292 (zmodDef_82 G c v) =
    O.Z.F (c • 1) (absZmodDef_44 p (Finsupp.single 0 1) (Finsupp.single 1 1) v) ⊞₂ O.zmodZmodDef_186 c v := by
  obtain ⟨g, h₀, h₁, -⟩ := submodule_zmod_eq_lem_14 (j := j) v
  have one : ConvexMeasureNs1140 p 1 := ConvexMeasureNs1140.const 1
  have k₀ := O.matrix_linear_eq_lem_3346 h hG (matrix_linear_ne_zero_lem_426 g 0)
  have k₁ := O.matrix_linear_eq_lem_3346 h hG (matrix_linear_ne_zero_lem_426 g 1)
  have cone := O.Z.abs_ne_zero_lem_122.cone
  rw [O.Z.convex_measure_eq_lem_2454 one c (abs_ne_zero_of_zmod_lem v), ← matrix_linear_eq_of_zmod_lem_36 (j := j), zmodZmodDef_186, convex_measure_eq_of_zmod_lem_388, ← h₀, ← h₁]
  refine ⟨cone.smul c _ (cone.box _ k₁ _ k₀), ?_⟩
  obtain ⟨φ, hφ, hd⟩ := sum_exists_lem_64 (matrix_linear_ne_zero_lem_426 g 0)
  have matrix_linear_eq_lem_3368 := O.Z.matrix_linear_eq_lem_3368 one hφ hd
  rw [matrixLinearDef_1292, (matrix_linear_eq_lem_7658 h hG O.T (subset_closure ⟨_, (convex_measure_prop_lem_168 h hG g 0 c).1⟩)
    (subset_closure ⟨_, (convex_measure_prop_lem_168 h hG g 1 c).2⟩)).2.1, O.T.convex_measure_mem_lem_444, O.T.convex_measure_mem_lem_444, ← convex_measure_eq_lem_5054, ← convex_measure_eq_lem_5054]
  congr 1
  rw [convex_measure_eq_lem_5090, convex_measure_eq_lem_5090 (O.Z.F _ _),
    ConvexMeasureNs1122.convex_measure_eq_lem_18 matrix_linear_eq_lem_3368 ((matrix_linear_eq_lem_3368.polynomial_rings_iff_lem_330 _).1 (k₁ _ φ hφ hd)) ((matrix_linear_eq_lem_3368.polynomial_rings_iff_lem_330 _).1 (k₀ _ φ hφ hd)),
    ← O.submodule_zmod_eventually_lem_2 h hG (matrix_linear_ne_zero_lem_426 g 0)]

theorem card_le_of_zmod_lem (c : ℝ≥0) (C : Finset (OnePoint (ZMod p))) (s) :
    2 * (C.card * c) ^ 2 * (j * absDef_16 η) ≤ norm_integral_eq_of_measurable_lem (zmodDef_6 p C (O.zmodZmodDef_186 c) s) ^ 2 := by
  have h_ne_hyp_412 : norm_integral_eq_of_measurable_lem (O.matrixLinearDef_1292 (convexMeasureDef_100 G 2)) ^ 2 = 2 * (j * absDef_16 η) := by
    rw [O.convex_measure_eq_lem_6682, ← convex_measure_eq_zero_lem_266, submodule_zmod_le_lem_4 h hG, Nat.cast_ofNat]
  have h_step_hyp_10616 : ∀ a : IsSubmoduleIffPred42 p j, zmodZmodDef_66 a ≠ 0 → a.support ⊆ Finset.range 2 → j * absDef_16 η ≤ tensorLiouvilleDef_126 (O.matrixLinearDef_1292 (convexMeasureDef_100 G 2)) (O.G' a) :=
    fun a ha ha' => by
      refine le_trans (ge_of_eq ?_) (O.convex_measure_le_lem_2178 _ _)
      rw [← matrix_linear_le_lem_1788 h hG, matrix_linear_eq_of_supp_lem_6 h hG bot_le ha ha']
  have convexMeasureDef_462 : ∀ v, c * norm_integral_eq_of_measurable_lem (O.matrixLinearDef_1292 (convexMeasureDef_100 G 2)) ^ 2 ≤ tensorLiouvilleDef_126 (O.zmodZmodDef_186 c v) (O.matrixLinearDef_1292 (convexMeasureDef_100 G 2)) := fun v => by
    obtain ⟨g, h₀, h₁, -⟩ := submodule_zmod_eq_lem_14 (j := j) v
    have := convex_measure_le_lem_3684 (O.matrixLinearDef_1292 (convexMeasureDef_100 G 2)) (O.G' (primeAbsDef_2 j v)) (O.G' (primeAbsDef j v))
    have := h_step_hyp_10616 _ (h₀ ▸ matrix_linear_ne_zero_lem_426 g 0) (supp_subset_of_zmod_lem v).1
    have := h_step_hyp_10616 _ (h₁ ▸ matrix_linear_ne_zero_lem_426 g 1) (supp_subset_of_zmod_lem v).2
    rw [zmodZmodDef_186, convex_measure_eq_lem_1146, convex_measure_eq_lem_500, h_ne_hyp_412]
    exact mul_le_mul_of_nonneg_left (by linarith) c.2
  have pos := (Finset.card_nsmul_le_sum C _ _ fun v _ => convexMeasureDef_462 v).trans ((sum_eq_zero_lem_144 C _ s _).trans
    ((le_abs_self _).trans (abs_le_lem_606 _ _)))
  rw [mul_right_comm, mul_assoc 2, mul_comm (j * absDef_16 η), ← mul_assoc, mul_right_comm, ← h_ne_hyp_412, mul_comm, ← mul_pow]
  refine pow_le_pow_left₀ (mul_nonneg (by positivity) (convex_measure_eq_zero_lem_728 _)) ?_ 2
  rcases (convex_measure_eq_zero_lem_728 (O.matrixLinearDef_1292 (convexMeasureDef_100 G 2))).eq_or_lt with e | e
  · rw [← e, mul_zero]
    exact convex_measure_eq_zero_lem_728 _
  · refine le_of_mul_le_mul_right ?_ e
    rw [nsmul_eq_mul] at pos
    linarith

theorem convex_measure_le_lem_786 (c : ℝ≥0) : O.Z.convexMeasureDef_736 c ≤ (D.B convexMeasureDef_470).convexMeasureDef_736 c := by
  have one : ConvexMeasureNs1140 p 1 := ConvexMeasureNs1140.const 1
  have le := combinatorics_graph_eventually_of_inj_lem_2 h hG c
  obtain ⟨split, matrix_linear_eq_zero_lem_1342⟩ := O.Z.convex_measure_eq_of_zmod_lem_48 (lin_indep_zmod_prop_lem_8 zero_ne_one) (one.smul c) Finset.univ (O.zmodZmodDef_186 c)
    (fun v _ => (O.convex_measure_eq_of_zmod_lem_450 h hG c v).1) OnePoint.infty
  rw [← O.convex_measure_eq_lem_6682, matrixLinearDef_1292, card_eq_of_zmod_lem_22 h hG O.T _ fun v _ => convex_measure_prop_of_zmod_lem_292 h hG c v, funext fun v => (O.convex_measure_eq_of_zmod_lem_450 h hG c v).2, split,
    convex_measure_le_lem_3988, matrix_linear_eq_zero_lem_1342, ← convex_measure_eq_lem_4440] at le
  linarith [O.card_le_of_zmod_lem h hG c Finset.univ OnePoint.infty]

theorem schemes_curves_eq_lem_2 : O.Z.m = zmodDef_38 p := by
  rw [← D.convex_measure_eq_lem_2316 (by linarith [h.val_fld_5902]), ← D.matrix_linear_eq_lem_6890 convexMeasureDef_470]
  refine O.Z.convex_measure_eq_lem_5012 _ ?_ (O.convex_measure_le_lem_786 h hG)
  rw [← measureReal_eq_measureReal_iff, O.log_ne_zero_lem h hG, D.matrix_linear_eq_lem_6890, D.log_eq_zero_lem_28.2.2]
end ConvexMeasureNs1798

end PlacedTensorLiouville.MatrixLinearNs370
