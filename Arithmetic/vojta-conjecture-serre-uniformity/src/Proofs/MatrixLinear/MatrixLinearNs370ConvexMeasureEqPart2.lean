module

public import Proofs.MatrixLinear.MatrixLinearNs370ConvexMeasureEq
import Proofs.MatrixLinear.MatrixLinearNs370MatrixLinearEqPart3

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666 CoreArithmeticNs176
variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} {j : ℕ}

namespace MatrixLinearNs580
variable {M : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)} {Γ : Type} [Group Γ] (a : ConvexMeasureNs1594 Γ M) (g : Γ)

theorem convex_measure_eq_lem_706 (x y : M.F) : tensorLiouvilleDef_126 (a.convexMeasureDef_370 g x) (a.convexMeasureDef_370 g y) = tensorLiouvilleDef_126 x y := convex_measure_eq_lem_2520 _ _ x y

theorem core_arithmetic_eq_of_prime_lem_124 : ConvexMeasureNs372 {x : M.F × M.F | a.convexMeasureDef_370 g x.1 = x.2} where
  zero := convex_measure_eq_zero_lem_734 _ _
  smul := by
    rintro c x _ (rfl : a.convexMeasureDef_370 g x = _)
    exact convex_measure_eq_zero_lem_1064 _ _ c x
  box := by
    rintro x _ y _ (rfl : a.convexMeasureDef_370 g x = _) (rfl : a.convexMeasureDef_370 g y = _)
    exact convex_measure_eq_lem_1150 _ _ x y
  closed := isClosed_eq ((convex_measure_eq_lem_5174 (a.hom g) (a.matrixLinearDef_900 g Unit)).continuous.comp continuous_fst) continuous_snd
  fib N z z' s hz := by
    refine ((convex_measure_prop_lem_1358 p _ _ _ (a.hom g) (a.matrixLinearDef_900 g Unit)).symm.trans (convex_measure_eq_zero_lem_892 p _ _ _ _ fun v core_arithmetic_eq_lem_15176 => ?_) :)
    obtain ⟨v, hv', rfl⟩ := Finset.mem_map.1 core_arithmetic_eq_lem_15176
    rw [Function.leftInverse_invFun (linear_recurrence_le_lem p).injective v]
    exact hz v hv'

end MatrixLinearNs580

variable [W.IsDense] {D : ConvexMeasureNs90 W} {η l : ℝ} {G : ConvexMeasureNs1340 W j}

namespace ConvexMeasureNs1798
variable (O : ConvexMeasureNs1798 D η l G) (h : ConvexMeasureNs1122 p η l) (hG : CoreArithmeticNs3170 D η l j G) {γ : ℝ → ℝ≥0} (hγ : ConvexMeasureNs1140 p γ)
open MatrixLinearNs580
include h hG

theorem matrix_linear_eq_lem_12112 (g : MatrixLinearNs806 p j) {c : MatrixLinearNs2728 p} (hc : ∀ a, c.1 (zmodZmodDef_66 a) = zmodZmodDef_66 (g.1 a)) {d : ArtinGaloisStruct14 p} (hd : d ≠ 0) :
    O.T.b.convexMeasureDef_370 g (O.Z.F 1 d) = O.Z.F 1 (c.1 d) := by
  have e : ∀ᶠ n in atTop, zmodZmodDef_114 G (Submodule.span (ZMod p) {c.1 d}) n =
      (convexMeasureDef_540 W j).convexMeasureDef_370 g (zmodZmodDef_114 G (Submodule.span (ZMod p) {d}) n) := by
    filter_upwards [MatrixLinearDigitsNs.matrix_linear_eventually_lem_166 g, submodule_zmod_eventually_lem d] with n hn hB
    rw [convex_measure_eq_lem_3716, matrix_linear_eq_lem_968 h hG hB hn fun a => ?_]
    simp only [← hc, Submodule.mem_span_singleton, ← c.1.map_smul, c.1.injective.eq_iff]
  rw [O.submodule_zmod_ne_zero_fld d hd, O.submodule_zmod_ne_zero_fld _ (by simpa using hd), O.T.prop_fld_298 g _ (submodule_zmod_eq_lem_18 h hG d), O.T.abs_eq_zero_lem_146 (submodule_zmod_eq_lem_18 h hG _) e]

theorem matrix_linear_eq_lem_6932 {g : MatrixLinearNs806 p j} {i : ℕ} (hg : MatrixLinearDigitsNs.ArtinGaloisNs846 g i) {φ : PolynomialRingsNs232 p} (hφ : MatrixLinearNs2146 p φ) (hi : IsAbsZmodEqZeroPred p i φ) :
    O.T.b.convexMeasureDef_370 g (O.Z.H 1 φ) = O.Z.H 1 φ := by
  obtain ⟨I, hI, on⟩ := disjoint_exists_lem_2 h hG hφ hi
  rw [O.prop_fld_692 φ hφ, O.T.tendsto_eq_lem_162, convex_measure_eq_lem_3716, on _ _ (matrix_linear_eq_of_zmod_lem_96 convexMeasureDef_470 prime_zmod_le_lem_6 hg) hI.symm]

theorem matrix_linear_le_lem_1378 (g : MatrixLinearNs806 p j) (i : ℕ) {d : ArtinGaloisStruct14 p} (hd : d ≠ 0) : 0 ≤ tensorLiouvilleDef_126 (O.matrixLinearDef_336 g i) (O.Z.F 1 d) := by
  have hG' := matrix_linear_prop_lem_2292 h hG (matrix_linear_ne_zero_lem_426 g i)
  have h_le_hyp_672 := zmod_eq_zero_lem_18 h hG (matrix_linear_ne_zero_lem_426 g i)
  have h_step_hyp_59060 : norm_integral_eq_of_measurable_lem (O.matrixLinearDef_336 g i) ^ 2 = j * absDef_16 η := by rw [(convex_measure_eq_lem_916 (O.matrix_linear_eq_lem_804 h hG g i)).1, O.convex_measure_eq_lem_6682, h_le_hyp_672]
  have h_step_hyp_52440 := O.log_eq_lem_126 h hG hd
  have pos : 0 ≤ Real.log p + j * absDef_16 η := by rw [← h_step_hyp_59060, ← h_step_hyp_52440]; positivity
  have le : dist (O.matrixLinearDef_336 g i) (O.Z.F 1 d) ≤ √(Real.log p + j * absDef_16 η) := by
    rw [O.submodule_zmod_ne_zero_fld d hd]
    refine O.T.tensor_liouville_le_lem_234 (matrix_linear_eq_lem_4078 h hG g i) (submodule_zmod_eq_lem_18 h hG d) ?_
    filter_upwards [matrix_linear_eventually_lem_68 h hG g i, submodule_zmod_eventually_lem d, MatrixLinearDigitsNs.matrix_linear_eventually_lem_166 g, eventually_gt_atTop i]
      with n hV hB hg hi
    have e₁ := submodule_zmod_le_lem_4 h hG n
    rw [convex_measure_eq_zero_lem_266, hV, convex_measure_le_lem_3988, h_le_hyp_672, disjoint_eq_zero_lem_6 hG'.1 (matrix_linear_iff_lem_718 hG'.2) (matrix_linear_eventually_lem_6 h hG g i _)] at e₁
    have e₂ := abs_sum_le_lem_160 (zmodZmodDef_114 G (Submodule.span (ZMod p) {d}) n) ((Finset.range n).erase i)
      fun k => G.up (j + 1) (artinGaloisDef_1418 (matrix_linear_exists_lem g k))
    rw [Finset.sum_congr rfl fun k hk => matrix_linear_eq_of_supp_lem_6 h hG hB (matrix_linear_ne_zero_lem_426 g k)
      (hg.2 k (Finset.mem_range.1 (Finset.mem_of_mem_erase hk))), Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_range.2 hi), Finset.card_range, nsmul_eq_mul,
      Nat.cast_pred (by omega), convex_measure_eq_lem_500] at e₂
    refine Real.le_sqrt_of_sq_le ?_
    rw [abs_le_lem_16, submodule_log_zmod_eq_lem h hG hd hB, convexMeasureDef_164]
    rw [convexMeasureDef_164] at e₁
    linarith
  have := (Real.le_sqrt dist_nonneg pos).1 le
  rw [abs_le_lem_16, h_step_hyp_59060, h_step_hyp_52440] at this
  linarith

include hγ
theorem core_arithmetic_eq_lem_21950 (g : MatrixLinearNs806 p j) {a : IsSubmoduleIffPred42 p j} (ha : zmodZmodDef_66 a ≠ 0) :
    O.T.b.convexMeasureDef_370 g (O.Z.F γ (zmodZmodDef_66 a)) = O.Z.F γ (zmodZmodDef_66 (g.1 a)) := by
  obtain ⟨c, hc⟩ := matrix_linear_eq_lem_11928 g
  obtain ⟨i, hi⟩ := (MatrixLinearDigitsNs.matrix_linear_eventually_lem_166 g).exists
  rw [← hc]
  refine (O.Z.convex_measure_ne_zero_lem_28 O.Z (core_arithmetic_eq_of_prime_lem_124 O.T.b g) c i (fun d hd => ?_) (fun φ hφ hφ' => ?_) hγ).1 _ ha
  · exact O.matrix_linear_eq_lem_12112 h hG g hc (matrix_linear_exists_lem_570 hd)
  · rw [matrix_linear_eq_lem_8322 hi hc hφ']
    exact O.matrix_linear_eq_lem_6932 h hG hi hφ hφ'

theorem matrix_linear_le_of_submodule_zmod_lem {i : ℕ} {u : W.M.F} (hu : ConvexMeasureConeNs26 (IsZmodLePred12 (p ^ (j + 1)) convexMeasureDef_470 i) u)
    (hz : ∀ d, ¬ IsSuppSubsetPred2 p i d → ∀ᶠ n in atTop, tensorLiouvilleDef_126 (convexMeasureDef_100 G n) u ≤ tensorLiouvilleDef_126 (zmodZmodDef_114 G (Submodule.span (ZMod p) {d}) n) u)
    {d : ArtinGaloisStruct14 p} (hd : d ≠ 0) : 0 ≤ tensorLiouvilleDef_126 (O.Z.F γ d) (O.matrixLinearDef_1292 u) := by
  rw [convex_measure_eq_lem_500]
  refine (O.Z.cone_2 (abs_le_lem_2308 O.T.mass (O.matrixLinearDef_1292 u)) i (fun d hd => ?_) (fun φ hφ hφ' => ?_) hγ).1 d hd
  · exact O.matrix_linear_le_of_submodule_zmod_lem_2 h hG (matrix_linear_exists_lem_570 hd) (hz d hd)
  · obtain ⟨I, hI, on⟩ := disjoint_exists_lem_2 h hG hφ hφ'
    rw [Set.mem_ofPred_eq, O.prop_fld_692 φ hφ, convex_measure_eq_lem_500]
    exact (convex_measure_eq_zero_of_disjoint_lem_2 hI.symm (convex_measure_eq_zero_lem_294 h hG hφ).1 on hu).ge.trans (O.convex_measure_le_lem_2178 _ _)

theorem nat_deg_exists_lem_2 {i : ℕ} {u : W.M.F} (hu : ConvexMeasureConeNs2 (IsPrimeLePred116 (IsZmodLePred12 (p ^ (j + 1)) convexMeasureDef_470 i)) u) {d : ArtinGaloisStruct14 p} (hd : d ≠ 0) :
    0 ≤ tensorLiouvilleDef_126 (O.Z.F γ d) (O.matrixLinearDef_1292 u) := by
  refine O.matrix_linear_le_of_submodule_zmod_lem h hG hγ (hu.convex_measure_prop_lem_1182 (convex_measure_eq_lem_6710 _)) (fun d hd => ?_) hd
  obtain ⟨a, rfl⟩ := zmod_exists_lem_34 (j := j) d
  obtain ⟨g, rfl, hg⟩ := matrix_linear_lt_lem_92 hd
  exact (submodule_zmod_eventually_lem_4 h hG (matrix_linear_prop_lem_1592 hg hu)).mono fun _ hn => hn.1.ge

theorem matrix_linear_le_lem_2328 {g : MatrixLinearNs806 p j} {i : ℕ} {u : W.M.F} (hu : (convexMeasureDef_594 convexMeasureDef_470 g i).ArtinGaloisNs2186 u)
    (hz : ∀ᶠ n in atTop, ∀ ComplexAnalyticNs18 ≤ MatrixLinearNs2008 p n, tensorLiouvilleDef_126 (zmodZmodDef_114 G ComplexAnalyticNs18 n) u = 0) {d : ArtinGaloisStruct14 p} (hd : d ≠ 0) :
    0 ≤ tensorLiouvilleDef_126 (O.Z.F γ d) (O.matrixLinearDef_1292 u) := by
  obtain ⟨n, hn, hi⟩ := ((MatrixLinearDigitsNs.matrix_linear_eventually_lem_166 g).and (eventually_gt_atTop i)).exists
  refine O.matrix_linear_le_of_submodule_zmod_lem h hG hγ (matrix_linear_prop_lem_1618 hn hi hu) (fun d _ => ?_) hd
  filter_upwards [hz, submodule_zmod_eventually_lem d] with m hm hB
  rw [← matrix_linear_le_lem_1788 h hG, hm _ hB, hm _ bot_le]

theorem matrix_linear_eq_zero_lem_1682 (g : MatrixLinearNs806 p j) (i : ℕ) {d : ArtinGaloisStruct14 p} (hd : d ≠ 0) :
    FilteredRingGrading.WittSubspacePointsNs4 (O.G' (matrix_linear_exists_lem g i)) (O.matrixLinearDef_336 g i) (O.Z.F γ d) ∧ tensorLiouvilleDef_126 (O.matrixLinearDef_336 g i) (O.Z.F γ d) = 0 := by
  obtain ⟨matrix_linear_eq_lem_3368, off⟩ := O.matrix_linear_eq_zero_lem_436 h hG g i
  obtain ⟨n, hn, hi⟩ := ((MatrixLinearDigitsNs.matrix_linear_eventually_lem_166 g).and (eventually_gt_atTop i)).exists
  have h₁ : 0 ≤ tensorLiouvilleDef_126 (O.matrixLinearDef_336 g i) (O.Z.F γ d) := by
    refine (O.Z.cone_2 (abs_le_lem_2308 O.T.mass (O.matrixLinearDef_336 g i)) n (fun d hd => ?_) (fun φ hφ hφ' => ?_) hγ).1 d hd
    · exact O.matrix_linear_le_lem_1378 h hG g i (matrix_linear_exists_lem_570 hd)
    · obtain ⟨I, hI, on⟩ := disjoint_exists_lem_2 h hG hφ hφ'
      obtain ⟨k, e⟩ := off _ (matrix_linear_prop_of_disjoint_lem hn hi hI on)
      rw [matrix_linear_eq_lem_3368.polynomial_rings_iff_lem_330, convex_measure_eq_lem_500, e, zero_add] at k
      rw [Set.mem_ofPred_eq, O.prop_fld_692 φ hφ, convex_measure_eq_lem_500]
      exact k.ge
  have h₂ := ((O.matrix_linear_eq_lem_3346 h hG (matrix_linear_ne_zero_lem_426 g i)).convex_measure_ne_zero_lem_166 hγ).1 d hd
  have h₃ := matrix_linear_eq_lem_3368.convex_measure_iff_lem_230 (O.Z.F γ d)
  rw [matrix_linear_eq_lem_3368.polynomial_rings_iff_lem_330]
  rw [convex_measure_eq_lem_500] at h₁ h₂
  rw [convex_measure_eq_lem_500 (O.matrixLinearDef_336 g i)]
  constructor <;> linarith
end ConvexMeasureNs1798

end PlacedTensorLiouville.MatrixLinearNs370
