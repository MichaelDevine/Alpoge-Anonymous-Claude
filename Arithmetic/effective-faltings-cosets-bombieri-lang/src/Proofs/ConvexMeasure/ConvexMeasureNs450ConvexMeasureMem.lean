module

public import Proofs.ConvexMeasure.MatrixLinearNs370PolynomialRings12

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs450
open CoreArithmeticNs3666 CoreArithmeticNs176
variable {p : ℕ} [Fact p.Prime] {M : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)}

section IsMatrixLinearEventuallyPred16
variable (C : Finset (OnePoint (ZMod p))) {z z' : OnePoint (ZMod p) → M.F} (s : OnePoint (ZMod p))
private theorem convex_measure_mem_of_zmod_lem_14 (v : OnePoint (ZMod p)) : Function.invFun (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p) (linear_recurrence_le_lem p v) = v :=
  Function.leftInverse_invFun (linear_recurrence_le_lem p).injective v
theorem convex_measure_eq_lem_7684 (h : ∀ v ∈ C, z v = z' v) : zmodDef_6 p C z s = zmodDef_6 p C z' s :=
  convex_measure_eq_zero_lem_892 p _ _ _ _ fun v core_arithmetic_eq_lem_15176 => by
    obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 core_arithmetic_eq_lem_15176
    rw [convex_measure_mem_of_zmod_lem_14, h w hw]
theorem sum_le_lem_1458 : dist (zmodDef_6 p C z s) (zmodDef_6 p C z' s) ≤ ∑ v ∈ C, dist (z v) (z' v) := by
  refine (sum_eq_zero_lem_60 p _ _ _ _).trans_eq ?_
  simp only [Finset.sum_map, convex_measure_mem_of_zmod_lem_14]
theorem sum_eq_zero_lem_144 (u : M.F) : ∑ v ∈ C, tensorLiouvilleDef_126 (z v) u ≤ tensorLiouvilleDef_126 (zmodDef_6 p C z s) u := by
  refine (sum_le_lem_424 p _ _ _ u).trans_eq' ?_
  simp only [Finset.sum_map, convex_measure_mem_of_zmod_lem_14]
private theorem convex_measure_mem_lem_246 {n n' : M.F} (hn : n ⊞₂ n' = 0) (hk : ∀ v ∈ C, CoreArithmeticNs3666.ConvexMeasureNs1122 n n' (z v)) :
    ∀ v ∈ C.map (linear_recurrence_le_lem p), FilteredRingGrading.WittSubspacePointsNs4 n n' (z (Function.invFun (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p) v)) := fun v core_arithmetic_eq_lem_15176 => by
  obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 core_arithmetic_eq_lem_15176
  rw [convex_measure_mem_of_zmod_lem_14]
  exact (FilteredRingGrading.ConvexMeasureShiftNs.polynomial_rings_iff_lem_330 hn _).2 (hk w hw)
theorem convex_measure_prop_lem_1720 {n n' : M.F} (hn : n ⊞₂ n' = 0) (hk : ∀ v ∈ C, CoreArithmeticNs3666.ConvexMeasureNs1122 n n' (z v)) :
    CoreArithmeticNs3666.ConvexMeasureNs1122 n n' (zmodDef_6 p C z s) :=
  (FilteredRingGrading.ConvexMeasureShiftNs.polynomial_rings_iff_lem_330 hn _).1 (convex_measure_prop_lem_498 p _ _ _ hn (convex_measure_mem_lem_246 C hn hk))
theorem card_eq_lem_136 {n n' : M.F} (hn : n ⊞₂ n' = 0) (hk : ∀ v ∈ C, CoreArithmeticNs3666.ConvexMeasureNs1122 n n' (z v)) (c : ℝ≥0) :
    zmodDef_6 p C (fun v => z v ⊞₂ c • n) s = zmodDef_6 p C z s ⊞₂ ((C.card : ℝ≥0) * c) • n := by
  refine (sum_mem_lem_820 p _ _ _ hn (convex_measure_mem_lem_246 C hn hk) fun _ => c).trans ?_
  rw [Finset.sum_const, Finset.card_map, nsmul_eq_mul]
  rfl
end IsMatrixLinearEventuallyPred16

structure CoreArithmeticNs6 (n₀ n₀' n₁ n₁' : M.F) : Prop where
  prop_fld_1174 : n₀ ⊞₂ n₀' = 0
  prop_fld_1302 : n₁ ⊞₂ n₁' = 0
  keep : CoreArithmeticNs3666.ConvexMeasureNs1122 n₀ n₀' n₁
def CoreArithmeticNs2660 (n₀ n₀' n₁ n₁' x : M.F) : Prop := CoreArithmeticNs3666.ConvexMeasureNs1122 n₀ n₀' x ∧ CoreArithmeticNs3666.ConvexMeasureNs1122 n₁ n₁' x

namespace CoreArithmeticNs6
variable {n₀ n₀' n₁ n₁' x y : M.F} (T : CoreArithmeticNs6 n₀ n₀' n₁ n₁')
include T
theorem zmod_mem_lem_10 (hx : CoreArithmeticNs2660 n₀ n₀' n₁ n₁' x) (hy : CoreArithmeticNs2660 n₀ n₀' n₁ n₁' y) : CoreArithmeticNs2660 n₀ n₀' n₁ n₁' (x ⊞₂ y) :=
  ⟨.box T.prop_fld_1174 hx.1 hy.1, .box T.prop_fld_1302 hx.2 hy.2⟩
theorem convex_measure_prop_of_zmod_lem_282 {C : Finset (OnePoint (ZMod p))} {z : OnePoint (ZMod p) → M.F}
    (hz : ∀ v ∈ C, CoreArithmeticNs2660 n₀ n₀' n₁ n₁' (z v)) (s) : CoreArithmeticNs2660 n₀ n₀' n₁ n₁' (zmodDef_6 p C z s) :=
  ⟨convex_measure_prop_lem_1720 C s T.prop_fld_1174 fun v core_arithmetic_eq_lem_15176 => (hz v core_arithmetic_eq_lem_15176).1, convex_measure_prop_lem_1720 C s T.prop_fld_1302 fun v core_arithmetic_eq_lem_15176 => (hz v core_arithmetic_eq_lem_15176).2⟩
private theorem convex_measure_eq_lem_7292 (hx : CoreArithmeticNs3666.ConvexMeasureNs1122 n₀ n₀' x) (c : ℝ≥0) : CoreArithmeticNs3666.ConvexMeasureNs1122 n₀ n₀' (x ⊞₂ c • n₁) :=
  .box T.prop_fld_1174 hx (T.keep.smul c)
theorem shift (hx : CoreArithmeticNs3666.ConvexMeasureNs1122 n₀ n₀' x) (c : ℝ≥0) : x ⊞₂ c • (n₀ ⊞₂ n₁) = x ⊞₂ c • n₁ ⊞₂ c • n₀ := by
  rw [convex_measure_eq_lem_5054, convex_measure_eq_lem_5090 (c • n₀), ConvexMeasureNs1122.convex_measure_eq_lem_18 (convex_measure_eq_zero_lem_706 T.prop_fld_1174 c) (hx.abs_eq_lem_10 c) ((T.keep.smul c).abs_eq_lem_10 c)]
theorem convex_measure_eq_lem_18 (hx : CoreArithmeticNs2660 n₀ n₀' n₁ n₁' x) (hy : CoreArithmeticNs2660 n₀ n₀' n₁ n₁' y) (c : ℝ≥0) :
    x ⊞₂ y ⊞₂ c • (n₀ ⊞₂ n₁) = x ⊞₂ (y ⊞₂ c • (n₀ ⊞₂ n₁)) := by
  rw [T.shift (T.zmod_mem_lem_10 hx hy).1, T.shift hy.1, ConvexMeasureNs1122.convex_measure_eq_lem_18 (convex_measure_eq_zero_lem_706 T.prop_fld_1302 c) (hx.2.abs_eq_lem_10 c) (hy.2.abs_eq_lem_10 c),
    ConvexMeasureNs1122.convex_measure_eq_lem_18 (convex_measure_eq_zero_lem_706 T.prop_fld_1174 c) (hx.1.abs_eq_lem_10 c) ((T.convex_measure_eq_lem_7292 hy.1 c).abs_eq_lem_10 c)]
theorem convex_measure_eq_lem_7224 (hx : CoreArithmeticNs2660 n₀ n₀' n₁ n₁' x) (hy : CoreArithmeticNs2660 n₀ n₀' n₁ n₁' y) (c : ℝ≥0) :
    dist (x ⊞₂ c • (n₀ ⊞₂ n₁)) (y ⊞₂ c • (n₀ ⊞₂ n₁)) = dist x y := by
  rw [T.shift hx.1, T.shift hy.1,
    ConvexMeasureNs1122.convex_measure_eq_lem_7224 (convex_measure_eq_zero_lem_706 T.prop_fld_1174 c) ((T.convex_measure_eq_lem_7292 hx.1 c).abs_eq_lem_10 c) ((T.convex_measure_eq_lem_7292 hy.1 c).abs_eq_lem_10 c),
    ConvexMeasureNs1122.convex_measure_eq_lem_7224 (convex_measure_eq_zero_lem_706 T.prop_fld_1302 c) (hx.2.abs_eq_lem_10 c) (hy.2.abs_eq_lem_10 c)]
theorem convex_measure_eq_lem_5384 (hx : CoreArithmeticNs2660 n₀ n₀' n₁ n₁' x) (hy : CoreArithmeticNs2660 n₀ n₀' n₁ n₁' y) (c : ℝ≥0) :
    (c • n₀ ⊞₂ x) ⊞₂ (c • n₁ ⊞₂ y) = x ⊞₂ y ⊞₂ c • (n₀ ⊞₂ n₁) := by
  rw [T.shift (T.zmod_mem_lem_10 hx hy).1, ConvexMeasureNs1122.convex_measure_eq_lem_18 (convex_measure_eq_zero_lem_706 T.prop_fld_1302 c) (hx.2.abs_eq_lem_10 c) (hy.2.abs_eq_lem_10 c),
    convex_measure_eq_lem_5090 x (y ⊞₂ c • n₁),
    ConvexMeasureNs1122.convex_measure_eq_lem_18 (convex_measure_eq_zero_lem_706 T.prop_fld_1174 c) ((T.convex_measure_eq_lem_7292 hy.1 c).abs_eq_lem_10 c) (hx.1.abs_eq_lem_10 c), convex_measure_eq_lem_5090 (c • n₀) x,
    convex_measure_eq_lem_5090 (c • n₁) y, convex_measure_eq_lem_5090]
theorem convex_measure_eq_lem_4278 (hx : CoreArithmeticNs3666.ConvexMeasureNs1122 n₀ n₀' x) : tensorLiouvilleDef_126 x (n₀ ⊞₂ n₁) = tensorLiouvilleDef_126 x n₀ + tensorLiouvilleDef_126 x n₁ := by
  rw [convex_measure_eq_lem_5090, ConvexMeasureNs1122.convex_measure_le_lem_3684 T.prop_fld_1174 T.keep hx, add_comm]
theorem card_eq_of_zmod_lem_26 {C : Finset (OnePoint (ZMod p))} {z : OnePoint (ZMod p) → M.F}
    (hz : ∀ v ∈ C, CoreArithmeticNs2660 n₀ n₀' n₁ n₁' (z v)) (c : ℝ≥0) (s) :
    zmodDef_6 p C (fun v => z v ⊞₂ c • (n₀ ⊞₂ n₁)) s = zmodDef_6 p C z s ⊞₂ ((C.card : ℝ≥0) * c) • (n₀ ⊞₂ n₁) := by
  rw [convex_measure_eq_lem_7684 C s fun v core_arithmetic_eq_lem_15176 => T.shift (hz v core_arithmetic_eq_lem_15176).1 c, card_eq_lem_136 C s T.prop_fld_1174 fun v core_arithmetic_eq_lem_15176 => T.convex_measure_eq_lem_7292 (hz v core_arithmetic_eq_lem_15176).1 c,
    card_eq_lem_136 C s T.prop_fld_1302 fun v core_arithmetic_eq_lem_15176 => (hz v core_arithmetic_eq_lem_15176).2, T.shift (T.convex_measure_prop_of_zmod_lem_282 hz s).1]
end CoreArithmeticNs6

theorem convex_measure_eq_zero_of_zmod_lem_44 {n n' : M.F} (hn : n ⊞₂ n' = 0) {C : Finset (OnePoint (ZMod p))}
    {z : OnePoint (ZMod p) → M.F} (h : ∀ v ∈ C, tensorLiouvilleDef_126 (z v) n = 0 ∧ tensorLiouvilleDef_126 (z v) n' = 0) (s) : tensorLiouvilleDef_126 (zmodDef_6 p C z s) n = 0 := by
  have a := sum_eq_zero_lem_144 (z := z) C s n
  have b := sum_eq_zero_lem_144 (z := z) C s n'
  rw [Finset.sum_eq_zero fun v core_arithmetic_eq_lem_15176 => (h v core_arithmetic_eq_lem_15176).1] at a
  rw [Finset.sum_eq_zero fun v core_arithmetic_eq_lem_15176 => (h v core_arithmetic_eq_lem_15176).2] at b
  linarith [convex_measure_le_lem_3018 hn (zmodDef_6 p C z s)]

theorem integrable_eq_zero_lem : ConvexMeasureNs1140 p 0 := ConvexMeasureNs1140.const 0
theorem integrable_abs_integral_eq_lem {m : Measure ℝ} [IsFiniteMeasure m] (hm : m (Set.Ico 1 (p : ℝ))ᶜ = 0) {γ γ' : ℝ → ℝ≥0}
    (h : ConvexMeasureNs1140 p γ) (h' : ConvexMeasureNs1140 p γ') : Integrable (fun μ => (γ μ * γ' μ : ℝ)) m := by
  obtain ⟨measurable_exp_eq_of_cont_lem_2, c, hc⟩ := h.mul h'
  refine Integrable.of_bound (C := c) (measurable_coe_nnreal_real.comp measurable_exp_eq_of_cont_lem_2).aestronglyMeasurable ?_
  filter_upwards [show Set.Ico 1 (p : ℝ) ∈ ae m from hm] with μ hμ
  rw [Real.norm_of_nonneg (by positivity)]
  exact_mod_cast hc ⟨μ, hμ, rfl⟩

section ConvexMeasureNs198
variable (B : ConvexMeasureNs198 p M) {d d' : ArtinGaloisStruct14 p} {a b a' b' : ℝ → ℝ≥0}
theorem integral_ne_zero_lem_4 (hd : d ≠ 0) : B.F 0 d = 0 := by
  simpa using B.convex_measure_eq_lem_2454 integrable_eq_zero_lem 0 hd
theorem integral_eq_lem_438 (ha : ConvexMeasureNs1140 p a) (ha' : ConvexMeasureNs1140 p a') (hd : d ≠ 0) :
    dist (B.F a d) (B.F a' d) ^ 2 = ∫ μ, ((a μ : ℝ) - a' μ) ^ 2 ∂B.m := by
  have i := fun {a b} (ha : ConvexMeasureNs1140 p a) (hb : ConvexMeasureNs1140 p b) => integrable_abs_integral_eq_lem B.convex_measure_eq_zero_lem_168 ha hb
  rw [abs_le_lem_16, ← convex_measure_eq_zero_lem_266, ← convex_measure_eq_zero_lem_266, B.lin_indep_integral_zmod_eq_zero_lem_2 ha ha hd, B.lin_indep_integral_zmod_eq_zero_lem_2 ha' ha' hd, B.lin_indep_integral_zmod_eq_zero_lem_2 ha ha' hd,
    ← integral_add (i ha ha) (i ha' ha'), ← integral_const_mul]
  exact (integral_sub ((i ha ha).add (i ha' ha')) ((i ha ha').const_mul 2)).symm.trans
    (integral_congr_ae (.of_forall fun μ => by simp only [Pi.add_apply]; ring))
private theorem abs_exists_lem_500 (hd : d ≠ 0) : ConvexMeasureConeNs22 {x | ∃ a, ConvexMeasureNs1140 p a ∧ B.F a d = x} where
  zero := ⟨0, integrable_eq_zero_lem, integral_ne_zero_lem_4 B hd⟩
  smul := by rintro c _ ⟨a, ha, rfl⟩; exact ⟨_, ha.smul c, B.convex_measure_eq_lem_2454 ha c hd⟩
  box := by rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩; exact ⟨_, ha.add hb, B.convex_measure_eq_lem_6122 ha hb hd⟩
theorem convex_measure_eq_of_lin_indep_zmod_lem_4 (hd : LinearIndependent (ZMod p) ![d, d']) (ha : ConvexMeasureNs1140 p a) (hb : ConvexMeasureNs1140 p b)
    (ha' : ConvexMeasureNs1140 p a') (hb' : ConvexMeasureNs1140 p b') : dist (B.F a d ⊞₂ B.F b d') (B.F a' d ⊞₂ B.F b' d') ^ 2 =
      dist (B.F a d) (B.F a' d) ^ 2 + dist (B.F b d') (B.F b' d') ^ 2 :=
  (convex_measure_eq_lem_2002 (abs_exists_lem_500 B (hd.ne_zero 0)) (abs_exists_lem_500 B (hd.ne_zero 1))
    (by rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩; exact B.integral_ne_zero_of_lin_indep_zmod_lem ha hb hd)
    ⟨a, ha, rfl⟩ ⟨a', ha', rfl⟩ ⟨b, hb, rfl⟩ ⟨b', hb', rfl⟩).1
end ConvexMeasureNs198

end PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs450
