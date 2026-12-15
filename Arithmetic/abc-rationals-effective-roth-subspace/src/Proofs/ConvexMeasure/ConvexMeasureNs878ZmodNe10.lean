module

public import Proofs.ConvexMeasure.ConvexMeasureNs878ProdConvexMeasure624

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs878
open CoreArithmeticNs3666 CoreArithmeticNs176
variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} {j : ℕ} {η l : ℝ}

theorem zmod_ne_lem_10 (h : ConvexMeasureNs1122 p η l) {a b : ℕ} (ha : a < 7) (hb : b < 7) (hab : a ≠ b) : (a : ZMod p) ≠ b := fun e => by
  have := congrArg ZMod.val e
  rw [ZMod.val_cast_of_lt (ha.trans_le h.val_fld_5902), ZMod.val_cast_of_lt (hb.trans_le h.val_fld_5902)] at this
  exact hab this
theorem card_zmod_ne_lem_8 (h : ConvexMeasureNs1122 p η l) : (zmodDef_28 p).card = 3 := by
  have h₁ : (0 : ZMod p) ≠ 2 := by exact_mod_cast zmod_ne_lem_10 h (a := 0) (b := 2) (by omega) (by omega) (by omega)
  have h₂ : (0 : ZMod p) ≠ 3 := by exact_mod_cast zmod_ne_lem_10 h (a := 0) (b := 3) (by omega) (by omega) (by omega)
  have h₃ : (2 : ZMod p) ≠ 3 := by exact_mod_cast zmod_ne_lem_10 h (a := 2) (b := 3) (by omega) (by omega) (by omega)
  rw [zmodDef_28, Finset.card_map, Finset.card_eq_three]
  exact ⟨0, 2, 3, h₁, h₂, h₃, rfl⟩
theorem zmod_ne_zero_lem_44 (h : ConvexMeasureNs1122 p η l) : ((6 : ZMod p) : OnePoint (ZMod p)) ∉ zmodDef_28 p := by
  have h₁ : (6 : ZMod p) ≠ 0 := by exact_mod_cast zmod_ne_lem_10 h (a := 6) (b := 0) (by omega) (by omega) (by omega)
  have h₂ : (6 : ZMod p) ≠ 2 := by exact_mod_cast zmod_ne_lem_10 h (a := 6) (b := 2) (by omega) (by omega) (by omega)
  have h₃ : (6 : ZMod p) ≠ 3 := by exact_mod_cast zmod_ne_lem_10 h (a := 6) (b := 3) (by omega) (by omega) (by omega)
  simp [zmodDef_28, h₁, h₂, h₃]
theorem zmod_ne_zero_lem_140 (h : ConvexMeasureNs1122 p η l) : (4 : ZMod p) ≠ 0 := by
  exact_mod_cast zmod_ne_lem_10 h (a := 4) (b := 0) (by omega) (by omega) (by omega)
theorem lin_indep_zmod_prop_lem_8 {a b : ℕ} (h : a ≠ b) :
    LinearIndependent (ZMod p) ![(Finsupp.single a 1 : ArtinGaloisStruct14 p), Finsupp.single b 1] := by
  rw [LinearIndependent.pair_iff]
  intro s t e
  exact ⟨by simpa [h, h.symm] using DFunLike.congr_fun e a, by simpa [h, h.symm] using DFunLike.congr_fun e b⟩

def primeCardDef (p : ℕ) (l : ℝ) : ℝ≥0 := ((zmodDef_28 p).card : ℝ≥0) * l.toNNReal
omit [Fact p.Prime] in
theorem prime_eq_lem_262 (h : ConvexMeasureNs1122 p η l) : (matrixLinearDef_20 η l : ℝ) = l * (2 - η / 2) :=
  Real.coe_toNNReal _ (mul_nonneg (by linarith [h.sqrtNormIntegralDef]) (by linarith [h.val_fld_1200]))
omit [Fact p.Prime] in
theorem convex_measure_eq_lem_292 (h : ConvexMeasureNs1122 p η l) : (PolynomialRingsNs1156 η l : ℝ) = l * (1 + η / 2) :=
  Real.coe_toNNReal _ (mul_nonneg (by linarith [h.sqrtNormIntegralDef]) (by linarith [h.val_fld_3528]))
theorem prime_eq_lem_186 (h : ConvexMeasureNs1122 p η l) : primeCardDef p l = PolynomialRingsNs1156 η l + matrixLinearDef_20 η l := by
  refine NNReal.eq ?_
  rw [primeCardDef, card_zmod_ne_lem_8 h, NNReal.coe_add, prime_eq_lem_262 h, convex_measure_eq_lem_292 h, NNReal.coe_mul,
    Real.coe_toNNReal _ (by linarith [h.sqrtNormIntegralDef])]
  push_cast
  ring

structure ConvexMeasureNs684 (p : ℕ) [Fact p.Prime] (η l : ℝ) (h_step_hyp_14298 h_step_hyp_30060 : ℝ → ℝ≥0) : Prop where
  hp : ConvexMeasureNs1140 p h_step_hyp_14298
  hm : ConvexMeasureNs1140 p h_step_hyp_30060
  val : ∀ μ ∈ Set.Ico (1 : ℝ) p, h_step_hyp_30060 μ ≤ matrixLinearDef_20 η l ∧ h_step_hyp_14298 μ - matrixLinearDef_20 η l = IsSuppAbsLePred η l μ
  polynomial_rings_mem_of_has_deriv_deriv_lem : ∀ (M : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)) (B : ConvexMeasureNs198 p M) (d d' : ArtinGaloisStruct14 p), LinearIndependent (ZMod p) ![d, d'] →
    ∀ S : Set ℝ, MeasurableSet S →
      zmodDef_6 p (zmodDef_28 p) (fun v => B.F (S.indicator fun _ => l.toNNReal) (absZmodDef_44 p d d' v)) (6 : ZMod p) =
        B.F (S.indicator h_step_hyp_14298) (absZmodDef_44 p d d' (6 : ZMod p)) ⊞₂ B.F (S.indicator h_step_hyp_30060) (absZmodDef_44 p d d' (2 : ZMod p))
theorem convex_measure_exists_lem_450 (h : ConvexMeasureNs1122 p η l) : ∃ h_step_hyp_14298 h_step_hyp_30060, ConvexMeasureNs684 p η l h_step_hyp_14298 h_step_hyp_30060 :=
  let ⟨h_step_hyp_14298, h_step_hyp_30060, hp, hm, val, polynomial_rings_mem_of_has_deriv_deriv_lem⟩ := measurable_zmod_eq_of_lin_indep_lem h
  ⟨h_step_hyp_14298, h_step_hyp_30060, hp, hm, fun μ hμ => ⟨(val μ hμ).1, (val μ hμ).2.1⟩, polynomial_rings_mem_of_has_deriv_deriv_lem⟩

theorem convex_measure_eq_lem_7542 (S : Set ℝ) (γ : ℝ → ℝ≥0) :
    S.indicator γ * convexMeasureDef_566 η l = (S ∩ coreArithmeticDef_804 η l).indicator γ ∧
      S.indicator γ * (1 - convexMeasureDef_566 η l) = (S \ coreArithmeticDef_804 η l).indicator γ := by
  constructor <;> funext μ <;> by_cases h₁ : μ ∈ S <;> by_cases h₂ : μ ∈ coreArithmeticDef_804 η l <;> simp [convexMeasureDef_566, h₁, h₂]

variable {h_step_hyp_14298 h_step_hyp_30060 : ℝ → ℝ≥0} {S : Set ℝ}
theorem ConvexMeasureNs684.nat_deg_exists_lem_2 (hb : ConvexMeasureNs684 p η l h_step_hyp_14298 h_step_hyp_30060) (h : ConvexMeasureNs1122 p η l) (hA : coreArithmeticDef_804 η l ⊆ S) {i : ℕ} (hi : i < j + 1) {μ : ℝ}
    (hμ : μ ∈ Set.Ico (1 : ℝ) p) :
    IsConvexMeasureEqZeroPred18 η l j (primeCardDef p l) (S.indicator h_step_hyp_14298) i μ - matrixLinearDef_20 η l = IsConvexMeasureEqZeroPred18 η l j (PolynomialRingsNs1156 η l) (IsSuppAbsLePred η l) i μ ∧
      IsConvexMeasureEqZeroPred18 η l j (primeCardDef p l) (S.indicator h_step_hyp_30060) i μ - matrixLinearDef_20 η l = IsConvexMeasureEqZeroPred18 η l j (PolynomialRingsNs1156 η l) 0 i μ := by
  obtain ⟨v₁, v₂⟩ := hb.val μ hμ
  have v₃ := tsub_eq_zero_of_le v₁
  rw [prime_eq_lem_186 h]
  by_cases hw : μ ∈ coreArithmeticDef_804 η l
  · rcases (Nat.lt_succ_iff.1 hi).eq_or_lt with rfl | lt
    · simp [IsConvexMeasureEqZeroPred18, convexMeasureDef_566, ite_apply, hw, hA hw, v₂, v₃]
    · simp [IsConvexMeasureEqZeroPred18, convexMeasureDef_566, ite_apply, hw, lt, lt.ne]
  · have z : IsSuppAbsLePred η l μ = 0 := by simpa [hw] using (h.convex_measure_le_lem_36 μ).2
    rw [z] at v₂
    by_cases hS : μ ∈ S <;> by_cases  i₀ : i = 0 <;> simp [IsConvexMeasureEqZeroPred18, convexMeasureDef_566, ite_apply, hw, hS, i₀, z, v₂, v₃]

theorem ConvexMeasureNs684.convex_measure_eq_lem_150 (hb : ConvexMeasureNs684 p η l h_step_hyp_14298 h_step_hyp_30060) (h : ConvexMeasureNs1122 p η l) (hA : coreArithmeticDef_804 η l ⊆ S) {μ : ℝ}
    (hμ : μ ∈ Set.Ico (1 : ℝ) p) :
    (S.indicator h_step_hyp_14298 μ * IsSuppAbsLePred η l μ : ℝ) = IsSuppAbsLePred η l μ * IsSuppAbsLePred η l μ + matrixLinearDef_20 η l * IsSuppAbsLePred η l μ := by
  rcases (zero_le (a := IsSuppAbsLePred η l μ)).eq_or_lt with z | pos
  · simp [← z]
  · have v := (hb.val μ hμ).2
    have le : matrixLinearDef_20 η l ≤ h_step_hyp_14298 μ := (tsub_pos_iff_lt.1 (v ▸ pos)).le
    rw [Set.indicator_of_mem (hA ((h.convex_measure_le_lem_36 μ).2.1 pos)), ← add_mul, ← NNReal.coe_add, ← tsub_add_cancel_of_le le, v]

variable [W.IsDense] (D : ConvexMeasureNs90 W)
theorem ConvexMeasureNs684.zmod_eq_of_measurable_lem_2 (hb : ConvexMeasureNs684 p η l h_step_hyp_14298 h_step_hyp_30060) (hS : MeasurableSet S) {e e' : towerBound → ZMod p} (he : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 e e')) :
    zmodDef_6 p (zmodDef_28 p) (fun v => D.zmod_eq_of_measurable_lem_2 (S.indicator fun _ => l.toNNReal) (absZmodDef_14 e e' v)) (6 : ZMod p) =
      D.zmod_eq_of_measurable_lem_2 (S.indicator h_step_hyp_14298) (fun ω => 1 * e ω + 6 * e' ω) ⊞₂ D.zmod_eq_of_measurable_lem_2 (S.indicator h_step_hyp_30060) fun ω => 1 * e ω + 2 * e' ω := by
  obtain ⟨Z, -, i⟩ := sum_eq_zero_of_submodule_card_lem Unit (convex_measure_eq_lem_430 he).1
  obtain ⟨B, hB, -⟩ := (convex_measure_eq_lem_430 he).core_arithmetic_ne_zero_lem_424 i.symm
  obtain ⟨B', -, link, -⟩ := D.sum_zmod_ne_zero_lem_4 (convex_measure_eq_lem_430 he) hB
  have line : ∀ γ, ConvexMeasureNs1140 p γ → ∀ v,
      B'.F γ (absZmodDef_44 p (Finsupp.single 0 1) (Finsupp.single 1 1) v) = D.zmod_eq_of_measurable_lem_2 γ (absZmodDef_14 e e' v) := fun γ hγ v => by
    cases v with
    | infty =>
      refine (link γ (Finsupp.single 1 1) hγ (by simp) (Finsupp.support_single_subset.trans (by simp))).trans ?_
      simp [absZmodDef_14]
    | coe s =>
      refine (link γ (Finsupp.single 0 1 + s • Finsupp.single 1 1) hγ (fun e => by simpa using DFunLike.congr_fun e 0)
        (Finsupp.support_add.trans (Finset.union_subset (Finsupp.support_single_subset.trans (by simp))
          (Finsupp.support_smul.trans (Finsupp.support_single_subset.trans (by simp)))))).trans ?_
      simp [absZmodDef_14]
  have := hb.polynomial_rings_mem_of_has_deriv_deriv_lem _ B' _ _ (lin_indep_zmod_prop_lem_8 zero_ne_one) S hS
  simp only [line _ ((ConvexMeasureNs1140.const _).convex_measure_prop_of_measurable_lem_4 hS), line _ (hb.hp.convex_measure_prop_of_measurable_lem_4 hS), line _ (hb.hm.convex_measure_prop_of_measurable_lem_4 hS)] at this
  simpa [absZmodDef_14] using this

theorem ConvexMeasureNs684.zmod_eq_of_measurable_lem (hb : ConvexMeasureNs684 p η l h_step_hyp_14298 h_step_hyp_30060) (h : ConvexMeasureNs1122 p η l) (hS : MeasurableSet S) (c : ℝ≥0)
    {X Y : towerBound → ZMod (p ^ (j + 1))} (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 X Y)) :
    c • zmodZmodDef_196 D η l j X Y ⊞₂ zmodDef_230 D η l j (S.indicator fun _ => l.toNNReal) (zmodDef_28 p) X Y (6 : ZMod p) =
      matrix_linear_le_lem_12 D η l j c (S.indicator h_step_hyp_14298) (mvpoly_poly_coeff_ne_zero_lem 1 6 X Y) ⊞₂ matrix_linear_le_lem_12 D η l j c (S.indicator h_step_hyp_30060) (mvpoly_poly_coeff_ne_zero_lem 1 2 X Y) := by
  have hw : MeasurableSet (coreArithmeticDef_804 η l) := measurableSet_Ioo
  have core_arithmetic_mem_lem_1174 := convex_measure_prop_of_zmod_lem_168 one_ne_zero 6 hE
  have e : mvpoly_poly_coeff_ne_zero_lem (-4) 1 Y (mvpoly_poly_coeff_ne_zero_lem 1 6 X Y) = mvpoly_poly_coeff_ne_zero_lem 1 2 X Y := funext fun ω => by
    simp only [mvpoly_poly_coeff_ne_zero_lem, Equiv.apply_symm_apply]
    congr 1
    module
  have h_eq_hyp_3112 := convex_measure_prop_of_zmod_lem_168 (neg_ne_zero.2 (zmod_ne_zero_lem_140 h)) 1 (core_arithmetic_eq_lem_4472 core_arithmetic_mem_lem_1174)
  rw [e] at h_eq_hyp_3112
  have h_eq_hyp_9048 := core_arithmetic_eq_lem_4472 h_eq_hyp_3112
  obtain ⟨u, u', -⟩ := convex_measure_iff_lem_102.1 h_eq_hyp_9048
  let ω : ℕ → ℝ → ℝ≥0 := fun i => if i < j then convexMeasureDef_566 η l else 0
  have hω : ∀ i, ConvexMeasureNs1140 p (ω i) := fun i => by
    dsimp only [ω]
    split_ifs
    exacts [convex_measure_eq_lem_6614 η l, ConvexMeasureNs1140.const 0]
  have one : ∀ {m : ℕ} {a : ℝ → ℝ≥0}, ConvexMeasureNs1140 p a → ∀ i, ConvexMeasureNs1140 p (if i = m then a else 0) := fun ha i => by
    split_ifs
    exacts [ha, ConvexMeasureNs1140.const 0]
  have convex_measure_ne_zero_lem_166 : ∀ a : ℝ → ℝ≥0, IsConvexMeasureEqZeroPred18 η l j c a = c • ω +
      ((fun i => if i = 0 then a * (1 - convexMeasureDef_566 η l) else 0) + fun i => if i = j then a * convexMeasureDef_566 η l else 0) := fun a => by
    funext i
    rw [IsConvexMeasureEqZeroPred18, add_assoc]
    simp [ω]
  have V : zmodZmodDef_196 D η l j X Y = convexMeasureDef_818 D (j + 1) ω (mvpoly_poly_coeff_ne_zero_lem 1 6 X Y) ⊞₂ convexMeasureDef_818 D (j + 1) ω (mvpoly_poly_coeff_ne_zero_lem 1 2 X Y) := by
    rw [zmodZmodDef_196, convexMeasureDef_670, convex_measure_lt_of_zmod_lem_18 j.le_succ (fun _ => convex_measure_eq_lem_6614 η l) (convex_measure_iff_lem_102.1 hE).1,
      convex_measure_lt_of_zmod_lem_18 j.le_succ (fun _ => convex_measure_eq_lem_6614 η l) (convex_measure_iff_lem_102.1 hE).2.1,
      ← convex_measure_eq_of_zmod_lem_396 D hω hω (fun _ _ _ => le_rfl) hE one_ne_zero 6, convex_measure_eq_lem_5090, convex_measure_eq_lem_5090 (convexMeasureDef_818 D _ ω (mvpoly_poly_coeff_ne_zero_lem 1 6 X Y)),
      ← e, convex_measure_eq_of_zmod_lem_396 D hω hω (fun _ _ _ => le_rfl) (core_arithmetic_eq_lem_4472 core_arithmetic_mem_lem_1174) (neg_ne_zero.2 (zmod_ne_zero_lem_140 h)) 1]
  have p₁ := hb.hp.convex_measure_prop_of_measurable_lem_4 (hS.diff hw)
  have p₂ := hb.hm.convex_measure_prop_of_measurable_lem_4 (hS.diff hw)
  have p₃ := hb.hp.convex_measure_prop_of_measurable_lem_4 (hS.inter hw)
  have p₄ := hb.hm.convex_measure_prop_of_measurable_lem_4 (hS.inter hw)
  have hc : ∀ i, ConvexMeasureNs1140 p ((c • ω) i) := fun i => (hω i).smul c
  have add : ∀ {γ δ : ℕ → ℝ → ℝ≥0}, (∀ i, ConvexMeasureNs1140 p (γ i)) → (∀ i, ConvexMeasureNs1140 p (δ i)) → ∀ i, ConvexMeasureNs1140 p ((γ + δ) i) :=
    fun hγ hδ i => (hγ i).add (hδ i)
  rw [matrix_linear_le_lem_12, matrix_linear_le_lem_12, convex_measure_ne_zero_lem_166, convex_measure_ne_zero_lem_166]
  simp only [convex_measure_eq_lem_7542]
  rw [(convex_measure_eq_lem_4204 D hc hc (add (one p₁) (one p₃)) (add (one p₂) (one p₄)) h_eq_hyp_9048).1,
    (convex_measure_eq_lem_4204 D (one p₁) (one p₂) (one p₃) (one p₄) h_eq_hyp_9048).1,
    (sum_integral_mem_of_zmod_lem_6 hω hω c u).2.1, (sum_integral_mem_of_zmod_lem_6 hω hω c u').2.1, ← convex_measure_eq_lem_5054, ← V,
    convex_measure_eq_lem_2018 D j.succ_pos _ u, convex_measure_eq_lem_2018 D j.succ_pos _ u', convex_measure_eq_lem_2018 D j.lt_succ_self _ u,
    convex_measure_eq_lem_2018 D j.lt_succ_self _ u', zmodDef_230, (convex_measure_eq_lem_7542 _ _).1, (convex_measure_eq_lem_7542 _ _).2,
    hb.zmod_eq_of_measurable_lem_2 D (hS.diff hw) (combinatorics_graph_subset_lem_4 hE j.succ_pos), hb.zmod_eq_of_measurable_lem_2 D (hS.inter hw) (combinatorics_graph_subset_lem_4 hE j.lt_succ_self),
    convex_measure_eq_of_zmod_lem_366 _ _ _ _ j.succ_pos, convex_measure_eq_of_zmod_lem_366 _ _ _ _ j.succ_pos, convex_measure_eq_of_zmod_lem_366 _ _ _ _ j.lt_succ_self, convex_measure_eq_of_zmod_lem_366 _ _ _ _ j.lt_succ_self]
  rfl

end PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs878
