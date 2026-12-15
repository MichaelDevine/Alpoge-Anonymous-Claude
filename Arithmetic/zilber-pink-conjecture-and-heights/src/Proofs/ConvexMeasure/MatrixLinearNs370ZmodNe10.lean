module

public import Proofs.ConvexMeasure.CoreArithmeticNs488ProdConvexMeasure624

namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
export _root_.PlacedTensorLiouville.MatrixLinearNs370 (matrix_linear_prop_of_zmod_lem_22)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs878
open _root_.PlacedTensorLiouville _root_.PlacedTensorLiouville.MatrixLinearNs370 _root_.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs878

open CoreArithmeticNs3666 CoreArithmeticNs176

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} {j : ℕ} {η l : ℝ}

theorem zmod_ne_lem_10 (h : ConvexMeasureNs1122 p η l) {a b : ℕ} (ha : a < 7) (hb : b < 7) (hab : a ≠ b) :
    (a : ZMod p) ≠ b := fun e =>
  hab (((ZMod.natCast_eq_natCast_iff a b p).1 e).eq_of_lt_of_lt (ha.trans_le h.val_fld_5902)
    (hb.trans_le h.val_fld_5902))

private theorem combinatoricsGraphDef_36 (h : ConvexMeasureNs1122 p η l) {a b : ℕ} (ha : a < 7 := by norm_num)
    (hb : b < 7 := by norm_num) (hab : a ≠ b := by norm_num) : (a : ZMod p) ≠ b :=
  zmod_ne_lem_10 h ha hb hab

theorem card_zmod_ne_lem_8 (h : ConvexMeasureNs1122 p η l) : (zmodDef_28 p).card = 3 := by
  rw [zmodDef_28, Finset.card_map]
  exact Finset.card_eq_three.2 ⟨0, 2, 3, by exact_mod_cast combinatoricsGraphDef_36 h (a := 0) (b := 2),
    by exact_mod_cast combinatoricsGraphDef_36 h (a := 0) (b := 3), by exact_mod_cast combinatoricsGraphDef_36 h (a := 2) (b := 3), rfl⟩

theorem zmod_ne_zero_lem_44 (h : ConvexMeasureNs1122 p η l) : ((6 : ZMod p) : OnePoint (ZMod p)) ∉ zmodDef_28 p := by
  simp only [zmodDef_28, Finset.mem_map, Finset.mem_insert, Finset.mem_singleton]
  rintro ⟨x, hx | hx | hx, h_le_hyp_4202⟩ <;> subst hx <;> have := OnePoint.coe_injective h_le_hyp_4202
  · exact (combinatoricsGraphDef_36 h (a := 0) (b := 6)) (by exact_mod_cast this)
  · exact (combinatoricsGraphDef_36 h (a := 2) (b := 6)) (by exact_mod_cast this)
  · exact (combinatoricsGraphDef_36 h (a := 3) (b := 6)) (by exact_mod_cast this)

theorem zmod_ne_zero_lem_140 (h : ConvexMeasureNs1122 p η l) : (4 : ZMod p) ≠ 0 := by exact_mod_cast combinatoricsGraphDef_36 h (a := 4) (b := 0)

theorem lin_indep_zmod_prop_lem_8 {a b : ℕ} (h : a ≠ b) :
    LinearIndependent (ZMod p) ![(Finsupp.single a 1 : ArtinGaloisStruct14 p), Finsupp.single b 1] := by
  refine LinearIndependent.pair_iff.2 fun s t hst => ?_
  have ha := DFunLike.congr_fun hst a
  have hb := DFunLike.congr_fun hst b
  simp [h, h.symm] at ha hb
  exact ⟨ha, hb⟩

def primeCardDef (p : ℕ) (l : ℝ) : ℝ≥0 := ((zmodDef_28 p).card : ℝ≥0) * l.toNNReal

omit [Fact p.Prime] in
theorem prime_eq_lem_262 (h : ConvexMeasureNs1122 p η l) : (matrixLinearDef_20 η l : ℝ) = l * (2 - η / 2) :=
  Real.coe_toNNReal _ (mul_nonneg (by linarith [h.sum_le_lem_8]) (by linarith [h.val_fld_1200]))

omit [Fact p.Prime] in
theorem convex_measure_eq_lem_292 (h : ConvexMeasureNs1122 p η l) : (PolynomialRingsNs1156 η l : ℝ) = l * (1 + η / 2) :=
  Real.coe_toNNReal _ (mul_nonneg (by linarith [h.sum_le_lem_8]) (by linarith [h.val_fld_3528]))

theorem prime_eq_lem_186 (h : ConvexMeasureNs1122 p η l) : primeCardDef p l = PolynomialRingsNs1156 η l + matrixLinearDef_20 η l := by
  apply NNReal.eq
  rw [NNReal.coe_add, prime_eq_lem_262 h, convex_measure_eq_lem_292 h, primeCardDef, card_zmod_ne_lem_8 h]
  push_cast
  rw [Real.coe_toNNReal _ (by linarith [h.sum_le_lem_8])]
  ring

structure ConvexMeasureNs684 (p : ℕ) [Fact p.Prime] (η l : ℝ) (h_step_hyp_14298 h_step_hyp_30060 : ℝ → ℝ≥0) : Prop where
  hp : ConvexMeasureNs1140 p h_step_hyp_14298
  hm : ConvexMeasureNs1140 p h_step_hyp_30060
  val : ∀ μ ∈ Set.Ico (1 : ℝ) p, h_step_hyp_30060 μ ≤ matrixLinearDef_20 η l ∧ h_step_hyp_14298 μ - matrixLinearDef_20 η l = IsSuppAbsLePred η l μ
  polynomial_rings_mem_of_has_deriv_deriv_lem : ∀ (M : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)) (B : ConvexMeasureNs198 p M) (d d' : ArtinGaloisStruct14 p),
    LinearIndependent (ZMod p) ![d, d'] → ∀ S : Set ℝ, MeasurableSet S →
      zmodDef_6 p (zmodDef_28 p) (fun v => B.F (S.indicator fun _ => l.toNNReal) (absZmodDef_44 p d d' v))
          (6 : ZMod p) =
        B.F (S.indicator h_step_hyp_14298) (absZmodDef_44 p d d' (6 : ZMod p)) ⊞₂
          B.F (S.indicator h_step_hyp_30060) (absZmodDef_44 p d d' (2 : ZMod p))

theorem convex_measure_exists_lem_450 (h : ConvexMeasureNs1122 p η l) : ∃ h_step_hyp_14298 h_step_hyp_30060, ConvexMeasureNs684 p η l h_step_hyp_14298 h_step_hyp_30060 := by
  obtain ⟨h_step_hyp_14298, h_step_hyp_30060, hp, hm, core_arithmetic_eq_lem_15176, hc⟩ := measurable_zmod_eq_of_lin_indep_lem h
  exact ⟨h_step_hyp_14298, h_step_hyp_30060, hp, hm, fun μ hμ => ⟨(core_arithmetic_eq_lem_15176 μ hμ).1, (core_arithmetic_eq_lem_15176 μ hμ).2.1⟩, hc⟩

theorem convex_measure_eq_lem_7542 (S : Set ℝ) (γ : ℝ → ℝ≥0) :
    S.indicator γ * convexMeasureDef_566 η l = (S ∩ coreArithmeticDef_804 η l).indicator γ ∧
      S.indicator γ * (1 - convexMeasureDef_566 η l) = (S \ coreArithmeticDef_804 η l).indicator γ := by
  constructor <;> funext x <;> by_cases hS : x ∈ S <;> by_cases hW : x ∈ coreArithmeticDef_804 η l <;>
    simp [convexMeasureDef_566, hS, hW]

variable {h_step_hyp_14298 h_step_hyp_30060 : ℝ → ℝ≥0} {S : Set ℝ}

private theorem convex_measure_eq_zero_lem_1050 (h : ConvexMeasureNs1122 p η l) {μ : ℝ} (hw : μ ∉ coreArithmeticDef_804 η l) : IsSuppAbsLePred η l μ = 0 := by
  by_contra ne
  exact hw ((h.convex_measure_le_lem_36 μ).2.1 (pos_iff_ne_zero.2 ne))

theorem ConvexMeasureNs684.nat_deg_exists_lem_2 (hb : ConvexMeasureNs684 p η l h_step_hyp_14298 h_step_hyp_30060) (h : ConvexMeasureNs1122 p η l) (hA : coreArithmeticDef_804 η l ⊆ S)
    {i : ℕ} (hi : i < j + 1) {μ : ℝ} (hμ : μ ∈ Set.Ico (1 : ℝ) p) :
    IsConvexMeasureEqZeroPred18 η l j (primeCardDef p l) (S.indicator h_step_hyp_14298) i μ - matrixLinearDef_20 η l =
        IsConvexMeasureEqZeroPred18 η l j (PolynomialRingsNs1156 η l) (IsSuppAbsLePred η l) i μ ∧
      IsConvexMeasureEqZeroPred18 η l j (primeCardDef p l) (S.indicator h_step_hyp_30060) i μ - matrixLinearDef_20 η l =
        IsConvexMeasureEqZeroPred18 η l j (PolynomialRingsNs1156 η l) 0 i μ := by
  obtain ⟨hm, hp⟩ := hb.val μ hμ
  have h3 : primeCardDef p l - matrixLinearDef_20 η l = PolynomialRingsNs1156 η l := by rw [prime_eq_lem_186 h, add_tsub_cancel_right]
  simp only [IsConvexMeasureEqZeroPred18, Pi.add_apply]
  by_cases hw : μ ∈ coreArithmeticDef_804 η l
  · have hS : μ ∈ S := hA hw
    have hm0 : h_step_hyp_30060 μ - matrixLinearDef_20 η l = 0 := tsub_eq_zero_of_le hm
    have o : convexMeasureDef_566 η l μ = 1 := by simp [convexMeasureDef_566, hw]
    split_ifs <;> simp_all <;> omega
  · have mvpolyPolyIdealDef_138 := convex_measure_eq_zero_lem_1050 h hw
    have gp : h_step_hyp_14298 μ ≤ matrixLinearDef_20 η l := by rw [← tsub_eq_zero_iff_le, hp, mvpolyPolyIdealDef_138]
    have ind : ∀ γ : ℝ → ℝ≥0, γ μ ≤ matrixLinearDef_20 η l → S.indicator γ μ - matrixLinearDef_20 η l = 0 := fun γ hγ =>
      tsub_eq_zero_of_le ((Set.indicator_le_self' (fun _ _ => bot_le) μ).trans hγ)
    have o : convexMeasureDef_566 η l μ = 0 := by simp [convexMeasureDef_566, hw]
    split_ifs <;> simp [o, ind _ gp, ind _ hm, mvpolyPolyIdealDef_138]

theorem ConvexMeasureNs684.convex_measure_eq_lem_150 (hb : ConvexMeasureNs684 p η l h_step_hyp_14298 h_step_hyp_30060) (h : ConvexMeasureNs1122 p η l)
    (hA : coreArithmeticDef_804 η l ⊆ S) {μ : ℝ} (hμ : μ ∈ Set.Ico (1 : ℝ) p) :
    (S.indicator h_step_hyp_14298 μ * IsSuppAbsLePred η l μ : ℝ) = IsSuppAbsLePred η l μ * IsSuppAbsLePred η l μ + matrixLinearDef_20 η l * IsSuppAbsLePred η l μ := by
  obtain ⟨-, hp⟩ := hb.val μ hμ
  by_cases hw : μ ∈ coreArithmeticDef_804 η l
  · have pos : 0 < IsSuppAbsLePred η l μ := (h.convex_measure_le_lem_36 μ).2.2 hw
    have e : h_step_hyp_14298 μ = IsSuppAbsLePred η l μ + matrixLinearDef_20 η l := by
      rw [← hp]
      exact (tsub_add_cancel_of_le (tsub_pos_iff_lt.1 (hp ▸ pos)).le).symm
    rw [Set.indicator_of_mem (hA hw), e]
    push_cast
    ring
  · simp [convex_measure_eq_zero_lem_1050 h hw]

private theorem convex_measure_prop_lem_910 {γ : ℝ → ℝ≥0} (hγ : ConvexMeasureNs1140 p γ) (c : Prop) [Decidable c] :
    ConvexMeasureNs1140 p (if c then γ else 0) := by
  split_ifs
  exacts [hγ, ConvexMeasureNs1140.const 0]

variable [W.IsDense] (D : ConvexMeasureNs90 W)

omit [W.IsDense] in
private theorem matrix_linear_eq_of_lin_indep_submodule_lem_22 (D : ConvexMeasureNs90 W) {e e' : towerBound → ZMod p} (he : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 e e')) :
    ∃ g : convexMeasureDef_312, ∀ γ, ConvexMeasureNs1140 p γ → ∀ v, D.zmod_eq_of_measurable_lem_2 γ (absZmodDef_14 e e' v) =
      g • (D.B (.refl ℕ)).F γ (absZmodDef_44 p (Finsupp.single 0 1) (Finsupp.single 1 1) v) := by
  have hc : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (artinGaloisDef_50 p 0) (artinGaloisDef_50 p 1)) :=
    (convex_measure_eq_lem_5760 (Fact.out : p.Prime).two_le (Fin.valEmbedding (n := 2))).comp
      (convex_measure_eq_lem_4216 (finTwoArrowEquiv (ZMod p)))
  obtain ⟨g, hg⟩ := conj' hc.1 he.1 fun c => (hc.2 c).trans (he.2 c).symm
  obtain rfl : convex_measure_eq_lem_1760 g (artinGaloisDef_50 p 0) = e := funext fun ω => congrArg Prod.fst (congrFun hg ω)
  obtain rfl : convex_measure_eq_lem_1760 g (artinGaloisDef_50 p 1) = e' := funext fun ω => congrArg Prod.snd (congrFun hg ω)
  refine ⟨g, fun γ hγ v => ?_⟩
  have line : sum_eq_lem_32 p (.refl ℕ) (absZmodDef_44 p (Finsupp.single 0 1) (Finsupp.single 1 1) v) =
      absZmodDef_14 (artinGaloisDef_50 p 0) (artinGaloisDef_50 p 1) v := by
    cases v with
    | infty => exact matrix_linear_eq_lem_716 _ 1
    | coe s =>
      simp only [absZmodDef_44, absZmodDef_14, zmod_eq_lem_1160, norm_eq_lem_112, matrix_linear_eq_lem_716, ZMod.natCast_zmod_val]; rfl
  have ne : absZmodDef_44 p (Finsupp.single 0 1 : ArtinGaloisStruct14 p) (Finsupp.single 1 1) v ≠ 0 := by
    cases v with
    | infty => simp [absZmodDef_44]
    | coe s => exact fun h => by simpa [absZmodDef_44] using DFunLike.congr_fun h 0
  rw [D.link _ γ _ hγ ne, line, D.eqv γ hγ g _ (convex_measure_iff_lem_102.1 (matrix_linear_prop_of_zmod_lem_22 hc v).1).1]
  cases v <;> rfl

private theorem zmod_eq_lem_560 {e e' : towerBound → ZMod p} (c : ZMod p) :
    absZmodDef_14 e e' (c : OnePoint (ZMod p)) = fun ω => 1 * e ω + c * e' ω :=
  funext fun ω => by simp [absZmodDef_14]

theorem ConvexMeasureNs684.zmod_eq_of_measurable_lem_2 (hb : ConvexMeasureNs684 p η l h_step_hyp_14298 h_step_hyp_30060) (hS : MeasurableSet S)
    {e e' : towerBound → ZMod p} (he : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 e e')) :
    zmodDef_6 p (zmodDef_28 p) (fun v => D.zmod_eq_of_measurable_lem_2 (S.indicator fun _ => l.toNNReal) (absZmodDef_14 e e' v))
        (6 : ZMod p) =
      D.zmod_eq_of_measurable_lem_2 (S.indicator h_step_hyp_14298) (fun ω => 1 * e ω + 6 * e' ω) ⊞₂
        D.zmod_eq_of_measurable_lem_2 (S.indicator h_step_hyp_30060) fun ω => 1 * e ω + 2 * e' ω := by
  have hl : ConvexMeasureNs1140 p (S.indicator fun _ => l.toNNReal) := (ConvexMeasureNs1140.const _).convex_measure_prop_of_measurable_lem_4 hS
  obtain ⟨g, hg⟩ := matrix_linear_eq_of_lin_indep_submodule_lem_22 D he
  have key := hb.polynomial_rings_mem_of_has_deriv_deriv_lem W.M (D.B (.refl ℕ)) _ _
    (lin_indep_zmod_prop_lem_8 (p := p) (a := 0) (b := 1) (by norm_num)) S hS
  rw [funext (hg _ hl), ← abs_mem_of_zmod_lem_2, key, convex_measure_eq_lem_3814,
    ← hg _ (hb.hp.convex_measure_prop_of_measurable_lem_4 hS), ← hg _ (hb.hm.convex_measure_prop_of_measurable_lem_4 hS), zmod_eq_lem_560, zmod_eq_lem_560]

theorem ConvexMeasureNs684.zmod_eq_of_measurable_lem (hb : ConvexMeasureNs684 p η l h_step_hyp_14298 h_step_hyp_30060) (h : ConvexMeasureNs1122 p η l)
    (hS : MeasurableSet S) (c : ℝ≥0) {X Y : towerBound → ZMod (p ^ (j + 1))} (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 X Y)) :
    c • zmodZmodDef_196 D η l j X Y ⊞₂
        zmodDef_230 D η l j (S.indicator fun _ => l.toNNReal) (zmodDef_28 p) X Y (6 : ZMod p) =
      matrix_linear_le_lem_12 D η l j c (S.indicator h_step_hyp_14298) (mvpoly_poly_coeff_ne_zero_lem 1 6 X Y) ⊞₂ matrix_linear_le_lem_12 D η l j c (S.indicator h_step_hyp_30060) (mvpoly_poly_coeff_ne_zero_lem 1 2 X Y) := by
  obtain ⟨hX, hY, -⟩ := convex_measure_iff_lem_102.1 hE
  have val_fld_1154 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (mvpoly_poly_coeff_ne_zero_lem 1 2 X Y) Y) := convex_measure_prop_of_zmod_lem_168 one_ne_zero 2 hE
  have eA : mvpoly_poly_coeff_ne_zero_lem 1 6 X Y = mvpoly_poly_coeff_ne_zero_lem 4 1 Y (mvpoly_poly_coeff_ne_zero_lem 1 2 X Y) := funext fun ω => by
    simp only [mvpoly_poly_coeff_ne_zero_lem, Equiv.apply_symm_apply]
    congr 1
    funext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hAB : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (mvpoly_poly_coeff_ne_zero_lem 1 6 X Y) (mvpoly_poly_coeff_ne_zero_lem 1 2 X Y)) := eA ▸ convex_measure_prop_of_zmod_lem_168 (zmod_ne_zero_lem_140 h) 1 (core_arithmetic_eq_lem_4472 val_fld_1154)
  obtain ⟨hA, hB, -⟩ := convex_measure_iff_lem_102.1 hAB
  have matrix_linear_eq_lem_696 : ConvexMeasureNs1140 p (1 - convexMeasureDef_566 η l) := (ConvexMeasureNs1140.const 1).core_arithmetic_prop_lem_12 (convex_measure_eq_lem_6614 (p := p) η l).1
  set lo := fun i => if i < j then c • convexMeasureDef_566 η l else 0 with hlo
  have low : ∀ i, ConvexMeasureNs1140 p (lo i) := fun i => convex_measure_prop_lem_910 ((convex_measure_eq_lem_6614 η l).smul c) _
  have h_step_hyp_36356 : ∀ i, ConvexMeasureNs1140 p (if i < j then convexMeasureDef_566 η l else 0) := fun i =>
    convex_measure_prop_lem_910 (convex_measure_eq_lem_6614 η l) _
  have h_step_hyp_15594 : c • zmodZmodDef_196 D η l j X Y =
      convexMeasureDef_818 D (j + 1) lo (mvpoly_poly_coeff_ne_zero_lem 1 6 X Y) ⊞₂ convexMeasureDef_818 D (j + 1) lo (mvpoly_poly_coeff_ne_zero_lem 1 2 X Y) := by
    rw [zmodZmodDef_196, convexMeasureDef_670, convex_measure_lt_of_zmod_lem_18 j.le_succ (fun _ => convex_measure_eq_lem_6614 η l) hX,
      convex_measure_lt_of_zmod_lem_18 j.le_succ (fun _ => convex_measure_eq_lem_6614 η l) hY, convex_measure_eq_lem_5054,
      ← (sum_integral_mem_of_zmod_lem_6 (D := D) h_step_hyp_36356 h_step_hyp_36356 c hX).2.1, ← (sum_integral_mem_of_zmod_lem_6 (D := D) h_step_hyp_36356 h_step_hyp_36356 c hY).2.1]
    have e : (c • fun i => if i < j then convexMeasureDef_566 η l else 0) = lo :=
      funext fun i => by by_cases hi : i < j <;> simp [hlo, hi]
    rw [e, eA, convex_measure_eq_of_zmod_lem_396 D low low (fun _ _ _ => le_rfl) (core_arithmetic_eq_lem_4472 val_fld_1154) (zmod_ne_zero_lem_140 h) 1,
      convex_measure_eq_lem_5090 (convexMeasureDef_818 D (j + 1) lo Y),
      convex_measure_eq_of_zmod_lem_396 D low low (fun _ _ _ => le_rfl) hE one_ne_zero 2]
  have q0 : ∀ {γ}, ConvexMeasureNs1140 p γ → ∀ i, ConvexMeasureNs1140 p (if i = 0 then γ * (1 - convexMeasureDef_566 η l) else 0) :=
    fun hγ _ => convex_measure_prop_lem_910 (hγ.mul matrix_linear_eq_lem_696) _
  have matrix_linear_exists_lem_1350 : ∀ {γ}, ConvexMeasureNs1140 p γ → ∀ i, ConvexMeasureNs1140 p (if i = j then γ * convexMeasureDef_566 η l else 0) :=
    fun hγ _ => convex_measure_prop_lem_910 (hγ.mul (convex_measure_eq_lem_6614 η l)) _
  have e : ∀ γ, IsConvexMeasureEqZeroPred18 η l j c γ = lo + ((fun i => if i = 0 then γ * (1 - convexMeasureDef_566 η l) else 0) +
      fun i => if i = j then γ * convexMeasureDef_566 η l else 0) := fun _ => add_assoc _ _ _
  have hp := hb.hp.convex_measure_prop_of_measurable_lem_4 hS
  have hm := hb.hm.convex_measure_prop_of_measurable_lem_4 hS
  have d : ∀ (c' : ZMod p) i, i < j + 1 →
      (fun ω => 1 * (zmodZmodDef_58 p i ∘ X) ω + c' * (zmodZmodDef_58 p i ∘ Y) ω) = zmodZmodDef_58 p i ∘ mvpoly_poly_coeff_ne_zero_lem 1 c' X Y :=
    fun c' i hi => (convex_measure_eq_of_zmod_lem_366 1 c' X Y hi).symm
  rw [matrix_linear_le_lem_12, matrix_linear_le_lem_12, e, e, (convex_measure_eq_lem_4204 D (δ := _ + _) (δ' := _ + _) low low (fun i => (q0 hp i).add (matrix_linear_exists_lem_1350 hp i))
      (fun i => (q0 hm i).add (matrix_linear_exists_lem_1350 hm i)) hAB).1, (convex_measure_eq_lem_4204 D (q0 hp) (q0 hm) (matrix_linear_exists_lem_1350 hp) (matrix_linear_exists_lem_1350 hm) hAB).1,
    convex_measure_eq_lem_2018 D j.succ_pos _ hA, convex_measure_eq_lem_2018 D j.succ_pos _ hB,
    convex_measure_eq_lem_2018 D j.lt_succ_self _ hA, convex_measure_eq_lem_2018 D j.lt_succ_self _ hB, h_step_hyp_15594, zmodDef_230,
    (convex_measure_eq_lem_7542 S _).1, (convex_measure_eq_lem_7542 S _).2,
    hb.zmod_eq_of_measurable_lem_2 D (S := S \ coreArithmeticDef_804 η l) (hS.diff measurableSet_Ioo) (combinatorics_graph_subset_lem_4 hE j.succ_pos),
    hb.zmod_eq_of_measurable_lem_2 D (S := S ∩ coreArithmeticDef_804 η l) (hS.inter measurableSet_Ioo) (combinatorics_graph_subset_lem_4 hE j.lt_succ_self),
    d 6 0 j.succ_pos,
    d 2 0 j.succ_pos, d 6 j j.lt_succ_self, d 2 j j.lt_succ_self,
    (convex_measure_eq_lem_7542 S h_step_hyp_14298).1, (convex_measure_eq_lem_7542 S h_step_hyp_14298).2, (convex_measure_eq_lem_7542 S h_step_hyp_30060).1,
    (convex_measure_eq_lem_7542 S h_step_hyp_30060).2]

end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs878
