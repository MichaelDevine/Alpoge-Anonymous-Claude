module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureMeasurablePart2
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureEqPart57
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureNs2250
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureDvd
public import Proofs.ConvexMeasure.IndepFramesSurjective
public import Proofs.MatrixLinear.MatrixLinearNs370ConjPart3
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ArtinGaloisLe

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree.Cone.ConvexMeasureNs2132
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs2026

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (S : WittSubspaceNs1120 D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : towerBound → ZMod (p ^ n)} {a c : ℕ → ℝ → ℝ≥0} {θ : ℝ≥0}

omit [W.IsDense] in
theorem ConvexMeasureNs2250.matrix_linear_prop_of_lin_indep_zmod_lem_2 {v : OnePoint (ZMod p)} {L L' : towerBound → ZMod (p ^ n)} (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂))
    (hF : ConvexMeasureNs2250 E₁ E₂ v L L') : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 L L') := by
  obtain ⟨g, hg, rfl, rfl, -⟩ := hF
  refine MatrixLinearNs1134.convex_measure_eq_lem_3554 hE fun ω ω' => ?_
  constructor
  · intro h
    simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq] at h ⊢
    simp [matrix_linear_prop_of_mvpoly_poly_lem_16, Fin.sum_univ_two, h.1, h.2]
  · intro h
    simp only [mvpoly_poly_eq_lem_28, matrix_linear_prop_of_mvpoly_poly_lem_16, Fin.sum_univ_two, Prod.mk.injEq, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons] at h ⊢
    have hx : g.mulVec ![E₁ ω, E₂ ω] = g.mulVec ![E₁ ω', E₂ ω'] := by
      ext i
      fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h.1, h.2]
    have h2 := congrArg (fun x => g⁻¹.mulVec x) hx
    simp only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul g hg, Matrix.one_mulVec] at h2
    exact ⟨by simpa using congrFun h2 0, by simpa using congrFun h2 1⟩

theorem convex_measure_le_of_measurable_card_lem_2 (hW : IsConvexMeasureIffPred8) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ matrix_linear_eq_lem_80 p) {m : ℕ} (hm : m < n)
    (hk : 3 ≤ N.card) (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂)) {v : OnePoint (ZMod p)} (core_arithmetic_eq_lem_15176 : v ∉ N) (θ : ℝ≥0) (hθ : θ ≤ 1) :
    θ * norm_integral_eq_of_measurable_lem (zmodDef_20 S n N U m E₁ E₂) ^ 2 ≤
      ConvexMeasureNs1422.convex_measure_le_lem_46 (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p v)
        (θ • zmodDef_164 S n (IsConvexMeasureLtPred24 U m (N.card : ℝ≥0)⁻¹) (IsZmodLtPred2 U m (N.card : ℝ≥0)⁻¹) E₁ E₂ v)
        (zmodDef_20 S n N U m E₁ E₂) := by
  classical
  rcases eq_or_ne θ 0 with rfl | h_ne_zero_hyp_2022
  · simp [ConvexMeasureNs1422.convex_measure_eq_zero_lem_968]
  set u := zmodDef_164 S n (IsConvexMeasureLtPred24 U m (N.card : ℝ≥0)⁻¹) (IsZmodLtPred2 U m (N.card : ℝ≥0)⁻¹) E₁ E₂ v with h_step_hyp_42056
  set Φ' : OnePoint (AlgClosureLoc6 p) → W.M.F := fun w => zmodDef_164 S n (IsPrimeZmodLtPred4 (m + 1) (artinGaloisDef_1432 U)) (IsPrimeZmodLtPred4 m (artinGaloisDef_1432 U)) E₁ E₂
    (Function.invFun (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p) w) with h_step_hyp_48670
  set H := submoduleDef p (N.map (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p)) Φ' with h_step_hyp_47006
  have hξ : zmodDef_20 S n N U m E₁ E₂ = (N.card : ℝ≥0)⁻¹ • H := rfl
  have core_arithmetic_exists_lem_758 : (N.card : ℝ≥0) ≠ 0 := by exact_mod_cast (show N.card ≠ 0 by omega)
  have h2 : 2 ≤ (N.map (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p)).card := by rw [Finset.card_map]; omega
  have hs : linear_recurrence_le_lem (K := AlgClosureLoc6 p) p v ∉ N.map (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p) := by
    rw [Finset.mem_map' ]; exact core_arithmetic_eq_lem_15176
  have hle : (N.card : ℝ) ≤ ((N.card / θ : ℝ≥0) : ℝ) := by
    rw [NNReal.coe_div]
    exact le_div_self (by positivity) (by positivity) (by exact_mod_cast hθ)
  have h_step_hyp_30254 : ((N.map (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p)).card : ℝ) - 2 ≤ ((N.card / θ : ℝ≥0) : ℝ) := by
    rw [Finset.card_map]; linarith
  have h0 : (N.card : ℝ≥0) / θ ≠ 0 := div_ne_zero core_arithmetic_exists_lem_758 h_ne_zero_hyp_2022
  have hct := convex_measure_le_of_card_lem p (N.map (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p)) Φ' h2 hs ((N.card : ℝ≥0) / θ) h_step_hyp_30254 h0
    (zmodDef_20 S n N U m E₁ E₂)
  have h_step_hyp_26934 : convexMeasureDef_844 p (N.map (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p)) Φ' (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p v) =
      (N.card : ℝ≥0) • u := card_eq_of_measurable_lem_2 S hW hU hUI hm hk hE v
  have e1 : ((N.card : ℝ≥0) / θ)⁻¹ • ((N.card : ℝ≥0) • u) = θ • u := by
    rw [smul_smul, inv_div, div_mul_cancel₀ _ core_arithmetic_exists_lem_758]
  rw [h_step_hyp_26934, e1] at hct
  refine le_trans (le_of_eq ?_) hct
  rw [hξ, convex_measure_eq_lem_5064, convex_measure_eq_zero_lem_266, convex_measure_eq_lem_6884]
  have h_le_hyp_5810 : (0 : ℝ) < N.card := by exact_mod_cast (show 0 < N.card by omega)
  have h_norm_le_hyp_48 : (0 : ℝ) < θ := by exact_mod_cast pos_iff_ne_zero.mpr h_ne_zero_hyp_2022
  push_cast
  field_simp
  ring

theorem card_le_of_measurable_lem (hW : IsConvexMeasureIffPred8) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ matrix_linear_eq_lem_80 p) {m : ℕ} (hm : m < n)
    (hk : 3 ≤ N.card) (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂)) (v : OnePoint (ZMod p)) :
    dist (zmodDef_164 S n (IsConvexMeasureLtPred24 U m (N.card : ℝ≥0)⁻¹) (IsZmodLtPred2 U m (N.card : ℝ≥0)⁻¹) E₁ E₂ v)
        (zmodDef_164 S n (IsPrimeZmodLtPred4 (m + 1) (artinGaloisDef_1432 U)) (IsPrimeZmodLtPred4 m (artinGaloisDef_1432 U)) E₁ E₂ v) ≤
      2 * (N.card : ℝ)⁻¹ * √(primeIntegralPrimeDef p (artinGaloisDef_1432 U) (artinGaloisDef_1432 U)) := by
  have hε : (N.card : ℝ≥0)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (show 1 ≤ N.card by omega))
  have hb := convex_measure_prop_of_measurable_lem_18 (n := n) hW hU hUI (j := m + 1) (by omega)
  have he := convex_measure_prop_of_measurable_lem_18 (n := n) hW hU hUI (j := m) (by omega)
  have h_step_hyp_24618 := convex_measure_prop_of_measurable_lem_122 hW hU hUI hm (N.card : ℝ≥0)⁻¹
  have h_step_hyp_49208 := convex_measure_prop_of_measurable_lem_40 hW hU hUI hm hε
  have hl := (matrix_linear_prop_of_zmod_lem_22 (p := p) hE v).1
  have h1 : MatrixLinearNs1134 (absZmodDef_14 E₁ E₂ v) := MatrixLinearNs1134.computable_eq_lem_10 hl
  have h2 : MatrixLinearNs1134 (absZmodDef_26 E₁ E₂ v) := MatrixLinearNs1134.snd hl
  have h_le_hyp_5262 : 0 ≤ primeIntegralPrimeDef p (artinGaloisDef_1432 U) (artinGaloisDef_1432 U) := integral_nonneg fun μ => by positivity
  have hε0 : (0 : ℝ) ≤ ((N.card : ℝ≥0)⁻¹ : ℝ≥0) := NNReal.coe_nonneg _
  have key : ∀ {x y : W.M.F}, dist x y ^ 2 = (((N.card : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) ^ 2 * primeIntegralPrimeDef p (artinGaloisDef_1432 U) (artinGaloisDef_1432 U) →
      dist x y ≤ (N.card : ℝ)⁻¹ * √(primeIntegralPrimeDef p (artinGaloisDef_1432 U) (artinGaloisDef_1432 U)) := by
    intro x y h
    rw [← Real.sqrt_sq dist_nonneg, h, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hε0]
    push_cast
    exact le_rfl
  unfold zmodDef_164 convexMeasureDef_462
  refine (CoreArithmeticNs3666.convex_measure_eq_lem_7224 _ _ _ _).trans ?_
  have d1 := key (by rw [convex_measure_eq_lem_4504 S h_step_hyp_24618 hb h1, convex_measure_eq_lem_1660 hUI hm hε])
  have d2 := key (by rw [convex_measure_eq_lem_4504 S h_step_hyp_49208 he h2, convex_measure_eq_lem_7546 hUI hm])
  linarith


theorem convex_measure_le_of_measurable_lem_52 (hW : IsConvexMeasureIffPred8) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ matrix_linear_eq_lem_80 p) {m : ℕ} (hm : m < n)
    (hk : 3 ≤ N.card) (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂)) {v : OnePoint (ZMod p)} {L L' : towerBound → ZMod (p ^ n)} (hF : ConvexMeasureNs2250 E₁ E₂ v L L')
    (ha : ConvexMeasureNs1910 n a) (hc : ConvexMeasureNs1910 n c) (hac : ∀ i, ∀ μ ∈ matrix_linear_eq_lem_80 p, c i μ ≤ a i μ ∧ a (i + 1) μ ≤ c i μ)
    (hθ : θ ≤ 1) (h_le_hyp_3642 : ∀ μ ∈ U, θ * μ.toNNReal ≤ a m μ - c m μ) :
    primeZmodDef_20 S n a L ⊞₂ primeZmodDef_20 S n c L' =
      θ • zmodDef_164 S n (IsPrimeZmodLtPred4 (m + 1) (artinGaloisDef_1432 U)) (IsPrimeZmodLtPred4 m (artinGaloisDef_1432 U)) E₁ E₂ v ⊞₂
        (primeZmodDef_20 S n (fun i μ => a i μ - θ * IsPrimeZmodLtPred4 (m + 1) (artinGaloisDef_1432 U) i μ) L ⊞₂
          primeZmodDef_20 S n (fun i μ => c i μ - θ * IsPrimeZmodLtPred4 m (artinGaloisDef_1432 U) i μ) L') := by
  classical
  have h_finrank_le_hyp_46 := ConvexMeasureNs2250.matrix_linear_prop_of_lin_indep_zmod_lem_2 hE hF
  have hL : MatrixLinearNs1134 L := MatrixLinearNs1134.computable_eq_lem_10 h_finrank_le_hyp_46
  have hL' : MatrixLinearNs1134 L' := MatrixLinearNs1134.snd h_finrank_le_hyp_46
  have hi : Indep L L' := MatrixLinearNs1134.mvpoly_poly_val_le_lem h_finrank_le_hyp_46
  have hb := convex_measure_prop_of_measurable_lem_18 (n := n) hW hU hUI (j := m + 1) (by omega)
  have he := convex_measure_prop_of_measurable_lem_18 (n := n) hW hU hUI (j := m) (by omega)
  have hint : ∀ i, ∀ μ ∈ matrix_linear_eq_lem_80 p, IsPrimeZmodLtPred4 m (artinGaloisDef_1432 U) i μ ≤ IsPrimeZmodLtPred4 (m + 1) (artinGaloisDef_1432 U) i μ ∧
      IsPrimeZmodLtPred4 (m + 1) (artinGaloisDef_1432 U) (i + 1) μ ≤ IsPrimeZmodLtPred4 m (artinGaloisDef_1432 U) i μ := by
    intro i μ _
    simp only [IsPrimeZmodLtPred4]
    constructor <;> split_ifs <;> first | exact le_rfl | exact zero_le | omega
  have ha' := convex_measure_eq_of_measurable_lem_152 hW hU hUI hm ha hac h_le_hyp_3642
  have hc' := convex_measure_eq_of_measurable_lem_82 hW hU hUI hm hc hac h_le_hyp_3642
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 : ∀ {j : ℕ}, ConvexMeasureNs1910 n (IsPrimeZmodLtPred4 j (artinGaloisDef_1432 U)) → ConvexMeasureNs1910 n (θ • IsPrimeZmodLtPred4 j (artinGaloisDef_1432 U)) := by
    intro j h
    obtain ⟨B, hB⟩ := h.2.1
    refine ⟨fun i => (h.1 i).const_smul θ, ⟨θ * B, fun i μ => ?_⟩, fun i μ => ?_, fun i hi => ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (hB i μ) zero_le
    · simp only [Pi.smul_apply, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (h.2.2.1 i μ) zero_le
    · rw [Pi.smul_apply, h.2.2.2 i hi, _root_.smul_zero]
  have h_step_hyp_57340 := polynomial_rings_eq_of_mvpoly_poly_lem_560 hb
  have h_eq_hyp_816 := polynomial_rings_eq_of_mvpoly_poly_lem_560 he
  have hanti : ∀ μ, Antitone fun k => a k μ := fun μ => antitone_nat_of_succ_le fun k => ha.2.2.1 k μ
  have hA : primeZmodDef_20 S n a L = primeZmodDef_20 S n (θ • IsPrimeZmodLtPred4 (m + 1) (artinGaloisDef_1432 U)) L ⊞₂
      primeZmodDef_20 S n (fun i μ => a i μ - θ * IsPrimeZmodLtPred4 (m + 1) (artinGaloisDef_1432 U) i μ) L := by
    rw [← convex_measure_eq_lem_6886 S h_step_hyp_57340 ha' hL]
    refine congrFun (convex_measure_eq_lem_4094 S fun i μ hμ => ?_) L
    show a i μ = θ * IsPrimeZmodLtPred4 (m + 1) (artinGaloisDef_1432 U) i μ + (a i μ - θ * IsPrimeZmodLtPred4 (m + 1) (artinGaloisDef_1432 U) i μ)
    rw [add_tsub_cancel_of_le]
    simp only [IsPrimeZmodLtPred4]
    split_ifs with h
    · by_cases hμU : μ ∈ U
      · rw [show artinGaloisDef_1432 U μ = μ.toNNReal from Set.indicator_of_mem hμU _]
        exact (h_le_hyp_3642 μ hμU).trans (tsub_le_self.trans (hanti μ (by omega : i ≤ m)))
      · rw [show artinGaloisDef_1432 U μ = 0 from Set.indicator_of_notMem hμU _, mul_zero]; exact zero_le
    · rw [Pi.zero_apply, mul_zero]; exact zero_le
  have hC : primeZmodDef_20 S n c L' = primeZmodDef_20 S n (θ • IsPrimeZmodLtPred4 m (artinGaloisDef_1432 U)) L' ⊞₂
      primeZmodDef_20 S n (fun i μ => c i μ - θ * IsPrimeZmodLtPred4 m (artinGaloisDef_1432 U) i μ) L' := by
    rw [← convex_measure_eq_lem_6886 S h_eq_hyp_816 hc' hL']
    refine congrFun (convex_measure_eq_lem_4094 S fun i μ hμ => ?_) L'
    show c i μ = θ * IsPrimeZmodLtPred4 m (artinGaloisDef_1432 U) i μ + (c i μ - θ * IsPrimeZmodLtPred4 m (artinGaloisDef_1432 U) i μ)
    rw [add_tsub_cancel_of_le]
    simp only [IsPrimeZmodLtPred4]
    split_ifs with h
    · by_cases hμU : μ ∈ U
      · rw [show artinGaloisDef_1432 U μ = μ.toNNReal from Set.indicator_of_mem hμU _]
        exact (h_le_hyp_3642 μ hμU).trans (tsub_le_self.trans ((hanti μ (by omega : i + 1 ≤ m)).trans (hac i μ hμ).2))
      · rw [show artinGaloisDef_1432 U μ = 0 from Set.indicator_of_notMem hμU _, mul_zero]; exact zero_le
    · rw [Pi.zero_apply, mul_zero]; exact zero_le
  have fx := (S.abs_prop_lem_10 hL).2 _ (abs_mem_lem_258 S h_step_hyp_57340 (E := L))
  have fx' := (S.abs_prop_lem_10 hL).2 _ (abs_mem_lem_258 S ha' (E := L))
  have h_eq_hyp_314 := (S.abs_prop_lem_10 hL).2 _ (abs_mem_lem_258 S ha (E := L))
  have polynomial_rings_eq_lem_7266 := (S.abs_prop_lem_10 hL').2 _ (abs_mem_lem_258 S h_eq_hyp_816 (E := L'))
  have h_eq_hyp_1952 := (S.abs_prop_lem_10 hL').2 _ (abs_mem_lem_258 S hc' (E := L'))
  rw [convex_measure_eq_of_zmod_lem_466 S hb he hint hE hF, convex_measure_eq_lem_5054, ← artin_galois_mem_lem_746 S hb θ hL, ← artin_galois_mem_lem_746 S he θ hL', hA, hC]
  rw [hA] at h_eq_hyp_314
  exact (convex_measure_eq_lem_7626 hi fx.1 fx'.1 h_eq_hyp_314.1 fx.2 fx'.2 polynomial_rings_eq_lem_7266.2 h_eq_hyp_1952.2).2.2.symm

theorem convex_measure_prop_of_measurable_card_lem_8 (hW : IsConvexMeasureIffPred8) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ matrix_linear_eq_lem_80 p) {m : ℕ} (hm : m < n)
    (hk : 3 ≤ N.card) (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂)) {v : OnePoint (ZMod p)} {L L' : towerBound → ZMod (p ^ n)} (hF : ConvexMeasureNs2250 E₁ E₂ v L L')
    (ha : ConvexMeasureNs1910 n a) (hc : ConvexMeasureNs1910 n c) (hac : ∀ i, ∀ μ ∈ matrix_linear_eq_lem_80 p, c i μ ≤ a i μ ∧ a (i + 1) μ ≤ c i μ)
    (hθ : θ ≤ 1) (h_le_hyp_3642 : ∀ μ ∈ U, θ * μ.toNNReal ≤ a m μ - c m μ) {w : OnePoint (ZMod p)} (hw : w ≠ v) :
    matrixMatrixDef_4 p n a (IsPrimeZmodLtPred4 m (artinGaloisDef_1432 U)) + matrixMatrixDef_4 p n c (IsPrimeZmodLtPred4 (m + 1) (artinGaloisDef_1432 U)) - 2 * θ * m * primeIntegralPrimeDef p (artinGaloisDef_1432 U) (artinGaloisDef_1432 U) ≤
      tensorLiouvilleDef_126 (primeZmodDef_20 S n (fun i μ => a i μ - θ * IsPrimeZmodLtPred4 (m + 1) (artinGaloisDef_1432 U) i μ) L ⊞₂
               primeZmodDef_20 S n (fun i μ => c i μ - θ * IsPrimeZmodLtPred4 m (artinGaloisDef_1432 U) i μ) L')
        (zmodDef_164 S n (IsPrimeZmodLtPred4 (m + 1) (artinGaloisDef_1432 U)) (IsPrimeZmodLtPred4 m (artinGaloisDef_1432 U)) E₁ E₂ w) := by
  classical
  have hb := convex_measure_prop_of_measurable_lem_18 (n := n) hW hU hUI (j := m + 1) (by omega)
  have he := convex_measure_prop_of_measurable_lem_18 (n := n) hW hU hUI (j := m) (by omega)
  have hint : ∀ i, ∀ μ ∈ matrix_linear_eq_lem_80 p, IsPrimeZmodLtPred4 m (artinGaloisDef_1432 U) i μ ≤ IsPrimeZmodLtPred4 (m + 1) (artinGaloisDef_1432 U) i μ ∧
      IsPrimeZmodLtPred4 (m + 1) (artinGaloisDef_1432 U) (i + 1) μ ≤ IsPrimeZmodLtPred4 m (artinGaloisDef_1432 U) i μ := by
    intro i μ _
    simp only [IsPrimeZmodLtPred4]
    constructor <;> split_ifs <;> first | exact le_rfl | exact zero_le | omega
  have ha' := convex_measure_eq_of_measurable_lem_152 hW hU hUI hm ha hac h_le_hyp_3642
  have hc' := convex_measure_eq_of_measurable_lem_82 hW hU hUI hm hc hac h_le_hyp_3642
  refine le_trans (le_of_eq ?_) (sum_le_of_zmod_lem_34 S ha' hc' hb he hint hE hF w)
  have h_step_hyp_27402 := Finset.sum_congr rfl fun i (_ : i ∈ Finset.range n) => convex_measure_eq_of_measurable_lem_160 hW hU hUI hm ha hc hac h_le_hyp_3642 i
  have hs : ∑ i ∈ Finset.range n, (if i < m then 2 * (θ : ℝ) * primeIntegralPrimeDef p (artinGaloisDef_1432 U) (artinGaloisDef_1432 U) else 0) =
      2 * θ * m * primeIntegralPrimeDef p (artinGaloisDef_1432 U) (artinGaloisDef_1432 U) := by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    have : (Finset.range n).filter (fun i => i < m) = Finset.range m := by
      ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [this, Finset.card_range]; ring
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib, hs] at h_step_hyp_27402
  unfold matrixMatrixDef_4
  exact h_step_hyp_27402.symm

end AnalyticZeroFree.Cone.ConvexMeasureNs2132
