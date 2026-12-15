module
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618ZmodPrime12
import all Proofs.ConvexMeasure.MatrixLinearNs370ZmodMem34
import all Proofs.ConvexMeasure.CombinatoricsGraphNs618PolynomialRingsNs2238

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs1650.CoreArithmeticNs196
open _root_.PlacedTensorLiouville
open CoreArithmeticNs3666 CoreArithmeticNs176 MatrixLinearNs370 ConvexMeasureNs450
variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} {j : ℕ} {D : ConvexMeasureNs90 W} {η l : ℝ} {G : ConvexMeasureNs1340 W j}
  [W.IsDense] {O : ConvexMeasureNs1798 D η l G} (h : MatrixLinearNs370.ConvexMeasureNs1122 p η l) (hG : CoreArithmeticNs3170 D η l j G) {c : ℝ≥0}
  {γ : ℝ → ℝ≥0} {q : ConvexMeasureNs1340 W (j + 1)}

abbrev zmodDef_180 (p j : ℕ) : towerBound → ZMod (p ^ (j + 1)) := artinGaloisDef_1418 (matrix_linear_exists_lem (1 : MatrixLinearNs806 p j) 0)
abbrev zmodDef_270 (p j : ℕ) : towerBound → ZMod (p ^ (j + 1)) := artinGaloisDef_1418 (matrix_linear_exists_lem (1 : MatrixLinearNs806 p j) 1)

theorem zmod_eq_lem_962 (X Y : towerBound → ZMod (p ^ (j + 1))) :
    absZmodDef_14 X Y ((0 : ZMod p) : OnePoint (ZMod p)) = X := by
  funext; simp [absZmodDef_14]

theorem zmod_eq_lem_728 (X Y : towerBound → ZMod (p ^ (j + 1))) :
    absZmodDef_14 X Y ((1 : ZMod p) : OnePoint (ZMod p)) = fun ω => X ω + Y ω := by
  funext; simp [absZmodDef_14, ZMod.val_one]

theorem core_arithmetic_eventually_lem_72 : IsConvexMeasureEqPred148 j ((0 : ZMod p) : OnePoint (ZMod p)) = zmodZmodDef_66 (matrix_linear_exists_lem (1 : MatrixLinearNs806 p j) 0) := by
  show zmodZmodDef_66 (matrix_linear_exists_lem (1 : MatrixLinearNs806 p j) 0) + (0 : ZMod p) • zmodZmodDef_66 (matrix_linear_exists_lem (1 : MatrixLinearNs806 p j) 1) = _
  rw [zero_smul, add_zero]

include h hG
theorem core_arithmetic_prop_lem_2046 (hq : O.Lift c γ q) {s : OnePoint (AlgClosureLoc6 p)} (hs : s ∉ primeDef_168 p ∨ ∃ t, linear_recurrence_le_lem p t = s) :
    let z := primeDef_210 (q (zmodDef_180 p j)) (q (fun ω => zmodDef_180 p j ω + zmodDef_270 p j ω) ⊞₂ c • G.up (j + 1) (zmodDef_270 p j))
      (q (zmodDef_270 p j))
    convexMeasureDef_844 p (primeDef_168 p) z s ∈ IsAbsExistsPred384 G 1 ∧
      O.matrixLinearDef_1292 (convexMeasureDef_844 p (primeDef_168 p) z s) = zmodDef_154 O γ s ⊞₂ (c + c) • V' O 1 := by
  have hP : Plane (1 : MatrixLinearNs806 p j) := rfl
  have h₀ := combinatorics_graph_eq_lem_484 h hG hq 1
  rw [← core_arithmetic_eventually_lem_72] at h₀
  have h₁ := combinatorics_graph_eq_lem_2814 h hG hq hP ((1 : ZMod p) : OnePoint (ZMod p))
  simp only [zmodDef_82, convexMeasureDef_462, zmod_eq_lem_728] at h₁
  exact polynomial_rings_mem_of_has_deriv_deriv_lem h hG hq.convex_measure_ne_zero_lem_166 hP h₀ h₁ (combinatorics_graph_eq_lem_1062 h hG hq 1) (add_zero _) (by rw [zero_add]) hs

theorem core_arithmetic_prop_lem_1914 (hq : O.Lift c γ q) {s : OnePoint (AlgClosureLoc6 p)} (hs : s ∉ primeDef_168 p ∨ ∃ t, linear_recurrence_le_lem p t = s) :
    let z := primeDef_210 (q (zmodDef_180 p j) ⊞₂ c • G.up (j + 1) (zmodDef_270 p j)) (q fun ω => zmodDef_180 p j ω + zmodDef_270 p j ω)
      (q (zmodDef_270 p j))
    convexMeasureDef_844 p (primeDef_168 p) z s ∈ IsAbsExistsPred384 G 1 ∧
      O.matrixLinearDef_1292 (convexMeasureDef_844 p (primeDef_168 p) z s) = zmodDef_154 O γ s ⊞₂ (c + c) • V' O 1 := by
  obtain ⟨g, e₀, e₁, b₀, b₁, hP⟩ := matrix_linear_exists_of_zmod_lem_2 (1 : MatrixLinearNs806 p j) ((1 : ZMod p) : OnePoint (ZMod p))
  have h₀ := combinatorics_graph_eq_lem_2814 h hG hq hP ((0 : ZMod p) : OnePoint (ZMod p))
  simp only [zmodDef_82, convexMeasureDef_462, zmod_eq_lem_962] at h₀
  have h₁ := combinatorics_graph_eq_lem_484 h hG hq g
  rw [b₀, e₀, zmod_eq_lem_728] at h₁
  have h₂ := combinatorics_graph_eq_lem_1062 h hG hq g
  rw [b₁, e₁] at h₂
  exact polynomial_rings_mem_of_has_deriv_deriv_lem h hG hq.convex_measure_ne_zero_lem_166 hP h₀ h₁ h₂ (add_zero _) (by rw [add_zero]) hs

theorem core_arithmetic_prop_of_zmod_lem_62 (hq : O.Lift c γ q) (s : ZMod p) :
    let u := (q (zmodDef_180 p j) ⊞₂ q (zmodDef_270 p j)) ⊞₂ zmodDef_82 q (fun E => c • G.up (j + 1) E) 1 s
    u ∈ IsAbsExistsPred384 G 1 ∧
      O.matrixLinearDef_1292 u = O.Z.F (γ + γ) (IsConvexMeasureEqPred148 j s) ⊞₂ O.Z.F γ (IsConvexMeasureEqPred148 j OnePoint.infty) ⊞₂ (c + c) • V' O 1 := by
  intro u
  obtain ⟨h_step_hyp_62058, h_step_hyp_18576, ind⟩ := convex_measure_iff_lem_102.1 (matrix_linear_prop_of_zmod_lem_22 (lin_indep_zmod_exists_lem (1 : MatrixLinearNs806 p j))
    (s : OnePoint (ZMod p))).1
  have polyCoeffSumDef_2 := O.matrix_linear_le_lem_282 h hG c
  have h_step_hyp_62604 := hq.box h hG hq
  have shift := Le.polynomial_rings_eq_zero_lem_4 hq.convex_measure_eq_lem_1910.eqv hq.convex_measure_eq_lem_1910.eqv (hq.mono h hG hq le_rfl fun _ _ => le_rfl) s.val
    (lin_indep_zmod_exists_lem 1)
  simp only [nsmul_eq_mul] at shift
  have swap := (convex_measure_eq_lem_7626 ind (hq.convex_measure_eq_lem_1910.coreArithmeticDef_824 _ h_step_hyp_62058) (hq.convex_measure_eq_lem_1910.coreArithmeticDef_824 _ h_step_hyp_62058) (h_step_hyp_62604.convex_measure_eq_lem_1910.coreArithmeticDef_824 _ h_step_hyp_62058)
    (hq.convex_measure_eq_lem_1910.eqv.polynomial_rings_exists_lem h_step_hyp_62058) (hq.convex_measure_eq_lem_1910.eqv.polynomial_rings_exists_lem h_step_hyp_62058) (hq.convex_measure_eq_lem_1910.eqv.polynomial_rings_exists_lem h_step_hyp_18576) (polyCoeffSumDef_2.convex_measure_eq_lem_1910.eqv.polynomial_rings_exists_lem h_step_hyp_18576)).2.2
  have e : u = zmodDef_82 (fun E => q E ⊞₂ q E) (fun E => q E ⊞₂ c • G.up (j + 1) E) 1 s := by
    show (q (zmodDef_180 p j) ⊞₂ q (zmodDef_270 p j)) ⊞₂ _ = _
    rw [← shift]
    exact swap
  obtain ⟨hu, hgr⟩ := convex_measure_eq_lem_6912 h hG h_step_hyp_62604 (hq.box h hG polyCoeffSumDef_2) 1 s
  rw [e, hgr, add_zero]
  exact ⟨ConvexMeasureNs878.matrix_linear_mem_lem_1918 hu, rfl⟩

theorem core_arithmetic_prop_of_zmod_lem_58 (s : ZMod p) :
    let γ := (lo η l).toNNReal • convexMeasureDef_566 η l
    dist (polynomial_rings_prop_of_mvpoly_poly_lem_412 O γ 1 (zmodPrimeDef_12 p) s) (O.Z.F (γ + γ) (IsConvexMeasureEqPred148 j s) ⊞₂ O.Z.F γ (IsConvexMeasureEqPred148 j OnePoint.infty)) ^ 2 ≤
      2 * (η * l) ^ 2 * absDef_16 η := by
  intro γ
  have val_fld_3528 := h.val_fld_3528
  have val_fld_1200 := h.val_fld_1200
  have sqrtNormIntegralDef := h.sum_le_lem_8
  have hγ : ConvexMeasureNs1140 p γ := (convex_measure_eq_lem_6614 η l).smul _
  have ratio : 1 ≤ (1 + η / 2) / (1 - η / 4) := by rw [le_div_iff₀ (by linarith)]; linarith
  have polynomial_rings_lt_lem_158 : 0 ≤ absDef_16 η := Real.log_nonneg ratio
  have hk : 2 * Real.exp (absDef_16 η) ≤ ((zmodPrimeDef_12 p).card : ℝ) * ((1 : ℝ≥0) : ℝ) := by
    rw [card_sum_mem_lem_6, absDef_16, Real.exp_log (by linarith), NNReal.coe_one, mul_one, ← mul_div_assoc,
      div_le_iff₀ (by linarith)]
    push_cast
    linarith
  have e : ∀ μ, (γ μ : ℝ) = lo η l * (1 : ℝ≥0) * convexMeasureDef_566 η l μ := fun μ => by
    simp [γ, Real.coe_toNNReal _ (convex_measure_le_lem_4258 h).le]
  have pa := fun μ => convex_measure_eq_zero_of_exp_lem_2 h le_rfl hk e μ
  have bound : ∀ {a a' d}, d ≠ 0 → ConvexMeasureNs1140 p a → ConvexMeasureNs1140 p a' →
      (∀ μ, |(a μ : ℝ) - a' μ| = |(μ - lo η l) * (convexMeasureDef_566 η l μ : ℝ)|) →
      dist (O.Z.F a d) (O.Z.F a' d) ^ 2 ≤ (η * l) ^ 2 * absDef_16 η := fun hd ha ha' eq => by
    have b := convex_measure_le_of_abs_lem O.Z (O.schemes_curves_eq_lem_2 h hG) h hd ha ha' (c := η * l)
      (mul_pos val_fld_3528 (by linarith)).le fun μ _ => (eq μ).trans_le <| by
      by_cases hw : μ ∈ coreArithmeticDef_804 η l
      · rw [convex_measure_eq_zero_lem_594 hw, NNReal.coe_one, mul_one, mul_one, abs_of_nonneg (by linarith [hw.1])]
        linarith [hw.2, mul_pos val_fld_3528 (by linarith : (0 : ℝ) < l),
          show polynomial_rings_prop_lem_12 η l - lo η l = 3 * η * l / 4 by simp only [polynomial_rings_prop_lem_12, lo]; ring]
      · simp [prime_eq_zero_lem_66 hw]
    simpa [mul_pow, Real.sq_sqrt polynomial_rings_lt_lem_158] using pow_le_pow_left₀ dist_nonneg b 2
  have hd := lin_indep_zmod_prop_lem_2 (lin_indep_zmod_eq_lem_8 (1 : MatrixLinearNs806 p j)) (s : OnePoint (ZMod p))
  rw [polynomial_rings_eq_of_sum_lem_6 (O := O) hγ 1 (zmodPrimeDef_12 p) (fun μ _ => (pa μ).1) (s : OnePoint (ZMod p))]
  have CombinatoricsGraphNs350 := convex_measure_eq_of_lin_indep_zmod_lem_4 O.Z hd (convex_measure_eq_lem_1260 hγ (zmodPrimeDef_12 p).card) (convex_measure_eq_zero_lem_422 hγ)
    (hγ.add hγ) hγ
  refine (le_of_eq CombinatoricsGraphNs350).trans
    ((add_le_add (bound (hd.ne_zero 0) (convex_measure_eq_lem_1260 hγ _) (hγ.add hγ) fun μ => ?_)
      (bound (hd.ne_zero 1) (convex_measure_eq_zero_lem_422 hγ) hγ fun μ => ?_)).trans (le_of_eq (by ring)))
  · rw [(pa μ).2.1, Pi.add_apply, NNReal.coe_add, e μ, card_sum_mem_lem_6, ← abs_neg]
    congr 1
    push_cast
    ring
  · rw [(pa μ).2.2, e μ]
    congr 1
    push_cast
    ring

theorem core_arithmetic_prop_of_zmod_lem_4 (hq : O.Lift (lo η l).toNNReal ((lo η l).toNNReal • convexMeasureDef_566 η l) q) (s : ZMod p) :
    let y : ConvexMeasureNs1340 W (j + 1) := fun E => (lo η l).toNNReal • G.up (j + 1) E
    dist (convexMeasureDef_844 p (primeDef_168 p)
        (primeDef_210 (q (zmodDef_180 p j)) (q (fun ω => zmodDef_180 p j ω + zmodDef_270 p j ω) ⊞₂ y (zmodDef_270 p j)) (q (zmodDef_270 p j))) (linear_recurrence_le_lem p s))
      ((q (zmodDef_180 p j) ⊞₂ q (zmodDef_270 p j)) ⊞₂ zmodDef_82 q y 1 s) ^ 2 ≤ 2 * (η * l) ^ 2 * absDef_16 η := by
  intro y
  have hγ : ConvexMeasureNs1140 p ((lo η l).toNNReal • convexMeasureDef_566 η l) := (convex_measure_eq_lem_6614 η l).smul _
  obtain ⟨m₁, g₁⟩ := core_arithmetic_prop_lem_2046 h hG hq (s := linear_recurrence_le_lem p (s : OnePoint (ZMod p))) (Or.inr ⟨_, rfl⟩)
  obtain ⟨m₂, g₂⟩ := core_arithmetic_prop_of_zmod_lem_62 h hG hq s
  rw [← O.convex_measure_eq_lem_1738 h hG m₁ m₂, g₁, g₂, abs_eq_of_zmod_lem_6]
  have T := ConvexMeasureNs450.IsCoreArithmeticEqPred2 O h hG 1
  rw [T.convex_measure_eq_lem_7224 (card_zmod_mem_lem (O := O) h hG hγ 1 (zmodPrimeDef_12 p) s) (T.zmod_mem_lem_10
    (convex_measure_eq_lem_7208 O h hG 1 (hγ.add hγ) (convex_measure_ne_zero_lem_134 1 (s : OnePoint (ZMod p))))
    (convex_measure_eq_lem_7208 O h hG 1 hγ (convex_measure_ne_zero_lem_134 1 OnePoint.infty)))]
  exact core_arithmetic_prop_of_zmod_lem_58 h hG s

end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs1650.CoreArithmeticNs196
