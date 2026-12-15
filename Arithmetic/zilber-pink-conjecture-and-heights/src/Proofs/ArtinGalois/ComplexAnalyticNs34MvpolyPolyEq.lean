import Proofs.WittSubspace.ArtinGaloisNs298ConvexMeasureSites
import Proofs.MatrixLinear.OptimalSubvarietiesSubmoduleCardAbs
import Proofs.CombinatoricsGraph.CoreArithmeticInjNsCombinatoricsGraphEq
import Proofs.WittSubspace.ComplexAnalyticNs34FinrankCardLe
import Proofs.CoreArithmetic.BNormEq296

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.ComplexAnalyticNs34
open Matrix MatrixLinearNs2372 OptimalSubvarieties.MatrixLinearNs1842 NumberField
variable {g M : ℕ}
def mvpoly_poly_eq_zero_of_prime_val_lem (g b : ℕ) : ℕ := (1 + 2 * (b + 4 ^ g * b)) * b + 2 * (1 + 2 * (b + b) + (1 + 2 * b) + b * (2 + (1 + 2 * (b + 4 ^ g * b)) * b))
def ArtinGaloisStruct594 (r : ℕ) (𝒯 : Finset (Finset (MatrixLinearNs1568 g M))) (C : ℕ) : Prop := ∀ T ∈ absDef_574 g r, ∀ U ∈ 𝒯, ∀ X : ℝ, 2 ≤ X →
  ‖OptimalSubvarieties.co M T‖ ^ 4 ^ g ≤ X * ‖∏ c ∈ U, OptimalSubvarieties.co M T (none, c)‖ → (∀ o, ‖OptimalSubvarieties.co M T‖ ≤ X * ‖fun c => OptimalSubvarieties.co M T (o, c)‖) →
    ∀ i j, |(matrixLinearDef_1370 T i j).im| ≤ C * Real.log X
def IsExpNormAbsExistsPred (r : ℕ) (𝒯 : Finset (Finset (MatrixLinearNs1568 g M))) (C : ℕ) : Prop := ∀ T ∈ absDef_574 g r,
  ∀ (P : tensorLiouvilleDef_74 g r M → Prop) (β : ℝ), 1 ≤ β → (∃ U ∈ 𝒯, ∀ c ∈ U, P (none, c)) → (∀ o, ∃ c, P (o, c)) →
    (∀ c, P c → ∀ c', ‖OptimalSubvarieties.co M T c'‖ ≤ Real.exp β * ‖OptimalSubvarieties.co M T c‖) → ∀ i j, |(matrixLinearDef_1370 T i j).im| ≤ C * β
def ConvexMeasureNs2008 (g r M e : ℕ) : Prop := ∀ (T : ArtinGaloisNs1088 (g + r)) (k : AlgClosureLoc10) [NumberField k] y, PolynomialRingsNs1702 M T k y →
  ∃ N : ℕ, MatrixLinearNs466 (combinatorics_graph_mem_lem_360 ⊥ T) N ∧ (N : ℝ) ≤ (Module.finrank ℚ k + ht y + 2) ^ e
end OptimalSubvarieties.ComplexAnalyticNs34

namespace OptimalSubvarieties.B.CoreArithmeticNs104
open Matrix Complex MatrixLinearNs2372 Filter Topology
variable {g r M : ℕ} {c₀ : ℝ} {𝒯 : Finset (Finset (MatrixLinearNs1568 g M))} (X : CoreArithmeticNs104)
include X
theorem artin_galois_prop_of_log_exp_lem_2 {C₁ δ C₂ K₁ K₂ K₃ : ℝ} (hδ : 0 < δ) (hd : ∀ τ : ArtinGaloisNs1088 g, CombinatoricsGraphNs10 c₀ τ → (∃ i, δ ≤ ‖matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ i‖) ∧
    (∀ i, ‖matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ i‖ ≤ C₁) ∧ ∀ T ∈ 𝒯, ‖∏ i ∈ T, matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ i‖ ≤ C₁ * Real.exp (-(δ * ∑ i, (τ i i).im))) (hC₂ : 0 < C₂)
    (hl : ∀ τ : ArtinGaloisNs1088 g, CombinatoricsGraphNs10 c₀ τ → ∀ y, Real.exp (-(C₂ * (1 + sumDef_590 τ))) ≤ ‖convex_measure_eq_lem_120 M τ y‖ ∧ ‖convex_measure_eq_lem_120 M τ y‖ ≤ C₂)
    (e₁ : K₁ = (1 + 2 * |Real.log C₁ - Real.log (δ ^ 4 ^ g)|) / δ) (e₂ : K₂ = 1 + 2 * |Real.log C₂ - Real.log δ|)
    (e₃ : K₃ = 1 + 2 * |Real.log C₁ - Real.log 1|) : ∀ T ∈ absDef_574 g r, CombinatoricsGraphNs10 c₀ (tau_2 T) → ∀ Y, 2 ≤ Y → MatrixLinearNs104 𝒯 Y (co M T) →
      ∀ i j, |(matrixLinearDef_1370 T i j).im| ≤ (K₁ + 2 * (K₂ + K₃ + C₂ * (2 + K₁))) * Real.log Y := by
  intro T hT hr Y hY ⟨⟨U, hU, linear_recurrence_eq_lem_486⟩, linear_recurrence_eq_lem_500⟩
  obtain ⟨⟨i₀, d1⟩, d2, d3⟩ := hd _ hr
  have hC₁ : 0 < C₁ := hδ.trans_le (d1.trans (d2 i₀))
  have h_mem_hyp_2608 : 0 ≤ Y := by linarith
  have hL := log_le_of_prime_lem_18 hY
  have n1 : δ ≤ ‖co M T‖ := d1.trans (matrix_linear_eq_lem_7618 hT.1 i₀ ▸ norm_le_pi_norm (co M T) (none, i₀))
  have polynomial_rings_not_lem_24 : ‖co M T‖ ≤ Y * C₁ := (linear_recurrence_eq_lem_500 none).trans (mul_le_mul_of_nonneg_left
    ((pi_norm_le_iff_of_nonneg hC₁.le).2 fun c => by rw [matrix_linear_eq_lem_7618 hT.1]; exact d2 c) h_mem_hyp_2608)
  simp only [matrix_linear_eq_lem_7618 hT.1] at linear_recurrence_eq_lem_486
  have t1 : sumDef_590 (tau_2 T) ≤ K₁ * Real.log Y := by
    rw [e₁, div_mul_eq_mul_div, le_div_iff₀' hδ]
    exact core_arithmetic_exists_of_coeff_deg_lem (pow_pos hδ _) hC₁ hY
      ((pow_le_pow_left₀ hδ.le n1 _).trans (linear_recurrence_eq_lem_486.trans (mul_le_mul_of_nonneg_left (d3 U hU) h_mem_hyp_2608)))
  have p1 : 0 ≤ K₁ * Real.log Y := mul_nonneg (by rw [e₁]; positivity) (by linarith)
  have p2 : 0 ≤ K₂ * Real.log Y := mul_nonneg (by rw [e₂]; positivity) (by linarith)
  have core_arithmetic_ne_zero_lem_70 : 0 ≤ K₃ * Real.log Y := mul_nonneg (by rw [e₃]; positivity) (by linarith)
  have matrix_linear_le_lem_512 : 0 ≤ C₂ * (2 * Real.log Y + K₁ * Real.log Y) := mul_nonneg hC₂.le (by linarith)
  have hI : ∀ o, |(core_arithmetic_eq_lem_23704 (matrixLinearDef_1370 T) o).im| ≤ (K₂ + K₃ + C₂ * (2 + K₁)) * Real.log Y := fun o => by
    have hb : ‖fun c => co M T (o, c)‖ =
        Real.exp (-(Real.pi * (core_arithmetic_eq_lem_23704 (matrixLinearDef_1370 T) o).im)) * ‖convex_measure_eq_lem_120 M (tau_2 T) (polynomial_rings_eq_lem_2610 T *ᵥ mvpolyPolyDef_182 o)‖ :=
      norm_eq_lem_296 (Equiv.refl _) (Real.exp_pos _).le fun c => by
        rw [Equiv.refl_apply, combinatorics_graph_eq_lem_4734 hT, norm_mul, exp_norm_eq_lem_4, mul_comm, div_ofNat_im]
        congr 3; ring
    have hb' : ‖fun c => co M T (o, c)‖ ≤ ‖co M T‖ :=
      (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun c => norm_le_pi_norm _ _
    obtain ⟨l1, sqrtNormIntegralDef⟩ := hl _ hr (polynomial_rings_eq_lem_2610 T *ᵥ mvpolyPolyDef_182 o)
    generalize (core_arithmetic_eq_lem_23704 (matrixLinearDef_1370 T) o).im = w at hb ⊢
    have u1 := core_arithmetic_exists_of_coeff_deg_lem (t := Real.pi * w) hδ hC₂ hY (n1.trans ((linear_recurrence_eq_lem_500 o).trans (mul_le_mul_of_nonneg_left (by
      rw [hb, mul_comm]; exact mul_le_mul_of_nonneg_right sqrtNormIntegralDef (Real.exp_pos _).le) h_mem_hyp_2608)))
    have core_arithmetic_eq_lem_20322 := core_arithmetic_exists_of_coeff_deg_lem (t := -(Real.pi * w) + -(C₂ * (1 + sumDef_590 (tau_2 T)))) one_pos hC₁ hY (by
      rw [Real.exp_neg, ← mul_assoc, ← div_eq_mul_inv, one_le_div (Real.exp_pos _), Real.exp_add]
      exact (mul_le_mul_of_nonneg_left l1 (Real.exp_pos _).le).trans (hb.ge.trans (hb'.trans polynomial_rings_not_lem_24)))
    rw [← e₂] at u1
    rw [← e₃] at core_arithmetic_eq_lem_20322
    have wittMvpolyPolyDef_84 : C₂ * (1 + sumDef_590 (tau_2 T)) ≤ C₂ * (2 * Real.log Y + K₁ * Real.log Y) :=
      mul_le_mul_of_nonneg_left (by linarith) hC₂.le
    have u4 : |Real.pi * w| ≤ (K₂ + K₃ + C₂ * (2 + K₁)) * Real.log Y := abs_le.2 ⟨by linarith, by linarith⟩
    rw [abs_mul, abs_of_pos Real.pi_pos] at u4
    exact (le_mul_of_one_le_left (abs_nonneg _) (by linarith [Real.pi_gt_three])).trans u4
  intro i j
  rcases matrixDef_20 ((X.abelian_heights_eq_lem_2914 g r).1 T hT).2.1 i j with h | ⟨o, h⟩
  · rw [h]; linarith [hI (matrix_linear_le_lem_12 i)]
  · have h1 := congrArg im h
    simp only [mul_im, re_ofNat, im_ofNat, zero_mul, add_zero, sub_im] at h1
    have a1 := abs_le.1 (hI o)
    have a2 := abs_le.1 (hI (matrix_linear_le_lem_12 i))
    have a3 := abs_le.1 (hI (matrix_linear_le_lem_12 j))
    exact abs_le.2 ⟨by linarith [a1.1, a2.2, a3.2], by linarith [a1.2, a2.1, a3.1]⟩

theorem artin_galois_le_lem_1146 {b : ℕ} (G : ArtinGaloisNs298.MvpolyPolyExpStruct6 g M b) : ComplexAnalyticNs34.ArtinGaloisStruct594 r (IsCoreArithmeticIffPred24 g M) (ComplexAnalyticNs34.mvpoly_poly_eq_zero_of_prime_val_lem g b) := by
  have mvpoly_poly_eq_lem_1986 : (1 : ℝ) ≤ b := Nat.one_le_cast.2 (le_trans (by norm_num) G.pure.1.1.matrix_linear_mem_of_mvpoly_poly_lem_134)
  have convexMeasureDef_642 := Real.log_nonneg mvpoly_poly_eq_lem_1986
  have l1 := Real.log_le_self (zero_le_one.trans mvpoly_poly_eq_lem_1986)
  have hG := G.good
  intro T hT U hU Y hY linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500 i j
  obtain ⟨γ, h, m1, log_sum_prod_exists_lem, -⟩ := (X.abelian_heights_eq_lem_2914 g r).2.2.2.2.2.2 _ hG.red.2 T hT
  obtain ⟨-, γ₀, b', c', -, e⟩ := (X.log_sum_prod_exists_lem g r).2.2.1 γ h
  have := X.artin_galois_prop_of_log_exp_lem_2 (by positivity) G.pure.1.1.decay (by positivity) G.low rfl rfl rfl _ m1 log_sum_prod_exists_lem Y hY
    (X.core_arithmetic_prop_lem_2282 hG h hT ⟨⟨U, hU, linear_recurrence_eq_lem_486⟩, linear_recurrence_eq_lem_500⟩) i j
  rw [(X.combinatorics_graph_eq_lem_4640 h e hT).2.2, Matrix.add_apply, add_im, matrixMatrixDef_14, Matrix.map_apply, ofReal_im, add_zero] at this
  refine this.trans (mul_le_mul_of_nonneg_right ?_ (Real.log_nonneg (by linarith)))
  rw [Real.log_pow, one_div, Real.log_inv, Real.log_one, sub_zero, div_inv_eq_mul, mul_neg, sub_neg_eq_add, sub_neg_eq_add,
    abs_of_nonneg (by positivity), abs_of_nonneg (by positivity), abs_of_nonneg convexMeasureDef_642, ComplexAnalyticNs34.mvpoly_poly_eq_zero_of_prime_val_lem]
  push_cast
  gcongr
end OptimalSubvarieties.B.CoreArithmeticNs104

namespace OptimalSubvarieties.ComplexAnalyticNs34
open Filter Topology Matrix Complex MatrixLinearNs2372 OptimalSubvarieties.MatrixLinearNs1842 NumberField MatrixLinearNs2372.ComplexAnalyticNs108.I
open MatrixLinearNs2372.MatrixLinearNs1428 (complexAnalyticDef_90 sym mvpolyPolySuppDef_10 complexAnalyticDef_36 ArtinGaloisNs2080 ComplexAnalyticNs60)
open MatrixLinearNs2372.CurveReduction (mvpolyPolyDef_588 CoreArithmeticNs98 val mvpolyPolyDef_146 ArtinGaloisNs80 MatrixLinearNs1270)
open MatrixLinearNs2372.ComplexAnalyticNs108 (IsCardExistsPred94 AbelianHeightsNs314 IsExpAbsExistsPred mvpolyPolyDef_574 mvpolyPolyMvpolyDef_4 mvpolyPolyMvpolyDef_446 PolynomialRingsNs10)
open MatrixLinearNs2372.ComplexAnalyticNs108.R (matrix_eq_lem_2478)
variable {g r M m n : ℕ}
theorem artin_galois_le_lem_1146 {𝒯 : Finset (Finset (MatrixLinearNs1568 g M))} {k : ℕ} (H : ArtinGaloisStruct594 r 𝒯 k) (hT : ∀ U ∈ 𝒯, U.card = 4 ^ g) : IsExpNormAbsExistsPred r 𝒯 (k * 4 ^ g) := by
  intro T h P β hβ ⟨U, hU, h1⟩ h2 h3 i j
  replace h3 := fun c hc => (pi_norm_le_iff_of_nonneg (by positivity)).2 (h3 c hc)
  have e := le_self_pow₀ (Real.one_le_exp (zero_le_one.trans hβ)) (show 4 ^ g ≠ 0 by positivity)
  refine (H T h U hU (Real.exp β ^ 4 ^ g) (le_trans (by linarith [Real.add_one_le_exp β]) e) ?_
    (fun o => (h2 o).elim fun c hc => (h3 _ hc).trans (mul_le_mul e (norm_le_pi_norm (fun c => OptimalSubvarieties.co M T (o, c)) c)
      (norm_nonneg _) (by positivity))) i j).trans ?_
  · rw [← hT U hU, norm_prod, ← Finset.prod_const, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun c hc => h3 _ (h1 c hc)
  · rw [Real.log_pow, Real.log_exp, Nat.cast_mul, mul_assoc]

theorem matrix_exp_card_ne_zero_lem (abelian_heights_eq_lem_2914 : IsMatrixLinearIffPred138) (mvpoly_poly_eq_lem_1986 : WittSubspaceNs1172) {𝒯 : Finset (Finset (MatrixLinearNs1568 g M))} {C : ℕ} (H : IsExpNormAbsExistsPred r 𝒯 C) (hT : ∀ U, U ∈ 𝒯 ↔ IsCardExistsPred94 U) :
    ∀ (I : MatrixLinearNs1768 g r M m) X t (s : Fin m → ℂ) (β t' : ℝ) (j : Bool) c₀, ∀ T ∈ absDef_574 g r, Is I (8 * (r * C) + 1) X s t → s I.z ≠ 0 → 1 ≤ β →
      (∀ i, ‖s i‖ ≤ Real.exp β) → OptimalSubvarieties.co M T c₀ ≠ 0 → F.linear_recurrence_le_lem (OptimalSubvarieties.co M) c₀ T = s ∘ cond j I.u' I.u →
      (2 * (r * C) * (Fintype.card (tensorLiouvilleDef_74 g r M) + 1) + 1 : ℕ) * β ≤ t' →
      ((matrixLinearDef_1370 T).map im + t' • (1 : Matrix (Fin r) (Fin r) ℝ)).PosDef := by
  intro I X t s β t' j c₀ T h hI hz hβ hs h0 e ht
  obtain ⟨U, μ, ⟨⟨U₀, u1, core_arithmetic_eq_lem_20322⟩, wittMvpolyPolyDef_84⟩, hμ, u4, h_lt_hyp_1872⟩ := combinatoricsGraphDef hI (Nat.succ_pos _) hz (zero_le_one.trans hβ) hs j
  have IsMatrixSumEqPred2 := ((abelian_heights_eq_lem_2914 g r).1 T h).2.1.add (isSymm_one.smul (-(Complex.I * (μ / Real.pi : ℝ))))
  obtain ⟨a1, a2, a3, polynomial_rings_le_lem_1128, -⟩ := (abelian_heights_eq_lem_2914 g r).2.1 (tau_2 T) h.2 (polynomial_rings_eq_lem_2610 T) _ IsMatrixSumEqPred2
  generalize IsConvexMeasureExistsPred2 _ _ _ = T' at a1 a2 a3 polynomial_rings_le_lem_1128
  have n : ∀ c, ‖OptimalSubvarieties.co M T' c‖ = ‖OptimalSubvarieties.co M T c₀‖ * (‖s (cond j I.u' I.u c)‖ *
      Real.exp (μ * (suppCoeffDef c.1 ⬝ᵥ suppCoeffDef c.1 : ℚ))) := fun c => by
    rw [← mul_assoc, ← norm_mul, ← show _ = s (cond j I.u' I.u c) from congrFun e c, F.linear_recurrence_le_lem, mul_div_cancel₀ _ h0,
      (((mvpoly_poly_eq_lem_1986 g r).1 T h).2.2.2 M c).1, (((mvpoly_poly_eq_lem_1986 g r).1 T' a1).2.2.2 M c).1, a2, a3, polynomial_rings_le_lem_1128, add_mulVec, dotProduct_add,
      add_div, CoreArithmeticNs4000.artin_galois_eq_lem_10166, ← mul_assoc, norm_mul, CoreArithmeticNs4000.exp_norm_eq_lem_4, smul_mulVec, one_mulVec, dotProduct_smul,
      show (fun j => (suppCoeffDef c.1 j : ℂ)) ⬝ᵥ (fun j => (suppCoeffDef c.1 j : ℂ)) = (((suppCoeffDef c.1 ⬝ᵥ suppCoeffDef c.1 : ℚ) : ℝ) : ℂ) by
        simp [dotProduct]]
    congr 2
    simp only [smul_eq_mul, neg_mul, mul_assoc, ← ofReal_mul, div_ofNat_im, neg_im, I_mul_im, ofReal_re]
    field_simp
  obtain ⟨γ, hγ⟩ : ∃ γ, (Fintype.card (tensorLiouvilleDef_74 g r M) + 1) * β + μ / (8 * (r * C) + 1 : ℕ) = γ := ⟨_, rfl⟩
  have q : 0 ≤ μ / (8 * (r * C) + 1 : ℕ) := by positivity
  have K := mul_nonneg (Fintype.card (tensorLiouvilleDef_74 g r M)).cast_nonneg (zero_le_one.trans hβ)
  have := nat_deg_exists_lem_2 (IsMatrixSumEqPred2.map im) (t := μ / Real.pi + t') (polynomial_rings_le_lem_1128 ▸ H T' a1 (· ∈ U) (γ + γ) (by linarith) ⟨U₀, (hT _).2 u1, core_arithmetic_eq_lem_20322⟩ wittMvpolyPolyDef_84
    fun c hc c' => by
      rw [n, n, mul_left_comm (Real.exp _)]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      by_cases h' : s (cond j I.u' I.u c') = 0
      · rw [h', norm_zero, zero_mul]; positivity
      rw [← Real.exp_log (norm_pos_iff.2 h'), ← Real.exp_log (norm_pos_iff.2 (u4 c hc).1)]
      simp only [← Real.exp_add, Real.exp_le_exp]
      linarith [(u4 c hc).2.1, h_lt_hyp_1872 c' h']) (by
      have witt_subspace_eq_lem_336 : μ / 4 ≤ μ / Real.pi := div_le_div_of_nonneg_left hμ Real.pi_pos Real.pi_le_four
      have core_arithmetic_exists_lem_182 := mul_div_cancel₀ μ (show ((8 * (r * C) + 1 : ℕ) : ℝ) ≠ 0 by positivity)
      rw [← hγ]
      generalize μ / (8 * (r * C) + 1 : ℕ) = y at q core_arithmetic_exists_lem_182
      push_cast at ht core_arithmetic_exists_lem_182
      linarith)
  convert this using 1
  ext a b
  simp only [Matrix.add_apply, map_apply, Matrix.smul_apply, one_apply, add_im]
  split_ifs <;> simp [-ofReal_div]

theorem abs_le_of_card_lem_6 (val_fld_1812 : IsDetIffPred6) {q : ℕ} (hq : Fintype.card (artinGaloisDef_1040 g) = q) : ∀ (T : ArtinGaloisNs1088 (g + r)) (c P : ℝ), IsSubmoduleMatrixAbsLePred c T → 1 ≤ P → AbelianHeightsNs314 P (artinGaloisDef_132 (tau_2 T)) →
    (∀ i j, |(matrixLinearDef_1370 T i j).im| ≤ P) → AbelianHeightsNs314 ((q ^ 3 + q ^ 2 + q + 4 : ℕ) * P) (matrixLinearDef_1292 T) := by
  intro T c P h PolynomialRingsNs244 h1 h2
  have v : AbelianHeightsNs314 1 (polynomial_rings_eq_lem_2610 T) := h.2.2.1
  have w := norm_le_lem_362 h1 v
  have x : AbelianHeightsNs314 (1 + Fintype.card (artinGaloisDef_1040 g) * (P * 1)) (I • matrixMatrixDef_14 (polynomial_rings_eq_lem_2610 T) - matrixMatrixDef_14 (artinGaloisDef_132 (tau_2 T) * polynomial_rings_eq_lem_2610 T)) := fun i j =>
    (norm_sub_le _ _).trans (add_le_add (by simpa [matrixMatrixDef_14] using v i j) ((norm_real _).trans_le (w i j)))
  have x' := norm_le_lem_362 (A := _ᵀ) (fun i j => x j i) (abs_exists_lem_498 ℂ)
  have y := norm_le_lem_362 (norm_le_lem_362 (A := _ᵀ) (fun i j => w j i) (abs_exists_lem_498 ℝ)) v
  have y' := norm_le_lem_362 (norm_le_lem_362 (A := _ᵀ) (fun i j => v j i) (abs_exists_lem_498 ℝ)) w
  rw [hq] at x x' y y'
  have q0 : (0 : ℝ) ≤ q := q.cast_nonneg
  have := mul_le_mul_of_nonneg_left PolynomialRingsNs244 q0
  have := mul_nonneg (pow_nonneg q0 2) (zero_le_one.trans PolynomialRingsNs244)
  have := mul_nonneg (pow_nonneg q0 3) (zero_le_one.trans PolynomialRingsNs244)
  have o : ∀ (c : ℂ) (a b : Fin r), ‖c‖ = 1 → ‖(c • (1 : MatrixLinearNs1734 r ℂ)) a b‖ ≤ 1 := fun c a b h => by
    rw [Matrix.smul_apply, one_apply]; split_ifs <;> simp [h]
  rw [(val_fld_1812 g r T h.1).2.2.1]
  intro i j
  rw [linearRecurrenceDef, core_arithmetic_eq_lem_17920, reindex_apply, submatrix_apply]
  generalize (matrix_linear_eq_lem_9940 g r).symm i = a, (matrix_linear_eq_lem_9940 g r).symm j = b
  push_cast
  obtain a | a | a := a <;> obtain b | b | b := b
  exacts [((norm_real _).trans_le (h1 a b)).trans (by linarith), norm_zero.trans_le (by linarith),
    (x a b).trans (by linarith), ((norm_neg _).trans_le (x' a b)).trans (by linarith),
    (o _ a b (by simp)).trans (by linarith), ((norm_sub_le _ _).trans (add_le_add ((norm_mul _ _).trans_le
      (mul_le_mul (show ‖(2 * I : ℂ)‖ ≤ 2 by simp) ((norm_le_abs_re_add_abs_im _).trans (add_le_add (h.2.2.2 a b) (h2 a b)))
        (norm_nonneg _) zero_le_two)) ((norm_mul _ _).trans_le (mul_le_mul (show ‖(2 : ℂ)⁻¹‖ ≤ 2⁻¹ by simp)
      ((norm_real _).trans_le ((norm_sub_le _ _).trans (add_le_add (y a b) (y' a b)))) (norm_nonneg _)
        (by norm_num))))).trans (by linarith), norm_zero.trans_le (by linarith), norm_zero.trans_le (by linarith),
    (o _ a b (by simp)).trans (by linarith)]

theorem artin_galois_prop_of_finrank_abs_lem (sqrtNormIntegralDef : ArtinGaloisNs94) (artin_galois_eq_lem_10278 : MatrixLinearNs1854.ArtinGaloisNs678) (f2 : MatrixLinearNs790.MatrixLinearNs1124) (c1 : MatrixLinearNs790.SchemesCurvesNs34) (log_sum_prod_exists_lem : IsMatrixLinearIffPred122) (abelian_heights_eq_lem_2914 : IsMatrixLinearIffPred138)
    (val_fld_146 : IsMatrixLinearIffPred48) (mvpoly_poly_eq_lem_1986 : WittSubspaceNs1172) {c 𝒯} (tac_step_4 : CoreArithmeticNs3170 g M c 𝒯) (b : DetStruct g r M 𝒯) {h_step_hyp_54312 ArtinGaloisNs674 K e q : ℕ}
    (H1 : ∀ (τ : ArtinGaloisNs1088 g) k η, CombinatoricsGraphNs10 c τ → MatrixLinearNs1854.ArtinGaloisNs846 M k τ → MatrixLinearNs1854.PolynomialRingsNs56 M k τ η →
      ∀ i j, |artinGaloisDef_132 τ i j| ≤ h_step_hyp_54312 * ((Module.finrank ℚ k + 1) * η + 1)) (H2 : IsExpNormAbsExistsPred r 𝒯 ArtinGaloisNs674)
    (IsMatrixLinearExistsPred430 : ∀ (T : ArtinGaloisNs1088 (g + r)) (c P : ℝ), IsSubmoduleMatrixAbsLePred c T → 1 ≤ P → AbelianHeightsNs314 P (artinGaloisDef_132 (tau_2 T)) → (∀ i j, |(matrixLinearDef_1370 T i j).im| ≤ P) → AbelianHeightsNs314 (K * P) (matrixLinearDef_1292 T))
    (MatrixLinearNs2648 : ConvexMeasureNs2008 (g + g) (r + r) M e) (hq : Fintype.card (tensorLiouvilleDef_74 (g + g) (r + r) M × tensorLiouvilleDef_74 (g + g) (r + r) M) = q) :
    ∀ (I : MatrixLinearNs1768 g r M m) c₀ T T' (s : Fin m → ℂ) (k : AlgClosureLoc10) [FiniteDimensional ℚ k] (D : ℂ) (η P : ℝ),
      ArtinGaloisNs1958 I c₀ T T' s → D ≠ 0 → 1 ≤ η → (∀ i, s i ∈ k ∧ D * s i ∈ k ∧ IsIntegral ℤ (D * s i) ∧
        ∀ σ : ℂ ≃+* ℂ, ‖σ (D * s i)‖ ≤ Real.exp η) →
      (K * (h_step_hyp_54312 + ArtinGaloisNs674 + 1) + (2 * q + 2) : ℕ) * ((Module.finrank ℚ k + 1) * η + 1) ≤ P →
      (∃ N : ℕ, MatrixLinearNs466 (combinatorics_graph_mem_lem_360 ⊥ (zmodDef_96 T T')) N ∧ (N : ℝ) ≤ P ^ e) ∧
        ∀ j, ∃ α : IsMultiplicativeSpectrumPoint (g + r), MatrixLinearNs1276 α ∧ AbelianHeightsNs314 P (matrixLinearDef_1292 (arithmeticAction α.1 (cond j T' T))) := by
  obtain ⟨π₁, π₂, hπ, -⟩ := (mvpoly_poly_eq_lem_1986 g r).2 g r M
  intro I c₀ T T' s k _ D η P h CoreArithmeticNs646 hη hs hP
  have : NumberField k := ⟨⟩
  have d0 : (0 : ℝ) < Module.finrank ℚ k := Nat.cast_pos.2 Module.finrank_pos
  have IsNormLePred22 : ∀ j c, OptimalSubvarieties.co M (cond j T' T) c = OptimalSubvarieties.co M (cond j T' T) (none, c₀) / D * (D * s (cond j I.u' I.u c)) :=
    fun j c => by
      rw [← show _ = s (cond j I.u' I.u c) from congrFun (witt_subspace_ne_zero_lem_296 h j).2.2 c, F.linear_recurrence_le_lem, ← mul_assoc,
        div_mul_cancel₀ _ CoreArithmeticNs646, mul_div_cancel₀ _ (witt_subspace_ne_zero_lem_296 h j).2.1]
  have n0 := fun j => div_ne_zero (witt_subspace_ne_zero_lem_296 h j).2.1 CoreArithmeticNs646
  have CoreArithmeticNs3744 := mul_le_mul_of_nonneg_left hη d0.le
  obtain ⟨E, hE⟩ : ∃ E, (Module.finrank ℚ k + 1) * η + 1 = E := ⟨_, rfl⟩
  have PolynomialRingsNs1206 : 1 ≤ E := by linarith
  rw [hE] at hP
  push_cast at hP
  refine ⟨?_, fun j => ?_⟩
  · let a : tensorLiouvilleDef_74 (g + g) (r + r) M → k := fun c =>
      ⟨D * s (I.u (π₁ c)) * (D * s (I.u' (π₂ c))), mul_mem (hs _).2.1 (hs _).2.1⟩
    have ha : ∀ c, IsIntegral ℤ (a c) ∧ ∀ φ : k →+* ℂ, ‖φ (a c)‖ ≤ Real.exp (η + η) := fun c =>
      ⟨(isIntegral_algHom_iff (algebraMap k ℂ).toIntAlgHom Subtype.val_injective).1
        ((hs _).2.2.1.mul (hs _).2.2.1), fun φ => by
        obtain ⟨σ, e⟩ := MatrixLinearNs790.polynomial_rings_eq_lem_2162 c1 k φ.toRatAlgHom
        rw [← show σ (_ * _) = φ (a c) from e (a c), map_mul, norm_mul, Real.exp_add]
        exact mul_le_mul ((hs _).2.2.2 σ) ((hs _).2.2.2 σ) (norm_nonneg _) (Real.exp_nonneg _)⟩
    obtain ⟨N, n1, polynomial_rings_not_lem_24⟩ := MatrixLinearNs2648 (zmodDef_96 T T') k (fun i => a i.1 / a i.2) ⟨((val_fld_146 g r g r).1 _ _).1.2 ⟨h.1, h.2.1⟩,
      h.2.2.2.2.1 ▸ (hs _).1, fun i => by
        have : ∀ c, OptimalSubvarieties.co M (zmodDef_96 T T') c = _ * _ * (a c : ℂ) := fun c => (hπ T h.1 T' h.2.1 c).trans
          ((congrArg₂ _ (IsNormLePred22 false _) (IsNormLePred22 true _)).trans (mul_mul_mul_comm _ _ _ _))
        rw [IsMvpolyPolyCoeffNeZeroPred, this, this, mul_div_mul_left _ _ (mul_ne_zero (n0 false) (n0 true))]
        rfl⟩
    have t0 : 0 ≤ ht fun i : _ × _ => a i.1 / a i.2 :=
      div_nonneg (Finset.sum_nonneg fun _ _ => Height.zero_le_logHeight₁ _) d0.le
    have t1 : (ht fun i : _ × _ => a i.1 / a i.2) ≤ q * (η + η) := (div_le_iff₀ d0).2 ((Finset.sum_le_card_nsmul _ _ _
      fun i _ => (Height.logHeight₁_div_eq_logHeight _ _).trans_le (finrank_card_le_of_norm_lem (by linarith)
        (Fin.forall_fin_two.2 ⟨ha _, ha _⟩))).trans_eq (by rw [nsmul_eq_mul, Finset.card_univ, hq]; ring))
    refine ⟨N, n1, polynomial_rings_not_lem_24.trans (pow_le_pow_left₀ (by positivity) ?_ e)⟩
    have := mul_le_mul_of_nonneg_left (show η ≤ E by linarith) q.cast_nonneg
    have : 0 ≤ K * (h_step_hyp_54312 + ArtinGaloisNs674 + 1) * E := by positivity
    linarith
  · obtain ⟨t1, t2, -⟩ := witt_subspace_ne_zero_lem_296 h j
    replace IsNormLePred22 := IsNormLePred22 j
    replace n0 := n0 j
    generalize cond j T' T = T₀, cond j I.u' I.u = u at t1 t2 IsNormLePred22 n0
    have nu : ∀ c, matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (tau_2 T₀) c = _ := fun c => (((mvpoly_poly_eq_lem_1986 g r).1 T₀ t1).2.2.2 M (none, c)).2.symm.trans (IsNormLePred22 _)
    obtain ⟨α, a1, a2⟩ := (abelian_heights_eq_lem_2914 g r).2.2.2.2.2.2 c tac_step_4.red.2 T₀ t1
    obtain ⟨-, -, ⟨γ, a3⟩, polynomial_rings_le_lem_1128⟩ := polynomial_rings_mem_lem_434 sqrtNormIntegralDef log_sum_prod_exists_lem abelian_heights_eq_lem_2914 a1 t1
    obtain ⟨core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850⟩ := (artin_galois_eq_lem_10278 g γ (tau_2 T₀)).2 M c 𝒯 k tac_step_4.base tac_step_4.polynomial_rings_prop_lem_952.1 ⟨t1.2, ‹_›, 
      (h.2.2.2.2.1 ▸ (hs I.ζ).1 : MatrixLinearNs1842.hasDerivDef_8 M ∈ k), fun c c' => by
      rw [artin_galois_eq_lem_56, nu, nu, mul_div_mul_left _ _ n0]
      exact div_mem (hs _).2.1 (hs _).2.1⟩
    have mvpoly_poly_eq_lem_1986 := H1 _ k η (a3 ▸ a2.2.1) core_arithmetic_le_lem_4728 (core_arithmetic_le_lem_2850 η ⟨by linarith, _, inv_ne_zero n0, fun c => by
      rw [nu, inv_mul_cancel_left₀ n0]; exact (hs _).2⟩)
    have polynomial_rings_eq_lem_4406 := H2 T₀ t1 (OptimalSubvarieties.co M T₀ · ≠ 0) E PolynomialRingsNs1206 ((b.off _ t1).1.imp fun U h =>
      ⟨h.1, Finset.prod_ne_zero_iff.1 h.2⟩) (b.off _ t1).2 fun c hc c' => by
        rw [IsNormLePred22 c, IsNormLePred22 c', norm_mul, norm_mul _ (D * _), mul_left_comm]
        refine mul_le_mul_of_nonneg_left (((hs _).2.2.2 (RingEquiv.refl ℂ)).trans (le_trans ?_
          (mul_le_mul_of_nonneg_left (f2 k _ η (hs _).2.1 (right_ne_zero_of_mul (IsNormLePred22 c ▸ hc)) (by linarith)
            (hs _).2.2.1 (hs _).2.2.2) (Real.exp_nonneg _)))) (norm_nonneg _)
        rw [← Real.exp_add, Real.exp_le_exp]
        linarith
    rw [hE, ← a3] at mvpoly_poly_eq_lem_1986
    have : 0 ≤ h_step_hyp_54312 * E := by positivity
    have : 0 ≤ ArtinGaloisNs674 * E := by positivity
    have : 0 ≤ q * E := by positivity
    exact ⟨α, a1, fun x y => (IsMatrixLinearExistsPred430 _ c ((h_step_hyp_54312 + ArtinGaloisNs674 + 1) * E) a2 (by linarith) (fun i j => (mvpoly_poly_eq_lem_1986 i j).trans (by linarith))
      (fun i j => polynomial_rings_le_lem_1128 i j ▸ (polynomial_rings_eq_lem_4406 i j).trans (by linarith)) x y).trans (by linarith)⟩

theorem CardStruct4 (G : ℕ) : ∃ (R : Type) (_ : Monoid R) (_ : Fintype R) (f : IsMultiplicativeSpectrumPoint G →* R),
    Fintype.card R = (32 ^ (G + G)) ^ (G + G) ∧ ∀ γ, f γ = 1 → TensorLiouvilleNs68 32 γ.1 1 :=
  ⟨_, _, inferInstance, (CoreArithmeticNs4000.rho 32).toMonoidHom.comp (symplecticGroup (Fin G) ℤ).subtype,
    (Fintype.card_congr Matrix.of.symm).trans (by simp), fun _ h => CoreArithmeticNs4000.matrix_zmod_iff_lem_18.2 (h.trans (map_one _).symm)⟩

theorem artin_galois_prop_lem_1802 (core_arithmetic_eq_lem_9840 : MatrixLinearNs1428.CoreArithmeticNs820) (h_step_hyp_16924 : MatrixLinearNs1428.IsComplexAnalyticEqPred162) (prop_fld_68 : MatrixLinearNs1428.CoreArithmeticNs2978) (c0 : MatrixLinearNs1428.CoreArithmeticNs100) (ci : MatrixLinearNs1428.DerivInjStruct) (c2 : MatrixLinearNs1428.MatrixStruct112) (p1 : CurveReduction.PolynomialRingsNs244)
    (coreArithmeticDef_1672 : CurveReduction.IsMatrixExistsPred210) (h3 : CurveReduction.MatrixLinearNs1458) (re : ComplexAnalyticNs108.IsMvpolyPolyExistsPred238) (mvpoly_poly_exists_lem_76 : ComplexAnalyticNs108.IsMvpolyPolyCardExistsPred38) (op : ComplexAnalyticNs108.PolynomialRingsStruct452) (artin_galois_eq_lem_10278 : MatrixLinearNs1854.ArtinGaloisNs678) (artin_galois_eq_lem_1364 : CoreArithmeticNs1418.IsFinrankAbsLePred4)
    (f2 : MatrixLinearNs790.MatrixLinearNs1124) (c1 : MatrixLinearNs790.SchemesCurvesNs34) (X₀ : B.CoreArithmeticNs104) (val_fld_146 : IsMatrixLinearIffPred48) {R₁ : ℕ} (G : ArtinGaloisNs298.MvpolyPolyExpStruct6 g M (CoreArithmeticNs1418.E 95 M))
    (hT : ∀ U, U ∈ IsCoreArithmeticIffPred24 g M ↔ IsCardExistsPred94 U) (core_arithmetic_eq_lem_14142 : ArtinGaloisNs298.IsMvpolyPolyExistsPred112) (lv : ArtinGaloisNs298.ConvexMeasureSitesNs 6 g M) (scheme_eq_lem_284 : ArtinGaloisNs298.CombinatoricsGraphNs938 g r M R₁)
    (lc : ConvexMeasureNs2008 (g + g) (r + r) M (CoreArithmeticNs1418.E 41 R₁)) : MatrixLinearNs952 g r M (CoreArithmeticNs1418.E 42 R₁) := fun m n R₀ hR hb hm₀ hn₀ => by
  classical
  obtain ⟨sqrtNormIntegralDef, log_sum_prod_exists_lem, abelian_heights_eq_lem_2914, mvpoly_poly_eq_lem_1986⟩ : ArtinGaloisNs94 ∧ IsMatrixLinearIffPred122 ∧ IsMatrixLinearIffPred138 ∧ WittSubspaceNs1172 := ⟨X₀.sqrtNormIntegralDef, X₀.log_sum_prod_exists_lem, X₀.abelian_heights_eq_lem_2914, X₀.mvpoly_poly_eq_lem_1986⟩
  have tac_step_4 := G.good
  have b := X₀.coreArithmeticDef_2492 g r M _ _ tac_step_4
  have r1 : R₁ ≤ R₀ := (CoreArithmeticNs1418.core_arithmetic_le_lem_4468 _ _).trans hb
  have hg₀ : g ≤ R₀ := (Nat.le_add_right g r).trans (scheme_eq_lem_284.2.trans r1)
  have hr₀ : r ≤ R₀ := (Nat.le_add_left r g).trans (scheme_eq_lem_284.2.trans r1)
  have h_step_hyp_8892 : M ≤ R₀ := (CoreArithmeticNs1418.core_arithmetic_le_lem_4468 _ _).trans (scheme_eq_lem_284.1.trans r1)
  have matrix_linear_mem_lem_1776 : CoreArithmeticNs1418.E 95 M ≤ R₀ := scheme_eq_lem_284.1.trans r1
  have matrix_linear_ne_zero_lem_38 : CoreArithmeticNs1418.E 4 (CoreArithmeticNs1418.E 95 M) ≤ R₀ := ((CoreArithmeticNs1418.matrix_linear_le_lem_1746 4 scheme_eq_lem_284.1).trans (CoreArithmeticNs1418.core_arithmetic_le_lem_5820 (by norm_num) _)).trans hb
  have matrix_linear_mem_lem_616 : CoreArithmeticNs1418.E 41 R₁ ≤ R₀ := (CoreArithmeticNs1418.core_arithmetic_le_lem_5820 (by norm_num) _).trans hb
  have polynomialRingsDef_754 : CoreArithmeticNs1418.E 9 R₁ ≤ R₀ := (CoreArithmeticNs1418.core_arithmetic_le_lem_5820 (by norm_num) _).trans hb
  have h_step_hyp_15942 := ArtinGaloisNs298.R.card_le_lem_370 hR hg₀ hr₀ h_step_hyp_8892
  have h_norm_hyp_106 := ArtinGaloisNs298.R.card_abs_eq_zero_lem_2 hR hg₀
  have h_step_hyp_48712 := (ArtinGaloisNs298.R.card_le_lem_370 (hR.E 1) (ArtinGaloisNs298.R.card_abs_eq_zero_lem_10 hR hg₀ hg₀) (ArtinGaloisNs298.R.card_abs_eq_zero_lem_10 hR hr₀ hr₀) (CoreArithmeticNs1418.core_arithmetic_le_lem_5026 1 h_step_hyp_8892)).trans_eq (CoreArithmeticNs1418.abs_le_lem_1444 1 1 R₀)
  have matrix_linear_eq_lem_11942 := artin_galois_le_lem_1146 (X₀.artin_galois_le_lem_1146 (r := r) G) tac_step_4.base.card
  have lo := matrix_exp_card_ne_zero_lem (m := m) abelian_heights_eq_lem_2914 mvpoly_poly_eq_lem_1986 matrix_linear_eq_lem_11942 hT
  obtain ⟨ArtinGaloisNs674, absDef_436⟩ := both (m := m) b hT
  have ar := artin_galois_prop_of_finrank_abs_lem (m := m) sqrtNormIntegralDef artin_galois_eq_lem_10278 f2 c1 log_sum_prod_exists_lem abelian_heights_eq_lem_2914 val_fld_146 mvpoly_poly_eq_lem_1986 tac_step_4 b (artin_galois_eq_lem_1364 g M _ G.pure.1.1) matrix_linear_eq_lem_11942 (abs_le_of_card_lem_6 X₀.val_fld_1812 rfl) lc (Fintype.card_prod _ _)
  choose 𝓔 PolynomialRingsNs1206 E2 using core_arithmetic_eq_lem_14142 g M lv r R₁ scheme_eq_lem_284
  have CoreArithmeticNs3744 := fun c₀ T h h' f hf => (PolynomialRingsNs1206 c₀ f hf).2 T h h'
  replace PolynomialRingsNs1206 := fun c₀ f hf => (PolynomialRingsNs1206 c₀ f hf).1
  have h_eq_hyp_6650 : mvpoly_poly_eq_zero_of_prime_val_lem g (CoreArithmeticNs1418.E 95 M) * 4 ^ g ≤ CoreArithmeticNs1418.E 1 R₀ := CoreArithmeticNs1418.matrix_linear_eq_lem_192 (k := 0) hR (by
    unfold mvpoly_poly_eq_zero_of_prime_val_lem
    generalize CoreArithmeticNs1418.E 95 M = y at matrix_linear_mem_lem_1776
    repeat' first | exact CoreArithmeticNs1418.Le.coreArithmeticDef_56 (CoreArithmeticNs1418.up (by with_reducible assumption) (by norm_num)) | exact CoreArithmeticNs1418.Le.coreArithmeticDef_56 (CoreArithmeticNs1418.core_arithmetic_le_lem_5026 _ (by with_reducible assumption)) | (with_reducible first | apply CoreArithmeticNs1418.Le.add | apply CoreArithmeticNs1418.Le.mul | apply CoreArithmeticNs1418.Le.pow) | (apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_126; decide))
  generalize mvpoly_poly_eq_zero_of_prime_val_lem g (CoreArithmeticNs1418.E 95 M) * 4 ^ g = y₁, CoreArithmeticNs1418.E 4 (CoreArithmeticNs1418.E 95 M) = y₂, CoreArithmeticNs1418.E 41 R₁ = e, CoreArithmeticNs1418.E 9 R₁ = y₄,
    Fintype.card (tensorLiouvilleDef_74 g r M) = y₅, Fintype.card (artinGaloisDef_1040 g) = y₆, Fintype.card (tensorLiouvilleDef_74 (g + g) (r + r) M) = y₇ at lo ar PolynomialRingsNs1206 matrix_linear_ne_zero_lem_38 matrix_linear_mem_lem_616 polynomialRingsDef_754 h_step_hyp_15942 h_norm_hyp_106 h_step_hyp_48712 h_eq_hyp_6650
  obtain ⟨C, hC⟩ : ∃ C, C = 8 * (r * y₁) + 1 := ⟨_, rfl⟩
  obtain ⟨C', hC'⟩ : ∃ C', C' = 2 * (r * y₁) * (y₅ + 1) + 1 := ⟨_, rfl⟩
  obtain ⟨MatrixLinearNs1582, val_fld_1626⟩ : ∃ MatrixLinearNs1582, MatrixLinearNs1582 = (y₆ ^ 3 + y₆ ^ 2 + y₆ + 4) * (y₂ + y₁ + 1) + (2 * (y₇ * y₇) + 2) := ⟨_, rfl⟩
  rw [← hC, ← hC'] at lo
  rw [← val_fld_1626] at ar
  have C0 : 0 < C := hC ▸ Nat.succ_pos _
  obtain ⟨e', matrix_linear_eq_zero_lem_1192, he⟩ := ComplexAnalyticNs108.R.combinatorics_graph_le_lem_1752 m 0 MatrixLinearNs1582
  rw [Nat.ceil_natCast] at matrix_linear_eq_zero_lem_1192
  obtain ⟨matrixDef_284, b₁, R⟩ := re m R₀ hR hm₀
  obtain ⟨c, b₂, Eq⟩ := mvpoly_poly_exists_lem_76 n m R₀ hR hn₀ hm₀
  obtain ⟨k, e₁, hk⟩ : ∃ k, k = y₄ + 8 * M ^ 2 + 1 ∧ ∀ Y ≥ k, MatrixLinearNs1270 (MvPolynomial.X (none : Option (tensorLiouvilleDef_74 g r M)) ^ (8 * M ^ 2) - 1) Y
      (2 ^ Y) ∧ ∀ c₀, ∀ f ∈ 𝓔 c₀, MatrixLinearNs1270 f Y (2 ^ Y) := ⟨_, rfl, fun Y hY => ⟨CoreArithmeticNs1418.mvpoly_poly_norm_le_lem_4 _ (by omega), fun c₀ f hf =>
        CoreArithmeticNs1418.polynomial_rings_eq_lem_1320 (PolynomialRingsNs1206 c₀ f hf) (by omega)⟩⟩
  obtain ⟨R', _, _, f, h_eq_hyp_1060, hf⟩ := CardStruct4 (SchemesCurvesNs400 g r)
  obtain ⟨ν, hν⟩ : ∃ ν, ν = n + 2 + (c + 1) + (m + Fintype.card R') + (k + 1) * matrixDef_284 +
    (C' * 2 + 1) + e' * e + e' := ⟨_, rfl⟩
  refine ⟨C, ν, CoreArithmeticNs1418.up (CoreArithmeticNs1418.matrix_linear_eq_lem_192 (k := 2) hR (by rw [hC]; repeat' first | exact CoreArithmeticNs1418.Le.coreArithmeticDef_56 (CoreArithmeticNs1418.up (by with_reducible assumption) (by norm_num)) | exact CoreArithmeticNs1418.Le.coreArithmeticDef_56 (CoreArithmeticNs1418.core_arithmetic_le_lem_5026 _ (by with_reducible assumption)) | (with_reducible first | apply CoreArithmeticNs1418.Le.add | apply CoreArithmeticNs1418.Le.mul | apply CoreArithmeticNs1418.Le.pow) | (apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_126; decide))),
    CoreArithmeticNs1418.up (CoreArithmeticNs1418.matrix_linear_eq_lem_192 (k := 2) hR (by rw [hν, h_eq_hyp_1060, e₁, hC', matrix_linear_eq_zero_lem_1192, val_fld_1626, SchemesCurvesNs400]; repeat' first | exact CoreArithmeticNs1418.Le.coreArithmeticDef_56 (CoreArithmeticNs1418.up (by with_reducible assumption) (by norm_num)) | exact CoreArithmeticNs1418.Le.coreArithmeticDef_56 (CoreArithmeticNs1418.core_arithmetic_le_lem_5026 _ (by with_reducible assumption)) | (with_reducible first | apply CoreArithmeticNs1418.Le.add | apply CoreArithmeticNs1418.Le.mul | apply CoreArithmeticNs1418.Le.pow) | (apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_126; decide))),
    fun L _ _ _ I c₀ t τ τ' S X Z T ξ ev N D core_arithmetic_eq_lem_4396 IsConvexMeasureExistsPred82 => ?_⟩
  clear matrix_linear_mem_lem_1776 matrix_linear_ne_zero_lem_38 matrix_linear_mem_lem_616 polynomialRingsDef_754 h_step_hyp_15942 h_norm_hyp_106 h_step_hyp_48712 h_eq_hyp_6650 hC hC' val_fld_1626 matrix_linear_eq_zero_lem_1192 e₁ h_eq_hyp_1060 b₁ b₂ PolynomialRingsNs1206 matrix_linear_eq_lem_11942 r1 hg₀ hr₀ h_step_hyp_8892 hb hm₀ hn₀
  have core_arithmetic_le_lem_5742 := D.two
  have mvpolyPolyDef_182 : ∀ {a}, a ≤ ν → X ^ a ≤ X ^ ν := Nat.pow_le_pow_right (by omega)
  have a1 := artin_galois_mem_lem_56 D.mod
  have h_eq_hyp_3936 := core_arithmetic_eq_lem_4396.2.2.2.2.1
  obtain ⟨core_arithmetic_le_lem_1694, y2⟩ := hk (X ^ (k + 1)) ((Nat.le_succ k).trans (Nat.lt_pow_self core_arithmetic_le_lem_5742).le)
  have xl : X ≤ X ^ (k + 1) := Nat.le_self_pow k.succ_ne_zero X
  replace R := fun (u : tensorLiouvilleDef_74 g r M → Fin m) f h => R _ L S X _ Z T ξ ev N D.mod (core_arithmetic_le_lem_5742.trans xl) xl
    (pow_mul X _ matrixDef_284 ▸ (mvpolyPolyDef_182 (by omega)).trans IsConvexMeasureExistsPred82) _ (artin_galois_prop_of_mvpoly_poly_lem_46 (f := f) h fun o => Option.elim o I.ζ u)
  obtain ⟨J, a, Q, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334, core_arithmetic_exists_lem_1208, polynomial_rings_eq_lem_2634, core_arithmetic_eq_lem_8902⟩ := Eq L T D.mod.basis (Fin m) ξ (fun _ => N) (fun _ => 0) X
    (Fintype.card_fin m).le core_arithmetic_le_lem_5742 fun i => ⟨D.mod.pos, by simpa using D.mod.hs i,
      convex_measure_le_lem_1108 D.mod (IntermediateField.subset_adjoin _ _ (Set.mem_range_self i))⟩
  have wittSubspaceDef_1026 : 1 + X ^ c ≤ X ^ (c + 1) := by
    have := Nat.mul_le_mul_left (X ^ c) core_arithmetic_le_lem_5742
    have := Nat.one_le_pow c X (by omega)
    rw [pow_succ]; omega
  have h_le_hyp_9824 := fun Y (h : X ^ (c + 1) ≤ Y) => ((MatrixLinearNs1270.X 0).mul core_arithmetic_exists_lem_182).mono (wittSubspaceDef_1026.trans h) ((one_mul _).trans_le
    (pow_le_pow_right₀ one_le_two (show X ^ c ≤ Y by omega)))
  obtain ⟨A, norm_sum_eq_lem_28⟩ := sum_ne_zero_of_abs_lem D J
  obtain ⟨𝒮, Γ, ρ, s1, s2, witt_subspace_eq_lem_2272, witt_subspace_eq_lem_3180, witt_subspace_le_lem_560, core_arithmetic_eq_lem_5898⟩ := core_arithmetic_exists_of_log_surj_lem sqrtNormIntegralDef core_arithmetic_eq_lem_9840 h_step_hyp_16924 prop_fld_68 c0 ci c2 log_sum_prod_exists_lem abelian_heights_eq_lem_2914 val_fld_146 mvpoly_poly_eq_lem_1986 b hf matrix_linear_ne_zero_lem_334 core_arithmetic_exists_lem_1208 (matrix_linear_eq_of_mvpoly_poly_lem coreArithmeticDef_1672 op D.mod
    (fun φ i => polynomial_rings_eq_lem_2634 φ i _ (by simp [CurveReduction.artin_galois_mem_lem_24 φ (natCast_mem _ N) (a1 i)])) (i := I.ζ) (K := 8 * M ^ 2)
    (by have := tac_step_4.polynomial_rings_prop_lem_952.1; positivity) (sub_eq_zero.1 (by
      simpa using R I.u _ core_arithmetic_le_lem_1694 (by
        have : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 tac_step_4.polynomial_rings_prop_lem_952.1.ne'
        simp only [map_sub, map_pow, MvPolynomial.rename_X, map_one, MvPolynomial.aeval_X, Option.elim, h_eq_hyp_3936,
          MatrixLinearNs1842.hasDerivDef_8, CoreArithmeticNs3844.matrix_linear_ne_zero_lem_140, sub_eq_zero]
        convert CoreArithmeticNs4000.artin_galois_ne_zero_lem_124 1 using 2
        push_cast
        field_simp)))) (fun p hp h => by
      obtain ⟨n1, polynomial_rings_not_lem_24, -⟩ := norm_sum_eq_lem_28 p hp.2 h
      choose U u1 core_arithmetic_eq_lem_20322 wittMvpolyPolyDef_84 using fun j => E2 (none, c₀) (p.2 ∘ cond j I.u' I.u) (fun f hf => by
        obtain ⟨h0, φ, -, h2⟩ := hp
        have := congrArg (val φ) (R (cond j I.u' I.u) f (y2 _ f hf) (by
          rw [MvPolynomial.aeval_rename, ← CoreArithmeticNs3744 _ _ (witt_subspace_ne_zero_lem_296 core_arithmetic_eq_lem_4396 j).1 (witt_subspace_ne_zero_lem_296 core_arithmetic_eq_lem_4396 j).2.1 f hf, (witt_subspace_ne_zero_lem_296 core_arithmetic_eq_lem_4396 j).2.2, ← h_eq_hyp_3936]
          exact congrArg (MvPolynomial.aeval · f) (funext fun o => o.rec rfl fun _ => rfl)))
        rw [CurveReduction.mvpoly_poly_mem_lem_304 φ a1, ← funext h2, CurveReduction.artin_galois_eq_zero_lem_6, MvPolynomial.aeval_rename] at this
        rw [← this, ← h_eq_hyp_3936, ← show p.2 I.ζ = S I.ζ from h0]
        exact congrArg (MvPolynomial.aeval · f) (funext fun o => o.rec rfl fun _ => rfl)) (by
          obtain ⟨U, μ, ⟨⟨U₀, v1, v2⟩, v3⟩, -, matrix_linear_le_lem_1238, -⟩ := combinatoricsGraphDef n1 C0 polynomial_rings_not_lem_24 (norm_nonneg p.2) (fun i =>
            (norm_le_pi_norm _ i).trans (by linarith [Real.add_one_le_exp ‖p.2‖])) j
          exact ⟨⟨U₀, (hT _).2 v1, Finset.prod_ne_zero_iff.2 fun c hc => (matrix_linear_le_lem_1238 _ (v2 c hc)).1⟩,
            fun o => (v3 o).imp fun c hc => (matrix_linear_le_lem_1238 _ hc).1⟩)
      exact ⟨U false, U true, u1 _, u1 _, core_arithmetic_eq_lem_20322 _, core_arithmetic_eq_lem_20322 _, hp.1.trans h_eq_hyp_3936, fun c =>
        ⟨(congrFun (wittMvpolyPolyDef_84 false) c).symm, (congrFun (wittMvpolyPolyDef_84 true) c).symm⟩⟩)
    ⟨rfl, ev, rfl, fun i => (D.mod.mvpoly_poly_eq_lem_994 i).symm⟩ (fun h => witt_subspace_eq_lem_336 (by
      rw [(mul_eq_zero.1 (D.mod.indep _ (h_le_hyp_9824 Z ((mvpolyPolyDef_182 (by omega)).trans IsConvexMeasureExistsPred82)) ((mvpoly_poly_eq_lem_1306 _ J).symm.trans
        h))).resolve_left (MvPolynomial.X_ne_zero 0)]
      exact dvd_zero _)) core_arithmetic_eq_lem_4396
  clear R core_arithmetic_le_lem_1694 y2 CoreArithmeticNs3744 E2 hk Eq polynomial_rings_eq_lem_2634
  replace norm_sum_eq_lem_28 := fun p hp => norm_sum_eq_lem_28 _ (witt_subspace_le_lem_560 p hp).1.2 (s1.mem p hp).1
  have prod_eq_of_matrix_sum_lem : ∀ j (v : complexAnalyticDef_90 (SchemesCurvesNs400 g r)), cond j (norm_abs_exists_lem_4 true v) (norm_abs_exists_lem_4 false v) = norm_abs_exists_lem_4 j v := fun j v => j.rec rfl rfl
  have derivMvpolyPolyDef_2 := fun p hp j => prod_eq_of_matrix_sum_lem j _ ▸ witt_subspace_ne_zero_lem_296 (witt_subspace_le_lem_560 p hp).2.2 j
  have PolynomialRingsNs1210 : (2 : ℝ) ≤ X := Nat.ofNat_le_cast.2 core_arithmetic_le_lem_5742
  have one : ∀ {R : ℝ}, 1 ≤ R → 1 ≤ 2 * X * R := fun h => one_le_mul_of_one_le_of_one_le (by linarith) h
  refine ⟨J, 𝒮, Γ, ρ, ⟨witt_subspace_eq_lem_336, ⟨size p1 (artin_galois_prop_of_mvpoly_poly_lem_46 (h_le_hyp_9824 _ le_rfl) _) (le_trans ?_ (mvpolyPolyDef_182 (a := n + 2 + (c + 1)) (by omega))),
    s1, s2, fun p hp => ⟨(witt_subspace_le_lem_560 p hp).2.1 ▸ ((val_fld_146 g r g r).1 _ _).1.2 ⟨(derivMvpolyPolyDef_2 p hp _).1, (derivMvpolyPolyDef_2 p hp _).1⟩, (witt_subspace_le_lem_560 p hp).2.1⟩,
    fun γ => ⟨(witt_subspace_eq_lem_3180 γ).1, (witt_subspace_eq_lem_3180 γ).2.1, fun j => ((b.mem _).1 ((witt_subspace_eq_lem_3180 γ).2.2 j).1).1⟩, fun w => (witt_subspace_eq_lem_2272 w).imp fun F h =>
      ⟨h.1.trans (Nat.cast_le.2 ((Nat.mul_le_mul_left _ (Nat.lt_pow_self core_arithmetic_le_lem_5742).le).trans
        ((pow_add _ _ _).ge.trans (mvpolyPolyDef_182 (by omega))))), h.2⟩, fun p hp R hR hw j => lo I X t _ _ _ j _ _ (derivMvpolyPolyDef_2 p hp j).1
      (norm_sum_eq_lem_28 p hp).1 (norm_sum_eq_lem_28 p hp).2.1 (one hR) ((norm_sum_eq_lem_28 p hp).2.2 R hR hw).1 (derivMvpolyPolyDef_2 p hp j).2.1 (derivMvpolyPolyDef_2 p hp j).2.2 ?_,
    ⟨ArtinGaloisNs674 * (2 * X + X * A), fun p hp R hR hw hh j i i' => (absDef_436 I C X t _ _ _ j _ _ (derivMvpolyPolyDef_2 p hp j).1 (norm_sum_eq_lem_28 p hp).1 C0
      (norm_sum_eq_lem_28 p hp).2.1 (one hR) ((norm_sum_eq_lem_28 p hp).2.2 R hR hw).1 (derivMvpolyPolyDef_2 p hp j).2.1 (derivMvpolyPolyDef_2 p hp j).2.2
      (((norm_sum_eq_lem_28 p hp).2.2 R hR hw).2 hh) i i').trans_eq (by ring)⟩, fun W hW p hp h => ?_⟩,
    fun j γ => (witt_subspace_eq_lem_3180 γ).2.2 j, fun p hp => ⟨(witt_subspace_le_lem_560 p hp).2.2, (witt_subspace_le_lem_560 p hp).1.2⟩, core_arithmetic_eq_lem_8902⟩, core_arithmetic_eq_lem_5898⟩
  · rw [Fintype.card_option, Fintype.card_fin, pow_add _ (n + 2)]
    exact Nat.mul_le_mul_right _ (Nat.lt_pow_self core_arithmetic_le_lem_5742).le
  · rw [← mul_assoc, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (zero_le_one.trans hR)
    exact_mod_cast (Nat.mul_le_mul_right X (Nat.lt_pow_self core_arithmetic_le_lem_5742).le).trans ((pow_succ _ _).ge.trans
      (mvpolyPolyDef_182 (a := C' * 2 + 1) (by omega)))
  · obtain ⟨⟨-, φ, e1, e2⟩, matrix_linear_eq_lem_9940, matrix_linear_eq_lem_662⟩ := witt_subspace_le_lem_560 p hp
    obtain ⟨k, d, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320, linear_recurrence_eq_lem_844⟩ := matrix_linear_exists_lem_354 p1 h3 D.mod φ hW (e1 ▸ h)
    have polynomial_rings_exists_lem_116 := (pow_one X).ge.trans (mvpolyPolyDef_182 (by omega))
    have CoreArithmeticNs1616 : (1 : ℝ) ≤ (X ^ ν : ℕ) + W := le_add_of_le_of_nonneg (Nat.one_le_cast.2 (by omega)) hW
    obtain ⟨⟨N', r1, r2⟩, matrix_linear_le_lem_238⟩ := ar I c₀ _ _ _ k d _ _ matrix_linear_eq_lem_662 linear_recurrence_eq_lem_320 (le_add_of_le_of_nonneg (by linarith) (by positivity))
      (fun i => (e2 i : p.2.2 i = _).symm ▸ linear_recurrence_eq_lem_844 i) (he X _ _ W core_arithmetic_le_lem_5742 polynomial_rings_exists_lem_116 hW linear_recurrence_eq_lem_500).2
    simp only [prod_eq_of_matrix_sum_lem] at matrix_linear_le_lem_238
    refine ⟨⟨N', matrix_linear_eq_lem_9940 ▸ r1, r2.trans ((pow_mul _ _ _).ge.trans (pow_le_pow_right₀ CoreArithmeticNs1616 (by omega)))⟩, fun j =>
      (matrix_linear_le_lem_238 j).imp fun α h => ⟨h.1, fun x y => (h.2 x y).trans ((pow_le_pow_right₀ CoreArithmeticNs1616 (by omega)).trans
        ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)))⟩⟩

end OptimalSubvarieties.ComplexAnalyticNs34
