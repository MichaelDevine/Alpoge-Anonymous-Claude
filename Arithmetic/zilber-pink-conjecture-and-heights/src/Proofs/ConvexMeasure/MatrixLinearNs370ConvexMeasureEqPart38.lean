module

public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureLePart30
import Proofs.ConvexMeasure.ConvexMeasureNs1308ZmodEq496Part2
import Proofs.MatrixLinear.ConvexMeasureNs1308MatrixLinearLePart2
import Proofs.ConvexMeasure.MatrixLinearNs370SumLe470Part2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666 ConvexMeasureNs1308

private theorem convex_measure_eq_of_inj_lem_54 (A : Type) [Ring A] (p : ℕ) [CharP A p] {k : ℕ} (hk : k ≤ p) :
    Function.Injective fun v : Fin k => (((v : ℕ) : ℤ) : A) := by
  intro a b h
  simp only [Int.cast_natCast] at h
  exact Fin.ext (Nat.ModEq.eq_of_lt_of_lt ((CharP.natCast_eq_natCast A p).1 h)
    (a.2.trans_le hk) (b.2.trans_le hk))

theorem zmod_prop_lem_56 (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀) : ∀ᶠ s : Sc in val_eq_lem_8, ∀ (p : PolynomialRingsNs922 C₀ s.J)
    (W : primeZmodDef_40 p.1) [W.IsDense] (T : TowerConstants W n s.lam s.IsConvexMeasureLePred) (L : ConvexMeasureNs832 W.M W.mass) (j : ℕ),
    j < n → ∀ E₁ E₂, MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂) →
    ∃ χ : FilteredRingGrading L.S, ConvexMeasureExactNs χ (s.lam ^ 2) ∧ L.integralDef_50 χ ≠ ∞ ∧ (L.integralDef_50 χ).toReal ≤ s.lam ^ 4 ∧ ∀ i : ℤ,
      dist (L.artin_galois_eventually_lem_124 (i : AlgebraicClosure (ZMod (p.1 : ℕ))) χ)
        (T.q j (mvpolyPolyDef_42 E₁ E₂ i) ⊞₂ convexMeasureDef_912 s.IsConvexMeasureLePred s.lam • T.G j E₂) ≤ 3 := by
  filter_upwards [convex_measure_le_lem_3312 n C₀, convex_measure_le_lem_3816 2 2, convex_measure_le_lem_2518, convex_measure_le_lem_580] with s h_step_hyp_26082 hl hpos h_le_hyp_860
  intro p W _ T L j hj E₁ E₂ hE
  obtain ⟨ht, core_arithmetic_prop_lem_1342, h_le_hyp_4776⟩ := hpos
  have l1 : 1 ≤ s.lam := by linarith
  set k := ⌈s.lam⌉₊
  set R := ⌈s.lam * s.t⌉₊
  have abs_ne_zero_lem_140 : k ≤ (p.1 : ℕ) :=
    Nat.ceil_le.2 (h_le_hyp_4776.trans ((le_self_pow₀ (by linarith) (by omega)).trans p.2.1))
  have linear_recurrence_eq_lem_320 : 3 ≤ k := by exact_mod_cast (show (3 : ℝ) ≤ s.lam by nlinarith).trans (Nat.le_ceil _)
  have combinatorics_graph_le_lem_844 : (k : ℝ) ≤ 2 * s.lam := by linarith [Nat.ceil_lt_add_one (show 0 ≤ s.lam by linarith)]
  have h_le_hyp_11540 : (R : ℝ) ≤ 2 * (s.lam * s.t) := by
    linarith [Nat.ceil_lt_add_one (show 0 ≤ s.lam * s.t by nlinarith),
      show 1 ≤ s.lam * s.t by nlinarith]
  have ArtinGaloisNs2232 : (R : ℝ) ≤ s.lam ^ 2 := by nlinarith
  have hw : √(absDef_16 s.IsConvexMeasureLePred) ≤ 1 / 10 := (Real.sqrt_le_sqrt h_le_hyp_860.1).trans_eq (by
    rw [show (1 / 100 : ℝ) = (1 / 10) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)])
  obtain ⟨χ, h_step_hyp_13448, h_step_hyp_23934, h_step_hyp_9620, h_diff_eventually_hyp⟩ := matrix_linear_ne_of_prime_inj_lem L (p.1 : ℕ) (k := k) (by omega) (convex_measure_eq_of_inj_lem_54 _ _ abs_ne_zero_lem_140)
    (fun i : ℤ => T.q j (mvpolyPolyDef_42 E₁ E₂ i) ⊞₂ convexMeasureDef_912 s.IsConvexMeasureLePred s.lam • T.G j E₂) R (τ := s.convexMeasureDef_126 17) (β := 7 / 10)
    (fun i => h_step_hyp_26082 p W T j hj R (by simpa using Nat.le_ceil _)
      (by simpa using ArtinGaloisNs2232.trans (pow_le_pow_right₀ l1 (by norm_num))) E₁ E₂ i hE)
    (fun i => (T.core_arithmetic_le_lem_6334 j hj k _ i E₁ E₂ linear_recurrence_eq_lem_320 (convex_measure_eq_of_inj_lem_54 _ _ abs_ne_zero_lem_140) hE).trans
      (by nlinarith [mul_le_mul_of_nonneg_left hw (show 0 ≤ s.lam by linarith), Nat.le_ceil s.lam]))
  have ti1 : s.convexMeasureDef_126 17 ≤ 1 := pow_le_one₀ (inv_nonneg.2 (by linarith)) (inv_le_one_of_one_le₀ l1)
  refine ⟨χ, h_step_hyp_13448.mono ArtinGaloisNs2232, h_step_hyp_23934, h_step_hyp_9620.trans ?_, fun i => (h_diff_eventually_hyp i).trans (by linarith)⟩
  have := mul_le_mul combinatorics_graph_le_lem_844 (pow_le_pow_left₀ (Nat.cast_nonneg R) h_le_hyp_11540 2) (by positivity) (by linarith)
  nlinarith [mul_le_mul_of_nonneg_left hl (pow_nonneg (show 0 ≤ s.lam by linarith) 3)]

private theorem zmod_lt_lem (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀) (a : ℕ) : ∀ᶠ s : Sc in val_eq_lem_8,
    ∀ (p : PolynomialRingsNs922 C₀ s.J) (W : primeZmodDef_40 p.1) [W.IsDense] (T : TowerConstants W n s.lam s.IsConvexMeasureLePred)
    (L : ConvexMeasureNs832 W.M W.mass) (j : ℕ), j < n →
    ∀ {q' : ℕ} (X : towerBound → ZMod (s.matrix_linear_le_lem_4 n C₀ (ex n j + 1))) (Y : towerBound → ZMod q')
    (E : towerBound → ZMod ((p.1 : ℕ) ^ n)) yo (δ : ℝ)
    (y : W.M.F) (ξ : FilteredRingGrading L.S), PolynomialRingsNs1658 T j δ yo → MatrixLinearNs1134 X → MatrixLinearNs1134 E → Indep X (mvpoly_poly_eq_lem_28 Y E) → ConvexMeasureConeNs2 E y →
    dist y (convexMeasureDef_912 s.IsConvexMeasureLePred s.lam • T.G j E) ≤ s.convexMeasureDef_126 17 →
    (∀ v ≤ s.convexMeasureDef_254 C₀ + 1, card_abs_prod_le_lem (fun ω => tensor_liouville_le_lem_2 p.1 n (X ω) + ((v : ℤ) : ZMod _) * E ω ≠
      tensor_liouville_le_lem_2 p.1 n (mvpolyPolyDef_12 X (fun ω => v * core_arithmetic_iff_lem_206 Y ω) ω)) ≤ s.J⁻¹ ^ 3) →
    let z := fun i : Fin (s.convexMeasureDef_254 C₀ + 1) => yo (mvpolyPolyDef_12 X fun ω => ((i : ℕ) + 1 : ℕ) * core_arithmetic_iff_lem_206 Y ω) ⊞₂ y
    (∀ i, ConvexMeasureExactNs (z i) (s.lam ^ 5) ∧ norm_integral_eq_of_measurable_lem (z i) ≤ 2 * s.t ^ 2 * s.lam) →
    L.ConvexMeasureNs24 (zmodDef_310 _) (s.convexMeasureDef_126 16) z ξ →
    ConvexMeasureExactNs ξ (s.lam ^ 5) → PolynomialRingsNs1658 T j (δ + s.coreArithmeticDef_1504 a * s.lam) (IsConvexMeasureIffPred24 X (absDef_484 X (L.artin_galois_eventually_lem_124 0 ξ))) := by
  filter_upwards [convex_measure_le_lem_2000, zmod_prop_lem_64 h₀, zmod_prop_lem_56 n h₀, convex_measure_le_lem_3312 n C₀, convex_measure_ne_lem_86 n C₀,
      convex_measure_le_lem_3898, log_le_lem_962 n h₀ (ex n 0 + 1), convex_measure_le_lem_580, convex_measure_le_lem_386, convex_measure_le_lem_3206 a, convex_measure_le_lem_644, convex_measure_le_lem_2518,
      convex_measure_le_lem_3816 2 2]
    with s mvpoly_poly_submodule_exists_lem_6 h_step_hyp_31070 h_mem_hyp_2336 polynomial_rings_eq_lem_148 absDef_164 hhi diff_on_diff_exists_lem_8 h_le_hyp_860 h_log_eq_hyp_4 h_eq_hyp_6850 h_exists_hyp_116 hpos polynomial_rings_mem_of_mvpoly_poly_lem_170
  intro p W _ T L j hj q' X Y E yo δ y ξ h_coeff_eq_hyp_48 hX hE h_step_hyp_38152 hfy hy hwr z hz artin_galois_exists_of_submodule_matrix_lem h_step_hyp_53530
  obtain ⟨-, h_eq_hyp_7754⟩ := h_le_hyp_860
  obtain ⟨-, IsPolyCoeffNatDegLePred6, -, h_le_hyp_4630, -⟩ := h_log_eq_hyp_4
  obtain ⟨h_norm_lt_hyp_22, -, -⟩ := h_exists_hyp_116
  have l1 : 1 ≤ s.lam := by linarith [hpos.1, hpos.2.1]
  have h_step_hyp_41472 : ∀ {b c : ℕ}, b ≤ c → s.lam ^ b ≤ s.lam ^ c := fun h => pow_le_pow_right₀ l1 h
  let f : Fin (s.convexMeasureDef_254 C₀ + 1) → ZMod q' × ZMod ((p.1 : ℕ) ^ n) → ℤ :=
    fun i c => ((i : ℕ) + 1 : ℕ) * (c.1.val : ℤ)
  have h_step_hyp_13376 : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 Y E) y := hfy.mono inj_eq_lem_156
  have abelianHeightsDef_16 : ∀ i, ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 X (mvpoly_poly_eq_lem_28 Y E)) (z i) := fun i =>
    convex_measure_eq_lem_178 ((h_coeff_eq_hyp_48.eqv.polynomial_rings_exists_lem (convex_measure_eq_lem_6956 hX h_step_hyp_38152 (f i)).1).mono (convex_measure_eq_lem_260 (f i))) (h_step_hyp_13376.mono inj_eq_lem_156)
  have hsplit : CombinatoricsGraphNs2 L _ _ _ _ _ _ z _ :=
    mvpoly_poly_submodule_exists_lem_6 W L _ _ _ z ξ (h_step_hyp_31070 p) (fun i => ⟨abelianHeightsDef_16 i, hz i⟩) artin_galois_exists_of_submodule_matrix_lem h_step_hyp_53530
  have hu : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 X (mvpoly_poly_eq_lem_28 Y E)) (L.artin_galois_eventually_lem_124 0 ξ) := convex_measure_prop_lem_488 L h_norm_lt_hyp_22.le abelianHeightsDef_16 artin_galois_exists_of_submodule_matrix_lem 0
  have lt : s.lam * s.t ≤ s.lam ^ 2 := by nlinarith [hpos.2.1]
  have coreArithmeticDef_2748 : ((s.lam * s.t).toNNReal : ℝ) = s.lam * s.t :=
    Real.coe_toNNReal _ (by nlinarith [hpos.1])
  have artinGaloisDef_92 : ((s.t ^ 2).toNNReal : ℝ) = s.t ^ 2 := Real.coe_toNNReal _ (sq_nonneg _)
  refine ⟨(convex_measure_eq_lem_4758 hX (convex_measure_le_lem_1530 X _)).1, fun X' hX' F hF h_step_hyp_48996 => ?_, fun F F' hF => ?_⟩
  · have bound := convex_measure_prop_of_zmod_lem_54 (ε := Prod.snd) hj h_coeff_eq_hyp_48 hX h_step_hyp_38152 hE
      (fun i : Fin (s.convexMeasureDef_254 C₀ + 1) => ((i : ℕ) + 1 : ℕ)) f
      (fun i => (Int.cast_natCast _).symm) hu hsplit hy (a := (s.lam * s.t).toNNReal)
      (coreArithmeticDef_2748.trans_le (lt.trans (h_step_hyp_41472 (by norm_num))))
      (fun E₁ E₂ c => polynomial_rings_eq_lem_148 p W T j hj _ coreArithmeticDef_2748.ge (coreArithmeticDef_2748.trans_le (lt.trans (h_step_hyp_41472 (by norm_num)))) E₁ E₂ c)
      (fun E₁ E₂ h_exp_le_hyp_114 => by
        obtain ⟨χ, hχ, hfin, matrix_linear_eq_lem_5466, h_step_hyp_47996⟩ := h_mem_hyp_2336 p W T L j hj E₁ E₂ h_exp_le_hyp_114
        exact ⟨χ, hχ.mono (h_step_hyp_41472 (by norm_num)), hfin,
          (mul_le_mul_of_nonneg_left matrix_linear_eq_lem_5466 h_norm_lt_hyp_22.le).trans IsPolyCoeffNatDegLePred6, h_step_hyp_47996⟩)
      (fun i => hwr _ i.2) (absDef_164 p W T j hj) X' hX' F hF h_step_hyp_48996
    linarith
  · have core_arithmetic_ne_zero_lem_572 : (convexMeasureDef_912 s.IsConvexMeasureLePred s.lam : ℝ) * ((s.t ^ 2).toNNReal : ℝ) ≤ s.lam ^ 5 := by
      rw [artinGaloisDef_92]
      nlinarith [mul_le_mul_of_nonneg_right h_eq_hyp_7754 (sq_nonneg s.t), h_step_hyp_41472 (show 2 ≤ 5 by norm_num)]
    have bound := convex_measure_prop_of_zmod_lem_178 h_coeff_eq_hyp_48 hX h_step_hyp_38152 f h_step_hyp_13376 hu hsplit core_arithmetic_ne_zero_lem_572 (by linarith) (fun X' hX' => by
      refine hhi _ _ (convex_measure_eq_lem_3354 hX'.1) (by rw [artinGaloisDef_92]; nlinarith [hpos.2.1, hpos.1]) ?_
      have hq := diff_on_diff_exists_lem_8 (ex n j + 1) (by unfold ex; omega)
      rw [convex_measure_eq_lem_5852 hX'.1, hX'.H, ZMod.card, artinGaloisDef_92]
      nlinarith [mul_le_mul_of_nonneg_left hq (show 0 ≤ s.t by linarith [hpos.1])]) F F' hF
    linarith

theorem zmod_lt_lem_20 (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀) (a : ℕ) : ∀ᶠ s : Sc in val_eq_lem_8,
    ∀ (p : PolynomialRingsNs922 C₀ s.J) (CoreArithmeticNs632 : primeZmodDef_40 p.1) (S : ConvexMeasureIncNs CoreArithmeticNs632 n s.lam s.IsConvexMeasureLePred) (j : ℕ), j < n →
    ∀ (B : Box (s.matrix_linear_le_lem_4 n C₀ (ex n j + 1)) (s.matrix_linear_le_lem_4 n C₀ (ex n j)))
    (yo : (towerBound → ZMod (s.matrix_linear_le_lem_4 n C₀ (ex n j + 1))) → S.W.M.F) (δ R e : ℝ) (r : ℕ) (surjDef_24 : CoreArithmeticNs632.M.F),
    PolynomialRingsNs1658 S.T j δ yo → ConvexMeasureExactNs (yo B.X) R → norm_integral_eq_of_measurable_lem (yo B.X) ≤ s.t ^ 2 * s.lam →
    R + 3 * s.lam * s.t ≤ r * s.mvpolyPolyDef_720 16 →
    (r : ℝ) * s.mvpolyPolyDef_720 16 ≤ s.lam ^ 4 → IsConvexMeasureEqPred84 surjDef_24 (s.mvpolyPolyDef_720 16) (r * s.mvpolyPolyDef_720 16) →
    (∀ E, ConvexMeasureNs1482 s E (core_arithmetic_iff_lem_206 B.Y) → dist surjDef_24 (S.convexMeasureDef_4 (yo B.X ⊞₂ convexMeasureDef_912 s.IsConvexMeasureLePred s.lam • S.T.G j E)) ≤ e) →
    ∃ (u : S.W.M.F) (err : (Fin (2 * r) → Fin (s.convexMeasureDef_254 C₀ + 1)) → ℝ), (∀ σ, 0 ≤ err σ) ∧
      (𝔼 σ, err σ) ≤ 5 * r * (s.mvpolyPolyDef_720 16 : ℝ) ^ 2 ∧ ConvexMeasureExactNs u (R + 2 * s.lam * s.t) ∧
      PolynomialRingsNs1658 S.T j (δ + s.coreArithmeticDef_1504 a * s.lam) (IsConvexMeasureIffPred24 B.X (absDef_484 B.X u)) ∧
      ∀ σ, Function.Injective (zmodDef_310 (AlgebraicClosure (ZMod (p.1 : ℕ))) ∘ σ) →
        dist (injDef_116 CoreArithmeticNs632.mass (zmodDef_310 _) (s.mvpolyPolyDef_720 16) r (fun i => B.g (i + 1) • surjDef_24) σ 0) (S.convexMeasureDef_4 u) ≤
          √(err σ) + e + 1 := by
  filter_upwards [zmod_lt_lem n h₀ a, zmod_ne_lem_22 n h₀, zmod_prop_lem_64 h₀, convex_measure_le_lem_3898, convex_measure_le_lem_580, convex_measure_le_lem_386,
      convex_measure_le_lem_644, convex_measure_le_lem_2518, convex_measure_eventually_lem_10 n]
    with s h_step_hyp_4108 h_eq_hyp_4374 h_step_hyp_31070 hhi h_le_hyp_860 h_log_eq_hyp_4 h_exists_hyp_116 hpos core_arithmetic_eq_lem_4152
  intro p CoreArithmeticNs632 S j hj B yo δ R e r surjDef_24 h_coeff_eq_hyp_48 hR h_step_hyp_16176 h_step_hyp_38272 h_step_hyp_51420 hzb h_step_hyp_47996
  have := S.dense
  obtain ⟨hw, h_eq_hyp_7754⟩ := h_le_hyp_860
  obtain ⟨h_step_hyp_7972, -, h_step_hyp_8064, h_le_hyp_4630, h_le_hyp_10594⟩ := h_log_eq_hyp_4
  obtain ⟨h_norm_lt_hyp_22, -, hπ⟩ := h_exists_hyp_116
  obtain ⟨polynomial_rings_eq_lem_2624, core_arithmetic_prop_lem_1342, htJ⟩ := hpos
  rw [h_step_hyp_7972] at h_step_hyp_38272 h_step_hyp_51420
  obtain ⟨h_step_hyp_5320, h_step_hyp_11100⟩ := h_le_hyp_10594 r h_step_hyp_51420
  obtain ⟨E, hE, hXE, h_le_hyp_1368, hwr⟩ := h_eq_hyp_4374 p (ex n j) (by unfold ex; omega) B
  obtain ⟨L⟩ := convex_measure_nonempty_lem_8 S.W.M S.W.mass
  have hX := (convex_measure_iff_lem_102.1 (B.deriv_norm_eventually_lem (s.convex_measure_le_lem_1610 _ _ _) (s.convex_measure_le_lem_1610 _ _ _))).1
  have MatrixLinearNs1918 : 0 ≤ R := (convex_measure_eq_zero_lem_728 _).trans (hR.abs_le_lem_2132 S.W.mass).1
  have mvpoly_poly_val_lt_lem_4 : 1 ≤ s.lam * s.t := by nlinarith
  have matrix_linear_le_lem_368 : (s.t.toNNReal : ℝ) = s.t := Real.coe_toNNReal _ (by linarith)
  set y := convexMeasureDef_912 s.IsConvexMeasureLePred s.lam • (S.T.G j E).convex_measure_le_lem_8 s.t.toNNReal
  have polynomial_rings_eq_lem_7266 : ConvexMeasureConeNs2 E y :=
    convex_measure_eq_lem_7566 (fun g hg => by rw [convex_measure_eq_lem_6926, (S.T.convex_measure_le_lem_3974 j hj.le).eqv.polynomial_rings_exists_lem hE.1 g hg]) _
  have ry : ConvexMeasureExactNs y (2 * s.lam * s.t) := by
    refine ((convex_measure_eq_lem_1712 _ _).smul _).mono ?_
    rw [matrix_linear_le_lem_368]
    exact mul_le_mul_of_nonneg_right h_eq_hyp_7754 (by linarith)
  have matrix_exists_lem_224 : dist y (convexMeasureDef_912 s.IsConvexMeasureLePred s.lam • S.T.G j E) ≤ s.convexMeasureDef_126 17 := by
    rw [CoreArithmeticNs3666.convex_measure_eq_zero_lem, dist_comm]
    have hG := S.T.prop_fld_1926 j hj.le E hE.1
    refine hhi _ _ hG.2 (by rw [matrix_linear_le_lem_368]; nlinarith) ?_
    have hjn : (j : ℝ) ≤ n := Nat.cast_le.2 hj.le
    have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg (α := ℝ) j))
      (show (0 : ℝ) ≤ 100 * s.t by linarith)
    rw [hG.1, matrix_linear_le_lem_368]
    nlinarith
  set w := yo B.X ⊞₂ y with h_step_hyp_2108
  have h_step_hyp_17708 : ConvexMeasureExactNs w (R + 2 * s.lam * s.t) := hR.box ry
  have val_fld_864 : R + 2 * s.lam * s.t ≤ s.lam ^ 5 := by
    have := pow_le_pow_right₀ (show 1 ≤ s.lam by linarith) (show 4 ≤ 5 by norm_num)
    nlinarith
  have separable_eq_lem_16 : ∀ i : Fin (s.convexMeasureDef_254 C₀ + 1), ConvexMeasureExactNs (B.g (i + 1) • w) (R + 2 * s.lam * s.t) :=
    fun i => (convex_measure_prop_lem_1528 (δ := 0) _).1 h_step_hyp_17708
  have wittSubspaceDef_454 : (fun i : Fin (s.convexMeasureDef_254 C₀ + 1) => B.g (i + 1) • w) =
      fun i : Fin (s.convexMeasureDef_254 C₀ + 1) => yo (mvpolyPolyDef_12 B.X fun ω => ((i : ℕ) + 1 : ℕ) * core_arithmetic_iff_lem_206 B.Y ω) ⊞₂ y := by
    funext i
    rw [h_step_hyp_2108, convex_measure_eq_lem_3814, h_coeff_eq_hyp_48.eqv _ _ hX, B.mvpolyPolyDef_502, polynomial_rings_eq_lem_7266 _ (h_le_hyp_1368 _)]
  obtain ⟨ξ, hξ, h_step_hyp_28618⟩ := L.core_arithmetic_exists_of_closed_abs_lem (h_step_hyp_31070 p) h_norm_lt_hyp_22 (by linarith)
    (by
      have : 0 ≤ s.J⁻¹ := inv_nonneg.2 (by linarith)
      nlinarith [pow_nonneg (show 0 ≤ s.lam by linarith) 5]) _ separable_eq_lem_16
  obtain ⟨err, e0, e1, e2⟩ := log_card_sum_le_lem S L (ϑ := s.mvpolyPolyDef_720 16) (r := r)
    (by rw [← NNReal.coe_pos, h_step_hyp_7972]; exact h_norm_lt_hyp_22)
    (h_step_hyp_31070 p) (inv_nonneg.2 (by linarith)) h_step_hyp_5320 (by linarith)
    (by rw [h_step_hyp_7972]; linarith) (fun i => B.g (i + 1)) h_step_hyp_17708 hzb (h_step_hyp_7972 ▸ hξ)
  refine ⟨L.artin_galois_eventually_lem_124 0 ξ, err, e0, e1, (L.convex_measure_iff_lem_138 0).2 h_step_hyp_28618, ?_, fun σ hσ => (e2 σ hσ).trans ?_⟩
  · rw [wittSubspaceDef_454] at hξ
    refine h_step_hyp_4108 p S.W S.T L j hj B.X B.Y E yo δ y ξ h_coeff_eq_hyp_48 hX hE.1 hXE polynomial_rings_eq_lem_7266 matrix_exists_lem_224 hwr (fun i => ?_) hξ
      (h_step_hyp_28618.mono val_fld_864)
    dsimp only
    rw [← congrFun wittSubspaceDef_454 i, norm_integral_eq_of_measurable_lem, ← convex_measure_eq_zero_lem_972 (B.g (i + 1)), _root_.dist_smul, ← norm_integral_eq_of_measurable_lem]
    exact ⟨(separable_eq_lem_16 i).mono val_fld_864, by nlinarith [convex_measure_le_lem_1508 (yo B.X) y, (ry.abs_le_lem_2132 S.W.mass).1]⟩
  · have d1 := convex_measure_eq_lem_7224 (yo B.X) (convexMeasureDef_912 s.IsConvexMeasureLePred s.lam • S.T.G j E) (yo B.X) y
    rw [dist_self, dist_comm _ y, ← S.prime_iff_lem_38] at d1
    rw [h_step_hyp_7972]
    linarith [dist_triangle surjDef_24 (S.convexMeasureDef_4 (yo B.X ⊞₂ convexMeasureDef_912 s.IsConvexMeasureLePred s.lam • S.T.G j E)) (S.convexMeasureDef_4 w),
      h_step_hyp_47996 E hE]

end PlacedTensorLiouville.MatrixLinearNs370
