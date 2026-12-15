module
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureLePart30
import Proofs.ConvexMeasure.ConvexMeasureNs1308ZmodEq496Part2
import Proofs.MatrixLinear.ConvexMeasureNs1308MatrixLinearLePart2
import Proofs.ConvexMeasure.MatrixLinearNs370SumLe470Part2
import Proofs.ConvexMeasure.MatrixLinearNs370SumLe470Part2
public import Proofs.ConvexMeasure.ConvexMeasureBoxNsSitesConvexMeasureSites
public import Proofs.ConvexMeasure.ConvexMeasureNs1308ZmodNe6Part2
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureEqPart38

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
variable [Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureSitesNs]
open CoreArithmeticNs3666 ConvexMeasureNs1308
private theorem convex_measure_eq_of_inj_lem_54 (A : Type) [Ring A] (p : ℕ) [CharP A p] {k : ℕ} (hk : k ≤ p) :
    Function.Injective fun v : Fin k => (((v : ℕ) : ℤ) : A) := fun v w e => by
  simp only [Int.cast_natCast] at e
  exact Fin.ext (((CharP.natCast_eq_natCast A p).1 e).eq_of_lt_of_lt (v.2.trans_le hk) (w.2.trans_le hk))
theorem _root_.Arithmetic2.ConvexMeasureBoxNs.zmod_prop_lem_56 (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀)
    [Arithmetic2.ConvexMeasureBoxNs.AbelianHeightsNs314 (n : ℝ)] : ∀ᶠ s : Sc in Arithmetic2.ConvexMeasureBoxNs.val_eq_lem_8, ∀ (p : PolynomialRingsNs922 C₀ s.J) (W : primeZmodDef_40 p.1) [W.IsDense]
    (T : TowerConstants W n s.lam (Arithmetic2.ConvexMeasureBoxNs.IsConvexMeasureLePred s)) (L : ConvexMeasureNs832 W.M W.mass) (j : ℕ), j < n → ∀ E₁ E₂, MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂) →
    ∃ χ : FilteredRingGrading L.S, ConvexMeasureExactNs χ (s.lam ^ 2) ∧ L.integralDef_50 χ ≠ ∞ ∧ (L.integralDef_50 χ).toReal ≤ s.lam ^ 4 ∧ ∀ i : ℤ,
      dist (L.artin_galois_eventually_lem_124 (i : AlgebraicClosure (ZMod (p.1 : ℕ))) χ)
        (T.q j (mvpolyPolyDef_42 E₁ E₂ i) ⊞₂ convexMeasureDef_912 (Arithmetic2.ConvexMeasureBoxNs.IsConvexMeasureLePred s) s.lam • T.G j E₂) ≤ 3 := by
  filter_upwards [Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_3312 n C₀,
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_580,
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_386,
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_2518,
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_3816 2 2 (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_308 (by norm_num)) (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_54 (by intro _ _; omega)),
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_eventually_lem_46 3 (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_308 (by norm_num))] with s clip ⟨hw, _⟩
    ⟨_, _, _, hτ, _⟩ ⟨ht, hl, matrix_eq_zero_lem_168⟩ hl₂ h_step_hyp_1076 p W _ T L j hj E₁ E₂ hE
  have k₁ : s.lam ≤ ⌈s.lam⌉₊ := Nat.le_ceil _
  have k₂ : (⌈s.lam⌉₊ : ℝ) ≤ 2 * s.lam := by linarith [Nat.ceil_lt_add_one (show 0 ≤ s.lam by linarith)]
  have k₃ : 3 ≤ ⌈s.lam⌉₊ := by exact_mod_cast h_step_hyp_1076.trans k₁
  have abs_ne_zero_lem_140 : ⌈s.lam⌉₊ ≤ (p.1 : ℕ) := Nat.ceil_le.2 (le_trans (by nlinarith) (prime_card_le_lem_16 h₀ (by linarith) p))
  have R₂ : (⌈s.lam * (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s)⌉₊ : ℝ) ≤ 2 * (s.lam * (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s)) := by
    linarith [Nat.ceil_lt_add_one (show 0 ≤ s.lam * (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s) by positivity), show 1 ≤ s.lam * (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s) by nlinarith]
  have R₃ : (⌈s.lam * (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s)⌉₊ : ℝ) ≤ s.lam ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hl₂ (show 0 ≤ s.lam by linarith)]
  have root : √(absDef_16 (Arithmetic2.ConvexMeasureBoxNs.IsConvexMeasureLePred s)) ≤ 1 / 10 := Real.sqrt_le_iff.2 ⟨by norm_num, by linarith⟩
  obtain ⟨χ, range, fin, dg, sum_ne_zero_of_abs_lem⟩ := matrix_linear_ne_of_prime_inj_lem L p.1 (by omega) (convex_measure_eq_of_inj_lem_54 _ p.1 abs_ne_zero_lem_140) (MatrixLinearNs1182 T j E₁ E₂) ⌈s.lam * (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s)⌉₊
    (β := 7 / 10) (fun c => clip p W T j hj _ (Nat.le_ceil _)
      (R₃.trans (pow_le_pow_right₀ (by linarith) (by norm_num))) E₁ E₂ c hE) fun c =>
    (T.core_arithmetic_le_lem_6334 j hj _ _ c E₁ E₂ k₃ (convex_measure_eq_of_inj_lem_54 _ p.1 abs_ne_zero_lem_140) hE).trans <|
      calc 7 * s.lam * √(absDef_16 (Arithmetic2.ConvexMeasureBoxNs.IsConvexMeasureLePred s)) ≤ 7 * ⌈s.lam⌉₊ * (1 / 10) := by gcongr
        _ = _ := by ring
  refine ⟨χ, range.mono R₃, fin, dg.trans ?_, fun i => (sum_ne_zero_of_abs_lem i).trans (by linarith)⟩
  calc _ ≤ 2 * s.lam * (2 * (s.lam * (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s))) ^ 2 / 4 := by gcongr
    _ = s.lam ^ 3 * (2 * (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s) ^ 2) := by ring
    _ ≤ s.lam ^ 3 * s.lam := by gcongr
    _ = s.lam ^ 4 := by ring
private theorem _root_.Arithmetic2.ConvexMeasureBoxNs.zmod_lt_lem (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀) (a : ℕ)
    [Arithmetic2.ConvexMeasureBoxNs.AbelianHeightsNs314 (n : ℝ)] [Arithmetic2.ConvexMeasureBoxNs.AbelianHeightsNs314 (C₀ : ℝ)] (h_le_hyp_2918 : 2 * a + 3 ≤ Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureSitesNs.al) : ∀ᶠ s : Sc in Arithmetic2.ConvexMeasureBoxNs.val_eq_lem_8, ∀ (p : PolynomialRingsNs922 C₀ s.J) (W : primeZmodDef_40 p.1)
    [W.IsDense] (T : TowerConstants W n s.lam (Arithmetic2.ConvexMeasureBoxNs.IsConvexMeasureLePred s)) (L : ConvexMeasureNs832 W.M W.mass) (j : ℕ), j < n →
    ∀ {q' : ℕ} (X : towerBound → ZMod (s.matrix_linear_le_lem_4 n C₀ (ex n j + 1))) (Y : towerBound → ZMod q') (E : towerBound → ZMod ((p.1 : ℕ) ^ n)) yo (δ : ℝ)
    (y : W.M.F) (ξ : FilteredRingGrading L.S), PolynomialRingsNs1658 T j δ yo → MatrixLinearNs1134 X → MatrixLinearNs1134 E → Indep X (mvpoly_poly_eq_lem_28 Y E) → ConvexMeasureConeNs2 E y →
    dist y (convexMeasureDef_912 (Arithmetic2.ConvexMeasureBoxNs.IsConvexMeasureLePred s) s.lam • T.G j E) ≤ s.convexMeasureDef_126 17 →
    (∀ v ≤ s.convexMeasureDef_254 C₀ + 1, card_abs_prod_le_lem (fun ω => tensor_liouville_le_lem_2 p.1 n (X ω) + ((v : ℤ) : ZMod _) * E ω ≠
      tensor_liouville_le_lem_2 p.1 n (mvpolyPolyDef_12 X (fun ω => v * core_arithmetic_iff_lem_206 Y ω) ω)) ≤ s.J⁻¹ ^ 3) →
    let z := fun i : Fin (s.convexMeasureDef_254 C₀ + 1) => yo (mvpolyPolyDef_12 X fun ω => ((i : ℕ) + 1 : ℕ) * core_arithmetic_iff_lem_206 Y ω) ⊞₂ y
    (∀ i, ConvexMeasureExactNs (z i) (s.lam ^ 5) ∧ norm_integral_eq_of_measurable_lem (z i) ≤ 2 * (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s) ^ 2 * s.lam) → L.ConvexMeasureNs24 (zmodDef_310 _) (s.convexMeasureDef_126 16) z ξ →
    ConvexMeasureExactNs ξ (s.lam ^ 5) → PolynomialRingsNs1658 T j (δ + (Arithmetic2.ConvexMeasureBoxNs.coreArithmeticDef_1504 s) a * s.lam) (IsConvexMeasureIffPred24 X (absDef_484 X (L.artin_galois_eventually_lem_124 0 ξ))) := by
  filter_upwards [Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_2000,
    Arithmetic2.ConvexMeasureBoxNs.zmod_prop_lem_64 h₀,
    Arithmetic2.ConvexMeasureBoxNs.zmod_prop_lem_56 n h₀,
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_3312 n C₀,
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_ne_lem_86 n C₀,
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_3898,
    Arithmetic2.ConvexMeasureBoxNs.log_le_lem_962 n h₀ (ex n 0 + 1) (by unfold ex; omega),
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_580,
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_386,
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_3206 a (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_54 (by intro _ _; omega)),
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_644,
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_2518,
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_3816 2 2 (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_308 (by norm_num)) (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_54 (by intro _ _; omega))] with s splits MatrixLinearNs2798 polynomial_rings_mem_of_has_deriv_deriv_lem
    h_step_hyp_35038 mod h_step_hyp_14022 log ⟨_, hi⟩ ⟨_, matrix_linear_eq_lem_5466, _, hτ, _⟩ IsCardSumLePred6 ⟨val_fld_2606, _, _⟩ ⟨ht, hl, _⟩ hl₂ p W _ T L j hj q' X Y E yo δ y ξ
    h hX hE iX polynomial_rings_eq_lem_7266 hy wrap z hz hξ range
  clear h_le_hyp_2918
  let f : Fin (s.convexMeasureDef_254 C₀ + 1) → ZMod q' × ZMod ((p.1 : ℕ) ^ n) → ℤ := fun i c => ((i : ℕ) + 1 : ℕ) * (c.1.val : ℤ)
  have h_eq_hyp_1952 : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 Y E) y := polynomial_rings_eq_lem_7266.mono inj_eq_lem_156
  have abelianHeightsDef_16 : ∀ i, ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 X (mvpoly_poly_eq_lem_28 Y E)) (z i) := fun i =>
    convex_measure_eq_lem_178 ((h.eqv.polynomial_rings_exists_lem (convex_measure_eq_lem_6956 hX iX (f i)).1).mono (convex_measure_eq_lem_260 (f i))) (h_eq_hyp_1952.mono inj_eq_lem_156)
  have hs : CombinatoricsGraphNs2 L _ _ _ _ _ _ z _ := splits W L _ _ _ z ξ (MatrixLinearNs2798 p) (fun i => ⟨abelianHeightsDef_16 i, hz i⟩) hξ range
  have hu := convex_measure_prop_lem_488 L val_fld_2606.le abelianHeightsDef_16 hξ 0
  have pow : ∀ {b c : ℕ}, b ≤ c → s.lam ^ b ≤ s.lam ^ c := pow_le_pow_right₀ (by linarith)
  have lt : s.lam * (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s) ≤ s.lam ^ 2 := by nlinarith
  have h_eq_hyp_5800 : ((s.lam * (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s)).toNNReal : ℝ) = s.lam * (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s) := Real.coe_toNNReal _ (by nlinarith)
  have h_eq_hyp_3190 : (((Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s) ^ 2).toNNReal : ℝ) = (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s) ^ 2 := Real.coe_toNNReal _ (sq_nonneg _)
  refine ⟨(convex_measure_eq_lem_4758 hX (convex_measure_le_lem_1530 X _)).1, fun X' hX' F hF h_step_hyp_48996 => ?_, fun F F' hF => ?_⟩
  · refine (convex_measure_prop_of_zmod_lem_54 (ε := Prod.snd) hj h hX iX hE (fun i : Fin (s.convexMeasureDef_254 C₀ + 1) => ((i : ℕ) + 1 : ℕ)) f
      (fun i => (Int.cast_natCast _).symm) hu hs hy (a := (s.lam * (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s)).toNNReal)
      (h_eq_hyp_5800.trans_le (lt.trans (pow (by norm_num))))
      (fun E₁ E₂ c => h_step_hyp_35038 p W T j hj _ h_eq_hyp_5800.ge (h_eq_hyp_5800.trans_le (lt.trans (pow (by norm_num)))) E₁ E₂ c)
      (fun E₁ E₂ hE => ?_) (fun i => wrap _ i.2) (mod p W T j hj) X' hX' F hF h_step_hyp_48996).trans (by linarith)
    obtain ⟨χ, h_step_hyp_41522, fin, dg, sum_ne_zero_of_abs_lem⟩ := polynomial_rings_mem_of_has_deriv_deriv_lem p W T L j hj E₁ E₂ hE
    exact ⟨χ, h_step_hyp_41522.mono (pow (by norm_num)), fin, (mul_le_mul_of_nonneg_left dg val_fld_2606.le).trans matrix_linear_eq_lem_5466, sum_ne_zero_of_abs_lem⟩
  · refine (convex_measure_prop_of_zmod_lem_178 h hX iX f h_eq_hyp_1952 hu hs (a := ((Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s) ^ 2).toNNReal) ?_ (by linarith) (fun X' hX' => ?_) F F' hF).trans
      (by linarith)
    · rw [h_eq_hyp_3190]
      nlinarith [mul_le_mul_of_nonneg_right hi (sq_nonneg (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s)), pow (show 2 ≤ 5 by norm_num)]
    · refine h_step_hyp_14022 _ _ (convex_measure_eq_lem_3354 hX'.1) (by rw [h_eq_hyp_3190]; nlinarith) ?_
      have := log (ex n j + 1) (by unfold ex; omega)
      rw [convex_measure_eq_lem_5852 hX'.1, hX'.H, ZMod.card, h_eq_hyp_3190]
      nlinarith
theorem _root_.Arithmetic2.ConvexMeasureBoxNs.zmod_lt_lem_20 (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀) (a : ℕ)
    [Arithmetic2.ConvexMeasureBoxNs.AbelianHeightsNs314 (n : ℝ)] [Arithmetic2.ConvexMeasureBoxNs.AbelianHeightsNs314 (C₀ : ℝ)] (h_le_hyp_2918 : 2 * a + 3 ≤ Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureSitesNs.al) : ∀ᶠ s : Sc in Arithmetic2.ConvexMeasureBoxNs.val_eq_lem_8, ∀ (p : PolynomialRingsNs922 C₀ s.J) (CoreArithmeticNs632 : primeZmodDef_40 p.1)
    (S : ConvexMeasureIncNs CoreArithmeticNs632 n s.lam (Arithmetic2.ConvexMeasureBoxNs.IsConvexMeasureLePred s)) (j : ℕ), j < n → ∀ (B : Box (s.matrix_linear_le_lem_4 n C₀ (ex n j + 1)) (s.matrix_linear_le_lem_4 n C₀ (ex n j)))
    (yo : (towerBound → ZMod (s.matrix_linear_le_lem_4 n C₀ (ex n j + 1))) → S.W.M.F) (δ R e : ℝ) (r : ℕ) (surjDef_24 : CoreArithmeticNs632.M.F),
    PolynomialRingsNs1658 S.T j δ yo → ConvexMeasureExactNs (yo B.X) R → norm_integral_eq_of_measurable_lem (yo B.X) ≤ (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s) ^ 2 * s.lam → R + 3 * s.lam * (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s) ≤ r * s.mvpolyPolyDef_720 16 →
    (r : ℝ) * s.mvpolyPolyDef_720 16 ≤ s.lam ^ 4 → IsConvexMeasureEqPred84 surjDef_24 (s.mvpolyPolyDef_720 16) (r * s.mvpolyPolyDef_720 16) →
    (∀ E, ConvexMeasureNs1482 s E (core_arithmetic_iff_lem_206 B.Y) → dist surjDef_24 (S.convexMeasureDef_4 (yo B.X ⊞₂ convexMeasureDef_912 (Arithmetic2.ConvexMeasureBoxNs.IsConvexMeasureLePred s) s.lam • S.T.G j E)) ≤ e) →
    ∃ (u : S.W.M.F) (err : (Fin (2 * r) → Fin (s.convexMeasureDef_254 C₀ + 1)) → ℝ), (∀ σ, 0 ≤ err σ) ∧
      (𝔼 σ, err σ) ≤ 5 * r * (s.mvpolyPolyDef_720 16 : ℝ) ^ 2 ∧ ConvexMeasureExactNs u (R + 2 * s.lam * (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s)) ∧
      PolynomialRingsNs1658 S.T j (δ + (Arithmetic2.ConvexMeasureBoxNs.coreArithmeticDef_1504 s) a * s.lam) (IsConvexMeasureIffPred24 B.X (absDef_484 B.X u)) ∧
      ∀ σ, Function.Injective (zmodDef_310 (AlgebraicClosure (ZMod (p.1 : ℕ))) ∘ σ) →
        dist (injDef_116 CoreArithmeticNs632.mass (zmodDef_310 _) (s.mvpolyPolyDef_720 16) r (fun i => B.g (i + 1) • surjDef_24) σ 0) (S.convexMeasureDef_4 u) ≤ √(err σ) + e + 1 := by
  filter_upwards [Arithmetic2.ConvexMeasureBoxNs.zmod_lt_lem n h₀ a (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_54 (by intro _ _; omega)),
    Arithmetic2.ConvexMeasureBoxNs.zmod_ne_lem_6 n h₀,
    Arithmetic2.ConvexMeasureBoxNs.zmod_prop_lem_64 h₀,
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_3898,
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_580,
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_386,
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_644,
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_2518,
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_eventually_lem_10 n (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_1296 (n : ℝ))]
    with s shadow hat MatrixLinearNs2798 clip ⟨hw, hi⟩ ⟨mvpolyPolyDef_720, _, h_le_hyp_2314, hτ, IsConvexMeasureLePred64⟩ ⟨val_fld_2606, _, hπ⟩ ⟨ht, hl, matrix_eq_zero_lem_168⟩ hn p CoreArithmeticNs632 S j hj B yo δ R e r
    surjDef_24 h hR hm hr hr' hz he
  clear h_le_hyp_2918
  obtain ⟨E, hE, h_step_hyp_43428, mvpolyPolyDef_420, wrap⟩ := hat p (ex n j) (by unfold ex; omega) B
  obtain ⟨L⟩ := convex_measure_nonempty_lem_8 S.W.M S.W.mass
  have hX := (convex_measure_iff_lem_102.1 (B.deriv_norm_eventually_lem (s.convex_measure_le_lem_1610 _ _ _) (s.convex_measure_le_lem_1610 _ _ _))).1
  have hR₀ : 0 ≤ R := (convex_measure_eq_zero_lem_728 _).trans (hR.abs_le_lem_2132 S.W.mass).1
  have lt : 1 ≤ s.lam * (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s) := by nlinarith
  rw [mvpolyPolyDef_720] at hr hr'
  have coe : ((Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s).toNNReal : ℝ) = (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s) := Real.coe_toNNReal _ (by linarith)
  set y := convexMeasureDef_912 (Arithmetic2.ConvexMeasureBoxNs.IsConvexMeasureLePred s) s.lam • (S.T.G j E).convex_measure_le_lem_8 (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s).toNNReal
  have polynomial_rings_eq_lem_7266 : ConvexMeasureConeNs2 E y := convex_measure_eq_lem_7566 (fun g hg => by rw [convex_measure_eq_lem_6926, (S.T.convex_measure_le_lem_3974 j hj.le).eqv.polynomial_rings_exists_lem hE.1 g hg]) _
  have ry : ConvexMeasureExactNs y (2 * s.lam * (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s)) := ((convex_measure_eq_lem_1712 _ _).smul _).mono (by rw [coe]; gcongr)
  have hy : dist y (convexMeasureDef_912 (Arithmetic2.ConvexMeasureBoxNs.IsConvexMeasureLePred s) s.lam • S.T.G j E) ≤ s.convexMeasureDef_126 17 := by
    rw [CoreArithmeticNs3666.convex_measure_eq_zero_lem, dist_comm]
    refine clip _ _ (S.T.prop_fld_1926 j hj.le E hE.1).2 (by rw [coe]; nlinarith) ?_
    have : (j : ℝ) ≤ n := by exact_mod_cast hj.le
    rw [(S.T.prop_fld_1926 j hj.le E hE.1).1, coe]
    nlinarith [mul_le_mul_of_nonneg_left hw (j.cast_nonneg (α := ℝ))]
  have h_step_hyp_17708 : ConvexMeasureExactNs (yo B.X ⊞₂ y) (R + 2 * s.lam * (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s)) := hR.box ry
  have small : R + 2 * s.lam * (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s) ≤ s.lam ^ 5 := by
    linarith [pow_le_pow_right₀ (show 1 ≤ s.lam by linarith) (show 4 ≤ 5 by norm_num)]
  have separable_eq_lem_16 : ∀ i : Fin (s.convexMeasureDef_254 C₀ + 1), ConvexMeasureExactNs (B.g (i + 1) • (yo B.X ⊞₂ y)) (R + 2 * s.lam * (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s)) := fun i =>
    (convex_measure_prop_lem_1528 (δ := 0) _).1 h_step_hyp_17708
  have IsConvexMeasureExistsPred58 : (fun i : Fin (s.convexMeasureDef_254 C₀ + 1) => B.g (i + 1) • (yo B.X ⊞₂ y)) =
      fun i : Fin (s.convexMeasureDef_254 C₀ + 1) => yo (mvpolyPolyDef_12 B.X fun ω => ((i : ℕ) + 1 : ℕ) * core_arithmetic_iff_lem_206 B.Y ω) ⊞₂ y :=
    funext fun i => by rw [convex_measure_eq_lem_3814, h.eqv _ _ hX, B.mvpolyPolyDef_502, polynomial_rings_eq_lem_7266 _ (mvpolyPolyDef_420 _)]
  have hJ₀ : 0 ≤ s.J⁻¹ := inv_nonneg.2 (by linarith)
  obtain ⟨ξ, hξ, range⟩ := L.core_arithmetic_exists_of_closed_abs_lem (MatrixLinearNs2798 p) val_fld_2606 (by positivity)
    (le_trans (by gcongr; linarith [show 0 ≤ s.lam ^ 5 by positivity]) hπ) _ separable_eq_lem_16
  obtain ⟨err, e₀, e₁, e₂⟩ := log_card_sum_le_lem S L (ϑ := s.mvpolyPolyDef_720 16) (r := r) (by rw [← NNReal.coe_pos, mvpolyPolyDef_720]; exact val_fld_2606) (MatrixLinearNs2798 p) hJ₀
    (IsConvexMeasureLePred64 r hr').1 (by positivity) (by rw [mvpolyPolyDef_720]; linarith) (fun i => B.g (i + 1)) h_step_hyp_17708 hz (mvpolyPolyDef_720 ▸ hξ)
  refine ⟨L.artin_galois_eventually_lem_124 0 ξ, err, e₀, e₁, (L.convex_measure_iff_lem_138 0).2 range, ?_, fun σ hσ => (e₂ σ hσ).trans ?_⟩
  · refine shadow p S.W S.T L j hj B.X B.Y E yo δ y ξ h hX hE.1 h_step_hyp_43428 polynomial_rings_eq_lem_7266 hy wrap (fun i => ?_) (IsConvexMeasureExistsPred58 ▸ hξ)
      (range.mono small)
    rw [← IsConvexMeasureExistsPred58]
    refine ⟨(separable_eq_lem_16 i).mono small, ?_⟩
    rw [norm_integral_eq_of_measurable_lem, ← convex_measure_eq_zero_lem_972 (B.g (i + 1)), _root_.dist_smul, ← norm_integral_eq_of_measurable_lem]
    nlinarith [convex_measure_le_lem_1508 (yo B.X) y, (ry.abs_le_lem_2132 S.W.mass).1]
  · have h_eq_hyp_4466 := convex_measure_eq_lem_7224 (yo B.X) (convexMeasureDef_912 (Arithmetic2.ConvexMeasureBoxNs.IsConvexMeasureLePred s) s.lam • S.T.G j E) (yo B.X) y
    rw [dist_self, dist_comm _ y, ← S.prime_iff_lem_38] at h_eq_hyp_4466
    rw [mvpolyPolyDef_720]
    linarith [dist_triangle surjDef_24 (S.convexMeasureDef_4 (yo B.X ⊞₂ convexMeasureDef_912 (Arithmetic2.ConvexMeasureBoxNs.IsConvexMeasureLePred s) s.lam • S.T.G j E)) (S.convexMeasureDef_4 (yo B.X ⊞₂ y)), he E hE,
      (IsConvexMeasureLePred64 r hr').2]
end PlacedTensorLiouville.MatrixLinearNs370
