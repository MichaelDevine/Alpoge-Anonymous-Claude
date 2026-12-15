module
public import Proofs.ConvexMeasure.MatrixLinearNs370LogCardLePart2
import Proofs.ConvexMeasure.LiftConeConvexMeasure714Part2
import Proofs.ConvexMeasure.LiftShadowLogEq14Part2
import Proofs.ConvexMeasure.ConvexMeasureNs506ConvexMeasureLePart3
import Proofs.ConvexMeasure.ConvexMeasureNs826IsometricConvexMeasure620Part2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleTendstoLe20Part2
public import Proofs.ConvexMeasure.ConvexMeasureBoxNsSitesConvexMeasureSites
public import Proofs.ConvexMeasure.LiftConeConvexMeasureLe
public import Proofs.ConvexMeasure.LiftShadowConvexMeasureLe
public import Proofs.ConvexMeasure.MatrixLinearNs370IncConvexMeasureNs1988Part3

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
variable [Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureSitesNs]
open CoreArithmeticNs3666
variable {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {C : ℝ} {n C₀ : ℕ}
abbrev _root_.Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureNs1988 (A : MatrixLinearNs110) (n C₀ : ℕ) (s : Sc) := ∀ p : PolynomialRingsNs922 C₀ s.J, ConvexMeasureIncNs (p := p.1) (A.res p.1) n s.lam (Arithmetic2.ConvexMeasureBoxNs.IsConvexMeasureLePred s)
def _root_.Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureNs256 {s : Sc} (𝒮 : Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureNs1988 A n C₀ s) (ς e : ℝ) (y : A.M.F)
    (x : ∀ p : PolynomialRingsNs922 C₀ s.J, (towerBound → ZMod ((p.1 : ℕ) ^ n)) → (𝒮 p).W.M.F) (V : towerBound → ℤ) : Prop :=
  ConvexMeasureNs2124 ς fun p => ∀ E, ConvexMeasureNs1482 s E V → dist (A.primeDef_126 p.1 y) ((𝒮 p).convexMeasureDef_4 (x p E)) ≤ e
section Inc
variable {p : ℕ} [Fact p.Prime] [NeZero p] {CoreArithmeticNs632 : primeZmodDef_40 p} {lam η : ℝ} (S : ConvexMeasureIncNs CoreArithmeticNs632 n lam η)
end Inc
namespace ConvexMeasureNs256
variable {s : Sc} {𝒮 : Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureNs1988 A n C₀ s} {ς e : ℝ} {y : A.M.F}
  {x : ∀ p : PolynomialRingsNs922 C₀ s.J, (towerBound → ZMod ((p.1 : ℕ) ^ n)) → (𝒮 p).W.M.F} {V : towerBound → ℤ}
theorem _root_.Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureNs256.mono (h : Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureNs256 𝒮 ς e y x V) {h_step_hyp_27018 e' : ℝ} (h_le_hyp_12106 : ς ≤ h_step_hyp_27018) (he : e ≤ e') : Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureNs256 𝒮 h_step_hyp_27018 e' y x V :=
  ConvexMeasureNs2124.mono h h_le_hyp_12106 fun _ H E hE => (H E hE).trans he
theorem _root_.Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureNs256.g (h : Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureNs256 𝒮 ς e y x V) (hx : ∀ p, Eqv (x p)) (hV : Loc V) (g : convexMeasureDef_312) :
    Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureNs256 𝒮 ς e (g • y) x (convex_measure_eq_lem_1760 g V) := ConvexMeasureNs2124.mono h le_rfl fun p H E hE => by
  have back : ∀ {Γ : Type} (Z : towerBound → Γ), convex_measure_eq_lem_1760 g⁻¹ (convex_measure_eq_lem_1760 g Z) = Z ∧ convex_measure_eq_lem_1760 g (convex_measure_eq_lem_1760 g⁻¹ Z) = Z := fun Z =>
    ⟨funext fun ω => congrArg Z (g.1.symm_apply_apply ω), funext fun ω => congrArg Z (g.1.apply_symm_apply ω)⟩
  have hat := hE.convex_measure_eq_lem_1760 (hV.convex_measure_eq_lem_1760 g) g⁻¹
  rw [(back V).1] at hat
  rw [← (back E).2, ← hx p g _ hat.1, ConvexMeasureIncNs.convex_measure_eq_lem_6066, convex_measure_eq_lem_3732, _root_.dist_smul]
  exact H _ hat
end ConvexMeasureNs256
private theorem _root_.Arithmetic2.ConvexMeasureBoxNs.log_card_zmod_le_lem_8 (n C₀ : ℕ)
    [Arithmetic2.ConvexMeasureBoxNs.AbelianHeightsNs314 (n : ℝ)] [Arithmetic2.ConvexMeasureBoxNs.AbelianHeightsNs314 (C₀ : ℝ)] : ∀ᶠ s : Sc in Arithmetic2.ConvexMeasureBoxNs.val_eq_lem_8, ∀ p : PolynomialRingsNs922 C₀ s.J,
    Real.log (Fintype.card (ZMod ((p.1 : ℕ) ^ n))) ≤ s.J := by
  filter_upwards [Arithmetic2.ConvexMeasureBoxNs.log_eventually_lem_28,
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_3816 (n * (C₀ + 1)) 1 (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_2984 n C₀) (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_54 (by intro _ _; omega)),
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_2518,
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_eventually_lem_42 2 (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_308 (by norm_num))] with s h_log_le_hyp_1168 hl ⟨ht, _, matrix_eq_zero_lem_168⟩ h2 p
  have hp : ((p.1 : ℕ) : ℝ) ≤ s.J ^ (C₀ + 1) := by
    rw [pow_succ']
    exact p.2.2.trans (by gcongr)
  rw [ZMod.card, Nat.cast_pow, Real.log_pow]
  have := Real.log_le_log (by exact_mod_cast p.1.2.pos) hp
  rw [Real.log_pow] at this
  calc n * Real.log (p.1 : ℕ) ≤ n * (((C₀ + 1 : ℕ) : ℝ) * (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s)) := by gcongr; exact this.trans (mul_le_mul_of_nonneg_left h_log_le_hyp_1168 (by positivity))
    _ = n * (C₀ + 1) * (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s) ^ 1 := by push_cast; ring
    _ ≤ s.J := hl.trans matrix_eq_zero_lem_168
set_option linter.unusedVariables false in
theorem _root_.Arithmetic2.ConvexMeasureBoxNs.convex_measure_ne_lem_106 (h₀ : 10 ≤ C₀) (c : ℕ)
    [Arithmetic2.ConvexMeasureBoxNs.AbelianHeightsNs314 (n : ℝ)] [Arithmetic2.ConvexMeasureBoxNs.AbelianHeightsNs314 (C₀ : ℝ)] (h_le_hyp_4588 : 4 * c + 5 ≤ Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureSitesNs.be) : ∀ᶠ s : Sc in Arithmetic2.ConvexMeasureBoxNs.val_eq_lem_8, ∀ (𝒮 : Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureNs1988 A n C₀ s) (ς e : ℝ) (y : A.M.F) x
    (V V' : towerBound → ℤ), (∀ p, Eqv (x p) ∧ Le (x p) (IsMvpolyPolyIdealEqZeroPred12 (𝒮 p).W)) → ArtinGaloisNs1154 s n C₀ V' →
    card_abs_prod_le_lem (fun ω => V ω ≠ V' ω) ≤ 2 * s.J⁻¹ ^ 5 → Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureNs256 𝒮 ς e y x V → Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureNs256 𝒮 ς (e + s.convexMeasureDef_126 c) y x V' := by
  filter_upwards [Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_1010 (c + 1) (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_54 (by intro _ _; omega)),
    Arithmetic2.ConvexMeasureBoxNs.log_card_zmod_le_lem_8 n C₀,
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_eventually_lem_42 4 (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_308 (by norm_num)),
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_eventually_lem_46 4 (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_308 (by norm_num)),
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_lt_lem_288]
    with s coreArithmeticDef_620 card matrix_eq_zero_lem_168 hl ⟨_, _, _, anti⟩ 𝒮 ς e y x V V' hx submoduleDef_50 h_step_hyp_16600 h
  clear h_le_hyp_4588
  refine ConvexMeasureNs2124.mono h le_rfl fun p H E hE => ?_
  obtain ⟨E₀, deriv_norm_eventually_lem, sum_ne_zero_of_abs_lem⟩ := submoduleDef_50.2 p
  have ideal_zmod_eventually_lem : 0 ≤ s.J⁻¹ := by positivity
  have prop_fld_1064 : s.J⁻¹ ≤ 1 / 4 := by rw [one_div]; gcongr
  have hat : ConvexMeasureNs1482 s E₀ V := by
    refine ⟨deriv_norm_eventually_lem, (ConvexMeasureNs506.convex_measure_le_lem_1206 sum_ne_zero_of_abs_lem h_step_hyp_16600 fun ω h₁ h₂ => ?_).trans ?_⟩
    · rw [not_not] at h₁ h₂ ⊢
      rw [h₁, matrixLinearDef_666, matrixLinearDef_666, h₂]
    · nlinarith [mul_le_mul_of_nonneg_left prop_fld_1064 (pow_nonneg ideal_zmod_eventually_lem 4)]
  have IsMatrixLePred24 : card_abs_prod_le_lem (fun ω => E₀ ω ≠ E ω) ≤ s.J⁻¹ ^ 3 := by
    refine (ConvexMeasureNs506.convex_measure_le_lem_1206 sum_ne_zero_of_abs_lem hE.2 fun ω h₁ h₂ => ?_).trans ?_
    · rw [not_not] at h₁ h₂ ⊢
      rw [h₁, h₂]
    · nlinarith [mul_le_mul_of_nonneg_left prop_fld_1064 (pow_nonneg ideal_zmod_eventually_lem 4), mul_le_mul_of_nonneg_left prop_fld_1064 (pow_nonneg ideal_zmod_eventually_lem 3),
        pow_nonneg ideal_zmod_eventually_lem 3]
  have det_eq_lem_278 : s.J⁻¹ ^ 3 ≤ 1 / 2 := (pow_le_pow_left₀ ideal_zmod_eventually_lem prop_fld_1064 3).trans (by norm_num)
  have le : IsConvexMeasureLePred118 0 (x p) fun E => (1 : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 (𝒮 p).W E := by simpa only [one_smul] using val_iff_lem.1 (hx p).2
  have move := log_card_le_lem_190 (hx p).1 le deriv_norm_eventually_lem hE.1 IsMatrixLePred24 det_eq_lem_278
  have sumDef_256 := (coreArithmeticDef_620 _ _ (pow_nonneg ideal_zmod_eventually_lem 3) le_rfl (card p)).trans (anti (Nat.le_succ c))
  have four : 4 ≤ s.lam ^ (c + 1) := hl.trans (le_self_pow₀ (by linarith) (Nat.succ_ne_zero c))
  refine (dist_triangle _ _ _).trans (add_le_add (H E₀ hat) ?_)
  rw [ConvexMeasureIncNs.prime_iff_lem_38]
  refine move.trans (le_trans ?_ sumDef_256)
  rw [mul_zero, zero_add, NNReal.coe_one, mul_one]
  gcongr
variable (hA : IsLogLePred30 d C) (h₀ : 10 ≤ C₀)
include hA h₀
theorem _root_.Arithmetic2.ConvexMeasureBoxNs.convex_measure_exists_lem_458 (c : ℕ)
    (h_le_hyp_4588 : 4 * c + 5 ≤ Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureSitesNs.be) : ∀ᶠ s : Sc in Arithmetic2.ConvexMeasureBoxNs.val_eq_lem_8, ∀ (𝒮 : Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureNs1988 A n C₀ s) (ς e R B : ℝ) (y : A.M.F) x (V : towerBound → ℤ),
    (∀ p E, MatrixLinearNs1134 E → ConvexMeasureExactNs2 (x p E) ∧ norm_integral_eq_of_measurable_lem (x p E) ≤ 1 ∧ (x p E).integrable_integral_eq_of_tendsto_lem = 0) → ArtinGaloisNs1154 s n C₀ V → ς < 1 → e ≤ 1 / 2 →
    IsRat d y R B → Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureNs256 𝒮 ς e y x V →
    ∃ y', IsRat d y' ((Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s) + 1) B ∧ Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureNs256 𝒮 ς (e + s.convexMeasureDef_126 c) y' x V := by
  filter_upwards [Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_368 (c + 1) (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_54 (by intro _ _; omega)),
    Arithmetic2.ConvexMeasureBoxNs.zmod_prop_lem_54,
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_lt_lem_312 h₀,
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_eventually_lem_10 100 (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_308 (by norm_num)),
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_2518,
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_eventually_lem_106 2 0 0 (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_308 (by norm_num)),
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_lt_lem_288]
    with s clip hat hn ht ⟨_, IsMatrixLinearExistsPred212, _⟩ small ⟨_, _, _, anti⟩ 𝒮 ς e R B y x V hx submoduleDef_50 h_le_hyp_12106 he hy h
  clear h_le_hyp_4588
  set a := (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s).toNNReal
  have ha : (a : ℝ) = (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s) := Real.coe_toNNReal _ (by linarith)
  have root : 10 * √(Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s) ≤ (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s) := by
    have : 10 ≤ √(Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s) := Real.le_sqrt_of_sq_le (by linarith)
    nlinarith [Real.mul_self_sqrt (show 0 ≤ (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s) by linarith)]
  have sum_ne_zero_of_abs_lem : ∀ p E, MatrixLinearNs1134 E → dist (A.primeDef_126 p.1 y) ((𝒮 p).convexMeasureDef_4 (x p E)) ≤ e →
      dist (A.primeDef_126 p.1 (y.convex_measure_le_lem_8 a)).matrix_linear_eq_lem_3254 ((𝒮 p).convexMeasureDef_4 (x p E)) ≤ e + s.convexMeasureDef_126 (c + 1) ∧
        |(y.convex_measure_le_lem_8 a).integrable_integral_eq_of_tendsto_lem| ≤ e + s.convexMeasureDef_126 (c + 1) := fun p E hE H => by
    obtain ⟨sub, hn, mean⟩ := hx p E hE
    have h₁ := clip (x p E) a sub (ha.trans_le (IsMatrixLinearExistsPred212.trans (le_self_pow₀ (by linarith) (Nat.succ_ne_zero c))))
      ((mul_le_of_le_one_right (by positivity) hn).trans (root.trans_eq ha.symm))
    have h₂ := (FilteredRingGrading.abs_integral_eq_lem_10 a).dist_le_mul (A.primeDef_126 p.1 y) ((𝒮 p).convexMeasureDef_4 (x p E))
    rw [← ConvexMeasureIncNs.prime_iff_lem_38, ConvexMeasureIncNs.convex_measure_eq_lem_3000, dist_comm] at h₁
    rw [NNReal.coe_one, one_mul, ← MatrixLinearNs110.convex_measure_lt_lem_308] at h₂
    have h₃ := (dist_triangle _ _ _).trans (add_le_add (h₂.trans H) h₁)
    have h₄ := abs_le_lem_1176 (L := (A.res p.1).M.Sub Unit) (A.res p.1).mass (A.primeDef_126 p.1 (y.convex_measure_le_lem_8 a))
      (((𝒮 p).convex_measure_eq_zero_lem_978 _).1.trans mean)
    rw [MatrixLinearNs110.convex_measure_eq_lem_1674] at h₄
    exact ⟨h₄.1.trans h₃, h₄.2.trans h₃⟩
  obtain ⟨p, hp⟩ := ConvexMeasureNs2124.core_arithmetic_eventually_of_abs_lem h h_le_hyp_12106 hn
  obtain ⟨E, hE⟩ := hat submoduleDef_50 p
  have mean := (sum_ne_zero_of_abs_lem p E hE.1 (hp E hE)).2
  have det_eq_lem_278 : s.convexMeasureDef_126 (c + 1) ≤ 1 / 2 := by
    have := anti (show 0 + 0 + 1 ≤ c + 1 by omega)
    rw [pow_zero, Sc.convexMeasureDef_126, Sc.convexMeasureDef_126, pow_zero] at small
    rw [Sc.convexMeasureDef_126, Sc.convexMeasureDef_126] at this
    rw [Sc.convexMeasureDef_126]
    linarith
  refine ⟨_, (hy.convex_measure_le_lem_8 hA a).mono (by linarith) le_rfl, ConvexMeasureNs2124.mono h le_rfl fun p H E hE => ?_⟩
  rw [Lift.core_arithmetic_eq_zero_lem_838]
  exact (sum_ne_zero_of_abs_lem p E hE.1 (H E hE)).1.trans (by linarith [anti (Nat.le_succ c)])
theorem _root_.Arithmetic2.ConvexMeasureBoxNs.convex_measure_eventually_lem_98 (c : ℕ)
    [Arithmetic2.ConvexMeasureBoxNs.AbelianHeightsNs314 (C : ℝ)] (h_le_hyp_4588 : 30 * c + 49 ≤ Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureSitesNs.be) : ∃ C' : ℕ, C' = 30 * c + 47 ∧ (∀ᶠ s : Sc in Arithmetic2.ConvexMeasureBoxNs.val_eq_lem_8, ∀ (𝒮 : Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureNs1988 A n C₀ s) {Γ : Type} (Z : towerBound → Γ) (v : A.M.F)
    (R B : ℝ) (polynomial_rings_exists_lem_180 : ∀ p, (𝒮 p).W.M.F), Loc Z → IsRat d v R B → R ≤ s.lam ^ c → B ≤ 2 * s.J ^ 2 →
    ∃ w, IsRat d w (R + 1) (B + s.lam ^ C') ∧ dist w (absDef_484 Z v) ≤ s.convexMeasureDef_126 c ∧ ConvexMeasureNs2124 (s.convexMeasureDef_126 c) fun p =>
      dist (A.primeDef_126 p.1 w) ((𝒮 p).convexMeasureDef_4 (absDef_484 Z (polynomial_rings_exists_lem_180 p))) ≤ dist (A.primeDef_126 p.1 v) ((𝒮 p).convexMeasureDef_4 (polynomial_rings_exists_lem_180 p)) + s.convexMeasureDef_126 c) := by
  obtain ⟨C', h_step_hyp_24334, hC'⟩ := Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_1404 hA h₀ (c + 1) (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_54 (by intro _ _; omega))
  refine ⟨C', by omega, ?_⟩
  filter_upwards [hC',
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_eventually_lem_106 3 0 c (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_308 (by norm_num)),
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_eventually_lem_46 1 (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_308 (by norm_num)),
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_lt_lem_288]
    with s mean small hl ⟨_, _, pos, _⟩ 𝒮 Γ Z v R B polynomial_rings_exists_lem_180 IsConvexMeasureExistsPred82 core_arithmetic_eq_lem_15176 hR hB
  clear h_le_hyp_4588 h_step_hyp_24334
  rw [pow_zero, mul_one, add_zero] at small
  have h_lt_hyp_930 := pos (c + 1)
  obtain ⟨I, hI, hIP⟩ := ((Lift.convex_measure_eventually_lem_156 IsConvexMeasureExistsPred82 v h_lt_hyp_930).and
    (eventually_all.2 fun p => Lift.convex_measure_eventually_lem_156 IsConvexMeasureExistsPred82 (polynomial_rings_exists_lem_180 p) h_lt_hyp_930)).exists
  have := Lift.convex_measure_eq_lem_994 Z I
  obtain ⟨w, hw, sum_ne_zero_of_abs_lem, h_step_hyp_38958⟩ := mean (Lift.convexMeasureDef_714 Z I) v R B core_arithmetic_eq_lem_15176 (hR.trans (pow_le_pow_right₀ hl c.le_succ)) hB
  refine ⟨w, hw, (dist_triangle _ _ _).trans ((add_le_add sum_ne_zero_of_abs_lem hI).trans (by linarith)),
    h_step_hyp_38958.mono (by linarith) fun p h₁ => ?_⟩
  have h₂ := Lift.convex_measure_eventually_lem_26 (Lift.convexMeasureDef_714 Z I) (A.primeDef_126 p.1 v) ((𝒮 p).convexMeasureDef_4 (polynomial_rings_exists_lem_180 p))
  have h₃ := hIP p
  rw [← ConvexMeasureIncNs.prime_iff_lem_38, ConvexMeasureIncNs.abs_mem_lem_264] at h₃
  exact (dist_triangle4 _ _ _ _).trans ((add_le_add_three h₁ h₂ h₃).trans (by linarith))
theorem _root_.Arithmetic2.ConvexMeasureBoxNs.core_arithmetic_eq_of_prime_lem_4 (c : ℕ)
    [Arithmetic2.ConvexMeasureBoxNs.AbelianHeightsNs314 (C : ℝ)] (h_le_hyp_4588 : 30 * c + 79 ≤ Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureSitesNs.be) : ∀ᶠ s : Sc in Arithmetic2.ConvexMeasureBoxNs.val_eq_lem_8, ∀ (𝒮 : Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureNs1988 A n C₀ s) (v : A.M.F) (R B : ℝ) (polynomial_rings_exists_lem_180 : ∀ p, (𝒮 p).W.M.F),
    IsRat d v R B → R ≤ s.lam ^ c → B ≤ 2 * s.J ^ 2 → ConvexMeasureNs2124 (s.convexMeasureDef_126 c) fun p =>
      norm_integral_eq_of_measurable_lem (absDef_564 (polynomial_rings_exists_lem_180 p)) ≤ dist (A.primeDef_126 p.1 v) ((𝒮 p).convexMeasureDef_4 (polynomial_rings_exists_lem_180 p)) + s.convexMeasureDef_126 c := by
  obtain ⟨C', h_step_hyp_24334, hC'⟩ := Arithmetic2.ConvexMeasureBoxNs.convex_measure_eventually_lem_98 (n := n) hA h₀ (c + 1) (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_54 (by intro _ _; omega))
  filter_upwards [hC',
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_eventually_lem_106 2 0 c (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_308 (by norm_num)),
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_eventually_lem_46 1 (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_308 (by norm_num)),
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_lt_lem_288]
    with s proj small hl ⟨_, _, pos, anti⟩ 𝒮 v R B polynomial_rings_exists_lem_180 core_arithmetic_eq_lem_15176 hR hB
  clear h_le_hyp_4588 h_step_hyp_24334
  rw [pow_zero, mul_one, add_zero] at small
  obtain ⟨w, -, sum_ne_zero_of_abs_lem, h_step_hyp_38958⟩ := proj 𝒮 (fun _ => ()) v R B polynomial_rings_exists_lem_180 ⟨∅, fun _ _ _ => rfl⟩ core_arithmetic_eq_lem_15176
    (hR.trans (pow_le_pow_right₀ hl c.le_succ)) hB
  rw [convex_measure_iff_lem_194, (convex_measure_iff_lem_368 v).1 (convex_measure_eq_lem_3976 core_arithmetic_eq_lem_15176.mean)] at sum_ne_zero_of_abs_lem
  refine h_step_hyp_38958.mono (anti c.le_succ) fun p h => ?_
  rw [convex_measure_iff_lem_194] at h
  have := dist_triangle_left ((𝒮 p).convexMeasureDef_4 (absDef_564 (polynomial_rings_exists_lem_180 p))) 0 (A.primeDef_126 p.1 w)
  rw [← norm_integral_eq_of_measurable_lem, ← norm_integral_eq_of_measurable_lem, ((𝒮 p).convex_measure_eq_zero_lem_978 _).2, (convex_measure_eq_lem_1674 p.1 w).2, norm_integral_eq_of_measurable_lem.eq_1 w] at this
  linarith
theorem _root_.Arithmetic2.ConvexMeasureBoxNs.log_eventually_lem_24 (c : ℕ)
    [Arithmetic2.ConvexMeasureBoxNs.AbelianHeightsNs314 (C : ℝ)] (h_le_hyp_4588 : 36 * c + 183 ≤ Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureSitesNs.be) : ∃ C' : ℕ, C' = 36 * c + 183 ∧ (∀ᶠ s : Sc in Arithmetic2.ConvexMeasureBoxNs.val_eq_lem_8, ∀ (𝒮 : Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureNs1988 A n C₀ s) {q q' : ℕ} (B : Box q q') (z : A.M.F)
    (R D : ℝ) (coeff_exists_lem_24 : ∀ p, (𝒮 p).W.M.F), 2 ≤ q → 2 ≤ q' → Real.log q + Real.log q' ≤ (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s) ^ 2 → IsRat d z R D →
    R ≤ s.lam ^ c → D ≤ s.J → (∀ p, ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 B.X B.Y) (coeff_exists_lem_24 p)) →
    ∃ w, IsRat d w (3 * R + 3 * s.lam * (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s) ^ 2) (3 * D + s.lam ^ C') ∧ dist w (absDef_484 B.X w) ≤ s.convexMeasureDef_126 c ∧
      norm_integral_eq_of_measurable_lem w ≤ 3 * norm_integral_eq_of_measurable_lem z + 2 * s.lam * √(Real.log q + Real.log q') + 20 ∧ ConvexMeasureNs2124 (s.convexMeasureDef_126 c) fun p =>
        let e := 3 * dist (A.primeDef_126 p.1 z) ((𝒮 p).convexMeasureDef_4 (coeff_exists_lem_24 p)) + 20
        let u := IsZmodLePred10 (convexMeasureDef_858 (Arithmetic2.ConvexMeasureBoxNs.IsConvexMeasureLePred s) s.lam) B (coeff_exists_lem_24 p)
        dist (B.g 6 • A.primeDef_126 p.1 w) ((𝒮 p).convexMeasureDef_4 (absDef_484 B.MatrixLinearNs2568 u)) ≤ e ∧ norm_integral_eq_of_measurable_lem (absDef_564 u) ≤ e ∧ norm_integral_eq_of_measurable_lem (absDef_564 (absDef_484 B.MatrixLinearNs2568 u)) ≤ e) := by
  obtain ⟨C₁, h_step_hyp_24334, pre⟩ := Arithmetic2.ConvexMeasureBoxNs.convex_measure_prop_of_sum_lem_22 hA h₀ (c + 3) (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_54 (by intro _ _; omega))
  obtain ⟨C₂, h_step_hyp_6592, proj⟩ := Arithmetic2.ConvexMeasureBoxNs.convex_measure_eventually_lem_98 (n := n) hA h₀ (c + 3) (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_54 (by intro _ _; omega))
  set m := C₁ + C₂
  refine ⟨m + 1, by omega, ?_⟩
  filter_upwards [pre,
    proj,
    Arithmetic2.ConvexMeasureBoxNs.core_arithmetic_eq_of_prime_lem_4 (n := n) hA h₀ (c + 3) (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_54 (by intro _ _; omega)),
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_eventually_lem_136 h₀,
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_eventually_lem_46 18 (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_308 (by norm_num)),
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_3816 1 2 (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_308 (by norm_num)) (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_54 (by intro _ _; omega)),
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_eventually_lem_10 1 (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_308 (by norm_num)),
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_3066 3 m (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_308 (by norm_num)) (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_54 (by intro _ _; omega)),
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_eventually_lem_42 2 (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_308 (by norm_num)),
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_eventually_lem_106 5 0 c (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_308 (by norm_num)),
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_lt_lem_288]
    with s pre proj core_arithmetic_eq_of_prime_lem_4 computable_eq_lem_80 hl IsMatrixLinearExistsPred212 ht hm matrix_eq_zero_lem_168 small ⟨_, _, pos, anti⟩ 𝒮 q q' B z R D coeff_exists_lem_24 hq hq' artinGaloisDef_934 hz hR hD fix
  clear h_le_hyp_4588 h_step_hyp_24334 h_step_hyp_6592
  have h1 : 1 ≤ s.lam := by linarith
  have tensorPower : ∀ {a b : ℕ}, a ≤ b → s.lam ^ a ≤ s.lam ^ b := pow_le_pow_right₀ h1
  have h_le_hyp_8912 : s.convexMeasureDef_126 (c + 3) ≤ 1 := by simpa [Sc.convexMeasureDef_126] using anti (Nat.zero_le (c + 3))
  have h_step_hyp_36 : 5 * s.convexMeasureDef_126 (c + 3) ≤ s.convexMeasureDef_126 c := by
    rw [pow_zero, mul_one] at small
    linarith [anti (show c + 0 + 1 ≤ c + 3 by omega)]
  have step : ∀ a, 18 * s.lam ^ a ≤ s.lam ^ (a + 1) := fun a => by
    rw [pow_succ, mul_comm]
    gcongr
  have pm : s.lam ^ C₁ ≤ s.lam ^ m ∧ s.lam ^ C₂ ≤ s.lam ^ m ∧ 0 ≤ s.lam ^ m :=
    ⟨tensorPower (by omega), tensorPower (by omega), by positivity⟩
  have low : 18 ≤ s.lam * (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s) ^ 2 := hl.trans (le_mul_of_one_le_right (by linarith) (one_le_pow₀ ht))
  have range : 3 * R + 3 * s.lam * (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s) ^ 2 ≤ s.lam ^ (c + 3) := by
    nlinarith [step c, step (c + 2), tensorPower (show c + 1 ≤ c + 2 by omega), tensorPower (show 2 ≤ c + 2 by omega),
      mul_le_mul_of_nonneg_left IsMatrixLinearExistsPred212 (show 0 ≤ s.lam by linarith), pow_nonneg (show 0 ≤ s.lam by linarith) c]
  have height : 3 * D + 3 * s.lam ^ m ≤ 2 * s.J ^ 2 := by nlinarith
  rw [← Lift.log_eq_lem_14 B hq hq'] at artinGaloisDef_934 ⊢
  obtain ⟨v, h_step_hyp_45582, h_step_hyp_19150, h_step_hyp_32020⟩ := pre (fun i => B.g (convexMeasureDef_106 i) • z) R D B.I (convexMeasureDef_858 (Arithmetic2.ConvexMeasureBoxNs.IsConvexMeasureLePred s) s.lam) (fun _ => hz.g hA _)
    (hR.trans (tensorPower (by omega))) hD artinGaloisDef_934 (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_2680 (by linarith))
  obtain ⟨u, h_step_hyp_20952, h_step_hyp_50796, h_step_hyp_59126⟩ := proj 𝒮 (IsPrimeLePred116 B.I) v _ _ (fun p => IsConvexMeasureExistsPred82 p.1 (fun i => (convexMeasureDef_106 i : ℤ))
    (fun i => B.g (convexMeasureDef_106 i) • coeff_exists_lem_24 p) 6 ⊞₂ convexMeasureDef_858 (Arithmetic2.ConvexMeasureBoxNs.IsConvexMeasureLePred s) s.lam • convexMeasureDef_424 (𝒮 p).W B.I) (discr_measurable_eq_lem _).1 h_step_hyp_45582 (by linarith)
    (by linarith)
  have h_step_hyp_20584 : Loc B.MatrixLinearNs2568 := Loc.convex_measure_eq_lem_1760 ⟨_, zmod_le_lem_72 q B.val_fld_4726⟩ _
  obtain ⟨w, h_step_hyp_57076, h_step_hyp_36892, h_step_hyp_51234⟩ := proj 𝒮 B.MatrixLinearNs2568 u _ _ (fun p => IsZmodLePred10 (convexMeasureDef_858 (Arithmetic2.ConvexMeasureBoxNs.IsConvexMeasureLePred s) s.lam) B (coeff_exists_lem_24 p)) h_step_hyp_20584 h_step_hyp_20952
    (by linarith) (by linarith)
  have h_eq_hyp_7520 := core_arithmetic_eq_of_prime_lem_4 𝒮 u _ _ (fun p => IsZmodLePred10 (convexMeasureDef_858 (Arithmetic2.ConvexMeasureBoxNs.IsConvexMeasureLePred s) s.lam) B (coeff_exists_lem_24 p)) h_step_hyp_20952 (by linarith) (by linarith)
  have h_eq_hyp_222 := core_arithmetic_eq_of_prime_lem_4 𝒮 w _ _ (fun p => absDef_484 B.MatrixLinearNs2568 (IsZmodLePred10 (convexMeasureDef_858 (Arithmetic2.ConvexMeasureBoxNs.IsConvexMeasureLePred s) s.lam) B (coeff_exists_lem_24 p))) h_step_hyp_57076 (by linarith) (by linarith)
  refine ⟨(B.g 6)⁻¹ • w, (h_step_hyp_57076.g hA _).mono (by linarith) (by linarith [step m]), ?_, ?_,
    ((((h_step_hyp_32020.core_arithmetic_eq_lem_264 h_step_hyp_59126).core_arithmetic_eq_lem_264 h_step_hyp_51234).core_arithmetic_eq_lem_264 h_eq_hyp_7520).core_arithmetic_eq_lem_264 h_eq_hyp_222).mono (by linarith) ?_⟩
  ·
    have cc := (closed_abs_eq_lem_2 (X := A.M.F) B.MatrixLinearNs2568).1.convex_measure_eq_of_closed_lem (closed_abs_eq_lem_2 B.MatrixLinearNs2568).2
    rw [← _root_.dist_smul (B.g 6), convex_measure_eq_lem_4778, smul_inv_smul]
    exact ((CoreArithmeticNs176.convex_measure_le_lem_2912 cc w (CoreArithmeticNs176.abelian_heights_mem_of_submodule_lem_2 cc u)).trans h_step_hyp_36892).trans (by linarith [pos (c + 3)])
  · have mvpolyPolySuppDef_90 : ∀ (g : convexMeasureDef_312) (y : A.M.F), norm_integral_eq_of_measurable_lem (g • y) = norm_integral_eq_of_measurable_lem y := fun g y => by
      rw [norm_integral_eq_of_measurable_lem, norm_integral_eq_of_measurable_lem, ← _root_.dist_smul g y, convex_measure_eq_zero_lem_972]
    have h₁ := Lift.convex_measure_le_lem_3418 B.MatrixLinearNs2568 u
    have h₂ := Lift.convex_measure_le_lem_3418 (IsPrimeLePred116 B.I) v
    simp only [mvpolyPolySuppDef_90, Fin.sum_univ_three] at h_step_hyp_19150 ⊢
    unfold norm_integral_eq_of_measurable_lem at h₁ h₂ h_step_hyp_19150 ⊢
    linarith [dist_triangle w (absDef_484 B.MatrixLinearNs2568 u) 0, dist_triangle u (absDef_484 (IsPrimeLePred116 B.I) v) 0]
  · rintro p ⟨⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩, h₅⟩
    have h₁ := h₁ fun i => (𝒮 p).convexMeasureDef_4 (B.g (convexMeasureDef_106 i) • coeff_exists_lem_24 p)
    rw [← Lift.convex_measure_eq_lem_5104 B hq hq' (computable_eq_lem_80 p) _ (fix p), ConvexMeasureIncNs.convex_measure_eq_lem_510, ConvexMeasureIncNs.convex_measure_eq_zero_lem_566, ConvexMeasureIncNs.abs_mem_lem_372,
      ConvexMeasureIncNs.convex_measure_eq_of_inj_zmod_lem_4 _ (inj_zmod_mem_lem (computable_eq_lem_80 p))] at h₂
    have convexMeasureDef_462 : ∀ g : convexMeasureDef_312, dist (A.primeDef_126 p.1 (g • z)) ((𝒮 p).convexMeasureDef_4 (g • coeff_exists_lem_24 p)) = dist (A.primeDef_126 p.1 z) ((𝒮 p).convexMeasureDef_4 (coeff_exists_lem_24 p)) :=
      fun g => by rw [convex_measure_eq_lem_3732, ConvexMeasureIncNs.convex_measure_eq_lem_6066, _root_.dist_smul]
    simp only [convexMeasureDef_462, Fin.sum_univ_three] at h₁
    have h₂ := h₂.trans (add_le_add_left h₁ _)
    rw [convex_measure_eq_lem_3732, smul_inv_smul]
    exact ⟨by linarith, by linarith [pos (c + 3)], by linarith⟩
end PlacedTensorLiouville.MatrixLinearNs370
