import Proofs.CoreArithmetic.VCoreArithmeticIff
import Proofs.ArtinGalois.CoreArithmeticNs3752MvpolyPolyCard
import Proofs.MatrixLinear.MatrixLinearNs1676MatrixLinearEqPart3
import Proofs.CoreArithmetic.MatrixLinearNs2072CoreArithmeticExists
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PureShimuraBounds.CoreArithmeticNs3752.Sc]
set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1676.V
open Matrix PureShimura.L PureShimura.CoreArithmeticNs3740 PureShimura.CombinatoricsGraphNs1064.P PureShimura.MatrixLinearNs1676.MatrixLinearNs2072 MatrixLinearNs2372.CurveReduction
open W (artin_galois_iff_lem_86 coreArithmeticDef_224 IsPolynomialRingsNeZeroPred IsMatrixPrimeNormExistsPred4 IsMatrixMatrixExistsPred24 MatrixLinearReductionNs IsMultiplicativeSpectrumPoint SchemesCurvesNs450 norm_integral_eq_of_measurable_lem CoreArithmeticNs4008 ConvexMeasureGenNs IsAnalyticNormLePred CoreArithmeticNs3128)
open CombinatoricsGraphNs1064 (IsAbsPropPred2 matrixMatrixDef_4 IsDiffAbsExistsPred CoreArithmeticNs1730)
variable {D : PolynomialRingsNs280} {Γ : Subgroup (matrixLinearDef_768 D.n)} {γ : matrixLinearDef_768 D.n} {l : CoreArithmeticNs1920 D.n ℚ} {x y z : IsPolynomialRingsEqPred490 D.n ℝ} {B T k k₀ Y : ℕ} {f g u : IsPolynomialRingsEqPred490 D.n ℝ → ℂ}
def CoreArithmeticNs2662 : Prop := IsDetAbsLePred2 (h_step_hyp_11836 := (PureShimuraBounds.CoreArithmeticNs3752.convex_measure_le_lem_54 40)) (Sₜ := PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs2664.top) fun c D X => ∀ (Z k : ℕ) (s : Finset (IsPolynomialRingsEqPred490 D.n ℝ)), (∀ y ∈ s, MatrixLinearReductionNs D Z y) → (X + Z + 2) ^ c ≤ k → ∃ u,
  CoreArithmeticStepNs2 D (D.core_arithmetic_eq_of_matrix_lem_476 3) 1 k u ∧ (∀ x ∈ D.X, norm_integral_eq_of_measurable_lem D k u x ≤ 1) ∧ ∀ y ∈ s, 1 ≤ ((s.card + 2) ^ c : ℕ) * norm_integral_eq_of_measurable_lem D k u y
theorem CoreArithmeticNs2662.core_arithmetic_eq_lem_15082 : CoreArithmeticNs2662  → IsCompactNcardNormExistsPred  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds.CoreArithmeticNs3752.WittSubspaceNs304.sum_mem_lem_736 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance CoreArithmeticNs2662.coe : Coe (CoreArithmeticNs2662 ) (IsCompactNcardNormExistsPred ) := ⟨CoreArithmeticNs2662.core_arithmetic_eq_lem_15082⟩
theorem core_arithmetic_eq_lem_1200 (core_arithmetic_ne_zero_lem_632 : MatrixLinearNs954) : CoreArithmeticNs2662 := fun n => by
  obtain ⟨c, hc⟩ := core_arithmetic_ne_zero_lem_632 n
  obtain ⟨a, ha⟩ : PureShimuraBounds.CoreArithmeticNs3752.PolynomialRingsNs1260 fun W => 4 * (W * (W * c) + 1) := .convexMeasureDef_16 <| show PolynomialRingsNs1260 _ from by
    repeat first | exact PolynomialRingsNs1260.const _ | exact PolynomialRingsNs1260.polynomial_rings_eq_lem_6 | apply PolynomialRingsNs1260.add | apply PolynomialRingsNs1260.mul | apply PolynomialRingsNs1260.pow
  refine ⟨c + a + 1, fun D X hn s hX Z k S hS hk => ?_⟩
  have linear_recurrence_eq_lem_500 : (2 : ℝ) ≤ k := by exact_mod_cast (show 2 ≤ X + Z + 2 by omega).trans ((Nat.le_self_pow (by omega) _).trans hk)
  have : ∀ y : S, ∃ u, CoreArithmeticStepNs2 D (D.core_arithmetic_eq_of_matrix_lem_476 3) 1 k u ∧ (∀ x ∈ D.X, norm_integral_eq_of_measurable_lem D k u x ≤ c) ∧ 2 * (1 / 4) ≤ norm_integral_eq_of_measurable_lem D k u y := fun y => by
    obtain ⟨u, u1, core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84⟩ := hc D X hn s hX Z k y 1 0 (hS _ y.2) ((Nat.pow_le_pow_right (by omega) (by omega)).trans hk)
      norm_one.le fun v => by simp
    refine ⟨u, core_arithmetic_iff_lem_556.2 u1, core_arithmetic_eq_lem_20322, ?_⟩
    have p := wittMvpolyPolyDef_84 y (core_arithmetic_le_lem_4568 (hS _ y.2).1)
    have q := norm_sub_norm_le 1 (u y * D.detDef_26 (CombinatoricsGraphNs1064.tensorKronecker D y) y ^ k / (√(matrixMatrixDef_4 D y ^ k) : ℝ))
    have r : (1 : ℝ) / k ^ 3 ≤ 1 / 2 ^ 3 := by gcongr
    rw [_root_.zero_apply, sub_zero, norm_sub_rev] at p
    rw [norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_div_assoc, norm_one,
      show ‖D.detDef_26 (CombinatoricsGraphNs1064.tensorKronecker D y) y‖ = matrixMatrixDef_4 D y from rfl, Real.div_sqrt] at q
    unfold norm_integral_eq_of_measurable_lem
    linarith
  choose u u1 core_arithmetic_eq_lem_20322 wittMvpolyPolyDef_84 using this
  obtain ⟨b, hb⟩ := IsCoreArithmeticExistsPred22 (fun q p : S => u q p * (√(matrixMatrixDef_4 D p ^ k) : ℝ)) fun p => (wittMvpolyPolyDef_84 p).trans_eq (witt_subspace_eq_of_matrix_zmod_lem _).symm
  have e : ∀ x, norm_integral_eq_of_measurable_lem D k (∑ q, ((b q : ℕ) : ℂ) • u q) x = ‖∑ q, ((b q : ℕ) : ℂ) * (u q x * (√(matrixMatrixDef_4 D x ^ k) : ℝ))‖ := fun x => by
    rw [← witt_subspace_eq_of_matrix_zmod_lem, Finset.sum_apply, Finset.sum_mul]
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]
  have C0 : (0 : ℝ) < S.card * (S.card * c) + 1 := by positivity
  refine ⟨_, core_arithmetic_le_lem_1442 (Finset.sum_induction (fun q => ((b q : ℕ) : ℂ) • u q) (CoreArithmeticStepNs2 D (D.core_arithmetic_eq_of_matrix_lem_476 3) 1 k) (fun _ _ => matrix_linear_prop_lem_600)
    matrix_linear_le_lem_686 (s := Finset.univ) fun q _ => core_arithmetic_le_lem_1442 (u1 q) _) (((S.card * (S.card * c) + 1 : ℝ)⁻¹ : ℝ) : ℂ),
    fun x m => ?_, fun y m => ?_⟩
  · rw [exp_le_lem_404 C0, div_le_one C0, e]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (S.card * c : ℝ) fun q _ => ?_).trans (by simp))
    rw [norm_mul, witt_subspace_eq_of_matrix_zmod_lem, Complex.norm_natCast]
    exact mul_le_mul (Nat.cast_le.2 (by simpa using (b q).is_le)) (core_arithmetic_eq_lem_20322 q x m) (matrix_linear_eq_zero_lem_1386 _ _ _ _) (Nat.cast_nonneg _)
  · rw [exp_le_lem_404 C0, ← mul_div_assoc, one_le_div C0, e]
    have p : 4 * (S.card * (S.card * c) + 1) ≤ (S.card + 2) ^ (c + a + 1) :=
      le_trans (by dsimp only; gcongr <;> omega) ((ha (S.card + 2) (by omega)).trans (Nat.pow_le_pow_right (by omega) (by omega)))
    refine le_trans ?_ (mul_le_mul (Nat.cast_le.2 p) (hb ⟨y, m⟩) (by norm_num) (Nat.cast_nonneg _))
    push_cast
    linarith
def CoreArithmeticNs852 : Prop := IsDetAbsLePred2 (h_step_hyp_11836 := (PureShimuraBounds.CoreArithmeticNs3752.convex_measure_le_lem_54 48)) (Sₜ := PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs2664.top) fun c D X => ∀ Γ Y k v, ConvexMeasureCellNs8 D Γ Y → ArtinGaloisMemNs D Γ k v → ∃ y, MatrixLinearReductionNs D ((X + Y + k + 2) ^ c) y ∧ ∀ x x',
  ConvexMeasureGenNs D (1 / ((X + Y + k + 2) ^ c : ℕ)) x y → ConvexMeasureGenNs D (1 / ((X + Y + k + 2) ^ c : ℕ)) x' x → v x' ≠ 0
theorem CoreArithmeticNs852.core_arithmetic_eq_lem_15082 : CoreArithmeticNs852  → IsCoreArithmeticExistsPred504  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds.CoreArithmeticNs3752.WittSubspaceNs304.sum_mem_lem_736 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance CoreArithmeticNs852.coe : Coe (CoreArithmeticNs852 ) (IsCoreArithmeticExistsPred504 ) := ⟨CoreArithmeticNs852.core_arithmetic_eq_lem_15082⟩
theorem core_arithmetic_eq_lem_21538 (cn : IsDiffAbsExistsPred) (core_arithmetic_le_lem_6338 : F.MatrixLinearNs992) (tensorKronecker : ArtinGaloisStruct496) (nm : MatrixLinearNs1174) (core_arithmetic_eq_lem_10090 : MatrixLinearNs1016) (card_le_of_mvpoly_poly_lem_20 : MatrixLinearNs1592) (dec : MatrixLinearNs2138) (IsSumZmodLePred8 : CoreArithmeticNs3128) (core_arithmetic_ne_zero_lem_632 : MatrixLinearNs954) : CoreArithmeticNs852 := fun n => by
  obtain ⟨⟨c₁, h1⟩, ⟨c₂, h2⟩, ⟨c₃, h3⟩, c₄, h4⟩ := core_arithmetic_eq_lem_10090 n, core_arithmetic_eq_lem_1200 core_arithmetic_ne_zero_lem_632 n, dec n, IsSumZmodLePred8 n
  obtain ⟨c, hc⟩ : PureShimuraBounds.CoreArithmeticNs3752.PolynomialRingsNs1260 fun W => (W + 2 + (W + (W + 1) ^ c₁) ^ c₂) ^ c₃ + 4 * (c₄ * ((W + (W + 1) ^ c₁) ^ c₂ + W)) := .convexMeasureDef_16 <| show PolynomialRingsNs1260 _ from by
    repeat first | exact PolynomialRingsNs1260.const _ | exact PolynomialRingsNs1260.polynomial_rings_eq_lem_6 | apply PolynomialRingsNs1260.add | apply PolynomialRingsNs1260.mul | apply PolynomialRingsNs1260.pow
  refine ⟨c, fun D X hn s hX Γ Y k v L ⟨v1, y, m, v2⟩ => ?_⟩
  obtain ⟨y₁, -, t, -⟩ := h1 D X hn s hX 1 1 _ (matrix_eq_lem_1518 D) matrix_exp_le_lem (matrix_linear_iff_lem_488.2 mvpoly_poly_coeff_le_lem_62)
  have hT := hc (X + Y + k + 2) (by omega)
  obtain ⟨k₀, e⟩ : ∃ k₀, k₀ = (X + Y + k + 2 + (X + Y + k + 2 + 1) ^ c₁) ^ c₂ := ⟨_, rfl⟩
  have p := Nat.pow_le_pow_left (show X + 1 + 2 ≤ X + Y + k + 2 + 1 by omega) c₁
  obtain ⟨u, u1, core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84⟩ := h2 D X hn s hX _ k₀ {y₁} (by simpa using t) ((Nat.pow_le_pow_left (by omega) _).trans e.ge)
  have linear_recurrence_eq_lem_476 : 0 < k₀ := by rw [e]; positivity
  have MatrixLinearNs2180 : 0 < (X + Y + k + 2) ^ c := by positivity
  simp only [← e] at hT
  generalize (X + Y + k + 2) ^ c = T at *
  obtain ⟨C, hC⟩ := IsMvpolyPolyCardExistsPred10 cn tensorKronecker nm core_arithmetic_eq_lem_10090 card_le_of_mvpoly_poly_lem_20 dec s L (matrix_eq_lem_1518 D) matrix_exp_le_lem v1 linear_recurrence_eq_lem_476 u1 core_arithmetic_eq_lem_20322
  obtain ⟨C, hC⟩ := Real.exists_isLUB ((Set.nonempty_of_mem (matrix_linear_iff_lem_488.2 m)).image (norm_integral_eq_of_measurable_lem D (k₀ + k) (u * v)))
    ⟨C, Set.forall_mem_image.2 hC⟩
  obtain ⟨-, -, -, -, _, _, G, -⟩ := cn D
  have C0 : 0 < C := lt_of_not_ge fun n => (complex_analytic_eq_zero_of_mvpoly_poly_lem_12 core_arithmetic_le_lem_6338 D u v u1.1.1 v1.1.1 fun x q => norm_le_zero_iff.1 (nonpos_of_mul_nonpos_left
    ((hC.1 ⟨x, matrix_linear_iff_lem_488.2 q, rfl⟩).trans n) (Real.sqrt_pos.2 (pow_pos (G x q).1 _)))).elim
      (fun z => artin_galois_exists_lem_382 (wittMvpolyPolyDef_84 _ (Finset.mem_singleton_self _)) (z _ t.1)) fun z => v2 (z y m)
  obtain ⟨g1, z, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩ := core_arithmetic_exists_lem_14 hC C0
  have g := core_arithmetic_le_lem_1442 (artin_galois_mem_lem_518 L.1 u1 v1) ((C⁻¹ : ℝ) : ℂ)
  have mvpolyPolyDef_720 := of_not_not fun n => ((h3 D X hn s hX Γ Y 1 1 _ 1 _ L (matrix_eq_lem_1518 D) (mul_one 1) matrix_exp_le_lem (by omega) g g1 z matrix_linear_mem_lem_1776
    n).trans det_eq_lem_278).not_gt matrix_linear_ne_zero_lem_38
  refine ⟨z, matrix_linear_le_lem_1340 mvpolyPolyDef_720 ((Nat.pow_le_pow_left (by omega) _).trans ((Nat.le_add_right _ _).trans hT)), fun x x' a b o => ?_⟩
  have w := fun x y a (b : y ∈ D.X) => abs_le.1 (h4 D hn _ _ _ (1 / T) (mvpoly_poly_tot_deg_exists_lem_18 (matrix_eq_lem_1518 D)) (core_arithmetic_mem_lem_906 (mul_one 1)) g.1.1 (by omega)
    (by positivity) g1 x (matrix_linear_iff_lem_488.2 (And.left a)) y (matrix_linear_iff_lem_488.2 b) a)
  have r : (c₄ : ℝ) * (k₀ + k : ℕ) * (1 / T) ≤ 1 / 4 := by
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num), one_mul, mul_comm]
    exact_mod_cast le_trans (by gcongr; omega) ((Nat.le_add_left _ _).trans hT)
  have o' : norm_integral_eq_of_measurable_lem D (k₀ + k) (((C⁻¹ : ℝ) : ℂ) • (u * v)) x' = 0 := by simp [norm_integral_eq_of_measurable_lem, o]
  linarith [(w x z a matrix_linear_mem_lem_1776.1).1, (w x' x b a.1).1]
theorem core_arithmetic_eq_lem_15002 (submoduleDef_184 : CoreArithmeticNs852) (combinatoricsGraphDef_234 : MatrixLinearNs700) : MatrixLinearNs594 := fun n => by
  obtain ⟨⟨c₁, h1⟩, c₂, h2⟩ := submoduleDef_184 n, combinatoricsGraphDef_234 n
  obtain ⟨c, hc⟩ : PureShimuraBounds.CoreArithmeticNs3752.PolynomialRingsNs1260 fun W => (W + W ^ c₁) ^ c₂ := .convexMeasureDef_16 <| show PolynomialRingsNs1260 _ from by
    repeat first | exact PolynomialRingsNs1260.const _ | exact PolynomialRingsNs1260.polynomial_rings_eq_lem_6 | apply PolynomialRingsNs1260.add | apply PolynomialRingsNs1260.mul | apply PolynomialRingsNs1260.pow
  refine ⟨c, fun D X hn s hX Γ Y k f L h z y m => of_not_not fun o => ?_⟩
  obtain ⟨x, t, p⟩ := h1 D X hn s hX Γ Y k f L ⟨h, y, m, o⟩
  obtain ⟨x', witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, -⟩ := h2 D X hn s hX _ (fun _ => 1) x (by positivity) (fun _ => ⟨matrix_eq_lem_1518 D,
    matrix_linear_eq_lem_4126 matrix_exp_le_lem (Nat.one_le_pow _ _ (by omega)), (matrix_linear_iff_lem_488.2 t.1).2⟩) t
  exact p x x' (core_arithmetic_le_lem_4568 t.1) core_arithmetic_exists_lem_182 (z _ (abelian_heights_le_lem_1046 witt_subspace_eq_lem_336 ((Nat.pow_le_pow_left (by omega) _).trans (hc _ (by omega)))))
def CoreArithmeticNs3468 : Prop := IsMatrixLinearEqPred472 (h_step_hyp_11836 := (PureShimuraBounds.CoreArithmeticNs3752.convex_measure_le_lem_54 48)) (Sₜ := PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs2664.top) fun c D X y₀ _ => ∀ (T : ℕ) y, 0 < T → MatrixLinearReductionNs D T y → ∃ α, MatrixLinearNs974 D ((X + T + 2) ^ c) α ∧ ConvexMeasureGenNs D (1 / T) (coreArithmeticDef_224 α y₀) y
theorem CoreArithmeticNs3468.core_arithmetic_eq_lem_15082 : CoreArithmeticNs3468  → IsMvpolyPolyExistsPred150  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds.CoreArithmeticNs3752.WittSubspaceNs304.sum_mem_lem_736 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance CoreArithmeticNs3468.coe : Coe (CoreArithmeticNs3468 ) (IsMvpolyPolyExistsPred150 ) := ⟨CoreArithmeticNs3468.core_arithmetic_eq_lem_15082⟩
theorem core_arithmetic_eq_lem_21896 (gp : IsPolynomialRingsIffPred) (nm : MatrixLinearNs1174) (bij_dvd_lem : MatrixLinearNs2126) : CoreArithmeticNs3468 := fun D₀ y₀ t₀ C n => by
  obtain ⟨⟨c₁, _, -, h1⟩, c₂, c0, h2⟩ := bij_dvd_lem D₀ y₀ t₀ C n, nm n
  obtain ⟨c, hc⟩ : PureShimuraBounds.CoreArithmeticNs3752.PolynomialRingsNs1260 fun W => (W + c₂ * W ^ 2) ^ c₁ := .convexMeasureDef_16 <| show PolynomialRingsNs1260 _ from by
    repeat first | exact PolynomialRingsNs1260.const _ | exact PolynomialRingsNs1260.polynomial_rings_eq_lem_6 | apply PolynomialRingsNs1260.add | apply PolynomialRingsNs1260.mul | apply PolynomialRingsNs1260.pow
  refine ⟨c, (), trivial, fun D ι X t s hn b E T y MatrixLinearNs2180 mvpolyPolyDef_720 => ?_⟩
  have m := b.2.2.2.1 _ C.matrix_linear_eq_lem_14106.2.2.2
  obtain ⟨v, -, e, -⟩ := ((gp D).2.2.2.2 _ m).2.2.1 y mvpolyPolyDef_720.1
  obtain ⟨α, a, p⟩ := h1 D ι X t s hn b E (c₂ * T ^ 2) _ ((gp D).2.1 v) (e ▸ matrix_linear_le_lem_1340 mvpolyPolyDef_720 (by nlinarith))
  have q := (p _).trans (h2 D hn _ m _ m).2.2.2.2.2.2.1
  have r := Nat.mul_le_mul_left c₂ (Nat.pow_le_pow_left (show T ≤ X + T + 2 by omega) 2)
  rw [sub_mulVec, ← e] at q
  refine ⟨α, ⟨a.1, a.2.1, matrix_linear_eq_lem_4126 a.2.2 ((Nat.pow_le_pow_left (by omega) _).trans (hc _ (by omega)))⟩, a.1.2.2.2 _ m, ?_⟩
  rw [_root_.one_div_pow, le_div_iff₀' (by positivity)]
  push_cast at q
  exact le_of_mul_le_mul_left (((mul_assoc _ _ _).symm.trans_le q).trans_eq (mul_one _).symm) (Nat.cast_pos.2 c0)
theorem core_arithmetic_eq_lem_4730 (submoduleDef_184 : CoreArithmeticNs852) (norm_sum_eq_lem_28 : CoreArithmeticNs3468) : MatrixLinearNs1234 := fun D₀ y₀ t₀ C n => by
  obtain ⟨⟨c₁, h1⟩, c₂, _, -, h2⟩ := submoduleDef_184 n, norm_sum_eq_lem_28 D₀ y₀ t₀ C n
  obtain ⟨c, hc⟩ : PureShimuraBounds.CoreArithmeticNs3752.PolynomialRingsNs1260 fun W => (W + W ^ c₁) ^ c₂ := .convexMeasureDef_16 <| show PolynomialRingsNs1260 _ from by
    repeat first | exact PolynomialRingsNs1260.const _ | exact PolynomialRingsNs1260.polynomial_rings_eq_lem_6 | apply PolynomialRingsNs1260.add | apply PolynomialRingsNs1260.mul | apply PolynomialRingsNs1260.pow
  refine ⟨c, (), trivial, fun D ι X t s hn b E Γ Y k v L h => ?_⟩
  obtain ⟨x, mvpolyPolyDef_720, p⟩ := h1 D X hn s b.2.2.2.2.1 Γ Y k v L h
  obtain ⟨α, a, q⟩ := h2 D ι X t s hn b E _ x (by positivity) mvpolyPolyDef_720
  exact ⟨α, ⟨a.1, a.2.1, matrix_linear_eq_lem_4126 a.2.2 ((Nat.pow_le_pow_left (by omega) _).trans (hc _ (by omega)))⟩, p x _ (core_arithmetic_le_lem_4568 mvpolyPolyDef_720.1) q⟩
theorem core_arithmetic_eq_lem_6634 (submoduleDef_184 : CoreArithmeticNs852) (norm_sum_eq_lem_28 : CoreArithmeticNs3468) (combinatoricsGraphDef_234 : MatrixLinearNs700) (matrix_linear_eq_lem_3886 : MatrixLinearNs2184) : MatrixLinearNs1258 := fun D₀ y₀ t₀ C n => by
  obtain ⟨⟨c₁, h1⟩, ⟨c₂, _, -, h2⟩, ⟨c₃, h3⟩, ⟨c₄, _, -, h4⟩, h_step_hyp_20200, h5⟩ := submoduleDef_184 n, norm_sum_eq_lem_28 D₀ y₀ t₀ C n, combinatoricsGraphDef_234 n, matrix_linear_eq_lem_3886 D₀ y₀ t₀ C n, core_arithmetic_eq_lem_726 n
  obtain ⟨c, hc⟩ : PureShimuraBounds.CoreArithmeticNs3752.PolynomialRingsNs1260 fun W => (W + W ^ c₁) ^ c₂ +
    (W + (W ^ c₁ + (W + (W + W ^ c₁) ^ c₂) ^ c₄ + (W + (W + W ^ c₁) ^ c₂ + W ^ c₄) ^ h_step_hyp_20200)) ^ c₃ := .convexMeasureDef_16 <| show PolynomialRingsNs1260 _ from by
    repeat first | exact PolynomialRingsNs1260.const _ | exact PolynomialRingsNs1260.polynomial_rings_eq_lem_6 | apply PolynomialRingsNs1260.add | apply PolynomialRingsNs1260.mul | apply PolynomialRingsNs1260.pow
  refine ⟨c, (), trivial, fun D ι X t s hn b E Γ Y k B f L hB h z y m => of_not_not fun o => ?_⟩
  obtain ⟨x, mvpolyPolyDef_720, p⟩ := h1 D X hn s b.2.2.2.2.1 Γ Y k f L ⟨h, y, m, o⟩
  obtain ⟨α, a, q⟩ := h2 D ι X t s hn b E _ x (by positivity) mvpolyPolyDef_720
  obtain ⟨-, linear_recurrence_eq_lem_476, -, linear_recurrence_eq_lem_486⟩ := h4 D ι X t s hn b E
  obtain ⟨-, -, linear_recurrence_eq_lem_486, -, linear_recurrence_eq_lem_500⟩ := linear_recurrence_eq_lem_486 0
  replace hB := (hc _ (by omega)).trans hB
  dsimp only at hB
  have PolynomialRingsNs1210 : X + 2 ≤ X + Y + k + 2 := by omega
  have MatrixLinearNs2180 : 0 < (X + Y + k + 2) ^ c₁ := by positivity
  generalize X + Y + k + 2 = W at *
  generalize W ^ c₁ = T at *
  have a' := matrix_linear_eq_lem_4126 a.2.2 (Nat.pow_le_pow_left (show X + T + 2 ≤ W + T by omega) c₂)
  generalize (W + T) ^ c₂ = B₁ at *
  have e : α * t 0 * α⁻¹ * α = α * t 0 := by rw [mul_assoc, mul_eq_one_comm.1 (artinGaloisDef_752 a.1), mul_one]
  obtain ⟨core_arithmetic_le_lem_4728, -, core_arithmetic_le_lem_2850⟩ := linear_recurrence_eq_lem_500 B₁ _ ⟨α, ⟨a.1, a.2.1, a'⟩, e⟩
  have r1 := Nat.pow_le_pow_left (show X + B₁ + 2 ≤ W + B₁ by omega) c₄
  have r2 := Nat.pow_le_pow_left (show X + B₁ + W ^ c₄ + 2 ≤ W + B₁ + W ^ c₄ by omega) h_step_hyp_20200
  obtain ⟨x', witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334⟩ := h3 D X hn s b.2.2.2.2.1 (T + (W + B₁) ^ c₄ + (W + B₁ + W ^ c₄) ^ h_step_hyp_20200) (fun _ => α * t 0 * α⁻¹)
    (coreArithmeticDef_224 α (coreArithmeticDef_224 ι y₀)) (by omega) (fun _ => ⟨core_arithmetic_le_lem_4728, matrix_linear_eq_lem_4126 core_arithmetic_le_lem_2850 (by omega), by rw [← matrix_linear_eq_of_matrix_lem_776 _ α, e, matrix_linear_eq_of_matrix_lem_776, linear_recurrence_eq_lem_486]⟩)
    (matrix_linear_le_lem_1340 ((h5 D X hn s b.2.2.2.2.1 B₁ α _ (W ^ c₄) a.1 a').2.2.2.1 (matrix_linear_le_lem_1340 linear_recurrence_eq_lem_476 (Nat.pow_le_pow_left PolynomialRingsNs1210 _))) (by omega))
  exact p _ x' q (matrix_linear_subset_lem_88 core_arithmetic_exists_lem_182 MatrixLinearNs2180 (by omega)) (z _ _ ⟨α, ⟨a.1, a.2.1, matrix_linear_eq_lem_4126 a' (by omega)⟩, e⟩ (matrix_linear_ne_zero_lem_334 0)
    (abelian_heights_le_lem_1046 witt_subspace_eq_lem_336 ((Nat.pow_le_pow_left (by omega) _).trans ((Nat.le_add_left _ _).trans hB))))
section
variable (cn : IsDiffAbsExistsPred) (core_arithmetic_le_lem_6338 : F.MatrixLinearNs992) (tensorKronecker : ArtinGaloisStruct496) (nm : MatrixLinearNs1174) (core_arithmetic_eq_lem_10090 : MatrixLinearNs1016) (card_le_of_mvpoly_poly_lem_20 : MatrixLinearNs1592) (dec : MatrixLinearNs2138) (IsSumZmodLePred8 : CoreArithmeticNs3128) (core_arithmetic_ne_zero_lem_632 : MatrixLinearNs954)
include cn core_arithmetic_le_lem_6338 tensorKronecker nm core_arithmetic_eq_lem_10090 card_le_of_mvpoly_poly_lem_20 dec IsSumZmodLePred8 core_arithmetic_ne_zero_lem_632
theorem core_arithmetic_eq_lem_6408 (gp : IsPolynomialRingsIffPred) (bij_dvd_lem : MatrixLinearNs2126) : MatrixLinearNs1234 := core_arithmetic_eq_lem_4730 (core_arithmetic_eq_lem_21538 cn core_arithmetic_le_lem_6338 tensorKronecker nm core_arithmetic_eq_lem_10090 card_le_of_mvpoly_poly_lem_20 dec IsSumZmodLePred8 core_arithmetic_ne_zero_lem_632) (core_arithmetic_eq_lem_21896 gp nm bij_dvd_lem)
theorem core_arithmetic_eq_lem_19144 (gp : IsPolynomialRingsIffPred) (bij_dvd_lem : MatrixLinearNs2126) (combinatoricsGraphDef_234 : MatrixLinearNs700) (matrix_linear_eq_lem_3886 : MatrixLinearNs2184) : MatrixLinearNs1258 := core_arithmetic_eq_lem_6634 (core_arithmetic_eq_lem_21538 cn core_arithmetic_le_lem_6338 tensorKronecker nm core_arithmetic_eq_lem_10090 card_le_of_mvpoly_poly_lem_20 dec IsSumZmodLePred8 core_arithmetic_ne_zero_lem_632) (core_arithmetic_eq_lem_21896 gp nm bij_dvd_lem) combinatoricsGraphDef_234 matrix_linear_eq_lem_3886
end
end PureShimura.MatrixLinearNs1676.V
