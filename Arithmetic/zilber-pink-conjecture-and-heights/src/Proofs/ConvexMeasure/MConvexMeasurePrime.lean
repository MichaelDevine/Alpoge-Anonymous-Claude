import Proofs.ConvexMeasure.MConvexMeasure742
import Proofs.MatrixLinear.MSumLt
import Proofs.MatrixLinear.MatrixLinearNs1676MatrixLinearProducts
import Proofs.PolynomialRings.PolynomialRingsNs296PolynomialRingsMem

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs3740.M
open Matrix Filter Topology PureShimura.L PureShimura.E PureShimura.E.MatrixLinearNs1720 MeasureTheory RealInnerProductSpace
open W (CoreArithmeticNs4008 artin_galois_iff_lem_86 coreArithmeticDef_224 ConvexMeasureGenNs MatrixLinearReductionNs)
open MatrixLinearNs2372.CurveReduction.PolynomialRingsNs220 (PolynomialRingsNs1260)
open H.PolynomialRingsNs296 (polynomial_rings_mem_lem_548)

theorem convex_measure_prop_of_prime_norm_lem {D : PolynomialRingsNs280} {r : ℕ} [hr : Fact r.Prime] [gp : Fact IsPolynomialRingsIffPred] (tau : IsPrimeCoprimeExistsPred2) (schemes_curves_eq_lem_1218 : AnalyticSubmoduleStruct) (matrix_linear_eq_lem_1756 : IsMatrixLinearExistsPred252) (sp : W.IsPolynomialRingsNeZeroPred D) (matrix_le_lem_74 : 16 ≤ r) {Z}
    (T : PolynomialRingsNs1402 D Z) {ν : CoreArithmeticNs1920 D.n ℚ_[r] → ℝ → Prop} {b : ℝ} (n1 : ν 1 1) (polynomial_rings_not_lem_24 : ∀ g a k b, ν g a → ν k b → ν (g * k) (a * b))
    (convexMeasureDef_106 : ∀ i j, i ≠ j → ∀ t : ℚ_[r], ‖t‖ ≤ r → ν (tot_deg_exists_of_mvpoly_poly_lem_8 D (t • Z i j)) b) (hu : ∀ α ∈ CoreArithmeticNs1252 D r 3, artin_galois_iff_lem_86 α ∈ CoreArithmeticNs4008 D) {y} (hy : y ∈ D.X)
    (h : ClosedStruct6 D) {c c' V R E W : ℕ} (core_arithmetic_le_lem_1694 : euclid_norm_eq_lem_8 D y y ≤ c') (E2 : 16 * c' * W + 2 ≤ E)
    (op : ∀ g : ClosedStruct6 D, derivDef_10 D y (g.1 *ᵥ y) ≤ c ^ 2 → CoreArithmeticNs112 (D.exp_norm_exists_lem_6 y) R g.1 ∧ CoreArithmeticNs112 (D.exp_norm_exists_lem_6 y) R g⁻¹.1)
    (core_arithmetic_eq_lem_10620 : ∀ x, x = y ∨ x = h.1 *ᵥ y → ∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, γ ≠ 1 → 1 ≤ W * derivDef_10 D x (arithmeticAction γ x)) {p : ℕ → IsPolynomialRingsEqPred490 D.n ℝ} {m : ℕ → ℕ}
    (v1 : ∀ y ∈ D.X, ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, ∃ i, 0 < m i ∧ ConvexMeasureGenNs D 1 (arithmeticAction γ y) (p i))
    (v2 : ∀ i, p i ∈ D.X ∧ ∀ y, ConvexMeasureGenNs D 1 y (p i) → m i ≤ {γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3 | ConvexMeasureGenNs D c (arithmeticAction γ y) (p i)}.encard)
    (v3 : ∀ s : Finset ℕ, ∑ i ∈ s, (m i : ℝ)⁻¹ ≤ V) {j : ℕ}
    (hj : 2 * ((2 * ((2 * D.n ^ 4 * R * E + 1) * R) + 1) ^ D.n) ^ D.n * V < 2 ^ j) :
    ∃ α ∈ CoreArithmeticNs1252 D r 3, ∃ g, ν g ((b ^ 4) ^ (j + 1)) ∧ ‖coeff_deg_sum_mem_lem ℚ_[r] α‖ ≤ ‖g‖ + 1 ∧
      ∀ v, euclid_norm_eq_lem_8 D (h.1 *ᵥ y) ((artin_galois_iff_lem_86 α - h.1) *ᵥ v) ≤ (4 / E) ^ 2 * euclid_norm_eq_lem_8 D y v := by
  letI : MeasurableSpace (ClosedStruct6 D) := borel _
  haveI : BorelSpace (ClosedStruct6 D) := ⟨rfl⟩
  obtain ⟨N, hN⟩ := matrix_linear_exists_lem_718 (matrix_linear_mem_lem_2604 hy).2
  have PolynomialRingsNs606 : (16 * c' * W + 2 : ℝ) ≤ E := by exact_mod_cast E2
  have CoreArithmeticNs3744 : (2 : ℝ) ≤ E := le_trans (by simp; positivity) PolynomialRingsNs606
  have PolynomialRingsNs1206 : (0 : ℝ) < E := by linarith
  have nn : ∀ v, 0 ≤ euclid_norm_eq_lem_8 D y v := fun v => (matrix_linear_mem_lem_2604 hy).2.posSemidef.dotProduct_mulVec_nonneg v
  have om : ∀ (A) (a : ℝ) v, N A ≤ a → euclid_norm_eq_lem_8 D y (A *ᵥ v) ≤ a ^ 2 * euclid_norm_eq_lem_8 D y v := fun A a v l =>
    (hN.op A v).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hN.nn A) l 2) (nn v))
  obtain ⟨κ, hκ⟩ : ∃ κ : ClosedStruct6 D → ℝ, ∀ g, κ g = max 0 (1 - E * N (g.1 - 1)) := ⟨_, fun _ => rfl⟩
  have linear_recurrence_eq_lem_486 : Continuous κ := funext hκ ▸ continuous_const.max (continuous_const.sub (continuous_const.mul
    (hN.matrix_linear_le_lem_368.comp (continuous_subtype_val.sub continuous_const))))
  have linear_recurrence_eq_lem_500 : ∀ g, κ g ≠ 0 → N (g.1 - 1) < 1 / E := fun g n => (lt_div_iff₀' PolynomialRingsNs1206).2 (by_contra fun l =>
    n ((hκ g).trans (max_eq_left (by linarith))))
  have linear_recurrence_eq_lem_320 : ∀ g, 0 ≤ κ g ∧ κ g ≤ 1 := fun g => hκ g ▸ ⟨le_max_left _ _, max_le zero_le_one (by nlinarith [hN.nn (g.1 - 1)])⟩
  have linear_recurrence_eq_lem_476 : κ 1 ≠ 0 := by rw [hκ, show (1 : ClosedStruct6 D).1 - 1 = 0 from sub_self _, hN.z]; simp
  have linear_recurrence_eq_lem_844 : HasCompactSupport κ := .intro ((gp.out D).1.isClosedEmbedding_subtypeVal.isCompact_preimage
    (((gp.out D).2.2.2.2 y hy).1 ((1 / E) ^ 2 * euclid_norm_eq_lem_8 D y y))) fun g n => by_contra fun z => n ⟨g.2, by
      simpa only [sub_mulVec, one_mulVec, derivDef_10] using om _ _ y (linear_recurrence_eq_lem_500 g z).le⟩
  have linear_recurrence_eq_lem_372 : ∀ (g w x : ClosedStruct6 D) v, κ x ≠ 0 → κ (g⁻¹ * w * x) ≠ 0 → euclid_norm_eq_lem_8 D (g.1 *ᵥ y) ((w.1 - g.1) *ᵥ v) ≤ (4 / E) ^ 2 * euclid_norm_eq_lem_8 D y v :=
    fun g w x v a b => by
    rw [show w.1 - g.1 = g.1 * ((g⁻¹ * w).1 - 1) by
      rw [mul_sub, mul_one]; exact congrArg (·.1 - g.1) (mul_inv_cancel_left g w).symm, ← mulVec_mulVec, core_arithmetic_eq_lem_16088, div_eq_mul_one_div]
    exact om _ _ v (hN.sum_ne_zero_of_abs_lem (one_div_le_one_div_of_le two_pos CoreArithmeticNs3744) (linear_recurrence_eq_lem_500 x a) (linear_recurrence_eq_lem_500 _ b))
  have fr : ∀ g : ClosedStruct6 D, g = 1 ∨ g = h → ∀ γ ∈ convexMeasureDef_742 D 3, ∀ x, κ x ≠ 0 → κ (g⁻¹ * γ * g * x) ≠ 0 → γ = 1 := by
    rintro g e w ⟨γ, m, hw⟩ x a b
    by_contra n
    have l := core_arithmetic_eq_lem_10620 (g.1 *ᵥ y) (by rcases e with rfl | rfl; exacts [.inl (one_mulVec y), .inr rfl]) γ m fun e =>
      n (Subtype.ext (hw.trans ((congrArg (artinGaloisDef_1108 ℝ) e).trans matrix_eq_lem_1670)))
    rw [mul_assoc g⁻¹] at b
    have u := linear_recurrence_eq_lem_372 g (w * g) x y a b
    rw [sub_mulVec, show (w * g).1 *ᵥ y = arithmeticAction γ (g.1 *ᵥ y) from (mulVec_mulVec y w.1 g.1).symm.trans (congrArg (· *ᵥ g.1 *ᵥ y) hw)] at u
    replace l := l.trans (mul_le_mul_of_nonneg_left (u.trans (mul_le_mul_of_nonneg_left core_arithmetic_le_lem_1694 (sq_nonneg _))) (Nat.cast_nonneg W))
    rw [div_pow, div_mul_eq_mul_div, mul_div_assoc', le_div_iff₀ (by positivity)] at l
    nlinarith
  have : DiscreteTopology (convexMeasureDef_742 D 3) := discreteTopology_of_isOpen_singleton_one (by
    rw [show ({1} : Set (convexMeasureDef_742 D 3)) = {γ | κ γ.1 ≠ 0} from Set.ext fun γ => ⟨fun e : γ = 1 => e ▸ linear_recurrence_eq_lem_476, fun e =>
      Subtype.ext (fr 1 (.inl rfl) γ γ.2 1 linear_recurrence_eq_lem_476 (by simpa using e))⟩]
    exact isOpen_ne_fun (linear_recurrence_eq_lem_486.comp continuous_subtype_val) continuous_const)
  obtain ⟨F, fd, zmodDef_286⟩ := abs_exists_of_ncard_lem Measure.haar hu hy v1 v2 v3
  replace zmodDef_286 := zmodDef_286.trans (mul_le_mul_left (card_le_lem_4 Measure.haar hN (U := {g | 1 / 2 ≤ κ g}) (M := 2 * D.n ^ 4 * R * E + 1) (Nat.succ_pos _) op
    fun g l => (hκ g).ge.trans' (le_max_of_le_right (by
      rw [← div_eq_mul_inv, mul_div_assoc', le_div_iff₀ (by positivity)] at l
      push_cast at l
      refine le_of_mul_le_mul_right ?_ (show (0 : ℝ) < 2 * D.n ^ 4 * R * E + 1 by positivity)
      nlinarith [mul_le_mul_of_nonneg_left l PolynomialRingsNs1206.le]))) _)
  generalize ((2 * ((2 * D.n ^ 4 * R * E + 1) * R) + 1) ^ D.n) ^ D.n = K at hj zmodDef_286
  have fin : K * Measure.haar {g | 1 / 2 ≤ κ g} * V ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.mul_ne_top (by simp) ((measure_mono fun g (a : _ ≤ _) =>
    subset_tsupport κ (one_half_pos.trans_le a).ne').trans_lt linear_recurrence_eq_lem_844.isCompact.measure_lt_top).ne) (by simp)
  obtain ⟨Q, k, e, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334, core_arithmetic_exists_lem_1208⟩ := rep _ Measure.haar (convexMeasureDef_742 D 3) (convexMeasureDef_728 D r) (fun j => convexMeasureDef_742 D (3 * r ^ j)) F κ (matrix_le_lem_144 dvd_rfl) rfl
    (fun i j l g m => m.imp fun γ => And.imp_left fun a => core_arithmetic_le_lem_6248 (mul_dvd_mul_left 3 (pow_dvd_pow r l)) a) (convex_measure_exists_lem_496 (by omega) hu) fd
    (zmodDef_286.trans_lt fin.lt_top) linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_844 linear_recurrence_eq_lem_320
  have := card_le_of_mvpoly_poly_lem_20 (convexMeasureDef_742 D 3)
  have artinGaloisDef_144 : 0 < Measure.haar.real F := ENNReal.toReal_pos (fd.measure_ne_zero (NeZero.ne _)) (zmodDef_286.trans_lt fin.lt_top).ne
  have s1 : 1 ≤ 2 * K * V * ⟪k 1, e⟫ := le_of_mul_le_mul_right (by
    have a := ENNReal.toReal_mono fin zmodDef_286
    have b := mul_meas_ge_le_integral_of_nonneg (μ := Measure.haar) (.of_forall fun g => (linear_recurrence_eq_lem_320 g).1)
      (linear_recurrence_eq_lem_486.integrable_of_hasCompactSupport linear_recurrence_eq_lem_844) (1 / 2)
    simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast, ← measureReal_def] at a
    rw [mul_assoc, (core_arithmetic_exists_lem_1208 1).2.1]
    nlinarith [mul_le_mul_of_nonneg_left b (show (0 : ℝ) ≤ K * V by positivity)]) artinGaloisDef_144
  obtain ⟨a, a1, a2, a3⟩ := convex_measure_iff_lem_84 hu
  obtain ⟨δ, g, d1, d2⟩ := coreArithmeticDef_1216 tau schemes_curves_eq_lem_1218 matrix_linear_eq_lem_1756 sp matrix_le_lem_74 T n1 polynomial_rings_not_lem_24 convexMeasureDef_106 a a2 Q (by simpa only [a3] using witt_subspace_eq_lem_336) core_arithmetic_exists_lem_182 matrix_linear_ne_zero_lem_334 (u := k 1) (v := k h) (j := j)
    (fun w j f d => ((core_arithmetic_exists_lem_1208 1).2.2.2 h).2 w j (by simpa only [a3] using f) (Subtype.dense_iff.2 (d.trans (closure_mono (by
      rintro _ ⟨_, ⟨δ, m, rfl⟩, rfl⟩
      exact ⟨_, ⟨δ, m, rfl⟩, (a1 δ).symm⟩))))) (by
      have mvpoly_poly_eq_lem_1986 := (core_arithmetic_exists_lem_1208 1).2.2.1 (fr 1 (.inl rfl))
      have polynomial_rings_eq_lem_4406 := (core_arithmetic_exists_lem_1208 h).2.2.1 (fr h (.inr rfl))
      rw [mul_right_cancel₀ artinGaloisDef_144.ne' ((core_arithmetic_exists_lem_1208 h).2.1.trans (core_arithmetic_exists_lem_1208 1).2.1.symm)] at polynomial_rings_eq_lem_4406
      have polynomial_rings_eq_lem_3516 : (2 * K * V : ℝ) < 2 ^ j := by exact_mod_cast hj
      have polynomial_rings_exists_lem_690 : 0 < ⟪k 1, e⟫ := pos_of_mul_pos_right (one_pos.trans_le s1) (by positivity)
      nlinarith [sq_nonneg (‖k 1‖ - ‖k h‖), mul_lt_mul_of_pos_right polynomial_rings_eq_lem_3516 (mul_pos polynomial_rings_exists_lem_690 polynomial_rings_exists_lem_690), mul_le_mul_of_nonneg_right s1 polynomial_rings_exists_lem_690.le])
  obtain ⟨γ, m, γ', m', x, x1, core_arithmetic_le_lem_5742⟩ := ((core_arithmetic_exists_lem_1208 1).2.2.2 h).1 δ d1
  have z : ∀ ε : convexMeasureDef_728 D r, ε.1 ∈ convexMeasureDef_742 D 3 → ‖coeff_deg_sum_mem_lem ℚ_[r] (a ε)‖ ≤ 1 := fun ε m => ((a3 3 ε).1 m).elim fun γ e => by
    rw [← e.2, show coeff_deg_sum_mem_lem ℚ_[r] (matrixMatrixDef_106 γ) = IsAbsPropPred2 ℚ_[r] γ.1 from matrix_linear_eq_lem_10664 _]; exact nz _
  obtain ⟨ε, rfl⟩ : ∃ ε : convexMeasureDef_728 D r, ε.1 = γ := ⟨⟨γ, matrix_le_lem_144 dvd_rfl m⟩, rfl⟩
  obtain ⟨ε', rfl⟩ : ∃ ε : convexMeasureDef_728 D r, ε.1 = γ' := ⟨⟨γ', matrix_le_lem_144 dvd_rfl m'⟩, rfl⟩
  refine ⟨a (ε' * δ * ε), (a2 _).2 ⟨_, rfl⟩, g, d2.1, ?_, fun v => ?_⟩
  · rw [map_mul, map_mul, map_mul, map_mul]
    exact (norm_sum_eq_lem_28 (z ε m) _).trans ((matrixLinearDef_216 (z ε' m') _).trans ((norm_le_insert' _ g).trans (add_le_add_right d2.2.le _)))
  rw [show artin_galois_iff_lem_86 (a (ε' * δ * ε)) = _ from a1 _]
  exact linear_recurrence_eq_lem_372 h _ x v x1 (by rwa [mul_one] at core_arithmetic_le_lem_5742)

theorem bij_dvd_lem (tensorKronecker : ArtinGaloisStruct496) (gp : IsPolynomialRingsIffPred) (num : CoreArithmeticNs938) (matrix_sum_eq_zero_lem_18 : IsConvexMeasureExistsPred44) (sum_eq_lem_2258 : MatrixLinearNs1676.IsCoprimeMemPred4) (tr : ArtinGaloisNs3102) (polynomial_rings_iff_lem_218 : IsArtinGaloisExistsPred328) (matrix_linear_exists_lem_470 : MatrixLinearNs2372.IsArtinGaloisExistsPred504) (sqrtNormIntegralDef : MatrixLinearNs2372.ArtinGaloisNs94) (schemes_curves_eq_lem_1218 : AnalyticSubmoduleStruct)
    (matrix_linear_eq_lem_1756 : IsMatrixLinearExistsPred252) (convex_measure_eq_lem_7024 : IsConvexMeasureExistsPred56) : IsBijExistsPred2 := by
  intro D₀ y₀ t₀ cut n
  obtain ⟨s₀, -, core_arithmetic_eq_lem_13896, sumDef_200⟩ := cut.matrix_linear_eq_lem_14106
  obtain ⟨r, hr, matrix_le_lem_74, Z₀, T₀⟩ := prime_exists_lem_24 core_arithmetic_eq_lem_13896
  obtain ⟨matrix_linear_eq_lem_12938, complexAnalyticDef_134⟩ := abelian_heights_eq_lem_2592 T₀
  obtain ⟨d, mvpolyPolyDef_720⟩ := IsConvexMeasureLePred100 num tr polynomial_rings_iff_lem_218 s₀ sumDef_200 n
  obtain ⟨c1, -, num⟩ := num n
  obtain ⟨c2, matrix_sum_eq_zero_lem_18⟩ := matrix_sum_eq_zero_lem_18 n
  obtain ⟨combinatoricsGraphDef_634, convex_measure_eq_lem_7024⟩ := convex_measure_eq_lem_7024 n
  have := Fact.mk gp
  have k := MatrixLinearNs2372.CurveReduction.PolynomialRingsNs220.PolynomialRingsNs1260.const
  have i := MatrixLinearNs2372.CurveReduction.PolynomialRingsNs220.PolynomialRingsNs1260.polynomial_rings_eq_lem_6
  have pE := (((k (16 * c1)).mul (polynomial_rings_mem_lem_548 c2 (i.add ((k 2).mul (polynomial_rings_mem_lem_548 2 ((k d).mul i)))))).add (k 2)).add ((k 16).mul i)
  obtain ⟨c, hc⟩ := (((polynomial_rings_mem_lem_548 (matrix_linear_eq_lem_12938 * 4) ((k 4).mul (((k 2).mul (polynomial_rings_mem_lem_548 n (polynomial_rings_mem_lem_548 n (((k 2).mul ((((k (2 * n ^ 4 * (1 + combinatoricsGraphDef_634) ^ c1)).mul pE).add
    (k 1)).mul (k ((1 + combinatoricsGraphDef_634) ^ c1)))).add (k 1))))).mul (polynomial_rings_mem_lem_548 combinatoricsGraphDef_634 i)))).mul (polynomial_rings_mem_lem_548 matrix_linear_eq_lem_12938 i)).add (k 1)).mul (k r)
  refine ⟨c, (), trivial, fun D ι X t sp le b _ Z h hh idealDef_134 => ?_⟩
  obtain ⟨Z', ν, T, n1, polynomial_rings_not_lem_24, convexMeasureDef_106, polynomial_rings_le_lem_1608⟩ := complexAnalyticDef_134 D ι X b
  replace mvpolyPolyDef_720 := mvpolyPolyDef_720 D ι X sp le b
  replace matrix_sum_eq_zero_lem_18 := matrix_sum_eq_zero_lem_18 D X le sp b.2.2.2.2.1 3
  obtain ⟨p, m, v1, v2, v3⟩ := convex_measure_eq_lem_7024 D X le sp b.2.2.2.2.1
  have hu := fun α => core_arithmetic_mem_of_coprime_lem_2 (r := r) (α := α) (by omega) fun α q => sum_eq_lem_2258 D α q sp
  replace hc := hc (X + Z + 2) (by omega)
  generalize coreArithmeticDef_224 ι y₀ = y at mvpolyPolyDef_720 idealDef_134 ⊢
  have hy := mvpolyPolyDef_720.1
  have nn : ∀ v, 0 ≤ euclid_norm_eq_lem_8 D y v := fun v => (matrix_linear_mem_lem_2604 hy).2.posSemidef.dotProduct_mulVec_nonneg v
  dsimp only at hc
  generalize hW : (X + Z + 2 + 2 * (d * (X + Z + 2)) ^ 2) ^ c2 = W at hc
  generalize hE : 16 * c1 * W + 2 + 16 * (X + Z + 2) = E at hc
  generalize hY : 2 * ((2 * ((2 * n ^ 4 * (1 + combinatoricsGraphDef_634) ^ c1 * E + 1) * (1 + combinatoricsGraphDef_634) ^ c1) + 1) ^ n) ^ n * (X + Z + 2) ^ combinatoricsGraphDef_634 = Y at hc
  have op : ∀ x ∈ D.X, ∀ x' ∈ D.X, derivDef_10 D x' x ≤ combinatoricsGraphDef_634 ^ 2 → ∀ v, 0 ≤ euclid_norm_eq_lem_8 D x' v → euclid_norm_eq_lem_8 D x v ≤ ((1 + combinatoricsGraphDef_634) ^ c1 : ℕ) ^ 2 * euclid_norm_eq_lem_8 D x' v :=
    fun x a x' b l v p => ((num D le x a x' b).2.2.2.1 v).trans (mul_le_mul_of_nonneg_right (le_trans (by
      have := Real.sqrt_le_iff.2 ⟨Nat.cast_nonneg combinatoricsGraphDef_634, l⟩
      push_cast; gcongr) (le_self_pow₀ (by exact_mod_cast Nat.one_le_pow _ _ (by omega)) two_ne_zero)) p)
  have core_arithmetic_eq_lem_10620 : ∀ (Z' : ℕ) x, MatrixLinearReductionNs D Z' x → X + Z' + 2 ≤ X + Z + 2 + 2 * (d * (X + Z + 2)) ^ 2 → ∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, γ ≠ 1 →
      1 ≤ W * derivDef_10 D x (arithmeticAction γ x) := fun Z' x a l γ m n => (((matrix_sum_eq_zero_lem_18 Z' x a).2 γ m n dvd_rfl).1).trans (mul_le_mul_of_nonneg_right
    (by rw [← hW]; exact_mod_cast Nat.pow_le_pow_left l c2) ((matrix_linear_mem_lem_2604 a.1).2.posSemidef.dotProduct_mulVec_nonneg _))
  obtain ⟨α, a1, g, a2, a3, polynomial_rings_le_lem_1128⟩ := convex_measure_prop_of_prime_norm_lem (mvpolyPolyDef_390 matrix_linear_exists_lem_470 sqrtNormIntegralDef) schemes_curves_eq_lem_1218 matrix_linear_eq_lem_1756 sp matrix_le_lem_74 T n1 polynomial_rings_not_lem_24 convexMeasureDef_106 hu hy ⟨h, hh⟩ (c := combinatoricsGraphDef_634) (V := (X + Z + 2) ^ combinatoricsGraphDef_634)
    (R := (1 + combinatoricsGraphDef_634) ^ c1) (E := E) (W := W) (num D le y hy y hy).2.2.2.2.2.2.1 (by omega) (fun g l => by
      have gy := (polynomial_rings_eq_lem_90 g).2 y hy
      refine ⟨fun v => ?_, fun v => ?_⟩
      · have := op y hy _ gy (((tensorKronecker D y hy).2.2.1 _ gy).2.2.1 ▸ l) (g.1 *ᵥ v)
        rw [core_arithmetic_eq_lem_16088] at this
        exact this (nn v)
      exact (MatrixLinearNs1216.PolynomialRingsNs1260.submodule_eq_of_matrix_lem_4 (polynomial_rings_eq_lem_90 g).1 y v).ge.trans (op _ gy y hy l v (nn v)))
    (fun x e => e.elim (fun e => e ▸ core_arithmetic_eq_lem_10620 _ y mvpolyPolyDef_720 (by
      have : 2 * (d * X) ^ 2 ≤ 2 * (d * (X + Z + 2)) ^ 2 := by gcongr; omega
      omega)) fun e => e ▸ core_arithmetic_eq_lem_10620 Z _ idealDef_134 (by omega)) v1 v2 (fun s => (v3 s).trans (by push_cast; gcongr; simp))
    (j := Nat.log 2 Y + 1) (lt_of_le_of_lt (by
      rw [← hY]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (pow_le_pow (pow_le_pow (by gcongr) (by omega) le)
        (Nat.one_le_pow _ _ (by omega)) le))) (Nat.lt_pow_succ_log_self one_lt_two Y))
  refine ⟨α, ⟨det_card_eq_lem_14 a1, hu α a1, (core_arithmetic_eq_of_norm_lem_6 a1 (Nat.succ_ne_zero _) (a3.trans ?_)).imp fun q h => ⟨h.1, h.2.1.trans hc, h.2.2⟩⟩, fun v => ?_⟩
  · have : ((2 ^ matrix_linear_eq_lem_12938) ^ 4) ^ (Nat.log 2 Y + 1 + 1) * (X + 2) ^ matrix_linear_eq_lem_12938 ≤ (4 * Y) ^ (matrix_linear_eq_lem_12938 * 4) * (X + Z + 2) ^ matrix_linear_eq_lem_12938 := by
      have := Nat.pow_log_le_self 2 (show Y ≠ 0 by rw [← hY]; positivity)
      rw [← pow_mul 2, pow_right_comm]
      gcongr <;> omega
    rw [Nat.cast_succ]
    exact add_le_add_left ((polynomial_rings_le_lem_1608 g _ a2).trans (by exact_mod_cast this)) 1
  have CoreArithmeticNs3744 : (16 * Z + 1 : ℝ) ≤ E := by exact_mod_cast (by omega : 16 * Z + 1 ≤ E)
  have CoreArithmeticNs3124 : (0 : ℝ) ≤ Z := Nat.cast_nonneg Z
  refine (mul_le_mul_of_nonneg_left (polynomial_rings_le_lem_1128 v) CoreArithmeticNs3124).trans (mul_assoc _ _ (euclid_norm_eq_lem_8 D y v) ▸ mul_le_of_le_one_left (nn v) ?_)
  rw [div_pow, mul_div_assoc', div_le_one (pow_pos (by linarith) 2)]
  nlinarith

end PureShimura.CoreArithmeticNs3740.M
