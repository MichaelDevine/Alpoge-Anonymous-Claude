import Proofs.ArtinGalois.ComplexAnalyticNs108PrimeLt
import Proofs.CoreArithmetic.CoreArithmeticInjNsValAbsNeZero
import Proofs.CoreArithmetic.CoreArithmeticNs1376ArtinGaloisNe
import Proofs.MatrixLinear.CoreArithmeticNs1376MatrixLinearEq

set_option autoImplicit false
noncomputable section
namespace MatrixLinearNs2372.CoreArithmeticNs1376
open Matrix Complex MatrixLinearNs2372.PolynomialRingsNs244
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}
open MatrixLinearNs2372.ComplexAnalyticNs108 MatrixLinearNs2372.CoreArithmeticInjNs

theorem core_arithmetic_prop_lem_422 (l1 : coefficientNorm) (core_arithmetic_le_lem_2090 : ConvexMeasureNs386) (core_arithmetic_le_lem_6338 : MatrixLinearNs992) (val_fld_3436 : MatrixLinearNs2856) (val_fld_5530 : ArtinGaloisNs2432) (c0 : CoreArithmeticNs100) (g2 : MatrixLinearNs1854.MatrixLinearNs68) (coreArithmeticDef_2204 : MatrixLinearNs1854.ArtinGaloisNs2546)
    (matrix_linear_eq_lem_266 : MatrixLinearNs1854.CombinatoricsGraphNs1000) : IsArtinGaloisLtPred84 :=
  fun _ _ _ _ _ _ _ mk h4 a p _ MatrixLinearNs996 _ _ h => matrix_linear_prop_lem_218 l1 core_arithmetic_le_lem_2090 core_arithmetic_le_lem_6338 val_fld_3436 val_fld_5530 c0 g2 coreArithmeticDef_2204 matrix_linear_eq_lem_266 mk h4 a p MatrixLinearNs996 h

theorem matrix_linear_eq_lem_12602 (y z : PlacedSiteTensor g ℤ) (A : AbelianHeightsNs14 g ℤ) : matrix_linear_exists_lem_20 (y * z) A = matrix_linear_exists_lem_20 y (matrix_linear_exists_lem_20 z A) := by
  ext i j
  exact congrFun (mulVec_mulVec (fun q : artinGaloisDef_1040 g × artinGaloisDef_1040 g => A q.1 q.2) y z).symm (i, j)
theorem core_arithmetic_eq_lem_4806 (γ : IsMultiplicativeSpectrumPoint g) (A : AbelianHeightsNs14 g ℤ) : matrix_linear_exists_lem_20 (complexAnalyticDef_70 γ) A = γ.1 * A * (γ⁻¹).1 := by
  ext i j
  simp only [matrix_linear_exists_lem_20, complexAnalyticDef_70, of_apply, kroneckerMap_apply, transpose_apply, mul_apply, Fintype.sum_prod_type,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
theorem matrix_linear_eq_lem_8856 (y : PlacedSiteTensor g ℤ) (a b : artinGaloisDef_1040 g × artinGaloisDef_1040 g) : matrix_linear_exists_lem_20 y (single b.1 b.2 1) a.1 a.2 = y a b := by
  simp only [matrix_linear_exists_lem_20, of_apply]
  rw [Finset.sum_eq_single b (fun q _ h => ?_) (by simp)]
  · simp
  · rw [single_apply_of_ne _ _ _ _ _ fun e => h (Prod.ext e.1.symm e.2.symm), mul_zero]
theorem core_arithmetic_eq_lem_24756 {l : ℕ} {y z : PlacedSiteTensor g ℤ} (h : ∀ A, TensorLiouvilleNs68 l (matrix_linear_exists_lem_20 y A) (matrix_linear_exists_lem_20 z A)) : CoreArithmeticNs1746 l (y - z) := fun a b => by
  have := h (single b.1 b.2 1) a.1 a.2
  rwa [Matrix.sub_apply, matrix_linear_eq_lem_8856, matrix_linear_eq_lem_8856] at this

theorem core_arithmetic_eq_of_matrix_lem_328 (O : ValuationSubring ℂ) {a b : ℕ} (d : a ∣ b) (h : O.valuation (b : ℂ) = 1) :
    O.valuation (a : ℂ) = 1 := by
  obtain ⟨c, rfl⟩ := d
  rw [Nat.cast_mul, map_mul] at h
  exact le_antisymm (abs_ne_zero_lem_220 _ a) (h.ge.trans (mul_le_of_le_one_right' (abs_ne_zero_lem_220 _ c)))
theorem artin_galois_prop_lem_422 (sys : IsCoreArithmeticLtPred76) {M l : ℕ} (convexMeasureDef_642 : 0 < l) {c₀ : MatrixLinearNs1568 g M} {τ : ArtinGaloisNs1088 g} (h : τ ∈ absDef_314 g)
    (n0 : matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ c₀ ≠ 0) : WittSubspaceNs1120 (2 * l) (coreArithmeticDef_2886 (2 * l)) (subsetEqualIndicator l c₀ τ) ∧ PolynomialRingsNs300 (2 * l) (subsetEqualIndicator l c₀ τ) := by
  obtain ⟨S, H⟩ := sys g (2 * l) (by omega) τ h
  rw [show ((2 * l : ℕ) : ℤ) = 2 * l by push_cast; rfl] at S H
  refine ⟨?_, fun a => (H a).imp fun m hm => div_ne_zero hm n0⟩
  convert matrix_linear_eq_lem_6698 S (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ c₀)⁻¹ using 2
  rw [subsetEqualIndicator, div_eq_inv_mul]
theorem artin_galois_ne_zero_lem_136 {l : ℕ} (convexMeasureDef_642 : 0 < l) : MatrixLinearNs120 l (coreArithmeticDef_2886 (2 * l)) := fun n h => by
  have l1 : (l : ℂ) ≠ 0 := by exact_mod_cast convexMeasureDef_642.ne'
  refine ((artin_galois_eq_lem_9808 convexMeasureDef_642).zpow_eq_one_iff_dvd n).1 (Eq.trans ?_ h)
  rw [coreArithmeticDef_2886, ex, ex, ← exp_int_mul]
  congr 1; push_cast; field_simp; ring
theorem complex_analytic_eq_lem_556 {M l : ℕ} (M0 : 0 < M) (convexMeasureDef_642 : 0 < l) (c₀ c : MatrixLinearNs1568 g M) (τ : ArtinGaloisNs1088 g) {e : ArtinGaloisFramesNs g}
    (h : ∀ i, 4 * ((c i : ℕ) : ℤ) = M * e i) : subsetEqualIndicator l c₀ τ ((l : ℤ) • e) = artin_galois_eq_lem_56 M c₀ τ c := by
  rw [subsetEqualIndicator, artin_galois_eq_lem_56, core_arithmetic_exists_lem_744, core_arithmetic_eq_lem_6676 M τ c]
  congr 2
  funext i
  have : (4 : ℚ) * ((c i : ℕ) : ℤ) = M * e i := by exact_mod_cast h i
  rw [div_eq_div_iff (by positivity) (by positivity), Pi.smul_apply, smul_eq_mul]
  push_cast at this ⊢
  linear_combination -l * this
theorem core_arithmetic_exists_lem_1328 {M l : ℕ} (M0 : 0 < M) (d : 4 ∣ M) (convexMeasureDef_642 : 0 < l) {c₀ : MatrixLinearNs1568 g M} {τ : ArtinGaloisNs1088 g}
    (S : WittSubspaceNs1120 (2 * l) (coreArithmeticDef_2886 (2 * l)) (subsetEqualIndicator l c₀ τ)) (e : ArtinGaloisFramesNs g) :
    ∃ n c, subsetEqualIndicator l c₀ τ ((l : ℤ) • e) = coreArithmeticDef_2886 (2 * l) n * artin_galois_eq_lem_56 M c₀ τ c := by
  obtain ⟨q, rfl⟩ := d
  have lt : ∀ i, (e i % 4).toNat * q < 4 * q := fun i => Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  have := S.convex_measure_exists_lem_240 ((l : ℤ) • fun i => e i % 4) fun i => e i / 4
  rw [complex_analytic_eq_lem_556 M0 convexMeasureDef_642 c₀ (fun i => ⟨_, lt i⟩) τ fun i => by
    push_cast; rw [Int.toNat_of_nonneg (by omega)]; ring] at this
  refine ⟨_, _, Eq.trans (congrArg _ (funext fun i => ?_)) this⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination -(l : ℤ) * Int.emod_add_mul_ediv (e i) 4
theorem val_prop_of_prod_lem {M l : ℕ} (M0 : 0 < M) (d : 4 ∣ M) (convexMeasureDef_642 : 0 < l) {c₀ : MatrixLinearNs1568 g M} {τ : ArtinGaloisNs1088 g}
    (S : WittSubspaceNs1120 (2 * l) (coreArithmeticDef_2886 (2 * l)) (subsetEqualIndicator l c₀ τ)) (O : ValuationSubring ℂ) (h : ∀ c, artin_galois_eq_lem_56 M c₀ τ c ∈ O)
    {T : Finset (MatrixLinearNs1568 g M)} (q : IsCardExistsPred94 T) {χ : ℂ} (hχ : χ ∈ O) (e : χ * ∏ c ∈ T, artin_galois_eq_lem_56 M c₀ τ c = 1) :
    CoreArithmeticNs3170 O.valuation l (subsetEqualIndicator l c₀ τ) := fun a => by
  classical
  constructor
  · obtain ⟨n, c, e⟩ := core_arithmetic_exists_lem_1328 M0 d convexMeasureDef_642 S a
    rw [e, map_mul, core_arithmetic_eq_lem_13824 _ S (by omega), one_mul]
    exact (O.valuation_le_one_iff _).2 (h c)
  · obtain ⟨c, hc, k⟩ := q.2 a
    choose m hm using k
    refine ⟨m, ?_⟩
    rw [show (l : ℤ) • a + (2 * l : ℤ) • m = (l : ℤ) • (a + (2 : ℤ) • m) by module,
      complex_analytic_eq_lem_556 M0 convexMeasureDef_642 c₀ c τ fun i => by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linear_combination hm i]
    rw [← Finset.mul_prod_erase T _ hc, mul_left_comm] at e
    have := congrArg O.valuation e
    rw [map_mul, map_one] at this
    exact le_antisymm ((O.valuation_le_one_iff _).2 (h c)) (this.ge.trans (mul_le_of_le_one_right'
      ((O.valuation_le_one_iff _).2 (mul_mem hχ (prod_mem fun c _ => h c)))))
theorem core_arithmetic_prop_lem_298 {M l : ℕ} (M0 : 0 < M) (d : 4 ∣ M) (convexMeasureDef_642 : 0 < l) {c₀ : MatrixLinearNs1568 g M} {τ : ArtinGaloisNs1088 g}
    (S : WittSubspaceNs1120 (2 * l) (coreArithmeticDef_2886 (2 * l)) (subsetEqualIndicator l c₀ τ)) (h : ∀ c, IsAlgebraic ℚ (artin_galois_eq_lem_56 M c₀ τ c)) (a : ArtinGaloisFramesNs g) :
    IsAlgebraic ℚ (subsetEqualIndicator l c₀ τ a) := by
  have core_arithmetic_le_lem_4728 : IsIntegral (integralClosure ℚ ℂ) (2 ^ g * subsetEqualIndicator l c₀ τ a) :=
    witt_subspace_eq_lem_48 S (by omega) (integralClosure ℚ ℂ).toSubring (fun m => by
      obtain ⟨n, c, e⟩ := core_arithmetic_exists_lem_1328 M0 d convexMeasureDef_642 S ((2 : ℤ) • m)
      rw [show (2 * l : ℤ) • m = (l : ℤ) • (2 : ℤ) • m by module, e]
      refine IsIntegral.mul (IsIntegral.of_pow (n := 8 * (2 * l : ℤ).natAbs ^ 2) ?_ ?_) (h c).isIntegral
      · have := Int.natAbs_pos.2 (show (2 * l : ℤ) ≠ 0 by omega); positivity
      · rw [core_arithmetic_ne_zero_lem_2 S]; exact isIntegral_one) a
  have := (isIntegral_algebraMap (R := ℚ) (A := ℂ) (x := (2 ^ g)⁻¹)).mul (isIntegral_trans (R := ℚ) _ core_arithmetic_le_lem_4728)
  rw [map_inv₀, map_pow, map_ofNat, inv_mul_cancel_left₀ (pow_ne_zero _ two_ne_zero)] at this
  exact this.isAlgebraic
theorem core_arithmetic_eq_of_val_lem_6 {O : ValuationSubring ℂ} {σ : ℂ ≃+* ℂ} (h : ArtinGaloisNs1728 O σ) {n : ℕ} (hn : O.valuation (n : ℂ) = 1)
    {z : ℂ} (e : z ^ n = 1) : σ z = z := by
  have n0 : n ≠ 0 := by rintro rfl; simp at hn
  have coeffDef_70 := core_arithmetic_eq_lem_18904 O.valuation n0 e
  have z0 : z ≠ 0 := by rintro rfl; simp at coeffDef_70
  have := h z (IsIntegral.of_pow (R := ℚ) (Nat.pos_of_ne_zero n0) (e ▸ isIntegral_one)).isAlgebraic
    ((O.valuation_le_one_iff _).1 coeffDef_70.le)
  refine (div_eq_one_iff_eq z0).1 (core_arithmetic_ne_zero_lem_206 O.valuation hn (by rw [div_pow, ← map_pow, e, map_one, div_one]) ?_)
  rwa [div_sub_one z0, map_div₀, coeffDef_70, div_one]

theorem core_arithmetic_eq_lem_20590 (artin_galois_eq_lem_6502 : IsPolynomialRingsExistsPred170) (matrix_linear_le_lem_378 : IsArtinGaloisLtPred84) (c0 : CoreArithmeticNs100) (h4 : IsArtinGaloisMemPred24) (sys : IsCoreArithmeticLtPred76) : IsPrimeValExistsPred6 := by
  rintro g M m lv I c₀ ⟨T, c₁⟩ τ τ' S X 𝔥 N₀ v l ⟨hτ, hτ', n0, h_ne_zero_hyp_1888, h_step_hyp_7094, norm_sum_le_lem_4⟩ ⟨q, e1, e2, -⟩ alg a p lp lo
  obtain ⟨𝒯, ⟨M0, d, -⟩, -⟩ := lv.2.1
  have convexMeasureDef_642 := lp.pos
  obtain ⟨S1, H1⟩ := artin_galois_prop_lem_422 sys convexMeasureDef_642 hτ n0
  obtain ⟨CoreArithmeticNs2740, H2⟩ := artin_galois_prop_lem_422 sys convexMeasureDef_642 hτ' h_ne_zero_hyp_1888
  simp only [fun c => (norm_sum_le_lem_4 c).1] at e1
  simp only [fun c => (norm_sum_le_lem_4 c).2] at e2
  have key : ∀ (O : ValuationSubring ℂ) σ, O.valuation (M * l : ℂ) = 1 → (∀ i, S i ∈ O) → ArtinGaloisNs1728 O σ →
      (∀ c, σ (S (I.u c)) = S (I.u' c)) → ∀ γ : IsMultiplicativeSpectrumPoint g, PolynomialRingsRingNs 32 γ.1 → MatrixLinearNs100 (S I.ζ) (subsetEqualIndicator l c₀ τ) (subsetEqualIndicator l c₀ τ') O γ.1 →
      ∃ u, SchemesCurvesNs244 σ τ τ' u ∧ TensorLiouvilleNs68 4 (u 4) 1 ∧ (matrix_linear_exists_lem_470 l (u l) = matrix_linear_exists_lem_470 l γ.1 ∨ matrix_linear_exists_lem_470 l (u l) = -matrix_linear_exists_lem_470 l γ.1) := by
    rintro O σ v1 hO polynomial_rings_eq_lem_5384 hσ γ pm ⟨k', rel⟩
    rw [← Nat.cast_mul] at v1
    have h_eq_hyp_8952 := core_arithmetic_eq_of_matrix_lem_328 O (Dvd.intro l rfl) v1
    have v2 : O.valuation 2 = 1 := core_arithmetic_eq_of_matrix_lem_328 O (a := 2) (Dvd.dvd.trans (by norm_num) d) h_eq_hyp_8952
    have core_arithmetic_le_lem_5828 : 0 < 8 * M ^ 2 := by positivity
    have matrix_linear_mem_lem_1776 : ex (1 / (8 * M ^ 2)) ^ (8 * M ^ 2) = 1 := by exact_mod_cast (artin_galois_eq_lem_9808 core_arithmetic_le_lem_5828).pow_eq_one
    have coeffDef_70 := core_arithmetic_eq_lem_18904 O.valuation core_arithmetic_le_lem_5828.ne' matrix_linear_mem_lem_1776
    obtain ⟨u, mk, matrix_linear_eq_lem_2250, k, hk⟩ := artin_galois_eq_lem_6502 g M lv σ c₀ τ hτ τ' hτ' n0 (core_arithmetic_eq_of_val_lem_6 polynomial_rings_eq_lem_5384 (by
      rw [show ((8 * M ^ 2 : ℕ) : ℂ) = 2 ^ 3 * M ^ 2 by push_cast; ring, map_mul, map_pow, map_pow, v2, h_eq_hyp_8952]
      simp) matrix_linear_mem_lem_1776) fun c => by rw [← (norm_sum_le_lem_4 c).1, ← (norm_sum_le_lem_4 c).2, hσ]
    have h_coprime_hyp_6 : TensorLiouvilleNs68 32 (u 32) 1 := by
      have : 32 ∣ 2 * M := Nat.mul_dvd_mul_left 2 lv.1
      exact polynomial_rings_dvd_lem_58 (mk.core_arithmetic_ne_zero_lem_468 _ _ (by omega) this) (PolynomialRingsNs244.matrix_linear_eq_lem_9064 this matrix_linear_eq_lem_2250)
    have matrix_linear_eq_lem_1198 : 0 < 32 * l ^ 2 := by positivity
    have CoreArithmeticNs3954 := val_prop_of_prod_lem M0 d convexMeasureDef_642 S1 O (fun c => (norm_sum_le_lem_4 c).1 ▸ hO _) q (hO _) e1
    have G2 := val_prop_of_prod_lem M0 d convexMeasureDef_642 CoreArithmeticNs2740 O (fun c => (norm_sum_le_lem_4 c).2 ▸ hO _) q (hO _) e2
    have fr := ncard_supp_eq_zero_of_lin_indep_lem O.valuation l lo CoreArithmeticNs2740 H2 v2 (core_arithmetic_eq_of_matrix_lem_328 O (Dvd.intro_left M rfl) v1) (artin_galois_ne_zero_lem_136 convexMeasureDef_642) G2
      (.inl (polynomial_rings_dvd_lem_58 (polynomial_rings_eq_lem_6244 (mk.core_arithmetic_ne_zero_lem_468 _ _ matrix_linear_eq_lem_1198 (Dvd.intro _ rfl))) h_coprime_hyp_6)) pm
      (κ := ex (1 / (8 * M ^ 2)) ^ k' / ex (1 / (8 * M ^ 2)) ^ k) (by simp only [map_div₀, map_pow, coeffDef_70]; simp)
      fun x => by
        have h1 := polynomial_rings_eq_lem_5384 _ (core_arithmetic_prop_lem_298 M0 d convexMeasureDef_642 S1 (fun c => (norm_sum_le_lem_4 c).1 ▸ alg _) x)
          ((O.valuation_le_one_iff _).1 (abelian_heights_prop_of_norm_lem _ S1 H1 (by omega) v2 CoreArithmeticNs3954 x).1)
        have h2 := O.valuation.map_add_lt h1 (rel x)
        rw [hk l _ matrix_linear_eq_lem_1198 dvd_rfl, h_step_hyp_7094, sub_add_sub_cancel] at h2
        have z0 := pow_ne_zero k (torus_fourier_ne_zero_lem_4 (1 / (8 * M ^ 2)))
        rwa [← mul_div_cancel₀ (ex (1 / (8 * M ^ 2)) ^ k') z0, mul_assoc, ← mul_sub, map_mul, map_pow, coeffDef_70,
          one_pow, one_mul] at h2
    have co := PolynomialRingsNs244.matrix_eq_lem_1104.1 (mk.core_arithmetic_ne_zero_lem_468 l _ matrix_linear_eq_lem_1198 ⟨32 * l, by ring⟩)
    exact ⟨u, mk, polynomial_rings_dvd_lem_58 (mk.core_arithmetic_ne_zero_lem_468 4 32 (by norm_num) (by norm_num)) (PolynomialRingsNs244.matrix_linear_eq_lem_9064 (by norm_num) h_coprime_hyp_6),
      fr.imp (fun h => co.trans (PolynomialRingsNs244.matrix_eq_lem_1104.1 h)) fun h => co.trans ((PolynomialRingsNs244.matrix_eq_lem_1104.1 h).trans (map_neg _ _))⟩
  by_cases ex : ∃ σ₀ u₀, ∃ γ₀ : IsMultiplicativeSpectrumPoint g, SchemesCurvesNs244 σ₀ τ τ' u₀ ∧ TensorLiouvilleNs68 4 (u₀ 4) 1 ∧
      (matrix_linear_exists_lem_470 l (u₀ l) = matrix_linear_exists_lem_470 l γ₀.1 ∨ matrix_linear_exists_lem_470 l (u₀ l) = -matrix_linear_exists_lem_470 l γ₀.1)
  swap
  · exact ⟨0, fun O σ a b c d γ e f => let ⟨u, h⟩ := key O σ a b c d γ e f; (ex ⟨σ, u, γ, h⟩).elim⟩
  obtain ⟨σ₀, u₀, γ₀, mk₀, f₀, s₀⟩ := ex
  refine ⟨complexAnalyticDef_70 γ₀ * v * complexAnalyticDef_70 γ₀⁻¹, fun O σ v1 hO polynomial_rings_eq_lem_5384 hσ γ pm rel => core_arithmetic_eq_lem_24756 fun A => ?_⟩
  obtain ⟨u, mk, f, s⟩ := key O σ v1 hO polynomial_rings_eq_lem_5384 hσ γ pm rel
  obtain ⟨u', mk', hu'⟩ := (c0 g σ₀ τ τ' u₀ mk₀).1
  have i0 := PolynomialRingsNs244.matrix_eq_lem_1104.1 (hu' l convexMeasureDef_642).1
  have core_arithmetic_le_lem_4728 := congrArg (matrix_linear_exists_lem_470 l) (matrix_linear_eq_lem_11938 γ₀)
  have core_arithmetic_le_lem_2850 := congrArg (matrix_linear_exists_lem_470 l) (matrix_linear_eq_lem_11938 γ)
  have core_arithmetic_le_lem_3670 := congrArg (matrix_linear_exists_lem_470 l) (matrix_linear_exists_lem_144 γ)
  rw [map_mul, map_one] at i0 core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850 core_arithmetic_le_lem_3670
  have s' : matrix_linear_exists_lem_470 l (u' l) = matrix_linear_exists_lem_470 l (γ₀⁻¹).1 ∨ matrix_linear_exists_lem_470 l (u' l) = -matrix_linear_exists_lem_470 l (γ₀⁻¹).1 :=
    s₀.imp (fun h => left_inv_eq_right_inv (h ▸ i0) core_arithmetic_le_lem_4728) fun h =>
      left_inv_eq_right_inv (h ▸ i0) (by rw [neg_mul_neg, core_arithmetic_le_lem_4728])
  have matrix_linear_eq_lem_2540 : ∀ Y Z : AbelianHeightsNs14 g ℤ, TensorLiouvilleNs68 l (u' l * u l * Y) (Z * (u' l * u l)) ↔
      matrix_linear_exists_lem_470 l (γ₀⁻¹).1 * matrix_linear_exists_lem_470 l γ.1 * matrix_linear_exists_lem_470 l Y = matrix_linear_exists_lem_470 l Z * (matrix_linear_exists_lem_470 l (γ₀⁻¹).1 * matrix_linear_exists_lem_470 l γ.1) := fun Y Z => by
    rw [PolynomialRingsNs244.matrix_eq_lem_1104]
    rcases s with s | s <;> rcases s' with s' | s' <;>
      simp only [map_mul, s, s', mul_neg, neg_mul, neg_neg, neg_inj]
  have := (matrix_linear_eq_lem_2540 _ _).1 (matrix_linear_le_lem_378 g _ τ _ 𝔥 N₀ v ((h4 g).1 _ _ _ _ _ _ _ mk mk')
    (.inl (polynomial_rings_dvd_lem_58 (matrix_linear_prop_of_matrix_lem_262 (polynomial_rings_eq_lem_5264 _ _) (polynomial_rings_dvd_lem_58 f (polynomial_rings_eq_lem_6244 f₀))) (hu' 4 (by norm_num)).1)) a p l convexMeasureDef_642 A
    ((γ₀⁻¹).1 * (γ.1 * A * (γ⁻¹).1) * γ₀.1) ((matrix_linear_eq_lem_2540 _ _).2 (by
      simp only [map_mul, mul_assoc]
      rw [← mul_assoc (matrix_linear_exists_lem_470 l γ₀.1), core_arithmetic_le_lem_4728, one_mul, core_arithmetic_le_lem_3670, mul_one])))
  simp only [matrix_linear_eq_lem_12602, core_arithmetic_eq_lem_4806, inv_inv]
  rw [PolynomialRingsNs244.matrix_eq_lem_1104, map_mul, map_mul, map_mul, map_mul, ← one_mul (matrix_linear_exists_lem_470 l γ.1), ← core_arithmetic_le_lem_4728, mul_assoc (matrix_linear_exists_lem_470 l γ₀.1),
    mul_assoc (matrix_linear_exists_lem_470 l γ₀.1), this]
  simp only [mul_assoc, core_arithmetic_le_lem_2850, mul_one]

end MatrixLinearNs2372.CoreArithmeticNs1376
