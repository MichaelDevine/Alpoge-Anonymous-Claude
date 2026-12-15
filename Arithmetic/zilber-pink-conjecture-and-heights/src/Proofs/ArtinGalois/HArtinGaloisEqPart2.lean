import Proofs.ArtinGalois.HArtinGaloisEq
import Proofs.ArtinGalois.CoreArithmeticNs3752MvpolyPolyCard
import Proofs.ArtinGalois.ArtinGaloisNs872PolynomialRingsLe
import Proofs.ArtinGalois.TAbsLe2204
import Proofs.MatrixLinear.MatrixLinearNs1846MatrixLinearNs2566
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PureShimuraBounds.CoreArithmeticNs3752.Sc]
set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs3740.T.H
open Matrix Complex MatrixLinearNs2372 MatrixLinearNs2372.MatrixLinearNs1854 MatrixLinearNs2372.MatrixLinearNs1854.T IntermediateField
theorem artin_galois_eq_lem_1616 (base : PureShimuraBounds.CoreArithmeticNs3752.IsConvexMeasureEqPred2) (matrix_linear_exists_lem_470 : PureShimuraBounds.CoreArithmeticNs3752.IsArtinGaloisExistsPred504) (g1 : IsArtinGaloisExistsPred268) (ht : PureShimuraBounds.CoreArithmeticNs3752.ComplexAnalyticNs108) : MatrixLinearNs1846.MatrixLinearNs1662 := fun g => by
  obtain ⟨c, hc, matrix_linear_exists_lem_470⟩ := matrix_linear_exists_lem_470 g
  obtain ⟨M₀, m0, bs⟩ := base g c hc
  obtain ⟨M₁, m1, ht⟩ := ht g
  obtain ⟨M₂, log_sum_prod_exists_lem, g1⟩ := g1 g
  obtain ⟨C, en⟩ := abs_le_lem_2204 g hc
  obtain ⟨κ, cs⟩ := submodule_exists_lem_66 base g hc
  refine ⟨M₀ * M₁, by positivity, fun M hM hd => ?_⟩
  obtain ⟨-, 𝒯, b⟩ := bs M hM (dvd_of_mul_right_dvd hd)
  obtain ⟨c₁, ht⟩ := ht M hM (dvd_of_mul_left_dvd hd)
  obtain ⟨C', matrix_linear_lt_lem_352⟩ := PureShimuraBounds.CoreArithmeticNs3752.ArtinGaloisNs872.matrix_linear_lt_lem_352 abelian_heights_eq_lem_1568 (abs_lt_lem_182 matrix_linear_eq_lem_7998 base (convexMeasureDef_34 matrix_linear_eq_lem_7998)) (MatrixLinearNs790.linear_recurrence_eq_lem_6 MatrixLinearNs790.polynomial_rings_eq_lem_3572) g M c 𝒯 b hM
  have core_arithmetic_eq_of_matrix_lem_184 : IsIntegral ℚ _ := ((artin_galois_eq_lem_1596 hM).isIntegral (by positivity)).tower_top
  have ideal_norm_ideal_iff_lem := PureShimuraBounds.CoreArithmeticNs3752.ArtinGaloisNs1958.polynomial_rings_prop_lem_664 (PureShimuraBounds.CoreArithmeticNs3752.ArtinGaloisNs872.combinatorics_graph_eq_lem_26 (artin_galois_eq_lem_1596 hM) (by positivity))
  have := adjoin.finiteDimensional core_arithmetic_eq_of_matrix_lem_184
  refine ⟨(Module.finrank ℚ ℚ⟮ex (1 / (8 * M ^ 2))⟯ * C' * 3 + ((2 * C + 1 + 1) * (g + g) ^ 4 + κ) + 2) * c₁ +
    (Module.finrank ℚ ℚ⟮ex (1 / (8 * M ^ 2))⟯ * C' * 3 + ((2 * C + 1 + 1) * (g + g) ^ 4 + κ)),
    fun τ hτ N U hU hs => ?_⟩
  obtain ⟨f, f1, f2, -⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ ((fun A : AbelianHeightsNs14 g ℤ => A.map (Int.cast : ℤ → ℝ)) '' U)
  choose V v1 v2 using f1
  have hm := (Submodule.span ℝ ((fun A : AbelianHeightsNs14 g ℤ => A.map (Int.cast : ℤ → ℝ)) '' U)).finrank_le
  rw [← f2, ← funext v2] at hs
  clear v2 f2 f
  generalize Module.finrank ℝ (Submodule.span ℝ ((fun A : AbelianHeightsNs14 g ℤ => A.map (Int.cast : ℤ → ℝ)) '' U)) = m at hm V v1 hs
  have p : MatrixLinearNs1132 N τ V := ⟨hτ, fun k => ⟨show _ = _ from core_arithmetic_eq_lem_9436 (V k) ▸ (hU _ (v1 k)).2.1, (hU _ (v1 k)).2.2⟩, fun A hA =>
    (Commute.span_left (by
      rintro _ ⟨k, rfl⟩
      rw [core_arithmetic_eq_lem_9436]
      exact (matrix_eq_lem_2440 _ _).symm.trans ((congrArg matrixMatrixDef_80 (hA k).symm).trans (matrix_eq_lem_2440 _ _))) _ hs).eq⟩
  have polynomialRingsDef_562 : ∀ k l, V k * V l = V l * V k := fun k l => (hU _ (v1 k)).1 _ (v1 l)
  obtain ⟨S, s1, s2⟩ := T.count_2 (ι := Fin m × artinGaloisDef_1040 g × artinGaloisDef_1040 g) (C * (N + 1))
    (fun d (σ : ArtinGaloisNs1088 g) => MatrixLinearNs1132 N σ fun k => Matrix.of fun i j => d (k, i, j)) fun d p q hp hq => hq.cont_eq_zero_lem hp
  obtain ⟨k₁, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := matrix_linear_lt_lem_352 τ _ S this (mem_adjoin_simple_self _ _) fun σ _ => by
    obtain ⟨τ', u, mk, -⟩ := g1 M₂ log_sum_prod_exists_lem dvd_rfl σ τ hτ
    obtain ⟨γ, r⟩ := matrix_linear_exists_lem_470 τ' mk.tgt
    obtain ⟨u', -, core_arithmetic_iff_lem_206⟩ := (CoreArithmeticNs4000.core_arithmetic_eq_lem_11216 matrix_linear_eq_lem_7998 g σ τ τ' u mk).1
    obtain ⟨V', p'⟩ := p.mvpoly_poly_eq_lem_4 mk.tgt core_arithmetic_iff_lem_206 (fun n hn => (mk.mul n hn).imp fun _ h => h.2) fun φ => T.core_arithmetic_eq_of_matrix_zmod_lem (CoreArithmeticNs4000.core_arithmetic_eq_lem_11216 matrix_linear_eq_lem_7998) mk
    obtain ⟨V'', p''⟩ := p'.mvpoly_poly_eq_lem_4 r.1 (fun n _ => (artin_galois_prop_lem_84 γ n).1) (fun n _ => ⟨1, (artin_galois_prop_lem_84 γ n).2.1⟩) fun φ h =>
      ⟨_, val_lt_lem_128 γ mk.tgt h, fun n _ => (artin_galois_prop_lem_84 γ n).2.2 φ⟩
    exact ⟨τ', u, γ, mk, s2 (fun q => V'' q.1 q.2.1 q.2.2) _ (fun q => en _ _ N r (p''.en _).1 (p''.en _).2 _ _) p''⟩
  obtain ⟨γ, r⟩ := matrix_linear_exists_lem_470 τ hτ
  obtain ⟨N', n1, polynomial_rings_not_lem_24⟩ := cs _ m (fun k => γ.1 * V k * γ⁻¹.1) N r (fun k => ⟨val_lt_lem_128 γ hτ (p.en k).1, le_of_eq_of_le (by
      rw [matrix_linear_eq_lem_9482, matrix_linear_eq_lem_9482, zmod_eq_lem_1162 fun n _ => zmod_eq_lem_180 (artin_galois_prop_lem_84 γ n).2.1 (artin_galois_prop_lem_84 γ n).1 ((artin_galois_prop_lem_84 γ n).2.2 _) ((artin_galois_prop_lem_84 γ n).2.2 _)]) (p.en k).2⟩)
    (fun k l => by
      linear_combination (norm := noncomm_ring) γ.1 * (V k * T.core_arithmetic_eq_lem_44 γ * V l - V l * T.core_arithmetic_eq_lem_44 γ * V k + polynomialRingsDef_562 k l) * γ⁻¹.1) (by
      rw [T.matrix_linear_eq_lem_13876 abelian_heights_eq_lem_1568 γ hτ]
      refine Submodule.mem_comap (f := LinearMap.mulRight ℝ (matrixMatrixDef_80 γ⁻¹.1) ∘ₗ LinearMap.mulLeft ℝ (matrixMatrixDef_80 γ.1)).1
        (Submodule.span_le.2 ?_ hs)
      rintro _ ⟨k, rfl⟩
      exact Submodule.subset_span ⟨k, (matrix_eq_lem_2440 _ _).trans (congrArg (· * _) (matrix_eq_lem_2440 _ _))⟩)
  replace n1 := (artin_galois_eq_lem_10278 abelian_heights_eq_lem_1568 det_eq_lem_296 g γ⁻¹ _).1 _ n1
  obtain ⟨l1, sqrtNormIntegralDef, core_arithmetic_le_lem_1308, core_arithmetic_le_lem_2090⟩ := abelian_heights_eq_lem_1568 g
  rw [l1, l1, ← ((core_arithmetic_le_lem_2090 _ (sqrtNormIntegralDef γ).1).2 τ hτ).2.2 _ (sqrtNormIntegralDef γ⁻¹).1, ← T.matrix_eq_lem_772, T.core_arithmetic_eq_lem_44, matrix_eq_lem_1702, (core_arithmetic_le_lem_1308 τ).1] at n1
  obtain ⟨-, s, s0, hs⟩ | ⟨𝔫, X, x0, x1, core_arithmetic_le_lem_5742, -⟩ := ht τ k₁ N' linear_recurrence_eq_lem_486 n1
  · refine ⟨Function.ne_iff.2 (combinatorics_graph_exists_lem_356 b hτ), s, s0, fun i => ?_⟩
    have MatrixLinearNs996 : (0 : ℝ) ≤ N := N.cast_nonneg
    have core_arithmetic_le_lem_5742 : (2 : ℝ) ≤ N + 2 := by linarith
    have matrixLinearDef_900 : 0 ≤ Real.log (3 * N') := by exact_mod_cast Real.log_natCast_nonneg (3 * N')
    have y2 : Real.log (3 * N') ≤ 3 * (N + 2) ^ κ := (Real.log_le_self (by positivity)).trans (by linarith)
    have x1 := one_le_two.trans core_arithmetic_le_lem_5742
    suffices h : (Module.finrank ℚ k₁ : ℝ) * (3 * (N + 2) ^ κ) ≤ (N + 2) ^ (Module.finrank ℚ ℚ⟮ex (1 / (8 * M ^ 2))⟯ * C' * 3 + ((2 * C + 1 + 1) * (g + g) ^ 4 + κ)) from
      MatrixLinearNs1846.P.deg_ne_lem (i := linear_recurrence_eq_lem_486.2.1) (W.MatrixLinearNs852.mono (hs i).2 ((T.up core_arithmetic_le_lem_5742 (by positivity) ((mul_le_mul_of_nonneg_left y2 (Nat.cast_nonneg _)).trans h) _).trans
        (pow_le_pow_right₀ x1 le_self_add))) (hs i).1 (((le_mul_of_one_le_right (Nat.cast_nonneg _) (by
          linarith [one_le_pow₀ (n := κ) x1])).trans h).trans ((pow_le_pow_right₀ x1 le_add_self).trans
            ((MatrixLinearNs1846.core_arithmetic_eq_zero_lem_780 _).trans (sub_le_self _ zero_le_one))))
    refine le_trans ?_ (witt_subspace_eq_of_mvpoly_poly_lem _ _ core_arithmetic_le_lem_5742)
    have core_arithmetic_le_lem_1694 : (S.card : ℝ) ≤ (N + 2) ^ ((2 * C + 1 + 1) * (g + g) ^ 4) := by
      have : S.card ≤ ((2 * C + 1) * (N + 2) ^ 1) ^ (g + g) ^ 4 := s1.trans ((Nat.pow_le_pow_left (by nlinarith) _).trans
        (Nat.pow_le_pow_right (by positivity) (by
          simp only [Module.finrank_matrix, Module.finrank_self, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin] at hm ⊢
          nlinarith [Nat.mul_le_mul_right ((g + g) * (g + g)) hm])))
      rw [pow_mul]
      exact le_trans (by exact_mod_cast this) (pow_le_pow_left₀ (by positivity) (witt_subspace_eq_of_mvpoly_poly_lem (2 * C + 1) 1 core_arithmetic_le_lem_5742) _)
    refine (mul_le_mul (Nat.cast_le.2 linear_recurrence_eq_lem_500) le_rfl (by positivity) (by positivity)).trans ?_
    rw [pow_add]
    push_cast
    refine le_of_le_of_eq (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left core_arithmetic_le_lem_1694 C'.cast_nonneg)
      (Nat.cast_nonneg _)) (by positivity)) (by ring)
  · obtain ⟨𝔞, -, a2, a3⟩ := abel polynomialRingsDef_562 hs
    have le := core_arithmetic_le_lem_5742.trans (((abs_mem_lem_390 g).2.2.2.2 τ hτ).2 𝔞 a2)
    refine absurd (eq_bot_iff.2 fun A hA => Submodule.span_le (p := ⊥).2 ?_ (x1 hA)) x0
    rintro _ ⟨x, hx, y, hy, rfl⟩
    exact a3 x (le hx) y (le hy)
end PureShimura.CoreArithmeticNs3740.T.H
