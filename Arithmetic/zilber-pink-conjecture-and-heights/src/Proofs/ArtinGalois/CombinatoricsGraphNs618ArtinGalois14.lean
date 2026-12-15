module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618LogExpGalois
public import Proofs.ArtinGalois.CombinatoricsGraphNs618LogCardExists
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGalois1586
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGalois706
public import Proofs.ArtinGalois.AnalyticZeroFreeFrobeniusConvexMeasureNs2038
public import Proofs.CoreArithmetic.FieldZmod370
public import Proofs.ConvexMeasure.QuantitativeMvpolyPolyEq
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGalois2674
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisLog
public import Proofs.ArtinGalois.CombinatoricsGraphNs618LogCardLePart4
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ExpExistsPrime
public import Proofs.ArtinGalois.CombinatoricsGraphNs618CoreArithmeticLePart3
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisLePart26
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart22
public import Proofs.ArtinGalois.CombinatoricsGraphNs618MonoPart3
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureLtPart6
public import Proofs.CoreArithmetic.FieldZmodEq1158

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped NumberField NNReal
namespace AnalyticZeroFree.Field.Quantitative
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem artinGaloisDef_14 (hH : IsExpGaloisExistsPred L) (hR : IsPrimeCardExistsPred2 L) : ∃ c : ℕ, ∀ (w : CombinatoricsGraphNs232 L) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422),
    w.ArtinGaloisNs1530 c sc g →
    ∀ (p₀ : CoreArithmeticNs226 L), ((p₀.1.P : ℕ) ∈ AnalyticZeroFree.primeAbsDef_8 L) → ((p₀.1.P : ℕ) : ℝ) ≤ sc.T →
    ∀ (R : ℕ) (τ₀ τ₁ : L ≃ₐ[ℚ] L), R ≤ sc.n + 1 →
    ∀ (C : Chain2 g sc.n R τ₀ τ₁ (((p₀.1.P : ℕ) : ℝ) * (1 - 1 / sc.T))),
    ∀ (N₀ u : ℕ), 1 ≤ N₀ → Nat.Coprime N₀ (p₀.1.P : ℕ) →
      sc.T ^ c * ((p₀.1.P : ℕ) : ℝ) ^ ((R : ℝ) / (Fintype.card w.D : ℝ)) ≤ (u : ℝ) →
      sc.Y ^ sc.n * (g.β * sc.T) ^ (c * (sc.n + 2)) ≤ ((N₀ * u : ℕ) : ℝ) →
      (Fintype.card w.D : ℝ) * Real.log ((N₀ * u : ℕ) : ℝ) ≤ sc.T →
    ∀ [NeZero (N₀ * u)] (J : w.PolynomialRingsNs1196 sc (N₀ * u) fun τ' => (C.S R τ').convex_measure_eq_lem_2594) (X : towerBound → convexMeasureDef_696 w.D (N₀ * u)),
      MatrixLinearNs1134 X →
      tensorLiouvilleDef_126 (w.mvpoly_poly_matrix_eq_lem_62 J X) (IsMvpolyPolyIdealEqZeroPred12 w.W fun o => zmodDef_370 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) N₀ (w.artinGaloisDef_1058 1 X o)) ≤ 1 / sc.T := by
  obtain ⟨coreArithmeticDef_2748, h_le_hyp_11758⟩ := AnalyticZeroFree.Field.CoreArithmeticNs3528.log_card_le_lem_184 hR
  obtain ⟨cS, hS⟩ := exp_exists_of_prime_lem_2 hH coreArithmeticDef_2748
  refine ⟨max cS 8, ?_⟩
  intro w sc g h_card_lt_hyp p₀ hp₀ h_le_hyp_7478 R τ₀ τ₁ h_le_hyp_3060 C N₀ u hN₀ hcop hu hM diff_on_diff_exists_lem_8 _ J X hX
  have h_le_hyp_13692 : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith
  have val_fld_2864 : (0 : ℝ) < sc.T := by linarith
  have he : sc.e ≤ (sc.T ^ 8)⁻¹ :=
    h_card_lt_hyp.1.1.1.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ val_fld_5822 (le_max_right _ _)))
  have hq₀ : (1 : ℝ) ≤ ((p₀.1.P : ℕ) : ℝ) := by exact_mod_cast p₀.1.P.2.one_lt.le
  have deriv_coeff_nat_deg_le_lem_6 : (1 : ℝ) ≤ ((p₀.1.P : ℕ) : ℝ) ^ ((R : ℝ) / (Fintype.card w.D : ℝ)) :=
    Real.one_le_rpow hq₀ (by positivity)
  have h_le_hyp_13306 : (100 : ℝ) ≤ (u : ℝ) := by
    have h_dvd_hyp_98 : sc.T ≤ sc.T ^ max cS 8 := le_self_pow₀ val_fld_5822 (by omega)
    nlinarith
  have h_le_hyp_13734 : (1 : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast hN₀
  have h_le_hyp_14484 : (3 : ℝ) ≤ ((N₀ * u : ℕ) : ℝ) := by push_cast; nlinarith
  have h_le_hyp_3986 : 1 ≤ Real.log ((N₀ * u : ℕ) : ℝ) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    exact (Real.exp_one_lt_d9.le.trans (by norm_num)).trans h_le_hyp_14484
  have h_le_hyp_12744 : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) = (Fintype.card w.D : ℝ) := by
    rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank ℚ L, ← NumberField.RingOfIntegers.rank L,
      Module.finrank_eq_card_basis (w.matrix_linear_eq_of_mvpoly_poly_lem 1)]
  have hd : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ≤ sc.T := by
    rw [h_le_hyp_12744]
    exact le_trans (le_mul_of_one_le_right (by positivity) h_le_hyp_3986) diff_on_diff_exists_lem_8
  have IsConvexMeasureExistsPred82 : Loc fun o => zmodDef_370 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) N₀ (w.artinGaloisDef_1058 1 X o) := by
    obtain ⟨I, hI⟩ := hX.1
    exact ⟨I, fun x y h => congrArg (fun t => zmodDef_370 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) N₀ (core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) t)) (hI h)⟩
  haveI : NeZero N₀ := ⟨by omega⟩
  have h_log_le_hyp_632 : (Fintype.card w.D : ℝ) * Real.log (N₀ : ℝ) ≤ sc.T := by
    refine le_trans (mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) ?_) (by positivity)) diff_on_diff_exists_lem_8
    have : (1 : ℝ) ≤ (u : ℝ) := by linarith
    push_cast; nlinarith
  have hcard : Real.log (Fintype.card (convexMeasureDef_696 w.D N₀)) ≤ sc.T := by
    rw [Fintype.card_fun, ZMod.card, Nat.cast_pow, Real.log_pow]
    exact h_log_le_hyp_632
  rcases Nat.eq_zero_or_pos R with h_step_hyp_14068 | h_lt_hyp_346
  · subst h_step_hyp_14068
    have hz : ∀ τ', (C.S 0 τ').convex_measure_eq_lem_2594 = 0 := by
      intro τ'
      funext m μ
      simp [WittSubspaceNs8.convex_measure_eq_lem_2594, C.core_arithmetic_eq_zero_lem_604]
    exact ArtinGaloisNs3054.artin_galois_le_of_log_card_lem_4 w J hz hX _ IsConvexMeasureExistsPred82 hcard he hd
  · have h_step_hyp_28676 : w.ArtinGaloisNs1530 cS sc g := CombinatoricsGraphNs232.ArtinGaloisNs1530.mono w (le_max_left _ _) h_card_lt_hyp
    have h_step_hyp_39884 : sc.T ^ cS * ((p₀.1.P : ℕ) : ℝ) ^ ((R : ℝ) / (Fintype.card w.D : ℝ)) ≤ (u : ℝ) :=
      le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ val_fld_5822 (le_max_left _ _)) (by positivity)) hu
    have h_le_hyp_2972 : 1 ≤ g.β := (one_le_pow₀ val_fld_5822).trans h_card_lt_hyp.2.1.2.2.1
    have h_mem_hyp_3552 : 1 ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le h_le_hyp_2972 val_fld_5822
    have h_mem_hyp_2608 : 0 ≤ sc.Y := by linarith [(AnalyticZeroFree.CoreArithmeticNs3364.log_le_lem_1206 sc).1]
    have val_fld_1746 : sc.Y ^ sc.n * (g.β * sc.T) ^ (cS * (sc.n + 2)) ≤ ((N₀ * u : ℕ) : ℝ) :=
      le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h_mem_hyp_3552
        (Nat.mul_le_mul_right _ (le_max_left _ _))) (pow_nonneg h_mem_hyp_2608 _)) hM
    obtain ⟨sc', G, h_step_hyp_55716, G₀, e₀, ε₀, κ, MatrixLinearNs1768, MatrixLinearNs1444, h_step_hyp_20162, hq, prop_fld_1538, h_dvd_hyp_248, hA, hT', hN1, hN2, hβ, matrix_linear_eq_zero_lem_1192, h_le_hyp_5262, hκ,
      h_le_hyp_7704, h_step_hyp_61610, hω, hn, hlo, hY, h_step_hyp_26376, hee, h_step_hyp_40434, h_mem_hyp_2746, prod_prop_lem, hnorm, h_step_hyp_33948, J', hJ'⟩ :=
      hS w sc g h_step_hyp_28676 p₀ hp₀ h_le_hyp_7478 R τ₀ τ₁ h_le_hyp_3060 h_lt_hyp_346 C N₀ u hN₀ hcop h_step_hyp_39884 val_fld_1746 diff_on_diff_exists_lem_8
    have val_fld_2606 : ((p₀.1.P : ℕ) : ℝ) * (1 - 1 / sc.T) ≤ ((G.q₀ : ℕ) : ℝ) * (1 - 1 / sc'.T) := by
      rw [hq]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have : 1 / sc'.T ≤ 1 / sc.T := one_div_le_one_div_of_le val_fld_2864 h_step_hyp_26376
      linarith
    let C' : Chain2 g sc'.n G.n τ₀ τ₁ (((G.q₀ : ℕ) : ℝ) * (1 - 1 / sc'.T)) :=
      { S := C.S
        l := C.l
        Lw := C.Lw
        det_deriv_iff_lem := C.det_deriv_iff_lem
        val_le_lem_24 := by rw [hn]; exact C.val_le_lem_24
        core_arithmetic_eq_zero_lem_604 := C.core_arithmetic_eq_zero_lem_604
        contNormDef := by rw [h_step_hyp_55716]; exact fun r hr => (C.contNormDef r hr).trans val_fld_2606
        core_arithmetic_eq_lem_6556 := by rw [h_step_hyp_55716]; exact C.core_arithmetic_eq_lem_6556
        prop_fld_2104 := by rw [h_step_hyp_55716]; exact C.prop_fld_2104 }
    have h_coprime_hyp_24 : Nat.Coprime N₀ (G.q₀ : ℕ) := by rw [hq]; exact hcop
    have h_lt_hyp_1856 : (0 : ℝ) < (G.M 0 : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    have h_lt_hyp_2154 : (0 : ℝ) < ((N₀ * u : ℕ) : ℝ) := by linarith
    have h_log_eq_hyp : (Fintype.card w.D : ℝ) * Real.log (G.M 0 : ℝ) ≤ sc.T :=
      le_trans (mul_le_mul_of_nonneg_left (Real.log_le_log h_lt_hyp_1856 (by exact_mod_cast prop_fld_1538)) (by positivity)) diff_on_diff_exists_lem_8
    have h_eq_hyp_6070 := G.core_arithmetic_le_lem_558 (Nat.zero_le G.n)
    have h_step_hyp_61424 : MatrixLinearNs1134 fun o => zmodDef_370 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (G.M 0) (G.matrix_linear_mem_of_mvpoly_poly_lem_134 0 o) := G.core_arithmetic_le_lem_5482 (Nat.zero_le G.n)
    have h_diff_hyp : Loc fun o => zmodDef_370 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) N₀ (G.matrix_linear_mem_of_mvpoly_poly_lem_134 0 o) := by
      obtain ⟨I, hI⟩ := h_step_hyp_61424.1
      refine ⟨I, fun x y h => ?_⟩
      have e := congrArg (core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem 1)) (hI h)
      have hx := congrFun h_eq_hyp_6070 x
      have hy := congrFun h_eq_hyp_6070 y
      beta_reduce at hx hy e
      rw [hx, hy] at e
      show zmodDef_370 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) N₀ (G.matrix_linear_mem_of_mvpoly_poly_lem_134 0 x) = zmodDef_370 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) N₀ (G.matrix_linear_mem_of_mvpoly_poly_lem_134 0 y)
      rw [e]
    have h_step_hyp_60546 : H (fun o => zmodDef_370 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) N₀ (G.matrix_linear_mem_of_mvpoly_poly_lem_134 0 o)) ≤ sc.T := (AnalyticZeroFree.log_card_sum_le_lem_20 h_diff_hyp).trans hcard
    have h_lt_hyp_1972 : ∀ k, 0 < k → k < G.n → ∀ τ' : L ≃ₐ[ℚ] L,
        -κ ≤ tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 w.W fun o => zmodDef_370 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) N₀ (G.matrix_linear_mem_of_mvpoly_poly_lem_134 0 o))
          ((MatrixLinearNs1444 (G.n - k) k τ').Y fun o => zmodDef_370 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (G.M k) (G.matrix_linear_mem_of_mvpoly_poly_lem_134 k o)) :=
      fun k _ hk τ' => h_step_hyp_33948 _ _ h_diff_hyp h_step_hyp_60546 _ _ _ _ (G.core_arithmetic_le_lem_5482 hk.le)
    have h_le_hyp_8720 := h_le_hyp_11758 w sc sc' g p₀ τ₀ τ₁ G C' G₀ e₀ ε₀ h_step_hyp_20162 hT' hN1 hN2 hβ matrix_linear_eq_zero_lem_1192 (h_step_hyp_55716 ▸ h_lt_hyp_346) h_log_eq_hyp MatrixLinearNs1768 MatrixLinearNs1444 hnorm
      N₀ h_coprime_hyp_24 h_log_le_hyp_632 hA κ h_le_hyp_5262 hκ h_lt_hyp_1972
    have h_le_hyp_11832 : 0 ≤ sc'.τ := sc'.core_arithmetic_lt_lem_244.le
    have h_mem_hyp_784 : 10 * (Fintype.card w.D : ℝ) * sc'.Y ^ sc'.n ≤ sc'.τ * ((N₀ * u : ℕ) : ℝ) :=
      prod_prop_lem.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast prop_fld_1538) h_le_hyp_11832)
    choose J₁ hJ₁ using fun τ' => CombinatoricsGraphNs232.ConvexMeasureNs1206.mvpolyPolyDegDef w (J τ') hω hn hlo hY h_step_hyp_26376 hee h_step_hyp_40434 h_mem_hyp_2746 h_mem_hyp_784
    obtain ⟨X', hX', hpr⟩ := card_ne_lem_2 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) prop_fld_1538 X hX
    have hρ : card_abs_prod_le_lem (fun o => w.artinGaloisDef_1058 1 X o ≠ w.artinGaloisDef_1058 1 X' o) ≤ sc'.τ / 4 :=
      hpr.trans ((div_le_iff₀ h_lt_hyp_2154).2 h_dvd_hyp_248)
    have hc : w.artinGaloisDef_1328 ≤ sc'.T := by
      have h_step_hyp_48100 := h_card_lt_hyp.2.2.2
      rcases le_or_gt w.artinGaloisDef_1328 1 with h | h
      · linarith
      · have : w.artinGaloisDef_1328 ≤ w.artinGaloisDef_1328 ^ 10 := le_self_pow₀ h.le (by norm_num)
        linarith
    have matrix_linear_mem_lem_1702 := artin_galois_prop_of_log_card_lem_20 w J₁ J' hc prop_fld_1538 hX hX' hρ le_rfl (fun t => zmodDef_370 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) N₀ t)
      (hcard.trans h_step_hyp_26376)
    have matrix_linear_mem_of_ideal_lem_42 := ArtinGaloisNs848.artin_galois_eq_lem_3086 w J' hX' h_step_hyp_61424 (fun x => zmodDef_370 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) N₀ (core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) x))
    have hF0 : IsMvpolyPolyIdealEqZeroPred12 w.W ((fun x => zmodDef_370 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) N₀ (core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) x)) ∘ fun o => zmodDef_370 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (G.M 0) (G.matrix_linear_mem_of_mvpoly_poly_lem_134 0 o)) =
        IsMvpolyPolyIdealEqZeroPred12 w.W fun o => zmodDef_370 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) N₀ (G.matrix_linear_mem_of_mvpoly_poly_lem_134 0 o) := by
      congr 1
      funext o
      have hx := congrFun h_eq_hyp_6070 o
      beta_reduce at hx
      show zmodDef_370 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) N₀ (core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (zmodDef_370 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (G.M 0) (G.matrix_linear_mem_of_mvpoly_poly_lem_134 0 o))) = _
      rw [hx]
    have h_card_le_hyp_190 : w.mvpoly_poly_matrix_eq_lem_62 J' (fun o => zmodDef_370 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (G.M 0) (G.matrix_linear_mem_of_mvpoly_poly_lem_134 0 o)) =
        core_arithmetic_prop_lem_1546 Finset.univ fun τ' => (MatrixLinearNs1444 G.n 0 τ').Y fun o => zmodDef_370 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (G.M 0) (G.matrix_linear_mem_of_mvpoly_poly_lem_134 0 o) := by
      unfold CombinatoricsGraphNs232.mvpoly_poly_matrix_eq_lem_62
      simp only [hJ']
    have hm1 : w.mvpoly_poly_matrix_eq_lem_62 J₁ X = w.mvpoly_poly_matrix_eq_lem_62 J X := by
      unfold CombinatoricsGraphNs232.mvpoly_poly_matrix_eq_lem_62
      simp only [hJ₁]
    have h1 : tensorLiouvilleDef_126 (w.mvpoly_poly_matrix_eq_lem_62 J' X') (IsMvpolyPolyIdealEqZeroPred12 w.W ((fun t => zmodDef_370 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) N₀ t) ∘ w.artinGaloisDef_1058 1 X')) ≤ 1 / (2 * sc.T) := by
      have e1 : tensorLiouvilleDef_126 (w.mvpoly_poly_matrix_eq_lem_62 J' X') (IsMvpolyPolyIdealEqZeroPred12 w.W ((fun t => zmodDef_370 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) N₀ t) ∘ w.artinGaloisDef_1058 1 X')) =
          tensorLiouvilleDef_126 (w.mvpoly_poly_matrix_eq_lem_62 J' X') (IsMvpolyPolyIdealEqZeroPred12 w.W ((fun x => zmodDef_370 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) N₀ (core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) x)) ∘ X')) := rfl
      rw [e1, matrix_linear_mem_of_ideal_lem_42, hF0, h_card_le_hyp_190, convex_measure_eq_lem_500]
      exact h_le_hyp_8720
    have core_arithmetic_eq_lem_3242 : (1 : ℝ) ≤ (Fintype.card w.D : ℝ) := by
      rw [← h_le_hyp_12744]
      exact_mod_cast Fintype.card_pos (α := L ≃ₐ[ℚ] L)
    have h2 : 40 * (Fintype.card w.D : ℝ) * sc'.e * √sc'.T ≤ 1 / (4 * sc.T) := by
      have hx : 0 ≤ sc'.e * √sc'.T := mul_nonneg sc'.polynomial_rings_lt_lem_40.le (Real.sqrt_nonneg _)
      have h_eq_hyp_5498 : 40 * (Fintype.card w.D : ℝ) ≤ 100 * (Fintype.card w.D : ℝ) ^ 2 := by nlinarith only [core_arithmetic_eq_lem_3242]
      calc 40 * (Fintype.card w.D : ℝ) * sc'.e * √sc'.T = (40 * (Fintype.card w.D : ℝ)) * (sc'.e * √sc'.T) := by
            ring
        _ ≤ (100 * (Fintype.card w.D : ℝ) ^ 2) * (sc'.e * √sc'.T) := mul_le_mul_of_nonneg_right h_eq_hyp_5498 hx
        _ = 100 * (Fintype.card w.D : ℝ) ^ 2 * sc'.e * √sc'.T := by ring
        _ ≤ 1 / (4 * sc.T) := h_le_hyp_7704
    have h_ideal_eq_hyp_18 : 100 * sc.e * sc.T ≤ 1 := by
      have h_dvd_hyp_98 : sc.e * sc.T ^ 8 ≤ 1 := by
        have := mul_le_mul_of_nonneg_right he (by positivity : (0 : ℝ) ≤ sc.T ^ 8)
        rwa [inv_mul_cancel₀ (by positivity)] at this
      have h7 : (100 : ℝ) ≤ sc.T ^ 7 := h_le_hyp_13692.trans (le_self_pow₀ val_fld_5822 (by norm_num))
      have := mul_le_mul_of_nonneg_left h7 (mul_nonneg sc.polynomial_rings_lt_lem_40.le val_fld_2864.le)
      linarith only [h_dvd_hyp_98, this]
    have h_le_hyp_5808 : 100 * sc'.e * sc'.T ≤ 1 := by
      have h_le_hyp_14216 : (100 : ℝ) ≤ sc'.T := sc'.artin_galois_le_lem_1846
      have h2' : sc'.e * sc'.T ^ 2 ≤ 1 := by
        have := mul_le_mul_of_nonneg_right matrix_linear_eq_zero_lem_1192 (by positivity : (0 : ℝ) ≤ sc'.T ^ 2)
        rwa [inv_mul_cancel₀ (by positivity)] at this
      have := mul_le_mul_of_nonneg_left h_le_hyp_14216 (mul_nonneg sc'.polynomial_rings_lt_lem_40.le (by linarith : (0 : ℝ) ≤ sc'.T))
      linarith only [h2', this]
    have hn1 := ArtinGaloisNs848.card_le_lem_200 w J hX
    have hn2 := ArtinGaloisNs848.card_le_lem_584 w J J' hX hX' hn h_ideal_eq_hyp_18 h_le_hyp_5808
    have hsq : √sc.T ≤ sc.T :=
      (Real.sqrt_le_sqrt (by nlinarith only [val_fld_5822] : sc.T ≤ sc.T ^ 2)).trans_eq (Real.sqrt_sq val_fld_2864.le)
    have h_step_hyp_20410 : norm_integral_eq_of_measurable_lem (w.mvpoly_poly_matrix_eq_lem_62 J₁ X) + norm_integral_eq_of_measurable_lem (w.mvpoly_poly_matrix_eq_lem_62 J' X') ≤ 5 * sc.T ^ 2 := by
      rw [hm1]
      have a1 : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * (2 * √sc.T) ≤ sc.T * (2 * sc.T) :=
        mul_le_mul hd (by linarith) (by positivity) val_fld_2864.le
      have a2 : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * (3 * √sc.T) ≤ sc.T * (3 * sc.T) :=
        mul_le_mul hd (by linarith) (by positivity) val_fld_2864.le
      linarith only [hn1, hn2, a1, a2]
    have hf : AnalyticZeroFree.coreArithmeticDef_620 (sc'.τ / 4) sc'.T ≤ 2 * (sc.T ^ 10)⁻¹ := by
      rw [hT']
      exact ArtinGaloisNs848.artin_galois_le_lem_1670 h_le_hyp_13692 (by positivity) (by linarith)
    have h3 : 2 * AnalyticZeroFree.coreArithmeticDef_620 (sc'.τ / 4) sc'.T * (norm_integral_eq_of_measurable_lem (w.mvpoly_poly_matrix_eq_lem_62 J₁ X) + norm_integral_eq_of_measurable_lem (w.mvpoly_poly_matrix_eq_lem_62 J' X')) ≤ 1 / (4 * sc.T) := by
      have core_arithmetic_eq_zero_lem_46 : 0 ≤ AnalyticZeroFree.coreArithmeticDef_620 (sc'.τ / 4) sc'.T := Real.sqrt_nonneg _
      have hs0 : 0 ≤ norm_integral_eq_of_measurable_lem (w.mvpoly_poly_matrix_eq_lem_62 J₁ X) + norm_integral_eq_of_measurable_lem (w.mvpoly_poly_matrix_eq_lem_62 J' X') := add_nonneg (convex_measure_eq_zero_lem_728 _) (convex_measure_eq_zero_lem_728 _)
      have mvpoly_poly_eq_lem_1986 : 2 * AnalyticZeroFree.coreArithmeticDef_620 (sc'.τ / 4) sc'.T * (norm_integral_eq_of_measurable_lem (w.mvpoly_poly_matrix_eq_lem_62 J₁ X) + norm_integral_eq_of_measurable_lem (w.mvpoly_poly_matrix_eq_lem_62 J' X')) ≤
          2 * (2 * (sc.T ^ 10)⁻¹) * (5 * sc.T ^ 2) :=
        mul_le_mul (by linarith) h_step_hyp_20410 hs0 (by positivity)
      have h7 : (80 : ℝ) ≤ sc.T ^ 7 := by linarith [le_self_pow₀ val_fld_5822 (by norm_num : 7 ≠ 0)]
      have polynomial_rings_eq_lem_4406 : 2 * (2 * (sc.T ^ 10)⁻¹) * (5 * sc.T ^ 2) ≤ 1 / (4 * sc.T) := by
        rw [show 2 * (2 * (sc.T ^ 10)⁻¹) * (5 * sc.T ^ 2) = 20 * sc.T ^ 2 / sc.T ^ 10 by ring,
          div_le_div_iff₀ (by positivity) (by positivity)]
        have := mul_le_mul_of_nonneg_left h7 (pow_pos val_fld_2864 3).le
        linarith only [this]
      exact mvpoly_poly_eq_lem_1986.trans polynomial_rings_eq_lem_4406
    have hsum : 1 / (2 * sc.T) + 1 / (4 * sc.T) + 1 / (4 * sc.T) = 1 / sc.T := by field_simp; ring
    rw [← hm1]
    have h_step_hyp_2966 : tensorLiouvilleDef_126 (w.mvpoly_poly_matrix_eq_lem_62 J₁ X) (IsMvpolyPolyIdealEqZeroPred12 w.W fun o => zmodDef_370 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) N₀ (w.artinGaloisDef_1058 1 X o)) ≤
        tensorLiouvilleDef_126 (w.mvpoly_poly_matrix_eq_lem_62 J' X') (IsMvpolyPolyIdealEqZeroPred12 w.W ((fun t => zmodDef_370 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) N₀ t) ∘ w.artinGaloisDef_1058 1 X')) +
          40 * (Fintype.card w.D : ℝ) * sc'.e * √sc'.T +
          2 * AnalyticZeroFree.coreArithmeticDef_620 (sc'.τ / 4) sc'.T * (norm_integral_eq_of_measurable_lem (w.mvpoly_poly_matrix_eq_lem_62 J₁ X) + norm_integral_eq_of_measurable_lem (w.mvpoly_poly_matrix_eq_lem_62 J' X')) := matrix_linear_mem_lem_1702
    linarith

end AnalyticZeroFree.Field.Quantitative
