import Proofs.CoreArithmetic.AllDegreesFormCombinatoricsGraphLe
import Proofs.CoreArithmetic.AllDegreesFormCoreArithmeticEqPart23
import Proofs.PolynomialRings.AllDegreesFormExpCoeffLe
import Proofs.MatrixLinear.DDerivativeMvpolyPolyDeriv
import Proofs.PolynomialRings.DMvpolyPolyEq

namespace Arithmetic2.AllDegreesForm
open NumberField Polynomial PlacedTensorLiouville Arithmetic2.D WittSubspaceNs70
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6)

private theorem matrix_linear_prop_of_mvpoly_poly_lem_264 {R S : Type} [CommRing R] [CommRing S] {f : R →+* S}
    (hf : Function.Injective f) {φ : MvPolynomial (Fin 2) R} {n : ℕ} (h : (MvPolynomial.map f φ).IsHomogeneous n) :
    φ.IsHomogeneous n := fun d hd => h (by rwa [MvPolynomial.coeff_map, ne_eq, map_eq_zero_iff f hf])

private theorem mvpoly_poly_eq_of_witt_lem_2 {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
    (σ : 𝓞 F →+* WittVector p (AlgClosureLoc6 p)) (G : (MvPolynomial (Fin 2) (𝓞 F))[X]) :
    wittMvpolyDef_10 σ G = G.map (MvPolynomial.map (wittPrimeDef_28.comp σ)) := by
  rw [wittMvpolyDef_10, Polynomial.map_map]
  congr 1
  ext <;> simp

private theorem poly_deriv_le_of_mvpoly_lem_6 {R : Type} [CommRing R] {a N : ℕ} {G : (MvPolynomial (Fin 2) R)[X]}
    (hG : PolynomialRingsBoxNs2 a N G) (i : ℕ) : ((derivative G).coeff i).totalDegree ≤ a * N := by
  rw [Polynomial.coeff_derivative]
  have hc : ((i : MvPolynomial (Fin 2) R) + 1) = MvPolynomial.C ((i : R) + 1) := by simp
  rw [hc]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, add_zero]
  exact hG.coeff_nat_deg_le_of_mvpoly_poly_lem_2 (i + 1)

private theorem matrix_linear_le_of_log_lem_8 {a N e D : ℕ} (he : N * (a * N - 1) = e) (hD : N * (a * (N - 1)) = D) {Λ Q L l x₁ x₂ : ℝ}
    (hΛ : 0 ≤ Λ) (hQ : Q = (((N + 1) * (N + 2) * (a * N + 1) ^ 2 : ℕ) : ℝ))
    (hL : L = 2 * Λ + ((a * N + N + a + 4 : ℕ) : ℝ)) (hl : l = N * (N + 2) * (Q + L))
    (h_le_hyp_12758 : x₁ ≤ (((e + D : ℕ) : ℝ) + ((e + D : ℕ) : ℝ)) * (l + Real.log (((e + D : ℕ) : ℝ) + ((e + D : ℕ) : ℝ) + 1)))
    (h_le_hyp_11418 : x₂ ≤ (((1 : ℕ) : ℝ) + ((1 : ℕ) : ℝ)) * (l + Real.log (((1 : ℕ) : ℝ) + ((1 : ℕ) : ℝ) + 1))) :
    x₁ + x₂ ≤ (coreArithmeticDef_444 a N : ℝ) * (1 + Λ) := by
  have h_le_hyp_4022 : 0 ≤ L := by rw [hL]; positivity
  have h_ne_zero_hyp_608 : 0 ≤ l := by rw [hl, hQ]; positivity
  set X : ℕ := a + N + 2 with hX
  set Y : ℝ := (X : ℝ) with hY
  set W : ℝ := 1 + Λ with hW
  have val_fld_3716 : 1 ≤ W := by linarith
  have h_mem_hyp_2592 : (2 : ℝ) ≤ Y := by rw [hY]; exact_mod_cast (show 2 ≤ X by omega)
  have h_le_hyp_11368 : (1 : ℝ) ≤ Y := by linarith
  have hN1 : N + 1 ≤ X := by omega
  have hN2 : N + 2 ≤ X := by omega
  have haN : a * N + 1 ≤ X ^ 2 := by nlinarith
  have h_le_hyp_3318 : (N + 1) * (N + 2) * (a * N + 1) ^ 2 ≤ X ^ 6 := by
    calc (N + 1) * (N + 2) * (a * N + 1) ^ 2 ≤ X * X * (X ^ 2) ^ 2 :=
          Nat.mul_le_mul (Nat.mul_le_mul hN1 hN2) (Nat.pow_le_pow_left haN 2)
      _ = X ^ 6 := by ring
  have hNX : N * (N + 2) ≤ X ^ 2 := by
    rw [sq]
    exact Nat.mul_le_mul (by omega) hN2
  have h_subset_hyp_160 : a * N + N + a + 4 ≤ X ^ 2 := by nlinarith
  have h_le_hyp_5946 : e + D ≤ 2 * X ^ 3 := by
    rw [← he, ← hD]
    calc N * (a * N - 1) + N * (a * (N - 1)) ≤ X * (X * X) + X * (X * X) :=
          add_le_add (Nat.mul_le_mul (by omega) ((Nat.sub_le _ _).trans (Nat.mul_le_mul (by omega) (by omega))))
            (Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (by omega)))
      _ = 2 * X ^ 3 := by ring
  have h_step_hyp_59902 : Q ≤ Y ^ 6 := by rw [hQ, hY]; exact_mod_cast h_le_hyp_3318
  have h_ideal_eq_hyp_24 : (N : ℝ) * (N + 2) ≤ Y ^ 2 := by rw [hY]; exact_mod_cast hNX
  have h_exp_le_hyp_126 : ((a * N + N + a + 4 : ℕ) : ℝ) ≤ Y ^ 2 := by rw [hY]; exact_mod_cast h_subset_hyp_160
  have hsY : ((e + D : ℕ) : ℝ) + ((e + D : ℕ) : ℝ) ≤ 4 * Y ^ 3 := by
    have : ((e + D : ℕ) : ℝ) ≤ 2 * Y ^ 3 := by rw [hY]; exact_mod_cast h_le_hyp_5946
    linarith
  have h_step_hyp_39882 : 1 ≤ Y ^ 3 := one_le_pow₀ h_le_hyp_11368
  have h_le_hyp_8438 : 1 ≤ Y ^ 6 := one_le_pow₀ h_le_hyp_11368
  have h_le_hyp_7426 : Y ^ 2 ≤ Y ^ 6 := pow_le_pow_right₀ h_le_hyp_11368 (by norm_num)
  have h_le_hyp_6028 : (4 : ℝ) ≤ Y ^ 5 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) h_mem_hyp_2592 5)
  have h_le_hyp_3054 : 4 * Y ^ 3 ≤ Y ^ 8 := by
    calc 4 * Y ^ 3 ≤ Y ^ 5 * Y ^ 3 := mul_le_mul_of_nonneg_right h_le_hyp_6028 (by positivity)
      _ = Y ^ 8 := by ring
  set u : ℝ := Y ^ 8 * W with hu
  have hu0 : 0 ≤ u := by positivity
  have h_le_hyp_4258 : Y ^ 8 ≤ u := le_mul_of_one_le_right (by positivity) val_fld_3716
  have h_ne_zero_hyp_604 : 0 ≤ Q := by rw [hQ]; positivity
  have hlu : l ≤ 3 * u := by
    have h_eq_hyp_8792 := mul_le_mul_of_nonneg_right h_le_hyp_8438 hΛ
    have h_eq_hyp_9128 : Q + L ≤ 3 * Y ^ 6 * W := by rw [hL, hW]; nlinarith
    calc l = N * (N + 2) * (Q + L) := hl
      _ ≤ Y ^ 2 * (3 * Y ^ 6 * W) := mul_le_mul h_ideal_eq_hyp_24 h_eq_hyp_9128 (add_nonneg h_ne_zero_hyp_604 h_le_hyp_4022) (by positivity)
      _ = 3 * u := by rw [hu]; ring
  have hs0 : (0 : ℝ) ≤ ((e + D : ℕ) : ℝ) := Nat.cast_nonneg _
  have h_log_hyp_282 : Real.log (((e + D : ℕ) : ℝ) + ((e + D : ℕ) : ℝ) + 1) ≤ u :=
    (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
  have h_log_le_hyp_974 : 0 ≤ Real.log (((e + D : ℕ) : ℝ) + ((e + D : ℕ) : ℝ) + 1) := Real.log_nonneg (by linarith)
  have h_log_eq_hyp_6 : Real.log (((1 : ℕ) : ℝ) + ((1 : ℕ) : ℝ) + 1) ≤ u := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < ((1 : ℕ) : ℝ) + ((1 : ℕ) : ℝ) + 1 by positivity)
    push_cast at h ⊢
    linarith
  have h_log_lt_hyp_34 : 0 ≤ Real.log (((1 : ℕ) : ℝ) + ((1 : ℕ) : ℝ) + 1) := Real.log_nonneg (by norm_num)
  have h1 : x₁ ≤ 4 * Y ^ 3 * (4 * u) :=
    h_le_hyp_12758.trans (mul_le_mul hsY (by linarith) (add_nonneg h_ne_zero_hyp_608 h_log_le_hyp_974) (by positivity))
  have h2 : x₂ ≤ 2 * (4 * u) :=
    h_le_hyp_11418.trans (mul_le_mul (by norm_num) (by linarith) (add_nonneg h_ne_zero_hyp_608 h_log_lt_hyp_34) (by norm_num))
  have h_le_hyp_14814 : (24 : ℝ) ≤ Y ^ 13 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) h_mem_hyp_2592 13)
  have h_le_hyp_1114 : 16 * Y ^ 3 + 8 ≤ Y ^ 16 := by
    calc 16 * Y ^ 3 + 8 ≤ 24 * Y ^ 3 := by linarith
      _ ≤ Y ^ 13 * Y ^ 3 := mul_le_mul_of_nonneg_right h_le_hyp_14814 (by positivity)
      _ = Y ^ 16 := by ring
  have hc : (coreArithmeticDef_444 a N : ℝ) = Y ^ 24 := by
    rw [hY, hX]
    unfold coreArithmeticDef_444
    exact Nat.cast_pow _ _
  calc x₁ + x₂ ≤ 4 * Y ^ 3 * (4 * u) + 2 * (4 * u) := add_le_add h1 h2
    _ = (16 * Y ^ 3 + 8) * u := by ring
    _ ≤ Y ^ 16 * u := mul_le_mul_of_nonneg_right h_le_hyp_1114 hu0
    _ = (coreArithmeticDef_444 a N : ℝ) * W := by
      rw [hc, hu]
      ring

theorem matrix_linear_le_lem_1828 : IsDerivTotDegLtPred coreArithmeticDef_444 := by
  intro a N F _ _ ArtinGaloisNs1534 α₁ β₁ h_mvpoly_poly_hyp_52 Λ hI
  classical
  have hΛ : 0 ≤ Λ := hI.nonneg
  have h_step_hyp_46990 : PolynomialRingsBoxNs2 a N ArtinGaloisNs1534 := hI.form
  have polyCoeffSumDef_2 : ∀ i m, Real.log (max 1 (house (((ArtinGaloisNs1534.coeff i).coeff m : 𝓞 F) : F))) ≤ Λ := hI.size
  have matrix_linear_le_lem_662 := hI.lead
  have h_mem_hyp_750 := hI.data
  have h_step_hyp_51656 : Real.log (max 1 (house ((α₁ : 𝓞 F) : F))) ≤ Λ := hI.small.1
  have h_step_hyp_44044 : Real.log (max 1 (house ((β₁ : 𝓞 F) : F))) ≤ Λ := hI.small.2.1
  have polynomial_rings_eq_lem_148 : ∀ m, Real.log (max 1 (house ((h_mvpoly_poly_hyp_52.coeff m : 𝓞 F) : F))) ≤ Λ := hI.small.2.2
  have h_inj_hyp_116 : Function.Injective (algebraMap (𝓞 F) F) := IsFractionRing.injective (𝓞 F) F
  obtain ⟨e, he⟩ : ∃ e, N * (a * N - 1) = e := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, N * (a * (N - 1)) = D := ⟨_, rfl⟩
  have h_step_hyp_53342 : ∀ (K : Type) [Field K] (f : 𝓞 F →+* K), MvPolynomial.map f (mvpolyPolyMvpolyDef_360 ArtinGaloisNs1534 (derivative ArtinGaloisNs1534)) =
      tensor_liouville_le_lem_2 (ArtinGaloisNs1534.map (MvPolynomial.map f)) (derivative (ArtinGaloisNs1534.map (MvPolynomial.map f))) := by
    intro K _ f
    rw [mvpoly_poly_eq_lem_534 (𝓞 F) K f ArtinGaloisNs1534 (derivative ArtinGaloisNs1534) h_step_hyp_46990.monic, Polynomial.derivative_map]
    rfl
  have h_step_hyp_46180 : ∀ (K : Type) [Field K] (f : 𝓞 F →+* K), MvPolynomial.map f (mvpolyPolyMvpolyDef_360 ArtinGaloisNs1534 (mvpolyPolyMvpolyDef_192 ArtinGaloisNs1534 α₁ β₁ h_mvpoly_poly_hyp_52)) =
      tensor_liouville_le_lem_2 (ArtinGaloisNs1534.map (MvPolynomial.map f)) (mvpolyPolyDerivDef_68 (ArtinGaloisNs1534.map (MvPolynomial.map f)) (f α₁) (f β₁) (MvPolynomial.map f h_mvpoly_poly_hyp_52)) := by
    intro K _ f
    rw [mvpoly_poly_eq_lem_534 (𝓞 F) K f ArtinGaloisNs1534 _ h_step_hyp_46990.monic, mvpoly_poly_eq_lem_1496]
    rfl
  have h_eq_hyp_674 := h_step_hyp_53342 F (algebraMap (𝓞 F) F)
  have h_eq_hyp_8538 := h_step_hyp_46180 F (algebraMap (𝓞 F) F)
  have h_eq_hyp_9642 := deriv_prop_lem_34 h_mem_hyp_750.form
  have h_eq_hyp_7800 := matrix_linear_prop_lem_1126 h_mem_hyp_750.form h_mem_hyp_750.a1 h_mem_hyp_750.val_fld_4140 (α₁ : F) (β₁ : F)
  rw [hD] at h_eq_hyp_9642
  rw [he] at h_eq_hyp_7800
  have h_deriv_eq_hyp_14 : (mvpolyPolyMvpolyDef_360 ArtinGaloisNs1534 (derivative ArtinGaloisNs1534)).IsHomogeneous D :=
    matrix_linear_prop_of_mvpoly_poly_lem_264 h_inj_hyp_116 (by rw [h_eq_hyp_674]; exact h_eq_hyp_9642)
  have h_eq_hyp_8502 : (mvpolyPolyMvpolyDef_360 ArtinGaloisNs1534 (mvpolyPolyMvpolyDef_192 ArtinGaloisNs1534 α₁ β₁ h_mvpoly_poly_hyp_52)).IsHomogeneous e :=
    matrix_linear_prop_of_mvpoly_poly_lem_264 h_inj_hyp_116 (by rw [h_eq_hyp_8538]; exact h_eq_hyp_7800)
  have h_step_hyp_886 : h_mvpoly_poly_hyp_52.IsHomogeneous (a - 1) := matrix_linear_prop_of_mvpoly_poly_lem_264 h_inj_hyp_116 h_mem_hyp_750.val_fld_4140
  set L : ℝ := 2 * Λ + ((a * N + N + a + 4 : ℕ) : ℝ) with hL
  have h_le_hyp_4022 : 0 ≤ L := by positivity
  have hBN : (N : ℝ) ≤ ((a * N + N + a + 4 : ℕ) : ℝ) := by exact_mod_cast (show N ≤ a * N + N + a + 4 by omega)
  have h_log_hyp_252 : ∀ i m, Real.log (max 1 (house (((ArtinGaloisNs1534.coeff i).coeff m : 𝓞 F) : F))) ≤ L := fun i m => by
    have := polyCoeffSumDef_2 i m
    linarith
  have h_deriv_eq_hyp_24 := log_coeff_le_of_mvpoly_poly_lem_10 (H := derivative ArtinGaloisNs1534) h_le_hyp_4022 h_step_hyp_46990
    ((Polynomial.natDegree_derivative_le ArtinGaloisNs1534).trans (by rw [h_step_hyp_46990.deg]; omega))
    (poly_deriv_le_of_mvpoly_lem_6 h_step_hyp_46990) h_log_hyp_252
    (fun i m => by have := deriv_log_le_of_mvpoly_poly_lem h_step_hyp_46990 hΛ polyCoeffSumDef_2 i m; linarith)
  have h_eq_hyp_5960 := log_coeff_le_of_mvpoly_poly_lem_10 (H := mvpolyPolyMvpolyDef_192 ArtinGaloisNs1534 α₁ β₁ h_mvpoly_poly_hyp_52) h_le_hyp_4022 h_step_hyp_46990
    (Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun i hi => coeff_eq_zero_of_mvpoly_poly_lem_18 h_step_hyp_46990 hi.le)
    (fun i => (coeff_prop_of_mvpoly_poly_lem_38 h_step_hyp_46990 h_mem_hyp_750.a1 h_step_hyp_886 α₁ β₁ i).totalDegree_le.trans
      ((Nat.sub_le _ _).trans (Nat.sub_le _ _)))
    h_log_hyp_252 (fun i m => by have := matrix_linear_prop_of_mvpoly_poly_lem_40 h_step_hyp_46990 h_mem_hyp_750.a1 h_step_hyp_886 hΛ polyCoeffSumDef_2 h_step_hyp_51656 h_step_hyp_44044 polynomial_rings_eq_lem_148 i m; linarith)
  set Q : ℝ := (((N + 1) * (N + 2) * (a * N + 1) ^ 2 : ℕ) : ℝ) with hQ
  set l : ℝ := N * (N + 2) * (Q + L) with hl
  have h_ne_zero_hyp_608 : 0 ≤ l := by positivity
  have hentry : ∀ P : MvPolynomial (Fin 2) (𝓞 F), ∀ n, P.IsHomogeneous n →
      (∀ m, Real.log (max 1 (house ((P.coeff m : 𝓞 F) : F))) ≤ l) →
      ∀ k, Real.log (max 1 (house (((mvpolyPolyDef_462 P).coeff k : 𝓞 F) : F))) ≤ l := by
    intro P n hP hb k
    obtain ⟨m, hm⟩ := coeff_exists_of_mvpoly_poly_lem_30 hP k
    rw [hm]
    exact hb m
  set A := matrixCoeffDef_24 e D (mvpolyPolyDef_462 (mvpolyPolyMvpolyDef_360 ArtinGaloisNs1534 (derivative ArtinGaloisNs1534))) (mvpolyPolyDef_462 (mvpolyPolyMvpolyDef_360 ArtinGaloisNs1534 (mvpolyPolyMvpolyDef_192 ArtinGaloisNs1534 α₁ β₁ h_mvpoly_poly_hyp_52)))
    with hA
  have h_log_hyp_526 : ∀ i j, logHeightFinrankDef_2 (A i j) ≤ l := by
    intro i j
    induction j using Fin.addCases with
    | left j =>
      simp only [hA, matrixCoeffDef_24, Matrix.of_apply, matrixDef_816, Fin.addCases_left]
      rw [Polynomial.coeff_X_pow_mul']
      split_ifs
      · exact hentry _ _ h_deriv_eq_hyp_14 h_deriv_eq_hyp_24 _
      · exact (log_eq_zero_lem_18 (F := F)).trans_le h_ne_zero_hyp_608
    | right j =>
      simp only [hA, matrixCoeffDef_24, Matrix.of_apply, matrixDef_816, Fin.addCases_right]
      rw [Polynomial.coeff_X_pow_mul']
      split_ifs
      · exact hentry _ _ h_eq_hyp_8502 h_eq_hyp_5960 _
      · exact (log_eq_zero_lem_18 (F := F)).trans_le h_ne_zero_hyp_608
  obtain ⟨E₁, h_step_hyp_23638, h_le_hyp_12758, h_step_hyp_56802⟩ := core_arithmetic_eq_lem_22262 F (e + D) (e + D) A l h_ne_zero_hyp_608 h_log_hyp_526
  set A₀ : Matrix (Fin 1) (Fin 1) (𝓞 F) := Matrix.of fun _ _ => (mvpolyPolyDef_462 (mvpolyPolyMvpolyDef_360 ArtinGaloisNs1534 (derivative ArtinGaloisNs1534))).coeff D
    with hA₀
  obtain ⟨E₂, h_step_hyp_29610, h_le_hyp_11418, h_step_hyp_13110⟩ := core_arithmetic_eq_lem_22262 F 1 1 A₀ l h_ne_zero_hyp_608 (fun _ _ => hentry _ _ h_deriv_eq_hyp_14 h_deriv_eq_hyp_24 D)
  refine ⟨E₁ * E₂, mul_ne_zero h_step_hyp_23638 h_step_hyp_29610, ?_, ?_⟩
  · exact (log_le_lem_252 E₁ E₂).trans (matrix_linear_le_of_log_lem_8 he hD hΛ rfl rfl rfl h_le_hyp_12758 h_le_hyp_11418)
  ·
    intro p _ σ h_step_hyp_49208 _ h h_step_hyp_26740 h_log_height_hyp
    set φp : 𝓞 F →+* AlgClosureLoc6 p := wittPrimeDef_28.comp σ with h_step_hyp_8690
    have hu : IsUnit (φp (E₁ * E₂)) := h_step_hyp_49208.map wittPrimeDef_28
    rw [map_mul, IsUnit.mul_iff] at hu
    have h_ne_zero_hyp_404 : φp E₁ ≠ 0 := hu.1.ne_zero
    have h_ne_zero_hyp_1118 : φp E₂ ≠ 0 := hu.2.ne_zero
    have h_step_hyp_26672 := mvpoly_poly_eq_of_witt_lem_2 σ ArtinGaloisNs1534
    have h_mvpoly_poly_hyp_142 : MvPolynomial.map φp (mvpolyPolyMvpolyDef_360 ArtinGaloisNs1534 (derivative ArtinGaloisNs1534)) =
        tensor_liouville_le_lem_2 (wittMvpolyDef_10 σ ArtinGaloisNs1534) (derivative (wittMvpolyDef_10 σ ArtinGaloisNs1534)) := by
      rw [h_step_hyp_26672]
      exact h_step_hyp_53342 (AlgClosureLoc6 p) φp
    have h_mvpoly_poly_hyp_144 : MvPolynomial.map φp (mvpolyPolyMvpolyDef_360 ArtinGaloisNs1534 (mvpolyPolyMvpolyDef_192 ArtinGaloisNs1534 α₁ β₁ h_mvpoly_poly_hyp_52)) = tensor_liouville_le_lem_2 (wittMvpolyDef_10 σ ArtinGaloisNs1534)
        (mvpolyPolyDerivDef_68 (wittMvpolyDef_10 σ ArtinGaloisNs1534) (wittPrimeDef_28 (σ α₁)) (wittPrimeDef_28 (σ β₁)) (h_mvpoly_poly_hyp_52.map (wittPrimeDef_28.comp σ))) := by
      rw [h_step_hyp_26672]
      exact h_step_hyp_46180 (AlgClosureLoc6 p) φp
    rw [← h_mvpoly_poly_hyp_142] at h_step_hyp_26740
    rw [← h_mvpoly_poly_hyp_144] at h_log_height_hyp
    have h_eq_hyp_3082 := h_deriv_eq_hyp_14.map φp
    have h_eq_hyp_5904 := h_eq_hyp_8502.map φp
    have h_step_hyp_10948 : algebraMap (𝓞 F) F ((mvpolyPolyDef_462 (mvpolyPolyMvpolyDef_360 ArtinGaloisNs1534 (derivative ArtinGaloisNs1534))).coeff D) ≠ 0 := by
      rw [← Polynomial.coeff_map, mvpoly_poly_eq_lem_1586, h_eq_hyp_674, ← mvpoly_poly_coeff_eq_lem_52 h_eq_hyp_9642]
      exact matrix_linear_le_lem_662
    have h_mvpoly_poly_hyp_130 : MvPolynomial.eval ![0, 1] (MvPolynomial.map φp (mvpolyPolyMvpolyDef_360 ArtinGaloisNs1534 (derivative ArtinGaloisNs1534))) ≠ 0 := by
      rw [mvpoly_poly_coeff_eq_lem_52 h_eq_hyp_3082, ← mvpoly_poly_eq_lem_1586, Polynomial.coeff_map]
      intro h0
      have hr := h_step_hyp_13110 (AlgClosureLoc6 p) φp h_ne_zero_hyp_1118
      have hz : A₀.map φp = 0 := by
        ext i j
        simp [hA₀, h0]
      rw [hz, Matrix.rank_zero] at hr
      have hunit : IsUnit (A₀.map (algebraMap (𝓞 F) F)) := by
        rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_unique]
        exact isUnit_iff_ne_zero.2 (by simpa [hA₀] using h_step_hyp_10948)
      rw [Matrix.rank_of_isUnit _ hunit] at hr
      simp at hr
    have schemes_curves_mem_lem_272 := nat_deg_tot_deg_le_of_mvpoly_poly_lem_26 h_eq_hyp_3082 h_mvpoly_poly_hyp_130 h_step_hyp_26740
    have h_step_hyp_47410 : mvpolyPolyDef_462 (MvPolynomial.map φp (mvpolyPolyMvpolyDef_360 ArtinGaloisNs1534 (derivative ArtinGaloisNs1534))) ≠ 0 := by
      intro h0
      apply h_mvpoly_poly_hyp_130
      rw [mvpoly_poly_coeff_eq_lem_52 h_eq_hyp_3082, h0, Polynomial.coeff_zero]
    have hD1 := nat_deg_le_lem_80 (e := e) ((nat_deg_le_of_mvpoly_poly_lem_2 _).trans h_eq_hyp_3082.totalDegree_le) h_step_hyp_47410
      ((nat_deg_le_of_mvpoly_poly_lem_2 _).trans h_eq_hyp_5904.totalDegree_le) (map_dvd mvpolyPolyDef_462 h_step_hyp_26740) (map_dvd mvpolyPolyDef_462 h_log_height_hyp)
    have h_eq_hyp_6110 : A.map φp = matrixCoeffDef_24 e D (mvpolyPolyDef_462 (MvPolynomial.map φp (mvpolyPolyMvpolyDef_360 ArtinGaloisNs1534 (derivative ArtinGaloisNs1534))))
        (mvpolyPolyDef_462 (MvPolynomial.map φp (mvpolyPolyMvpolyDef_360 ArtinGaloisNs1534 (mvpolyPolyMvpolyDef_192 ArtinGaloisNs1534 α₁ β₁ h_mvpoly_poly_hyp_52)))) := by
      rw [hA, matrix_linear_eq_lem_11974, mvpoly_poly_eq_lem_1586, mvpoly_poly_eq_lem_1586]
    have hAF : A.map (algebraMap (𝓞 F) F) = matrixCoeffDef_24 e D
        (mvpolyPolyDef_462 (tensor_liouville_le_lem_2 (wittMvpolyPolyDef_48 ArtinGaloisNs1534) (derivative (wittMvpolyPolyDef_48 ArtinGaloisNs1534))))
        (mvpolyPolyDef_462 (tensor_liouville_le_lem_2 (wittMvpolyPolyDef_48 ArtinGaloisNs1534) (mvpolyPolyDerivDef_68 (wittMvpolyPolyDef_48 ArtinGaloisNs1534) (α₁ : F) (β₁ : F) (h_mvpoly_poly_hyp_52.map (algebraMap (𝓞 F) F))))) := by
      rw [hA, matrix_linear_eq_lem_11974, mvpoly_poly_eq_lem_1586, mvpoly_poly_eq_lem_1586, h_eq_hyp_674, h_eq_hyp_8538]
    have hcF : (mvpolyPolyDef_462 (tensor_liouville_le_lem_2 (wittMvpolyPolyDef_48 ArtinGaloisNs1534) (derivative (wittMvpolyPolyDef_48 ArtinGaloisNs1534)))).coeff D ≠ 0 := by
      rw [← mvpoly_poly_coeff_eq_lem_52 h_eq_hyp_9642]
      exact matrix_linear_le_lem_662
    have h_deriv_hyp_24 : (mvpolyPolyDef_462 (tensor_liouville_le_lem_2 (wittMvpolyPolyDef_48 ArtinGaloisNs1534) (derivative (wittMvpolyPolyDef_48 ArtinGaloisNs1534)))).natDegree = D :=
      Polynomial.natDegree_eq_of_le_of_coeff_ne_zero ((nat_deg_le_of_mvpoly_poly_lem_2 _).trans h_eq_hyp_9642.totalDegree_le) hcF
    have h_step_hyp_10828 : mvpolyPolyDef_462 (tensor_liouville_le_lem_2 (wittMvpolyPolyDef_48 ArtinGaloisNs1534) (derivative (wittMvpolyPolyDef_48 ArtinGaloisNs1534))) ≠ 0 := by
      intro h0
      rw [h0, Polynomial.coeff_zero] at hcF
      exact hcF rfl
    have val_fld_5152 := nat_deg_le_lem_130 (e := e) h_deriv_hyp_24 h_step_hyp_10828 ((nat_deg_le_of_mvpoly_poly_lem_2 _).trans h_eq_hyp_7800.totalDegree_le)
    have hC := nat_deg_lt_of_tot_deg_lem h_eq_hyp_9642 h_eq_hyp_7800 h_mem_hyp_750.R h_step_hyp_10828
    have hrank := h_step_hyp_56802 (AlgClosureLoc6 p) φp h_ne_zero_hyp_404
    rw [h_eq_hyp_6110, hAF] at hrank
    omega

end Arithmetic2.AllDegreesForm
