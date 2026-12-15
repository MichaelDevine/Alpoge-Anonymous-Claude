import Proofs.CombinatoricsGraph.CurvesCombinatoricsGraph424
import Proofs.MatrixLinear.ExplicitBoundsDetInjExists
import Proofs.MatrixLinear.ExplicitBoundsPolyCoeffSum
import Proofs.CombinatoricsGraph.ExplicitBoundsMono

noncomputable section

namespace ExplicitBounds.Curves

open NumberField Polynomial Module PlacedTensorLiouville Arithmetic2 Arithmetic2.D PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6)

section

def matrixLinearDef_1194 (a N : ℕ) : ℕ := N * (a * N - 1) + N * (a * (N - 1))

def matrixLinearDef_1178 (cr : ℕ → ℕ → ℕ → ℕ) (a N d : ℕ) : ℕ :=
  d * (2 * matrixLinearDef_1194 a N + 2) * (cr a N d * (a * N + N + a + 6) + 2 * matrixLinearDef_1194 a N + 3)

end

section ConvexMeasureNs2232
variable {F : Type} [Field F] [NumberField F]

private theorem deriv_log_le_of_mvpoly_poly_lem {a N : ℕ} {ArtinGaloisNs1534 : (MvPolynomial (Fin 2) (𝓞 F))[X]}
    (hG : MvpolyPolyStruct242 a N ArtinGaloisNs1534) {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (polyCoeffSumDef_2 : ∀ i m, Real.log (max 1 (house (((ArtinGaloisNs1534.coeff i).coeff m : 𝓞 F) : F))) ≤ Λ) (i : ℕ)
    (m : Fin 2 →₀ ℕ) :
    Real.log (max 1 (house ((((derivative ArtinGaloisNs1534).coeff i).coeff m : 𝓞 F) : F))) ≤ Λ + N := by
  rw [mvpoly_poly_deriv_eq_lem_280, MvPolynomial.coeff_C_mul]
  by_cases hi : i + 1 ≤ N
  · have hN : (i : ℝ) + 1 ≤ N := by exact_mod_cast hi
    have hi1 := log_le_lem_1200 (F           := F) (i + 1)
    push_cast at hi1 ⊢
    linarith [log_le_lem_238 ((i : F)       + 1) (((ArtinGaloisNs1534.coeff (i + 1)).coeff m : 𝓞 F) : F),
      polyCoeffSumDef_2 (i + 1) m]
  · simp [Polynomial.coeff_eq_zero_of_natDegree_lt
        (show ArtinGaloisNs1534.natDegree < i + 1 by rw [hG.natDegree_eq]; omega), witt_subspace_eq_zero_lem_18]
    linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]

private theorem matrix_linear_prop_of_mvpoly_poly_lem_132 {a N : ℕ}
    {ArtinGaloisNs1534 : (MvPolynomial (Fin 2) (𝓞 F))[X]} (hG : MvpolyPolyStruct242 a N ArtinGaloisNs1534) (ha : 1 ≤ a) {α β : 𝓞
             F}
    {lam : MvPolynomial (Fin 2) (𝓞 F)} (val_fld_4140 : lam.IsHomogeneous (a - 1)) {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (polyCoeffSumDef_2 : ∀ i m, Real.log (max 1 (house (((ArtinGaloisNs1534.coeff i).coeff m : 𝓞 F) : F))) ≤ Λ)
    (hα : Real.log (max 1 (house ((α : 𝓞 F) : F))) ≤ Λ)
    (hβ : Real.log (max 1 (house ((β : 𝓞 F) : F))) ≤ Λ)
    (hl : ∀ m, Real.log (max 1 (house ((lam.coeff m : 𝓞 F) : F))) ≤ Λ) (i : ℕ) (m : Fin 2 →₀ ℕ) :
    Real.log (max 1 (house ((((mvpolyPolyMvpolyDef_346 ArtinGaloisNs1534 α β lam).coeff i).coeff m : 𝓞 F) : F))) ≤
      2 * Λ + (a * N + N + a + 4 : ℕ) := by
  have polynomial_rings_eq_lem_496 : 0 ≤ 2 * Λ + ((a : ℝ) * N + N + a) := by positivity
  have hT : ∀ (k : Fin 2) (γ : 𝓞 F), Real.log (max 1 (house ((γ : 𝓞 F) : F))) ≤ Λ →
      Real.log (max 1 (house (((MvPolynomial.C γ * MvPolynomial.pderiv k (ArtinGaloisNs1534.coeff i)).coeff m :
        𝓞 F) : F))) ≤ 2 * Λ + ((a : ℝ) * N + N + a) := by
    intro k γ hγ
    rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_pderiv]
    by_cases hc : (ArtinGaloisNs1534.coeff i).coeff (m + Finsupp.single k 1) = 0
    · rw [hc, zero_mul, mul_zero, log_eq_zero_lem_18]
      exact polynomial_rings_eq_lem_496
    have IsPolyCoeffNatDegLePred6 := witt_subspace_le_of_mvpoly_poly_lem_20 hG i (MvPolynomial.mem_support_iff.2 hc)
    have artin_galois_eq_lem_782 : ((m k : ℕ) : ℝ) + 1 ≤ a * N := by
      norm_cast
      fin_cases k <;> simp at IsPolyCoeffNatDegLePred6 ⊢ <;> omega
    have schemes_curves_mem_lem_272 := log_le_lem_1200 (F := F) (m k + 1)
    push_cast at schemes_curves_mem_lem_272 ⊢
    linarith [log_le_lem_238 (γ : F)
        ((((ArtinGaloisNs1534.coeff i).coeff (m + Finsupp.single k 1) : 𝓞 F) : F) * ((m k : F) + 1)),
      log_le_lem_238 (((ArtinGaloisNs1534.coeff i).coeff (m + Finsupp.single k 1) : 𝓞 F) : F) ((m k : F) + 1),
      polyCoeffSumDef_2 i (m + Finsupp.single k 1)]
  have hL : Real.log (max 1 (house (((lam * (ArtinGaloisNs1534.coeff (i + 1) *
      ((i : MvPolynomial (Fin 2) (𝓞 F)) + 1))).coeff m : 𝓞 F) : F))) ≤
      2 * Λ + ((a : ℝ) * N + N + a) + 2 := by
    have hcard : (lam.support.card : ℝ) ≤ a := by
      have := card_supp_le_of_mvpoly_poly_lem_44 (val_fld_4140.map (algebraMap (𝓞 F) F))
      rw [MvPolynomial.support_map_of_injective _ (IsFractionRing.injective (𝓞 F) F)] at this
      exact_mod_cast (show lam.support.card ≤ a by omega)
    rw [show ((i : MvPolynomial (Fin 2) (𝓞 F)) + 1) = MvPolynomial.C ((i : 𝓞 F) + 1) by simp,
      ← MvPolynomial.support_sum_monomial_coeff lam, Finset.sum_mul, MvPolynomial.coeff_sum]
    have hs := log_card_sum_le_lem_10 lam.support (fun v => (((MvPolynomial.monomial v (lam.coeff v) *
      (ArtinGaloisNs1534.coeff (i + 1) * MvPolynomial.C ((i : 𝓞 F) + 1))).coeff m : 𝓞 F) : F))
      (b := 2 * Λ + N) (by positivity) (fun v _ => ?_)
    · have : (0 : ℝ) ≤ a * N := by positivity
      push_cast at hs ⊢
      linarith
    rw [MvPolynomial.coeff_monomial_mul']
    split_ifs with core_arithmetic_eq_lem_15176
    · rw [mul_comm (ArtinGaloisNs1534.coeff (i + 1)), MvPolynomial.coeff_C_mul]
      by_cases hi : i + 1 ≤ N
      · have hN : (i : ℝ) + 1 ≤ N := by exact_mod_cast hi
        have hi1 := log_le_lem_1200 (F           := F) (i + 1)
        push_cast at hi1 ⊢
        linarith [log_le_lem_238 ((lam.coeff    v : 𝓞 F) : F)
            (((i : F) + 1) * (((ArtinGaloisNs1534.coeff (i + 1)).coeff (m - v) : 𝓞 F) : F)),
          log_le_lem_238 ((i : F) + 1) (((ArtinGaloisNs1534.coeff (i + 1)).coeff (m - v) : 𝓞 F) : F),
          hl v, polyCoeffSumDef_2 (i + 1) (m - v)]
      · simp [Polynomial.coeff_eq_zero_of_natDegree_lt
          (show ArtinGaloisNs1534.natDegree < i + 1 by rw [hG.natDegree_eq]; omega), witt_subspace_eq_zero_lem_18]
        linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
    · rw [log_eq_zero_lem_18]
      positivity
  have h0 := hT 0 α hα
  have h1 := hT 1 β hβ
  rw [mvpoly_poly_deriv_eq_lem_240]
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply]
  push_cast at h0 h1 hL ⊢
  have := log_le_lem_512 (by positivity) (log_le_lem_512 polynomial_rings_eq_lem_496 h0 h1) hL
  linarith

end ConvexMeasureNs2232

private theorem mvpoly_poly_eq_lem_68 {F K : Type} [Field F] [NumberField F] [Field K]
    (f : 𝓞 F →+* K) {G : (MvPolynomial (Fin 2) (𝓞 F))[X]} (hG : G.Monic)
    (H : (MvPolynomial (Fin 2) (𝓞 F))[X]) :
    MvPolynomial.map f (mvpolyPolyMvpolyDef_158 G H) =
      tensor_liouville_le_lem_2 (G.map (MvPolynomial.map f)) (H.map (MvPolynomial.map f)) :=
  MvpolyPolyStruct116 _ _ f G H hG

theorem mvpoly_poly_finrank_le_lem_16 :
    ∀ (a N d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
    ∀ (ArtinGaloisNs1534 : (MvPolynomial (Fin 2) (𝓞 F))[X]) (α₁ β₁ : 𝓞 F) (h_mvpoly_poly_hyp_52 : MvPolynomial (Fin 2) (𝓞 F)) (Λ :
      ℝ), 0 ≤ Λ →
      MvpolyPolyStruct242 a N ArtinGaloisNs1534 → Data2 a N (wittMvpolyPolyDef_48 ArtinGaloisNs1534) (α₁ : F) (β₁ : F) (h_mvpoly_poly_hyp_52.map (algebraMap
          (𝓞 F) F)) →
      MvPolynomial.eval ![0, 1] (tensor_liouville_le_lem_2 (wittMvpolyPolyDef_48 ArtinGaloisNs1534) (derivative (wittMvpolyPolyDef_48 ArtinGaloisNs1534))) ≠ 0 →
      (∀ i m, Real.log (max 1 (house (((ArtinGaloisNs1534.coeff i).coeff m : 𝓞 F) : F))) ≤ Λ) →
      Real.log (max 1 (house ((α₁ : 𝓞 F) : F))) ≤ Λ → Real.log (max 1 (house ((β₁ : 𝓞 F) : F))) ≤ Λ
        →
      (∀ m, Real.log (max 1 (house ((h_mvpoly_poly_hyp_52.coeff m : 𝓞 F) : F))) ≤ Λ) →
      ∃ E : ℤ, E ≠ 0 ∧ Arithmetic2.artinGaloisDef E ≤ (matrixLinearDef_1178 combinatoricsGraphDef_424) a N d * (1 + Λ) ∧
        ∀ (p : ℕ) [Fact p.Prime] (σ : 𝓞 F →+* WittVector p (AlgClosureLoc6 p)), ¬ (p : ℤ) ∣ E →
            polynomialRingsDef_340 a N d < p →
          ∀ h : ArtinGaloisNs1316 (AlgClosureLoc6 p), h ∣ tensor_liouville_le_lem_2 (wittMvpolyDef_10 σ ArtinGaloisNs1534) (derivative (wittMvpolyDef_10 σ ArtinGaloisNs1534)) →
            h ∣ tensor_liouville_le_lem_2 (wittMvpolyDef_10 σ ArtinGaloisNs1534) (mvpolyPolyDerivDef_68 (wittMvpolyDef_10 σ ArtinGaloisNs1534) (wittPrimeDef_8 (σ α₁)) (wittPrimeDef_8 (σ
                β₁)) (h_mvpoly_poly_hyp_52.map
              (wittPrimeDef_8.comp σ))) →
            h.totalDegree + 2 * N < a * N * (N - 1) := by
  intro a N d F _ _ hd ArtinGaloisNs1534 α₁ β₁ h_mvpoly_poly_hyp_52 Λ hΛ h_step_hyp_46990 h_mem_hyp_750 matrix_linear_le_lem_662 polyCoeffSumDef_2 h_step_hyp_51656 h_step_hyp_44044 polynomial_rings_eq_lem_148
  classical
  set cr := combinatoricsGraphDef_424 a N d
  have hinj : Function.Injective (algebraMap (𝓞 F) F) := IsFractionRing.injective (𝓞 F) F
  obtain ⟨e, he⟩ : ∃ e, N * (a * N - 1) = e := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, N * (a * (N - 1)) = D := ⟨_, rfl⟩
  set Δ := mvpolyPolyMvpolyDef_158 ArtinGaloisNs1534 (derivative ArtinGaloisNs1534)
  set Φ := mvpolyPolyMvpolyDef_158 ArtinGaloisNs1534 (mvpolyPolyMvpolyDef_346 ArtinGaloisNs1534 α₁ β₁ h_mvpoly_poly_hyp_52)
  have h_step_hyp_53342 : ∀ (K : Type) [Field K] (f : 𝓞 F →+* K), MvPolynomial.map f Δ =
      tensor_liouville_le_lem_2 (ArtinGaloisNs1534.map (MvPolynomial.map f)) (derivative (ArtinGaloisNs1534.map (MvPolynomial.map f))) := by
    intro K _ f
    rw [mvpoly_poly_eq_lem_68 f h_step_hyp_46990.monic, Polynomial.derivative_map]
  have h_step_hyp_46180 : ∀ (K : Type) [Field K] (f : 𝓞 F →+* K), MvPolynomial.map f Φ =
      tensor_liouville_le_lem_2 (ArtinGaloisNs1534.map (MvPolynomial.map f))
        (mvpolyPolyDerivDef_68 (ArtinGaloisNs1534.map (MvPolynomial.map f)) (f α₁) (f β₁) (MvPolynomial.map f h_mvpoly_poly_hyp_52)) := by
    intro K _ f
    rw [mvpoly_poly_eq_lem_68 f h_step_hyp_46990.monic, mvpoly_poly_eq_lem_586]
    rfl
  have h_eq_hyp_674 := h_step_hyp_53342 F (algebraMap (𝓞 F) F)
  have h_eq_hyp_8538 := h_step_hyp_46180 F (algebraMap (𝓞 F) F)
  have h_eq_hyp_9642 := hD ▸ deriv_prop_lem_34 h_mem_hyp_750.form
  have h_eq_hyp_7800 := he ▸ matrix_linear_prop_lem_1126 h_mem_hyp_750.form h_mem_hyp_750.a1 h_mem_hyp_750.val_fld_4140 (α₁ : F) (β₁ : F)
  have h_eq_hyp_5818 : Δ.IsHomogeneous D := witt_subspace_prop_of_mvpoly_poly_lem_116 hinj (h_eq_hyp_674 ▸ h_eq_hyp_9642)
  have h_step_hyp_21084 : Φ.IsHomogeneous e := witt_subspace_prop_of_mvpoly_poly_lem_116 hinj (h_eq_hyp_8538 ▸ h_eq_hyp_7800)
  have val_fld_4140 : h_mvpoly_poly_hyp_52.IsHomogeneous (a - 1) := witt_subspace_prop_of_mvpoly_poly_lem_116 hinj h_mem_hyp_750.val_fld_4140
  set L : ℝ := 2 * Λ + ((a * N + N + a + 4 : ℕ) : ℝ)
  have h_le_hyp_4022 : 0 ≤ L := by positivity
  have hBN : (N : ℝ) ≤ ((a * N + N + a + 4 : ℕ) : ℝ) := by
    exact_mod_cast (show N ≤ a * N + N + a + 4 by omega)
  have h_log_hyp_252 : ∀ i m, Real.log (max 1 (house (((ArtinGaloisNs1534.coeff i).coeff m : 𝓞 F) : F))) ≤ L :=
    fun i m => by linarith [polyCoeffSumDef_2 i m]
  have h_deriv_eq_hyp_24 := mvpoly_poly_finrank_le_lem_4 a N d F hd ArtinGaloisNs1534 (derivative ArtinGaloisNs1534) L h_le_hyp_4022 h_step_hyp_46990
    ((Polynomial.natDegree_derivative_le ArtinGaloisNs1534).trans (by rw [h_step_hyp_46990.natDegree_eq]; omega))
    (fun i => (deriv_coeff_prop_of_mvpoly_poly_lem h_step_hyp_46990 i).totalDegree_le.trans
      ((Nat.sub_le _ _).trans (Nat.mul_le_mul_left a (Nat.sub_le N 1))))
    h_log_hyp_252 (fun i m => by linarith [deriv_log_le_of_mvpoly_poly_lem h_step_hyp_46990 hΛ polyCoeffSumDef_2 i m])
  have h_eq_hyp_5960 := mvpoly_poly_finrank_le_lem_4 a N d F hd ArtinGaloisNs1534 (mvpolyPolyMvpolyDef_346 ArtinGaloisNs1534 α₁ β₁ h_mvpoly_poly_hyp_52) L
    h_le_hyp_4022 h_step_hyp_46990
    (Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun i hi =>
      coeff_eq_zero_of_mvpoly_poly_lem_20 h_step_hyp_46990 hi.le)
    (fun i => (coeff_prop_of_mvpoly_poly_lem_68 h_step_hyp_46990 h_mem_hyp_750.a1 val_fld_4140 α₁ β₁ i).totalDegree_le.trans
      ((Nat.sub_le _ _).trans (Nat.sub_le _ _)))
    h_log_hyp_252 (fun i m => matrix_linear_prop_of_mvpoly_poly_lem_132 h_step_hyp_46990 h_mem_hyp_750.a1 val_fld_4140 hΛ polyCoeffSumDef_2 h_step_hyp_51656 h_step_hyp_44044 polynomial_rings_eq_lem_148 i m)
  set l : ℝ := (cr : ℝ) * (1 + L)
  have h_ne_zero_hyp_608 : 0 ≤ l := by positivity
  have hentry : ∀ P : MvPolynomial (Fin 2) (𝓞 F), ∀ n, P.IsHomogeneous n →
      (∀ m, Real.log (max 1 (house ((P.coeff m : 𝓞 F) : F))) ≤ l) →
      ∀ k, Real.log (max 1 (house (((ExplicitBounds.mvpolyPolyDef_462 P).coeff k : 𝓞 F) : F))) ≤ l := by
    intro P n hP hb k
    obtain ⟨m, hm⟩ := coeff_exists_of_mvpoly_poly_lem_30 hP k
    exact hm ▸ hb m
  set A := matrixCoeffDef_24 e D (ExplicitBounds.mvpolyPolyDef_462 Δ) (ExplicitBounds.mvpolyPolyDef_462 Φ)
  have h_log_hyp_526 : ∀ i j, Real.log (max 1 (house ((A i j : 𝓞 F) : F))) ≤ l := by
    intro i j
    induction j using Fin.addCases with
    | left j =>
      simp only [A, matrixCoeffDef_24, Matrix.of_apply, matrixDef_816, Fin.addCases_left]
      rw [Polynomial.coeff_X_pow_mul']
      split_ifs
      · exact hentry _ _ h_eq_hyp_5818 h_deriv_eq_hyp_24 _
      · rw [log_eq_zero_lem_18]
        exact h_ne_zero_hyp_608
    | right j =>
      simp only [A, matrixCoeffDef_24, Matrix.of_apply, matrixDef_816, Fin.addCases_right]
      rw [Polynomial.coeff_X_pow_mul']
      split_ifs
      · exact hentry _ _ h_step_hyp_21084 h_eq_hyp_5960 _
      · rw [log_eq_zero_lem_18]
        exact h_ne_zero_hyp_608
  obtain ⟨E₁, h_step_hyp_23638, h_le_hyp_12758, h_step_hyp_56802⟩ := log_ne_zero_of_finrank_matrix_lem d F hd (e + D) (e + D) A l h_ne_zero_hyp_608 h_log_hyp_526
  set A₀ : Matrix (Fin 1) (Fin 1) (𝓞 F) := Matrix.of fun _ _ => (ExplicitBounds.mvpolyPolyDef_462 Δ).coeff D
  obtain ⟨E₂, h_step_hyp_29610, h_le_hyp_11418, h_step_hyp_13110⟩ :=
    log_ne_zero_of_finrank_matrix_lem d F hd 1 1 A₀ l h_ne_zero_hyp_608 (fun _ _ => hentry _ _ h_eq_hyp_5818 h_deriv_eq_hyp_24 D)
  refine ⟨E₁ * E₂, mul_ne_zero h_step_hyp_23638 h_step_hyp_29610, ?_, ?_⟩
  ·
    have hS : matrixLinearDef_1194 a N = e + D := by rw [matrixLinearDef_1194, he, hD]
    set C : ℝ := (cr : ℝ) * (((a * N + N + a + 4 : ℕ) : ℝ) + 2)
    have h_ne_zero_hyp_908 : l ≤ C * (1 + Λ) := by
      have : (1 : ℝ) + L ≤ (((a * N + N + a + 4 : ℕ) : ℝ) + 2) * (1 + Λ) := by nlinarith
      calc l ≤ (cr : ℝ) * ((((a * N + N + a + 4 : ℕ) : ℝ) + 2) * (1 + Λ)) :=
          mul_le_mul_of_nonneg_left this (Nat.cast_nonneg _)
        _ = C * (1 + Λ) := by ring
    have prop_fld_1538 : (0 : ℝ) ≤ ((e + D : ℕ) : ℝ) := Nat.cast_nonneg _
    have h_log_hyp_282 : Real.log (((e + D : ℕ) : ℝ) + ((e + D : ℕ) : ℝ) + 1) ≤
        (2 * ((e + D : ℕ) : ℝ) + 3) * (1 + Λ) := by
      have := Real.log_le_sub_one_of_pos
        (show (0 : ℝ) < ((e + D : ℕ) : ℝ) + ((e + D : ℕ) : ℝ) + 1 by positivity)
      nlinarith
    have h_log_eq_hyp_6 : Real.log (((1 : ℕ) : ℝ) + ((1 : ℕ) : ℝ) + 1) ≤
        (2 * ((e + D : ℕ) : ℝ) + 3) * (1 + Λ) := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < ((1 : ℕ) : ℝ) + ((1 : ℕ) : ℝ) + 1 by
        positivity)
      push_cast at this ⊢
      nlinarith
    have h1 : Arithmetic2.artinGaloisDef E₁ ≤ (d : ℝ) * (((e + D : ℕ) : ℝ) + ((e + D : ℕ) : ℝ)) *
        ((C + (2 * ((e + D : ℕ) : ℝ) + 3)) * (1 + Λ)) :=
      h_le_hyp_12758.trans (mul_le_mul_of_nonneg_left (by nlinarith) (by positivity))
    have h2 : Arithmetic2.artinGaloisDef E₂ ≤ (d : ℝ) * (((1 : ℕ) : ℝ) + ((1 : ℕ) : ℝ)) *
        ((C + (2 * ((e + D : ℕ) : ℝ) + 3)) * (1 + Λ)) :=
      h_le_hyp_11418.trans (mul_le_mul_of_nonneg_left (by nlinarith) (by positivity))
    have hG : ((matrixLinearDef_1178 combinatoricsGraphDef_424 a N d : ℕ) : ℝ) = (d : ℝ) *
        (2 * ((e + D : ℕ) : ℝ) + 2) * (C + 2 * ((e + D : ℕ) : ℝ) + 3) := by
      simp only [matrixLinearDef_1178, hS, C, cr]
      push_cast
      ring
    calc Arithmetic2.artinGaloisDef (E₁ * E₂) ≤ Arithmetic2.artinGaloisDef E₁ + Arithmetic2.artinGaloisDef E₂ := log_abs_le_lem_188 _ _
      _ ≤ _ := add_le_add h1 h2
      _ = ((matrixLinearDef_1178 combinatoricsGraphDef_424 a N d : ℕ) : ℝ) * (1 + Λ) := by
        rw [hG]
        push_cast
        ring
  ·
    intro p _ σ h_step_hyp_49208 _ h h_step_hyp_26740 h_log_height_hyp
    set φp : 𝓞 F →+* AlgClosureLoc6 p := wittPrimeDef_8.comp σ
    have h_eq_hyp_6414 : ∀ E : ℤ, E ∣ E₁ * E₂ → (E : AlgClosureLoc6 p) ≠ 0 := fun E hE h0 =>
      h_step_hyp_49208 (((CharP.intCast_eq_zero_iff (AlgClosureLoc6 p) p E).1 h0).trans hE)
    have h_mvpoly_poly_hyp_142 : MvPolynomial.map φp Δ = tensor_liouville_le_lem_2 (wittMvpolyDef_10 σ ArtinGaloisNs1534) (derivative (wittMvpolyDef_10 σ ArtinGaloisNs1534)) := by
      rw [mvpoly_poly_eq_of_witt_lem]
      exact h_step_hyp_53342 (AlgClosureLoc6 p) φp
    have h_mvpoly_poly_hyp_144 : MvPolynomial.map φp Φ = tensor_liouville_le_lem_2 (wittMvpolyDef_10 σ ArtinGaloisNs1534)
        (mvpolyPolyDerivDef_68 (wittMvpolyDef_10 σ ArtinGaloisNs1534) (wittPrimeDef_8 (σ α₁)) (wittPrimeDef_8 (σ β₁)) (h_mvpoly_poly_hyp_52.map
                 (wittPrimeDef_8.comp σ))) := by
      rw [mvpoly_poly_eq_of_witt_lem]
      exact h_step_hyp_46180 (AlgClosureLoc6 p) φp
    rw [← h_mvpoly_poly_hyp_142] at h_step_hyp_26740
    rw [← h_mvpoly_poly_hyp_144] at h_log_height_hyp
    have h_eq_hyp_3082 := h_eq_hyp_5818.map φp
    have h_eq_hyp_5904 := h_step_hyp_21084.map φp
    have hcF : (ExplicitBounds.mvpolyPolyDef_462 (tensor_liouville_le_lem_2 (wittMvpolyPolyDef_48 ArtinGaloisNs1534) (derivative (wittMvpolyPolyDef_48 ArtinGaloisNs1534)))).coeff D ≠
        0 := by
      rwa [← mvpoly_poly_coeff_eq_lem_52 h_eq_hyp_9642]
    have h_mvpoly_poly_hyp_130 : MvPolynomial.eval ![0, 1] (MvPolynomial.map φp Δ) ≠ 0 := by
      rw [mvpoly_poly_coeff_eq_lem_52 h_eq_hyp_3082, ← mvpoly_poly_eq_lem_1586, Polynomial.coeff_map]
      intro h0
      have hr := h_step_hyp_13110 (AlgClosureLoc6 p) φp (h_eq_hyp_6414 E₂ (dvd_mul_left _ _))
      have hz : A₀.map φp = 0 := by
        ext i j
        simp [A₀, h0]
      have hunit : IsUnit (A₀.map (algebraMap (𝓞 F) F)) := by
        rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_unique]
        refine isUnit_iff_ne_zero.2 ?_
        simpa [A₀, ← Polynomial.coeff_map, mvpoly_poly_eq_lem_1586, h_eq_hyp_674] using hcF
      rw [hz, Matrix.rank_zero, Matrix.rank_of_isUnit _ hunit] at hr
      simp at hr
    have h_step_hyp_47410 : ExplicitBounds.mvpolyPolyDef_462 (MvPolynomial.map φp Δ) ≠ 0 := by
      intro h0
      apply h_mvpoly_poly_hyp_130
      rw [mvpoly_poly_coeff_eq_lem_52 h_eq_hyp_3082, h0, Polynomial.coeff_zero]
    have schemes_curves_mem_lem_272 := nat_deg_tot_deg_le_of_mvpoly_poly_lem_26 h_eq_hyp_3082 h_mvpoly_poly_hyp_130 h_step_hyp_26740
    have hD1 := nat_deg_le_lem_80 (e := e)
      ((nat_deg_le_of_mvpoly_poly_lem_2 _).trans h_eq_hyp_3082.totalDegree_le) h_step_hyp_47410
      ((nat_deg_le_of_mvpoly_poly_lem_2 _).trans h_eq_hyp_5904.totalDegree_le) (map_dvd ExplicitBounds.mvpolyPolyDef_462 h_step_hyp_26740)
      (map_dvd ExplicitBounds.mvpolyPolyDef_462 h_log_height_hyp)
    have h_eq_hyp_6110 : A.map φp = matrixCoeffDef_24 e D (ExplicitBounds.mvpolyPolyDef_462 (MvPolynomial.map φp Δ))
        (ExplicitBounds.mvpolyPolyDef_462 (MvPolynomial.map φp Φ)) := by
      rw [matrix_linear_eq_lem_11974, mvpoly_poly_eq_lem_1586, mvpoly_poly_eq_lem_1586]
    have hAF : A.map (algebraMap (𝓞 F) F) = matrixCoeffDef_24 e D
        (ExplicitBounds.mvpolyPolyDef_462 (tensor_liouville_le_lem_2 (wittMvpolyPolyDef_48 ArtinGaloisNs1534) (derivative (wittMvpolyPolyDef_48 ArtinGaloisNs1534))))
        (ExplicitBounds.mvpolyPolyDef_462 (tensor_liouville_le_lem_2 (wittMvpolyPolyDef_48 ArtinGaloisNs1534) (mvpolyPolyDerivDef_68 (wittMvpolyPolyDef_48 ArtinGaloisNs1534) (α₁ : F) (β₁ : F)
          (h_mvpoly_poly_hyp_52.map (algebraMap (𝓞 F) F))))) := by
      rw [matrix_linear_eq_lem_11974, mvpoly_poly_eq_lem_1586, mvpoly_poly_eq_lem_1586, h_eq_hyp_674, h_eq_hyp_8538]
    have h_step_hyp_10828 : ExplicitBounds.mvpolyPolyDef_462 (tensor_liouville_le_lem_2 (wittMvpolyPolyDef_48 ArtinGaloisNs1534) (derivative (wittMvpolyPolyDef_48 ArtinGaloisNs1534))) ≠ 0 :=
      fun h0 => hcF (by rw [h0, Polynomial.coeff_zero])
    have val_fld_5152 := nat_deg_le_lem_130 (e := e)
      (Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
        ((nat_deg_le_of_mvpoly_poly_lem_2 _).trans h_eq_hyp_9642.totalDegree_le) hcF) h_step_hyp_10828
      ((nat_deg_le_of_mvpoly_poly_lem_2 _).trans h_eq_hyp_7800.totalDegree_le)
    have hC := nat_deg_lt_of_tot_deg_lem h_eq_hyp_9642 h_eq_hyp_7800 h_mem_hyp_750.R h_step_hyp_10828
    have hrank := h_step_hyp_56802 (AlgClosureLoc6 p) φp (h_eq_hyp_6414 E₁ (dvd_mul_right _ _))
    rw [h_eq_hyp_6110, hAF] at hrank
    omega

end ExplicitBounds.Curves
