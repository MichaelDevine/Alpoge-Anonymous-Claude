module
public import Proofs.WittSubspace.WittSubspaceNs38Bounded2
public import Proofs.MatrixLinear.WittSubspaceNs344MatrixLinearCard
public import Proofs.WittSubspace.CoreArithmeticNs1322WittMvpolyPoly
public import Proofs.WittSubspace.WittSubspaceNs344LogLe1324

@[expose] public section

namespace Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs38
open Arithmetic2.WittSubspaceWeightNs10.Core Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42 Arithmetic2.WittSubspaceWeightNs10.CoreArithmeticNs1322 Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs344 Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs344.MatrixLinearNs1812

def polynomialRingsDef_1128 (g : ℕ) : ℕ := 2 * g * g + 1
def polynomialRingsDef_728 (g : ℕ) : ℕ := g * (g * ((2 * g + g * g + 1) * polynomialRingsDef_1128 g) + 1)
def polynomialRingsDef_586 (abs_exists_lem_12 : ℕ → ℕ → ℕ) (g : ℕ) : ℕ := abs_exists_lem_12 (g * g) ((polynomialRingsDef_728 g + polynomialRingsDef_1128 g) * g)
def abs_eq_lem_1468 (g : ℕ) : ℕ := wittSubspaceDef_614 g g (polynomialRingsDef_1128 g) (polynomialRingsDef_728 g) + wittSubspaceDef_828 g g (polynomialRingsDef_1128 g) (polynomialRingsDef_728 g)
def IsCoeffNatDegTotDegLePred (κ g : ℕ) : ℕ := wittSubspaceDef_518 g g (polynomialRingsDef_1128 g) (polynomialRingsDef_728 g) + wittSubspaceDef_762 g g (polynomialRingsDef_1128 g) (polynomialRingsDef_728 g) +
  wittSubspaceDef_560 g g (polynomialRingsDef_1128 g) (polynomialRingsDef_728 g) + g * abs_eq_lem_1468 g + κ
def polynomialRingsDef_582 (κ g m : ℕ) : ℕ :=
  wittSubspaceDef_90 g κ (abs_eq_lem_1468 g) (IsCoeffNatDegTotDegLePred κ g) (m + 1) (matrixLinearDef_436 ((κ + 1) ^ g)) (polynomialRingsDef_728 g) +
    artinGaloisDef_10 ((κ + 1) ^ g) (m + 1) + 3 * ((κ + 1) ^ g * (κ + 1) ^ g) + g * g + g + 3
def IsMvpolyPolyLePred88 (abs_exists_lem_12 : ℕ → ℕ → ℕ) (g m : ℕ) : ℕ := 4 * polynomialRingsDef_582 (polynomialRingsDef_586 abs_exists_lem_12 g) g m ^ 2

theorem polynomial_rings_prop_of_mvpoly_poly_lem_168 {ι : Type} {k Q Q' : ℕ} {J : ℝ} {F : MvPolynomial ι ℤ} (hQ : Q ≤ Q') (h : ArtinGaloisNs60 k Q' J F) : ArtinGaloisNs60 k Q J F :=
  ⟨h.1, fun a => (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hQ) (WittSubspaceNs376.log_le_lem_1324 _)).trans (h.2 a)⟩

theorem polynomial_rings_prop_lem_1162 (hRE : PolynomialRingsNs182) (h_step_hyp_56438 : IsWittMvpolyPolyLePred2) (val_fld_5846 : IsWittMvpolyPolyLePred18) (hSC : IsWittMvpolyPolyLePred50)
    (h_step_hyp_12922 : IsWittMvpolyPolyNeZeroPred2) (h_mem_hyp_3354 : WittSubspaceNs12) (hT : PolynomialRingsNs54) (hSM : MatrixDetLogStruct6) (h3 : IsSubmodulePrimeLePred) (h_step_hyp_25156 : IsMvpolyPolyPrimeLePred6)
    (val_fld_6034 : IsWittSubspaceExistsPred194) (InfPlacePrimeCardStruct : MvpolyPolyCardStruct80) {abs_exists_lem_12 : ℕ → ℕ → ℕ}
    (hE : ∀ S N S' N', S ≤ S' → N ≤ N' → IsMvpolyPolyPrimeExistsPred70 S N (abs_exists_lem_12 S' N')) : PolynomialRingsNs270 (polynomialRingsDef_586 abs_exists_lem_12) (IsMvpolyPolyLePred88 abs_exists_lem_12) := by
  classical
  intro B hB α β σ φ _ _ _ _ _ n k g m hn hk hg
  have matrix_linear_eq_lem_8260 : n ≤ g := by omega
  have convex_measure_eq_lem_6468 : k ≤ g := by omega
  have sg : Fintype.card σ ≤ g := by omega
  have h_step_hyp_5018 : wittSubspaceDef_182 (Fintype.card σ) n ≤ polynomialRingsDef_1128 g := by
    have : n - 1 ≤ g := by omega
    unfold wittSubspaceDef_182 polynomialRingsDef_1128
    gcongr
  generalize hθ : wittSubspaceDef_182 (Fintype.card σ) n = θ at h_step_hyp_5018
  have complex_analytic_eq_lem_432 : k * (k * ((2 * k + n * k + 1) * θ) + 1) ≤ polynomialRingsDef_728 g := by
    unfold polynomialRingsDef_728
    gcongr
  have hA := witt_subspace_prop_of_witt_mvpoly_lem_24 hRE h_step_hyp_56438 val_fld_5846 hSC h_step_hyp_12922 h_mem_hyp_3354 hT (Fintype.card σ) n k (k * (k * ((2 * k + n * k + 1) * θ) + 1))
    (polynomialRingsDef_586 abs_exists_lem_12 g) hn (hE _ _ _ _ (Nat.mul_le_mul sg (by omega)) (by rw [hθ]; gcongr))
  rw [hθ] at hA
  simp only [IsMvpolyPolyLePred88]
  generalize polynomialRingsDef_586 abs_exists_lem_12 g = κ at hA ⊢
  have := card_le_lem_524 σ κ
  let : Fintype (DegStruct σ κ) := Fintype.ofFinite _
  have matrixDef_390 : Fintype.card (DegStruct σ κ) ≤ (κ + 1) ^ g := (card_le_lem_392 σ κ).trans (Nat.pow_le_pow_right κ.succ_pos sg)
  have h_eq_hyp_3736 := Nat.mul_le_mul matrixDef_390 matrixDef_390
  have cM' := matrixDef_390.trans (Nat.le_mul_self _)
  have h_eq_hyp_7096 := Nat.mul_le_mul convex_measure_eq_lem_6468 (by omega : Fintype.card α ≤ g)
  obtain ⟨polynomial_rings_eq_lem_5520, det_ne_zero_fld⟩ : ∃ polynomial_rings_eq_lem_5520, polynomial_rings_eq_lem_5520 = polynomialRingsDef_582 κ g m := ⟨_, rfl⟩
  rw [← det_ne_zero_fld]
  rw [polynomialRingsDef_582] at det_ne_zero_fld
  have sq : 2 * polynomial_rings_eq_lem_5520 ≤ 4 * polynomial_rings_eq_lem_5520 ^ 2 := by nlinarith
  have hC := hB (WittSubspaceNs764 α β σ κ) (PolynomialRingsNs756 β σ κ) (Option φ) n 3 (4 * polynomial_rings_eq_lem_5520 ^ 2)
    (by simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; omega)
    (by simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; omega)
    (by rw [Fintype.card_option]; omega) hn (by omega) (by omega)
  have hM := witt_subspace_eq_lem_2258 hT h3 h_step_hyp_25156 val_fld_6034 InfPlacePrimeCardStruct α β σ φ n k _ κ _ _ (m + 1) _ _ polynomial_rings_eq_lem_5520 _ _ hn hk m.succ_pos hA
    (matrix_linear_prop_of_card_lem_10 hSM σ κ (m + 1) k _ m.succ_pos matrixDef_390) (matrix_linear_prop_lem_1884 (by omega) hC) (by
      generalize k * (k * ((2 * k + n * k + 1) * θ) + 1) = a at complex_analytic_eq_lem_432
      have eg : wittSubspaceDef_614 n k θ a + wittSubspaceDef_828 n k θ a ≤ abs_eq_lem_1468 g := by
        unfold abs_eq_lem_1468 wittSubspaceDef_614 wittSubspaceDef_828
        gcongr
      generalize wittSubspaceDef_614 n k θ a + wittSubspaceDef_828 n k θ a = E at eg
      have dg : wittSubspaceDef_518 n k θ a + wittSubspaceDef_762 n k θ a + wittSubspaceDef_560 n k θ a + k * E + κ ≤ IsCoeffNatDegTotDegLePred κ g := by
        unfold IsCoeffNatDegTotDegLePred wittSubspaceDef_518 wittSubspaceDef_762 wittSubspaceDef_560
        gcongr
      refine le_trans ?_ (show wittSubspaceDef_90 g κ (abs_eq_lem_1468 g) (IsCoeffNatDegTotDegLePred κ g) (m + 1) (matrixLinearDef_436 ((κ + 1) ^ g)) (polynomialRingsDef_728 g) ≤ polynomial_rings_eq_lem_5520
        by omega)
      unfold wittSubspaceDef_90
      gcongr)
  generalize B (4 * polynomial_rings_eq_lem_5520 ^ 2) = T at hM ⊢
  have matrix_linear_mem_of_mvpoly_poly_lem_134 : T * 5 ≤ T * (4 * polynomial_rings_eq_lem_5520 ^ 2) := Nat.mul_le_mul_left T (by omega)
  have hQ : 2 * T + 1 ≤ (T + 1) * (4 * polynomial_rings_eq_lem_5520 ^ 2) := by rw [add_mul]; omega
  intro J z den num e u τ γ M h1 h2 h4 h5 core_arithmetic_eq_lem_23628 h7 h_dvd_hyp_98 h_eq_hyp_32 h_step_hyp_48100 h_step_hyp_13094 h12 h13 h_step_hyp_27294 h_norm_lt_hyp_10
  obtain ⟨H, H0, MatrixLinearNs1188, CoreArithmeticNs1650, MatrixLinearNs2648⟩ := hM J z den num e u τ γ M (le_trans (Nat.cast_le.2 (by rw [add_mul]; omega)) h1) h2 h4
    (polynomial_rings_prop_of_mvpoly_poly_lem_168 hQ h5) (fun l => polynomial_rings_prop_of_mvpoly_poly_lem_168 hQ (core_arithmetic_eq_lem_23628 l)) h7 h_dvd_hyp_98 h_eq_hyp_32 h_step_hyp_48100 h_step_hyp_13094 h12 h13 h_step_hyp_27294 h_norm_lt_hyp_10
  exact ⟨H, H0, MatrixLinearNs1188, polynomial_rings_prop_of_mvpoly_poly_lem_168 m.le_succ CoreArithmeticNs1650, MatrixLinearNs2648⟩

def core_arithmetic_eq_lem_20278 (g : ℕ) : ℕ := wittSubspaceDef_552 g g (ArtinGaloisNs264.bound g g g) g g g g
def polynomialRingsDef_226 (g : ℕ) : ℕ := core_arithmetic_eq_lem_20278 g * (g + 3) + 2 * g * g ^ 2 + (g + 1) * g + 8 * g + 4

theorem polynomial_rings_prop_lem_1814 (hT : PolynomialRingsNs54) (h_step_hyp_378 : IsCardLePred30) (h_step_hyp_46282 : MvpolyPolyCoeffStruct40) (h_le_hyp_3290 : MvpolyPolyInjStruct8) (hCD : LogHeightPadicValPrimeStruct) (h_step_hyp_1424 : CoreArithmeticNs2976)
    (hPR : PadicValLogPrimeStruct) (h_step_hyp_14024 : MvpolyPolyCardStruct80) : IsWittSubspaceEqPred234 polynomialRingsDef_226 := by
  classical
  intro ackermannBound monoAbsDef hM σ ν ζ φ _ _ _ _ n k g m hn hk hg
  have matrix_linear_eq_lem_8260 : n ≤ g := by omega
  have convex_measure_eq_lem_6468 : k ≤ g := by omega
  have c1 : Fintype.card σ ≤ g := by omega
  have c2 : Fintype.card ν ≤ g := by omega
  have matrix_linear_eq_lem_12938 : Fintype.card ζ ≤ g := by omega
  have combinatoricsGraphDef_634 : Fintype.card φ ≤ g := by omega
  have pos : 0 < core_arithmetic_eq_lem_20278 g := Nat.succ_pos _
  have p1 : (Fintype.card φ + 1) * Fintype.card ζ ≤ (g + 1) * g := by gcongr
  have p2 : 2 * n * k ^ 2 ≤ 2 * g * g ^ 2 := by gcongr
  have core_arithmetic_ne_zero_lem_70 : core_arithmetic_eq_lem_20278 g * (Fintype.card σ + Fintype.card ν + Fintype.card ζ + Fintype.card φ + 2) + core_arithmetic_eq_lem_20278 g ≤
      core_arithmetic_eq_lem_20278 g * (g + 3) := by
    rw [← Nat.mul_succ]
    exact Nat.mul_le_mul_left _ (by omega)
  have hP := h_step_hyp_378 h_step_hyp_46282 h_le_hyp_3290 hCD h_step_hyp_1424 hPR h_step_hyp_14024 σ ν ζ φ n k _ (core_arithmetic_eq_lem_20278 g) _ m _ _ hn hk
    (fun _ _ D b bi Q₀ R => ArtinGaloisNs264.artin_galois_exists_of_mvpoly_poly_lem_66 hT h_step_hyp_46282 hn hk D b bi Q₀ R)
    (hM (WittSubspaceNs64 σ ν φ) (CoreArithmeticNs818 ζ φ) (Option σ) φ n (core_arithmetic_eq_lem_20278 g) (polynomialRingsDef_226 g) m hn pos (by
      simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_option, polynomialRingsDef_226]
      omega))
    (by
      unfold core_arithmetic_eq_lem_20278 wittSubspaceDef_552 ArtinGaloisNs264.bound
      gcongr)
  simp only [wittSubspaceDef_570, Function.comp]
  generalize monoAbsDef (polynomialRingsDef_226 g) m = T at hP ⊢
  obtain ⟨S, hS⟩ : ∃ S, S = polynomialRingsDef_226 g := ⟨_, rfl⟩
  rw [← hS] at hP ⊢
  rw [polynomialRingsDef_226] at hS
  have matrix_linear_mem_of_mvpoly_poly_lem_134 : T * 4 ≤ T * S := Nat.mul_le_mul_left T (by omega)
  have hQ : 3 * T + 2 * n * k ^ 2 + 1 ≤ (T + 1) * S := by rw [add_mul]; omega
  intro J t D b bi cls M h1 h2 h3 h4 h5 core_arithmetic_eq_lem_23628 h7 h_dvd_hyp_98
  exact hP J t D b bi cls M (le_trans (Nat.cast_le.2 (by rw [add_mul]; omega)) h1) h2 (polynomial_rings_prop_of_mvpoly_poly_lem_168 hQ h3)
    (fun f w => polynomial_rings_prop_of_mvpoly_poly_lem_168 hQ (h4 f w)) h5 core_arithmetic_eq_lem_23628 h7 fun w =>
      (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hQ) (Real.log_nonneg (le_max_left _ _))).trans (h_dvd_hyp_98 w)

end Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs38
