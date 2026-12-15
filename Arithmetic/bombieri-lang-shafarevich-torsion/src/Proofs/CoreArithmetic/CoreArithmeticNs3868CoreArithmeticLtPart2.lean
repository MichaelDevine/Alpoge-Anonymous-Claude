module
public import Proofs.PolynomialRings.CoreArithmeticNs3868PolynomialRingsExists
public import Proofs.PolynomialRings.CoreArithmeticNs3868MatrixDerivInj
public import Proofs.PolynomialRings.CoreArithmeticNs3868MvpolyPolyMatrix
public import Proofs.CoreArithmetic.AbelianHeightsCoreArithmetic574

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights.CoreArithmeticNs3868

def IsCoreArithmeticLtPred82 : Prop :=
  IsMatrixLtPred48 → IsMatrixNeZeroPred4 → IsMatrixExistsPred10 → IsMatrixExistsPred238 →
    IsMatrixExistsPred118 →
    ∀ (k : ℕ → ℕ) (m : ℕ → ℕ → ℕ → ℕ), IsMvpolyPolyMatrixExistsPred164 k → IsMvpolyPolyMatrixEqZeroPred6 m →
      ∀ g M : ℕ, 0 < M → 2 * m g 2 (k g) ∣ M → IsMatrixExistsPred134 g M

def IsCoreArithmeticLtPred44 : Prop :=
  IsMatrixNeZeroPred4 → IsMatrixExistsPred188 → IsMatrixExistsPred64 →
    ∀ g K₁ K₂ K₃ : ℕ, (∀ M : ℕ, 0 < M → 2 * K₁ ∣ M → IsMatrixExistsPred134 g M) →
      IsMatrixExistsPred194 g 2 K₂ → IsMatrixDetLtPred4 g K₃ →
      ∀ M : ℕ, 0 < M → 2 * K₁ * K₂ * K₃ ∣ M → IsMatrixEqPred14 g M

def IsCoreArithmeticLtPred78 : Prop :=
  IsMatrixExistsPred188 → IsMatrixExistsPred64 →
    ∀ g K K₂ : ℕ, (∀ M : ℕ, 0 < M → 2 * K ∣ M → IsMatrixExistsPred134 g M) →
      IsContMatrixAbsExistsPred g 2 K₂ →
      ∀ M : ℕ, 0 < M → 2 * K * K₂ ∣ M → IsMatrixEventuallyPred4 g M

def coreArithmeticDef_1826 (k : ℕ → ℕ) (m : ℕ → ℕ → ℕ → ℕ) (SchemesCurvesNs922 B B' IsIdealMemPred2 coreArithmeticDef_2592 CoreArithmeticNs3500 h_step_hyp_24636 : ℕ → ℕ) (g : ℕ) : ℕ :=
  4 * polynomialRingsDef_924 (polynomialRingsDef_158 SchemesCurvesNs922 B B') (polynomialRingsDef_416 k m fun _ N => 2 * N) g *
    (2 * max (B g) 1) * (2 * m g 2 (k g) * 4 * coreArithmeticDef_2592 g) *
    (4 * max (B' g) 1 * (2 * m g 2 (k g) * IsIdealMemPred2 g)) * polynomialRingsDef_158 SchemesCurvesNs922 B B' g * CoreArithmeticNs3500 g * h_step_hyp_24636 g

theorem core_arithmetic_prop_lem_3976
    (h_step_hyp_17258 : IsCoreArithmeticLtPred82) (h_step_hyp_11304 : IsCoreArithmeticLtPred44)
    (h_step_hyp_42690 : IsCoreArithmeticLtPred78) (h_step_hyp_27046 : IsPolynomialRingsEqPred516)
    (h_step_hyp_59148 : IsPolynomialRingsLtPred28) (h_step_hyp_2954 : IsPolynomialRingsLePred2)
    (h_step_hyp_33896 : IsPolynomialRingsLePred106) (h_step_hyp_30484 : IsPolynomialRingsLtPred142)
    (h_step_hyp_58682 : IsPolynomialRingsLtPred128) (h_step_hyp_48398 : IsPolynomialRingsLePred108)
    (h_step_hyp_16468 : IsPolynomialRingsEqPred74) (h_step_hyp_29960 : IsPolynomialRingsLtPred48)
    (h_step_hyp_44790 : IsPolynomialRingsLtPred60) (h_step_hyp_30024 : IsPolynomialRingsLtPred132)
    (h_step_hyp_61954 : IsPolynomialRingsLtPred2) (h_step_hyp_39652 : IsPolynomialRingsLtPred10)
    (h_step_hyp_54606 : IsPolynomialRingsLtPred) (h_step_hyp_25346 : IsPolynomialRingsLePred94)
    (h_step_hyp_36374 : IsPolynomialRingsLtPred98) (h_step_hyp_21000 : IsPolynomialRingsLtPred24)
    (h_step_hyp_60930 : IsPolynomialRingsLtPred146)
    (hBD : IsMvpolyPolyWeightedHomogExistsPred6) (h_step_hyp_17834 : IsMatrixExistsPred238) (h_step_hyp_26088 : IsMatrixExistsPred10)
    (h_le_hyp_5604 : IsMatrixNeZeroPred4) (h_step_hyp_60528 : IsLinIndepMatrixDerivLtPred)
    {k : ℕ → ℕ} (hk : IsMvpolyPolyMatrixExistsPred164 k) {m : ℕ → ℕ → ℕ → ℕ}
    (hm : IsMvpolyPolyMatrixEqZeroPred6 m) {SchemesCurvesNs922 : ℕ → ℕ}
    (h_step_hyp_39566 : ∀ g, 0 < SchemesCurvesNs922 g ∧ ∀ M : ℕ, 0 < M → SchemesCurvesNs922 g ∣ M → IsMatrixExistsPred184 g M)
    {c : ℕ → ℝ} (hc : IsPolynomialRingsLtPred88 c) {B B' : ℕ → ℕ}
    (hB : ∀ g M : ℕ, B g ≤ M → IsMatrixExistsPred88 g (c g) M)
    (hB' : ∀ g M : ℕ, B' g ≤ M → IsMatrixExpNormExistsPred2 g (c g) M) {IsIdealMemPred2 : ℕ → ℕ}
    (witt_subspace_eq_lem_1574 : ∀ g, 0 < IsIdealMemPred2 g ∧ IsContMatrixAbsExistsPred g 2 (IsIdealMemPred2 g)) {coreArithmeticDef_2592 : ℕ → ℕ}
    (hKs : ∀ g, 0 < coreArithmeticDef_2592 g ∧ IsMatrixDetLtPred4 g (coreArithmeticDef_2592 g)) {CoreArithmeticNs3500 : ℕ → ℕ}
    (h_lt_hyp_576 : ∀ g, 0 < CoreArithmeticNs3500 g ∧ ∀ M : ℕ, 0 < M → CoreArithmeticNs3500 g ∣ M → IsMvpolyPolyIdealExistsPred6 g M)
    {h_step_hyp_24636 : ℕ → ℕ} {D : ℕ → ℕ → ℕ} (h_step_hyp_10350 : IsPolynomialRingsLtPred38 h_step_hyp_24636 D) :
    IsArtinGaloisLtPred34 (coreArithmeticDef_1826 k m SchemesCurvesNs922 B B' IsIdealMemPred2 coreArithmeticDef_2592 CoreArithmeticNs3500 h_step_hyp_24636) D := by
  have hχ : IsMatrixExistsPred114 := core_arithmetic_eq_lem_3090
  have h_step_hyp_48964 : IsMvpolyPolyFinrankExistsPred114 := matrix_linear_ne_zero_lem_318
  have hprime : IsMatrixPrimeEqPred := complex_analytic_eq_lem_132 matrix_linear_eq_lem_6734
  have h_step_hyp_28724 : IsMvpolyPolyMatrixExistsPred126 := matrix_linear_eq_lem_5516 matrix_linear_eq_lem_6734
    core_arithmetic_eq_lem_23976 h_step_hyp_60528 h_step_hyp_48964
  have h_step_hyp_40704 : IsMatrixExistsPred188 := core_arithmetic_eq_lem_8680 h_step_hyp_17834 h_le_hyp_5604
  have val_fld_1540 : IsMatrixExistsPred64 := core_arithmetic_eq_lem_1334 h_le_hyp_5604
  have h_eq_hyp_1298 : IsMatrixExistsPred100 := core_arithmetic_lt_lem_910
    matrix_linear_eq_lem_3716 h_le_hyp_5604 h_step_hyp_17834 core_arithmetic_eq_lem_23976
    convex_measure_eq_lem_4632
  have hJ2 : IsMatrixExistsPred118 :=
    core_arithmetic_eq_lem_4920 core_arithmetic_eq_lem_23976 h_le_hyp_5604 h_eq_hyp_1298
  have hU : ∀ g : ℕ, IsMatrixHasSumNormNeZeroPred g :=
    matrix_linear_eq_lem_2120 fourier_eq_lem
  have h_step_hyp_15808 := h_step_hyp_48398 h_step_hyp_2954 h_step_hyp_33896 h_step_hyp_30484 (matrix_linear_eq_lem_10458 hBD) SchemesCurvesNs922 B B' c h_step_hyp_39566 hc hB hB'
  have hm0 : ∀ g, 0 < m g 2 (k g) := fun g => (hm g 2 (k g) two_pos (dvd_refl 2) (hk g).1).1
  have h_step_hyp_50286 : IsPolynomialRingsLtPred108 (polynomialRingsDef_416 k m fun _ N => 2 * N) := fun g =>
    ⟨Nat.lcm_pos (by have := hm0 g; positivity) (by norm_num), fun M hM hd =>
      h_step_hyp_59148 core_arithmetic_eq_lem_6226 h_le_hyp_5604 h_step_hyp_26088 h_step_hyp_17834 hJ2 val_fld_1540 k m (fun _ N => 2 * N) hk hm
        h_step_hyp_27046 g M hM ((Nat.dvd_lcm_left _ _).trans hd) ((Nat.dvd_lcm_right _ _).trans hd)⟩
  have hconj := h_step_hyp_16468 h_step_hyp_58682 hprime h_step_hyp_28724 h_le_hyp_5604 _ _ h_step_hyp_15808 h_step_hyp_50286
  have h_step_hyp_10666 : ∀ (g M : ℕ) (hM : 0 < M), IsMvpolyPolyMatrixMemPred2 g M hM := fun g M hM =>
    matrix_linear_eq_lem_4230 g M hM
      (matrix_linear_eq_lem_10430 g M hM (matrix_supp_coeff_mem_lem (g := g) (M := M))
        (abs_eq_lem_1408 g M) (hU g) (polynomial_rings_prop_lem_1868 g M hM))
  intro g
  have polynomial_rings_eq_lem_496 : 0 < polynomialRingsDef_158 SchemesCurvesNs922 B B' g := by
    unfold polynomialRingsDef_158; have := (h_step_hyp_39566 g).1; positivity
  have hs0 : 0 < polynomialRingsDef_416 k m (fun _ N => 2 * N) g :=
    Nat.lcm_pos (by have := hm0 g; positivity) (by norm_num)
  have hc0 : 0 < polynomialRingsDef_924 (polynomialRingsDef_158 SchemesCurvesNs922 B B') (polynomialRingsDef_416 k m fun _ N => 2 * N) g := by
    unfold polynomialRingsDef_924; exact Nat.mul_pos two_pos (Nat.lcm_pos four_pos (Nat.lcm_pos polynomial_rings_eq_lem_496 hs0))
  refine ⟨?_, fun M hM hd => ?_⟩
  · unfold coreArithmeticDef_1826
    have := hm0 g; have := (witt_subspace_eq_lem_1574 g).1; have := (hKs g).1; have := (h_lt_hyp_576 g).1; have := (h_step_hyp_10350 g).1
    positivity
  set PolynomialRingsNs2010 := polynomialRingsDef_924 (polynomialRingsDef_158 SchemesCurvesNs922 B B') (polynomialRingsDef_416 k m fun _ N => 2 * N) g
  set MatrixLinearNs380 := polynomialRingsDef_158 SchemesCurvesNs922 B B' g with h_step_hyp_20050
  set Z := 2 * max (B g) 1
  set W := 2 * m g 2 (k g) * 4 * coreArithmeticDef_2592 g
  set P := 4 * max (B' g) 1 * (2 * m g 2 (k g) * IsIdealMemPred2 g)
  have hd' : 4 * PolynomialRingsNs2010 * Z * W * P * MatrixLinearNs380 * CoreArithmeticNs3500 g * h_step_hyp_24636 g ∣ M := hd
  have h4 : 4 ∣ M := dvd_trans ⟨PolynomialRingsNs2010 * Z * W * P * MatrixLinearNs380 * CoreArithmeticNs3500 g * h_step_hyp_24636 g, by ring⟩ hd'
  have hLc : PolynomialRingsNs2010 ∣ M := dvd_trans ⟨4 * Z * W * P * MatrixLinearNs380 * CoreArithmeticNs3500 g * h_step_hyp_24636 g, by ring⟩ hd'
  have IsConvexMeasureExistsPred82 : Z ∣ M := dvd_trans ⟨4 * PolynomialRingsNs2010 * W * P * MatrixLinearNs380 * CoreArithmeticNs3500 g * h_step_hyp_24636 g, by ring⟩ hd'
  have hW : W ∣ M := dvd_trans ⟨4 * PolynomialRingsNs2010 * Z * P * MatrixLinearNs380 * CoreArithmeticNs3500 g * h_step_hyp_24636 g, by ring⟩ hd'
  have hP : P ∣ M := dvd_trans ⟨4 * PolynomialRingsNs2010 * Z * W * MatrixLinearNs380 * CoreArithmeticNs3500 g * h_step_hyp_24636 g, by ring⟩ hd'
  have h_ne_zero_hyp_1758 : MatrixLinearNs380 ∣ M := dvd_trans ⟨4 * PolynomialRingsNs2010 * Z * W * P * CoreArithmeticNs3500 g * h_step_hyp_24636 g, by ring⟩ hd'
  have h_dvd_hyp_176 : CoreArithmeticNs3500 g ∣ M := dvd_trans ⟨4 * PolynomialRingsNs2010 * Z * W * P * MatrixLinearNs380 * h_step_hyp_24636 g, by ring⟩ hd'
  have h_dvd_hyp_126 : h_step_hyp_24636 g ∣ M := dvd_trans ⟨4 * PolynomialRingsNs2010 * Z * W * P * MatrixLinearNs380 * CoreArithmeticNs3500 g, by ring⟩ hd'
  have h_dvd_hyp_138 : SchemesCurvesNs922 g ∣ M :=
    dvd_trans ⟨2 * max (B g) 1 * (4 * max (B' g) 1), by rw [h_step_hyp_20050]; unfold polynomialRingsDef_158; ring⟩ h_ne_zero_hyp_1758
  have h_le_hyp_7388 : B' g ≤ M := by
    have h1 : 4 * max (B' g) 1 ∣ M := dvd_trans ⟨2 * m g 2 (k g) * IsIdealMemPred2 g, by ring⟩ hP
    have h2 := Nat.le_of_dvd hM h1
    have h3 := le_max_left (B' g) 1
    omega
  have h_step_hyp_34628 : ∀ M' : ℕ, 0 < M' → 2 * m g 2 (k g) ∣ M' → IsMatrixExistsPred134 g M' :=
    h_step_hyp_17258 core_arithmetic_eq_lem_6226 h_le_hyp_5604 h_step_hyp_26088 h_step_hyp_17834 hJ2 k m hk hm g
  have h_step_hyp_48732 : IsMatrixExistsPred194 g 2 4 := fun M' h0 h1 h2 =>
    (h_step_hyp_27046 g 2 le_rfl).2 M' h0 h1 h2
  have h_step_hyp_20038 : IsMatrixExistsPred184 g M := (h_step_hyp_39566 g).2 M hM h_dvd_hyp_138
  have h_step_hyp_364 : IsMatrixExistsPred18 g M :=
    h_step_hyp_2954 matrix_linear_eq_lem_14128 core_arithmetic_eq_lem_8582 matrix_linear_eq_lem_914
      g (c g) (B g) (hc g).1 (hc g).2 (hB g) M hM IsConvexMeasureExistsPred82
  have h_step_hyp_61778 : IsPolynomialRingsExistsPred210 g M := (h_step_hyp_15808 g).2 M hM h_ne_zero_hyp_1758
  have h_step_hyp_34792 : IsMatrixEqPred14 g M :=
    h_step_hyp_11304 h_le_hyp_5604 h_step_hyp_40704 val_fld_1540 g (m g 2 (k g)) 4 (coreArithmeticDef_2592 g) h_step_hyp_34628 h_step_hyp_48732 (hKs g).2 M hM hW
  have h_step_hyp_28420 : IsMatrixEventuallyPred4 g M :=
    h_step_hyp_42690 h_step_hyp_40704 val_fld_1540 g (m g 2 (k g)) (IsIdealMemPred2 g) h_step_hyp_34628 (witt_subspace_eq_lem_1574 g).2 M hM
      (dvd_trans ⟨4 * max (B' g) 1, by ring⟩ hP)
  have hbdd : IsCompactMatrixExistsPred2 g M :=
    h_step_hyp_25346 cont_matrix_abs_eq_lem_8 core_arithmetic_exists_lem_1232 h_le_hyp_5604 g (c g)
      (hc g).1 (hc g).2 (B' g) (fun M' h => hB' g M' h) M hM h4 h_le_hyp_7388
  have h_step_hyp_47996 : IsMatrixExistsPred36 g M :=
    h_step_hyp_54606 cont_matrix_abs_eq_lem_8 g M hM hbdd h_step_hyp_28420
  have hwc : IsContEqPred4 g M :=
    h_step_hyp_21000 matrix_linear_eq_lem_914 g M hM h_step_hyp_34792 h_step_hyp_61778 h_step_hyp_47996
  have h_step_hyp_35612 : IsMatrixDerivInjExistsPred2 g M := h_step_hyp_61954 matrix_linear_eq_lem_914 g M hM h_step_hyp_20038 h_step_hyp_364
  have hcov : IsMatrixExistsPred14 g M := h_step_hyp_39652 hχ g M hM h4 h_step_hyp_61778 h_step_hyp_47996
  have hgp : IsMvpolyPolyMatrixExistsPred26 g M := h_step_hyp_30024 hχ matrix_mem_lem_56
    (polynomial_rings_exists_lem_604 prime_eq_lem_94
      prime_eq_lem_126 polynomial_rings_eq_lem_5452 cont_deriv_eq_lem_14
      polynomial_rings_eq_lem_3862
      (polynomial_rings_eq_lem_4754 polynomial_rings_eq_lem_134
        (polynomial_rings_prop_lem_114 convex_measure_eq_lem_4572
          polynomial_rings_eq_lem_1594))
      abs_eq_lem_844 deriv_eq_lem_482) g M hM h4 h_step_hyp_35612 hcov
  obtain ⟨hD0, hden⟩ := (h_step_hyp_10350 g).2 M hM h_dvd_hyp_126
  have h_step_hyp_29346 : IsMvpolyPolyMatrixExistsPred94 g M := fun I => by
    obtain ⟨q, hq, -, hrel⟩ := hden I
    exact ⟨q, hq, hrel⟩
  have h_step_hyp_38336 : IsMvpolyPolyMatrixExistsPred158 g M :=
    h_step_hyp_36374 (polynomial_rings_eq_lem_5282
        (polynomial_rings_eq_lem_2096 polynomial_rings_eq_lem_364))
      mvpoly_poly_irred_eq_lem_2 matrix_mem_lem_56 core_arithmetic_eq_lem_16514
      matrix_linear_eq_lem_6734 polynomial_rings_eq_lem_954 hχ g M hM h4 h_step_hyp_29346 h_step_hyp_34792 hwc hgp
  have h_step_hyp_19806 : IsMvpolyPolyMatrixExistsPred40 g M :=
    h_step_hyp_29960 (fun g M => matrix_linear_prop_lem_1298
      (matrix_supp_coeff_mem_lem (g := g) (M := M)) (abs_eq_lem_1408 g M) (hU g))
      g M hM h_step_hyp_38336
  have submodule_le_lem_172 : IsMvpolyPolyMatrixExistsPred110 g M hM :=
    h_step_hyp_44790 h_step_hyp_10666 (artin_galois_eq_lem_7504 artin_galois_eq_lem_10528)
      (coeff_eq_lem_282
        (complex_analytic_eq_lem_1032 matrix_linear_eq_lem_6734 convex_measure_eq_lem_4448)
        matrix_linear_eq_lem_11114 matrix_linear_eq_lem_6734)
      (matrix_linear_eq_lem_2382 h_step_hyp_28724) core_arithmetic_eq_lem_16514 core_arithmetic_le_lem_4582
      core_arithmetic_eq_lem_11892 polynomial_rings_lt_lem_116 hχ g M hM h4 h_step_hyp_19806 ((h_lt_hyp_576 g).2 M hM h_dvd_hyp_176) h_step_hyp_364
  have h_step_hyp_47926 : IsMvpolyPolyMatrixExistsPred22 g M hM (D g M) :=
    witt_subspace_eq_lem_1770 schemes_curves_eq_lem_2950 schemes_curves_eq_lem_3534
      schemes_curves_eq_lem_2554 schemes_curves_eq_lem_3516 artin_galois_eq_lem_6092 polynomial_rings_eq_lem_3636
      polynomial_rings_eq_lem_5842 hχ g M hM (D g M) h4 (h_step_hyp_60930 g M (D g M) hD0 hden)
  exact ⟨hD0, finrank_eq_lem_204 core_arithmetic_eq_lem_11892 core_arithmetic_eq_lem_18086
    core_arithmetic_eq_lem_6294 core_arithmetic_eq_lem_24476 g M hM (D g M)
    (polynomial_rings_eq_lem_6838 core_arithmetic_eq_lem_11892 polynomial_rings_lt_lem_116 g M hM
      ((hconj g).2 M hM hLc)) submodule_le_lem_172 h_step_hyp_47926⟩

theorem core_arithmetic_prop_lem_3366 {L : ℕ → ℕ} {N : ℕ → ℕ → ℕ}
    (h : IsArtinGaloisLtPred34 L N) : IsPolynomialRingsExistsPred408 := fun g =>
  ⟨L g, (h g).1, fun M hM hd => ⟨N g M, ((h g).2 M hM hd).1, ((h g).2 M hM hd).2⟩⟩

end Arithmetic2.AbelianHeights.CoreArithmeticNs3868
