module
public import Proofs.MatrixLinear.CoreArithmeticNs3868MatrixDetProd
public import Proofs.CoreArithmetic.AbelianHeightsCoreArithmeticEqPart64
public import Proofs.PolynomialRings.CoreArithmeticNs3868MatrixEqPred14

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights.CoreArithmeticNs3868

theorem core_arithmetic_prop_lem_2114 {c : ℕ → ℝ} (h : IsMatrixDetExistsPred24 c) :
    IsMatrixDetExistsPred42 := fun g => ⟨c g, h g⟩

theorem core_arithmetic_eq_lem_8910 {c : ℕ → ℝ} (h : IsPolynomialRingsLtPred88 c) : IsMatrixExistsPred182 :=
  fun g => ⟨c g, h g⟩

theorem core_arithmetic_prop_lem_2084 {M₁ : ℕ → ℝ → ℕ}
    (h : IsMatrixExistsPred250 M₁) : IsMatrixExistsPred162 :=
  fun g c hc => ⟨M₁ g c, h g c hc⟩

theorem core_arithmetic_prop_lem_876 {L : ℕ → ℕ} (h : IsMatrixExistsPred254 L) :
    IsMatrixExistsPred60 := fun g => ⟨L g, h g⟩

theorem core_arithmetic_prop_lem_3436 {M₁ : ℕ → ℝ → ℕ} (h : IsMatrixExpNormExistsPred8 M₁) :
    IsMatrixExpNormExistsPred6 := fun g c hc => ⟨M₁ g c, h g c hc⟩

theorem core_arithmetic_prop_lem_2106 {L : ℕ → ℕ} (h : IsMatrixLinearExistsPred142 L) :
    IsPolynomialRingsExistsPred450 := fun g => ⟨L g, h g⟩

theorem core_arithmetic_eq_lem_22890 {L : ℕ → ℕ} (h : IsMatrixLinearExistsPred302 L) : IsMatrixLinearExistsPred200 :=
  fun g => ⟨L g, h g⟩

theorem core_arithmetic_prop_lem_1642 {L : ℕ → ℕ} (h : IsMatrixLinearExistsPred390 L) :
    IsPolynomialRingsExistsPred148 := fun g => ⟨L g, h g⟩

theorem core_arithmetic_prop_lem_1630 {L : ℕ → ℕ} (h : IsMatrixLinearExistsPred38 L) :
    IsPolynomialRingsExistsPred222 := fun g => ⟨L g, h g⟩

theorem core_arithmetic_prop_lem_1562 {L : ℕ → ℕ} (h : IsMvpolyPolyExistsPred128 L) :
    IsMvpolyPolyExistsPred244 := fun g => ⟨L g, h g⟩

theorem core_arithmetic_prop_lem_2452 {K : ℕ → ℝ → ℝ} (h : IsMatrixExpAbsNeZeroPred K) :
    IsMatrixExpAbsExistsPred := fun g c hc => ⟨K g c, h g c hc⟩

theorem core_arithmetic_prop_lem_3968 {N₀ : ℕ → ℝ → ℕ} (h : IsMatrixLePred30 N₀) :
    IsMatrixExistsPred252 := fun g c hc => ⟨N₀ g c, h g c hc⟩

theorem core_arithmetic_prop_lem_1216 {N₀ : ℕ → ℕ} (h : IsMatrixLePred16 N₀) :
    IsMatrixExistsPred124 := fun g => ⟨N₀ g, h g⟩

def coreArithmeticDef_764 (g : ℕ) : ℝ :=
  min (matrixLinearDef_1024 matrixLinearDef_464 g) (1 / 2)

def coreArithmeticDef_1654 (g : ℕ) : ℕ :=
  2 * max (expCardDef g (coreArithmeticDef_764 g)) 1

def coreArithmeticDef_258 (g : ℕ) : ℕ :=
  2 * max (matrixLinearDef_234 g (coreArithmeticDef_764 g)) 1

def coreArithmeticDef_1688 (g : ℕ) : ℕ :=
  coreArithmeticDef_1654 g * coreArithmeticDef_258 g

def coreArithmeticDef_1022 (g : ℕ) : ℕ :=
  max (⌈2 * matrixLinearDef_1340 g (coreArithmeticDef_764 g)⌉₊ + 1) 1

theorem core_arithmetic_prop_lem_690 (hH : IsMatrixLinearEqPred392) (hM : IsMatrixLinearEqPred776)
    (hS : IsMatrixLinearEqPred580) : IsPolynomialRingsLtPred88 coreArithmeticDef_764 :=
  hS _ matrix_linear_eq_lem_14128 (hM _ hH) abs_eq_lem_774

theorem core_arithmetic_prop_lem_2370 (hH : IsMatrixLinearEqPred392)
    (hM : IsMatrixLinearEqPred776) (hS : IsMatrixLinearEqPred580)
    (hR : IsMatrixLinearEqPred1088) (hF : IsMatrixLinearEqPred1752) :
    IsMatrixExistsPred254 coreArithmeticDef_1654 :=
  hF coreArithmeticDef_764 expCardDef matrix_linear_eq_lem_14128
    (core_arithmetic_prop_lem_690 hH hM hS) hR
    (abs_eq_lem_1252 matrix_linear_eq_lem_14128
      (abs_eq_lem_1322 matrix_linear_eq_lem_14128 matrix_linear_eq_lem_4170
        torus_fourier_eq_lem_40 convex_measure_eq_lem_7588) matrix_linear_eq_lem_9744)

theorem core_arithmetic_prop_lem_3866 (hH : IsMatrixLinearEqPred392)
    (hM : IsMatrixLinearEqPred776) (hS : IsMatrixLinearEqPred580) (hD : IsMatrixLinearEqPred310)
    (hC : IsMatrixLinearEqPred60) : IsMatrixLinearExistsPred142 coreArithmeticDef_258 :=
  hC coreArithmeticDef_764 matrixLinearDef_234 matrix_linear_eq_lem_14128 (core_arithmetic_prop_lem_690 hH hM hS)
    (abs_eq_lem_1322 matrix_linear_eq_lem_14128 matrix_linear_eq_lem_4170
      torus_fourier_eq_lem_40 convex_measure_eq_lem_7588) matrix_linear_eq_lem_9744 hD

theorem core_arithmetic_prop_lem_1278 (h_step_hyp_26526 : IsMvpolyPolyExistsPred196) (hH : IsMatrixLinearEqPred392)
    (hM : IsMatrixLinearEqPred776) (hS : IsMatrixLinearEqPred580)
    (hR : IsMatrixLinearEqPred1088) (hF : IsMatrixLinearEqPred1752)
    (hD : IsMatrixLinearEqPred310) (hC : IsMatrixLinearEqPred60) (hI : IsMatrixLinearEqPred1094) :
    IsMatrixLinearExistsPred302 coreArithmeticDef_1688 :=
  hI _ _ (mvpoly_poly_mem_lem_70 matrix_linear_eq_lem_9744) h_step_hyp_26526
    (core_arithmetic_prop_lem_2370 hH hM hS hR hF) matrix_linear_eq_lem_9744
    (core_arithmetic_prop_lem_3866 hH hM hS hD hC) prime_eq_lem_94
    polynomial_rings_eq_lem_5800
    (combinatorics_graph_eq_lem_1624 abs_ne_zero_lem_50 polynomial_rings_eq_lem_548)
    linear_recurrence_eq_lem_178

theorem core_arithmetic_prop_lem_3608 (hH : IsMatrixLinearEqPred392) (hM : IsMatrixLinearEqPred776)
    (hS : IsMatrixLinearEqPred580) (hK : IsMatrixLinearEqPred1152)
    (hP : IsMatrixLinearEqPred342) (hT : IsMatrixLinearEqPred970) :
    IsMatrixLePred16 coreArithmeticDef_1022 :=
  hT coreArithmeticDef_764 _ matrix_linear_eq_lem_14128 (core_arithmetic_prop_lem_690 hH hM hS)
    (hP _ matrix_linear_eq_lem_4170 torus_fourier_eq_lem_40 matrix_linear_eq_lem_6096 hK)
    matrix_linear_eq_lem_292

end Arithmetic2.AbelianHeights.CoreArithmeticNs3868
