import Proofs.CoreArithmetic.ArtinGaloisNs780AbsLe1476

noncomputable section
namespace Arithmetic2.ArtinGaloisNs780
open Classical Arithmetic2.CoreArithmeticNs2070 Arithmetic2.ArtinGaloisNs304

section
variable {K F : Type} [Field K] [Field F] [Algebra K F]

def la (D : Derivation K F F) (a : Fin 4 → F) (i j : Fin 4) : F := mvpoly_poly_coeff_ne_zero_lem D a i j / (a i * a j)

def IsCoreArithmeticLtPred (D : Derivation K F F) (a : Fin 4 → F) (linear_recurrence_eq_lem_476 : K) (mvpolyPolyDef_720 : Fin 4 → K) (w : Valuation F Γ) : Prop :=
  ∀ i j, w (a i) = norm_le_lem w a → w (a j) = norm_le_lem w a →
    w (la D a i j / algebraMap K F linear_recurrence_eq_lem_476 - algebraMap K F (mvpolyPolyDef_720 j - mvpolyPolyDef_720 i)) < 1
end

def CoreArithmeticNs3856.CoreArithmeticNs20 : Prop := ∀ (K F : Type) [Field K] [Field F] [CharZero F] [Algebra K F] (D : Derivation K F F)
  (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (X : Γ), w 2 < 1 → ArtinGaloisNs1284.CoreArithmeticOneNs D b → ArtinGaloisNs1284.IsCoreArithmeticEqPred w b < 1 →
  (ArtinGaloisNs1284.IsCoreArithmeticEqPred w b * tensor_liouville_eq_lem D w b) ^ 2 ≤ X → ArtinGaloisNs1284.suppCoeffSumDef_2 D w b * tensor_liouville_eq_lem D w b ≤ X → ArtinGaloisNs1284.coreArithmeticDef_458 D w δ b < X →
  ArtinGaloisNs1284.mvpolyPolySumDef_62 D w δ b 2 ^ 2 < X ∧ ArtinGaloisNs1284.suppCoeffSumDef_2 D w b * tensor_liouville_eq_lem D w b < X

def CoreArithmeticNs3856.PolynomialRingsNs244 : Prop := ∀ (K F : Type) [Field K] [Field F] [CharZero F] [Algebra K F] (D : Derivation K F F)
  (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (ζ : F) (X : Γ), w 2 < 1 → ζ ^ 8 = -1 → ArtinGaloisNs1284.CoreArithmeticOneNs D a →
  ArtinGaloisNs1284.CoreArithmeticNs96 D w δ a ζ X → (∀ q, ¬ ArtinGaloisNs1284.IsCoreArithmeticEqPred w (ArtinGaloisNs1284.complex_analytic_eq_lem_4 a ζ q) < 1) ∧ tensor_liouville_eq_lem D w a ^ 2 ≤ X

def CoreArithmeticNs3856.BinaryPolynomial : Prop := ∀ (K F : Type) [Field K] [Field F] [CharZero F] [Algebra K F] (D : Derivation K F F)
  (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (ζ : F) (X : Γ), w 2 < 1 → ζ ^ 8 = -1 → ArtinGaloisNs1284.CoreArithmeticOneNs D a →
  ArtinGaloisNs1284.CoreArithmeticNs96 D w δ a ζ X → (∀ i, w (a i) = norm_le_lem w a) →
  ArtinGaloisNs1284.matrix_linear_ne_zero_lem_760 D w δ a ≤ tensor_liouville_eq_lem D w a ∧ tensor_liouville_eq_lem D w a ^ 2 = X ∧ w ((la D a 0 1 + la D a 2 3) ^ 2) ≤ w 2 * X

def CoreArithmeticNs3856.CoreArithmeticNs3170 : Prop := ∀ (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
  (D : Derivation K F F) (S : CoreArithmeticNs212 2 K F D) (G : Finset F), (0 : F) ∉ G → Nonempty S.Dir →
  ∃ d, ∀ g ∈ G, IsPolynomialRingsIffPred48 (S.w d g) = 0

def CoreArithmeticNs3856.NormStruct16 : Prop := ∀ (K F : Type) [NormedField K] [IsUltrametricDist K] [IsAlgClosed K] [CharZero K]
  [Field F] [Algebra K F] (D : Derivation K F F) (S : CoreArithmeticNs212 2 K F D) (a : Fin 4 → F) (ζ : K) (X : Γ) (linear_recurrence_eq_lem_476 : K),
  ‖(2 : K)‖ = 1 / 2 → ζ ^ 8 = -1 → ArtinGaloisNs1284.CoreArithmeticOneNs D a → ArtinGaloisNs1284.IsArtinGaloisNePred2 K a → FinPlaceDetStruct K S.polynomial_rings_lt_lem_158 → Nonempty S.Dir →
  (∀ d, ArtinGaloisNs1284.CoreArithmeticNs96 D (S.w d) (S.δ d) a (algebraMap K F ζ) X) → S.polynomial_rings_lt_lem_158 (algebraMap K F linear_recurrence_eq_lem_476) ^ 2 = X →
  ∃ mvpolyPolyDef_720 : Fin 4 → K, mvpolyPolyDef_720 3 = 0 ∧ mvpolyPolyDef_720 0 = mvpolyPolyDef_720 1 + mvpolyPolyDef_720 2 ∧ (∀ i, ‖mvpolyPolyDef_720 i‖ ≤ 1) ∧
    IsCoreArithmeticLtPred D a linear_recurrence_eq_lem_476 mvpolyPolyDef_720 S.polynomial_rings_lt_lem_158 ∧ ∀ d, IsCoreArithmeticLtPred D a linear_recurrence_eq_lem_476 mvpolyPolyDef_720 (S.w d)

def CoreArithmeticNs3856.NormStruct32 : Prop := ∀ (K F : Type) [NormedField K] [IsUltrametricDist K] [IsAlgClosed K] [CharZero K]
  [Field F] [Algebra K F] (D : Derivation K F F) (S : CoreArithmeticNs212 2 K F D) (a : Fin 4 → F) (ζ : K) (X : Γ) (linear_recurrence_eq_lem_476 : K)
  (mvpolyPolyDef_720 : Fin 4 → K), ‖(2 : K)‖ = 1 / 2 → ζ ^ 8 = -1 → ArtinGaloisNs1284.CoreArithmeticOneNs D a → ArtinGaloisNs1284.IsArtinGaloisNePred2 K a → FinPlaceDetStruct K S.polynomial_rings_lt_lem_158 →
  Nonempty S.Dir → (∀ d, ArtinGaloisNs1284.CoreArithmeticNs96 D (S.w d) (S.δ d) a (algebraMap K F ζ) X) →
  S.polynomial_rings_lt_lem_158 (algebraMap K F linear_recurrence_eq_lem_476) ^ 2 = X → mvpolyPolyDef_720 3 = 0 → mvpolyPolyDef_720 0 = mvpolyPolyDef_720 1 + mvpolyPolyDef_720 2 → (∀ i, ‖mvpolyPolyDef_720 i‖ ≤ 1) →
  IsCoreArithmeticLtPred D a linear_recurrence_eq_lem_476 mvpolyPolyDef_720 S.polynomial_rings_lt_lem_158 → (∀ d, IsCoreArithmeticLtPred D a linear_recurrence_eq_lem_476 mvpolyPolyDef_720 (S.w d)) →
  (∃ w ∈ PolynomialRingsNs106 K (a 1 / a 3), S.polynomial_rings_lt_lem_158.IsEquiv w) →
  ‖mvpolyPolyDef_720 1‖ = 1 ∧ (∀ i, S.polynomial_rings_lt_lem_158 (a i) = norm_le_lem S.polynomial_rings_lt_lem_158 a) ∧
  (∀ i j, S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D a i j / a 3 ^ 2) ≤ S.polynomial_rings_lt_lem_158 (algebraMap K F (linear_recurrence_eq_lem_476 * mvpolyPolyDef_720 1))) ∧
  S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D a 2 0 / (a 3 ^ 2 * algebraMap K F (linear_recurrence_eq_lem_476 * mvpolyPolyDef_720 1)) - a 0 / a 3 * (a 2 / a 3)) < 1 ∧
  ∀ v : K, v ^ 8 = mvpolyPolyDef_720 2 / mvpolyPolyDef_720 1 → ‖v‖ = 1 ∧ ‖v - 1‖ = 1 ∧
    S.polynomial_rings_lt_lem_158 (a 2 / a 3 - 1 - algebraMap K F v * (1 + a 1 / a 3)) < 1 ∧
    S.polynomial_rings_lt_lem_158 (a 0 / a 3 - a 1 / a 3 - algebraMap K F v * (1 + a 1 / a 3)) < 1

end Arithmetic2.ArtinGaloisNs780
