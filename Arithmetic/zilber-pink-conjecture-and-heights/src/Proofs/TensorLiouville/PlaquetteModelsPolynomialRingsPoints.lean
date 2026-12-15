module

public import Proofs.TensorLiouville.PlaquetteModelsTensorLiouville152Part2
public import Proofs.TensorLiouville.PlaquetteModelsTensorLiouvillePred12Part2
public import Proofs.CoreArithmetic.PlaquetteModelsCoreArithmeticNs2764Part2
public import Proofs.CoreArithmetic.PlaquetteModelsCoreArithmeticNs198Part2

@[expose] public section

namespace PlacedTensorLiouville.PlaquetteModels
open Finset CombinatoricsGraphNs1028 Classical
open TensorSpectrum (BitHypercube)
open W (F)
open Comp (LinearRecurrenceNs152 matrixDef_726 normDef_18 abs_le_lem_134 sum_lt_lem_102 inj_eq_lem_192 inj_sum_eq_lem_4)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

structure PolynomialRingsPointsNs where
  (a e K n₀ cp : ℕ)
structure TensorLiouvilleStruct10 where
  (e' x C C₂ C₃ n₀ β K : ℕ)

structure CombinatoricsGraphNs where
  (T' l H π b q CombinatoricsGraphNs470 ArtinGaloisNs2632 matrix_linear_prop_lem_860 k₀ W₀ T₂ l₂ y : ℕ)
  (I₁ Co IsArtinGaloisExistsPred436 no γ₁ val_fld_2772 σ₁ q₁ I₂ MatrixLinearNs356 val_fld_4370 core_arithmetic_eq_lem_18448 γ₂ prop_fld_1892 σ₂ σ₃ : ℕ)
  (D₁ D s Δ h h₀ val_fld_5096 val_fld_4052 val_fld_6396 val_fld_5202 Λ CoreArithmeticNs632 x₂ d IsCoreArithmeticLePred110 W₃ : ℕ)
  (v₀ v lam z kt C₀ C₀' n wittSubspaceDef_1026 c₁ c c₂ g m₁ m₃ matrix_det_ne_zero_of_lin_indep_lem_4 w coreArithmeticDef_2286 : ℕ)
  matrix_linear_le_lem_2436 : 0 < D

namespace CombinatoricsGraphNs
variable (k : PolynomialRingsPointsNs) (linear_recurrence_eq_lem_844 : TensorLiouvilleStruct10) (P : CombinatoricsGraphNs)
abbrev T := P.T' + (P.l + 1)
abbrev IsMatrixLinearExistsPred280 := Fin P.W₀ × BitHypercube (P.T₂ + P.l₂)
abbrev tensorLiouvilleDef_64 := ArtinGaloisNs144 (k.a * P.I₁ + 1) (k.a * P.I₁ + 1) P.γ₁ P.val_fld_2772 (P.l + 1) (0 + k.a + 1)
abbrev tensorLiouvilleDef_178 := coreArithmeticDef_816 (k.a * P.I₁ + 1) (k.a * P.I₁ + 1)
abbrev tensorLiouvilleDef_78 := P.tensorLiouvilleDef_64 k ⊕ P.tensorLiouvilleDef_178 k × BitHypercube (P.l + 1)
abbrev α := 0 + k.K * P.no
abbrev tensorLiouvilleDef_142 := ArtinGaloisNs144 (k.a * P.I₂ + 1) (k.a * P.I₂ + 1) P.γ₂ P.prop_fld_1892 P.l₂ (P.α k + k.a + 1) ⊕
  coreArithmeticDef_816 (k.a * P.I₂ + 1) (k.a * P.I₂ + 1) × BitHypercube P.l₂
abbrev tensorLiouvilleDef_52 (ε : BitHypercube P.T' × BitHypercube (P.l + 1) ≃+ BitHypercube P.T)
    (ψ : (BitHypercube P.T × Fin (P.H + 1) × Fin P.π → Fin P.b → F) → BitHypercube P.T × Fin (P.H + 1) × Fin P.π →
      BitHypercube P.T × (Fin (P.H + 1) × Fin P.π ⊕ Fin P.CombinatoricsGraphNs470))
    (cn : Fin (P.H + 1) × Fin P.π ⊕ Fin P.ArtinGaloisNs2632 × Bool ⊕ Fin P.matrix_linear_prop_lem_860 ↪ BitHypercube P.T) : CoreArithmeticNs1872 :=
  ⟨P.T', P.l, P.T, P.H, P.π, P.b, P.CombinatoricsGraphNs470, P.ArtinGaloisNs2632, P.matrix_linear_prop_lem_860, P.k₀, ε, P.IsMatrixLinearExistsPred280, P.tensorLiouvilleDef_64 k, P.tensorLiouvilleDef_178 k, ψ, cn⟩
def i₁ := 1 + k.e * P.I₁
def k₁ := k.e * P.I₂ + 1
def tensorLiouvilleDef_188 := P.i₁ k + (P.H + 1) * P.k₁ k
def MatrixLinearNs718 : Frame := ⟨fun j => if j = 0 then P.h else if j < P.i₁ k then P.val_fld_5096 else if j < P.tensorLiouvilleDef_188 k then P.val_fld_4052 else P.h,
  P.D, P.s, P.Δ, P.matrix_linear_le_lem_2436⟩
def n₁ := (0 + 3) ^ 2 * P.y * 2 ^ P.T'
def y₂ := (k.a * P.I₁ + 2) * 2 ^ (k.a * P.I₁ + 1) * P.γ₁ * (k.K * 2 ^ (P.l + 1) * matrixLinearDef_900 (2 ^ (P.l + 1)) * P.q₁ ^ 50)
def tensorLiouvilleDef_68 := (k.a * P.I₁ + 2) * 2 ^ (k.a * P.I₁ + 1) * P.γ₁ *
  ((0 + k.a + 1) * 2 ^ (P.l + 1) + 2 * (k.K * 2 ^ (P.l + 1) * matrixLinearDef_900 (2 ^ (P.l + 1))))
def n₂ := (P.α k + 3) ^ 2 * P.y₂ k * 2 ^ P.T₂
def tensorLiouvilleDef_186 := 2 ^ (k.a * P.I₂) * P.n₂ k
def tensorLiouvilleDef_84 := (k.a * P.I₂ + 2) * 2 ^ (k.a * P.I₂ + 1) * P.γ₂ *
  ((P.α k + k.a + 1) * 2 ^ P.l₂ + 2 * (k.K * 2 ^ P.l₂ * matrixLinearDef_900 (2 ^ P.l₂)))
def q₂ := 10 ^ 5 + 4 * 2 ^ (k.a * P.I₂ + 1) * P.γ₂ + P.prop_fld_1892 + (P.α k + k.a + 1) * (P.l₂ + (k.a * P.I₂ + 1))
def convexMeasureDef_660 (b : Bool) := cond b P.val_fld_5202 P.val_fld_6396
def tensorLiouvilleDef_118 := 2 ^ (P.T₂ + P.l₂) * card (P.tensorLiouvilleDef_78 k)
def matrix_linear_le_lem_4 (b : Bool) := 2 * P.convexMeasureDef_660 b * 2 ^ (k.a * P.I₂ + 1) * (P.q₂ k + 3 * P.Λ) ^ 1020 + P.tensorLiouvilleDef_186 k +
  10 ^ 6 * (P.convexMeasureDef_660 b * card (P.tensorLiouvilleDef_142 k) + P.tensorLiouvilleDef_118 k + 1) * (P.Λ + P.l₂ + 1) ^ 3
def tensorLiouvilleDef_34 := P.W₀ * P.val_fld_6396 + P.CoreArithmeticNs632 * P.val_fld_5202
def schemesCurvesDef_666 := card P.IsMatrixLinearExistsPred280 * card (P.tensorLiouvilleDef_178 k) * 2 ^ (P.l + 1)
def p₁ : CoreArithmeticNs3738 := ⟨0, 0, P.schemesCurvesDef_666 k, 0, P.schemesCurvesDef_666 k⟩
def p₂ : CoreArithmeticNs3738 := ⟨k.e * P.I₂, 0, 10 ^ 6 * (P.W₀ * (P.matrix_linear_le_lem_4 k false + P.val_fld_6396 * card (P.tensorLiouvilleDef_142 k) + P.tensorLiouvilleDef_186 k + (k.e * P.I₂ + 1) * P.T) +
    P.CoreArithmeticNs632 * (P.matrix_linear_le_lem_4 k true + P.val_fld_5202 * card (P.tensorLiouvilleDef_142 k) + P.tensorLiouvilleDef_186 k + P.tensorLiouvilleDef_118 k) + (k.e * P.I₂ + 1) * P.T ^ 2) + 2 * P.x₂ * P.T ^ 4,
  P.x₂ * P.T ^ 2, P.W₀ * (P.tensorLiouvilleDef_186 k + P.val_fld_6396 * card (P.tensorLiouvilleDef_142 k) + 3 * P.T) +
    P.CoreArithmeticNs632 * (P.tensorLiouvilleDef_186 k + P.tensorLiouvilleDef_118 k + P.val_fld_5202 * card (P.tensorLiouvilleDef_142 k) + 3 * P.T)⟩
def p₃ : CoreArithmeticNs3738 := ⟨1, P.tensorLiouvilleDef_34 * P.IsCoreArithmeticLePred110, 10 * (P.tensorLiouvilleDef_34 * P.IsCoreArithmeticLePred110 + 1), 0, P.tensorLiouvilleDef_34 * P.IsCoreArithmeticLePred110 + 1⟩
def pre : CoreArithmeticNs3738 := P.p₁ k + (P.p₂ k + P.p₃)
def ConvexMeasureSitesNs := Nat.log 2 P.T + 1
def coreArithmeticDef_2134 (u : ℕ) : CoreArithmeticNs3738 := coreArithmeticDef_2342 linear_recurrence_eq_lem_844.C₂ linear_recurrence_eq_lem_844.K P.ConvexMeasureSitesNs P.v u + ⟨0, 0, 0, P.v / u * (P.T + P.T + P.T) ^ 11, 0⟩
def tensorLiouvilleDef_56 := P.tensorLiouvilleDef_186 k + P.tensorLiouvilleDef_118 k
def IsCoreArithmeticLtPred24 : CoreArithmeticNs3738 := ⟨P.lam, P.z ^ 2 * P.lam * linear_recurrence_eq_lem_844.K * P.v, P.z ^ 2 * P.lam * linear_recurrence_eq_lem_844.K * P.v * (P.kt + 1) ^ 2, 0,
  P.z ^ 2 * P.lam * P.v⟩
def artin_galois_eq_lem_2998 : CoreArithmeticNs3738 := P.coreArithmeticDef_2134 linear_recurrence_eq_lem_844 (2 ^ (P.l + 1)) + (P.coreArithmeticDef_2134 linear_recurrence_eq_lem_844 (P.tensorLiouvilleDef_56 k) + P.IsCoreArithmeticLtPred24 linear_recurrence_eq_lem_844)
def p : CoreArithmeticNs3738 := P.artin_galois_eq_lem_2998 k linear_recurrence_eq_lem_844 + ⟨0, (P.pre k).S + (P.pre k).cm, (P.pre k).s + (P.pre k).S, (P.pre k).α, 0⟩
def r := P.tensorLiouvilleDef_188 k + 1 + (P.H + 1) * (P.p k linear_recurrence_eq_lem_844).tensor_liouville_eq_lem
abbrev tensorLiouvilleDef_40 (φ : (Fin (8 * P.n + 8) → F) → SignType × ℤ) : Val :=
  (Val.tensorLiouvilleDef_152 (P.tensorLiouvilleDef_188 k + 1) ((P.H + 1) * (P.p k linear_recurrence_eq_lem_844).tensor_liouville_eq_lem) φ).core_arithmetic_prop_lem_8 (Val.tensorLiouvilleDef_152 0 (P.tensorLiouvilleDef_188 k + 1) (TensorLiouvilleStruct2 P.d))
end CombinatoricsGraphNs

structure ConvexMeasureNs1122 (k : PolynomialRingsPointsNs) (linear_recurrence_eq_lem_844 : TensorLiouvilleStruct10) (P : CombinatoricsGraphNs) : Prop where
  matrix_linear_le_lem_2040 : 1 ≤ P.I₁
  polynomial_rings_le_lem_1078 : 0 + 3 ≤ 2 ^ P.I₁
  core_arithmetic_le_lem_1400 : 1 ≤ P.Co
  core_arithmetic_le_lem_2942 : k.K * P.Co ≤ P.IsArtinGaloisExistsPred436
  core_arithmetic_le_lem_1704 : k.n₀ * (P.Co + P.IsArtinGaloisExistsPred436) ^ 3 ≤ P.no
  core_arithmetic_le_lem_6436 : P.no ∣ 2 ^ (P.l + 1)
  core_arithmetic_le_lem_3714 : k.K * P.no ≤ 2 ^ (P.l + 1)
  core_arithmetic_le_lem_4550 : k.K * (P.Co + P.IsArtinGaloisExistsPred436) * P.no ≤ P.D₁
  core_arithmetic_le_lem_5488 : 1 ≤ P.γ₁
  core_arithmetic_le_lem_2474 : P.γ₁ ≤ 2 ^ P.I₁
  core_arithmetic_le_lem_6670 : 6561 + k.a * P.I₁ < 2 ^ P.val_fld_2772
  core_arithmetic_le_lem_5788 : 2 ^ (k.a * P.I₁ + 1) * P.γ₁ ≤ 2 ^ (P.l + 1)
  core_arithmetic_le_lem_6556 : 6561 + k.a * P.I₁ + P.val_fld_2772 ≤ P.q₁
  core_arithmetic_le_lem_3056 : 0 + k.a + 1000 ≤ P.q₁
  core_arithmetic_le_lem_962 : P.l + 1 ≤ P.q₁
  core_arithmetic_le_lem_6764 : 2 ^ (P.l + 1) * ((P.H + 1) * P.π + P.matrix_linear_prop_lem_860) ≤ P.y
  core_arithmetic_le_lem_6744 : (0 + 3) ^ 2 * P.y * 2 ^ (k.a * P.I₁) ≤ 2 ^ P.T'
  core_arithmetic_le_lem_5412 : 2 ^ (k.a * P.I₁) * P.σ₁ ≤ P.n₁
  core_arithmetic_le_lem_922 : P.c₁ + 1 * (2 ^ (k.a * P.I₁) * P.n₁) * (4 * (k.K * 2 ^ (P.l + 1) * matrixLinearDef_900 (2 ^ (P.l + 1))) + 3) + P.s ≤ P.val_fld_5096
  core_arithmetic_eq_lem_21712 : (tensorLiouvilleDef_166 k.K P.Co P.IsArtinGaloisExistsPred436 (P.l + 1)).MatrixLinearNs364 P.val_fld_5096 (1 * (2 ^ (k.a * P.I₁) * P.n₁)) P.σ₁
  core_arithmetic_le_lem_5192 : 2 * (k.a * (P.I₁ + 2) * P.n₁ + P.γ₁ * (2 ^ (P.l + 1) * ((P.H + 1) * P.π + P.matrix_linear_prop_lem_860) * 2 ^ P.T')) ≤
    2 ^ P.T * ((P.H + 1) * card P.IsMatrixLinearExistsPred280) * (2 ^ (k.a * P.I₁ + 1) * P.γ₁)
  core_arithmetic_le_lem_1694 : 1 ≤ P.y
  CoreArithmeticNs646 : 0 < P.D₁
  D1 : P.D₁ ≤ P.D
  hH : P.h ≤ P.val_fld_5096
  HH : P.val_fld_5096 ≤ P.val_fld_4052
  l1 : 0 < P.q
  sqrtNormIntegralDef : P.q * (P.H + 1) * 2 ^ (P.T / 2 + 3) ≤ (P.H + 1) * P.π
  core_arithmetic_le_lem_1308 : (P.H + 1) * P.π + P.ArtinGaloisNs2632 * 2 + P.matrix_linear_prop_lem_860 ≤ 2 ^ P.T
  core_arithmetic_le_lem_2090 : k.cp * (Nat.log 2 P.q + 1) * (P.H + 1) * ((P.H + 1) * P.π) ≤ P.q * P.CombinatoricsGraphNs470
  core_arithmetic_le_lem_6338 : P.CombinatoricsGraphNs470 ≤ (P.H + 1) * P.π
  core_arithmetic_le_lem_4034 : P.H + 1 ≤ 2 ^ P.b
  core_arithmetic_le_lem_1406 : P.b ≤ P.T
  MatrixLinearNs2180 : 10 ^ 8 ≤ P.T
  mvpoly_poly_eq_lem_1986 : 2 ^ (k.a * P.I₁) * P.n₁ ≤ P.k₀ * 2 ^ P.T
  polynomial_rings_eq_lem_4406 : k.a * P.n₁ ≤ 2 ^ P.I₁ * (P.ArtinGaloisNs2632 * 2 ^ P.T)
  polynomial_rings_eq_lem_3516 : card (P.tensorLiouvilleDef_178 k) ≤ 2 ^ P.T
  polynomial_rings_exists_lem_690 : (P.k₀ + k.e * P.I₁ + P.ArtinGaloisNs2632 + P.matrix_linear_prop_lem_860 + (P.H + 1) * (P.π + card P.IsMatrixLinearExistsPred280 *
      (2 ^ (k.a * P.I₁ + 1) + card (P.tensorLiouvilleDef_64 k) + card (P.tensorLiouvilleDef_178 k)) + 1)) * (10 ^ 5 + 4 * 2 ^ (k.a * P.I₁ + 1) * P.γ₁ + P.val_fld_2772 +
      (0 + k.a + 1) * (P.l + 1 + (k.a * P.I₁ + 1)) + 10 * P.T) ^ 1030 ≤ P.wittSubspaceDef_1026
  core_arithmetic_le_lem_4402 : P.wittSubspaceDef_1026 ≤ 2 ^ P.T
  core_arithmetic_le_lem_4728 : 1 ≤ P.I₂
  core_arithmetic_le_lem_2850 : P.α k + 3 ≤ 2 ^ P.I₂
  core_arithmetic_le_lem_3670 : 1 ≤ P.MatrixLinearNs356
  core_arithmetic_le_lem_3792 : k.K * P.MatrixLinearNs356 ≤ P.val_fld_4370
  core_arithmetic_le_lem_5312 : k.n₀ * (P.MatrixLinearNs356 + P.val_fld_4370) ^ 3 ≤ P.core_arithmetic_eq_lem_18448
  core_arithmetic_le_lem_5848 : P.core_arithmetic_eq_lem_18448 ∣ 2 ^ P.l₂
  core_arithmetic_le_lem_5370 : k.K * P.core_arithmetic_eq_lem_18448 ≤ 2 ^ P.l₂
  core_arithmetic_le_lem_5186 : k.K * (P.MatrixLinearNs356 + P.val_fld_4370) * P.core_arithmetic_eq_lem_18448 ≤ P.D₁
  core_arithmetic_le_lem_2266 : 1 ≤ P.γ₂
  core_arithmetic_le_lem_6098 : P.γ₂ ≤ 2 ^ P.I₂
  core_arithmetic_le_lem_1468 : 6561 + 2 * (k.e * P.I₁) * (4 * 4 ^ P.α k) + k.a * P.I₂ < 2 ^ P.prop_fld_1892
  core_arithmetic_le_lem_5274 : 1 ≤ P.y₂ k
  core_arithmetic_le_lem_3478 : card (P.tensorLiouvilleDef_78 k) ≤ P.y₂ k
  core_arithmetic_le_lem_2594 : (P.α k + 3) ^ 2 * P.y₂ k * 2 ^ (k.a * P.I₂) ≤ 2 ^ P.T₂
  core_arithmetic_le_lem_488 : 2 ^ (k.a * P.I₂) * P.σ₃ ≤ P.n₂ k
  core_arithmetic_le_lem_6274 : P.c₂ + P.W₀ * 2 ^ P.T * P.tensorLiouvilleDef_186 k * (4 * (k.K * 2 ^ P.l₂ * matrixLinearDef_900 (2 ^ P.l₂)) + 3) + P.s ≤ P.val_fld_4052
  core_arithmetic_eq_lem_4596 : (tensorLiouvilleDef_166 k.K P.MatrixLinearNs356 P.val_fld_4370 P.l₂).MatrixLinearNs364 P.val_fld_4052 (P.W₀ * 2 ^ P.T * P.tensorLiouvilleDef_186 k) P.σ₂
  core_arithmetic_le_lem_336 : 2 * (k.a * (P.I₂ + 2) * P.n₂ k + P.γ₂ * (card (P.tensorLiouvilleDef_78 k) * 2 ^ P.T₂)) ≤ P.val_fld_6396 * (2 ^ (k.a * P.I₂ + 1) * P.γ₂)
  core_arithmetic_le_lem_4968 : 16 * k.a * 2 ^ (k.a * P.I₂) * P.n₂ k ≤ P.val_fld_5202 * 2 ^ (k.a * P.I₂ + 1)
  abs_le_lem_1948 : ∀ b, 2 * (P.convexMeasureDef_660 b * (2 ^ (k.a * P.I₂ + 1) + card (P.tensorLiouvilleDef_142 k)) + P.tensorLiouvilleDef_118 k + 1) ≤ 2 ^ P.Λ
  core_arithmetic_le_lem_6042 : P.tensorLiouvilleDef_186 k < 2 ^ P.Λ
  core_arithmetic_le_lem_2172 : P.q₂ k ≤ 2 ^ P.Λ
  core_arithmetic_le_lem_2844 : 2 * (k.e * P.I₂) * P.σ₂ ≤ P.σ₃ * (P.CoreArithmeticNs632 * 2 ^ P.T)
  core_arithmetic_le_lem_4686 : (P.W₀ + P.CoreArithmeticNs632 + 1) * P.T ^ 5 ≤ P.x₂
  core_arithmetic_le_lem_644 : P.x₂ ≤ 2 ^ P.T
  core_arithmetic_le_lem_6394 : P.W₀ * P.tensorLiouvilleDef_186 k ≤ 2 ^ P.T
  core_arithmetic_le_lem_4148 : P.c + P.schemesCurvesDef_666 k * 2 ^ P.T ≤ P.c₂
  d1 : P.D₁ * P.tensorLiouvilleDef_84 k + P.tensorLiouvilleDef_84 k < 2 ^ P.d
  d2 : 2 ^ P.d ≤ P.D
  d3 : card (P.tensorLiouvilleDef_142 k) + (P.tensorLiouvilleDef_188 k + 1) * (P.d + 1) + 3 ≤ P.IsCoreArithmeticLePred110
  core_arithmetic_le_lem_3474 : 2 * P.tensorLiouvilleDef_34 ≤ P.W₃ * 2 ^ (2 * P.IsCoreArithmeticLePred110)
  combinatorics_graph_eq_lem_3330 : P.c + (P.schemesCurvesDef_666 k + (P.p₂ k).S) * 2 ^ P.T + 2 * (P.tensorLiouvilleDef_34 * P.IsCoreArithmeticLePred110 + 1) * 2 ^ P.T + P.s ≤ P.val_fld_4052
  x1 : 1 ≤ P.C₀
  core_arithmetic_le_lem_5742 : 32 * (linear_recurrence_eq_lem_844.x + 1 + 1) * (P.C₀ + linear_recurrence_eq_lem_844.β) ≤ P.C₀'
  core_arithmetic_le_lem_5916 : linear_recurrence_eq_lem_844.n₀ * (P.C₀ + P.C₀') ^ 3 ≤ P.n
  core_arithmetic_le_lem_306 : P.Δ ≤ P.v₀ * 2 ^ P.T
  core_arithmetic_le_lem_2382 : 0 < P.n
  core_arithmetic_le_lem_2118 : P.n ≤ P.T
  core_arithmetic_le_lem_1870 : 256 * linear_recurrence_eq_lem_844.C * P.h ≤ P.C₀ * P.v₀ * 2 ^ P.T
  core_arithmetic_le_lem_5120 : 512 * linear_recurrence_eq_lem_844.C ^ 2 ≤ P.C₀
  core_arithmetic_le_lem_310 : 256 * linear_recurrence_eq_lem_844.C ^ 2 * (linear_recurrence_eq_lem_844.x + 2) * (P.C₀ + linear_recurrence_eq_lem_844.β) ≤ P.C₀'
  core_arithmetic_le_lem_4272 : (P.C₀ + P.C₀' + linear_recurrence_eq_lem_844.β) * P.n ≤ P.D
  core_arithmetic_le_lem_728 : (P.T + P.T + P.T) ^ linear_recurrence_eq_lem_844.C₂ ≤ 2 ^ (P.l + 1)
  core_arithmetic_le_lem_3762 : (card P.IsMatrixLinearExistsPred280 * card (P.tensorLiouvilleDef_178 k) + (P.π + (P.CombinatoricsGraphNs470 + (P.ArtinGaloisNs2632 * 2 + P.matrix_linear_prop_lem_860)))) * 2 ^ (P.l + 1) ≤ P.v
  core_arithmetic_le_lem_4026 : 2 ^ (3 * P.T / 4 + linear_recurrence_eq_lem_844.C₂) * 2 ^ (P.l + 1) ≤ P.v
  core_arithmetic_le_lem_2336 : linear_recurrence_eq_lem_844.C₂ * P.v₀ ≤ P.v
  core_arithmetic_le_lem_2308 : linear_recurrence_eq_lem_844.C₂ * P.v ≤ 2 ^ P.T
  core_arithmetic_le_lem_4278 : (P.T + P.T + P.T) ^ linear_recurrence_eq_lem_844.C₂ ≤ P.tensorLiouvilleDef_56 k
  core_arithmetic_le_lem_4502 : (P.W₀ + P.CoreArithmeticNs632) * P.tensorLiouvilleDef_56 k ≤ P.v
  core_arithmetic_le_lem_3508 : 2 ^ (3 * P.T / 4 + linear_recurrence_eq_lem_844.C₂) * P.tensorLiouvilleDef_56 k ≤ P.v
  core_arithmetic_le_lem_5934 : P.IsCoreArithmeticLePred110 ≤ P.T
  core_arithmetic_le_lem_1500 : P.IsCoreArithmeticLePred110 ^ 2 ≤ P.z ^ linear_recurrence_eq_lem_844.e'
  core_arithmetic_le_lem_2868 : linear_recurrence_eq_lem_844.C₃ ≤ P.z
  core_arithmetic_le_lem_4816 : (Nat.log 2 P.T + 2) ^ linear_recurrence_eq_lem_844.C₃ ≤ P.lam
  core_arithmetic_le_lem_3286 : linear_recurrence_eq_lem_844.C₃ * (P.n + (Nat.log 2 P.T + 2) ^ 2) ≤ P.kt
  core_arithmetic_le_lem_2686 : P.W₃ * 2 ^ (2 * P.IsCoreArithmeticLePred110) * (P.IsCoreArithmeticLePred110 + 1) ≤ P.v
  core_arithmetic_le_lem_648 : 2 ^ (P.T / 2 + 2 * P.IsCoreArithmeticLePred110 + P.kt) * P.T ^ linear_recurrence_eq_lem_844.C₃ ≤ P.v
  core_arithmetic_le_lem_2076 : linear_recurrence_eq_lem_844.C₃ * P.v₀ ≤ P.v
  core_arithmetic_le_lem_638 : P.z ^ 2 * P.lam * P.v ≤ 2 ^ P.T
  core_arithmetic_le_lem_6374 : 2 ≤ P.IsCoreArithmeticLePred110
  fin : ∀ ε ψ cn φ, (∀ v, |(φ v).2| ≤ (P.D : ℤ)) → CoreArithmeticNs2764 (P.tensorLiouvilleDef_52 k ε ψ cn) (P.tensorLiouvilleDef_40 k linear_recurrence_eq_lem_844 φ) (P.MatrixLinearNs718 k) (P.p k linear_recurrence_eq_lem_844) P.y (k.e * P.I₁)
    (P.k₁ k) (P.r k linear_recurrence_eq_lem_844) P.h P.h₀ P.wittSubspaceDef_1026 (k.cp * P.q ^ 2) P.c₁ P.c ((P.pre k).S + (P.pre k).cm) (P.tensorLiouvilleDef_68 k) P.g P.m₁ P.m₃
    P.matrix_det_ne_zero_of_lin_indep_lem_4 P.w P.coreArithmeticDef_2286

end
end PlacedTensorLiouville.PlaquetteModels
