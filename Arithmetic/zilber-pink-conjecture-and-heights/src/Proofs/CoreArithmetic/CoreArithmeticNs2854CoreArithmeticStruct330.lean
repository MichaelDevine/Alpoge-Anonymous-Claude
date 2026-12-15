module
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasure562Part2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleRingConvexMeasure370Part2

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
namespace AnalyticZeroFree.Field.CoreArithmeticNs2854
open PlacedTensorLiouville PlacedTensorLiouville.ConvexMeasureNs2026 Polynomial

variable {𝔽 : Type} [Field 𝔽]

structure CoreArithmeticStruct330 (M : ConvexMeasureNs826.{0} 𝔽) (T : Closed2) where
  IsPolynomialRingsExistsPred102 : ∀ {ι : Type} [Fintype ι], M.Sub ι →o T.Sub ι
  pure : ∀ {ι : Type} [Fintype ι] (S : M.Sub ι), T.ConvexMeasureNs26 (IsPolynomialRingsExistsPred102 S) ∧ T.artinGaloisDef_56 (IsPolynomialRingsExistsPred102 S) = ConvexMeasureNs826.matrixLinearDef_900 S
  bot : ∀ {ι : Type} [Fintype ι], IsPolynomialRingsExistsPred102 (⊥ : M.Sub ι) = ⊥
  convex_measure_eq_lem_4092 : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (S : M.Sub ι) (S' : M.Sub κ),
    IsPolynomialRingsExistsPred102 (S.convex_measure_eq_lem_4092 S' : M.Sub (ι ⊕ κ)) = (IsPolynomialRingsExistsPred102 S).convex_measure_eq_lem_4092 (IsPolynomialRingsExistsPred102 S')
  comap : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : M.Sub ι) (S' : M.Sub κ),
    IsPolynomialRingsExistsPred102 (S ⊓ S'.tensorLiouvilleDef_10 (matrixMatrixDef_262 𝔽 t)) = IsPolynomialRingsExistsPred102 S ⊓ (IsPolynomialRingsExistsPred102 S').tensorLiouvilleDef_10 t
  map : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : M.Sub ι),
    (IsPolynomialRingsExistsPred102 S).map t ≤ IsPolynomialRingsExistsPred102 (S.map (matrixMatrixDef_262 𝔽 t))

structure MatrixLinearNs130 (M : ConvexMeasureNs826.{0} 𝔽) where
  S : ∀ N : ℕ, M.Sub (Fin N)
  fib : ℤ → M.Sub Unit
  rk : ℝ
  dg : ℝ
  log_le_lem_776 : ∀ N : ℕ, ConvexMeasureNs826.matrixLinearDef_900 (S N) ≤ N * rk
  prop_fld_1546 : ∀ N : ℕ, N * rk - dg ≤ ConvexMeasureNs826.matrixLinearDef_900 (S N)
  prop_fld_1658 : ∀ N : ℕ, ConvexMeasureNs826.matrixLinearDef_900 (S (N + 1)) - ConvexMeasureNs826.matrixLinearDef_900 (S N) ≤ rk
  tensor_liouville_eventually_lem_86 : ∀ (N : ℕ) (u : ℤ), S (N + 1) ⊓ (⊥ : M.Sub Unit).tensorLiouvilleDef_10 (matrixMatrixDef_262 𝔽 (matrixDef_770 ((u, 1) : ℤ × ℤ) (N + 1))) =
    (S N).map (matrixMatrixDef_262 𝔽 (matrixDef_328 (1 : ℤ) (-u) N))
  card_norm_le_of_coeff_lem : ∀ (N : ℕ) (u : ℤ), (S N).map (matrixMatrixDef_262 𝔽 (matrixDef_770 ((u, 1) : ℤ × ℤ) N)) ≤ fib u
  convex_measure_ne_zero_lem_90 : ∀ u : ℤ, ConvexMeasureNs826.matrixLinearDef_900 (fib u) = rk

variable {M : ConvexMeasureNs826.{0} 𝔽} {T : Closed2}

def core_arithmetic_prop_lem_2 (b : CoreArithmeticStruct330 M T) (n : T.Sub Unit) (E : ℝ) {ι : Type} [Fintype ι] (S : M.Sub ι) : T.Sub ι :=
  n.pow ι ⊓ T.tensorPower (-E) (b.IsPolynomialRingsExistsPred102 S)

def coreArithmeticDef_2892 (b : CoreArithmeticStruct330 M T) (n : T.Sub Unit) (E : ℝ) {ι : Type} [Fintype ι] (S : M.Sub ι) : ℝ :=
  (T.rel (core_arithmetic_prop_lem_2 b n E S) (core_arithmetic_prop_lem_2 b T.o E S)).toReal

def lam (b : CoreArithmeticStruct330 M T) (n : T.Sub Unit) (E : ℝ) (G : MatrixLinearNs130 M) (N : ℕ) (u : ℤ) (t : ℝ) : ℝ :=
  (T.rel ((core_arithmetic_prop_lem_2 b n E (G.S N)).map (matrixDef_770 ((u, 1) : ℤ × ℤ) N)) (T.tensorPower t n)).toReal

def tau_2 (b : CoreArithmeticStruct330 M T) (n : T.Sub Unit) (E : ℝ) (G : MatrixLinearNs130 M) (N : ℕ) (u : ℤ) (t : ℝ) : ℝ :=
  t * G.rk - lam b n E G N u t

def prodZmodDef_2 (v : ℤ) (P J : ℕ) : ℤ[X] := ∏ j : Fin J, (X - C (v + (P : ℤ) * (j : ℕ)))

def matrixCoeffDef_14 (b : ℤ[X]) (J N : ℕ) : Matrix (Fin J) (Fin N) ℤ := fun r i => (X ^ (i : ℕ) %ₘ b).coeff r

def matrixCoeffDef_20 (b : ℤ[X]) (k N : ℕ) : Matrix (Fin k) (Fin N) ℤ := fun r i => (X ^ (i : ℕ) /ₘ b).coeff r

def matrixDef_240 (J N : ℕ) : Matrix (Fin N) (Fin J) ℤ := fun r i => if (r : ℕ) = i then 1 else 0

def matrixDef_898 (v : ℤ) (P J N : ℕ) : Matrix (Fin J) (Fin N) ℤ := fun j i => (v + (P : ℤ) * (j : ℕ)) ^ (i : ℕ)

def coreArithmeticDef_422 (P J : ℕ) : ℕ := P ^ (J - 1) * (J - 1).factorial

end AnalyticZeroFree.Field.CoreArithmeticNs2854
