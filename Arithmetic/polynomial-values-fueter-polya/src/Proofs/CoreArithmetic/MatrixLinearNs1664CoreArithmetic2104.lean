import Proofs.MatrixLinear.MatrixLinearNs1664PrimeMatrixLinearStruct354
import Proofs.CoreArithmetic.CoreArithmeticNs128CoreArithmetic1198

namespace Arithmetic2.MatrixLinearNs1664
open E
def coreArithmeticDef_2104 (b n k : ℕ) : ℕ := CoreArithmeticNs128.coreArithmeticDef_1198 n (2 * k * ConstantFamily.comparisonConstant b n (20 * k ^ 4))
def coreArithmeticDef_2322 (a s n k : ℕ) : ℕ := (2 * k + 2) ^ ((4 * s + 14) * ((2 * s + 3) * a * n) + 10 * (s + 2))
def coreArithmeticDef_868 (F : ℕ → ℕ → ℕ → ℕ) (a s n k : ℕ) : ℕ :=
  (F ((2 * s + 3) * a * n) n (coreArithmeticDef_2322 a s n k) + 1) * coreArithmeticDef_2322 a s n k
def coreArithmeticDef_2768 (F : ℕ → ℕ → ℕ → ℕ → ℕ) (a s n k : ℕ) : ℕ :=
  (10 ^ 4 * k ^ 8 * (F ((4 * s + 2) * a) s n (1000 * k ^ 8) + 1)) ^ 2
def coreArithmeticDef_2280 : ℕ → ℕ → ℕ → ℕ → ℕ := coreArithmeticDef_2768 (coreArithmeticDef_868 coreArithmeticDef_2104)

def coreArithmeticDef_376 (j : ℕ) : ℕ := 4 * j - j / 11 - 2
def depth (j : ℕ) : ℕ := 2 ^ coreArithmeticDef_376 j
def coreArithmeticDef_80 (j : ℕ) : ℕ := 600 * j
def tensor_liouville_prop_lem_2 (j : ℕ) : ℕ := 40 * (depth j + 1) ^ 2
def coreArithmeticDef_630 (j : ℕ) : ℕ := 10 * tensor_liouville_prop_lem_2 j * (2 * coreArithmeticDef_376 j + 5)
def coreArithmeticDef_1962 (j : ℕ) : ℕ := 2 * coreArithmeticDef_630 j + 77 * tensor_liouville_prop_lem_2 j
def size (j : ℕ) : ℕ := submodulePrimeDef (coreArithmeticDef_80 j) (coreArithmeticDef_1962 j) (PolynomialRingsNs1992.polynomialRingsDef_1092 2 (depth j) (coreArithmeticDef_1962 j))
def abelianHeightsDef_622 (B : ℕ → ℕ → ℕ → ℕ → ℕ) (j : ℕ) : ℕ := B (3 * coreArithmeticDef_80 j + 5) 2 (depth j + 1) (size j) + 2
end Arithmetic2.MatrixLinearNs1664

noncomputable section
namespace Arithmetic2.MatrixLinearNs1664
open E PlacedTensorLiouville

def IsCardLePred94 (F : ℕ → ℕ → ℕ → ℕ) : Prop := ∀ (T : WittSubspaceNs848) (b : ℕ), T.MatrixLinearNs126 → (∀ l, T.τ l ≤ 1) →
  Fintype.card T.ι * T.n ≤ b → IsPrimeExistsPred126 T (F b T.n T.k) (F b T.n T.k)
def IsCoreArithmeticPropPred82 (C : ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ], ℕ → ℕ → ℕ → ℕ → ℕ → Prop)
    (F : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s a k : ℕ), Fintype.card ι ≤ a → Fintype.card κ ≤ a →
    Fintype.card φ ≤ a → 0 < a → a ≤ k → 0 < n → n ≤ k → s ≤ k → C ι κ φ n s k (F a s n k) (F a s n k)

def IsCoreArithmeticEqPred2650 : Prop := CoreArithmeticNs128.IsLogCardExistsPred6 → IsCardLePred94 coreArithmeticDef_2104
def IsCoreArithmeticEqPred126 : Prop := PolynomialRingsNs1992.IsMvpolyPolyPrimeLePred4 PolynomialRingsNs1992.abelianHeightsDef_770 → ∀ F, IsCardLePred94 F → IsCoreArithmeticPropPred82 IsPrimeCoprimeSumExistsPred (coreArithmeticDef_868 F)
def IsCoreArithmeticEqPred642 : Prop := ∀ F, IsCoreArithmeticPropPred82 IsPrimeCoprimeSumExistsPred F → IsCoreArithmeticPropPred82 PolynomialRingsNs32 (coreArithmeticDef_2768 F)

def IsLogLePred28 : Prop := ∀ h t : ℕ, 1000 ≤ t →
  WittSubspaceNs392.ConvexMeasureNs326 3 (2 ^ h) (10 * t * (2 * h + 5)) (5 * t) (2 * (10 * t * (2 * h + 5)) + 77 * t) (20 * t / Real.log 2)
def IsCoreArithmeticLePred478 : Prop := ∀ j : ℕ, 2 ≤ j → HeightGap j (coreArithmeticDef_80 j) (depth j) (coreArithmeticDef_630 j) (coreArithmeticDef_1962 j) ∧ 1000 ≤ tensor_liouville_prop_lem_2 j ∧
  3 * coreArithmeticDef_80 j + 5 ≤ size j ∧ depth j + 1 ≤ size j
def IsCoreArithmeticLePred388 : Prop := IsLogLePred28 → IsCoreArithmeticLePred478 → IsMatrixLinearLePred138 → IsMatrixLinearLePred88 →
  ∀ B, IsCoreArithmeticPropPred82 PolynomialRingsNs32 B → ∀ j, 2 ≤ j → IsLogCoprimeLePred2 j (abelianHeightsDef_622 B j)
def IsCoreArithmeticLePred398 : Prop := ∀ j : ℕ, 2 ≤ j → size j ≤ 2 ^ (48 * j * (depth j + 1))
def CoreArithmeticNs3956 : Prop := ∀ j : ℕ, 2 ≤ j → abelianHeightsDef_622 coreArithmeticDef_2280 j ≤ AbcStatement.tower 2 (36 * j + 107)
def PolynomialRingsNs336 : Prop := IsCoreArithmeticLePred398 → CoreArithmeticNs3956
def IsCoreArithmeticLePred302 : Prop := ∀ n B x : ℕ, B ≤ AbcStatement.tower 2 x → IsLogCoprimeLePred2 (n + 2) B →
  AbcStatement.NaturalInequalityAt (1 / (n + 1)) (AbcStatement.tower 3 (x + 1) : ℕ)
def IsLogCoprimeLePred4 (A C : ℝ) : Prop := ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c → 4 ≤ c →
  C < Real.logb 2 (Real.logb 2 (Real.logb 2 c)) → Real.log c - Real.log (AbcStatement.naturalRadical (a * b * c)) ≤
    A * Real.log c / (Real.logb 2 (Real.logb 2 (Real.logb 2 c)) - C)
def IsCoreArithmeticExistsPred498 : Prop := ∀ A C : ℕ, 0 < A → (∀ j, 2 ≤ j → ∃ B ≤ AbcStatement.tower 2 (A * j + C), IsLogCoprimeLePred2 j B) →
  IsLogCoprimeLePred4 A (A + C + 1 : ℕ)

section
variable (span : PolynomialRingsNs1992.IsMvpolyPolyPrimeLePred4 PolynomialRingsNs1992.abelianHeightsDef_770) (elim : PolynomialRingsNs1992.PolynomialRingsNs1714)
  (aux : WittSubspaceNs392.WittSubspaceDegreeNs4) (level : CoreArithmeticNs128.IsLogCardExistsPred6) (core_arithmetic_eq_lem_17520 : IsCoreArithmeticEqPred2650) (loc : IsCoreArithmeticEqPred126)
  (IsMvpolyPolySuppLePred16 : IsCoreArithmeticEqPred642) (exp_eventually_lem_18 : IsLogLePred28) (par : IsCoreArithmeticLePred478) (cert : MatrixLinearNs882) (polynomial_rings_eventually_lem_36 : IsMvpolyPolyPrimeMemPred4)
  (IsCoreArithmeticEqPred2846 : IsPrimeExistsPred142) (natDegDef_16 : IsPrimeLePred20) (norm_lt_of_prime_lem : IsMatrixLinearEqPred1308) (first : WittSubspaceNs244)
  (second : IsMatrixLinearEqPred498) (sort : IsLogCoprimeSumExistsPred) (witt_subspace_prop_of_exp_tot_deg_lem : IsMatrixLinearLePred142) (triple : IsMatrixLinearEqPred436) (h_step_hyp_14132 : IsMatrixLinearEqPred6)
  (sum_mem_of_ideal_lem_10 : IsCoreArithmeticLePred388)
include span elim aux level core_arithmetic_eq_lem_17520 loc IsMvpolyPolySuppLePred16 exp_eventually_lem_18 par cert polynomial_rings_eventually_lem_36 IsCoreArithmeticEqPred2846 natDegDef_16 norm_lt_of_prime_lem first second sort witt_subspace_prop_of_exp_tot_deg_lem triple h_step_hyp_14132 sum_mem_of_ideal_lem_10

theorem core_arithmetic_le_lem_5914 (j : ℕ) (hj : 2 ≤ j) : IsLogCoprimeLePred2 j (abelianHeightsDef_622 coreArithmeticDef_2280 j) :=
  sum_mem_of_ideal_lem_10 exp_eventually_lem_18 par (cert aux elim) (h_step_hyp_14132 witt_subspace_prop_of_exp_tot_deg_lem (triple sort) (second polynomial_rings_eventually_lem_36 (first polynomial_rings_eventually_lem_36 (norm_lt_of_prime_lem IsCoreArithmeticEqPred2846 natDegDef_16)))) _
    (IsMvpolyPolySuppLePred16 _ (loc span _ (core_arithmetic_eq_lem_17520 level))) j hj
end

theorem core_arithmetic_prop_lem_376 (sum_mem_of_ideal_lem_10 : ∀ j, 2 ≤ j → IsLogCoprimeLePred2 j (abelianHeightsDef_622 coreArithmeticDef_2280 j)) (tower : CoreArithmeticNs3956) (nat : IsCoreArithmeticLePred302)
    (n : ℕ) : AbcStatement.NaturalInequalityAt (1 / (n + 1)) (AbcStatement.tower 3 (36 * n + 180) : ℕ) :=
  nat n _ (36 * (n + 2) + 107) (tower _ (by omega)) (sum_mem_of_ideal_lem_10 _ (by omega))

theorem core_arithmetic_prop_lem_2002 (sum_mem_of_ideal_lem_10 : ∀ j, 2 ≤ j → IsLogCoprimeLePred2 j (abelianHeightsDef_622 coreArithmeticDef_2280 j)) (tower : CoreArithmeticNs3956)
    (h : IsCoreArithmeticExistsPred498) : IsLogCoprimeLePred4 (36 : ℕ) (144 : ℕ) :=
  h 36 107 (by norm_num) fun j hj => ⟨_, tower j hj, sum_mem_of_ideal_lem_10 j hj⟩

end Arithmetic2.MatrixLinearNs1664
