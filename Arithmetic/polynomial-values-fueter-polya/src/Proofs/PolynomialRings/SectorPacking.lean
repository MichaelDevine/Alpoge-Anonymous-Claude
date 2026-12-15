module
public import Proofs.PolynomialRings.BinaryValuesBinaryPolynomial

@[expose] public section

noncomputable section
namespace Arithmetic2.Deduction.SectorPacking
open MvPolynomial Arithmetic2.Deduction.BinaryValues
open scoped Polynomial

def SectorPacking : Prop := ∀ (α : ℝ) (f : MvPolynomial (Fin 2) ℝ), 0 < α →
  Set.BijOn (fun z : ℕ × ℕ => eval ![(z.1 : ℝ), (z.2 : ℝ)] f) {z | (z.2 : ℝ) ≤ α * z.1} (Set.range (Nat.cast : ℕ → ℝ)) →
    f.totalDegree = 2 ∧ ¬ Irrational α

def IsAbsLePred38 (α : ℝ) : Set (ℚ × ℚ) := {z | 0 ≤ z.2 ∧ (z.2 : ℝ) ≤ α * z.1}

def IsAbsLtPred32 (f : BinaryPolynomial) (α : ℝ) : Prop :=
  0 < α ∧ Set.BijOn (val f) {z | ((z.1 : ℚ), (z.2 : ℚ)) ∈ IsAbsLePred38 α} (Set.range (Nat.cast : ℕ → ℚ))

def IsTotDegLePred6 : Prop := ∀ (f : BinaryPolynomial) (q : ℚ), 0 < q → 3 ≤ f.totalDegree → IsAbsEqZeroPred28 f (IsAbsLePred38 q) ∨ WittSubspaceNs904 f (IsAbsLePred38 q)

def IsPolynomialRingsEqPred1508 : Prop := IsMatrixLinearExistsPred6 → Quantitative → IsTotDegLePred6

def IsTotDegEqZeroPred : Prop := ∀ (f : BinaryPolynomial) (a : ℝ), 3 ≤ f.totalDegree → 0 < a → sumDef_10 f 1 f.totalDegree a = 0 →
  CoreArithmeticNs2236 (IsMatrixLinearExistsPred266 1 a) (IsAbsEqZeroPred28 f)

def IsPolynomialRingsEqPred1550 : Prop := IsPolySuppAbsExistsPred → IsTotDegEqZeroPred

def ConvexMeasureNs108 : Prop := ∀ (f : BinaryPolynomial) (a : ℝ), 3 ≤ f.totalDegree → 0 < a → Irrational a → CoreArithmeticNs2236 (IsMatrixLinearExistsPred266 1 a) (IsAbsEqZeroPred28 f) ∨ CoreArithmeticNs198 f

def IsPolynomialRingsEqPred72 : Prop := IsTotDegEqZeroPred → IsNatDegExistsPred16 → ArtinGaloisNs1996 → IsNatDegLePred8 → IsNatDegExistsPred18 → IsNatDegLePred4 → ConvexMeasureNs108

def IsTotDegLePred10 : Prop := ∀ (f : BinaryPolynomial) (α : ℝ), IsAbsLtPred32 f α → 3 ≤ f.totalDegree → IsAbsEqZeroPred28 f (IsAbsLePred38 α)

def IsPolynomialRingsEqPred1344 : Prop := IsAbsLePred84 → IsTotDegLePred6 → ConvexMeasureNs108 → IsAbsMemPred48 → IsPolynomialRingsEqPred1134 → IsPolynomialRingsExistsPred468 → IsTotDegLePred10

def IsPolynomialRingsExistsPred76 : Prop := ∀ (f : BinaryPolynomial) (α : ℝ), IsAbsLtPred32 f α → IsAbsEqZeroPred28 f (IsAbsLePred38 α) → ∃ (L : Finset (ℚ[X] × ℚ[X])) (n₀ : ℕ),
  ∀ n : ℕ, n₀ ≤ n → ∃ l ∈ L, ∃ z : ℤ × ℤ, ((z.1 : ℚ), (z.2 : ℚ)) ∈ IsAbsLePred38 α ∧ val f z = n ∧
    (l.1.eval (n : ℚ), l.2.eval (n : ℚ)) = ((z.1 : ℚ), (z.2 : ℚ))

def IsPolynomialRingsEqPred1612 : Prop := IsPolyCardAbsExistsPred → IsPolynomialRingsExistsPred76

def IsTotDegLePred : Prop := ∀ (f : BinaryPolynomial) (α : ℝ), IsAbsLtPred32 f α → f.totalDegree ≤ 2

def IsPolynomialRingsEqPred582 : Prop := IsPolynomialRingsExistsPred304 → IsTotDegLePred10 → IsPolynomialRingsExistsPred76 → IsTotDegLePred

def CombinatoricsGraphNs38 : Prop := ∀ (f : BinaryPolynomial) (α : ℝ), IsAbsLtPred32 f α → f.totalDegree ≤ 2 → ∃ c p q d e g : ℚ,
  f = C c * (C p * X 0 + C q * X 1) ^ 2 + C d * X 0 + C e * X 1 + C g

def IsNcardAbsExistsPred8 : Prop := ∀ α p q : ℝ, 0 < α → 0 < p → 0 < p + q * α → ∃ K : ℝ, ∀ R : ℝ, 1 ≤ R →
  {z : ℤ × ℤ | 0 ≤ z.2 ∧ (z.2 : ℝ) ≤ α * z.1 ∧ p * z.1 + q * z.2 ≤ R}.Finite ∧
    |({z : ℤ × ℤ | 0 ≤ z.2 ∧ (z.2 : ℝ) ≤ α * z.1 ∧ p * z.1 + q * z.2 ≤ R}.ncard : ℝ) -
      α * R ^ 2 / (2 * p * (p + q * α))| ≤ K * R

def ConvexMeasureNs706 : Prop := ∀ (f : BinaryPolynomial) (α : ℝ), IsAbsLtPred32 f α → f.totalDegree ≤ 2 → f.totalDegree = 2 ∧ ¬ Irrational α

def IsCoreArithmeticEqPred464 : Prop := IsAbsMemPred48 → CombinatoricsGraphNs38 → IsNcardAbsExistsPred8 → ConvexMeasureNs706

def IsPolynomialRingsEqPred1204 : Prop := IsTotDegLePred → ConvexMeasureNs706 → SectorPacking

structure WittSubspaceNs1034 : Prop where
  polynomial_rings_eq_lem_5666 : IsPolynomialRingsEqPred1508
  polynomial_rings_eq_lem_3598 : IsPolynomialRingsEqPred1550
  polynomial_rings_ne_zero_lem_430 : IsPolynomialRingsEqPred72
  polynomial_rings_eq_lem_750 : IsPolynomialRingsEqPred1344
  polynomial_rings_exists_lem_410 : IsPolynomialRingsEqPred1612
  tot_deg_le_lem_110 : IsPolynomialRingsEqPred582
  conjugate : CombinatoricsGraphNs38
  combinatorics_graph_eq_lem_214 : IsNcardAbsExistsPred8
  polynomial_rings_lt_lem_66 : IsCoreArithmeticEqPred464
  polynomial_rings_eq_lem_6216 : IsPolynomialRingsEqPred1204

theorem WittSubspaceNs1034.top (n : WittSubspaceNs1034) (h : BinaryValues.WittSubspaceNs1034) (J : complexAnalyticDef_28) (K : IsPolynomialRingsExistsPred120) : SectorPacking := by
  have c := h.coreArithmeticDef_296 J
  have d := h.polynomial_rings_eq_lem_1728 h.polynomial_rings_eq_lem_2702
  have a := h.polynomial_rings_eq_lem_3628 h.polynomial_rings_eq_lem_2702
  have g := h.artin_galois_eq_lem_9820 c h.matrixAbsDef_16 h.combinatorics_graph_exists_lem_192 d
  have matrix_linear_le_lem_1054 := h.polynomial_rings_eq_lem_4536 c h.matrixAbsDef_16 d h.combinatorics_graph_eq_lem_576
  have polynomial_rings_eq_lem_2330 := h.polynomial_rings_eq_lem_2426 c h.matrixAbsDef_16 h.combinatorics_graph_eq_lem_576 (h.polynomial_rings_eq_lem_3186 c) h.polynomial_rings_eq_lem_3744
  have t := h.abs_eq_lem_246 h.polynomial_rings_eq_lem_7172 h.transport h.polynomial_rings_ne_zero_lem_518 h.core_arithmetic_lt_lem_488 h.abelianHeightsDef_528 g
    (h.polynomial_rings_eq_lem_4356 c h.matrixAbsDef_16 h.combinatorics_graph_exists_lem_192 d h.polynomial_rings_eq_lem_3076 h.core_arithmetic_eq_lem_21192) matrix_linear_le_lem_1054 h.artin_galois_eq_lem_9200 polynomial_rings_eq_lem_2330 h.polynomial_rings_eq_lem_4906
  have s := h.polynomial_rings_exists_lem_44 h.polynomial_rings_eq_lem_7172 h.transport (h.polynomial_rings_eq_lem_7028 h.polynomial_rings_eq_lem_2702) t
    (h.polynomial_rings_eq_lem_214 h.polynomial_rings_eq_lem_7172 h.transport h.witt_subspace_eq_lem_3216) h.polynomial_rings_ne_zero_lem_518 h.core_arithmetic_lt_lem_488 h.combinatorics_graph_eq_lem_3318
  have m := h.deg_le_lem_56 h.polynomial_rings_eq_lem_7172 a h.polynomial_rings_eq_lem_636 h.transport s
    (h.polynomial_rings_eq_lem_688 h.polynomial_rings_eq_lem_7172 (h.polynomial_rings_eq_lem_3826 a) h.polynomial_rings_eq_lem_636 h.polyDef_34 s)
  have o := (h.polynomial_rings_eq_lem_6854 h.transport).1
  exact n.polynomial_rings_eq_lem_6216 (n.tot_deg_le_lem_110 h.combinatorics_graph_eq_lem_6222 (n.polynomial_rings_eq_lem_750 h.polynomial_rings_eq_lem_7172 (n.polynomial_rings_eq_lem_5666 h.transport m)
    (n.polynomial_rings_ne_zero_lem_430 (n.polynomial_rings_eq_lem_3598 h.polynomial_rings_eq_lem_2702) h.abelianHeightsDef_528 g matrix_linear_le_lem_1054 h.artin_galois_eq_lem_9200 polynomial_rings_eq_lem_2330) o
    (h.abs_eq_lem_1340 h.combinatorics_graph_exists_lem_192 h.val_lt_lem_298 (h.zeta_lseries_eq_lem h.zeta_lseries_eq_lem_24)) h.combinatorics_graph_eq_lem_1676)
    (n.polynomial_rings_exists_lem_410 (h.mvpoly_poly_irred_exists_lem_4 K h.combinatorics_graph_exists_lem_192 h.parameter h.IsCoreArithmeticLtPred80)))
    (n.polynomial_rings_lt_lem_66 o n.conjugate n.combinatorics_graph_eq_lem_214)

end Arithmetic2.Deduction.SectorPacking
