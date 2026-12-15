module
public import Proofs.MatrixLinear.AbelianHeightsMatrixLinearEq
public import Proofs.CombinatoricsGraph.AbelianHeightsSumEq316

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open Matrix Complex

variable {g : ℕ}

open Arithmetic2.PolynomialRingsNs260 Arithmetic2.MatrixLinearNs88

section Lift

variable {M : ℕ}

def matrixLinearDef_352 (t : matrixDef_596 g) : Derivation ℂ (CoreArithmeticStruct348 g) (CoreArithmeticStruct348 g) :=
  (core_arithmetic_eq_lem_16294 (nonZeroDivisors (combinatoricsGraphDef_514 g)) (combinatoricsGraphDef_398 t)).choose

@[simp]
theorem matrix_linear_eq_lem_11230 (t : matrixDef_596 g) (F : combinatoricsGraphDef_514 g) :
    matrixLinearDef_352 t (algebraMap (combinatoricsGraphDef_514 g) (CoreArithmeticStruct348 g) F) =
      algebraMap (combinatoricsGraphDef_514 g) (CoreArithmeticStruct348 g) (combinatoricsGraphDef_398 t F) :=
  (core_arithmetic_eq_lem_16294 (nonZeroDivisors (combinatoricsGraphDef_514 g)) (combinatoricsGraphDef_398 t)).choose_spec F

theorem matrix_linear_eq_lem_542 (F : combinatoricsGraphDef_64 g) :
    injDef_124 g F = algebraMap (combinatoricsGraphDef_514 g) (CoreArithmeticStruct348 g) (combinatoricsGraphDef_602 g F) := rfl

theorem matrix_linear_eq_zero_lem_516 (j : Fin g) (F : combinatoricsGraphDef_64 g) : coreArithmeticDef_2636 j (injDef_124 g F) = 0 := by
  rw [matrix_linear_eq_lem_542, matrix_linear_eq_zero_lem_1430, combinatorics_graph_eq_zero_lem_156, map_zero]

theorem matrix_linear_eq_lem_8414 (t : matrixDef_596 g) (F : combinatoricsGraphDef_64 g) :
    matrixLinearDef_352 t (injDef_124 g F) =
      injDef_124 g (MatrixLinearNs2920.matrixLinearDef_750 (absDef_104 g) (Pi.single t 1) F) := by
  rw [matrix_linear_eq_lem_542, matrix_linear_eq_lem_11230, combinatorics_graph_eq_lem_3006]
  rfl

def matrixLinearDef_1090 (g : ℕ) : CoreArithmeticStruct348 g := injDef_124 g (combinatoricsGraphDef_670 g)

def matrixLinearDef_370 (g : ℕ) : CoreArithmeticStruct348 g := algebraMap ℂ (CoreArithmeticStruct348 g) (2 * Real.pi * I)

def matrixLinearDef_1528 (s : Multiset (Fin g)) (M : ℕ) (e : CoreArithmeticNs3768 g M) : CoreArithmeticStruct348 g :=
  injDef_124 g (combinatoricsGraphDef_456 s M e)

theorem matrix_linear_eq_lem_4208 (e : CoreArithmeticNs3768 g M) :
    injDef_124 g (matrixSumMatrixDef_10 M e) = matrixLinearDef_1090 g * matrixLinearDef_1528 0 M e := by
  rw [matrixSumMatrixDef_10, map_mul]
  rfl

theorem matrix_linear_ne_zero_lem_92 : matrixLinearDef_1090 g ≠ 0 := by
  refine (map_ne_zero_iff (injDef_124 g) inj_eq_lem_94).2 fun h => ?_
  obtain ⟨t, ht⟩ := abs_eq_lem_376 (g := g)
  obtain ⟨x, -, hx⟩ := combinatorics_graph_eq_of_matrix_lem_146 (τ := IsMatrixSumLePred2 t) ht 1
  have h1 : MatrixLinearNs2920.value_2 x (combinatoricsGraphDef_670 g) = 1 := hx
  rw [h, map_zero] at h1
  exact zero_ne_one h1

def matrixLinearDef_1472 (s : Multiset (Fin g)) (M : ℕ) (e : CoreArithmeticNs3768 g M) : combinatoricsGraphDef_514 g :=
  combinatoricsGraphDef_156 g * combinatoricsGraphDef_94 s M 1 e

def matrixLinearDef_854 (s : Multiset (Fin g)) (M : ℕ) (e : CoreArithmeticNs3768 g M) : CoreArithmeticStruct348 g :=
  algebraMap (combinatoricsGraphDef_514 g) (CoreArithmeticStruct348 g) (matrixLinearDef_1472 s M e)

theorem matrix_linear_ne_zero_lem_352 (e : CoreArithmeticNs3768 g M) : coreArithmeticDef_2682 M e = matrixLinearDef_854 0 M e := rfl

theorem matrix_linear_ne_zero_lem_540 (e : CoreArithmeticNs3768 g M) : matrixLinearDef_854 0 M e ≠ 0 :=
  core_arithmetic_ne_zero_lem_476 M e

theorem matrix_linear_eq_lem_10994 (j : Fin g) (s : Multiset (Fin g)) (e : CoreArithmeticNs3768 g M) :
    coreArithmeticDef_2636 j (matrixLinearDef_854 s M e) = matrixLinearDef_854 (j ::ₘ s) M e := by
  rw [matrixLinearDef_854, matrix_linear_eq_zero_lem_1430, matrixLinearDef_1472, Derivation.leibniz, combinatorics_graph_eq_zero_lem_430,
    combinatorics_graph_eq_lem_4576, smul_zero, add_zero, smul_eq_mul]
  rfl

theorem matrix_linear_eq_zero_lem_138 (s : Multiset (Fin g)) (e : CoreArithmeticNs3768 g M) :
    matrixLinearDef_352 none (matrixLinearDef_854 s M e) = 0 := by
  rw [matrixLinearDef_854, matrix_linear_eq_lem_11230, matrixLinearDef_1472, Derivation.leibniz, combinatorics_graph_eq_zero_lem_368,
    combinatorics_graph_eq_zero_lem_264, smul_zero, smul_zero, add_zero, map_zero]

theorem matrix_linear_eq_lem_4646 (p : matrixDef_580 g) (s : Multiset (Fin g)) (e : CoreArithmeticNs3768 g M) :
    matrixLinearDef_352 (some p) (matrixLinearDef_854 s M e) = matrixLinearDef_370 g * matrixLinearDef_854 (p.1.1 ::ₘ p.1.2 ::ₘ s) M e := by
  have h : combinatoricsGraphDef_398 (some p) (matrixLinearDef_1472 s M e) =
      algebraMap ℂ (combinatoricsGraphDef_514 g) (2 * Real.pi * I) * matrixLinearDef_1472 (p.1.1 ::ₘ p.1.2 ::ₘ s) M e := by
    rw [matrixLinearDef_1472, matrixLinearDef_1472, Derivation.leibniz, combinatorics_graph_eq_zero_lem_368,
      combinatorics_graph_eq_lem_2952, smul_zero, add_zero, smul_eq_mul, Algebra.smul_def]
    ring
  rw [matrixLinearDef_854, matrix_linear_eq_lem_11230, h, map_mul, ← IsScalarTower.algebraMap_apply]
  rfl

private theorem matrix_linear_eq_lem_7376 {ι : Type} [Fintype ι] {U : TopologicalSpace.Opens (ι → ℂ)} {F G : MatrixLinearNs2920 U}
    (h : ∀ x, MatrixLinearNs2920.value_2 x F = MatrixLinearNs2920.value_2 x G) : F = G :=
  Subtype.ext (funext h)

private theorem matrix_linear_eq_lem_3548 (s : Multiset (Fin g)) (e : CoreArithmeticNs3768 g M) (x : absDef_116 g) :
    MatrixLinearNs2920.value_2 x (matrixLinearDef_1472 s M e) = x.1 (.inr none) *
      matrixDef_900 s M (matrixDef_182 fun t => x.1 (.inl t)) ((1 : ℂ) • fun j => x.1 (.inr (some j))) e := rfl

private theorem matrix_linear_eq_lem_2168 (s : Multiset (Fin g)) (e : CoreArithmeticNs3768 g M) (x : absDef_116 g) :
    MatrixLinearNs2920.value_2 x (combinatoricsGraphDef_602 g (combinatoricsGraphDef_456 s M e)) =
      matrixDef_900 s M (matrixDef_182 fun t => x.1 (.inl t)) 0 e := by
  rw [← combinatorics_graph_eq_lem_1666]
  show matrixDef_900 s M _ ((0 : ℂ) • fun j => x.1 (.inr (some j))) e = _
  rw [zero_smul]

private theorem matrix_linear_eq_lem_3106 (s : Multiset (Fin g)) (e : CoreArithmeticNs3768 g M) (x : absDef_104 g) :
    MatrixLinearNs2920.value_2 x (combinatoricsGraphDef_456 s M e) = matrixDef_900 s M (matrixDef_182 x.1) 0 e := rfl

abbrev matrixLinearDef_540 (g M : ℕ) := CoreArithmeticNs3768 g M × CoreArithmeticNs3768 g M × CoreArithmeticNs3768 g M × CoreArithmeticNs3768 g M

def IsSumExistsPred44 (j k : Fin g) (a b : CoreArithmeticNs3768 g M) : CoreArithmeticStruct348 g :=
  matrixLinearDef_854 {j, k} M a * matrixLinearDef_854 0 M b + matrixLinearDef_854 0 M a * matrixLinearDef_854 {j, k} M b -
    matrixLinearDef_854 {j} M a * matrixLinearDef_854 {k} M b - matrixLinearDef_854 {k} M a * matrixLinearDef_854 {j} M b

theorem sum_eq_lem_370 (hM : 0 < M) (h2 : 2 ∣ M) {a b c d : CoreArithmeticNs3768 g M}
    (h : IsCombinatoricsGraphMemPred6 a b c d) :
    ∃ l : matrixLinearDef_540 g M → ℂ, (∀ x, l x ∈ combinatoricsGraphDef_42 M) ∧
      (2 : CoreArithmeticStruct348 g) ^ g * matrixLinearDef_1528 0 M c * matrixLinearDef_1528 0 M d * (matrixLinearDef_854 0 M a * matrixLinearDef_854 0 M b) =
        ∑ x, algebraMap ℂ (CoreArithmeticStruct348 g) (l x) * matrixLinearDef_854 0 M x.1 * matrixLinearDef_854 0 M x.2.1 *
          (matrixLinearDef_1528 0 M x.2.2.1 * matrixLinearDef_1528 0 M x.2.2.2) ∧
      ∀ j k : Fin g, (2 : CoreArithmeticStruct348 g) ^ g * matrixLinearDef_1528 0 M c * matrixLinearDef_1528 0 M d * IsSumExistsPred44 j k a b =
        ∑ x, algebraMap ℂ (CoreArithmeticStruct348 g) (l x) * matrixLinearDef_854 0 M x.1 * matrixLinearDef_854 0 M x.2.1 *
          (matrixLinearDef_1528 {j, k} M x.2.2.1 * matrixLinearDef_1528 0 M x.2.2.2 + matrixLinearDef_1528 0 M x.2.2.1 * matrixLinearDef_1528 {j, k} M x.2.2.2 +
            matrixLinearDef_1528 {j} M x.2.2.1 * matrixLinearDef_1528 {k} M x.2.2.2 + matrixLinearDef_1528 {k} M x.2.2.1 * matrixLinearDef_1528 {j} M x.2.2.2) := by
  obtain ⟨l, hl, H⟩ := sum_eq_of_matrix_lem_108 hM h2 h
  refine ⟨l, hl, ?_, fun j k => ?_⟩
  · have key : (2 : combinatoricsGraphDef_514 g) ^ g * combinatoricsGraphDef_602 g (combinatoricsGraphDef_456 0 M c) * combinatoricsGraphDef_602 g (combinatoricsGraphDef_456 0 M d) *
        (matrixLinearDef_1472 0 M a * matrixLinearDef_1472 0 M b) =
        ∑ x, algebraMap ℂ (combinatoricsGraphDef_514 g) (l x) * matrixLinearDef_1472 0 M x.1 * matrixLinearDef_1472 0 M x.2.1 *
          (combinatoricsGraphDef_602 g (combinatoricsGraphDef_456 0 M x.2.2.1) * combinatoricsGraphDef_602 g (combinatoricsGraphDef_456 0 M x.2.2.2)) := by
      refine matrix_linear_eq_lem_7376 fun x => ?_
      have hx : Siegel (matrixDef_182 fun t => x.1 (.inl t)) := x.2
      have H0 := congrArg (x.1 (.inr none) ^ 2 * ·)
        (H _ hx ((1 : ℂ) • fun j => x.1 (.inr (some j)))).1
      simp only [Finset.mul_sum] at H0
      simp only [map_mul, map_sum, map_pow, map_ofNat, AlgHom.commutes, Algebra.algebraMap_self_apply, matrix_linear_eq_lem_3548,
        matrix_linear_eq_lem_2168]
      convert H0 using 1
      · ring
      · exact Finset.sum_congr rfl fun _ _ => by ring
    have := congrArg (algebraMap (combinatoricsGraphDef_514 g) (CoreArithmeticStruct348 g)) key
    simp only [map_mul, map_sum, map_pow, map_ofNat, ← IsScalarTower.algebraMap_apply] at this
    exact this
  · have key : (2 : combinatoricsGraphDef_514 g) ^ g * combinatoricsGraphDef_602 g (combinatoricsGraphDef_456 0 M c) * combinatoricsGraphDef_602 g (combinatoricsGraphDef_456 0 M d) *
        (matrixLinearDef_1472 {j, k} M a * matrixLinearDef_1472 0 M b + matrixLinearDef_1472 0 M a * matrixLinearDef_1472 {j, k} M b -
          matrixLinearDef_1472 {j} M a * matrixLinearDef_1472 {k} M b - matrixLinearDef_1472 {k} M a * matrixLinearDef_1472 {j} M b) =
        ∑ x, algebraMap ℂ (combinatoricsGraphDef_514 g) (l x) * matrixLinearDef_1472 0 M x.1 * matrixLinearDef_1472 0 M x.2.1 *
          (combinatoricsGraphDef_602 g (combinatoricsGraphDef_456 {j, k} M x.2.2.1) * combinatoricsGraphDef_602 g (combinatoricsGraphDef_456 0 M x.2.2.2) +
            combinatoricsGraphDef_602 g (combinatoricsGraphDef_456 0 M x.2.2.1) * combinatoricsGraphDef_602 g (combinatoricsGraphDef_456 {j, k} M x.2.2.2) +
            combinatoricsGraphDef_602 g (combinatoricsGraphDef_456 {j} M x.2.2.1) * combinatoricsGraphDef_602 g (combinatoricsGraphDef_456 {k} M x.2.2.2) +
            combinatoricsGraphDef_602 g (combinatoricsGraphDef_456 {k} M x.2.2.1) * combinatoricsGraphDef_602 g (combinatoricsGraphDef_456 {j} M x.2.2.2)) := by
      refine matrix_linear_eq_lem_7376 fun x => ?_
      have hx : Siegel (matrixDef_182 fun t => x.1 (.inl t)) := x.2
      have H2 := congrArg (x.1 (.inr none) ^ 2 * ·)
        ((H _ hx ((1 : ℂ) • fun j => x.1 (.inr (some j)))).2 j k)
      simp only [Finset.mul_sum] at H2
      simp only [map_mul, map_sum, map_pow, map_ofNat, map_add, map_sub, AlgHom.commutes, Algebra.algebraMap_self_apply,
        matrix_linear_eq_lem_3548, matrix_linear_eq_lem_2168]
      convert H2 using 1
      · ring
      · exact Finset.sum_congr rfl fun _ _ => by ring
    have := congrArg (algebraMap (combinatoricsGraphDef_514 g) (CoreArithmeticStruct348 g)) key
    simp only [map_mul, map_sum, map_pow, map_ofNat, map_add, map_sub, ← IsScalarTower.algebraMap_apply] at this
    exact this

theorem sum_eq_lem_1790 (hM : 0 < M) (h2 : 2 ∣ M) {a b c d : CoreArithmeticNs3768 g M}
    (h : IsCombinatoricsGraphMemPred6 a b c d) :
    ∃ l : matrixLinearDef_540 g M → ℂ, (∀ x, l x ∈ combinatoricsGraphDef_42 M) ∧
      ∑ x, algebraMap ℂ (CoreArithmeticStruct348 g) (l x) * matrixLinearDef_1528 0 M x.1 * matrixLinearDef_1528 0 M x.2.1 * matrixLinearDef_1528 0 M x.2.2.1 *
        matrixLinearDef_1528 0 M x.2.2.2 = 0 ∧
      ∀ j k : Fin g, (2 : CoreArithmeticStruct348 g) ^ g * matrixLinearDef_1528 0 M c * matrixLinearDef_1528 0 M d *
          (matrixLinearDef_1528 {j} M a * matrixLinearDef_1528 {k} M b + matrixLinearDef_1528 {k} M a * matrixLinearDef_1528 {j} M b) =
        ∑ x, algebraMap ℂ (CoreArithmeticStruct348 g) (l x) * matrixLinearDef_1528 0 M x.1 * matrixLinearDef_1528 0 M x.2.1 * matrixLinearDef_1528 0 M x.2.2.1 *
          matrixLinearDef_1528 {j, k} M x.2.2.2 := by
  obtain ⟨l, hl, H⟩ := combinatorics_graph_prop_of_matrix_sum_lem hM h2 h
  refine ⟨l, hl, ?_, fun j k => ?_⟩
  · have key : ∑ x, algebraMap ℂ (combinatoricsGraphDef_64 g) (l x) * combinatoricsGraphDef_456 0 M x.1 * combinatoricsGraphDef_456 0 M x.2.1 *
        combinatoricsGraphDef_456 0 M x.2.2.1 * combinatoricsGraphDef_456 0 M x.2.2.2 = 0 := by
      refine matrix_linear_eq_lem_7376 fun x => ?_
      simp only [map_mul, map_sum, map_zero, AlgHom.commutes, Algebra.algebraMap_self_apply, matrix_linear_eq_lem_3106]
      exact (H _ x.2).1
    have := congrArg (injDef_124 g) key
    simp only [map_mul, map_sum, map_zero, AlgHom.commutes] at this
    exact this
  · have key : (2 : combinatoricsGraphDef_64 g) ^ g * combinatoricsGraphDef_456 0 M c * combinatoricsGraphDef_456 0 M d *
        (combinatoricsGraphDef_456 {j} M a * combinatoricsGraphDef_456 {k} M b + combinatoricsGraphDef_456 {k} M a * combinatoricsGraphDef_456 {j} M b) =
        ∑ x, algebraMap ℂ (combinatoricsGraphDef_64 g) (l x) * combinatoricsGraphDef_456 0 M x.1 * combinatoricsGraphDef_456 0 M x.2.1 *
          combinatoricsGraphDef_456 0 M x.2.2.1 * combinatoricsGraphDef_456 {j, k} M x.2.2.2 := by
      refine matrix_linear_eq_lem_7376 fun x => ?_
      simp only [map_mul, map_sum, map_add, map_pow, map_ofNat, AlgHom.commutes, Algebra.algebraMap_self_apply,
        matrix_linear_eq_lem_3106]
      exact (H _ x.2).2 j k
    have := congrArg (injDef_124 g) key
    simp only [map_mul, map_sum, map_add, map_pow, map_ofNat, AlgHom.commutes] at this
    exact this

def matrixLinearDef_148 (M : ℕ) (e : CoreArithmeticNs3768 g M) (t : matrixDef_596 g) : CoreArithmeticStruct348 g :=
  injDef_124 g (MatrixLinearNs2920.matrixLinearDef_750 (absDef_104 g) (Pi.single t 1) (matrixSumMatrixDef_10 M e))

@[simp]
theorem matrix_linear_eq_lem_1278 (e : CoreArithmeticNs3768 g M) : matrixLinearDef_148 M e none = matrixLinearDef_1528 0 M e := by
  rw [matrixLinearDef_148, matrixSumMatrixDef_10, Derivation.leibniz, combinatorics_graph_eq_lem_1608, combinatorics_graph_eq_zero_lem_424, ite_eq_left rfl,
    smul_zero, zero_add, smul_eq_mul, mul_one]
  rfl

@[simp]
theorem matrix_linear_eq_lem_8666 (e : CoreArithmeticNs3768 g M) (p : matrixDef_580 g) :
    matrixLinearDef_148 M e (some p) = matrixLinearDef_370 g * matrixLinearDef_1090 g * matrixLinearDef_1528 {p.1.1, p.1.2} M e := by
  rw [matrixLinearDef_148, matrixSumMatrixDef_10, Derivation.leibniz, combinatorics_graph_eq_lem_1608, combinatorics_graph_eq_lem_2270,
    ite_eq_right (Option.some_ne_none p), smul_zero, add_zero, smul_eq_mul, map_mul, map_smul, Algebra.smul_def]
  simp only [matrixLinearDef_370, matrixLinearDef_1090, matrixLinearDef_1528]
  rw [show (p.1.1 ::ₘ p.1.2 ::ₘ 0 : Multiset (Fin g)) = {p.1.1, p.1.2} from rfl]
  ring

def matrixLinearDef_1576 (M : ℕ) (a b : CoreArithmeticNs3768 g M) (t : matrixDef_596 g) : CoreArithmeticStruct348 g :=
  t.elim (2 * matrixLinearDef_854 0 M a * matrixLinearDef_854 0 M b) fun p =>
    matrixLinearDef_370 g * matrixLinearDef_1090 g * IsSumExistsPred44 p.1.1 p.1.2 a b

def submoduleDef_224 (M : ℕ) (a b : CoreArithmeticNs3768 g M) (t : matrixDef_596 g) : CoreArithmeticStruct348 g :=
  t.elim 0 fun p => matrixLinearDef_370 g * matrixLinearDef_1090 g *
    (matrixLinearDef_1528 {p.1.1} M a * matrixLinearDef_1528 {p.1.2} M b + matrixLinearDef_1528 {p.1.2} M a * matrixLinearDef_1528 {p.1.1} M b)

variable {B : Type} [CommRing B] [Algebra B (CoreArithmeticStruct348 g)]

variable (B M) in
def submoduleDef_250 : Submodule B (matrixDef_596 g → CoreArithmeticStruct348 g) := Submodule.span B (Set.range (matrixLinearDef_148 M))

variable (B M) in
def IsSubmoduleAbsExistsPred24 : Submodule B (matrixDef_596 g → CoreArithmeticStruct348 g) :=
  Submodule.span B {v | ∃ a b : CoreArithmeticNs3768 g M, ∃ w ∈ submoduleDef_250 M B,
    v = (matrixLinearDef_854 0 M a * matrixLinearDef_854 0 M b) • w}

theorem matrix_linear_prop_lem_2390 {r e a b : CoreArithmeticNs3768 g M} (ha : IsMatrixLinearEqPred618 a r) (hb : IsMatrixLinearEqPred618 b e) :
    IsCombinatoricsGraphMemPred6 r e a b := by
  intro j
  obtain ⟨h1, h2⟩ := ha j
  obtain ⟨h3, h4⟩ := hb j
  constructor <;> rw [Nat.even_iff] <;> omega

theorem MatrixLinearNs1776.matrix_linear_mem_of_submodule_lem_234 {c : ℕ} {V : Type} [AddCommGroup V] [Module B V]
    (T : MatrixLinearNs1776 g M c B) {N : Submodule B V} {v : V} (r e : CoreArithmeticNs3768 g M)
    (h : ∀ a b, IsMatrixLinearEqPred618 a r → IsMatrixLinearEqPred618 b e → (2 ^ g * T.null a * T.null b) • v ∈ N) : v ∈ N := by
  have key : ∀ (s : CoreArithmeticNs3768 g M) (w : V), (∀ a, IsMatrixLinearEqPred618 a s → T.null a • w ∈ N) → w ∈ N := by
    intro s w hw
    have hle : Ideal.span (T.null '' {a | IsMatrixLinearEqPred618 a s}) ≤ N.comap (LinearMap.toSpanSingleton B V w) := by
      rw [Ideal.span_le]
      rintro _ ⟨a, ha, rfl⟩
      simpa using hw a ha
    rw [T.ideal_abs_eq_fld s, top_le_iff] at hle
    have h1 : (1 : B) ∈ N.comap (LinearMap.toSpanSingleton B V w) := hle ▸ Submodule.mem_top
    simpa using h1
  have h2 : (2 ^ g : B) • v ∈ N := key r _ fun a ha => key e _ fun b hb => by
    rw [smul_smul, smul_smul]
    convert h a b ha hb using 2
    ring
  obtain ⟨u, hu⟩ := T.core_arithmetic_prop_of_prime_lem_32.pow g
  have h3 := N.smul_mem (↑u⁻¹ : B) h2
  rwa [← hu, smul_smul, Units.inv_mul, one_smul] at h3

theorem MatrixLinearNs1776.matrix_linear_eq_lem_7344 {c : ℕ} (T : MatrixLinearNs1776 g M c B) (a : CoreArithmeticNs3768 g M) :
    algebraMap B (CoreArithmeticStruct348 g) (T.null a) = matrixLinearDef_1090 g * matrixLinearDef_1528 0 M a := by
  rw [T.prop_fld_788, matrix_linear_eq_lem_4208]

theorem MatrixLinearNs1776.matrix_linear_mem_lem_914 {c : ℕ} (hM : 0 < M) (h2 : 2 ∣ M) (T : MatrixLinearNs1776 g M c B)
    (r e : CoreArithmeticNs3768 g M) : matrixLinearDef_1090 g • submoduleDef_224 M r e ∈ submoduleDef_250 M B := by
  refine T.matrix_linear_mem_of_submodule_lem_234 r e fun a b ha hb => ?_
  obtain ⟨l, hl, H0, H2⟩ := sum_eq_lem_1790 hM h2 (matrix_linear_prop_lem_2390 ha hb)
  choose β hβ using fun x => T.matrix_linear_eq_lem_11204 hM (hl x)
  have heq : (2 ^ g * T.null a * T.null b) • (matrixLinearDef_1090 g • submoduleDef_224 M r e) =
      ∑ x, (β x * T.null x.1 * T.null x.2.1 * T.null x.2.2.1) • matrixLinearDef_148 M x.2.2.2 := by
    funext t
    simp only [Finset.sum_apply, Pi.smul_apply]
    simp only [Algebra.smul_def, Algebra.algebraMap_self_apply, map_mul, map_pow, map_ofNat, T.matrix_linear_eq_lem_7344, hβ]
    cases t with
    | none =>
      have := congrArg (matrixLinearDef_1090 g ^ 3 * ·) H0
      simp only [Finset.mul_sum, mul_zero] at this
      simp only [submoduleDef_224, Option.elim_none, mul_zero, matrix_linear_eq_lem_1278]
      refine (Eq.trans (Finset.sum_congr rfl fun x _ => ?_) this).symm
      ring
    | some p =>
      have := congrArg (matrixLinearDef_1090 g ^ 4 * matrixLinearDef_370 g * ·) (H2 p.1.1 p.1.2)
      simp only [Finset.mul_sum] at this
      simp only [submoduleDef_224, Option.elim_some, matrix_linear_eq_lem_8666]
      convert this using 1
      · ring
      · exact Finset.sum_congr rfl fun x _ => by ring
  rw [heq]
  exact Submodule.sum_mem _ fun x _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

theorem MatrixLinearNs1776.matrix_linear_mem_lem_2170 {c : ℕ} (hM : 0 < M) (h2 : 2 ∣ M) (T : MatrixLinearNs1776 g M c B)
    (a b : CoreArithmeticNs3768 g M) : (matrixLinearDef_1090 g)⁻¹ • matrixLinearDef_1576 M a b ∈ IsSubmoduleAbsExistsPred24 M B := by
  refine T.matrix_linear_mem_of_submodule_lem_234 a b fun c₁ c₂ hc₁ hc₂ => ?_
  obtain ⟨l, hl, H0, H2⟩ := sum_eq_lem_370 hM h2 (matrix_linear_prop_lem_2390 hc₁ hc₂)
  choose β hβ using fun x => T.matrix_linear_eq_lem_11204 hM (hl x)
  have hκ := matrix_linear_ne_zero_lem_92 (g := g)
  have heq : (2 ^ g * T.null c₁ * T.null c₂) • ((matrixLinearDef_1090 g)⁻¹ • matrixLinearDef_1576 M a b) =
      ∑ x, β x • ((matrixLinearDef_854 0 M x.1 * matrixLinearDef_854 0 M x.2.1) • (T.null x.2.2.1 • matrixLinearDef_148 M x.2.2.2 +
        T.null x.2.2.2 • matrixLinearDef_148 M x.2.2.1 + matrixLinearDef_1090 g • submoduleDef_224 M x.2.2.1 x.2.2.2)) := by
    funext t
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.add_apply]
    simp only [Algebra.smul_def, Algebra.algebraMap_self_apply, map_mul, map_pow, map_ofNat, T.matrix_linear_eq_lem_7344, hβ]
    cases t with
    | none =>
      have := congrArg (2 * matrixLinearDef_1090 g * ·) H0
      simp only [Finset.mul_sum] at this
      simp only [matrixLinearDef_1576, submoduleDef_224, Option.elim_none, mul_zero, add_zero, matrix_linear_eq_lem_1278]
      convert this using 1
      · field_simp
      · exact Finset.sum_congr rfl fun x _ => by ring
    | some p =>
      have := congrArg (matrixLinearDef_1090 g ^ 2 * matrixLinearDef_370 g * ·) (H2 p.1.1 p.1.2)
      simp only [Finset.mul_sum] at this
      simp only [matrixLinearDef_1576, submoduleDef_224, Option.elim_some, matrix_linear_eq_lem_8666]
      convert this using 1
      · field_simp
      · exact Finset.sum_congr rfl fun x _ => by ring
  rw [heq]
  refine Submodule.sum_mem _ fun x _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨x.1, x.2.1, _, ?_, rfl⟩)
  exact add_mem (add_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))) (T.matrix_linear_mem_lem_914 hM h2 _ _)

end Lift

end Arithmetic2.AbelianHeights
