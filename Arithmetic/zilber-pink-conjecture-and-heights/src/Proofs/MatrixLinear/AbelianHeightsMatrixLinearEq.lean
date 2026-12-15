module
public import Proofs.CoreArithmetic.AbelianHeightsCoreArithmeticStruct348
public import Proofs.CombinatoricsGraph.AbelianHeightsCombinatoricsGraph42
public import Proofs.MatrixLinear.MatrixLinearNs88SubmoduleAbsMem

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open Matrix Complex

variable {g : ℕ}

open Arithmetic2.PolynomialRingsNs260 Arithmetic2.MatrixLinearNs88

private theorem matrix_linear_eq_lem_13468 (F : combinatoricsGraphDef_64 g) :
    injDef_124 g F = algebraMap (combinatoricsGraphDef_514 g) (CoreArithmeticStruct348 g) (combinatoricsGraphDef_602 g F) := rfl

theorem matrix_linear_eq_zero_lem_1042 (j : Fin g) (x : FractionRing (combinatoricsGraphDef_64 g)) :
    coreArithmeticDef_2636 j (coreArithmeticDef_1292 g x) = 0 := by
  have hb : ∀ F : combinatoricsGraphDef_64 g,
      coreArithmeticDef_2636 j (coreArithmeticDef_1292 g (algebraMap (combinatoricsGraphDef_64 g) (FractionRing (combinatoricsGraphDef_64 g)) F)) = 0 := by
    intro F
    rw [coreArithmeticDef_1292, IsFractionRing.lift_algebraMap]
    change coreArithmeticDef_2636 j (injDef_124 g F) = 0
    rw [matrix_linear_eq_lem_13468, matrix_linear_eq_zero_lem_1430, combinatorics_graph_eq_zero_lem_156, map_zero]
  obtain ⟨p, q, -, rfl⟩ := IsFractionRing.div_surjective (A := combinatoricsGraphDef_64 g) x
  rw [map_div₀, Derivation.leibniz_div, hb, hb]
  simp

private theorem matrix_linear_ne_zero_lem_440 {M : ℕ} (hM : 0 < M) : matrixLinearDef_1310 M ^ (8 * M) = exp (2 * Real.pi * I / M) := by
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  rw [matrixLinearDef_1310, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  field_simp

theorem MatrixLinearNs1776.matrix_linear_eq_lem_11204 {M c : ℕ} {B : Type} [CommRing B] [Algebra B (CoreArithmeticStruct348 g)] (hM : 0 < M)
    (T : MatrixLinearNs1776 g M c B) {x : ℂ} (hx : x ∈ combinatoricsGraphDef_42 M) :
    ∃ b : B, algebraMap B (CoreArithmeticStruct348 g) b = algebraMap ℂ (CoreArithmeticStruct348 g) x := by
  rw [combinatoricsGraphDef_42] at hx
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rw [Set.mem_singleton_iff] at hx
    subst hx
    exact ⟨T.root ^ (8 * M), by rw [map_pow, T.prop_fld_46, ← map_pow, matrix_linear_ne_zero_lem_440 hM]⟩
  | algebraMap n => exact ⟨n, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨⟨b, hb⟩, b', hb'⟩ := And.intro hx hy
    exact ⟨b + b', by rw [(algebraMap B (CoreArithmeticStruct348 g)).map_add, (algebraMap ℂ (CoreArithmeticStruct348 g)).map_add, hb, hb']⟩
  | mul x y _ _ hx hy =>
    obtain ⟨⟨b, hb⟩, b', hb'⟩ := And.intro hx hy
    exact ⟨b * b', by rw [(algebraMap B (CoreArithmeticStruct348 g)).map_mul, (algebraMap ℂ (CoreArithmeticStruct348 g)).map_mul, hb, hb']⟩

private abbrev CoreArithmeticNs2110 (g M : ℕ) :=
  CoreArithmeticNs3768 g M × CoreArithmeticNs3768 g M × CoreArithmeticNs3768 g M × CoreArithmeticNs3768 g M

private theorem matrix_linear_mem_of_ideal_submodule_lem {B V : Type} [CommRing B] [AddCommGroup V] [Module B V] {S : Submodule B V}
    {v : V} {s : Set B} (hs : Ideal.span s = ⊤) (h : ∀ β ∈ s, β • v ∈ S) : v ∈ S := by
  have hle : Ideal.span s ≤ S.comap (LinearMap.toSpanSingleton B V v) :=
    Ideal.span_le.2 fun β hβ => by simpa using h β hβ
  rw [hs] at hle
  simpa using hle (Submodule.mem_top : (1 : B) ∈ ⊤)

private theorem matrix_linear_prop_lem_118 {M : ℕ} (hM : 0 < M) (h2 : 2 ∣ M) (a b c : CoreArithmeticNs3768 g M) :
    ∃ s : CoreArithmeticNs3768 g M, ∀ d, IsMatrixLinearEqPred618 d s → IsCombinatoricsGraphMemPred6 a b c d := by
  have hM2 : 2 ≤ M := Nat.le_of_dvd hM h2
  refine ⟨(fun j => ⟨((a.1 j : ℕ) + b.1 j + c.1 j) % 2, by omega⟩,
    fun j => ⟨((a.2 j : ℕ) + b.2 j + c.2 j) % 2, by omega⟩), fun d hd j => ?_⟩
  have h1 : (d.1 j : ℕ) % 2 = ((a.1 j : ℕ) + b.1 j + c.1 j) % 2 % 2 := (hd j).1
  have h_eq_hyp_8490 : (d.2 j : ℕ) % 2 = ((a.2 j : ℕ) + b.2 j + c.2 j) % 2 % 2 := (hd j).2
  constructor <;> rw [Nat.even_iff] <;> omega

private theorem MatrixLinearNs1776.matrix_linear_mem_of_submodule_lem_212 {M c₀ : ℕ} {B V : Type} [CommRing B] [Algebra B (CoreArithmeticStruct348 g)]
    [AddCommGroup V] [Module B V] (hM : 0 < M) (h2 : 2 ∣ M) (T : MatrixLinearNs1776 g M c₀ B) {S : Submodule B V}
    {v : V} (a b : CoreArithmeticNs3768 g M) (n : ℕ)
    (h : ∀ c d, IsCombinatoricsGraphMemPred6 a b c d → ((2 : B) ^ n * T.null c * T.null d) • v ∈ S) : v ∈ S := by
  refine matrix_linear_mem_of_ideal_submodule_lem (T.ideal_abs_eq_fld a) ?_
  rintro _ ⟨c, -, rfl⟩
  obtain ⟨s, hs⟩ := matrix_linear_prop_lem_118 hM h2 a b c
  refine matrix_linear_mem_of_ideal_submodule_lem (T.ideal_abs_eq_fld s) ?_
  rintro _ ⟨d, hd, rfl⟩
  rw [smul_smul, ← Submodule.smul_mem_iff_of_isUnit S (T.core_arithmetic_prop_of_prime_lem_32.pow n), smul_smul]
  convert h c d (hs d hd) using 2
  ring

private theorem MatrixLinearNs1776.matrix_linear_eq_zero_lem_1430 {M c : ℕ} {B : Type} [CommRing B]
    [Algebra B (CoreArithmeticStruct348 g)] (T : MatrixLinearNs1776 g M c B) (j : Fin g) (b : B) :
    coreArithmeticDef_2636 j (algebraMap B (CoreArithmeticStruct348 g) b) = 0 := by
  obtain ⟨x, hx⟩ := RingHom.mem_range.1 (T.mem_range b)
  rw [← hx, matrix_linear_eq_zero_lem_1042]

private def MatrixLinearNs1776.matrixLinearDef_750 {M c : ℕ} {B : Type} [CommRing B] [Algebra B (CoreArithmeticStruct348 g)]
    (T : MatrixLinearNs1776 g M c B) (j : Fin g) : Derivation B (CoreArithmeticStruct348 g) (CoreArithmeticStruct348 g) :=
  Derivation.mk'
    { toFun := coreArithmeticDef_2636 j
      map_add' := (coreArithmeticDef_2636 j).map_add
      map_smul' := fun b f => by
        simp only [RingHom.id_apply, Algebra.smul_def, Derivation.leibniz, T.matrix_linear_eq_zero_lem_1430,
          mul_zero, add_zero, Algebra.algebraMap_self_apply] }
    fun f f' => (coreArithmeticDef_2636 j).leibniz f f'

private theorem MatrixLinearNs1776.matrix_linear_eq_lem_3016 {M c : ℕ} {B : Type} [CommRing B] [Algebra B (CoreArithmeticStruct348 g)]
    (T : MatrixLinearNs1776 g M c B) (j : Fin g) (f : CoreArithmeticStruct348 g) : T.matrixLinearDef_750 j f = coreArithmeticDef_2636 j f := rfl

private theorem matrix_linear_eq_lem_4520 (M : ℕ) (j : Fin g) (a : CoreArithmeticNs3768 g M) :
    coreArithmeticDef_2636 j (algebraMap (combinatoricsGraphDef_514 g) (CoreArithmeticStruct348 g) (combinatoricsGraphDef_348 M a)) =
      algebraMap (combinatoricsGraphDef_514 g) (CoreArithmeticStruct348 g) (combinatoricsGraphDef_156 g * combinatoricsGraphDef_94 {j} M 1 a) := by
  rw [matrix_linear_eq_zero_lem_1430, combinatoricsGraphDef_348, Derivation.leibniz,
    combinatorics_graph_eq_zero_lem_430, combinatorics_graph_eq_lem_4576, smul_zero, add_zero, smul_eq_mul, Multiset.cons_zero]

private def IsMatrixLinearEqPred800 (M : ℕ) (b : CoreArithmeticNs3768 g M) : CoreArithmeticStruct348 g :=
  algebraMap (combinatoricsGraphDef_514 g) (CoreArithmeticStruct348 g) (combinatoricsGraphDef_156 g ^ 4 * combinatoricsGraphDef_94 0 M 2 b)

private theorem matrix_linear_eq_lem_4836 {f f' : combinatoricsGraphDef_514 g} (h : ∀ x, MatrixLinearNs2920.value_2 x f = MatrixLinearNs2920.value_2 x f') :
    f = f' := Subtype.ext (funext h)

private theorem matrix_linear_eq_lem_8680 (x : absDef_116 g) (s : Multiset (Fin g)) (M : ℕ) (r : ℂ)
    (c : CoreArithmeticNs3768 g M) : MatrixLinearNs2920.value_2 x (combinatoricsGraphDef_94 s M r c) =
      matrixDef_900 s M (matrixDef_182 fun t => x.1 (.inl t)) (r • fun j => x.1 (.inr (some j))) c := rfl

private theorem matrix_linear_eq_lem_12470 (x : absDef_116 g) : MatrixLinearNs2920.value_2 x (combinatoricsGraphDef_156 g) = x.1 (.inr none) := rfl

private theorem matrix_linear_eq_lem_684 (x : absDef_116 g) :
    MatrixLinearNs2920.value_2 x (combinatoricsGraphDef_602 g (combinatoricsGraphDef_670 g)) = x.1 (.inl none) := rfl

private theorem matrix_linear_eq_lem_2168 (x : absDef_116 g) (s : Multiset (Fin g)) (M : ℕ)
    (c : CoreArithmeticNs3768 g M) : MatrixLinearNs2920.value_2 x (combinatoricsGraphDef_602 g (combinatoricsGraphDef_456 s M c)) =
      matrixDef_900 s M (matrixDef_182 fun t => x.1 (.inl t)) 0 c := rfl

private theorem matrix_linear_prop_of_matrix_sum_lem_2 {M : ℕ} {a b c d : CoreArithmeticNs3768 g M} (l : CoreArithmeticNs2110 g M → ℂ)
    (hl : ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ → ∀ (z : Fin g → ℂ) (j : Fin g),
      (2 : ℂ) ^ g * matrixDef_900 0 M τ 0 c * matrixDef_900 0 M τ 0 d *
          (matrixDef_900 0 M τ z b * matrixDef_900 {j} M τ z a - matrixDef_900 0 M τ z a * matrixDef_900 {j} M τ z b) =
        ∑ x : CoreArithmeticNs2110 g M, l x * matrixDef_900 0 M τ z x.1 * matrixDef_900 0 M τ z x.2.1 *
          matrixDef_900 0 M τ 0 x.2.2.1 * matrixDef_900 {j} M τ 0 x.2.2.2) (j : Fin g) :
    (2 : CoreArithmeticStruct348 g) ^ g * injDef_124 g (matrixSumMatrixDef_10 M c) * injDef_124 g (matrixSumMatrixDef_10 M d) *
        (coreArithmeticDef_2682 M b * coreArithmeticDef_2636 j (coreArithmeticDef_2682 M a) -
          coreArithmeticDef_2682 M a * coreArithmeticDef_2636 j (coreArithmeticDef_2682 M b)) =
      ∑ x : CoreArithmeticNs2110 g M, algebraMap ℂ (CoreArithmeticStruct348 g) (l x) * coreArithmeticDef_2682 M x.1 * coreArithmeticDef_2682 M x.2.1 *
        injDef_124 g (matrixSumMatrixDef_10 M x.2.2.1) * coreArithmeticDef_194 M x.2.2.2 j := by
  have hA :
      (2 : combinatoricsGraphDef_514 g) ^ g * combinatoricsGraphDef_602 g (matrixSumMatrixDef_10 M c) * combinatoricsGraphDef_602 g (matrixSumMatrixDef_10 M d) *
          (combinatoricsGraphDef_348 M b * (combinatoricsGraphDef_156 g * combinatoricsGraphDef_94 {j} M 1 a) -
            combinatoricsGraphDef_348 M a * (combinatoricsGraphDef_156 g * combinatoricsGraphDef_94 {j} M 1 b)) =
        ∑ x : CoreArithmeticNs2110 g M, algebraMap ℂ (combinatoricsGraphDef_514 g) (l x) * combinatoricsGraphDef_348 M x.1 * combinatoricsGraphDef_348 M x.2.1 *
          combinatoricsGraphDef_602 g (matrixSumMatrixDef_10 M x.2.2.1) * combinatoricsGraphDef_602 g (combinatoricsGraphDef_670 g * combinatoricsGraphDef_456 {j} M x.2.2.2) := by
    refine matrix_linear_eq_lem_4836 fun x => ?_
    have h := congrArg (fun t => x.1 (.inr none) ^ 2 * x.1 (.inl none) ^ 2 * t)
      (hl _ x.2 (fun j => x.1 (.inr (some j))) j)
    simp only [Finset.mul_sum] at h
    simp only [map_mul, map_sub, map_sum, map_pow, map_ofNat, AlgHom.commutes, Algebra.algebraMap_self_apply,
      combinatoricsGraphDef_348, matrixSumMatrixDef_10, matrix_linear_eq_lem_8680, matrix_linear_eq_lem_12470, matrix_linear_eq_lem_684,
      matrix_linear_eq_lem_2168, one_smul]
    convert h using 1
    · ring
    · exact Finset.sum_congr rfl fun _ _ => by ring
  have h := congrArg (algebraMap (combinatoricsGraphDef_514 g) (CoreArithmeticStruct348 g)) hA
  simp only [map_mul, map_sub, map_sum, map_pow, map_ofNat,
    ← IsScalarTower.algebraMap_apply ℂ (combinatoricsGraphDef_514 g) (CoreArithmeticStruct348 g)] at h
  simp only [coreArithmeticDef_2682, matrix_linear_eq_lem_4520, coreArithmeticDef_194, matrix_linear_eq_lem_13468, map_mul]
  linear_combination h

private theorem matrix_linear_prop_of_matrix_sum_lem_14 {M : ℕ} {e b c d : CoreArithmeticNs3768 g M} (l : CoreArithmeticNs2110 g M → ℂ)
    (hl : ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ → ∀ (z : Fin g → ℂ) (j : Fin g),
      (2 : ℂ) ^ (g + 1) * matrixDef_900 {j} M τ 0 e * matrixDef_900 0 M τ ((2 : ℂ) • z) b *
          matrixDef_900 0 M τ 0 c * matrixDef_900 0 M τ 0 d =
        ∑ x : CoreArithmeticNs2110 g M, l x * matrixDef_900 0 M τ z x.1 * matrixDef_900 0 M τ z x.2.1 *
          (matrixDef_900 0 M τ z x.2.2.2 * matrixDef_900 {j} M τ z x.2.2.1 -
            matrixDef_900 0 M τ z x.2.2.1 * matrixDef_900 {j} M τ z x.2.2.2)) (j : Fin g) :
    (2 : CoreArithmeticStruct348 g) ^ (g + 1) * coreArithmeticDef_194 M e j * IsMatrixLinearEqPred800 M b * injDef_124 g (matrixSumMatrixDef_10 M c) *
        injDef_124 g (matrixSumMatrixDef_10 M d) =
      injDef_124 g (combinatoricsGraphDef_670 g) ^ 3 * ∑ x : CoreArithmeticNs2110 g M, algebraMap ℂ (CoreArithmeticStruct348 g) (l x) *
        coreArithmeticDef_2682 M x.1 * coreArithmeticDef_2682 M x.2.1 *
        (coreArithmeticDef_2682 M x.2.2.2 * coreArithmeticDef_2636 j (coreArithmeticDef_2682 M x.2.2.1) -
          coreArithmeticDef_2682 M x.2.2.1 * coreArithmeticDef_2636 j (coreArithmeticDef_2682 M x.2.2.2)) := by
  have hA :
      (2 : combinatoricsGraphDef_514 g) ^ (g + 1) * combinatoricsGraphDef_602 g (combinatoricsGraphDef_670 g * combinatoricsGraphDef_456 {j} M e) *
          (combinatoricsGraphDef_156 g ^ 4 * combinatoricsGraphDef_94 0 M 2 b) * combinatoricsGraphDef_602 g (matrixSumMatrixDef_10 M c) *
          combinatoricsGraphDef_602 g (matrixSumMatrixDef_10 M d) =
        combinatoricsGraphDef_602 g (combinatoricsGraphDef_670 g) ^ 3 * ∑ x : CoreArithmeticNs2110 g M, algebraMap ℂ (combinatoricsGraphDef_514 g) (l x) *
          combinatoricsGraphDef_348 M x.1 * combinatoricsGraphDef_348 M x.2.1 *
          (combinatoricsGraphDef_348 M x.2.2.2 * (combinatoricsGraphDef_156 g * combinatoricsGraphDef_94 {j} M 1 x.2.2.1) -
            combinatoricsGraphDef_348 M x.2.2.1 * (combinatoricsGraphDef_156 g * combinatoricsGraphDef_94 {j} M 1 x.2.2.2)) := by
    refine matrix_linear_eq_lem_4836 fun x => ?_
    have h := congrArg (fun t => x.1 (.inl none) ^ 3 * x.1 (.inr none) ^ 4 * t)
      (hl _ x.2 (fun j => x.1 (.inr (some j))) j)
    simp only [Finset.mul_sum] at h
    simp only [map_mul, map_sub, map_sum, map_pow, map_ofNat, AlgHom.commutes, Algebra.algebraMap_self_apply,
      combinatoricsGraphDef_348, matrixSumMatrixDef_10, matrix_linear_eq_lem_8680, matrix_linear_eq_lem_12470, matrix_linear_eq_lem_684,
      matrix_linear_eq_lem_2168, one_smul, Finset.mul_sum]
    convert h using 1
    · ring
    · exact Finset.sum_congr rfl fun _ _ => by ring
  have h := congrArg (algebraMap (combinatoricsGraphDef_514 g) (CoreArithmeticStruct348 g)) hA
  simp only [map_mul, map_sub, map_sum, map_pow, map_ofNat,
    ← IsScalarTower.algebraMap_apply ℂ (combinatoricsGraphDef_514 g) (CoreArithmeticStruct348 g)] at h
  simp only [coreArithmeticDef_2682, matrix_linear_eq_lem_4520, coreArithmeticDef_194, IsMatrixLinearEqPred800, matrix_linear_eq_lem_13468,
    map_mul, map_pow]
  linear_combination h

private theorem matrix_linear_prop_of_matrix_sum_lem {M : ℕ} {c : CoreArithmeticNs3768 g M} (l : CoreArithmeticNs2110 g M → ℂ)
    (hl : ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ → ∀ z : Fin g → ℂ,
      (2 : ℂ) ^ g * matrixDef_900 0 M τ z c ^ 4 =
        ∑ x : CoreArithmeticNs2110 g M, l x * matrixDef_900 0 M τ ((2 : ℂ) • z) x.1 * matrixDef_900 0 M τ 0 x.2.1 *
          matrixDef_900 0 M τ 0 x.2.2.1 * matrixDef_900 0 M τ 0 x.2.2.2) :
    injDef_124 g (combinatoricsGraphDef_670 g) ^ 3 * ((2 : CoreArithmeticStruct348 g) ^ g * coreArithmeticDef_2682 M c ^ 4) =
      ∑ x : CoreArithmeticNs2110 g M, algebraMap ℂ (CoreArithmeticStruct348 g) (l x) * IsMatrixLinearEqPred800 M x.1 * injDef_124 g (matrixSumMatrixDef_10 M x.2.1) *
        injDef_124 g (matrixSumMatrixDef_10 M x.2.2.1) * injDef_124 g (matrixSumMatrixDef_10 M x.2.2.2) := by
  have hA :
      combinatoricsGraphDef_602 g (combinatoricsGraphDef_670 g) ^ 3 * ((2 : combinatoricsGraphDef_514 g) ^ g * combinatoricsGraphDef_348 M c ^ 4) =
        ∑ x : CoreArithmeticNs2110 g M, algebraMap ℂ (combinatoricsGraphDef_514 g) (l x) * (combinatoricsGraphDef_156 g ^ 4 * combinatoricsGraphDef_94 0 M 2 x.1) *
          combinatoricsGraphDef_602 g (matrixSumMatrixDef_10 M x.2.1) * combinatoricsGraphDef_602 g (matrixSumMatrixDef_10 M x.2.2.1) *
          combinatoricsGraphDef_602 g (matrixSumMatrixDef_10 M x.2.2.2) := by
    refine matrix_linear_eq_lem_4836 fun x => ?_
    have h := congrArg (fun t => x.1 (.inl none) ^ 3 * x.1 (.inr none) ^ 4 * t)
      (hl _ x.2 (fun j => x.1 (.inr (some j))))
    simp only [Finset.mul_sum] at h
    simp only [map_mul, map_sum, map_pow, map_ofNat, AlgHom.commutes, Algebra.algebraMap_self_apply,
      combinatoricsGraphDef_348, matrixSumMatrixDef_10, matrix_linear_eq_lem_8680, matrix_linear_eq_lem_12470, matrix_linear_eq_lem_684,
      matrix_linear_eq_lem_2168, one_smul]
    convert h using 1
    · ring
    · exact Finset.sum_congr rfl fun _ _ => by ring
  have h := congrArg (algebraMap (combinatoricsGraphDef_514 g) (CoreArithmeticStruct348 g)) hA
  simp only [map_mul, map_sum, map_pow, map_ofNat,
    ← IsScalarTower.algebraMap_apply ℂ (combinatoricsGraphDef_514 g) (CoreArithmeticStruct348 g)] at h
  simp only [coreArithmeticDef_2682, IsMatrixLinearEqPred800, matrix_linear_eq_lem_13468, map_mul, map_pow]
  linear_combination h

private theorem matrix_linear_ne_zero_lem_642 : injDef_124 g (combinatoricsGraphDef_670 g) ≠ 0 := fun h => by
  obtain ⟨t, ht⟩ := abs_eq_lem_376 (g := g)
  exact one_ne_zero (congrArg (fun f : combinatoricsGraphDef_64 g => f.1 ⟨fun o => o.elim 1 t, ht⟩)
    (inj_eq_lem_94 (h.trans (injDef_124 g).map_zero.symm)) : (1 : ℂ) = 0)

private theorem MatrixLinearNs1776.submodule_abs_exists_lem_36 {M c : ℕ} {B : Type} [CommRing B] [Algebra B (CoreArithmeticStruct348 g)] (hM : 0 < M)
    (h2 : 2 ∣ M) (T : MatrixLinearNs1776 g M c B) (a b : CoreArithmeticNs3768 g M) :
    (fun j : Fin g => coreArithmeticDef_2682 M b * T.matrixLinearDef_750 j (coreArithmeticDef_2682 M a) -
      coreArithmeticDef_2682 M a * T.matrixLinearDef_750 j (coreArithmeticDef_2682 M b)) ∈
        Submodule.span B {v : Fin g → CoreArithmeticStruct348 g | ∃ w ∈ abs_exists_lem_108 B (coreArithmeticDef_2682 (g := g) M) 2, ∃ e,
          v = w • coreArithmeticDef_194 M e} := by
  refine T.matrix_linear_mem_of_submodule_lem_212 hM h2 a b g fun c₁ d hcd => ?_
  obtain ⟨l, hl, hrel⟩ := matrix_sum_eq_lem_2 hM h2 hcd
  choose β hβ using fun x => T.matrix_linear_eq_lem_11204 hM (hl x)
  have key : ((2 : B) ^ g * T.null c₁ * T.null d) • (fun j => coreArithmeticDef_2682 M b *
      T.matrixLinearDef_750 j (coreArithmeticDef_2682 M a) - coreArithmeticDef_2682 M a * T.matrixLinearDef_750 j (coreArithmeticDef_2682 M b)) =
      ∑ x : CoreArithmeticNs2110 g M, (β x * T.null x.2.2.1) •
        ((coreArithmeticDef_2682 M x.1 * coreArithmeticDef_2682 M x.2.1) • coreArithmeticDef_194 M x.2.2.2) := by
    funext j
    simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    simp only [Algebra.smul_def, map_mul (algebraMap B _), map_pow (algebraMap B _), map_ofNat (algebraMap B _),
      T.prop_fld_788, hβ, MatrixLinearNs1776.matrix_linear_eq_lem_3016]
    exact (matrix_linear_prop_of_matrix_sum_lem_2 l hrel j).trans (Finset.sum_congr rfl fun x _ => by ring)
  rw [key]
  exact Submodule.sum_mem _ fun x _ => Submodule.smul_mem _ _ (Submodule.subset_span
    ⟨_, matrix_linear_mem_lem_2338 (submodule_mem_lem_252 _ x.1) (submodule_mem_lem_252 _ x.2.1), x.2.2.2, rfl⟩)

private theorem MatrixLinearNs1776.submodule_abs_exists_lem_78 {M c : ℕ} {B : Type} [CommRing B] [Algebra B (CoreArithmeticStruct348 g)]
    (hM : 0 < M) (h2 : 2 ∣ M) (T : MatrixLinearNs1776 g M c B) (b e : CoreArithmeticNs3768 g M) :
    (IsMatrixLinearEqPred800 M b / injDef_124 g (combinatoricsGraphDef_670 g) ^ 3) • coreArithmeticDef_194 M e ∈
      Submodule.span B {v : Fin g → CoreArithmeticStruct348 g | ∃ w ∈ abs_exists_lem_108 B (coreArithmeticDef_2682 (g := g) M) 2, ∃ a b,
        v = w • fun j : Fin g =>
        coreArithmeticDef_2682 M b * T.matrixLinearDef_750 j (coreArithmeticDef_2682 M a) -
          coreArithmeticDef_2682 M a * T.matrixLinearDef_750 j (coreArithmeticDef_2682 M b)} := by
  refine T.matrix_linear_mem_of_submodule_lem_212 hM h2 e b (g + 1) fun c₁ d hcd => ?_
  obtain ⟨l, hl, hrel⟩ := matrix_sum_eq_lem_122 hM h2 hcd
  choose β hβ using fun x => T.matrix_linear_eq_lem_11204 hM (hl x)
  have hκ := pow_ne_zero 3 (matrix_linear_ne_zero_lem_642 (g := g))
  have key : ((2 : B) ^ (g + 1) * T.null c₁ * T.null d) •
      ((IsMatrixLinearEqPred800 M b / injDef_124 g (combinatoricsGraphDef_670 g) ^ 3) • coreArithmeticDef_194 M e) =
      ∑ x : CoreArithmeticNs2110 g M, β x • ((coreArithmeticDef_2682 M x.1 * coreArithmeticDef_2682 M x.2.1) • fun j =>
        coreArithmeticDef_2682 M x.2.2.2 * T.matrixLinearDef_750 j (coreArithmeticDef_2682 M x.2.2.1) -
          coreArithmeticDef_2682 M x.2.2.1 * T.matrixLinearDef_750 j (coreArithmeticDef_2682 M x.2.2.2)) := by
    funext j
    simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    simp only [Algebra.smul_def, map_mul (algebraMap B _), map_pow (algebraMap B _), map_ofNat (algebraMap B _),
      T.prop_fld_788, hβ, MatrixLinearNs1776.matrix_linear_eq_lem_3016]
    calc _ = (2 : CoreArithmeticStruct348 g) ^ (g + 1) * coreArithmeticDef_194 M e j * IsMatrixLinearEqPred800 M b *
          injDef_124 g (matrixSumMatrixDef_10 M c₁) * injDef_124 g (matrixSumMatrixDef_10 M d) / injDef_124 g (combinatoricsGraphDef_670 g) ^ 3 := by
          ring
      _ = injDef_124 g (combinatoricsGraphDef_670 g) ^ 3 * (∑ x : CoreArithmeticNs2110 g M, algebraMap ℂ (CoreArithmeticStruct348 g) (l x) *
          coreArithmeticDef_2682 M x.1 * coreArithmeticDef_2682 M x.2.1 *
          (coreArithmeticDef_2682 M x.2.2.2 * coreArithmeticDef_2636 j (coreArithmeticDef_2682 M x.2.2.1) -
            coreArithmeticDef_2682 M x.2.2.1 * coreArithmeticDef_2636 j (coreArithmeticDef_2682 M x.2.2.2))) /
            injDef_124 g (combinatoricsGraphDef_670 g) ^ 3 := by rw [matrix_linear_prop_of_matrix_sum_lem_14 l hrel j]
      _ = _ := by
          rw [mul_div_cancel_left₀ _ hκ]
          exact Finset.sum_congr rfl fun x _ => by ring
  rw [key]
  exact Submodule.sum_mem _ fun x _ => Submodule.smul_mem _ _ (Submodule.subset_span
    ⟨_, matrix_linear_mem_lem_2338 (submodule_mem_lem_252 _ x.1) (submodule_mem_lem_252 _ x.2.1), x.2.2.1, x.2.2.2, rfl⟩)

private theorem MatrixLinearNs1776.submodule_abs_exists_lem_6 {M c : ℕ} {B : Type} [CommRing B] [Algebra B (CoreArithmeticStruct348 g)]
    (hM : 0 < M) (h2 : 2 ∣ M) (T : MatrixLinearNs1776 g M c B) (c₁ e : CoreArithmeticNs3768 g M) :
    coreArithmeticDef_2682 M c₁ ^ 4 • coreArithmeticDef_194 M e ∈
      Submodule.span B {v : Fin g → CoreArithmeticStruct348 g | ∃ w ∈ abs_exists_lem_108 B (coreArithmeticDef_2682 (g := g) M) 2, ∃ a b,
        v = w • fun j : Fin g =>
        coreArithmeticDef_2682 M b * T.matrixLinearDef_750 j (coreArithmeticDef_2682 M a) -
          coreArithmeticDef_2682 M a * T.matrixLinearDef_750 j (coreArithmeticDef_2682 M b)} := by
  obtain ⟨l, hl, hrel⟩ := sum_eq_of_matrix_lem_296 hM h2 c₁
  choose β hβ using fun x => T.matrix_linear_eq_lem_11204 hM (hl x)
  have hκ := pow_ne_zero 3 (matrix_linear_ne_zero_lem_642 (g := g))
  rw [← Submodule.smul_mem_iff_of_isUnit _ (T.core_arithmetic_prop_of_prime_lem_32.pow g)]
  have key : (2 : B) ^ g • (coreArithmeticDef_2682 M c₁ ^ 4 • coreArithmeticDef_194 M e) =
      ∑ x : CoreArithmeticNs2110 g M, (β x * T.null x.2.1 * T.null x.2.2.1 * T.null x.2.2.2) •
        ((IsMatrixLinearEqPred800 M x.1 / injDef_124 g (combinatoricsGraphDef_670 g) ^ 3) • coreArithmeticDef_194 M e) := by
    funext j
    simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    simp only [Algebra.smul_def, map_mul (algebraMap B _), map_pow (algebraMap B _), map_ofNat (algebraMap B _),
      T.prop_fld_788, hβ]
    calc _ = injDef_124 g (combinatoricsGraphDef_670 g) ^ 3 * ((2 : CoreArithmeticStruct348 g) ^ g * coreArithmeticDef_2682 M c₁ ^ 4) /
          injDef_124 g (combinatoricsGraphDef_670 g) ^ 3 * coreArithmeticDef_194 M e j := by
          rw [mul_div_cancel_left₀ _ hκ]
          ring
      _ = _ := by
          rw [matrix_linear_prop_of_matrix_sum_lem l hrel, Finset.sum_div, Finset.sum_mul]
          exact Finset.sum_congr rfl fun x _ => by ring
  rw [key]
  exact Submodule.sum_mem _ fun x _ => Submodule.smul_mem _ _ (T.submodule_abs_exists_lem_78 hM h2 x.1 e)

private theorem MatrixLinearNs1776.matrix_det_eq_lem_214 {M c : ℕ} {B : Type} [CommRing B] [Algebra B (CoreArithmeticStruct348 g)]
    (T : MatrixLinearNs1776 g M c B) (E : Fin g → CoreArithmeticNs3768 g M) :
    algebraMap B (CoreArithmeticStruct348 g) (T.minor E) =
      coreArithmeticDef_1162 g c * (Matrix.of fun i j => coreArithmeticDef_194 M (E i) j).det := by
  have hm : (Matrix.of fun i j => coreArithmeticDef_194 M (E i) j) =
      (injDef_124 g).mapMatrix (combinatoricsGraphDef_670 g • Matrix.of fun i j => combinatoricsGraphDef_456 {j} M (E i)) := by
    ext i j
    rfl
  rw [T.matrix_det_eq_fld, coreArithmeticDef_1162, matrixDetDef_70, hm, ← AlgHom.map_det, det_smul, Fintype.card_fin, mul_assoc,
    ← map_mul]
  congr 2
  ring

theorem MatrixLinearNs1776.deriv_eq_lem_824 {M c : ℕ} {B : Type} [CommRing B] [Algebra B (CoreArithmeticStruct348 g)] (hM : 0 < M) (h2 : 2 ∣ M)
    (T : MatrixLinearNs1776 g M c B) : ∃ P : SchemesCurvesNs168 B (CoreArithmeticNs3768 g M) g (coreArithmeticDef_2682 M),
      (∀ j f, P.deriv j f = coreArithmeticDef_2636 j f) ∧ P.val_fld_3646 = coreArithmeticDef_194 M ∧
        P.volume = coreArithmeticDef_1162 g c ∧ P.minor = T.minor :=
  ⟨{ deriv := T.matrixLinearDef_750
     val_fld_3646 := coreArithmeticDef_194 M
     volume := coreArithmeticDef_1162 g c
     minor := T.minor
     matrix_det_eq_fld := T.matrix_det_eq_lem_214
     ideal_eq_fld := T.ideal_eq_fld
     wronskian := T.submodule_abs_exists_lem_36 hM h2
     gradient := T.submodule_abs_exists_lem_6 hM h2 }, fun _ _ => rfl, rfl, rfl, rfl⟩

end Arithmetic2.AbelianHeights
