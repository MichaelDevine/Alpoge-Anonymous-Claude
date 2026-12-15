module
public import Proofs.MatrixLinear.AbelianHeightsLiftMatrixLinear352
public import Proofs.MatrixLinear.MatrixLinearNs88MatrixLinearEq

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open Matrix Complex

variable {g : ℕ}

open Arithmetic2.PolynomialRingsNs260 Arithmetic2.MatrixLinearNs88

section Lift

variable {M : ℕ}

variable {B : Type} [CommRing B] [Algebra B (CoreArithmeticStruct348 g)]

def matrixLinearDef_380 (a₀ : CoreArithmeticNs3768 g M) (j : Fin g) : CoreArithmeticStruct348 g :=
  coreArithmeticDef_2636 j (coreArithmeticDef_2682 M a₀) / coreArithmeticDef_2682 M a₀

def matrixLinearDef_1510 (a₀ : CoreArithmeticNs3768 g M) (t : matrixDef_596 g) : Derivation ℂ (CoreArithmeticStruct348 g) (CoreArithmeticStruct348 g) :=
  t.elim (matrixLinearDef_352 none) fun p => matrixLinearDef_352 (some p) - matrixLinearDef_370 g •
    (matrixLinearDef_380 a₀ p.1.1 • coreArithmeticDef_2636 p.1.2 + matrixLinearDef_380 a₀ p.1.2 • coreArithmeticDef_2636 p.1.1)

theorem matrix_linear_eq_lem_6298 (a₀ : CoreArithmeticNs3768 g M) (t : matrixDef_596 g) (F : combinatoricsGraphDef_64 g) :
    matrixLinearDef_1510 a₀ t (injDef_124 g F) =
      injDef_124 g (MatrixLinearNs2920.matrixLinearDef_750 (absDef_104 g) (Pi.single t 1) F) := by
  cases t with
  | none => exact matrix_linear_eq_lem_8414 none F
  | some p =>
    simp only [matrixLinearDef_1510, Option.elim_some, Derivation.sub_apply, Derivation.smul_apply, Derivation.add_apply,
      matrix_linear_eq_zero_lem_516, smul_zero, add_zero, sub_zero, matrix_linear_eq_lem_8414]

private theorem matrix_linear_eq_lem_5396 (D : Derivation ℂ (CoreArithmeticStruct348 g) (CoreArithmeticStruct348 g)) (u : CoreArithmeticStruct348 g)
    {w : CoreArithmeticStruct348 g} (hw : w ≠ 0) : D (u / w) = (w * D u - u * D w) / w ^ 2 := by
  rw [eq_div_iff (pow_ne_zero 2 hw), mul_comm, matrix_linear_eq_lem_8678 D u hw]

theorem matrix_linear_eq_lem_1118 (a₀ a : CoreArithmeticNs3768 g M) (t : matrixDef_596 g) :
    matrixLinearDef_1510 a₀ t (coreArithmeticDef_2682 M a / coreArithmeticDef_2682 M a₀) =
      ((matrixLinearDef_854 0 M a₀ ^ 2)⁻¹ • ((matrixLinearDef_1090 g)⁻¹ • matrixLinearDef_1576 M a a₀) -
        (matrixLinearDef_854 0 M a / matrixLinearDef_854 0 M a₀ / matrixLinearDef_854 0 M a₀ ^ 2) •
          ((matrixLinearDef_1090 g)⁻¹ • matrixLinearDef_1576 M a₀ a₀)) t := by
  have hw := matrix_linear_ne_zero_lem_540 a₀
  have hκ := matrix_linear_ne_zero_lem_92 (g := g)
  simp only [matrix_linear_ne_zero_lem_352, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  cases t with
  | none =>
    simp only [matrixLinearDef_1510, matrixLinearDef_1576, Option.elim_none]
    rw [matrix_linear_eq_lem_5396 _ _ hw, matrix_linear_eq_zero_lem_138, matrix_linear_eq_zero_lem_138]
    field_simp
    ring
  | some p =>
    have h1 : ∀ j (e : CoreArithmeticNs3768 g M), coreArithmeticDef_2636 j (matrixLinearDef_854 0 M e) = matrixLinearDef_854 {j} M e :=
      fun j e => matrix_linear_eq_lem_10994 j 0 e
    have h2 : ∀ e : CoreArithmeticNs3768 g M, matrixLinearDef_352 (some p) (matrixLinearDef_854 0 M e) =
        matrixLinearDef_370 g * matrixLinearDef_854 {p.1.1, p.1.2} M e := fun e => matrix_linear_eq_lem_4646 p 0 e
    simp only [matrixLinearDef_1510, matrixLinearDef_1576, Option.elim_some, Derivation.sub_apply, Derivation.smul_apply,
      Derivation.add_apply, smul_eq_mul, matrixLinearDef_380, matrix_linear_ne_zero_lem_352]
    rw [matrix_linear_eq_lem_5396 _ _ hw, matrix_linear_eq_lem_5396 _ _ hw, matrix_linear_eq_lem_5396 _ _ hw, h1, h1, h1, h1, h2, h2, IsSumExistsPred44,
      IsSumExistsPred44]
    field_simp
    ring

def IsPrimePrimeNeZeroPred (g : ℕ) : CoreArithmeticStruct348 g :=
  injDef_124 g (((2 * Real.pi * I) ^ Fintype.card (matrixDef_580 g))⁻¹ • combinatoricsGraphDef_670 g ^ (2 * g + 3))

def matrixDetDef_86 (f : Frame g M) : Matrix (matrixDef_596 g) (matrixDef_596 g) (CoreArithmeticStruct348 g) :=
  Matrix.of fun s t => matrixLinearDef_148 M (f s) t

def detSumDef_6 (f : Frame g M) (i : matrixDef_596 g) (v : matrixDef_596 g → CoreArithmeticStruct348 g) : CoreArithmeticStruct348 g :=
  ∑ t, IsPrimePrimeNeZeroPred g * ((matrixDetDef_86 f).updateRow i (Pi.single t 1)).det * v t

theorem det_eq_lem_252 (f : Frame g M) (i : matrixDef_596 g) (v : matrixDef_596 g → CoreArithmeticStruct348 g) :
    detSumDef_6 f i v = IsPrimePrimeNeZeroPred g * ((matrixDetDef_86 f).updateRow i v).det := by
  have h : v = ∑ t, v t • (Pi.single t 1 : matrixDef_596 g → CoreArithmeticStruct348 g) := by
    ext k
    simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [h, ← Matrix.cramer_transpose_apply, map_sum]
  simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.cramer_transpose_apply,
    detSumDef_6, Finset.mul_sum]
  exact Finset.sum_congr rfl fun t _ => by ring

theorem matrix_linear_eq_lem_3158 (f : Frame g M) (i : matrixDef_596 g) (v w : matrixDef_596 g → CoreArithmeticStruct348 g) :
    detSumDef_6 f i (v + w) = detSumDef_6 f i v + detSumDef_6 f i w := by
  simp only [detSumDef_6, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem matrix_linear_eq_lem_4138 (f : Frame g M) (i : matrixDef_596 g) (v w : matrixDef_596 g → CoreArithmeticStruct348 g) :
    detSumDef_6 f i (v - w) = detSumDef_6 f i v - detSumDef_6 f i w := by
  simp only [detSumDef_6, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

theorem matrix_linear_eq_lem_9162 (f : Frame g M) (i : matrixDef_596 g) (u : CoreArithmeticStruct348 g) (v : matrixDef_596 g → CoreArithmeticStruct348 g) :
    detSumDef_6 f i (u • v) = u * detSumDef_6 f i v := by
  simp only [detSumDef_6, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun t _ => by ring

theorem matrix_linear_eq_lem_12610 (f : Frame g M) (i : matrixDef_596 g) (F : combinatoricsGraphDef_64 g) :
    detSumDef_6 f i (fun t => injDef_124 g (MatrixLinearNs2920.matrixLinearDef_750 (absDef_104 g) (Pi.single t 1) F)) =
      injDef_124 g (cardDef_72 (Function.update (fun s => matrixSumMatrixDef_10 M (f s)) i F)) := by
  have hA : (Matrix.of fun s t : matrixDef_596 g => MatrixLinearNs2920.matrixLinearDef_750 (absDef_104 g) (Pi.single t 1)
      (Function.update (fun s => matrixSumMatrixDef_10 M (f s)) i F s)) =
      (Matrix.of fun s t : matrixDef_596 g => MatrixLinearNs2920.matrixLinearDef_750 (absDef_104 g) (Pi.single t 1) (matrixSumMatrixDef_10 M (f s))).updateRow
        i fun t => MatrixLinearNs2920.matrixLinearDef_750 (absDef_104 g) (Pi.single t 1) F := by
    ext s t
    by_cases hs : s = i
    · subst hs
      simp
    · simp [hs]
  rw [det_eq_lem_252, cardDef_72, MatrixLinearNs2920.matrixDetDerivDef, hA, ← smul_mul_assoc, map_mul, AlgHom.map_det,
    AlgHom.mapMatrix_apply, Matrix.map_updateRow]
  rfl

theorem matrix_linear_eq_lem_9836 (f : Frame g M) (i : matrixDef_596 g) (e : CoreArithmeticNs3768 g M) :
    detSumDef_6 f i (matrixLinearDef_148 M e) = injDef_124 g (combinatoricsGraphDef_520 M (Function.update f i e)) := by
  have h : Function.update (fun s => matrixSumMatrixDef_10 M (f s)) i (matrixSumMatrixDef_10 M e) =
      fun s => matrixSumMatrixDef_10 M (Function.update f i e s) := by
    funext s
    by_cases hs : s = i
    · subst hs
      simp
    · simp [hs]
  rw [combinatoricsGraphDef_520, ← h, ← matrix_linear_eq_lem_12610]
  rfl

theorem matrix_linear_mem_lem_528 (hW : ∀ f : Frame g M, injDef_124 g (combinatoricsGraphDef_520 M f) ∈
      (algebraMap B (CoreArithmeticStruct348 g)).range) (f : Frame g M) (i : matrixDef_596 g) {a₀ : CoreArithmeticNs3768 g M}
    {v : matrixDef_596 g → CoreArithmeticStruct348 g} (core_arithmetic_eq_lem_15176 : v ∈ submoduleDef_250 M B) :
    detSumDef_6 f i v ∈ artin_galois_eq_lem_7100 B (coreArithmeticDef_2682 M) a₀ := by
  induction core_arithmetic_eq_lem_15176 using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨e, rfl⟩ := hx
    obtain ⟨b, hb⟩ := hW (Function.update f i e)
    rw [matrix_linear_eq_lem_9836, ← hb]
    exact Subalgebra.algebraMap_mem _ b
  | zero =>
    simp [detSumDef_6]
  | add x y _ _ hx hy =>
    rw [matrix_linear_eq_lem_3158]
    exact add_mem hx hy
  | smul b x _ hx =>
    rw [← algebraMap_smul (CoreArithmeticStruct348 g) b x, matrix_linear_eq_lem_9162]
    exact mul_mem (Subalgebra.algebraMap_mem _ b) hx

theorem matrix_linear_mem_lem_492 (hW : ∀ f : Frame g M, injDef_124 g (combinatoricsGraphDef_520 M f) ∈
      (algebraMap B (CoreArithmeticStruct348 g)).range) (f : Frame g M) (i : matrixDef_596 g) {a₀ : CoreArithmeticNs3768 g M}
    {u : CoreArithmeticStruct348 g} (hu : ∀ a b, u * matrixLinearDef_854 0 M a * matrixLinearDef_854 0 M b ∈ artin_galois_eq_lem_7100 B (coreArithmeticDef_2682 M) a₀)
    {v : matrixDef_596 g → CoreArithmeticStruct348 g} (core_arithmetic_eq_lem_15176 : v ∈ IsSubmoduleAbsExistsPred24 M B) :
    detSumDef_6 f i (u • v) ∈ artin_galois_eq_lem_7100 B (coreArithmeticDef_2682 M) a₀ := by
  induction core_arithmetic_eq_lem_15176 using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, b, w, hw, rfl⟩ := hx
    rw [smul_smul, matrix_linear_eq_lem_9162, ← mul_assoc]
    exact mul_mem (hu a b) (matrix_linear_mem_lem_528 hW f i hw)
  | zero =>
    simp [detSumDef_6]
  | add x y _ _ hx hy =>
    rw [smul_add, matrix_linear_eq_lem_3158]
    exact add_mem hx hy
  | smul b x _ hx =>
    rw [smul_comm, ← algebraMap_smul (CoreArithmeticStruct348 g) b, matrix_linear_eq_lem_9162]
    exact mul_mem (Subalgebra.algebraMap_mem _ b) hx

end Lift

theorem MatrixLinearNs1776.matrix_linear_mem_lem_1186 {M c : ℕ} {B : Type} [CommRing B] [Algebra B (CoreArithmeticStruct348 g)] (hM : 0 < M) (h2 : 2 ∣ M)
    (T : MatrixLinearNs1776 g M c B)
    (hW : ∀ f : Frame g M, injDef_124 g (combinatoricsGraphDef_520 M f) ∈ (algebraMap B (CoreArithmeticStruct348 g)).range)
    (f : Frame g M) (i : matrixDef_596 g) (a₀ : CoreArithmeticNs3768 g M) :
    ∃ E : Derivation ℂ (CoreArithmeticStruct348 g) (CoreArithmeticStruct348 g),
      (∀ F : combinatoricsGraphDef_64 g, E (injDef_124 g F) =
        injDef_124 g (cardDef_72 (Function.update (fun s => matrixSumMatrixDef_10 M (f s)) i F))) ∧
      ∀ a, E (coreArithmeticDef_2682 M a / coreArithmeticDef_2682 M a₀) ∈ artin_galois_eq_lem_7100 B (coreArithmeticDef_2682 M) a₀ := by
  let E : Derivation ℂ (CoreArithmeticStruct348 g) (CoreArithmeticStruct348 g) :=
    ∑ t, (IsPrimePrimeNeZeroPred g * ((matrixDetDef_86 f).updateRow i (Pi.single t 1)).det) • matrixLinearDef_1510 a₀ t
  have hE : ∀ x, E x = detSumDef_6 f i fun t => matrixLinearDef_1510 a₀ t x := by
    intro x
    rw [show E x = Derivation.coeFnAddMonoidHom E x from rfl, map_sum, Finset.sum_apply]
    rfl
  refine ⟨E, fun F => ?_, fun a => ?_⟩
  · rw [hE, ← matrix_linear_eq_lem_12610]
    simp only [matrix_linear_eq_lem_6298]
  · have hw := matrix_linear_ne_zero_lem_540 a₀
    have hmem : ∀ r, matrixLinearDef_854 0 M r / matrixLinearDef_854 0 M a₀ ∈ artin_galois_eq_lem_7100 B (coreArithmeticDef_2682 M) a₀ :=
      fun r => submodule_abs_mem_lem_46 (coreArithmeticDef_2682 M) r a₀
    rw [hE]
    simp only [matrix_linear_eq_lem_1118]
    rw [show (fun t => ((matrixLinearDef_854 0 M a₀ ^ 2)⁻¹ • ((matrixLinearDef_1090 g)⁻¹ • matrixLinearDef_1576 M a a₀) -
        (matrixLinearDef_854 0 M a / matrixLinearDef_854 0 M a₀ / matrixLinearDef_854 0 M a₀ ^ 2) •
          ((matrixLinearDef_1090 g)⁻¹ • matrixLinearDef_1576 M a₀ a₀)) t) = _ from rfl, matrix_linear_eq_lem_4138]
    refine sub_mem (matrix_linear_mem_lem_492 hW f i (fun r q => ?_) (T.matrix_linear_mem_lem_2170 hM h2 a a₀))
      (matrix_linear_mem_lem_492 hW f i (fun r q => ?_) (T.matrix_linear_mem_lem_2170 hM h2 a₀ a₀))
    · rw [show (matrixLinearDef_854 0 M a₀ ^ 2)⁻¹ * matrixLinearDef_854 0 M r * matrixLinearDef_854 0 M q =
          matrixLinearDef_854 0 M r / matrixLinearDef_854 0 M a₀ * (matrixLinearDef_854 0 M q / matrixLinearDef_854 0 M a₀) by
        field_simp]
      exact mul_mem (hmem r) (hmem q)
    · rw [show matrixLinearDef_854 0 M a / matrixLinearDef_854 0 M a₀ / matrixLinearDef_854 0 M a₀ ^ 2 * matrixLinearDef_854 0 M r *
          matrixLinearDef_854 0 M q = matrixLinearDef_854 0 M a / matrixLinearDef_854 0 M a₀ *
            (matrixLinearDef_854 0 M r / matrixLinearDef_854 0 M a₀) * (matrixLinearDef_854 0 M q / matrixLinearDef_854 0 M a₀) by
        field_simp]
      exact mul_mem (mul_mem (hmem a) (hmem r)) (hmem q)

end Arithmetic2.AbelianHeights
