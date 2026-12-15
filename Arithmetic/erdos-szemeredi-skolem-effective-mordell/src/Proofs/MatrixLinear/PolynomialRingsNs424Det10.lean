module
public import Proofs.MatrixLinear.AbelianHeightsLiftMatrixLinear380
public import Proofs.MatrixLinear.AbelianHeightsMatrixLinearEqPart23

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights.MatrixLinearNs2836.PolynomialRingsNs424

open Arithmetic2.AbelianHeights Arithmetic2.PolynomialRingsNs260 Arithmetic2.MatrixLinearNs88 Matrix Complex

variable {g M : ℕ}

def detDef_10 (f : Frame g M) (i t : matrixDef_596 g) : CoreArithmeticStruct348 g :=
  IsPrimePrimeNeZeroPred g * ((matrixDetDef_86 f).updateRow i (Pi.single t 1)).det

def matrixLinearDef_584 (f : Frame g M) (i : matrixDef_596 g) (a₀ : CoreArithmeticNs3768 g M) :
    Derivation ℂ (CoreArithmeticStruct348 g) (CoreArithmeticStruct348 g) :=
  ∑ t, detDef_10 f i t • matrixLinearDef_1510 a₀ t

theorem sum_eq_lem_1346 (f : Frame g M) (i : matrixDef_596 g) (v : matrixDef_596 g → CoreArithmeticStruct348 g) :
    detSumDef_6 f i v = ∑ t, detDef_10 f i t * v t := rfl

theorem matrix_linear_eq_lem_12456 (f : Frame g M) (i : matrixDef_596 g) (a₀ : CoreArithmeticNs3768 g M) (x : CoreArithmeticStruct348 g) :
    matrixLinearDef_584 f i a₀ x = detSumDef_6 f i fun t => matrixLinearDef_1510 a₀ t x := by
  rw [show matrixLinearDef_584 f i a₀ x = Derivation.coeFnAddMonoidHom (matrixLinearDef_584 f i a₀) x from rfl, matrixLinearDef_584, map_sum,
    Finset.sum_apply]
  rfl

theorem matrix_linear_eq_lem_14022 (f : Frame g M) (i : matrixDef_596 g) (a₀ : CoreArithmeticNs3768 g M) (F : combinatoricsGraphDef_64 g) :
    matrixLinearDef_584 f i a₀ (injDef_124 g F) =
      injDef_124 g (cardDef_72 (Function.update (fun s => matrixSumMatrixDef_10 M (f s)) i F)) := by
  rw [matrix_linear_eq_lem_12456, ← matrix_linear_eq_lem_12610]
  simp only [matrix_linear_eq_lem_6298]

theorem matrix_linear_eq_lem_13420 (f : Frame g M) (i : matrixDef_596 g) (a₀ e : CoreArithmeticNs3768 g M) :
    matrixLinearDef_584 f i a₀ (injDef_124 g (matrixSumMatrixDef_10 M e)) = detSumDef_6 f i (matrixLinearDef_148 M e) := by
  rw [matrix_linear_eq_lem_12456]
  simp only [matrix_linear_eq_lem_6298]
  rfl

theorem matrix_linear_eq_lem_4684 (f : Frame g M) (i j : matrixDef_596 g) (a₀ : CoreArithmeticNs3768 g M) :
    matrixLinearDef_584 f i a₀ (injDef_124 g (matrixSumMatrixDef_10 M (f j))) =
      if i = j then injDef_124 g (combinatoricsGraphDef_520 M f) else 0 := by
  rw [matrix_linear_eq_lem_14022]
  split_ifs with hij
  · subst hij
    rw [Function.update_eq_self]
    rfl
  · rw [matrix_linear_eq_zero_lem_482 f hij, map_zero]

theorem matrix_linear_mem_lem_372 {c : ℕ} {B : Type} [CommRing B] [Algebra B (CoreArithmeticStruct348 g)] (hM : 0 < M) (h2 : 2 ∣ M)
    (T : MatrixLinearNs1776 g M c B)
    (hW : ∀ f : Frame g M, injDef_124 g (combinatoricsGraphDef_520 M f) ∈ (algebraMap B (CoreArithmeticStruct348 g)).range)
    (f : Frame g M) (i : matrixDef_596 g) (a₀ a : CoreArithmeticNs3768 g M) :
    matrixLinearDef_584 f i a₀ (coreArithmeticDef_2682 M a / coreArithmeticDef_2682 M a₀) ∈ artin_galois_eq_lem_7100 B (coreArithmeticDef_2682 M) a₀ := by
  have hw := matrix_linear_ne_zero_lem_540 a₀
  have hmem : ∀ r, matrixLinearDef_854 0 M r / matrixLinearDef_854 0 M a₀ ∈ artin_galois_eq_lem_7100 B (coreArithmeticDef_2682 M) a₀ :=
    fun r => submodule_abs_mem_lem_46 (coreArithmeticDef_2682 M) r a₀
  rw [matrix_linear_eq_lem_12456]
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

theorem matrix_linear_mem_lem_2636 {B : Type} [CommRing B] [Algebra B (CoreArithmeticStruct348 g)]
    (hW : ∀ f : Frame g M, injDef_124 g (combinatoricsGraphDef_520 M f) ∈ (algebraMap B (CoreArithmeticStruct348 g)).range)
    (f : Frame g M) (i : matrixDef_596 g) {v : matrixDef_596 g → CoreArithmeticStruct348 g} (core_arithmetic_eq_lem_15176 : v ∈ submoduleDef_250 M B) :
    detSumDef_6 f i v ∈ (algebraMap B (CoreArithmeticStruct348 g)).range := by
  induction core_arithmetic_eq_lem_15176 using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨e, rfl⟩ := hx
    rw [matrix_linear_eq_lem_9836]
    exact hW _
  | zero =>
    simp [detSumDef_6]
  | add x y _ _ hx hy =>
    rw [matrix_linear_eq_lem_3158]
    exact add_mem hx hy
  | smul b x _ hx =>
    rw [← algebraMap_smul (CoreArithmeticStruct348 g) b x, matrix_linear_eq_lem_9162]
    exact mul_mem ⟨b, rfl⟩ hx

def matrixDetMatrixDef_10 (f : Frame g M) (i : matrixDef_596 g) : Matrix (Fin g) (Fin g) (CoreArithmeticStruct348 g) :=
  Matrix.of fun j l => matrixLinearDef_370 g * ∑ p : matrixDef_580 g, detDef_10 f i (some p) *
    ((if p.1.1 = l ∧ p.1.2 = j then 1 else 0) + (if p.1.2 = l ∧ p.1.1 = j then 1 else 0))

private theorem sum_eq_lem_552 {X : Fin g → Fin g → CoreArithmeticStruct348 g} (a b : Fin g) :
    ∑ j, ∑ l, (if a = l ∧ b = j then (1 : CoreArithmeticStruct348 g) else 0) * X j l = X b a := by
  simp only [ite_and, ite_mul, one_mul, zero_mul]
  simp [Finset.sum_ite_eq, eq_comm]

theorem matrix_linear_prop_of_sum_lem_44 (f : Frame g M) (i : matrixDef_596 g) (X : Fin g → Fin g → CoreArithmeticStruct348 g) :
    ∑ j, ∑ l, matrixDetMatrixDef_10 f i j l * X j l =
      matrixLinearDef_370 g * ∑ p : matrixDef_580 g, detDef_10 f i (some p) * (X p.1.2 p.1.1 + X p.1.1 p.1.2) := by
  have h : ∀ j l, matrixDetMatrixDef_10 f i j l * X j l = matrixLinearDef_370 g * ∑ p : matrixDef_580 g, detDef_10 f i (some p) *
      ((if p.1.1 = l ∧ p.1.2 = j then 1 else 0) * X j l + (if p.1.2 = l ∧ p.1.1 = j then 1 else 0) * X j l) := by
    intro j l
    simp only [matrixDetMatrixDef_10, Matrix.of_apply, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun p _ => by ring
  have key : ∀ p : matrixDef_580 g, ∑ j, ∑ l, detDef_10 f i (some p) *
      ((if p.1.1 = l ∧ p.1.2 = j then 1 else 0) * X j l + (if p.1.2 = l ∧ p.1.1 = j then 1 else 0) * X j l) =
        detDef_10 f i (some p) * (X p.1.2 p.1.1 + X p.1.1 p.1.2) := by
    intro p
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [sum_eq_lem_552, sum_eq_lem_552]
  simp only [h, ← Finset.mul_sum]
  congr 1
  rw [← Finset.sum_congr rfl fun p _ => key p]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_comm

theorem matrix_linear_prop_of_sum_lem_36 (f : Frame g M) (i : matrixDef_596 g) (u w : Fin g → CoreArithmeticStruct348 g) :
    u ⬝ᵥ matrixDetMatrixDef_10 f i *ᵥ w =
      matrixLinearDef_370 g * ∑ p : matrixDef_580 g, detDef_10 f i (some p) * (u p.1.2 * w p.1.1 + u p.1.1 * w p.1.2) := by
  rw [← matrix_linear_prop_of_sum_lem_44 f i (fun j l => u j * w l)]
  simp only [dotProduct, mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring

theorem matrix_linear_eq_lem_12912 (e : CoreArithmeticNs3768 g M) (j : Fin g) :
    coreArithmeticDef_194 M e j = matrixLinearDef_1090 g * matrixLinearDef_1528 {j} M e :=
  map_mul _ _ _

theorem matrix_linear_eq_lem_12566 (f : Frame g M) (i : matrixDef_596 g) (e e' : CoreArithmeticNs3768 g M) :
    coreArithmeticDef_194 M e ⬝ᵥ matrixDetMatrixDef_10 f i *ᵥ coreArithmeticDef_194 M e' =
      detSumDef_6 f i (matrixLinearDef_1090 g • submoduleDef_224 M e e') := by
  rw [matrix_linear_prop_of_sum_lem_36, sum_eq_lem_1346, Fintype.sum_option, Finset.mul_sum]
  simp only [Pi.smul_apply, submoduleDef_224, Option.elim_none, Option.elim_some, smul_zero, mul_zero, zero_add,
    smul_eq_mul, matrix_linear_eq_lem_12912]
  exact Finset.sum_congr rfl fun p _ => by ring

private theorem matrix_linear_eq_lem_5396 (D : Derivation ℂ (CoreArithmeticStruct348 g) (CoreArithmeticStruct348 g)) (u : CoreArithmeticStruct348 g)
    {w : CoreArithmeticStruct348 g} (hw : w ≠ 0) : D (u / w) = (w * D u - u * D w) / w ^ 2 := by
  rw [eq_div_iff (pow_ne_zero 2 hw), mul_comm, matrix_linear_eq_lem_8678 D u hw]

theorem matrix_linear_eq_lem_8130 (c c₀ : CoreArithmeticNs3768 g M) (l : Fin g) :
    coreArithmeticDef_2636 l (coreArithmeticDef_2682 M c / coreArithmeticDef_2682 M c₀) /
        (coreArithmeticDef_2682 M c / coreArithmeticDef_2682 M c₀) =
      matrixLinearDef_380 c l - matrixLinearDef_380 c₀ l := by
  have h1 := core_arithmetic_ne_zero_lem_476 M c
  have h2 := core_arithmetic_ne_zero_lem_476 M c₀
  rw [matrix_linear_eq_lem_5396 _ _ h2, matrixLinearDef_380, matrixLinearDef_380]
  field_simp

theorem sum_eq_lem_822 (f : Frame g M) (i : matrixDef_596 g) (c c₀ : CoreArithmeticNs3768 g M) (z : CoreArithmeticStruct348 g) :
    matrixLinearDef_584 f i c z = matrixLinearDef_584 f i c₀ z - ∑ j, ∑ l, matrixDetMatrixDef_10 f i j l *
      (coreArithmeticDef_2636 l (coreArithmeticDef_2682 M c / coreArithmeticDef_2682 M c₀) /
        (coreArithmeticDef_2682 M c / coreArithmeticDef_2682 M c₀) * coreArithmeticDef_2636 j z) := by
  rw [matrix_linear_prop_of_sum_lem_44, matrix_linear_eq_lem_12456, matrix_linear_eq_lem_12456, sum_eq_lem_1346, sum_eq_lem_1346,
    Fintype.sum_option, Fintype.sum_option]
  simp only [matrixLinearDef_1510, Option.elim_none, Option.elim_some, Derivation.sub_apply, Derivation.smul_apply,
    Derivation.add_apply, smul_eq_mul, matrix_linear_eq_lem_8130]
  rw [Finset.mul_sum, add_sub_assoc, ← Finset.sum_sub_distrib]
  congr 1
  exact Finset.sum_congr rfl fun p _ => by ring

end Arithmetic2.AbelianHeights.MatrixLinearNs2836.PolynomialRingsNs424
