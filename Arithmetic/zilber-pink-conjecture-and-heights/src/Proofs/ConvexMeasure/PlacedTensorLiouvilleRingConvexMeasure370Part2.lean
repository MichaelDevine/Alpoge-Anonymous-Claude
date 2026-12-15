module

public import Proofs.CoreArithmetic.CoreArithmeticUnitPart34

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666 CoreArithmeticNs176

def ConvexMeasureRingNs.convexMeasureDef_370 {L : Type*} [CoreArithmeticExtendNs4 L] {f : ℝ → L} (h : ConvexMeasureRingNs f) : FilteredRingGrading L := FilteredRingGrading.convexMeasureDef_16 f h
@[simp] theorem ConvexMeasureRingNs.convex_measure_eq_lem_1106 {L : Type*} [CoreArithmeticExtendNs4 L] {f : ℝ → L} (h : ConvexMeasureRingNs f) (a : ℝ) :
    h.convexMeasureDef_370.step a = f a := rfl
namespace ConvexMeasureNs2026
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K}

open Classical in
def sum_eq_of_has_deriv_lem {J : Type} [Fintype J] (A : J → M.Sub Unit) : M.Sub J :=
  ⨅ j, (A j).tensorLiouvilleDef_10 fun (_ : Unit) i => if i = j then 1 else 0
def ConvexMeasureNs836 (z : M.F) (R : ℕ) : Prop :=
  (∀ a, z.step a = z.step (⌈a⌉ : ℤ)) ∧ z.step (-R) = ⊤ ∧ z.step (R + 1) = ⊥
def convex_measure_eq_lem_3002 (R : ℕ) (z : M.F) : M.F := (z.convex_measure_le_lem_8 R).convex_measure_prop_lem 1 0 one_pos

section Ring
variable {A : Type} [CommRing A] {B : Type} [CommRing B]
def matrixMatrixDef_274 (g : Matrix (Fin 2) (Fin 2) A) (i : Fin 2) : A[X] := C (g i 0) * X + C (g i 1)
def matrixDef_736 (g : Matrix (Fin 2) (Fin 2) A) (e : ℕ) : Matrix (Fin e) (Fin e) A :=
  fun i j =>
  (matrixMatrixDef_274 g 0 ^ (j : ℕ) * matrixMatrixDef_274 g 1 ^ (e - 1 - j)).coeff i
def matrixDef_770 (p : A × A) (e : ℕ) : Matrix Unit (Fin e) A :=
  fun _ i => p.1 ^ (i : ℕ) * p.2 ^ (e - 1 - i)
def matrixCoeffDef_6 (q : A[X]) (e e' : ℕ) : Matrix (Fin e') (Fin e) A :=
  fun r i => (q * X ^ (i : ℕ)).coeff r
def matrixDef_328 (α β : A) (e : ℕ) : Matrix (Fin (e + 1)) (Fin e) A := fun i j =>
  (if (i : ℕ) = j + 1 then α else 0) + if (i : ℕ) = j then β else 0
def trunc (A : Type) [CommRing A] (q e : ℕ) : Matrix (Fin q) (Fin e) A :=
  fun i j => if (i : ℕ) = j then 1 else 0
def artinGaloisDef_50 (A : Type) [CommRing A] (e i : ℕ) : Matrix Unit (Fin e) A :=
  fun _ j => if (j : ℕ) = i then 1 else 0
end Ring
def matrixMatrixDef_62 (g : Matrix (Fin 2) (Fin 2) K) : K × K := (-g 0 1, g 0 0)
def matrixDef_26 (s : OnePoint K) : Matrix (Fin 2) (Fin 2) K :=
  s.elim !![0, 1; -1, 0] fun a => !![1, -a; 0, 1]
def IsConvexMeasureExistsPred2 (s : OnePoint K) : K × K := s.elim (1, 0) fun a => (a, 1)

def matrixMatrixDef_86 (g : Matrix (Fin 2) (Fin 2) K) (q e : ℕ) : Matrix (Fin q) (Fin e) K :=
  trunc K q e * (matrixDef_736 g e)⁻¹

structure ConvexMeasureNs412 (K : Type) [Field K] where
  q : ℕ
  q_pos : 0 < q
  φ : K ≃+* K
  det_deriv_iff_lem : ∀ x, φ x = x ^ q
  poly : ∀ s, (X - C s) ^ q = X ^ q - C (φ s)
namespace ConvexMeasureNs412
def mvpoly_poly_eq_lem (K : Type) [Field K] : ConvexMeasureNs412 K := ⟨1, one_pos, RingEquiv.refl K, by simp, by simp⟩
def convexMeasureDef_12 (K : Type) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p] : ConvexMeasureNs412 K :=
  ⟨p, (Fact.out : p.Prime).pos, frobeniusEquiv K p, fun _ => rfl, fun s => by
    rw [sub_pow_char, ← C_pow]; rfl⟩
variable (Λ : ConvexMeasureNs412 K)
def Q (f : ℕ) : ℝ≥0 := (Λ.q ^ f : ℕ)
def up (f : ℕ) : OnePoint K → OnePoint K := OnePoint.map Λ.φ^[f]
def matrix_linear_exists_of_poly_lem (f : ℕ) : OnePoint K → OnePoint K := OnePoint.map Λ.φ.symm^[f]
theorem core_arithmetic_le_lem_6550 (f : ℕ) : 0 < Λ.Q f :=
  Nat.cast_pos.2 (pow_pos Λ.q_pos f)
@[simp] theorem convex_measure_eq_lem_7286 (f : ℕ) : (mvpoly_poly_eq_lem K).Q f = 1 := by
  simp [Q, mvpoly_poly_eq_lem]
end ConvexMeasureNs412

end ConvexMeasureNs2026
end PlacedTensorLiouville
