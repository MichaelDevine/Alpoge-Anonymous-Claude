import Proofs.LinearRecurrence.AbelianHeightsNs338SymbolsPolyMatrixCoeff

section

noncomputable section
namespace ExplicitBounds.PolynomialRingsNs1930.AbelianHeightsNs338
open Polynomial

namespace LinearRecurrenceNs68

variable {R S : Type} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S]

theorem linear_recurrence_eq_lem_846 (φ : R →ₐ[ℚ] S) (n : ℕ) (g : R[X]) :
    derivDef_54 n (g.map (φ : R →+* S)) = (derivDef_54 n g).map (φ : R →+* S) := by
  ext i
  simp [derivDef_54, Polynomial.coeff_smul, coeff_derivative, coeff_map, map_mul]

theorem linear_recurrence_eq_lem_448 (φ : R →ₐ[ℚ] S) (n : ℕ) (g : R[X]) :
    polyMatrixCoeffDef_2 n (g.map (φ : R →+* S)) = (polyMatrixCoeffDef_2 n g).map φ := by
  ext i j
  simp only [polyMatrixCoeffDef_2, Matrix.of_apply, Matrix.map_apply, coeff_map]
  split_ifs <;> simp

omit [Algebra ℚ R] [Algebra ℚ S] in
theorem linear_recurrence_eq_of_matrix_lem_38 (φ : R →+* S) {n : ℕ} (M : Matrix (Fin n) (Fin n) R) (p : R[X]) :
    aeval (M.map φ) (p.map φ) = (aeval M p).map φ := by
  have hc : (algebraMap S (Matrix (Fin n) (Fin n) S)).comp φ =
      φ.mapMatrix.comp (algebraMap R (Matrix (Fin n) (Fin n) R)) := by
    ext r i j
    simp only [RingHom.comp_apply, RingHom.mapMatrix_apply, Matrix.algebraMap_eq_diagonal,
      Matrix.map_apply, Matrix.diagonal_apply, Pi.algebraMap_apply, Algebra.algebraMap_self,
      RingHom.id_apply]
    split_ifs <;> simp
  rw [aeval_def, aeval_def, eval₂_map, hc, ← RingHom.mapMatrix_apply]
  exact (hom_eval₂ p _ φ.mapMatrix M).symm

theorem linear_recurrence_eq_lem_592 (φ : R →ₐ[ℚ] S) (n k : ℕ) (g : R[X]) :
    coeffAbsDef_4 n k (g.map (φ : R →+* S)) = (coeffAbsDef_4 n k g).map (φ : R →+* S) := by
  rw [coeffAbsDef_4, coeffAbsDef_4, linear_recurrence_eq_lem_846, linear_recurrence_eq_lem_448, hasseDeriv_map,
    ← Matrix.charpoly_map]
  congr 1
  exact linear_recurrence_eq_of_matrix_lem_38 (φ : R →+* S) _ _

theorem linear_recurrence_eq_lem_380 (φ : R →ₐ[ℚ] S) (n : ℕ) (g : R[X]) :
    coeffAbsDef n (g.map (φ : R →+* S)) = (coeffAbsDef n g).map φ := by
  induction n generalizing g with
  | zero => simp [coeffAbsDef]
  | succ n ih =>
    simp only [coeffAbsDef, List.map_append, List.map_map, List.map_flatMap, linear_recurrence_eq_lem_846, ih,
      linear_recurrence_eq_lem_592]
    have hc : (g.map (φ : R →+* S)).coeff = φ ∘ g.coeff := funext fun i => coeff_map _ _
    rw [hc]

theorem abs_exists_lem_116 (n : ℕ) (g : R[X]) : (coeffAbsDef n g).length + 1 = (n + 1).factorial := by
  induction n generalizing g with
  | zero => simp [coeffAbsDef]
  | succ n ih =>
    obtain ⟨m, hm⟩ : ∃ m, (n + 1).factorial = m + 1 :=
        ⟨_, (Nat.succ_pred_eq_of_pos (Nat.factorial_pos _)).symm⟩
    have h : ∀ q : R[X], (coeffAbsDef n q).length = m := fun q => by have := ih q; omega
    simp only [coeffAbsDef, List.length_append, List.length_map, List.length_range,
      List.length_flatMap, h, List.map_const', List.sum_replicate, smul_eq_mul]
    rw [Nat.factorial_succ (n + 1), hm]
    ring

theorem linear_recurrence_eq_lem_782 (φ : R →ₐ[ℚ] S) {d : ℕ} (t : Fin d → R) :
    sumDef_18 (φ ∘ t) = (sumDef_18 t).map (φ : R →+* S) := by
  simp [sumDef_18, Polynomial.map_add, Polynomial.map_sum]

theorem linear_recurrence_eq_lem_922 (φ : R →ₐ[ℚ] S) {d : ℕ} (t : Fin d → R) :
    linearRecurrenceDef_122 (φ ∘ t) = (linearRecurrenceDef_122 t).map φ := by
  have h2 : (-1) ^ d * (sumDef_18 (φ ∘ t)).comp (1 - X) =
      ((-1) ^ d * (sumDef_18 t).comp (1 - X)).map (φ : R →+* S) := by
    simp [linear_recurrence_eq_lem_782, Polynomial.map_mul, Polynomial.map_comp]
  rw [linearRecurrenceDef_122, linearRecurrenceDef_122, h2, linear_recurrence_eq_lem_782, linear_recurrence_eq_lem_380, linear_recurrence_eq_lem_380, List.map_append]

theorem linear_recurrence_le_lem_44 {d : ℕ} (t : Fin d → R) : (linearRecurrenceDef_122 t).length ≤
    2 * (d + 1).factorial := by
  have h1 := abs_exists_lem_116 d (sumDef_18 t)
  have h2 := abs_exists_lem_116 d ((-1) ^ d * (sumDef_18 t).comp (1 - X))
  rw [linearRecurrenceDef_122, List.length_append]
  omega

end LinearRecurrenceNs68
end ExplicitBounds.PolynomialRingsNs1930.AbelianHeightsNs338
