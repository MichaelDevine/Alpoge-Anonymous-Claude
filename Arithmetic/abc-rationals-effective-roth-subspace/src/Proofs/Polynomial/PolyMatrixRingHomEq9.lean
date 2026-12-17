import Proofs.MvPolynomial.MvpolyPolyPowerSeries16

section

noncomputable section
namespace aux_sym_4781.aux_sym_9190.AuxNs4048
open Polynomial

namespace AuxNs2841

variable {R S : Type} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S]

theorem ring_hom_eq_of_poly_alg_hom_lem_4 (φ : R →ₐ[ℚ] S) (n : ℕ) (g : R[X]) :
    polyDef_59 n (g.map (φ : R →+* S)) = (polyDef_59 n g).map (φ : R →+* S) := by
  ext i
  simp [polyDef_59, Polynomial.coeff_smul, coeff_derivative, coeff_map, map_mul]

theorem ring_hom_eq_of_poly_alg_hom_lem_2 (φ : R →ₐ[ℚ] S) (n : ℕ) (g : R[X]) :
    aux_decl_775 n (g.map (φ : R →+* S)) = (aux_decl_775 n g).map φ := by
  ext i j
  simp only [aux_decl_775, Matrix.of_apply, Matrix.map_apply, coeff_map]
  split_ifs <;> simp

omit [Algebra ℚ R] [Algebra ℚ S] in
theorem aeval_eq_of_poly_matrix_lem_6 (φ : R →+* S) {n : ℕ} (M : Matrix (Fin n) (Fin n) R) (p : R[X]) :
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

theorem ring_hom_eq_of_poly_alg_hom_lem_3 (φ : R →ₐ[ℚ] S) (n k : ℕ) (g : R[X]) :
    polyAevalDef_10 n k (g.map (φ : R →+* S)) = (polyAevalDef_10 n k g).map (φ : R →+* S) := by
  rw [polyAevalDef_10, polyAevalDef_10, ring_hom_eq_of_poly_alg_hom_lem_4, ring_hom_eq_of_poly_alg_hom_lem_2, hasseDeriv_map,
    ← Matrix.charpoly_map]
  congr 1
  exact aeval_eq_of_poly_matrix_lem_6 (φ : R →+* S) _ _

theorem ring_hom_eq_of_poly_alg_hom_lem (φ : R →ₐ[ℚ] S) (n : ℕ) (g : R[X]) :
    aux_decl_197 n (g.map (φ : R →+* S)) = (aux_decl_197 n g).map φ := by
  induction n generalizing g with
  | zero => simp [aux_decl_197]
  | succ n ih =>
    simp only [aux_decl_197, List.map_append, List.map_map, List.map_flatMap, ring_hom_eq_of_poly_alg_hom_lem_4, ih,
      ring_hom_eq_of_poly_alg_hom_lem_3]
    have hc : (g.map (φ : R →+* S)).coeff = φ ∘ g.coeff := funext fun i => coeff_map _ _
    rw [hc]

theorem eq_of_poly_lem_53 (n : ℕ) (g : R[X]) : (aux_decl_197 n g).length + 1 = (n + 1).factorial := by
  induction n generalizing g with
  | zero => simp [aux_decl_197]
  | succ n ih =>
    obtain ⟨m, hm⟩ : ∃ m, (n + 1).factorial = m + 1 :=
        ⟨_, (Nat.succ_pred_eq_of_pos (Nat.factorial_pos _)).symm⟩
    have h : ∀ q : R[X], (aux_decl_197 n q).length = m := fun q => by have := ih q; omega
    simp only [aux_decl_197, List.length_append, List.length_map, List.length_range,
      List.length_flatMap, h, List.map_const', List.sum_replicate, smul_eq_mul]
    rw [Nat.factorial_succ (n + 1), hm]
    ring

theorem ring_hom_eq_of_alg_hom_lem_5 (φ : R →ₐ[ℚ] S) {d : ℕ} (t : Fin d → R) :
    polySumDef (φ ∘ t) = (polySumDef t).map (φ : R →+* S) := by
  simp [polySumDef, Polynomial.map_add, Polynomial.map_sum]

theorem eq_of_alg_hom_lem_273 (φ : R →ₐ[ℚ] S) {d : ℕ} (t : Fin d → R) :
    listDef_51 (φ ∘ t) = (listDef_51 t).map φ := by
  have h2 : (-1) ^ d * (polySumDef (φ ∘ t)).comp (1 - X) =
      ((-1) ^ d * (polySumDef t).comp (1 - X)).map (φ : R →+* S) := by
    simp [ring_hom_eq_of_alg_hom_lem_5, Polynomial.map_mul, Polynomial.map_comp]
  rw [listDef_51, listDef_51, h2, ring_hom_eq_of_alg_hom_lem_5, ring_hom_eq_of_poly_alg_hom_lem, ring_hom_eq_of_poly_alg_hom_lem, List.map_append]

theorem aux_le_lem_4066 {d : ℕ} (t : Fin d → R) : (listDef_51 t).length ≤
    2 * (d + 1).factorial := by
  have h1 := eq_of_poly_lem_53 d (polySumDef t)
  have h2 := eq_of_poly_lem_53 d ((-1) ^ d * (polySumDef t).comp (1 - X))
  rw [listDef_51, List.length_append]
  omega

end AuxNs2841
end aux_sym_4781.aux_sym_9190.AuxNs4048
