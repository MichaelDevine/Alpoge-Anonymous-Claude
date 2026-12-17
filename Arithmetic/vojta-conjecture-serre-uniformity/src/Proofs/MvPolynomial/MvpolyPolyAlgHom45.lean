import Proofs.WittVector.WittMvpolyPoly53
import Proofs.Derivation.DerivationMvpolySubmoduleEqZero

noncomputable section
namespace aux_sym_5167.AuxNs4750
open Polynomial
open D (aux_sym_1455 of_mvpoly_lem_138)

namespace AuxNs5498
variable {K : Type} [Field K]

def auxDef_12246 (K : Type) [Field K] (N : ℕ) : MvPolynomial (Fin 2) K →ₐ[K] aux_sym_1455 K :=
  MvPolynomial.aeval ![MvPolynomial.X (0, 0), MvPolynomial.X (2, 0) ^ (2 * N)]

theorem mvpoly_coeff_eq_of_poly_lem_5 (N : ℕ) {n : ℕ} {f : K[X]} (hf : f.natDegree ≤ n) :
    auxDef_12246 K N (f.homogenize n) = ∑ j ∈ f.support, MvPolynomial.C (f.coeff j) * MvPolynomial.X (0, 0) ^ j *
      MvPolynomial.X (2, 0) ^ (2 * N * (n - j)) := by
  conv_lhs => rw [f.as_sum_support_C_mul_X_pow, homogenize_finsetSum, map_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [homogenize_C_mul, homogenize_X_pow ((le_natDegree_of_mem_supp j hj).trans hf)]
  simp [auxDef_12246, pow_mul, mul_assoc]

theorem eq_of_poly_lem_312 (a N : ℕ) {n : ℕ} {f : K[X]} (hf : f.natDegree ≤ n) :
    hom a N (2 * N * n) (C f) = auxDef_12246 K N (f.homogenize n) := by
  rw [mvpoly_coeff_eq_of_poly_lem_5 N hf, hom, sum_C_index (sum_zero_index _), sum_def]
  simp [Nat.mul_sub]

theorem of_poly_lem_248 (p a N : ℕ) {n : ℕ} {f : K[X]} (hf : f.natDegree ≤ n) :
    (auxDef_12246 K N (f.homogenize n)).IsWeightedHomogeneous (aux_sym_5807 (auxDef_11965 a N) p) (2 * N * n) := by
  rw [mvpoly_coeff_eq_of_poly_lem_5 N hf]
  refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun j hj => ?_
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le ((le_natDegree_of_mem_supp j hj).trans hf)
  have h := ((MvPolynomial.isWeightedHomogeneous_C (aux_sym_5807 (auxDef_11965 a N) p) (f.coeff j)).mul
    (of_mvpoly_lem_138 (MvPolynomial.isWeightedHomogeneous_X K (aux_sym_5807 (auxDef_11965 a N) p) (0, 0)) j)).mul
    (of_mvpoly_lem_138 (MvPolynomial.isWeightedHomogeneous_X K (aux_sym_5807 (auxDef_11965 a N) p) (2, 0))
      (2 * N * (j + i - j)))
  convert h using 1
  simp [aux_sym_5807, auxDef_11965]
  ring

end AuxNs5498

open AuxNs5498 in
theorem aux_lem_13481 : AuxNs5498 := by
  intro p K _ a N T δ n Δ hΔ hδ
  rw [eq_of_poly_lem_312 a N le_rfl]
  refine ⟨of_poly_lem_248 p a N le_rfl, ?_⟩
  have hE : Δ ^ T ≠ 0 := pow_ne_zero _ hΔ
  have hle : T * Δ.natDegree ≤ T * δ := Nat.mul_le_mul_left _ hδ
  have hr : ((X : K[X]) ^ (T * δ + n) % Δ ^ T).natDegree ≤ T * δ :=
    (natDegree_le_natDegree (degree_mod_lt _ hE).le).trans (natDegree_pow Δ T ▸ hle)
  have hdm := EuclideanDomain.div_add_mod ((X : K[X]) ^ (T * δ + n)) (Δ ^ T)
  have hq : ((X : K[X]) ^ (T * δ + n) / Δ ^ T).natDegree ≤ T * δ + n - T * Δ.natDegree := by
    rcases eq_or_ne ((X : K[X]) ^ (T * δ + n) / Δ ^ T) 0 with h | h
    · rw [h, natDegree_zero]; exact Nat.zero_le _
    · have h1 := natDegree_mul hE h
      rw [eq_sub_of_add_eq hdm, natDegree_pow] at h1
      have h2 := natDegree_sub_le_of_le (natDegree_X_pow_le (R := K) (T * δ + n)) hr
      omega
  refine ⟨_, _, ?_, of_poly_lem_248 p a N hq, of_poly_lem_248 p a N hr⟩
  have aux_sym_5406 : (Δ ^ T).homogenize (T * Δ.natDegree) = Δ.homogenize Δ.natDegree ^ T := by
    simpa using homogenize_finsetProd (s := Finset.range T) (p := fun _ => Δ) (n := fun _ => Δ.natDegree)
      fun _ _ => le_rfl
  have h1 := homogenize_mul _ _ (natDegree_pow Δ T).le hq
  have h2 := homogenize_mul _ (1 : K[X]) hr (n := n) (by simp)
  rw [Nat.add_sub_of_le (hle.trans (Nat.le_add_right _ _)), aux_sym_5406] at h1
  rw [mul_one, homogenize_one] at h2
  have h := congrArg (fun f : K[X] => auxDef_12246 K N (f.homogenize (T * δ + n))) hdm
  simp only [homogenize_add, h1, h2, homogenize_X_pow le_rfl, Nat.sub_self, pow_zero, mul_one, map_add, map_mul,
    map_pow] at h
  rw [show auxDef_12246 K N (MvPolynomial.X 0) = MvPolynomial.X (0, 0) by simp [auxDef_12246],
    show auxDef_12246 K N (MvPolynomial.X 1) = MvPolynomial.X (2, 0) ^ (2 * N) by simp [auxDef_12246], ← pow_mul] at h
  rw [← h, mul_comm]

end aux_sym_5167.AuxNs4750
