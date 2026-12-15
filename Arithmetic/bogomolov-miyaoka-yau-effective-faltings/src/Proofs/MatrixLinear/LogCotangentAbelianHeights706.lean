module
public import Proofs.PolynomialRings.LogCotangentPolynomialRingsNs1204

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open MvPolynomial
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}

namespace PolynomialRingsNs1204
variable (F : PolynomialRingsNs1204 ρ)

def abelian_heights_prop_lem_706 (n : ℕ) : Submodule k (MvPolynomial (Fin (r + 1)) k) where
  carrier := {q | ∃ p : MvPolynomial (Fin (F.r₁ + 1)) k, p.IsHomogeneous n ∧
    aeval F.Φ p - q ∈ Ideal.span (Set.range ρ)}
  add_mem' := by
    rintro q q' ⟨p, hp, h⟩ ⟨p', hp', h'⟩
    refine ⟨p + p', hp.add hp', ?_⟩
    rw [map_add]
    convert (Ideal.span (Set.range ρ)).add_mem h h' using 1
    ring
  zero_mem' := ⟨0, isHomogeneous_zero _ _ _, by simp⟩
  smul_mem' := by
    rintro c q ⟨p, hp, h⟩
    refine ⟨c • p, (homogeneousSubmodule _ k n).smul_mem c hp, ?_⟩
    rw [map_smul, ← smul_sub, smul_eq_C_mul]
    exact (Ideal.span (Set.range ρ)).mul_mem_left _ h

theorem submodule_le_lem_48 (a b : ℕ) : F.abelian_heights_prop_lem_706 a * F.abelian_heights_prop_lem_706 b ≤ F.abelian_heights_prop_lem_706 (a + b) := by
  rw [Submodule.mul_le]
  rintro q ⟨p, hp, h⟩ q' ⟨p', hp', h'⟩
  refine ⟨p * p', hp.mul hp', ?_⟩
  rw [map_mul]
  have : aeval F.Φ p * aeval F.Φ p' - q * q' =
      (aeval F.Φ p - q) * aeval F.Φ p' + q * (aeval F.Φ p' - q') := by ring
  rw [this]
  exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ h) (Ideal.mul_mem_left _ _ h')

theorem submodule_deg_le_lem_2 : homogeneousSubmodule (Fin (r + 1)) k F.D ≤ F.abelian_heights_prop_lem_706 1 := by
  intro q hq
  rw [mem_homogeneousSubmodule] at hq
  rw [q.as_sum]
  refine Submodule.sum_mem _ fun ν hν => ?_
  have IsPolyCoeffNatDegLePred6 : ν.degree = F.D := by
    rw [Finsupp.degree_eq_weight_one]
    exact hq (mem_support_iff.mp hν)
  obtain ⟨p, hp, h⟩ := F.matrix_linear_eq_zero_of_matrix_sum_lem ν IsPolyCoeffNatDegLePred6
  have hm : monomial ν (q.coeff ν) = q.coeff ν • monomial ν (1 : k) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [hm]
  exact Submodule.smul_mem _ _ ⟨p, hp, h⟩

theorem mvpoly_poly_ideal_exists_lem_6 (n : ℕ) : F.abelian_heights_prop_lem_706 1 ^ n ≤ F.abelian_heights_prop_lem_706 n := by
  induction n with
  | zero =>
    rw [pow_zero, Submodule.one_le]
    exact ⟨1, isHomogeneous_one _ _, by simp⟩
  | succ n ih =>
    rw [pow_succ]
    exact (mul_le_mul' ih le_rfl).trans (F.submodule_le_lem_48 n 1)

theorem mvpoly_poly_ideal_mem_lem_16 (n : ℕ) {q : MvPolynomial (Fin (r + 1)) k}
    (hq : q.IsHomogeneous (n * F.D)) : ∃ p : MvPolynomial (Fin (F.r₁ + 1)) k, p.IsHomogeneous n ∧
      aeval F.Φ p - q ∈ Ideal.span (Set.range ρ) := by
  have hle : homogeneousSubmodule (Fin (r + 1)) k (n * F.D) ≤ F.abelian_heights_prop_lem_706 n := by
    rw [← homogeneousSubmodule_one_pow, mul_comm, pow_mul, homogeneousSubmodule_one_pow]
    have deriv_coeff_nat_deg_le_lem_6 : ∀ m : ℕ, homogeneousSubmodule (Fin (r + 1)) k F.D ^ m ≤ F.abelian_heights_prop_lem_706 1 ^ m := by
      intro m
      induction m with
      | zero => exact le_rfl
      | succ m ih =>
        rw [pow_succ, pow_succ]
        exact mul_le_mul' ih F.submodule_deg_le_lem_2
    exact (deriv_coeff_nat_deg_le_lem_6 n).trans (F.mvpoly_poly_ideal_exists_lem_6 n)
  exact hle hq

end PolynomialRingsNs1204
end Corollaries.LogCotangent
