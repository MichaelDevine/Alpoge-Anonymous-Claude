module
public import Proofs.MvPolynomial.MvpolyIdealAevalDefs

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294
open MvPolynomial
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}

namespace AuxNs3541
variable (F : AuxNs3541 ρ)

def aux_sym_10555 (n : ℕ) : Submodule k (MvPolynomial (Fin (r + 1)) k) where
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

theorem aux_le_lem_1978 (a b : ℕ) : F.aux_sym_10555 a * F.aux_sym_10555 b ≤ F.aux_sym_10555 (a + b) := by
  rw [Submodule.mul_le]
  rintro q ⟨p, hp, h⟩ q' ⟨p', hp', h'⟩
  refine ⟨p * p', hp.mul hp', ?_⟩
  rw [map_mul]
  have : aeval F.Φ p * aeval F.Φ p' - q * q' =
      (aeval F.Φ p - q) * aeval F.Φ p' + q * (aeval F.Φ p' - q') := by ring
  rw [this]
  exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ h) (Ideal.mul_mem_left _ _ h')

theorem aux_le_lem_3879 : homogeneousSubmodule (Fin (r + 1)) k F.D ≤ F.aux_sym_10555 1 := by
  intro q hq
  rw [mem_homogeneousSubmodule] at hq
  rw [q.as_sum]
  refine Submodule.sum_mem _ fun ν hν => ?_
  have aux_sym_8921 : ν.degree = F.D := by
    rw [Finsupp.degree_eq_weight_one]
    exact hq (mem_support_iff.mp hν)
  obtain ⟨p, hp, h⟩ := F.aux_sym_2770 ν aux_sym_8921
  have hm : monomial ν (q.coeff ν) = q.coeff ν • monomial ν (1 : k) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [hm]
  exact Submodule.smul_mem _ _ ⟨p, hp, h⟩

theorem aux_le_lem_2894 (n : ℕ) : F.aux_sym_10555 1 ^ n ≤ F.aux_sym_10555 n := by
  induction n with
  | zero =>
    rw [pow_zero, Submodule.one_le]
    exact ⟨1, isHomogeneous_one _ _, by simp⟩
  | succ n ih =>
    rw [pow_succ]
    exact (mul_le_mul' ih le_rfl).trans (F.aux_le_lem_1978 n 1)

theorem mvpoly_ideal_mem_lem_5 (n : ℕ) {q : MvPolynomial (Fin (r + 1)) k}
    (hq : q.IsHomogeneous (n * F.D)) : ∃ p : MvPolynomial (Fin (F.r₁ + 1)) k, p.IsHomogeneous n ∧
      aeval F.Φ p - q ∈ Ideal.span (Set.range ρ) := by
  have hle : homogeneousSubmodule (Fin (r + 1)) k (n * F.D) ≤ F.aux_sym_10555 n := by
    rw [← homogeneousSubmodule_one_pow, mul_comm, pow_mul, homogeneousSubmodule_one_pow]
    have aux_sym_5406 : ∀ m : ℕ, homogeneousSubmodule (Fin (r + 1)) k F.D ^ m ≤ F.aux_sym_10555 1 ^ m := by
      intro m
      induction m with
      | zero => exact le_rfl
      | succ m ih =>
        rw [pow_succ, pow_succ]
        exact mul_le_mul' ih F.aux_le_lem_3879
    exact (aux_sym_5406 n).trans (F.aux_le_lem_2894 n)
  exact hle hq

end AuxNs3541
end AuxNs3019.AuxNs3294
