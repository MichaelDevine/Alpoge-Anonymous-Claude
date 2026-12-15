module
public import Proofs.WittSubspace.ArtinGaloisNs2402WittMvpoly6

@[expose] public section

noncomputable section
namespace Arithmetic2.Variants.WittSubspaceNs612.ArtinGaloisNs2402
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42

private theorem matrix_linear_eq_of_prime_lem_34 (p : ℕ) [Fact p.Prime] {κ : Type} {n : ℕ} (hn : 0 < n) (v : ConvexMeasureNs106 fun _ : κ => n)
    (core_arithmetic_eq_lem_15176 : v.1.2 = 0) : deg_ne_lem p (1 : κ → ℝ) (Finsupp.single v (p ^ (n - 1))) = 1 := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  rw [deg_ne_lem, Finsupp.weight_single]
  simp only [val_iff_lem_160, core_arithmetic_eq_lem_15176, Pi.one_apply, one_mul, zero_add, pow_one, nsmul_eq_mul]
  rw [show (p : ℝ) ^ n = p ^ (n - 1) * p by rw [← pow_succ, Nat.sub_add_cancel hn]]
  push_cast
  field_simp

theorem matrix_linear_eq_lem_2324 : IsPrimeCoeffLePred2 := by
  intro p _ K _ _ n k ι κ r q hn hk
  classical
  let v : ConvexMeasureNs106 fun _ : κ => n := ⟨(q, 0), hn⟩
  have IsPolyCoeffNatDegLePred6 := matrix_linear_eq_of_prime_lem_34 p hn v rfl
  refine Submodule.mem_map.2 ⟨X v ^ p ^ (n - 1), ?_, ?_⟩
  · rw [X_pow_eq_monomial]
    refine ⟨?_, ?_⟩
    · rw [IsSubmoduleAbsLePred4, SetLike.mem_coe, mem_restrictSupport_iff]
      simp [support_monomial, IsPolyCoeffNatDegLePred6]
    · rw [IsSubmoduleAbsLePred, SetLike.mem_coe, mem_restrictSupport_iff]
      simp only [support_monomial, one_ne_zero, ite_false, Finset.coe_singleton, Set.singleton_subset_iff,
        Set.mem_ofPred_eq, IsPolyCoeffNatDegLePred6]
      exact_mod_cast hk
  · rw [AlgHom.toLinearMap_apply, map_pow, ev, aeval_X]

end Arithmetic2.Variants.WittSubspaceNs612.ArtinGaloisNs2402
