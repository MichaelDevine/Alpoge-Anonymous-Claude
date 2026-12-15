module
public import Proofs.WittSubspace.Arithmetic2WittPrime26

@[expose] public section

open scoped BigOperators
noncomputable section
namespace Arithmetic2
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

theorem coeff_eq_of_witt_prime_lem_16 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ι : Type) (d n : ℕ)
    (c : Fin d → Fin d → WittVector p K) (l : ι × Fin d) :
    wittPrimeDef_26 p K ι d n c ((threeSiteGhzOrWittVar p (fun _ : ι × Fin d => n) K l).coeff 0) =
      ∑ a : Fin d, C ((c l.2 a).coeff 0) * (threeSiteGhzOrWittVar p (fun _ : ι × Fin d => n) K (l.1, a)).coeff 0 := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    have h0 : ∀ m : ι × Fin d, (threeSiteGhzOrWittVar p (fun _ : ι × Fin d => 0) K m).coeff 0 = 0 := fun m => by
      simp [threeSiteGhzOrWittVar]
    simp [h0]
  · have hX : (threeSiteGhzOrWittVar p (fun _ : ι × Fin d => n) K l).coeff 0 = X (⟨(l, 0), hn⟩ : ConvexMeasureNs106 fun _ : ι × Fin d => n) := by
      simp [threeSiteGhzOrWittVar, hn]
      try rfl
    rw [hX, wittPrimeDef_26, ev]
    erw [aeval_X]
    change WittVector.constantCoeff (∑ a : Fin d, _) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_mul]
    simp [WittVector.constantCoeff_apply, WittVector.map_coeff]

theorem coeff_eq_lem_868 : IsWittPrimeCoeffEqPred4 := by
  intro p _ K _ _ ι _ _ d n c q
  have hb : ∀ m : ι × Fin d, IsPolynomialRingsExistsPred102 p (fun _ : ι × Fin d => n) K (X m) =
      (threeSiteGhzOrWittVar p (fun _ : ι × Fin d => n) K m).coeff 0 ^ p ^ (n - 1) := fun m => by
    rw [IsPolynomialRingsExistsPred102, aeval_X]
  rw [hb, map_pow, coeff_eq_of_witt_prime_lem_16, sum_pow_char_pow, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_mul, hb, mul_pow, IsPolynomialRingsExistsPred102, aeval_C, algebraMap_eq, map_pow]

end Arithmetic2
