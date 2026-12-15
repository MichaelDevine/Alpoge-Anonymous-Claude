module
public import Proofs.WittSubspace.WittSubspaceNs1056WittEq100Part2

@[expose] public section

noncomputable section
namespace Arithmetic2.WittSubspaceNs82.WittSubspaceNs1056
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2.WittSubspaceNs70 Arithmetic2.WittSubspaceNs82

namespace WittSubspaceNs164

theorem witt_supp_exists_lem_2 (h : WittSubspaceNs170) : WittSubspaceNs164 := by
  intro p _ K _ r m θ e g P y L U E' N hP hN hLU
  have key : ∀ I ∈ (core_arithmetic_eq_of_prime_lem_4 p (primeDef_54 2 (m + 1)) K P).support.filter (fun I => deg_ne_lem p 1 I < 1),
      ∃ R : CoreArithmeticNs16 K (matrixLinearDef_134 r m), ev K (primeDef_54 2 (m + 1))
        ![L, WittVector.map C θ * L + threeSiteGhzOrWittVar p (matrixLinearDef_134 r m) K y ^ e * U] (D p K I P) = mvpolyPolyDef_868 p K r m y ^ N * R := by
    intro I hI
    have hlt := (Finset.mem_filter.1 hI).2
    have h0 : 0 ≤ deg_ne_lem p 1 I := witt_subspace_le_lem_98 (p := p) (fun _ => zero_le_one) I
    refine h p K r m θ e g P I y L U N hP ?_ hLU
    have : ((e : ℝ) + m + 1) * deg_ne_lem p 1 I ≤ (e + m + 1) := by
      have : (0 : ℝ) ≤ e + m + 1 := by positivity
      nlinarith
    linarith
  choose R hR using key
  classical
  refine ⟨∑ I ∈ (core_arithmetic_eq_of_prime_lem_4 p (primeDef_54 2 (m + 1)) K P).support.filter (fun I => deg_ne_lem p 1 I < 1),
    (if hI : I ∈ (core_arithmetic_eq_of_prime_lem_4 p (primeDef_54 2 (m + 1)) K P).support.filter (fun I => deg_ne_lem p 1 I < 1) then R I hI else 0) *
      ev K (primeDef_54 2 (m + 1)) E' (monomial I 1), ?_⟩
  rw [primeDef_86, Finset.mul_sum]
  refine Finset.sum_congr rfl fun I hI => ?_
  simp only [hI, ↓reduceDIte]
  rw [hR I hI, mul_assoc]

end WittSubspaceNs164

theorem witt_supp_exists_lem : WittSubspaceNs164 := WittSubspaceNs164.witt_supp_exists_lem_2 witt_subspace_mem_lem_634

end Arithmetic2.WittSubspaceNs82.WittSubspaceNs1056
