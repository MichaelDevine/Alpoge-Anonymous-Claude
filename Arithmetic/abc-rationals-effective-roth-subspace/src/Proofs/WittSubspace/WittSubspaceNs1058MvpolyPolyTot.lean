import Proofs.CoreArithmetic.WittSubspaceNs1058
import Proofs.WittSubspace.WittSubspaceNs372PrimeEqPred54
import Proofs.WittSubspace.WittSubspaceNs738WittEq70
import Proofs.WittSubspace.WittSubspaceNs1048IdealEq354

open MvPolynomial
open PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048

noncomputable section
namespace ExplicitBounds.WittSubspaceNs330.WittSubspaceNs1058
open Arithmetic2

private def IsMvpolyPolyTotDegLePred (r : ℕ) (v : Fin 3) (e : Fin r) : Fin 3 → MvPolynomial (MatrixLinearStruct354 r) ℤ :=
  ![X (.inl (if v = 1 then 0 else 1)), X (.inr (.inr (v, e))),
    X (.inr (.inl v)) * ∏ e' ∈ Finset.univ.erase e, X (.inr (.inr (v, e'))) ^ ((e' : ℕ) + 1)]

private theorem tot_deg_le_lem_146 (r : ℕ) (v : Fin 3) (e : Fin r) (l : Fin 3) :
    (IsMvpolyPolyTotDegLePred r v e l).totalDegree ≤ r ^ 2 + 1 := by
  have hX : ∀ x : MatrixLinearStruct354 r, (X x : MvPolynomial (MatrixLinearStruct354 r) ℤ).totalDegree ≤ r ^ 2 + 1
      := fun x => by
    rw [totalDegree_X]; omega
  have h2 : ∑ e' : Fin r, ((e' : ℕ) + 1) ≤ r ^ 2 := by
    calc ∑ e' : Fin r, ((e' : ℕ) + 1) ≤ ∑ h_step_hyp_62570 : Fin r, r := Finset.sum_le_sum fun e' _ => e'.2
      _ = r ^ 2 := by simp [sq]
  fin_cases l
  · exact hX _
  · exact hX _
  · show (X _ * ∏ e' ∈ Finset.univ.erase e, _).totalDegree ≤ _
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_X]
    have h1 : (∏ e' ∈ Finset.univ.erase e,
        (X (.inr (.inr (v, e'))) : MvPolynomial (MatrixLinearStruct354 r) ℤ) ^ ((e' : ℕ) + 1)).totalDegree ≤
          ∑ e' : Fin r, ((e' : ℕ) + 1) := by
      refine (totalDegree_finsetProd _ _).trans ?_
      refine (Finset.sum_le_sum fun e' _ => (totalDegree_X_pow _ _).le).trans ?_
      exact Finset.sum_le_sum_of_subset (Finset.erase_subset _ _)
    omega

theorem witt_subspace_eq_lem_448 : IsPrimeExistsPred142 := by
  intro p _ K _ r m v e
  set U := threeSiteGhzOrWittVar p (fun _ : MatrixLinearStruct354 r => m + 1) K
  set z : ArtinGaloisNs1088 p (Fin 3) (CoreArithmeticNs16 K fun _ : MatrixLinearStruct354 r => m + 1) := fun l => aeval U
      (IsMvpolyPolyTotDegLePred r v e l) with hz
  refine ⟨ev K _ z, ?_, ?_, ?_⟩
  · rw [ideal_eq_lem_354]
    simp [hz, IsMvpolyPolyTotDegLePred, U, threeSiteGhzOrWittVar, submoduleDef_8]
  · intro γ Q _ hQ
    have hzI : ∀ l, WittJetPolynomials.LinearRecurrenceNs54 (wittSubspaceDef_172 p (fun _ : MatrixLinearStruct354 r => m + 1) K (m + 1) Finset.univ)
        ((r ^ 2 + 1 : ℕ) : ℤ) m (z l) := by
      intro l
      have hu : ∀ i, WittJetPolynomials.LinearRecurrenceNs54 (wittSubspaceDef_172 p (fun _ : MatrixLinearStruct354 r => m + 1) K
          (m + 1) Finset.univ) 1 m (U i) :=
        fun i => (witt_subspace_mem_lem_172 Finset.univ i m).core_arithmetic_eq_lem_216 (by simp)
      have h := WittSubspaceNs738.witt_subspace_prop_of_witt_mvpoly_lem_64 WittSubspaceNs372.mono_mem_lem_16 zero_le_one hu
          (tot_deg_le_lem_146 r v e l)
      simpa using h
    have := WittSubspaceNs372.witt_subspace_mem_of_coeff_lem_10 (fun _ => le_rfl) hzI hQ
    push_cast at this
    exact this
  · intro P
    refine DFunLike.congr_fun (combinatorics_graph_eq_of_supp_zmod_lem_2 fun i => ?_) P
    have mvpoly_poly_coeff_eq_lem_106 : ∀ l : Fin 3, WittVector.truncate (m + 1)
        (WittVector.map (ev K (primeDef_54 3 (m + 1)) z : CoreArithmeticNs16 K (primeDef_54 3 (m + 1)) →+* _)
            (threeSiteGhzOrWittVar p (primeDef_54 3 (m + 1)) K l)) =
          WittVector.truncate (m + 1) (z l) := fun l => witt_eq_lem_228 (K := K)
              (dep := primeDef_54 3 (m + 1)) z l
    have hR : aeval U ((X (.inr (.inl v)) : MvPolynomial (MatrixLinearStruct354 r) ℤ) *
        ∏ e' : Fin r, X (.inr (.inr (v, e'))) ^ ((e' : ℕ) + 1)) =
        z 1 ^ ((e : ℕ) + 1) * z 2 := by
      rw [show z 1 = aeval U (X (.inr (.inr (v, e)))) from rfl,
        show z 2 = aeval U ((X (.inr (.inl v)) : MvPolynomial (MatrixLinearStruct354 r) ℤ) *
          ∏ e' ∈ Finset.univ.erase e, X (.inr (.inr (v, e'))) ^ ((e' : ℕ) + 1)) from rfl,
        ← map_pow, ← map_mul, ← Finset.mul_prod_erase Finset.univ
          (fun e' : Fin r => (X (.inr (.inr (v, e'))) : MvPolynomial (MatrixLinearStruct354 r) ℤ) ^
              ((e' : ℕ) + 1))
          (Finset.mem_univ e)]
      congr 1
      ring
    have hrel : WittVector.truncate (m + 1) (submoduleDef_218 p K r m v) =
        WittVector.truncate (m + 1) (aeval U (sum_eq_lem_32 r v)) -
          WittVector.truncate (m + 1) (z 1) ^ ((e : ℕ) + 1) * WittVector.truncate
              (m + 1) (z 2) := by
      rw [← map_pow, ← map_mul, ← map_sub, ← hR, ← map_sub]
      rfl
    have h0 : z 0 = U (.inl (if v = 1 then 0 else 1)) := by
      simp [hz, IsMvpolyPolyTotDegLePred]
    show WittVector.truncate (m + 1) (U (.inl i)) = WittVector.truncate (m + 1) _
    simp only [Pi.add_apply, ArtinGaloisNs1088.map, wittSubspaceDef_382]
    fin_cases v <;> fin_cases i <;> simp [PlacedTensorLiouville.MatrixLinearNs1650.sig] <;> simp only
        [mvpoly_poly_coeff_eq_lem_106, h0] <;> simp_all [sum_eq_lem_32]

end ExplicitBounds.WittSubspaceNs330.WittSubspaceNs1058
