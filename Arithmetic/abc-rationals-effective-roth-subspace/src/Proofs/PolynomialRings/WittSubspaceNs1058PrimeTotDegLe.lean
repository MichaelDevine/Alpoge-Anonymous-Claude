import Proofs.CoreArithmetic.WittSubspaceNs1058
import Proofs.WittSubspace.WittSubspaceNs372PrimeEqPred54
import Proofs.WittSubspace.WittSubspaceNs738WittEq70

namespace ExplicitBounds.WittSubspaceNs330.WittSubspaceNs1058
open Arithmetic2
open MvPolynomial PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048

private theorem tot_deg_le_lem_84 (r : ℕ) (v : Fin 3) :
    (mvpolyPolyAbsDef_2 r v).totalDegree ≤ r ^ 2 + 1 := by
  have sumDef_264 : (sum_eq_lem_32 r v).totalDegree ≤ 1 := by
    fin_cases v <;> simp only [sum_eq_lem_32, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · exact (totalDegree_X _).le
    · exact (totalDegree_X _).le
    · exact (totalDegree_add _ _).trans (max_le (totalDegree_X _).le (totalDegree_X _).le)
  have mvpoly_poly_tot_deg_le_lem_206 : (∏ e : Fin r, (X (.inr (.inr (v, e))) : MvPolynomial (MatrixLinearStruct354 r) ℤ) ^
      ((e : ℕ) + 1)).totalDegree
      ≤ r ^ 2 := by
    refine (totalDegree_finsetProd _ _).trans ?_
    calc ∑ e : Fin r, ((X (.inr (.inr (v, e))) : MvPolynomial (MatrixLinearStruct354 r) ℤ) ^
        ((e : ℕ) + 1)).totalDegree
        ≤ ∑ _e : Fin r, r := Finset.sum_le_sum fun e _ => by
          rw [totalDegree_X_pow]
          exact e.2
      _ = r ^ 2 := by simp [sq]
  refine (totalDegree_sub _ _).trans (max_le (sumDef_264.trans (by omega)) ?_)
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_X]
  omega

section Prime
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (m : ℕ)

private theorem witt_subspace_eq_lem_2724 {ι : Type} [Fintype ι] [DecidableEq ι] (i : ι) :
    WittJetPolynomials.LinearRecurrenceNs54 (wittSubspaceDef_172 p (fun _ : ι => m + 1) K (m + 1) Finset.univ) 1 m
        (threeSiteGhzOrWittVar p (fun _ : ι => m + 1) K i) :=
  (witt_subspace_mem_lem_172 (p := p) (K := K) (dep := fun _ : ι => m + 1)
      (n := m + 1) Finset.univ i m).core_arithmetic_eq_lem_216 (by simp)

private theorem witt_subspace_eq_lem_1094 (v : Fin 3) (e : ℕ) (l : Fin 2) :
    WittJetPolynomials.LinearRecurrenceNs54 (wittSubspaceDef_172 p (primeDef_54 3 (m + 1)) K (m + 1) Finset.univ) ((e + 1 : ℕ) : ℤ) m
        (wittSubspaceDef_382 p K m v e l) := by
  set z := threeSiteGhzOrWittVar p (primeDef_54 3 (m + 1)) K
  have hm := WittSubspaceNs372.mono_mem_lem_16 (p := p) (dep := primeDef_54 3 (m + 1)) (K := K) (n := m + 1)
      (T := Finset.univ)
  have hA : WittJetPolynomials.LinearRecurrenceNs54 (wittSubspaceDef_172 p (primeDef_54 3 (m + 1)) K (m + 1) Finset.univ) ((e + 1 : ℕ) : ℤ) m
      (z 1 ^ e * z 2) :=
    (((witt_subspace_eq_lem_2724 p K m 1).pow e).mul (witt_subspace_eq_lem_2724 p K m 2)).core_arithmetic_eq_lem_216 (by push_cast; ring)
  have hB : WittJetPolynomials.LinearRecurrenceNs54 (wittSubspaceDef_172 p (primeDef_54 3 (m + 1)) K (m + 1) Finset.univ) ((e + 1 : ℕ) : ℤ) m (z 0) :=
    (witt_subspace_eq_lem_2724 p K m 0).mono hm (by omega)
  have hC : WittJetPolynomials.LinearRecurrenceNs54 (wittSubspaceDef_172 p (primeDef_54 3 (m + 1)) K (m + 1) Finset.univ) ((e + 1 : ℕ) : ℤ) m
      (z 1 ^ e * z 2 - z 0) := by
    rw [sub_eq_add_neg]
    exact hA.add hB.mvpoly_poly_eq_lem_14
  have hxo : wittSubspaceDef_382 p K m v e l = ![![z 1 ^ e * z 2, z 0, z 1 ^ e * z 2 - z 0] v,
      ![z 0, z 1 ^ e * z 2, z 0] v] l := rfl
  rw [hxo]
  fin_cases l <;> fin_cases v
  · exact hA
  · exact hB
  · exact hC
  · exact hB
  · exact hA
  · exact hB

private theorem polynomial_rings_eq_lem_2870 (r : ℕ) (v : Fin 3) :
    WittJetPolynomials.LinearRecurrenceNs54 (wittSubspaceDef_172 p (fun _ : MatrixLinearStruct354 r => m + 1) K (m + 1) Finset.univ) ((r ^ 2 + 1 : ℕ) : ℤ) m
      (submoduleDef_218 p K r m v) :=
  (WittSubspaceNs738.witt_subspace_prop_of_witt_mvpoly_lem_64 (WittSubspaceNs372.mono_mem_lem_16) zero_le_one (witt_subspace_eq_lem_2724 p K m)
      (tot_deg_le_lem_84 r v)).core_arithmetic_eq_lem_216
    (by push_cast; ring)

end Prime

theorem polynomial_rings_eq_lem_284 : IsPrimeLePred20 := by
  intro p _ K _ r m
  refine ⟨fun v e γ P _ hP => ?_, fun γ Q _ hQ => ?_⟩
  · have h := WittSubspaceNs372.witt_subspace_mem_of_coeff_lem_10 (fun _ => le_rfl) (fun l => witt_subspace_eq_lem_1094 p K m v e l) hP
    simpa using h
  · have h := WittSubspaceNs372.witt_subspace_mem_of_coeff_lem_10 (fun _ => le_rfl) (fun l => polynomial_rings_eq_lem_2870 p K m r l) hQ
    simpa using h

end ExplicitBounds.WittSubspaceNs330.WittSubspaceNs1058
