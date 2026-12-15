module
public import Proofs.WittSubspace.CoreArithmeticNs1322WittTeichmullerPrime
public import Foundations.WittJets.WittJetPolynomialsPolynomialRingsEqPart2

@[expose] public section

noncomputable section
namespace Arithmetic2.WittSubspaceWeightNs10.CoreArithmeticNs1322
open PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42 Arithmetic2.WittSubspaceWeightNs10.Core

def primeDef_238 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) {ι : Type} (ω : ι → ℝ) (u : ℝ) :
    WittJetPolynomials.FilteredRingGrading (MatrixLinearNs166 K n ι) where
  F x := (IsSubmoduleAbsLePred p _ K ω (x * u)).toAddSubgroup
  one := by
    show (1 : MatrixLinearNs166 K n ι) ∈ IsSubmoduleAbsLePred p _ K ω (((0 : ℤ) : ℝ) * u)
    simpa using abs_mem_lem_232 (Submodule.zero_mem (IsSubmoduleAbsLePred p (fun _ : ι => n) K ω 0)) 0
  mul := fun {x y a b} ha hb => by
    show a * b ∈ IsSubmoduleAbsLePred p _ K ω (((x + y : ℤ) : ℝ) * u)
    rw [Int.cast_add, add_mul]
    exact witt_subspace_mem_lem_190 ha hb

theorem witt_subspace_prop_of_witt_prime_lem_32 {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] {Φ : WittJetPolynomials.FilteredRingGrading S} {m : ℕ} (n : ℕ)
    {D : WittVector p S} (hD : WittJetPolynomials.LinearRecurrenceNs54 Φ 1 m D) : WittJetPolynomials.LinearRecurrenceNs54 Φ ((n : ℤ) - 1) m (wittTeichmullerCoeffDef_6 n D) := by
  have h0 : D.coeff 0 ∈ Φ.F 1 := by simpa using hD 0 (Nat.zero_le _)
  have ht : WittJetPolynomials.LinearRecurrenceNs54 Φ 1 m (WittVector.teichmuller p (D.coeff 0)) := WittJetPolynomials.LinearRecurrenceNs54.witt_teichmuller_prop_lem_4 h0
  have hs : WittJetPolynomials.LinearRecurrenceNs54 Φ 1 m (D - WittVector.teichmuller p (D.coeff 0)) := by
    rw [sub_eq_add_neg]
    exact hD.add ht.mvpoly_poly_eq_lem_14
  have hneg : WittJetPolynomials.LinearRecurrenceNs54 Φ 0 m (-1 : WittVector p S) := (WittJetPolynomials.LinearRecurrenceNs54.mvpoly_poly_eq_lem (Φ := Φ) (m := m)).mvpoly_poly_eq_lem_14
  refine WittJetPolynomials.LinearRecurrenceNs54.core_arithmetic_prop_lem_8 fun i hi => ?_
  have hi' : i < n := Finset.mem_range.1 hi
  exact (((hneg.pow i).mul (ht.pow (n - 1 - i))).mul (hs.pow i)).core_arithmetic_eq_lem_216 (by omega)

theorem witt_subspace_le_lem_1240 : IsWittPrimeCoeffLtPred2 := by
  intro p _ K _ _ n ι ω γ D hD j hj
  have hn : 1 ≤ n := by omega
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have key : ∀ (x : ℤ) (i : ℕ), ((x * (p : ℤ) ^ i : ℤ) : ℝ) * (γ / (p : ℝ) ^ (n - 1)) =
      x * γ * ((p : ℝ) ^ (i + 1) / (p : ℝ) ^ n) := by
    intro x i
    have hpn : (p : ℝ) ^ n = (p : ℝ) ^ (n - 1) * p := by
      rw [← pow_succ]
      congr 1
      omega
    rw [hpn, pow_succ, mul_div_mul_right _ _ hp.ne']
    push_cast
    ring
  have h_eq_hyp_4562 : WittJetPolynomials.LinearRecurrenceNs54 (primeDef_238 p K n ω (γ / (p : ℝ) ^ (n - 1))) 1 (n - 1) D := fun i hi => by
    show D.coeff i ∈ IsSubmoduleAbsLePred p _ K ω (((1 * (p : ℤ) ^ i : ℤ) : ℝ) * (γ / (p : ℝ) ^ (n - 1)))
    rw [key 1 i, Int.cast_one, one_mul]
    exact hD i (by omega)
  have hI := witt_subspace_prop_of_witt_prime_lem_32 n h_eq_hyp_4562
  have hc : ((((n : ℤ) - 1) * (p : ℤ) ^ j : ℤ) : ℝ) * (γ / (p : ℝ) ^ (n - 1)) =
      ((n : ℝ) - 1) * γ * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) := by
    rw [key _ j, Int.cast_sub, Int.cast_natCast, Int.cast_one]
  refine ⟨?_, ?_⟩
  · have h := hI j (by omega)
    change (wittTeichmullerCoeffDef_6 n D).coeff j ∈
      IsSubmoduleAbsLePred p _ K ω ((((n : ℤ) - 1) * (p : ℤ) ^ j : ℤ) * (γ / (p : ℝ) ^ (n - 1))) at h
    rwa [hc] at h
  · have h := hI.mvpoly_poly_eq_lem_14 j (by omega)
    change (-wittTeichmullerCoeffDef_6 n D).coeff j ∈
      IsSubmoduleAbsLePred p _ K ω ((((n : ℤ) - 1) * (p : ℤ) ^ j : ℤ) * (γ / (p : ℝ) ^ (n - 1))) at h
    rwa [hc] at h

end Arithmetic2.WittSubspaceWeightNs10.CoreArithmeticNs1322
