import Proofs.WittSubspace.WittSubspaceNs908WittMvpolyPoly
import Proofs.WittSubspace.WittSubspaceNs908PlaceWittSubspaceMem
import Proofs.ArtinGalois.WittSubspaceNs908CoeffEqMvpoly

noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs908
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial
open Arithmetic2.E.WittSubspaceNs908 (PolynomialRingsStruct44 PolynomialRingsStruct392 polynomialRingsDef_220 coreArithmeticDef_1746 polynomialRingsDef_150 mvpolyPolyDef_494 mvpolyPolyAbsDef_80 absDef_500 witt_subspace_eq_lem_2772 artin_galois_eq_of_prime_lem_22)

private theorem coeff_mem_lem_30 {σ ι : Type} (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (m k' : ℕ)
    (hk : 1 ≤ k') (r : ArtinGaloisNs1088 p σ (CoreArithmeticNs16 K fun _ : ι => m + 1)) (i : σ) :
    ((r i).coeff 0) ^ p ^ m ∈ submoduleAbsDef_20 p K (m + 1) k' r := by
  let v : ConvexMeasureNs106 (fun _ : σ => m + 1) := ⟨(i, 0), Nat.succ_pos m⟩
  have hsupp : (X v ^ p ^ m : CoreArithmeticNs16 K (fun _ : σ => m + 1)).support = {Finsupp.single v (p ^ m)} := by
    classical
    rw [X_pow_eq_monomial]
    simp [support_monomial]
  have IsPolyCoeffNatDegLePred6 := artin_galois_eq_of_prime_lem_22 (σ := σ) p m v rfl
  refine Submodule.mem_map.2 ⟨X v ^ p ^ m, Submodule.mem_inf.2 ⟨?_, ?_⟩, ?_⟩
  · refine (supp_iff_lem_72 (p := p)).2 fun a ha => ?_
    rw [hsupp, Finset.mem_singleton] at ha
    subst ha
    exact IsPolyCoeffNatDegLePred6.ge
  · refine (supp_iff_lem_50 (p := p)).2 fun a ha => ?_
    rw [hsupp, Finset.mem_singleton] at ha
    subst ha
    rw [IsPolyCoeffNatDegLePred6]
    exact_mod_cast hk
  · simp only [AlgHom.toLinearMap_apply, map_pow, ideal_eq_lem_354]
    rfl

private theorem matrix_linear_eq_of_mvpoly_poly_lem_594 {ι κ : Type} (n s k : ℕ) (τ : ι → ℝ) (u : ℕ → ι) (p : ℕ) [Fact p.Prime]
    (ρ : κ → MvPolynomial ι (WittSubspaceNs46 p)) (E : κ → ℕ) (j : Fin s) :
    wittMvpolyPolyDef_66 p n (relativeLogHeight n k τ E ρ u) (Sum.inr ((j, ()), 1)) =
      mvpolyPolyDef_494 (κ := Empty) (φ := Unit) (s := s) p n k τ Empty.elim (mvpolyPolyDef_1040 u) (Sum.inr ((j, ()), 1)) := by
  simp [wittMvpolyPolyDef_66, relativeLogHeight, mvpolyPolyDef_494, mvpolyPolyAbsDef_80]

theorem matrix_linear_le_lem_510 : MvpolyPolyPrimeStruct38 := by
  intro ι κ _ _ n s k hn hk τ u p _ ρ E j
  refine ⟨?_, fun a G => ?_⟩
  · have h_le_hyp_1824 : 1 ≤ polynomialRingsDef_150 k := by
      have h_dvd_hyp_98 := Nat.one_le_pow 8 k hk
      unfold polynomialRingsDef_150
      omega
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simpa only [Nat.add_sub_cancel] using
      coeff_mem_lem_30 p (MatrixLinearNs370.AlgClosureLoc6 p) m (polynomialRingsDef_150 k) h_le_hyp_1824 (wittMvpolyPolyDef_66 p (m + 1) (relativeLogHeight (m + 1) k τ E ρ u))
        (Sum.inr ((j, ()), 1))
  · rw [matrix_linear_eq_of_mvpoly_poly_lem_594]
    exact witt_subspace_eq_lem_2772 ι Empty Unit n s k hn τ Empty.elim (mvpolyPolyDef_1040 u) p j () a G

end Arithmetic2.AllDegreesForm.WittSubspaceNs908
