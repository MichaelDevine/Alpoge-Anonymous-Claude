module

public import Proofs.ArtinGalois.AbelianHeightsNs378DerivStruct10

@[expose] public section

noncomputable section

namespace Corollaries.AbelianHeightsNs378

open Polynomial IntermediateField

private lemma artin_galois_eq_lem_752 (matrix_linear_prop_of_ideal_matrix_lem : DerivStruct10) {k : Type} [Field k]
    [CharZero k] (s : PowerSeries k) (q : k) (hs : PowerSeries.constantCoeff s = q ^ 2)
    (hq : q ≠ 0) : ∃ ρ : PowerSeries k, ρ ^ 2 = s := by
  obtain ⟨ρ, -, hρ⟩ := matrix_linear_prop_of_ideal_matrix_lem k (X ^ 2 - C s) q (by simp [hs]) (by simp [hq])
  exact ⟨ρ, sub_eq_zero.mp (by simpa using hρ)⟩

theorem artin_galois_eq_lem_6582 : IsArtinGaloisEqPred1934 := by
  intro matrix_linear_prop_of_ideal_matrix_lem k K E _ _ _ _ _ _ _ _ φ f r s q hr hrf hφ hs hq
  obtain ⟨ρ, hρ⟩ := artin_galois_eq_lem_752 matrix_linear_prop_of_ideal_matrix_lem s q hs hq
  let _ : Algebra K (LaurentSeries k) := φ.toRingHom.toAlgebra
  have := IsScalarTower.of_algebraMap_eq (R := k) (S := K) (A := LaurentSeries k)
    fun c => (φ.commutes c).symm
  have hmonic : (X ^ 2 - C f).Monic := monic_X_pow_sub_C f two_ne_zero
  have hint : IsIntegral K r := ⟨_, hmonic, by simp [hrf]⟩
  have hdvd : minpoly K r ∣ X ^ 2 - C f := minpoly.dvd K r (by simp [hrf])
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : ∃ y : LaurentSeries k, aeval y (minpoly K r) = 0 := by
    by_cases hmem : r ∈ (algebraMap K E).range
    · obtain ⟨c, rfl⟩ := hmem
      exact ⟨φ c, by simp [minpoly.eq_X_sub_C, sub_eq_zero]; rfl⟩
    · refine ⟨ρ, ?_⟩
      rw [← eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) hmonic hdvd
        (by rw [natDegree_X_pow_sub_C]; exact (minpoly.two_le_natDegree_iff hint).mpr hmem)]
      have hfφ : algebraMap K (LaurentSeries k) f = φ f := rfl
      simp [hfφ, hφ, ← hρ]
  obtain ⟨y, hy⟩ := witt_subspace_prop_of_mvpoly_poly_lem_138
  let pb := PowerBasis.ofAdjoinSimpleEqTop hint hr
  let ψ := pb.lift y (by simpa [pb] using hy)
  exact ⟨ψ.restrictScalars k, ψ.commutes⟩

end Corollaries.AbelianHeightsNs378
