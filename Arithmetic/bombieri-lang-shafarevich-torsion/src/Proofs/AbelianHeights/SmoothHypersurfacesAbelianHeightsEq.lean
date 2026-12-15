import Proofs.ArtinGalois.SmoothHypersurfacesDefsPolynomialRingsNs10
set_option autoImplicit false

open MvPolynomial NumberField IsDedekindDomain
namespace SmoothHypersurfaces

theorem abelian_heights_eq_lem_2916 : IsMvpolyPolyEqPred100 → PrimeSpectrumIdealValStruct2 → LogHeightFinrankLogStruct → WittSubspaceNs344 → IsMvpolyPolyPrimeSpectrumExistsPred := by
  intro artin_galois_le_lem_2234 absDef_184 sh matrix_eq_lem_2602 n d r d3
  obtain ⟨c, hc⟩ := matrix_eq_lem_2602 n d r d3
  refine ⟨r * c, fun K _ _ rk S F hF matrix_linear_le_lem_2338 => ?_⟩
  have n0 : ∀ v ∈ S, Ideal.absNorm v.asIdeal ≠ 0 := fun v _ h => v.ne_bot (Ideal.absNorm_eq_zero_iff.1 h)
  have MatrixLinearNs996 := Finset.prod_pos fun v m => Nat.pos_of_ne_zero (n0 v m)
  obtain ⟨g, hg⟩ := hc K rk _ (map (algebraMap _ K) F) MatrixLinearNs996 (hF.map _) fun O o => by
    have m : ∀ x : (S : Set (HeightOneSpectrum (𝓞 K))).integer K, algebraMap _ K x ∈ O := fun x => by
      rcases (absDef_184.2 K).1 O with rfl | ⟨v, rfl⟩
      · exact ValuationSubring.mem_top _
      · exact x.2 v fun h => (absDef_184.2 K).2 S v h o
    exact ⟨map ((algebraMap _ K).codRestrict O m) F, map_map _ _ F, ((artin_galois_le_lem_2234 n _ F).2.2.2.2.2.1 O _).2.2.2.2 matrix_linear_le_lem_2338⟩
  have WittSubspaceWeightNs10 : (1 : ℝ) ≤ (∏ v ∈ S, Ideal.absNorm v.asIdeal : ℕ) := Nat.one_le_cast.2 MatrixLinearNs996
  have D1 : (1 : ℝ) ≤ |(discr K : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero K)
  have PolynomialRingsNs244 := one_le_pow₀ (n := c) (one_le_mul_of_one_le_of_one_le WittSubspaceWeightNs10 D1)
  have c1 : (0 : ℝ) < c + 1 := by positivity
  refine ⟨g, fun α => ((sh K _).2.1 ((c + 1) * _) (one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_left c.cast_nonneg) PolynomialRingsNs244) ⟨(hg α).1, fun ι => ((hg α).2 ι).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (zero_le_one.trans PolynomialRingsNs244))⟩).trans ?_⟩
  rw [rk, mul_assoc, Real.log_mul c1.ne' (one_pos.trans_le PolynomialRingsNs244).ne', Real.log_pow, Real.log_mul (one_pos.trans_le WittSubspaceWeightNs10).ne' (one_pos.trans_le D1).ne', Nat.cast_prod,
    Real.log_prod fun v m => Nat.cast_ne_zero.2 (n0 v m)]
  exact mul_le_mul_of_nonneg_left (by linarith [Real.log_le_sub_one_of_pos c1]) r.cast_nonneg

end SmoothHypersurfaces
