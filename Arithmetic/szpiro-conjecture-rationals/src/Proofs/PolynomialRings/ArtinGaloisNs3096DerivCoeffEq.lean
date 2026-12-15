module
public import Proofs.ArtinGalois.ArtinGaloisNs3096PrimePrime

@[expose] public section

noncomputable section
namespace Arithmetic2.V.ArtinGaloisNs3096
open MvPolynomial

private theorem deriv_coeff_eq_of_mvpoly_poly_lem_10 {σ R : Type} [CommRing R] (i : σ) (P : MvPolynomial σ R) (t : σ →₀ ℕ) :
    (pderiv i P).coeff t = P.coeff (t + Finsupp.single i 1) * ((t i : R) + 1) := by
  classical
  induction P using MvPolynomial.induction_on' with
  | monomial u a =>
    rw [pderiv_monomial, coeff_monomial, coeff_monomial]
    by_cases h1 : u = t + Finsupp.single i 1
    · subst h1
      simp [Finsupp.add_apply]
    · simp only [h1, ↓reduceIte, zero_mul]
      split_ifs with h2
      · have hu : u i = 0 := by
          by_contra hu
          apply h1
          rw [← h2]
          exact (tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hu))).symm
        rw [hu, Nat.cast_zero, mul_zero]
      · rfl
  | add p q hp hq =>
    simp [hp, hq, add_mul]

private theorem artin_galois_eq_lem_1954 {σ : Type} (t : σ →₀ ℕ) (i : σ) :
    ((t + Finsupp.single i 1).sum fun _ e => e) = (t.sum fun _ e => e) + 1 := by
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]

theorem mvpoly_poly_tot_deg_exists_lem_48 : MvpolyPolyDerivStruct8 := by
  intro κ K τ _ _ _ _ x hx
  classical
  have hex : ∃ n, ∃ P : MvPolynomial τ κ, P ≠ 0 ∧ aeval x P = 0 ∧ P.totalDegree = n := by
    rw [algebraicIndependent_iff] at hx
    push Not at hx
    obtain ⟨P, hPx, hP0⟩ := hx
    exact ⟨_, P, hP0, hPx, rfl⟩
  obtain ⟨P, hP0, hPx, h_eq_hyp_4996⟩ := Nat.find_spec hex
  have artin_galois_exists_of_submodule_matrix_lem : ∀ Q : MvPolynomial τ κ, Q ≠ 0 → aeval x Q = 0 → P.totalDegree ≤ Q.totalDegree := by
    intro Q hQ hQx
    rw [h_eq_hyp_4996]
    exact Nat.find_min' hex ⟨Q, hQ, hQx, rfl⟩
  obtain ⟨s, hs, i, hi⟩ : ∃ s ∈ P.support, ∃ i, s i ≠ 0 := by
    by_contra h
    push Not at h
    have hC : P = C (P.coeff 0) := by
      ext m
      rw [coeff_C]
      by_cases hm : (0 : τ →₀ ℕ) = m
      · subst hm
        simp
      · simp only [hm, ↓reduceIte]
        by_contra coeff_ne_zero_of_val_lem
        exact hm (Finsupp.ext fun j => by rw [Finsupp.zero_apply, h m (mem_support_iff.mpr coeff_ne_zero_of_val_lem) j])
    have h0 : P.coeff 0 = 0 := by
      rw [hC, aeval_C] at hPx
      exact (map_eq_zero_iff _ (algebraMap κ K).injective).mp hPx
    exact hP0 (by rw [hC, h0, map_zero])
  refine ⟨P, hPx, i, fun hQx => ?_⟩
  have hbound : ∀ t ∈ (pderiv i P).support, (t.sum fun _ e => e) + 1 ≤ P.totalDegree := by
    intro t ht
    rw [mem_support_iff, deriv_coeff_eq_of_mvpoly_poly_lem_10] at ht
    have h := le_totalDegree (mem_support_iff.mpr (left_ne_zero_of_mul ht))
    rwa [artin_galois_eq_lem_1954] at h
  have hs' : s - Finsupp.single i 1 + Finsupp.single i 1 = s :=
    tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hi))
  have matrix_linear_exists_lem_1318 : s - Finsupp.single i 1 ∈ (pderiv i P).support := by
    rw [mem_support_iff, deriv_coeff_eq_of_mvpoly_poly_lem_10, hs']
    exact mul_ne_zero (mem_support_iff.mp hs) (Nat.cast_add_one_ne_zero _)
  have hpos := hbound _ matrix_linear_exists_lem_1318
  have hle : (pderiv i P).totalDegree ≤ P.totalDegree - 1 := by
    apply Finset.sup_le
    intro t ht
    have := hbound t ht
    omega
  have h_ne_zero_hyp_604 : pderiv i P ≠ 0 := fun h => by rw [h] at matrix_linear_exists_lem_1318; simp at matrix_linear_exists_lem_1318
  have := artin_galois_exists_of_submodule_matrix_lem _ h_ne_zero_hyp_604 hQx
  omega

end Arithmetic2.V.ArtinGaloisNs3096
