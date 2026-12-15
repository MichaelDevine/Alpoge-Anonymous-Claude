module
public import Proofs.AbelianHeights.AbcStatementMvpolyPolyAbs

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.MatrixLinearNs1810
open AbcStatement

namespace MatrixLinearNs2026

variable {P : Pair} {b : Fin (P.M + 1)} {q : PrimeSpectrum (P.artin_galois_eq_lem_7100 b)}

theorem abelian_heights_prop_of_prime_lem_14 {y : P.K} (hy : y ∈ P.artin_galois_eq_lem_7100 b) : P.ArtinGaloisRegularNs b q y :=
  ⟨1, (Ideal.ne_top_iff_one _).mp q.isPrime.ne_top, by simpa using hy⟩

theorem matrix_linear_prop_lem_1866 {y z : P.K} (hy : P.ArtinGaloisRegularNs b q y) (hz : P.ArtinGaloisRegularNs b q z) :
    P.ArtinGaloisRegularNs b q (y * z) := by
  obtain ⟨s, hs, hsy⟩ := hy
  obtain ⟨t, ht, h_step_hyp_18114⟩ := hz
  refine ⟨s * t, q.isPrime.mul_notMem hs ht, ?_⟩
  have e : ((s * t : P.artin_galois_eq_lem_7100 b) : P.K) * (y * z) = (s * y) * (t * z) := by push_cast; ring
  rw [e]
  exact mul_mem hsy h_step_hyp_18114

theorem prod_mem_lem_108 {ι : Type*} (s : Finset ι) (f : ι → P.K) (hf : ∀ i ∈ s, P.ArtinGaloisRegularNs b q (f i)) :
    P.ArtinGaloisRegularNs b q (∏ i ∈ s, f i) :=
  Finset.prod_induction f _ (fun _ _ => matrix_linear_prop_lem_1866) (abelian_heights_prop_of_prime_lem_14 (one_mem _)) hf

theorem matrix_linear_eq_of_ideal_lem_32 (x : P.artin_galois_eq_lem_7100 b) :
    ∃ w : P.artin_galois_eq_lem_7100 b, w ∉ q.asIdeal ∧ ∀ D : Derivation ℚ P.K P.K, D w = D x := by
  by_cases hx : x ∈ q.asIdeal
  · refine ⟨1 + x, fun h => ?_, fun D => by simp⟩
    have h1 : (1 : P.artin_galois_eq_lem_7100 b) ∈ q.asIdeal := by simpa using q.asIdeal.sub_mem h hx
    exact (Ideal.ne_top_iff_one _).mp q.isPrime.ne_top h1
  · exact ⟨x, hx, fun _ => rfl⟩

theorem matrix_linear_ne_zero_of_ideal_lem {w : P.artin_galois_eq_lem_7100 b} (hw : w ∉ q.asIdeal) : P.IsPrimeExistsPred4 b q w := by
  have h0 : (w : P.K) ≠ 0 := fun h => hw (by rw [show w = 0 from Subtype.ext h]; exact q.asIdeal.zero_mem)
  refine ⟨h0, fun j => ⟨0, ?_, ⟨w, hw, ?_⟩⟩⟩
  · simpa using abelian_heights_prop_of_prime_lem_14 (q := q) w.2
  · rw [pow_zero, one_mul, mul_inv_cancel₀ h0]
    exact one_mem _

end MatrixLinearNs2026

open MatrixLinearNs2026 in
theorem matrix_det_eq_of_prime_sum_lem (P : Pair) (h : Fin P.n → Derivation ℚ P.K P.K → P.K)
    (hloc : ∀ b (q : PrimeSpectrum (P.artin_galois_eq_lem_7100 b)) i, ∃ (t : ℕ) (R s : Fin t → P.K),
      (∀ a, P.ArtinGaloisRegularNs b q (R a)) ∧ (∀ a, s a ∈ P.artin_galois_eq_lem_7100 b) ∧ ∀ D, h i D = ∑ a, R a * D (s a)) :
    P.IsSumProdExistsPred2 1 0 (Matrix.of fun i j => h i (P.deriv_sum_eq_of_coeff_lem j)).det := by
  intro b q
  choose t R s hR hs hD using hloc b q
  choose w hw h_mem_hyp_2902 using fun i a => matrix_linear_eq_of_ideal_lem_32 (q := q) (⟨s i a, hs i a⟩ : P.artin_galois_eq_lem_7100 b)
  have h0 : ∀ i a, (w i a : P.K) ≠ 0 := fun i a h =>
    hw i a (by rw [show w i a = 0 from Subtype.ext h]; exact q.asIdeal.zero_mem)
  let c : (i : Fin P.n) → Fin (t i) → P.K := fun i a => R i a * w i a
  let l : (i : Fin P.n) → Fin (t i) → Fin P.n → P.K := fun i a j => P.deriv_sum_eq_of_coeff_lem j (w i a) / w i a
  have artin_galois_le_lem_3434 : (fun i j => h i (P.deriv_sum_eq_of_coeff_lem j)) = fun i => ∑ a, c i a • l i a := by
    funext i j
    rw [hD, Finset.sum_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul, c, l]
    rw [← h_mem_hyp_2902 i a, mul_assoc, mul_div_cancel₀ _ (h0 i a)]
  have diff_det_eq_of_matrix_lem_6 : (Matrix.of fun i j => h i (P.deriv_sum_eq_of_coeff_lem j)).det =
      ∑ τ : (i : Fin P.n) → Fin (t i), (∏ i, c i (τ i)) * P.matrixDetDef_90 fun i => (w i (τ i) : P.K) := by
    change (Matrix.detRowAlternating (n := Fin P.n) (R := P.K)).toMultilinearMap (fun i j => h i (P.deriv_sum_eq_of_coeff_lem j)) = _
    rw [artin_galois_le_lem_3434, MultilinearMap.map_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [MultilinearMap.map_smul_univ, smul_eq_mul]
    rfl
  let e := Fintype.equivFin ((i : Fin P.n) → Fin (t i))
  refine ⟨_, fun a => ∏ i, c i (e.symm a i), fun a _ i => (w i (e.symm a i) : P.K), fun a => ?_,
    fun a _ i => matrix_linear_ne_zero_of_ideal_lem (hw _ _), ?_⟩
  · exact prod_mem_lem_108 _ _ fun i _ => matrix_linear_prop_lem_1866 (hR i _) (abelian_heights_prop_of_prime_lem_14 (w i _).2)
  · rw [pow_zero, div_one, diff_det_eq_of_matrix_lem_6, ← e.symm.sum_comp]
    simp

end Corollaries.LogCotangent.MatrixLinearNs1810
