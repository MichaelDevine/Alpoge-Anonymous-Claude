module
public import Proofs.SchemesCurves.SchemeSettingBombieriLang

@[expose] public section

namespace Arithmetic2.V.SchemeSetting

open AbcStatement

variable {P : Pair} {b : Fin (P.M + 1)} {q : PrimeSpectrum (P.artin_galois_eq_lem_7100 b)}

private lemma ideal_prime_eq_lem_26 : P.ArtinGaloisRegularNs b q 1 :=
  ⟨1, (Ideal.ne_top_iff_one _).1 q.isPrime.ne_top, by simp⟩

private lemma matrix_linear_prop_lem_1866 {y y' : P.K} (h : P.ArtinGaloisRegularNs b q y) (h' : P.ArtinGaloisRegularNs b q y') :
    P.ArtinGaloisRegularNs b q (y * y') := by
  obtain ⟨s, hs, hsy⟩ := h
  obtain ⟨s', hs', h_val_eq_hyp_4⟩ := h'
  refine ⟨s * s', fun hm => (q.isPrime.mem_or_mem hm).elim hs hs', ?_⟩
  have hmem := (P.artin_galois_eq_lem_7100 b).mul_mem hsy h_val_eq_hyp_4
  convert hmem using 1
  push_cast
  ring

private lemma prod_mem_lem_108 {ι : Type} [Fintype ι] {y : ι → P.K}
    (h : ∀ i, P.ArtinGaloisRegularNs b q (y i)) : P.ArtinGaloisRegularNs b q (∏ i, y i) :=
  Finset.prod_induction _ _ (fun _ _ => matrix_linear_prop_lem_1866) ideal_prime_eq_lem_26 fun i _ => h i

private lemma matrix_linear_exists_lem_596 {z : P.K} (hz : P.ArtinGaloisRegularNs b q z) :
    ∃ u, P.IsPrimeExistsPred4 b q u ∧ P.ArtinGaloisRegularNs b q u ∧ ∀ j, P.deriv_sum_eq_of_coeff_lem j z = P.deriv_sum_eq_of_coeff_lem j u := by
  obtain ⟨s, hs, log_height_finrank_log_le_lem_8⟩ := hz
  set a : P.artin_galois_eq_lem_7100 b := ⟨s * z, log_height_finrank_log_le_lem_8⟩ with h_step_hyp_7092
  have ha : (a : P.K) = s * z := rfl
  by_cases haq : a ∈ q.asIdeal
  · have convex_measure_prop_lem_1812 : a + s ∉ q.asIdeal := fun h => hs (by simpa using q.asIdeal.sub_mem h haq)
    have artin_galois_eq_lem_9628 : (s : P.K) * (z + 1) = ((a + s : P.artin_galois_eq_lem_7100 b) : P.K) := by
      rw [Subalgebra.coe_add, ha]
      ring
    have coeff_ne_zero_of_val_lem : z + 1 ≠ 0 := by
      intro h0
      have h1 : (a + s : P.artin_galois_eq_lem_7100 b) = 0 := Subtype.ext (by rw [← artin_galois_eq_lem_9628, h0, mul_zero]; rfl)
      exact convex_measure_prop_lem_1812 (h1 ▸ q.asIdeal.zero_mem)
    have hreg : P.ArtinGaloisRegularNs b q (z + 1) := ⟨s, hs, artin_galois_eq_lem_9628 ▸ (a + s).2⟩
    have hinv : P.ArtinGaloisRegularNs b q (z + 1)⁻¹ := by
      refine ⟨a + s, convex_measure_prop_lem_1812, ?_⟩
      rw [← artin_galois_eq_lem_9628, mul_inv_cancel_right₀ coeff_ne_zero_of_val_lem]
      exact s.2
    refine ⟨z + 1, ⟨coeff_ne_zero_of_val_lem, fun _ => ⟨0, ?_, ?_⟩⟩, hreg, fun j => ?_⟩
    · rwa [pow_zero, one_mul]
    · rwa [pow_zero, one_mul]
    · rw [map_add, Derivation.map_one_eq_zero, add_zero]
  · have coeff_ne_zero_of_val_lem : z ≠ 0 := by
      rintro rfl
      exact haq (by
        have h0 : a = 0 := Subtype.ext (by rw [ha, mul_zero]; rfl)
        exact h0 ▸ q.asIdeal.zero_mem)
    have hinv : P.ArtinGaloisRegularNs b q z⁻¹ := by
      refine ⟨a, haq, ?_⟩
      rw [ha, mul_inv_cancel_right₀ coeff_ne_zero_of_val_lem]
      exact s.2
    refine ⟨z, ⟨coeff_ne_zero_of_val_lem, fun _ => ⟨0, ?_, ?_⟩⟩, ⟨s, hs, log_height_finrank_log_le_lem_8⟩, fun _ => rfl⟩
    · rw [pow_zero, one_mul]
      exact ⟨s, hs, log_height_finrank_log_le_lem_8⟩
    · rwa [pow_zero, one_mul]

private lemma matrix_det_prod_eq_lem_52 (u : Fin P.n → P.K) (hu : ∀ i, u i ≠ 0) :
    (Matrix.of fun i j => P.deriv_sum_eq_of_coeff_lem j (u i)).det = (∏ i, u i) * P.matrixDetDef_90 u := by
  rw [Pair.matrixDetDef_90, ← Matrix.det_diagonal, ← Matrix.det_mul]
  congr 1
  ext i j
  simp [Matrix.diagonal_mul, mul_div_cancel₀ _ (hu i)]

theorem matrix_linear_eq_lem_11838 : IsMatrixDetSumExistsPred8 := by
  intro P m f hf b q
  obtain ⟨t, c, z, hc, hz, hfz⟩ := hf b q
  choose u hu hreg diff_deriv_eq_lem_12 using fun a e i => matrix_linear_exists_lem_596 (hz a e i)
  refine ⟨t, fun a => c a * ∏ e, ∏ i, u a e i, u,
    fun a => matrix_linear_prop_lem_1866 (hc a) (prod_mem_lem_108 fun e => prod_mem_lem_108 fun i => hreg a e i),
    hu, ?_⟩
  rw [pow_zero, div_one, hfz]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp_rw [diff_deriv_eq_lem_12]
  rw [mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  exact Finset.prod_congr rfl fun e _ =>
    matrix_det_prod_eq_lem_52 (u a e) fun i => (hu a e i).1

end Arithmetic2.V.SchemeSetting
