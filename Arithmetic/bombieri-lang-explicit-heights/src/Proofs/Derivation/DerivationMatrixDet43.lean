module
public import Proofs.NumberField.NumberFieldDerivationKaehler

@[expose] public section

namespace aux_sym_5167.V.aux_sym_956

open aux_sym_4157

variable {P : Pair} {b : Fin (P.M + 1)} {q : PrimeSpectrum (P.aux_sym_7565 b)}

private lemma aux_lem_14177 : P.AuxNs2595 b q 1 :=
  ⟨1, (Ideal.ne_top_iff_one _).1 q.isPrime.ne_top, by simp⟩

private lemma aux_lem_24641 {y y' : P.K} (h : P.AuxNs2595 b q y) (h' : P.AuxNs2595 b q y') :
    P.AuxNs2595 b q (y * y') := by
  obtain ⟨s, hs, hsy⟩ := h
  obtain ⟨s', hs', h_step_29111⟩ := h'
  refine ⟨s * s', fun hm => (q.isPrime.mem_or_mem hm).elim hs hs', ?_⟩
  have hmem := (P.aux_sym_7565 b).mul_mem hsy h_step_29111
  convert hmem using 1
  push_cast
  ring

private lemma prod_lem_34 {ι : Type} [Fintype ι] {y : ι → P.K}
    (h : ∀ i, P.AuxNs2595 b q (y i)) : P.AuxNs2595 b q (∏ i, y i) :=
  Finset.prod_induction _ _ (fun _ _ => aux_lem_24641) aux_lem_14177 fun i _ => h i

private lemma aux_eq_lem_6510 {z : P.K} (hz : P.AuxNs2595 b q z) :
    ∃ u, P.aevalDef_2 b q u ∧ P.AuxNs2595 b q u ∧ ∀ j, P.aux_sym_1508 j z = P.aux_sym_1508 j u := by
  obtain ⟨s, hs, aux_sym_2965⟩ := hz
  set a : P.aux_sym_7565 b := ⟨s * z, aux_sym_2965⟩ with h_step_6211
  have ha : (a : P.K) = s * z := rfl
  by_cases haq : a ∈ q.asIdeal
  · have aux_sym_10975 : a + s ∉ q.asIdeal := fun h => hs (by simpa using q.asIdeal.sub_mem h haq)
    have aux_sym_10045 : (s : P.K) * (z + 1) = ((a + s : P.aux_sym_7565 b) : P.K) := by
      rw [Subalgebra.coe_add, ha]
      ring
    have aux_sym_8036 : z + 1 ≠ 0 := by
      intro h0
      have h1 : (a + s : P.aux_sym_7565 b) = 0 := Subtype.ext (by rw [← aux_sym_10045, h0, mul_zero]; rfl)
      exact aux_sym_10975 (h1 ▸ q.asIdeal.zero_mem)
    have hreg : P.AuxNs2595 b q (z + 1) := ⟨s, hs, aux_sym_10045 ▸ (a + s).2⟩
    have hinv : P.AuxNs2595 b q (z + 1)⁻¹ := by
      refine ⟨a + s, aux_sym_10975, ?_⟩
      rw [← aux_sym_10045, mul_inv_cancel_right₀ aux_sym_8036]
      exact s.2
    refine ⟨z + 1, ⟨aux_sym_8036, fun _ => ⟨0, ?_, ?_⟩⟩, hreg, fun j => ?_⟩
    · rwa [pow_zero, one_mul]
    · rwa [pow_zero, one_mul]
    · rw [map_add, Derivation.map_one_eq_zero, add_zero]
  · have aux_sym_8036 : z ≠ 0 := by
      rintro rfl
      exact haq (by
        have h0 : a = 0 := Subtype.ext (by rw [ha, mul_zero]; rfl)
        exact h0 ▸ q.asIdeal.zero_mem)
    have hinv : P.AuxNs2595 b q z⁻¹ := by
      refine ⟨a, haq, ?_⟩
      rw [ha, mul_inv_cancel_right₀ aux_sym_8036]
      exact s.2
    refine ⟨z, ⟨aux_sym_8036, fun _ => ⟨0, ?_, ?_⟩⟩, ⟨s, hs, aux_sym_2965⟩, fun _ => rfl⟩
    · rw [pow_zero, one_mul]
      exact ⟨s, hs, aux_sym_2965⟩
    · rwa [pow_zero, one_mul]

private lemma matrix_det_eq_lem_75 (u : Fin P.n → P.K) (hu : ∀ i, u i ≠ 0) :
    (Matrix.of fun i j => P.aux_sym_1508 j (u i)).det = (∏ i, u i) * P.aux_sym_10671 u := by
  rw [Pair.aux_sym_10671, ← Matrix.det_diagonal, ← Matrix.det_mul]
  congr 1
  ext i j
  simp [Matrix.diagonal_mul, mul_div_cancel₀ _ (hu i)]

theorem aux_lem_28101 : matrixDetSumDef_7 := by
  intro P m f hf b q
  obtain ⟨t, c, z, hc, hz, hfz⟩ := hf b q
  choose u hu hreg aux_sym_2511 using fun a e i => aux_eq_lem_6510 (hz a e i)
  refine ⟨t, fun a => c a * ∏ e, ∏ i, u a e i, u,
    fun a => aux_lem_24641 (hc a) (prod_lem_34 fun e => prod_lem_34 fun i => hreg a e i),
    hu, ?_⟩
  rw [pow_zero, div_one, hfz]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp_rw [aux_sym_2511]
  rw [mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  exact Finset.prod_congr rfl fun e _ =>
    matrix_det_eq_lem_75 (u a e) fun i => (hu a e i).1

end aux_sym_5167.V.aux_sym_956
