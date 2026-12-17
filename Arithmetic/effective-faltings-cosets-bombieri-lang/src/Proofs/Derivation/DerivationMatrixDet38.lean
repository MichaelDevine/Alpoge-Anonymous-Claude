module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation22

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294.AuxNs4535
open aux_sym_4157

namespace DerivationMatrixNs5

variable {P : Pair} {b : Fin (P.M + 1)} {q : PrimeSpectrum (P.aux_sym_7565 b)}

theorem aux_lem_13811 {y : P.K} (hy : y ∈ P.aux_sym_7565 b) : P.AuxNs2595 b q y :=
  ⟨1, (Ideal.ne_top_iff_one _).mp q.isPrime.ne_top, by simpa using hy⟩

theorem aux_lem_24641 {y z : P.K} (hy : P.AuxNs2595 b q y) (hz : P.AuxNs2595 b q z) :
    P.AuxNs2595 b q (y * z) := by
  obtain ⟨s, hs, hsy⟩ := hy
  obtain ⟨t, ht, h_step_16013⟩ := hz
  refine ⟨s * t, q.isPrime.mul_notMem hs ht, ?_⟩
  have e : ((s * t : P.aux_sym_7565 b) : P.K) * (y * z) = (s * y) * (t * z) := by push_cast; ring
  rw [e]
  exact mul_mem hsy h_step_16013

theorem prod_lem_34 {ι : Type*} (s : Finset ι) (f : ι → P.K) (hf : ∀ i ∈ s, P.AuxNs2595 b q (f i)) :
    P.AuxNs2595 b q (∏ i ∈ s, f i) :=
  Finset.prod_induction f _ (fun _ _ => aux_lem_24641) (aux_lem_13811 (one_mem _)) hf

theorem derivation_eq_lem_16 (x : P.aux_sym_7565 b) :
    ∃ w : P.aux_sym_7565 b, w ∉ q.asIdeal ∧ ∀ D : Derivation ℚ P.K P.K, D w = D x := by
  by_cases hx : x ∈ q.asIdeal
  · refine ⟨1 + x, fun h => ?_, fun D => by simp⟩
    have h1 : (1 : P.aux_sym_7565 b) ∈ q.asIdeal := by simpa using q.asIdeal.sub_mem h hx
    exact (Ideal.ne_top_iff_one _).mp q.isPrime.ne_top h1
  · exact ⟨x, hx, fun _ => rfl⟩

theorem aux_lem_2127 {w : P.aux_sym_7565 b} (hw : w ∉ q.asIdeal) : P.aevalDef_2 b q w := by
  have h0 : (w : P.K) ≠ 0 := fun h => hw (by rw [show w = 0 from Subtype.ext h]; exact q.asIdeal.zero_mem)
  refine ⟨h0, fun j => ⟨0, ?_, ⟨w, hw, ?_⟩⟩⟩
  · simpa using aux_lem_13811 (q := q) w.2
  · rw [pow_zero, one_mul, mul_inv_cancel₀ h0]
    exact one_mem _

end DerivationMatrixNs5

open DerivationMatrixNs5 in
theorem matrix_det_of_derivation_lem_9 (P : Pair) (h : Fin P.n → Derivation ℚ P.K P.K → P.K)
    (hloc : ∀ b (q : PrimeSpectrum (P.aux_sym_7565 b)) i, ∃ (t : ℕ) (R s : Fin t → P.K),
      (∀ a, P.AuxNs2595 b q (R a)) ∧ (∀ a, s a ∈ P.aux_sym_7565 b) ∧ ∀ D, h i D = ∑ a, R a * D (s a)) :
    P.prodDef_20 1 0 (Matrix.of fun i j => h i (P.aux_sym_1508 j)).det := by
  intro b q
  choose t R s hR hs hD using hloc b q
  choose w hw h_step_37703 using fun i a => derivation_eq_lem_16 (q := q) (⟨s i a, hs i a⟩ : P.aux_sym_7565 b)
  have h0 : ∀ i a, (w i a : P.K) ≠ 0 := fun i a h =>
    hw i a (by rw [show w i a = 0 from Subtype.ext h]; exact q.asIdeal.zero_mem)
  let c : (i : Fin P.n) → Fin (t i) → P.K := fun i a => R i a * w i a
  let l : (i : Fin P.n) → Fin (t i) → Fin P.n → P.K := fun i a j => P.aux_sym_1508 j (w i a) / w i a
  have aux_sym_10077 : (fun i j => h i (P.aux_sym_1508 j)) = fun i => ∑ a, c i a • l i a := by
    funext i j
    rw [hD, Finset.sum_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul, c, l]
    rw [← h_step_37703 i a, mul_assoc, mul_div_cancel₀ _ (h0 i a)]
  have aux_sym_6395 : (Matrix.of fun i j => h i (P.aux_sym_1508 j)).det =
      ∑ τ : (i : Fin P.n) → Fin (t i), (∏ i, c i (τ i)) * P.aux_sym_10671 fun i => (w i (τ i) : P.K) := by
    change (Matrix.detRowAlternating (n := Fin P.n) (R := P.K)).toMultilinearMap (fun i j => h i (P.aux_sym_1508 j)) = _
    rw [aux_sym_10077, MultilinearMap.map_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [MultilinearMap.map_smul_univ, smul_eq_mul]
    rfl
  let e := Fintype.equivFin ((i : Fin P.n) → Fin (t i))
  refine ⟨_, fun a => ∏ i, c i (e.symm a i), fun a _ i => (w i (e.symm a i) : P.K), fun a => ?_,
    fun a _ i => aux_lem_2127 (hw _ _), ?_⟩
  · exact prod_lem_34 _ _ fun i _ => aux_lem_24641 (hR i _) (aux_lem_13811 (w i _).2)
  · rw [pow_zero, div_one, aux_sym_6395, ← e.symm.sum_comp]
    simp

end AuxNs3019.AuxNs3294.AuxNs4535
