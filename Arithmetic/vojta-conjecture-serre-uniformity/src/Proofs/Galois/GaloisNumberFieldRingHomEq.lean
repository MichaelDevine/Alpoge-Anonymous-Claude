module
public import Proofs.Galois.GaloisNumberFieldMatrix
public import Proofs.NumberField.NumberFieldValuationIdealEq3
public import Proofs.Prime.PrimeLogNeZero

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_10678.AuxNs6472
open aux_sym_5167.aux_sym_10678.Core NumberField IsDedekindDomain

variable {L : Type} [Field L] [NumberField L]

theorem sum_prod_eq_of_finset_lem_17 {w : aux_sym_7730 L} {q : ℕ} (hw : Over w q) {ι : Type} (s : Finset ι) (f : ι → L)
    (hf : ∀ i ∈ s, f i ≠ 0) : aux_sym_7136 w q (∏ i ∈ s, f i) = ∑ i ∈ s, aux_sym_7136 w q (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h := (AuxNs5246.aux_lem_15077 L w q hw).1 1 one_ne_zero
    simpa using h
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      (AuxNs5246.aux_lem_15077 L w q hw).2.1 _ _ (hf a (Finset.mem_insert_self a s))
        (Finset.prod_ne_zero_iff.2 fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

variable [IsGalois ℚ L]

theorem alg_hom_norm_eq_lem_4 {w : aux_sym_7730 L} {q : ℕ} (hw : Over w q) {y : L} (hy : y ≠ 0) :
    ∑ g : L ≃ₐ[ℚ] L, aux_sym_7136 w q (g y) = padicValRat q (Algebra.norm ℚ y) := by
  have hN : Algebra.norm ℚ y ≠ 0 := (Algebra.norm_ne_zero_iff).2 hy
  rw [← sum_prod_eq_of_finset_lem_17 hw _ _ fun g _ => (map_ne_zero g).2 hy, ← Algebra.norm_eq_prod_automorphisms,
    ← (AuxNs5246.aux_lem_15077 L w q hw).1 _ hN]
  simp

theorem alg_hom_norm_eq_of_ring_hom_lem_4 (τ : L →+* ℂ) {y : L} (hy : y ≠ 0) :
    ∑ g : L ≃ₐ[ℚ] L, Real.log ‖τ (g y)‖ = Real.log |((Algebra.norm ℚ y : ℚ) : ℝ)| := by
  rw [← Real.log_prod fun g _ => norm_ne_zero_iff.2 ((map_ne_zero τ).2 ((map_ne_zero g).2 hy)),
    ← norm_prod, ← map_prod, ← Algebra.norm_eq_prod_automorphisms]
  simp

theorem aux_lem_14578 : galoisNumberFieldRingHomDef_8 := by
  intro L _ _ _ w τ y hw hy
  have hN : Algebra.norm ℚ y ≠ 0 := (Algebra.norm_ne_zero_iff).2 hy
  have hfin : ∀ q : Nat.Primes,
      (∑ᶠ g : L ≃ₐ[ℚ] L, id (aux_sym_7136 (w q) q (g y)) * Real.log q) =
        (padicValRat q (Algebra.norm ℚ y) : ℝ) * Real.log (q : ℕ) := by
    intro q
    rw [finsum_eq_sum_of_fintype, ← Finset.sum_mul]
    simp only [id]
    rw [alg_hom_norm_eq_lem_4 (hw q) hy]
  have hinf : (∑ᶠ g : L ≃ₐ[ℚ] L, id (-Real.log ‖τ (g y)‖)) =
      -Real.log |((Algebra.norm ℚ y : ℚ) : ℝ)| := by
    rw [finsum_eq_sum_of_fintype]
    simp only [id]
    rw [Finset.sum_neg_distrib, alg_hom_norm_eq_of_ring_hom_lem_4 τ hy]
  have hsum := (AuxNs2143.PrimeLogNs.log_lem_27 hN).tsum_eq
  rw [tsum_eq_finsum (AuxNs2143.PrimeLogNs.aux_ne_zero_lem_1024 hN |>.subset
    fun q hq h => hq (by simp [h]))] at hsum
  unfold numberFieldRingHomAlgHomDef_2
  rw [finsum_congr hfin, hinf, hsum, add_neg_cancel, zero_div]

end aux_sym_5167.aux_sym_10678.AuxNs6472
