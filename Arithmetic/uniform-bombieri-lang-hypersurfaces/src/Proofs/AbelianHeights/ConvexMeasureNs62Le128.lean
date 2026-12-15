module
public import Proofs.ArtinGalois.ConvexMeasureNs62FinrankPrimeStruct12
public import Proofs.WittSubspace.CorollariesAbelianHeightsEq
public import Proofs.WittSubspace.WittSubspaceNs102Iff328

@[expose] public section

namespace Corollaries.ConvexMeasureNs62

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

variable {L : Type} [Field L] [NumberField L]

private theorem val_le_lem_128 (w : HeightOneSpectrum (𝓞 L)) (n : ℕ) :
    w.valuation L (n : L) ≤ 1 := by
  rw [← map_natCast (algebraMap (𝓞 L) L) n, HeightOneSpectrum.valuation_of_algebraMap]
  exact w.intValuation_le_one _

private theorem ideal_mem_of_val_lem {w : HeightOneSpectrum (𝓞 L)} {n : ℕ}
    (hw : w.valuation L (n : L) < 1) : (n : 𝓞 L) ∈ w.asIdeal := by
  rw [← map_natCast (algebraMap (𝓞 L) L) n, HeightOneSpectrum.valuation_of_algebraMap] at hw
  exact (w.intValuation_lt_one_iff_mem _).1 hw

theorem abelian_heights_eq_zero_of_prime_spectrum_prime_lem_6 {w : HeightOneSpectrum (𝓞 L)} {l n : ℕ} (hl : l.Prime)
    (hw : w.valuation L (l : L) < 1) (hn : ¬ l ∣ n) : valPrimeSpectrumDef_6 w (n : L) = 0 := by
  have h_log_height_eq_hyp_10 := ideal_mem_of_val_lem hw
  have h_step_hyp_41738 : (n : 𝓞 L) ∉ w.asIdeal := by
    intro h_step_hyp_41738
    obtain ⟨a, b, hab⟩ : IsCoprime (l : ℤ) (n : ℤ) :=
      Nat.isCoprime_iff_coprime.2 ((Nat.Prime.coprime_iff_not_dvd hl).2 hn)
    have h1 : (a : 𝓞 L) * (l : 𝓞 L) + (b : 𝓞 L) * (n : 𝓞 L) = 1 := by
      exact_mod_cast congrArg (Int.cast : ℤ → 𝓞 L) hab
    apply w.isPrime.ne_top
    rw [Ideal.eq_top_iff_one, ← h1]
    exact add_mem (Ideal.mul_mem_left _ _ h_log_height_eq_hyp_10) (Ideal.mul_mem_left _ _ h_step_hyp_41738)
  exact WittSubspaceNs102.abelian_heights_eq_zero_of_prime_spectrum_ideal_lem w h_step_hyp_41738 (dvd_pow_self n one_ne_zero)

theorem abelian_heights_lt_of_prime_spectrum_val_lem_10 {w : HeightOneSpectrum (𝓞 L)} {l : ℕ} (hl : l ≠ 0)
    (hw : w.valuation L (l : L) < 1) :
    0 < valPrimeSpectrumDef_6 w (l : L) := by
  have h := WittSubspaceNs102.abelian_heights_le_of_prime_spectrum_val_lem_2 w hl (ideal_mem_of_val_lem hw)
  exact lt_of_lt_of_le one_pos h

private theorem abelian_heights_eq_of_prime_spectrum_prime_lem_2 {w : HeightOneSpectrum (𝓞 L)} {l l' : ℕ} (hl : l.Prime)
    (hl' : l'.Prime) (h : w.valuation L (l : L) < 1) (h' : w.valuation L (l' : L) < 1) :
    l = l' := by
  by_contra coeff_ne_zero_of_val_lem
  have h0 := abelian_heights_eq_zero_of_prime_spectrum_prime_lem_6 hl h
    (fun hd => coeff_ne_zero_of_val_lem ((Nat.prime_dvd_prime_iff_eq hl hl').1 hd))
  have hpos := abelian_heights_lt_of_prime_spectrum_val_lem_10 hl'.ne_zero h'
  omega

private theorem prime_spectrum_ideal_norm_ideal_eq_lem_2 {l : ℕ} (hl : l ≠ 0) :
    ∑ᶠ w : HeightOneSpectrum (𝓞 L), (valPrimeSpectrumDef_6 w (l : L) : ℝ) * log (Ideal.absNorm w.asIdeal) =
      finrank ℚ L * log l := by
  rw [(prime_spectrum_fin_place_norm_ne_lem L (l : L)).2.1 (Nat.cast_ne_zero.2 hl)]
  simp only [map_natCast, Complex.norm_natCast, Finset.sum_const, Finset.card_univ,
    NumberField.Embeddings.card, nsmul_eq_mul]

theorem fin_place_eq_lem_22 (P : Finset ℕ) (hP : ∀ l ∈ P, l.Prime) :
    ∃ (T : Finset (HeightOneSpectrum (𝓞 L))) (r : HeightOneSpectrum (𝓞 L) → ℕ),
      (∀ w ∈ T, r w ∈ P ∧ w.valuation L (r w : L) < 1) ∧
      ∑ w ∈ T, (valPrimeSpectrumDef_6 w (r w : L) : ℝ) * log (Ideal.absNorm w.asIdeal) =
        finrank ℚ L * ∑ l ∈ P, log l := by
  have hfin : ∀ l : ℕ, (Function.support fun w : HeightOneSpectrum (𝓞 L) =>
      valPrimeSpectrumDef_6 w (l : L)).Finite := fun l => (prime_spectrum_fin_place_norm_ne_lem L (l : L)).1
  set S : ℕ → Finset (HeightOneSpectrum (𝓞 L)) := fun l => (hfin l).toFinset with h_step_hyp_43226
  have hS : ∀ l ∈ P, ∀ w, w ∈ S l ↔ w.valuation L (l : L) < 1 := by
    intro l hl w
    have hx : (l : L) ≠ 0 := Nat.cast_ne_zero.2 (hP l hl).ne_zero
    simp only [h_step_hyp_43226, Set.Finite.mem_toFinset, Function.mem_support]
    rw [show valPrimeSpectrumDef_6 w (l : L) = WittSubspaceNs102.valPrimeSpectrumDef_6 w (l : L) from rfl,
      WittSubspaceNs102.val_iff_lem_332 w hx]
    exact ⟨fun h => lt_of_le_of_ne (val_le_lem_128 w l) h, ne_of_lt⟩
  set r : HeightOneSpectrum (𝓞 L) → ℕ :=
    fun w => if h : ∃ l ∈ P, w ∈ S l then h.choose else 0 with h_step_hyp_22344
  have hr : ∀ l ∈ P, ∀ w ∈ S l, r w = l := by
    intro l hl w hw
    have h : ∃ l ∈ P, w ∈ S l := ⟨l, hl, hw⟩
    simp only [h_step_hyp_22344, h, ↓reduceDIte]
    obtain ⟨h_step_hyp_54798, h_mem_hyp_1054⟩ := h.choose_spec
    exact abelian_heights_eq_of_prime_spectrum_prime_lem_2 (hP _ h_step_hyp_54798) (hP l hl) ((hS _ h_step_hyp_54798 w).1 h_mem_hyp_1054) ((hS l hl w).1 hw)
  have hdisj : (P : Set ℕ).PairwiseDisjoint S := by
    intro l hl l' hl' coeff_ne_zero_of_val_lem
    rw [Function.onFun, Finset.disjoint_left]
    intro w h1 h2
    exact coeff_ne_zero_of_val_lem ((hr l hl w h1).symm.trans (hr l' hl' w h2))
  refine ⟨P.biUnion S, r, ?_, ?_⟩
  · intro w hw
    obtain ⟨l, hl, hwl⟩ := Finset.mem_biUnion.1 hw
    rw [hr l hl w hwl]
    exact ⟨hl, (hS l hl w).1 hwl⟩
  · rw [Finset.sum_biUnion hdisj, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [Finset.sum_congr rfl fun w hw => by rw [hr l hl w hw],
      ← prime_spectrum_ideal_norm_ideal_eq_lem_2 (L := L) (hP l hl).ne_zero]
    refine (finsum_eq_sum_of_support_subset _ ?_).symm
    intro w hw
    rw [Function.mem_support] at hw
    simp only [Finset.mem_coe, h_step_hyp_43226, Set.Finite.mem_toFinset, Function.mem_support]
    intro h0
    exact hw (by rw [h0]; simp)

theorem finrank_card_le_lem_30 (F : Type) [Field F] [NumberField F] : Finite (F →+* L) :=
  inferInstance

theorem finrank_card_le_lem_4 (F : Type) [Field F] [NumberField F] : Nat.card (F →+* L) ≤ finrank ℚ F := by
  rw [Nat.card_congr (RingHom.equivRatAlgHom F L)]
  have h := cardinalMk_algHom ℚ F L
  rw [Module.finrank_linearMap_self, ← Nat.cast_card] at h
  exact_mod_cast h

end Corollaries.ConvexMeasureNs62
