import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceDefs9
import Proofs.NumberField.NumberFieldPlaceValuation19
import Proofs.NumberField.NumberFieldValuationFinrankIff5

section

noncomputable section
namespace aux_sym_4781.AuxNs2616.aux_sym_340.AuxNs5228
open NumberField IsDedekindDomain

variable {F : Type} [Field F] [NumberField F]

theorem eq_of_place_lem_56 (w : FinitePlace F) {m : ℕ} (h : ¬ AuxNs2209.auxDef_11422 w ∣ m) :
    w (m : F) = 1 := by
  have hnot : (m : 𝓞 F) ∉ w.maximalIdeal.asIdeal := by
    rw [AuxNs2209.iff_of_place_lem_15]
    exact h
  have h' := (FinitePlace.norm_eq_one_iff_notMem (K := F) (v := w.maximalIdeal) (m : 𝓞 F)).mpr hnot
  rw [FinitePlace.norm_embedding_eq] at h'
  simpa using h'

theorem of_prime_lem_103 (p : ℕ) [Fact p.Prime] (k : ℕ) : padicNorm p ((p : ℚ) ^ k) =
    ((p : ℚ)⁻¹) ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, padicNorm.mul, ih, padicNorm.padicNorm_p_of_prime, pow_succ]

theorem eq_of_place_lem_12 (w : FinitePlace F) {f : ℕ} (aux_sym_706 : 0 < f)
    (hf : Ideal.absNorm w.maximalIdeal.asIdeal = AuxNs2209.auxDef_11422 w ^ f) (m : ℕ) :
    w (m : F) = ((padicNorm (AuxNs2209.auxDef_11422 w) m : ℚ) :
        ℝ) ^ (w.maximalIdeal.asIdeal.ramificationIdx ℤ * f) := by
  have := w.maximalIdeal.isPrime
  have : Fact (AuxNs2209.auxDef_11422 w).Prime := ⟨AuxNs2209.aux_sym_2224 w⟩
  have he : 0 < w.maximalIdeal.asIdeal.ramificationIdx ℤ := Ideal.ramificationIdx_pos _ ℤ
  rcases eq_or_ne m 0 with rfl | hm
  · simp [(Nat.mul_pos he aux_sym_706).ne']
  obtain ⟨k, m', hm', rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm _ (AuxNs2209.aux_sym_2224
      w).ne_one
  rw [Nat.cast_mul, Nat.cast_pow, map_mul, map_pow, eq_of_place_lem_56 w hm',
    AuxNs2209.ideal_eq_of_place_lem, hf, Nat.cast_mul, padicNorm.mul, Nat.cast_pow (α := ℚ),
        of_prime_lem_103,
    (padicNorm.nat_eq_one_iff m').mpr hm']
  push_cast
  ring

theorem eq_of_place_ideal_lem_3 (w : FinitePlace F) {f : ℕ} (aux_sym_706 : 0 < f)
    (hf : Ideal.absNorm w.maximalIdeal.asIdeal = AuxNs2209.auxDef_11422 w ^ f) (z : ℤ) :
    w (z : F) = ((padicNorm (AuxNs2209.auxDef_11422 w) z : ℚ) :
        ℝ) ^ (w.maximalIdeal.asIdeal.ramificationIdx ℤ * f) := by
  have : Fact (AuxNs2209.auxDef_11422 w).Prime := ⟨AuxNs2209.aux_sym_2224 w⟩
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg z
  · simpa using eq_of_place_lem_12 w aux_sym_706 hf m
  · simpa [padicNorm.neg] using eq_of_place_lem_12 w aux_sym_706 hf m

theorem eq_of_place_ideal_lem_5 (w : FinitePlace F) {f : ℕ} (aux_sym_706 : 0 < f)
    (hf : Ideal.absNorm w.maximalIdeal.asIdeal = AuxNs2209.auxDef_11422 w ^ f) (x : ℚ) :
    w (x : F) = ((padicNorm (AuxNs2209.auxDef_11422 w) x : ℚ) :
        ℝ) ^ (w.maximalIdeal.asIdeal.ramificationIdx ℤ * f) := by
  have : Fact (AuxNs2209.auxDef_11422 w).Prime := ⟨AuxNs2209.aux_sym_2224 w⟩
  conv_rhs => rw [← Rat.num_div_den x, padicNorm.div]
  rw [Rat.cast_def, map_div₀, eq_of_place_ideal_lem_3 w aux_sym_706 hf, eq_of_place_lem_12 w aux_sym_706 hf, Rat.cast_div, div_pow]

theorem ideal_le_of_place_lem_5 (w : FinitePlace F) {x : F} (h : w x < 1) :
    w x ≤ (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹ := by
  obtain ⟨h2, aux_sym_1515⟩ := AuxNs2209.ideal_ne_zero_of_number_field_place_lem F w
  have hN : (1 : ℝ) ≤ Ideal.absNorm w.maximalIdeal.asIdeal := by exact_mod_cast (by omega : 1 ≤ _)
  rcases eq_or_ne x 0 with rfl | hx
  · rw [map_zero]
    positivity
  obtain ⟨k, hk⟩ := aux_sym_1515 x hx
  rw [hk] at h ⊢
  have hlt : -k < 0 := by
    by_contra hc
    exact (not_le.mpr h) (one_le_zpow₀ hN (not_lt.mp hc))
  rw [← zpow_neg_one]
  exact zpow_le_zpow_right₀ hN (by omega)

end aux_sym_4781.AuxNs2616.aux_sym_340.AuxNs5228

namespace aux_sym_4781.AuxNs2616.aux_sym_340
open NumberField IsDedekindDomain AuxNs2616.aux_sym_340.AuxNs5228

theorem aux_decl_551 : AuxNs5228 := by
  intro F _ _
  classical
  have hex : ∀ w : FinitePlace F, ∃ f, 0 < f ∧ Ideal.absNorm w.maximalIdeal.asIdeal =
      AuxNs2209.auxDef_11422 w ^ f := by
    intro w
    have := w.maximalIdeal.isMaximal
    obtain ⟨p, f, hf, hpP, hp, hN⟩ := Ideal.exists_prime_and_absNorm_eq_pow w.maximalIdeal.asIdeal
    have hpq : AuxNs2209.auxDef_11422 w = p :=
      (Nat.prime_dvd_prime_iff_eq (AuxNs2209.aux_sym_2224 w) hp).mp
          ((AuxNs2209.iff_of_place_lem_15 w p).mp hpP)
    exact ⟨f, hf, hpq ▸ hN⟩
  choose f aux_sym_706 hf using hex
  set e : FinitePlace F → ℕ := fun w => w.maximalIdeal.asIdeal.ramificationIdx ℤ
  have he : ∀ w, 0 < e w := fun w => by
    have := w.maximalIdeal.isPrime
    exact Ideal.ramificationIdx_pos _ ℤ
  refine ⟨fun w => ⟨AuxNs2209.auxDef_11422 w, AuxNs2209.aux_sym_2224 w⟩, fun w => e w * f w, fun w =>
    ⟨Nat.mul_pos (he w) (aux_sym_706 w), eq_of_place_ideal_lem_5 w (aux_sym_706 w) (hf w), ?_, fun x hx =>
        ideal_le_of_place_lem_5 w hx⟩, fun S => ?_⟩
  · rw [hf w]
    exact Nat.pow_le_pow_right (AuxNs2209.aux_sym_2224 w).pos (Nat.le_mul_of_pos_left _ (he w))
  ·
    have hdvd : ∀ w : FinitePlace F, w.maximalIdeal.asIdeal ^ (e w - 1) ∣ differentIdeal ℤ
        (𝓞 F) := by
      intro w
      have hq := AuxNs2209.aux_sym_2224 w
      have : (Ideal.span {((AuxNs2209.auxDef_11422 w : ℕ) : ℤ)}).IsMaximal :=
        PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.mp hq).irreducible
      refine pow_sub_one_dvd_differentIdeal (p := Ideal.span {((AuxNs2209.auxDef_11422 w : ℕ) : ℤ)}) ℤ
        w.maximalIdeal.asIdeal _ (by simpa [Ideal.span_singleton_eq_bot] using hq.ne_zero) ?_
      rw [Ideal.map_span, Set.image_singleton, map_natCast]
      have h := pow_multiplicity_dvd w.maximalIdeal.asIdeal
          (Ideal.span {((AuxNs2209.auxDef_11422 w : ℕ) : 𝓞 F)})
      rwa [AuxNs2209.ideal_of_place_lem_3] at h
    have hsum := aux_sym_8528.ideal_log_le_of_finset_lem_9 S (fun w => w.maximalIdeal) (fun w => e w - 1)
      (Finset.prod_dvd_of_coprime (fun a _ b _ hab => aux_sym_8528.aux_lem_543
        (fun h => hab (FinitePlace.maximalIdeal_injective h)) _ _) fun w _ => hdvd w)
    refine le_of_eq_of_le (Finset.sum_congr rfl fun w _ => ?_) hsum
    have he1 : 1 ≤ e w := he w
    rw [hf w]
    push_cast [Nat.cast_sub he1]
    rw [Real.log_pow]
    ring

end aux_sym_4781.AuxNs2616.aux_sym_340
