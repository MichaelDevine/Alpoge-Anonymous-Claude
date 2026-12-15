import Proofs.WittSubspace.TensorLiouvilleTellNsTowerConstants
import Proofs.WittSubspace.WittSubspaceNs360FinPlaceIdeal
import Proofs.AbelianHeights.WittSubspaceNs940LemmasIff272

section

noncomputable section
namespace ExplicitBounds.WittSubspaceNs430.TensorLiouvilleTellNs.WittSubspaceNs912
open NumberField IsDedekindDomain

variable {F : Type} [Field F] [NumberField F]

theorem ideal_eq_of_fin_place_lem_2 (w : FinitePlace F) {m : ℕ} (h : ¬ WittSubspaceNs360.IsFinPlaceIdealFinPlaceIffPred w ∣ m) :
    w (m : F) = 1 := by
  have hnot : (m : 𝓞 F) ∉ w.maximalIdeal.asIdeal := by
    rw [WittSubspaceNs360.ideal_iff_of_fin_place_lem_4]
    exact h
  have h' := (FinitePlace.norm_eq_one_iff_notMem (K := F) (v := w.maximalIdeal) (m : 𝓞 F)).mpr hnot
  rw [FinitePlace.norm_embedding_eq] at h'
  simpa using h'

theorem padic_norm_card_le_of_prime_lem (p : ℕ) [Fact p.Prime] (k : ℕ) : padicNorm p ((p : ℚ) ^ k) =
    ((p : ℚ)⁻¹) ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, padicNorm.mul, ih, padicNorm.padicNorm_p_of_prime, pow_succ]

theorem padic_norm_ideal_eq_of_fin_place_ideal_norm_lem (w : FinitePlace F) {f : ℕ} (core_arithmetic_eq_zero_lem_46 : 0 < f)
    (hf : Ideal.absNorm w.maximalIdeal.asIdeal = WittSubspaceNs360.IsFinPlaceIdealFinPlaceIffPred w ^ f) (m : ℕ) :
    w (m : F) = ((padicNorm (WittSubspaceNs360.IsFinPlaceIdealFinPlaceIffPred w) m : ℚ) :
        ℝ) ^ (w.maximalIdeal.asIdeal.ramificationIdx ℤ * f) := by
  have := w.maximalIdeal.isPrime
  have : Fact (WittSubspaceNs360.IsFinPlaceIdealFinPlaceIffPred w).Prime := ⟨WittSubspaceNs360.prime_eq_of_fin_place_lem w⟩
  have he : 0 < w.maximalIdeal.asIdeal.ramificationIdx ℤ := Ideal.ramificationIdx_pos _ ℤ
  rcases eq_or_ne m 0 with rfl | hm
  · simp [(Nat.mul_pos he core_arithmetic_eq_zero_lem_46).ne']
  obtain ⟨k, m', hm', rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm _ (WittSubspaceNs360.prime_eq_of_fin_place_lem
      w).ne_one
  rw [Nat.cast_mul, Nat.cast_pow, map_mul, map_pow, ideal_eq_of_fin_place_lem_2 w hm',
    WittSubspaceNs360.ideal_norm_ideal_eq_of_fin_place_lem, hf, Nat.cast_mul, padicNorm.mul, Nat.cast_pow (α := ℚ),
        padic_norm_card_le_of_prime_lem,
    (padicNorm.nat_eq_one_iff m').mpr hm']
  push_cast
  ring

theorem padic_norm_ideal_eq_of_fin_place_ideal_norm_lem_2 (w : FinitePlace F) {f : ℕ} (core_arithmetic_eq_zero_lem_46 : 0 < f)
    (hf : Ideal.absNorm w.maximalIdeal.asIdeal = WittSubspaceNs360.IsFinPlaceIdealFinPlaceIffPred w ^ f) (z : ℤ) :
    w (z : F) = ((padicNorm (WittSubspaceNs360.IsFinPlaceIdealFinPlaceIffPred w) z : ℚ) :
        ℝ) ^ (w.maximalIdeal.asIdeal.ramificationIdx ℤ * f) := by
  have : Fact (WittSubspaceNs360.IsFinPlaceIdealFinPlaceIffPred w).Prime := ⟨WittSubspaceNs360.prime_eq_of_fin_place_lem w⟩
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg z
  · simpa using padic_norm_ideal_eq_of_fin_place_ideal_norm_lem w core_arithmetic_eq_zero_lem_46 hf m
  · simpa [padicNorm.neg] using padic_norm_ideal_eq_of_fin_place_ideal_norm_lem w core_arithmetic_eq_zero_lem_46 hf m

theorem padic_norm_ideal_eq_of_fin_place_ideal_norm_lem_4 (w : FinitePlace F) {f : ℕ} (core_arithmetic_eq_zero_lem_46 : 0 < f)
    (hf : Ideal.absNorm w.maximalIdeal.asIdeal = WittSubspaceNs360.IsFinPlaceIdealFinPlaceIffPred w ^ f) (x : ℚ) :
    w (x : F) = ((padicNorm (WittSubspaceNs360.IsFinPlaceIdealFinPlaceIffPred w) x : ℚ) :
        ℝ) ^ (w.maximalIdeal.asIdeal.ramificationIdx ℤ * f) := by
  have : Fact (WittSubspaceNs360.IsFinPlaceIdealFinPlaceIffPred w).Prime := ⟨WittSubspaceNs360.prime_eq_of_fin_place_lem w⟩
  conv_rhs => rw [← Rat.num_div_den x, padicNorm.div]
  rw [Rat.cast_def, map_div₀, padic_norm_ideal_eq_of_fin_place_ideal_norm_lem_2 w core_arithmetic_eq_zero_lem_46 hf, padic_norm_ideal_eq_of_fin_place_ideal_norm_lem w core_arithmetic_eq_zero_lem_46 hf, Rat.cast_div, div_pow]

theorem ideal_norm_ideal_le_of_fin_place_lem_32 (w : FinitePlace F) {x : F} (h : w x < 1) :
    w x ≤ (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹ := by
  obtain ⟨h2, zmodDef_48⟩ := WittSubspaceNs360.ideal_norm_ideal_eq_of_fin_place_lem_8 F w
  have hN : (1 : ℝ) ≤ Ideal.absNorm w.maximalIdeal.asIdeal := by exact_mod_cast (by omega : 1 ≤ _)
  rcases eq_or_ne x 0 with rfl | hx
  · rw [map_zero]
    positivity
  obtain ⟨k, hk⟩ := zmodDef_48 x hx
  rw [hk] at h ⊢
  have hlt : -k < 0 := by
    by_contra hc
    exact (not_le.mpr h) (one_le_zpow₀ hN (not_lt.mp hc))
  rw [← zpow_neg_one]
  exact zpow_le_zpow_right₀ hN (by omega)

end ExplicitBounds.WittSubspaceNs430.TensorLiouvilleTellNs.WittSubspaceNs912

namespace ExplicitBounds.WittSubspaceNs430.TensorLiouvilleTellNs
open NumberField IsDedekindDomain WittSubspaceNs430.TensorLiouvilleTellNs.WittSubspaceNs912

theorem IsFinPlaceIdealAbsExistsPred : WittSubspaceNs912 := by
  intro F _ _
  classical
  have hex : ∀ w : FinitePlace F, ∃ f, 0 < f ∧ Ideal.absNorm w.maximalIdeal.asIdeal =
      WittSubspaceNs360.IsFinPlaceIdealFinPlaceIffPred w ^ f := by
    intro w
    have := w.maximalIdeal.isMaximal
    obtain ⟨p, f, hf, hpP, hp, hN⟩ := Ideal.exists_prime_and_absNorm_eq_pow w.maximalIdeal.asIdeal
    have hpq : WittSubspaceNs360.IsFinPlaceIdealFinPlaceIffPred w = p :=
      (Nat.prime_dvd_prime_iff_eq (WittSubspaceNs360.prime_eq_of_fin_place_lem w) hp).mp
          ((WittSubspaceNs360.ideal_iff_of_fin_place_lem_4 w p).mp hpP)
    exact ⟨f, hf, hpq ▸ hN⟩
  choose f core_arithmetic_eq_zero_lem_46 hf using hex
  set e : FinitePlace F → ℕ := fun w => w.maximalIdeal.asIdeal.ramificationIdx ℤ
  have he : ∀ w, 0 < e w := fun w => by
    have := w.maximalIdeal.isPrime
    exact Ideal.ramificationIdx_pos _ ℤ
  refine ⟨fun w => ⟨WittSubspaceNs360.IsFinPlaceIdealFinPlaceIffPred w, WittSubspaceNs360.prime_eq_of_fin_place_lem w⟩, fun w => e w * f w, fun w =>
    ⟨Nat.mul_pos (he w) (core_arithmetic_eq_zero_lem_46 w), padic_norm_ideal_eq_of_fin_place_ideal_norm_lem_4 w (core_arithmetic_eq_zero_lem_46 w) (hf w), ?_, fun x hx =>
        ideal_norm_ideal_le_of_fin_place_lem_32 w hx⟩, fun S => ?_⟩
  · rw [hf w]
    exact Nat.pow_le_pow_right (WittSubspaceNs360.prime_eq_of_fin_place_lem w).pos (Nat.le_mul_of_pos_left _ (he w))
  ·
    have hdvd : ∀ w : FinitePlace F, w.maximalIdeal.asIdeal ^ (e w - 1) ∣ differentIdeal ℤ
        (𝓞 F) := by
      intro w
      have hq := WittSubspaceNs360.prime_eq_of_fin_place_lem w
      have : (Ideal.span {((WittSubspaceNs360.IsFinPlaceIdealFinPlaceIffPred w : ℕ) : ℤ)}).IsMaximal :=
        PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.mp hq).irreducible
      refine pow_sub_one_dvd_differentIdeal (p := Ideal.span {((WittSubspaceNs360.IsFinPlaceIdealFinPlaceIffPred w : ℕ) : ℤ)}) ℤ
        w.maximalIdeal.asIdeal _ (by simpa [Ideal.span_singleton_eq_bot] using hq.ne_zero) ?_
      rw [Ideal.map_span, Set.image_singleton, map_natCast]
      have h := pow_multiplicity_dvd w.maximalIdeal.asIdeal
          (Ideal.span {((WittSubspaceNs360.IsFinPlaceIdealFinPlaceIffPred w : ℕ) : 𝓞 F)})
      rwa [WittSubspaceNs360.ideal_eq_of_fin_place_lem] at h
    have hsum := WittSubspaceNs940.ideal_norm_ideal_le_of_prod_lem S (fun w => w.maximalIdeal) (fun w => e w - 1)
      (Finset.prod_dvd_of_coprime (fun a _ b _ hab => WittSubspaceNs940.ideal_coprime_prop_lem
        (fun h => hab (FinitePlace.maximalIdeal_injective h)) _ _) fun w _ => hdvd w)
    refine le_of_eq_of_le (Finset.sum_congr rfl fun w _ => ?_) hsum
    have he1 : 1 ≤ e w := he w
    rw [hf w]
    push_cast [Nat.cast_sub he1]
    rw [Real.log_pow]
    ring

end ExplicitBounds.WittSubspaceNs430.TensorLiouvilleTellNs
