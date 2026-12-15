module
public import Proofs.LinearRecurrence.CorollariesCoprimeSeparableCoeff
public import Proofs.AbelianHeights.CorollariesAbelianHeightsEqPart7
import Proofs.CombinatoricsGraph.CorollariesMvpolyPolySupp
import Proofs.AbelianHeights.CorollariesPrimeSpectrumAbsPart3
import Proofs.AbelianHeights.CorollariesFinPlaceIdealPart2

@[expose] public section

noncomputable section

namespace Corollaries

open NumberField IsDedekindDomain Real Module Polynomial AbcStatement Height

def PrimeSpectrumCoprimeSeparableStruct (F : Type) [Field F] [NumberField F] (T : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (ι : Type) [Fintype ι] (f : ι → ℤ[X]) (m : ι → ℕ) (S : Finset (HeightOneSpectrum (𝓞 F))) (e H M s : ℕ),
    (∀ i, ((f i).map (Int.castRingHom ℚ)).Separable) →
    Pairwise (fun i j => IsCoprime ((f i).map (Int.castRingHom ℚ)) ((f j).map (Int.castRingHom ℚ))) →
    (∀ i, 1 ≤ m i) → (∀ i, m i ≤ M) →
    2 < ∑ i, ((f i).natDegree : ℝ) * (1 - 1 / (m i : ℝ)) →
    ∑ i, (f i).natDegree ≤ e → (∀ i k, |(f i).coeff k| ≤ (H : ℤ)) →
    S.card ≤ s → (∀ v ∈ S, Ideal.absNorm v.asIdeal ≤ s) →
    ∀ x : F, (∀ i, aeval x ((f i).map (Int.castRingHom ℚ)) ≠ 0) →
      (∀ v : HeightOneSpectrum (𝓞 F), v ∉ S → v.valuation F x ≤ 1 → ∀ i,
        v.valuation F (aeval x ((f i).map (Int.castRingHom ℚ))) = 1 ∨
          v.valuation F (aeval x ((f i).map (Int.castRingHom ℚ))) ≤ WithZero.exp (-(m i : ℤ))) →
      ht x ≤ T e H M s

def IsPrimeSpectrumFinPlaceIdealNormNeZeroPred (C : ℕ → ℕ → ℕ → ℕ) (_d e H M s : ℕ) : ℕ :=
  2 * M.factorial * (s * s + e * (e + 1) ^ 2 * (H + 1) +
    ∑ k ∈ Finset.range (e + 1), C k ((2 * (e + 1) * (H + 1)) ^ e) (2 * M.factorial))

section Bounds

variable {F : Type} [Field F] [NumberField F]

private lemma fin_place_ideal_norm_le_of_prime_spectrum_val_lem_10 {y : F} (hy : y ≠ 0) {m : ℕ}
    {v : HeightOneSpectrum (𝓞 F)}
    (core_arithmetic_eq_lem_15176 : v.valuation F y ≤ WithZero.exp (-(m : ℤ))) :
    (m : ℝ) * log (Ideal.absNorm v.asIdeal) ≤ log⁺ (FinitePlace.mk v y⁻¹) := by
  have he := NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v
  have hpos : 0 < FinitePlace.mk v y := FinitePlace.pos_iff.mpr hy
  have hle : FinitePlace.mk v y ≤ (Ideal.absNorm v.asIdeal : ℝ) ^ (-(m : ℤ)) := by
    rw [FinitePlace.mk_apply, FinitePlace.norm_embedding']
    have h := (WithZeroMulInt.toNNReal_strictMono he).monotone core_arithmetic_eq_lem_15176
    rw [WithZeroMulInt.toNNReal_neg_apply _ WithZero.exp_ne_zero] at h
    have h' : ((WithZeroMulInt.toNNReal (NumberField.HeightOneSpectrum.absNorm_ne_zero v)
        (v.valuation F y) : NNReal) : ℝ) ≤
        ((((Ideal.absNorm v.asIdeal : NNReal)) ^ (-(m : ℤ)) : NNReal) : ℝ) := by
      exact_mod_cast h
    simpa using h'
  have diff_on_diff_exists_lem_8 : log (FinitePlace.mk v y) ≤ -(m : ℝ) * log (Ideal.absNorm v.asIdeal) := by
    calc log (FinitePlace.mk v y) ≤ log ((Ideal.absNorm v.asIdeal : ℝ) ^ (-(m : ℤ))) :=
          log_le_log hpos hle
      _ = -(m : ℝ) * log (Ideal.absNorm v.asIdeal) := by rw [Real.log_zpow]; push_cast; ring
  rw [map_inv₀]
  calc (m : ℝ) * log (Ideal.absNorm v.asIdeal) ≤ log (FinitePlace.mk v y)⁻¹ := by
        rw [Real.log_inv]; linarith
    _ ≤ log⁺ (FinitePlace.mk v y)⁻¹ := by rw [posLog_def]; exact le_max_right _ _

private lemma log_height_ideal_norm_le_of_prime_spectrum_val_lem_2 {y : F} (hy : y ≠ 0) {m : ℕ}
    (T : Finset (HeightOneSpectrum (𝓞 F)))
    (hT : ∀ v ∈ T, v.valuation F y ≤ WithZero.exp (-(m : ℤ))) :
    (m : ℝ) * ∑ v ∈ T, log (Ideal.absNorm v.asIdeal) ≤ logHeight₁ y := by
  classical
  set g : HeightOneSpectrum (𝓞 F) → ℝ := fun v ↦ log⁺ (FinitePlace.mk v y⁻¹)
    with h_step_hyp_44526
  have hg : (Function.support g).Finite := by
    have h := FinitePlace.hasFiniteMulSupport (K := F) (inv_ne_zero hy)
    refine (Set.Finite.preimage FinitePlace.equivHeightOneSpectrum.symm.injective.injOn h).subset ?_
    intro v core_arithmetic_eq_lem_15176
    simp only [Function.mem_support, Set.mem_preimage, Function.mem_mulSupport] at core_arithmetic_eq_lem_15176 ⊢
    intro h1
    apply core_arithmetic_eq_lem_15176
    simp only [h_step_hyp_44526]
    rw [show FinitePlace.mk v y⁻¹ = FinitePlace.equivHeightOneSpectrum.symm v y⁻¹ from rfl,
      h1, posLog_one]
  have hfin : ∑ᶠ w : FinitePlace F, log⁺ (w y⁻¹) = ∑ v ∈ T ∪ hg.toFinset, g v := by
    rw [← finsum_comp_equiv FinitePlace.equivHeightOneSpectrum.symm]
    exact finsum_eq_sum_of_support_subset g (by intro v core_arithmetic_eq_lem_15176; simp [core_arithmetic_eq_lem_15176])
  have hinf : 0 ≤ ∑ w : InfinitePlace F, (w.mult : ℝ) * log⁺ (w y⁻¹) :=
    Finset.sum_nonneg fun w _ ↦ mul_nonneg (Nat.cast_nonneg _) posLog_nonneg
  have hsub : ∑ v ∈ T, g v ≤ ∑ v ∈ T ∪ hg.toFinset, g v :=
    Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun _ _ _ ↦ posLog_nonneg
  have hT' : ∑ v ∈ T, (m : ℝ) * log (Ideal.absNorm v.asIdeal) ≤ ∑ v ∈ T, g v :=
    Finset.sum_le_sum fun v core_arithmetic_eq_lem_15176 ↦ fin_place_ideal_norm_le_of_prime_spectrum_val_lem_10 hy (hT v core_arithmetic_eq_lem_15176)
  rw [← logHeight₁_inv, NumberField.logHeight₁_eq, hfin, Finset.mul_sum]
  linarith

private lemma sum_le_lem_60 {β : Type} [DecidableEq β] {g : β → ℝ} (hg : ∀ v, 0 ≤ g v)
    (s t : Finset β) : ∑ v ∈ s ∪ t, g v ≤ ∑ v ∈ s, g v + ∑ v ∈ t, g v := by
  rw [← Finset.sum_union_inter]
  linarith [Finset.sum_nonneg (s := s ∩ t) fun v _ ↦ hg v]

private lemma val_le_of_prime_spectrum_lem_54 (g : ℤ[X]) {x : F} {v : HeightOneSpectrum (𝓞 F)}
    (hx : v.valuation F x ≤ 1) : v.valuation F (aeval x (g.map (Int.castRingHom ℚ))) ≤ 1 := by
  rw [aeval_eq_sum_range]
  refine Valuation.map_sum_le _ fun i _ ↦ ?_
  have hc : algebraMap ℚ F ((g.map (Int.castRingHom ℚ)).coeff i) = algebraMap (𝓞 F) F (g.coeff i) := by
    simp
  rw [Algebra.smul_def, map_mul, map_pow, hc]
  exact mul_le_one' (v.valuation_le_one _) (pow_le_one' hx i)

private lemma sum_le_lem_98 {ι : Type} [Fintype ι] (deg m : ι → ℕ) {M : ℕ} (hm : ∀ i, 1 ≤ m i)
    (hmM : ∀ i, m i ≤ M) (h : 2 < ∑ i, (deg i : ℝ) * (1 - 1 / (m i : ℝ))) :
    1 / (M.factorial : ℝ) ≤ ∑ i, (deg i : ℝ) * (1 - 1 / (m i : ℝ)) - 2 := by
  set L := M.factorial with h_step_hyp_18942
  have hL : (0 : ℝ) < L := by exact_mod_cast Nat.factorial_pos M
  have h_abs_hyp_36 : ∀ i, (deg i : ℝ) * (1 - 1 / (m i : ℝ)) * L = ((deg i * (L - L / m i) : ℕ) : ℝ) := by
    intro i
    have hdvd : m i ∣ L := Nat.dvd_factorial (hm i) (hmM i)
    have hm0 : (m i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hm i; omega)
    rw [Nat.cast_mul, Nat.cast_sub (Nat.div_le_self _ _), Nat.cast_div hdvd hm0]
    ring
  set K := ∑ i, deg i * (L - L / m i) with h_step_hyp_22068
  have hK : (∑ i, (deg i : ℝ) * (1 - 1 / (m i : ℝ))) * L = K := by
    rw [Finset.sum_mul, h_step_hyp_22068, Nat.cast_sum]
    exact Finset.sum_congr rfl fun i _ ↦ h_abs_hyp_36 i
  have hlt : ((2 * L : ℕ) : ℝ) < K := by
    push_cast
    rw [← hK]
    exact mul_lt_mul_of_pos_right h hL
  have hle : ((2 * L + 1 : ℕ) : ℝ) ≤ K := by exact_mod_cast Nat.succ_le_of_lt (by exact_mod_cast hlt)
  push_cast at hle
  rw [div_le_iff₀ hL]
  linarith

end Bounds

theorem finrank_prop_lem_22 (F : Type) [Field F] [NumberField F] {C : ℕ → ℕ → ℕ → ℕ}
    (h : IsSeparableCoeffNatDegLePred2 F C) : PrimeSpectrumCoprimeSeparableStruct F (IsPrimeSpectrumFinPlaceIdealNormNeZeroPred C (Module.finrank ℚ F)) := by
  intro ι _ f m S e H M s hsep hcop hm hmM hsum he hH hSc hSn x hx0 hx
  classical
  have hg0 : ∀ v : HeightOneSpectrum (𝓞 F), 0 ≤ log (Ideal.absNorm v.asIdeal) :=
    fun v ↦ Real.log_natCast_nonneg _
  set φ := Int.castRingHom ℚ with hφ
  have h_step_hyp_10728 : ∀ g : ℤ[X], (g.map φ).natDegree = g.natDegree := fun g ↦
    natDegree_map_eq_of_injective (RingHom.injective_int φ) g
  set d : ℝ := (finrank ℚ F : ℝ) with h_abs_hyp_130
  have core_arithmetic_eq_lem_3242 : (1 : ℝ) ≤ d := by rw [h_abs_hyp_130]; exact_mod_cast Module.finrank_pos
  have hd : 0 < d := by linarith
  have hm0 : ∀ i, (0 : ℝ) < m i := fun i ↦ by exact_mod_cast hm i
  have IsPolyCoeffNatDegLePred6 : ∀ i, (f i).natDegree ≤ e := fun i ↦
    (Finset.single_le_sum (fun j _ ↦ Nat.zero_le ((f j).natDegree)) (Finset.mem_univ i)).trans he
  set J : Finset ι := Finset.univ.filter fun i ↦ 1 ≤ (f i).natDegree with matrix_eq_zero_lem_168
  have hJ1 : ∀ i ∈ J, 1 ≤ (f i).natDegree := fun i hi ↦ (Finset.mem_filter.mp hi).2
  have hout : ∀ i ∉ J, (f i).natDegree = 0 := fun i hi ↦ by
    simp only [matrix_eq_zero_lem_168, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hi
    omega
  have h_sum_mem_hyp_164 : ∑ i ∈ J, (f i).natDegree = ∑ i, (f i).natDegree :=
    Finset.sum_subset (Finset.subset_univ J) fun i _ hi ↦ hout i hi
  set P : ℤ[X] := ∏ i ∈ J, f i with hP
  have h_step_hyp_16526 : P.map φ = ∏ i ∈ J, (f i).map φ := Polynomial.map_prod _ _ _
  have h_separable_eq_hyp_16 : (P.map φ).Separable := by
    rw [h_step_hyp_16526]
    exact separable_prod' (fun i _ j _ hij ↦ hcop hij) fun i _ ↦ hsep i
  have core_arithmetic_eq_zero_lem_46 : ∀ i, (f i).map φ ≠ 0 := fun i ↦ (hsep i).ne_zero
  have h_nat_deg_hyp_18 : P.natDegree = ∑ i, (f i).natDegree := by
    rw [← h_step_hyp_10728, h_step_hyp_16526, natDegree_prod _ _ fun i _ ↦ core_arithmetic_eq_zero_lem_46 i]
    simp only [h_step_hyp_10728]
    exact h_sum_mem_hyp_164
  have hPdeg : ((P.map φ).natDegree : ℝ) = ∑ i, ((f i).natDegree : ℝ) := by
    rw [h_step_hyp_10728, h_nat_deg_hyp_18, Nat.cast_sum]
  set HP := (2 * (e + 1) * (H + 1)) ^ e with h_le_hyp_12056
  set n := 2 * M.factorial with hn
  have h_eq_hyp_8652 := h P h_separable_eq_hyp_16 HP n (coeff_abs_le_of_nat_deg_lem_6 J f hJ1 (h_sum_mem_hyp_164.le.trans he) hH)
  have h_step_hyp_36550 : aeval x (P.map φ) ≠ 0 := by
    rw [h_step_hyp_16526, map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ hx0 i
  have hC := h_eq_hyp_8652 x h_step_hyp_36550
  have h_eq_hyp_9296 := prime_spectrum_val_abs_lt_lem_2 (F := F) x
  have IsConvexMeasureExistsPred82 : ∀ i, {v : HeightOneSpectrum (𝓞 F) | v ∉ S ∧ v.valuation F x ≤ 1 ∧
      v.valuation F (aeval x ((f i).map φ)) < 1}.Finite := fun i ↦
    (prime_spectrum_val_abs_lt_lem_4 (hx0 i)).subset fun v core_arithmetic_eq_lem_15176 ↦ core_arithmetic_eq_lem_15176.2.2
  set sZ : ι → Finset (HeightOneSpectrum (𝓞 F)) := fun i ↦ (IsConvexMeasureExistsPred82 i).toFinset with h_ne_zero_hyp_1822
  set U : Finset (HeightOneSpectrum (𝓞 F)) := h_eq_hyp_9296.toFinset ∪ S ∪ J.sup sZ with hU
  have hAU : {v : HeightOneSpectrum (𝓞 F) | 1 < v.valuation F x ∨
      v.valuation F (aeval x (P.map φ)) < 1} ⊆ U := by
    intro v core_arithmetic_eq_lem_15176
    simp only [Set.mem_ofPred_eq] at core_arithmetic_eq_lem_15176
    simp only [hU, Finset.coe_union, Set.mem_union, Finset.mem_coe]
    by_cases h_step_hyp_59630 : 1 < v.valuation F x
    · exact Or.inl (Or.inl (h_eq_hyp_9296.mem_toFinset.mpr h_step_hyp_59630))
    by_cases h_mem_hyp_2832 : v ∈ S
    · exact Or.inl (Or.inr h_mem_hyp_2832)
    right
    have hvx : v.valuation F x ≤ 1 := not_lt.mp h_step_hyp_59630
    have h_step_hyp_25710 : v.valuation F (aeval x (P.map φ)) < 1 := core_arithmetic_eq_lem_15176.resolve_left h_step_hyp_59630
    obtain ⟨i, h_step_hyp_1844, hi⟩ : ∃ i ∈ J, v.valuation F (aeval x ((f i).map φ)) < 1 := by
      by_contra coeff_ne_zero_of_val_lem
      push Not at coeff_ne_zero_of_val_lem
      have h1 : ∀ i ∈ J, v.valuation F (aeval x ((f i).map φ)) = 1 := fun i hi ↦
        le_antisymm (val_le_of_prime_spectrum_lem_54 (f i) hvx) (coeff_ne_zero_of_val_lem i hi)
      rw [h_step_hyp_16526, map_prod, map_prod, Finset.prod_congr rfl h1, Finset.prod_const_one] at h_step_hyp_25710
      exact lt_irrefl _ h_step_hyp_25710
    exact Finset.mem_sup.mpr ⟨i, h_step_hyp_1844, (IsConvexMeasureExistsPred82 i).mem_toFinset.mpr ⟨h_mem_hyp_2832, hvx, hi⟩⟩
  have h_finite_hyp_14 := U.finite_toSet.subset hAU
  have hA : (∑ᶠ (v : HeightOneSpectrum (𝓞 F))
      (_ : 1 < v.valuation F x ∨ v.valuation F (aeval x (P.map φ)) < 1),
      log (Ideal.absNorm v.asIdeal)) ≤ ∑ v ∈ U, log (Ideal.absNorm v.asIdeal) := by
    refine (finsum_mem_eq_finite_toFinset_sum (fun v : HeightOneSpectrum (𝓞 F) ↦
      log (Ideal.absNorm v.asIdeal)) h_finite_hyp_14).trans_le ?_
    exact Finset.sum_le_sum_of_subset_of_nonneg (fun v core_arithmetic_eq_lem_15176 ↦ hAU (h_finite_hyp_14.mem_toFinset.mp core_arithmetic_eq_lem_15176))
      fun v _ _ ↦ hg0 v
  have h_sum_mem_hyp_62 : ∑ v ∈ U, log (Ideal.absNorm v.asIdeal) ≤
      ∑ v ∈ h_eq_hyp_9296.toFinset, log (Ideal.absNorm v.asIdeal) +
        ∑ v ∈ S, log (Ideal.absNorm v.asIdeal) +
        ∑ i ∈ J, ∑ v ∈ sZ i, log (Ideal.absNorm v.asIdeal) := by
    have h1 := sum_le_lem_60 hg0 (h_eq_hyp_9296.toFinset ∪ S) (J.sup sZ)
    have h2 := sum_le_lem_60 hg0 h_eq_hyp_9296.toFinset S
    have h3 := Finset.apply_sup_le_sum (f := fun s : Finset (HeightOneSpectrum (𝓞 F)) ↦
        ∑ v ∈ s, log (Ideal.absNorm v.asIdeal)) (by simp)
      (fun {s t} ↦ by rw [Finset.sup_eq_union]; exact sum_le_lem_60 hg0 s t)
      (s := sZ) J
    linarith
  have h_ideal_norm_ideal_le_hyp_14 : (∑ v ∈ h_eq_hyp_9296.toFinset, log (Ideal.absNorm v.asIdeal)) / d ≤ ht x := by
    have h := prime_spectrum_ideal_norm_ideal_le_lem_22 finrank_lt_lem_50 x
    exact (finsum_mem_eq_finite_toFinset_sum (fun v : HeightOneSpectrum (𝓞 F) ↦
      log (Ideal.absNorm v.asIdeal)) h_eq_hyp_9296 ▸ h)
  set PolynomialRingsNs2010 : ι → ℝ := fun i ↦ log ((((f i).natDegree + 1) ^ 2 * (H + 1) : ℕ) : ℝ) with hLc
  have h_le_hyp_776 : ∀ i, (∑ v ∈ sZ i, log (Ideal.absNorm v.asIdeal)) / d ≤
      ((f i).natDegree * ht x + PolynomialRingsNs2010 i) / m i := by
    intro i
    have hW := log_height_ideal_norm_le_of_prime_spectrum_val_lem_2 (hx0 i) (m := m i) (sZ i) fun v core_arithmetic_eq_lem_15176 ↦ by
      obtain ⟨h_mem_hyp_2832, hvx, hlt⟩ := (IsConvexMeasureExistsPred82 i).mem_toFinset.mp core_arithmetic_eq_lem_15176
      exact (hx v h_mem_hyp_2832 hvx i).resolve_left (ne_of_lt hlt)
    have h_eq_hyp_7622 : logHeight₁ (aeval x ((f i).map φ)) = d * ht (aeval x ((f i).map φ)) := by
      rw [ht, ← h_abs_hyp_130]; field_simp
    have hci := nat_deg_le_of_coeff_abs_lem_2 (f i) (hH i) x
    have hle' : d * ht (aeval x ((f i).map φ)) ≤ d * ((f i).natDegree * ht x + PolynomialRingsNs2010 i) :=
      mul_le_mul_of_nonneg_left hci hd.le
    rw [div_le_div_iff₀ hd (hm0 i)]
    linarith
  have h_step_hyp_26526 : IsPrimeSpectrumIdealNormIdealLtPred4 (P.map φ) x ≤ ht x + (∑ v ∈ S, log (Ideal.absNorm v.asIdeal)) / d +
      ∑ i ∈ J, ((f i).natDegree * ht x + PolynomialRingsNs2010 i) / m i := by
    rw [IsPrimeSpectrumIdealNormIdealLtPred4, ← h_abs_hyp_130]
    have hs : (∑ i ∈ J, ∑ v ∈ sZ i, log (Ideal.absNorm v.asIdeal)) / d ≤
        ∑ i ∈ J, ((f i).natDegree * ht x + PolynomialRingsNs2010 i) / m i := by
      rw [Finset.sum_div]; exact Finset.sum_le_sum fun i _ ↦ h_le_hyp_776 i
    calc _ ≤ (∑ v ∈ h_eq_hyp_9296.toFinset, log (Ideal.absNorm v.asIdeal) +
        ∑ v ∈ S, log (Ideal.absNorm v.asIdeal) +
        ∑ i ∈ J, ∑ v ∈ sZ i, log (Ideal.absNorm v.asIdeal)) / d :=
          div_le_div_of_nonneg_right (hA.trans h_sum_mem_hyp_62) hd.le
      _ = (∑ v ∈ h_eq_hyp_9296.toFinset, log (Ideal.absNorm v.asIdeal)) / d +
          (∑ v ∈ S, log (Ideal.absNorm v.asIdeal)) / d +
          (∑ i ∈ J, ∑ v ∈ sZ i, log (Ideal.absNorm v.asIdeal)) / d := by ring
      _ ≤ _ := by linarith
  set X := ∑ i, ((f i).natDegree : ℝ) * (1 / (m i : ℝ)) with hX
  set Dg := ∑ i, ((f i).natDegree : ℝ) with h_eq_hyp_986
  set η := ∑ i, ((f i).natDegree : ℝ) * (1 - 1 / (m i : ℝ)) - 2 with h_step_hyp_5492
  have h_step_hyp_46606 : η = Dg - X - 2 := by
    rw [h_step_hyp_5492, h_eq_hyp_986, hX, ← Finset.sum_sub_distrib]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have h_le_hyp_6646 : ∑ i ∈ J, ((f i).natDegree : ℝ) * (1 / (m i : ℝ)) = X :=
    Finset.sum_subset (Finset.subset_univ J) fun i _ hi ↦ by simp [hout i hi]
  set IsSubmoduleExistsPred110 := ∑ i ∈ J, PolynomialRingsNs2010 i / (m i : ℝ) with h_step_hyp_43906
  have hsplit : ∑ i ∈ J, ((f i).natDegree * ht x + PolynomialRingsNs2010 i) / m i = X * ht x + IsSubmoduleExistsPred110 := by
    rw [← h_le_hyp_6646, Finset.sum_mul, h_step_hyp_43906, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  set A := (∑ v ∈ S, log (Ideal.absNorm v.asIdeal)) / d with h_step_hyp_56000
  set ε : ℝ := 1 / ((n : ℝ) + 1) with hε
  set C' : ℝ := (C P.natDegree HP n : ℝ) with hC'
  have h_eq_hyp_322 : (η - ε) * ht x ≤ A + IsSubmoduleExistsPred110 + C' := by
    rw [hPdeg] at hC
    have h_step_hyp_47806 : η * ht x = Dg * ht x - X * ht x - 2 * ht x := by rw [h_step_hyp_46606]; ring
    have hε' : (Dg - 1 - ε) * ht x = Dg * ht x - ht x - ε * ht x := by ring
    have h_sum_le_hyp_80 : (η - ε) * ht x = η * ht x - ε * ht x := by ring
    linarith
  set L : ℝ := (M.factorial : ℝ) with h_step_hyp_18942
  have hL : 0 < L := by rw [h_step_hyp_18942]; exact_mod_cast Nat.factorial_pos M
  have h_le_hyp_6070 : 1 / L ≤ η := sum_le_lem_98 (fun i ↦ (f i).natDegree) m hm hmM hsum
  have h_log_lt_hyp_24 : ε ≤ 1 / (2 * L) := by
    rw [hε, hn]
    push_cast
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  have val_fld_2332 : 1 / (2 * L) ≤ η - ε := by
    have : 1 / L - 1 / (2 * L) = 1 / (2 * L) := by field_simp; ring
    linarith
  have h_log_hyp_526 : A ≤ (s : ℝ) * s := by
    have h1 : ∑ v ∈ S, log (Ideal.absNorm v.asIdeal : ℝ) ≤ ∑ v ∈ S, (s : ℝ) :=
      Finset.sum_le_sum fun v core_arithmetic_eq_lem_15176 ↦
        (Real.log_le_self (Nat.cast_nonneg _)).trans (by exact_mod_cast hSn v core_arithmetic_eq_lem_15176)
    have h2 : ∑ v ∈ S, (s : ℝ) ≤ (s : ℝ) * s := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hSc) (Nat.cast_nonneg _)
    exact (div_le_self (Finset.sum_nonneg fun v _ ↦ hg0 v) core_arithmetic_eq_lem_3242).trans (h1.trans h2)
  have h_le_hyp_13576 : IsSubmoduleExistsPred110 ≤ (e : ℝ) * (((e : ℝ) + 1) ^ 2 * ((H : ℝ) + 1)) := by
    have h_step_hyp_21098 : J.card ≤ e := by
      calc J.card = ∑ i ∈ J, 1 := Finset.card_eq_sum_ones J
        _ ≤ ∑ i ∈ J, (f i).natDegree := Finset.sum_le_sum hJ1
        _ ≤ e := h_sum_mem_hyp_164.le.trans he
    have h_abs_hyp_36 : ∀ i ∈ J, PolynomialRingsNs2010 i / (m i : ℝ) ≤ ((e : ℝ) + 1) ^ 2 * ((H : ℝ) + 1) := by
      intro i _
      have h_le_hyp_4022 : 0 ≤ PolynomialRingsNs2010 i := Real.log_natCast_nonneg _
      have hm1 : (1 : ℝ) ≤ m i := by exact_mod_cast hm i
      refine (div_le_self h_le_hyp_4022 hm1).trans ((Real.log_le_self (Nat.cast_nonneg _)).trans ?_)
      push_cast
      have : ((f i).natDegree : ℝ) ≤ e := by exact_mod_cast IsPolyCoeffNatDegLePred6 i
      gcongr
    calc IsSubmoduleExistsPred110 ≤ ∑ i ∈ J, ((e : ℝ) + 1) ^ 2 * ((H : ℝ) + 1) := Finset.sum_le_sum h_abs_hyp_36
      _ = J.card * (((e : ℝ) + 1) ^ 2 * ((H : ℝ) + 1)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast h_step_hyp_21098) (by positivity)
  have h_sum_le_hyp_106 : C' ≤ ∑ k ∈ Finset.range (e + 1), (C k HP n : ℝ) := by
    rw [hC']
    exact Finset.single_le_sum (f := fun k ↦ (C k HP n : ℝ)) (fun _ _ ↦ Nat.cast_nonneg _)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le (h_nat_deg_hyp_18 ▸ he)))
  have h_le_hyp_11342 : 0 ≤ ht x := div_nonneg (zero_le_logHeight₁ x) (Nat.cast_nonneg _)
  have hfin : ht x / (2 * L) ≤ (s : ℝ) * s + (e : ℝ) * (((e : ℝ) + 1) ^ 2 * ((H : ℝ) + 1)) +
      ∑ k ∈ Finset.range (e + 1), (C k HP n : ℝ) := by
    calc ht x / (2 * L) = 1 / (2 * L) * ht x := by ring
      _ ≤ (η - ε) * ht x := mul_le_mul_of_nonneg_right val_fld_2332 h_le_hyp_11342
      _ ≤ _ := by linarith
  rw [div_le_iff₀ (by positivity)] at hfin
  simp only [IsPrimeSpectrumFinPlaceIdealNormNeZeroPred]
  push_cast
  linarith

theorem witt_subspace_prop_lem_838 (F : Type) [Field F] [NumberField F] {T : ℕ → ℕ → ℕ → ℕ → ℕ}
    (h : PrimeSpectrumCoprimeSeparableStruct F T) : PrimeSpectrumCoprimeSeparableStruct2 F := by
  intro ι _ f m S hsep hcop hm hsum
  classical
  set φ := Int.castRingHom ℚ with hφ
  have hnorm : ∀ i, ∃ g : ℤ[X], ∃ b : ℤ, b ≠ 0 ∧ g.map φ = Polynomial.C (b : ℚ) * f i := by
    intro i
    obtain ⟨b, hb, hg⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) (f i)
    refine ⟨IsLocalization.integerNormalization (nonZeroDivisors ℤ) (f i), b, nonZeroDivisors.ne_zero hb, ?_⟩
    rw [hφ, ← algebraMap_int_eq, hg, zsmul_eq_mul, ← map_intCast (Polynomial.C : ℚ →+* ℚ[X])]
  choose g b polynomial_rings_eq_lem_496 hg using hnorm
  have h_mem_hyp_2310 : ∀ i, IsUnit (Polynomial.C (b i : ℚ)) := fun i ↦
    Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (Int.cast_ne_zero.mpr (polynomial_rings_eq_lem_496 i)))
  have h_nat_deg_le_hyp_24 : ∀ i, (g i).natDegree = (f i).natDegree := fun i ↦ by
    rw [← natDegree_map_eq_of_injective (RingHom.injective_int φ), hg i,
      natDegree_C_mul (Int.cast_ne_zero.mpr (polynomial_rings_eq_lem_496 i))]
  set N : ℕ := ∏ i, (b i).natAbs with hN
  have val_fld_4070 : N ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ Int.natAbs_ne_zero.mpr (polynomial_rings_eq_lem_496 i)
  have h_step_hyp_23802 := prime_spectrum_ideal_abs_mem_lem (F := F) val_fld_4070
  set S' := S ∪ h_step_hyp_23802.toFinset with hS'
  have hbv : ∀ v ∉ S', ∀ i, v.valuation F (algebraMap ℚ F (b i : ℚ)) = 1 := by
    intro v core_arithmetic_eq_lem_15176 i
    have h_card_hyp_180 : (N : 𝓞 F) ∉ v.asIdeal := fun hmem ↦ core_arithmetic_eq_lem_15176 (Finset.mem_union_right _ (by simpa using hmem))
    have hdvd : (b i : ℤ) ∣ (N : ℤ) := Int.natAbs_dvd.mp (Int.natCast_dvd_natCast.mpr
      (Finset.dvd_prod_of_mem (fun j ↦ (b j).natAbs) (Finset.mem_univ i)))
    have hnot : ((b i : ℤ) : 𝓞 F) ∉ v.asIdeal := fun hmem ↦ h_card_hyp_180 <| by
      obtain ⟨k, hk⟩ := hdvd
      have : ((N : ℤ) : 𝓞 F) = (b i : 𝓞 F) * (k : 𝓞 F) := by rw [hk]; push_cast; ring
      rw [Int.cast_natCast] at this
      rw [this]
      exact v.asIdeal.mul_mem_right _ hmem
    have e : algebraMap ℚ F (b i : ℚ) = algebraMap (𝓞 F) F (b i : 𝓞 F) := by simp
    rw [e]
    exact v.valuation_eq_one_iff_notMem.2 hnot
  have zmodDef_48 : ∀ (x : F) i, aeval x ((g i).map φ) = algebraMap ℚ F (b i : ℚ) * aeval x (f i) := by
    intro x i
    rw [hg i, map_mul, aeval_C]
  set e := ∑ i, (g i).natDegree with he
  set H := ∑ i, ∑ k ∈ (g i).support, ((g i).coeff k).natAbs with hH
  set M := Finset.univ.sup m with hM
  set s := S'.card + ∑ v ∈ S', Ideal.absNorm v.asIdeal with hs
  have h_step_hyp_40776 : ∀ i k, |(g i).coeff k| ≤ (H : ℤ) := by
    intro i k
    by_cases hk : k ∈ (g i).support
    · rw [Int.abs_eq_natAbs]
      exact_mod_cast (Finset.single_le_sum (f := fun k ↦ ((g i).coeff k).natAbs)
        (fun _ _ ↦ Nat.zero_le _) hk).trans (Finset.single_le_sum
          (f := fun i ↦ ∑ k ∈ (g i).support, ((g i).coeff k).natAbs) (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_univ i))
    · rw [Polynomial.notMem_support_iff.mp hk, abs_zero]
      exact Nat.cast_nonneg _
  have hbound : ∀ x : F, (∀ i, aeval x (f i) ≠ 0) →
      (∀ v : HeightOneSpectrum (𝓞 F), v ∉ S → v.valuation F x ≤ 1 → ∀ i,
        v.valuation F (aeval x (f i)) = 1 ∨ v.valuation F (aeval x (f i)) ≤ WithZero.exp (-(m i : ℤ))) →
      ht x ≤ T e H M s := by
    intro x hx0 hx
    have hSc : S'.card ≤ s := Nat.le_add_right _ _
    have hSn : ∀ v ∈ S', Ideal.absNorm v.asIdeal ≤ s := fun v core_arithmetic_eq_lem_15176 ↦
      (Finset.single_le_sum (f := fun w : HeightOneSpectrum (𝓞 F) ↦ Ideal.absNorm w.asIdeal)
        (fun _ _ ↦ Nat.zero_le _) core_arithmetic_eq_lem_15176).trans (Nat.le_add_left _ _)
    have hmM : ∀ i, m i ≤ M := fun i ↦ Finset.le_sup (f := m) (Finset.mem_univ i)
    refine h ι g m S' e H M s (fun i ↦ ?_) (fun i j hij ↦ ?_) hm hmM ?_ le_rfl h_step_hyp_40776 hSc hSn x
      (fun i ↦ ?_) ?_
    · rw [← hφ, hg i]
      exact Polynomial.Separable.unit_mul (h_mem_hyp_2310 i) (hsep i)
    · show IsCoprime ((g i).map (Int.castRingHom ℚ)) ((g j).map (Int.castRingHom ℚ))
      rw [← hφ, hg i, hg j]
      exact (isCoprime_mul_units_left (h_mem_hyp_2310 i) (h_mem_hyp_2310 j) _ _).mpr (hcop hij)
    · simp only [h_nat_deg_le_hyp_24]
      exact hsum
    · rw [← hφ, zmodDef_48]
      exact mul_ne_zero (by simpa using polynomial_rings_eq_lem_496 i) (hx0 i)
    · intro v core_arithmetic_eq_lem_15176 hvx i
      rw [← hφ, zmodDef_48, map_mul, hbv v core_arithmetic_eq_lem_15176 i, one_mul]
      exact hx v (fun h_mem_hyp_2832 ↦ core_arithmetic_eq_lem_15176 (Finset.mem_union_left _ h_mem_hyp_2832)) hvx i
  have hP0 : (∏ i, f i) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ (hsep i).ne_zero
  set d : ℝ := (finrank ℚ F : ℝ) with h_abs_hyp_130
  have hd : 0 < d := by rw [h_abs_hyp_130]; exact_mod_cast Module.finrank_pos
  refine (((∏ i, f i).rootSet F).toFinite.union
    (NumberField.finite_setOfPred_logHeight₁_le F (d * T e H M s))).subset ?_
  intro x hx
  by_cases h0 : ∃ i, aeval x (f i) = 0
  · obtain ⟨i, hi⟩ := h0
    exact Or.inl (mem_rootSet.mpr ⟨hP0, by rw [map_prod]; exact Finset.prod_eq_zero (Finset.mem_univ i) hi⟩)
  · push Not at h0
    right
    have hx' := hbound x h0 hx
    show logHeight₁ x ≤ d * T e H M s
    have h_step_hyp_15620 : logHeight₁ x = d * ht x := by rw [ht, ← h_abs_hyp_130]; field_simp
    rw [h_step_hyp_15620]
    exact mul_le_mul_of_nonneg_left hx' hd.le

private lemma computable_eq_lem_900 : Computable Nat.factorial := by
  refine (Computable.nat_rec (h := fun (_ : ℕ) (q : ℕ × ℕ) ↦ (q.1 + 1) * q.2) Computable.id
    (Computable.const 1) ?_).of_eq fun a ↦ ?_
  · exact (Primrec.nat_mul.comp (Primrec.succ.comp (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)).to_comp.to₂
  · induction a with
    | zero => rfl
    | succ k ih =>
      rw [Nat.factorial_succ, ← ih]
      rfl

private lemma computable_eq_lem_1184 : Computable₂ fun a b : ℕ ↦ a ^ b := by
  refine (Computable.nat_rec (h := fun (p : ℕ × ℕ) (q : ℕ × ℕ) ↦ q.2 * p.1) Computable.snd
    (Computable.const 1) ?_).of_eq fun p ↦ ?_
  · exact (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.snd)
      (Primrec.fst.comp Primrec.fst)).to_comp.to₂
  · induction p.2 with
    | zero => rfl
    | succ k ih =>
      simp only at ih ⊢
      rw [pow_succ, ← ih]

private lemma computable_sum_mem_lem_16 {α : Type} [Primcodable α] {u : α → ℕ → ℕ} {b : α → ℕ}
    (hu : Computable₂ u) (hb : Computable b) :
    Computable fun a ↦ ∑ k ∈ Finset.range (b a), u a k := by
  refine (Computable.nat_rec (h := fun a (q : ℕ × ℕ) ↦ q.2 + u a q.1) hb (Computable.const 0)
    ?_).of_eq fun a ↦ ?_
  · exact (Primrec.nat_add.to_comp.comp (Computable.snd.comp Computable.snd)
      (hu.comp Computable.fst (Computable.fst.comp Computable.snd))).to₂
  · induction b a with
    | zero => rfl
    | succ k ih => rw [Finset.sum_range_succ, ← ih]

theorem witt_subspace_prop_of_computable_lem_4 {C : ℕ → ℕ → ℕ → ℕ} (hC : Computable fun p : ℕ × ℕ × ℕ ↦ C p.1 p.2.1 p.2.2)
    (d : ℕ) : Computable fun p : ℕ × ℕ × ℕ × ℕ ↦ IsPrimeSpectrumFinPlaceIdealNormNeZeroPred C d p.1 p.2.1 p.2.2.1 p.2.2.2 := by
  have matrix_linear_le_lem_250 := Primrec.nat_add.to_comp
  have hmul := Primrec.nat_mul.to_comp
  have he : Computable fun p : ℕ × ℕ × ℕ × ℕ ↦ p.1 := Computable.fst
  have hH : Computable fun p : ℕ × ℕ × ℕ × ℕ ↦ p.2.1 := Computable.fst.comp Computable.snd
  have hM : Computable fun p : ℕ × ℕ × ℕ × ℕ ↦ p.2.2.1 :=
    Computable.fst.comp (Computable.snd.comp Computable.snd)
  have hs : Computable fun p : ℕ × ℕ × ℕ × ℕ ↦ p.2.2.2 :=
    Computable.snd.comp (Computable.snd.comp Computable.snd)
  have he1 : Computable fun p : ℕ × ℕ × ℕ × ℕ ↦ p.1 + 1 := matrix_linear_le_lem_250.comp he (Computable.const 1)
  have h_le_hyp_1782 : Computable fun p : ℕ × ℕ × ℕ × ℕ ↦ p.2.1 + 1 := matrix_linear_le_lem_250.comp hH (Computable.const 1)
  have hn : Computable fun p : ℕ × ℕ × ℕ × ℕ ↦ 2 * p.2.2.1.factorial :=
    hmul.comp (Computable.const 2) (computable_eq_lem_900.comp hM)
  have h_le_hyp_12056 : Computable fun p : ℕ × ℕ × ℕ × ℕ ↦ (2 * (p.1 + 1) * (p.2.1 + 1)) ^ p.1 :=
    computable_eq_lem_1184.comp (hmul.comp (hmul.comp (Computable.const 2) he1) h_le_hyp_1782) he
  have hu : Computable₂ fun (p : ℕ × ℕ × ℕ × ℕ) (k : ℕ) ↦
      C k ((2 * (p.1 + 1) * (p.2.1 + 1)) ^ p.1) (2 * p.2.2.1.factorial) :=
    (hC.comp (Computable.snd.pair ((h_le_hyp_12056.comp Computable.fst).pair (hn.comp Computable.fst)))).to₂
  have hsum := computable_sum_mem_lem_16 hu he1
  have hss : Computable fun p : ℕ × ℕ × ℕ × ℕ ↦ p.2.2.2 * p.2.2.2 := hmul.comp hs hs
  have hmid : Computable fun p : ℕ × ℕ × ℕ × ℕ ↦ p.1 * (p.1 + 1) ^ 2 * (p.2.1 + 1) :=
    hmul.comp (hmul.comp he (computable_eq_lem_1184.comp he1 (Computable.const 2))) h_le_hyp_1782
  exact hmul.comp hn (matrix_linear_le_lem_250.comp (matrix_linear_le_lem_250.comp hss hmid) hsum)

end Corollaries
