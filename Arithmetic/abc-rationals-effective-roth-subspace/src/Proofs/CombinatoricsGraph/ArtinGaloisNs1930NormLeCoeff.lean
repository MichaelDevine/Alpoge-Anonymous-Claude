import Proofs.ArtinGalois.ArtinGaloisNs1930MvpolyPolyMvpoly
import Proofs.ArtinGalois.ArtinGaloisNs1930MvpolyPolySuppPart2
import Mathlib.Analysis.Polynomial.MahlerMeasure
import Mathlib.RingTheory.Polynomial.Radical

noncomputable section
namespace ExplicitBounds.ArtinGaloisNs1930
open Arithmetic2 Arithmetic2.PlaneModel
open NumberField Polynomial IntermediateField Module Arithmetic2.D

variable {K : Type} [Field K] [NumberField K]

private theorem norm_le_of_coeff_nat_deg_lem_2 {p : ℂ[X]} {n : ℕ} {H : ℝ} (hH : 0 ≤ H)
    (hn : p.natDegree ≤ n) (hc : ∀ i, ‖p.coeff i‖ ≤ H) {b : ℂ} (hb : p.eval b = 0) :
    ‖p.leadingCoeff * b‖ ≤ (n + 1) * H := by
  have hn1 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  rcases le_or_gt ‖b‖ 1 with h1 | h1
  · have hlc : ‖p.leadingCoeff‖ ≤ H := hc _
    rw [norm_mul]
    nlinarith [norm_nonneg b, norm_nonneg p.leadingCoeff, mul_le_mul hlc h1 (norm_nonneg b) hH]
  set d := p.natDegree with hd
  have hsum : p.leadingCoeff * b ^ d = -∑ i ∈ Finset.range d, p.coeff i * b ^ i := by
    rw [eval_eq_sum_range, Finset.sum_range_succ] at hb
    rw [leadingCoeff]
    linear_combination hb
  have hle : ‖p.leadingCoeff‖ * ‖b‖ ^ d ≤ d * (H * ‖b‖ ^ (d - 1)) := by
    rw [← norm_pow, ← norm_mul, hsum, norm_neg]
    calc ‖∑ i ∈ Finset.range d, p.coeff i * b ^ i‖
        ≤ ∑ i ∈ Finset.range d, ‖p.coeff i * b ^ i‖ := norm_sum_le _ _
      _ ≤ ∑ i ∈ Finset.range d, H * ‖b‖ ^ (d - 1) := Finset.sum_le_sum fun i hi => by
          rw [norm_mul, norm_pow]
          exact mul_le_mul (hc i) (pow_le_pow_right₀ h1.le
              (by have := Finset.mem_range.mp hi; omega))
            (by positivity) hH
      _ = d * (H * ‖b‖ ^ (d - 1)) := by simp
  rcases Nat.eq_zero_or_pos d with core_arithmetic_exists_lem_828 | core_arithmetic_exists_lem_828
  · rw [core_arithmetic_exists_lem_828] at hle
    simp only [pow_zero, mul_one, CharP.cast_eq_zero, zero_mul] at hle
    rw [norm_mul, le_antisymm hle (norm_nonneg _), zero_mul]
    positivity
  · have deriv_coeff_nat_deg_le_lem_6 : ‖b‖ ^ d = ‖b‖ * ‖b‖ ^ (d - 1) := by rw [← pow_succ']; congr 1; omega
    have h_lt_hyp_1746 : 0 < ‖b‖ ^ (d - 1) := by positivity
    rw [deriv_coeff_nat_deg_le_lem_6, ← mul_assoc, ← mul_assoc, mul_comm (d : ℝ) H] at hle
    have h2 := le_of_mul_le_mul_right (by linarith [hle] : ‖p.leadingCoeff‖ * ‖b‖ * ‖b‖ ^ (d - 1) ≤
      H * d * ‖b‖ ^ (d - 1)) h_lt_hyp_1746
    have hdn : (d : ℝ) ≤ n + 1 := by exact_mod_cast hn.trans (Nat.le_succ n)
    rw [norm_mul]
    nlinarith

omit [NumberField K] in
private theorem combinatorics_graph_prop_lem_1556 (φ : 𝓞 K →+* ℂ) (Δ : (𝓞 K)[X]) {b : ℂ}
    (hb : (Δ.map φ).eval b = 0) : IsIntegral ℤ (φ Δ.leadingCoeff * b) := by
  let _ : Algebra (𝓞 K) ℂ := φ.toAlgebra
  have h : aeval b Δ = 0 := by rwa [aeval_def, eval₂_eq_eval_map]
  have h2 := isIntegral_leadingCoeff_smul (h := h)
  rw [Algebra.smul_def] at h2
  exact isIntegral_trans _ h2

private theorem card_le_lem_496 {s : Multiset ℂ} {f : ℂ → ℝ} {B : ℝ} (h0 : ∀ x ∈ s, 0 ≤ f x)
    (h : ∀ x ∈ s, f x ≤ B) : (s.map f).prod ≤ B ^ Multiset.card s := by
  calc (s.map f).prod ≤ (s.map fun _ => B).prod := Multiset.prod_map_le_prod_map₀ _ _ h0 h
    _ = B ^ Multiset.card s := by rw [Multiset.map_const', Multiset.prod_replicate]

theorem log_separable_exists_lem (Δ : (𝓞 K)[X]) (n : ℕ) (Λ : ℝ) (hΛ : 0 ≤ Λ) (hΔ : Δ ≠ 0)
    (log_height_finrank_log_le_lem_8 : Sized2 (C Δ) n Λ) :
    ∃ R : (𝓞 K)[X], (R.map (algebraMap (𝓞 K) K)).Separable ∧
      (∃ k, Δ.map (algebraMap (𝓞 K) K) ∣ R.map (algebraMap (𝓞 K) K) ^ k) ∧
      Sized2 (C R) n (n * (Λ + Real.log (4 * n + 4))) := by
  classical
  have hinj : Function.Injective (algebraMap (𝓞 K) K) := RingOfIntegers.coe_injective
  set P := Δ.map (algebraMap (𝓞 K) K) with hP
  have hP0 : P ≠ 0 := (Polynomial.map_ne_zero_iff hinj).mpr hΔ
  have hPdeg : P.natDegree = Δ.natDegree := natDegree_map_eq_of_injective hinj _
  have h_log_nat_deg_le_hyp : Δ.natDegree ≤ n ∧ ∀ j, Real.log (max 1 (house ((Δ.coeff j : 𝓞 K) : K))) ≤ Λ := by
    simpa using log_height_finrank_log_le_lem_8.2 0
  have h_step_hyp_7268 : ∀ j, house ((Δ.coeff j : 𝓞 K) : K) ≤ Real.exp Λ := fun j =>
    (le_max_right _ _).trans ((Real.log_le_iff_le_exp (by positivity)).mp (h_log_nat_deg_le_hyp.2 j))
  set Q := UniqueFactorizationMonoid.radical P with hQ
  have h_ne_zero_hyp_604 : Q ≠ 0 := UniqueFactorizationMonoid.radical_ne_zero
  have hQP : Q ∣ P := UniqueFactorizationMonoid.radical_dvd_self
  obtain ⟨k, hk⟩ := UniqueFactorizationMonoid.exists_dvd_radical_self_pow hP0
  have h_separable_hyp_4 : Q.Separable := PerfectField.separable_iff_squarefree.mpr
      UniqueFactorizationMonoid.squarefree_radical
  set r := Q.natDegree with h_step_hyp_7974
  have hr : r ≤ n := natDegree_radical_le.trans (hPdeg.le.trans h_log_nat_deg_le_hyp.1)
  set c : K := algebraMap (𝓞 K) K Δ.leadingCoeff with h_step_hyp_13634
  have hc : c ≠ 0 := (map_ne_zero_iff _ hinj).mpr (leadingCoeff_ne_zero.mpr hΔ)
  have hq : Q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr h_ne_zero_hyp_604
  set u : K := c ^ r / Q.leadingCoeff with h_step_hyp_27284
  have hu : u ≠ 0 := div_ne_zero (pow_ne_zero _ hc) hq
  obtain ⟨IsFinrankSubmoduleAbsLePred, hRK⟩ : ∃ IsFinrankSubmoduleAbsLePred : K[X], IsFinrankSubmoduleAbsLePred = C u * Q := ⟨_, rfl⟩
  have h_nat_deg_hyp_42 : IsFinrankSubmoduleAbsLePred.natDegree = r := by rw [hRK, natDegree_C_mul hu]
  have key : ∀ σ : K →+* ℂ, IsFinrankSubmoduleAbsLePred.map σ = ((Q.map σ).roots.map fun b =>
      C (σ c) * X - C (σ c * b)).prod ∧
      ∀ b ∈ (Q.map σ).roots, (Δ.map (σ.comp (algebraMap (𝓞 K) K))).eval b = 0 := by
    intro σ
    refine ⟨?_, fun b hb => ?_⟩
    · have hcard : Multiset.card (Q.map σ).roots = r := by
        rw [IsAlgClosed.card_roots_eq_natDegree, natDegree_map]
      have hsplit := C_leadingCoeff_mul_prod_multiset_X_sub_C
        (IsAlgClosed.card_roots_eq_natDegree (p := Q.map σ))
      have h_mem_hyp_3092 : u * Q.leadingCoeff = c ^ r := div_mul_cancel₀ _ hq
      rw [hRK, Polynomial.map_mul, map_C]
      conv_lhs => rw [← hsplit, leadingCoeff_map]
      rw [← mul_assoc, ← C_mul, ← map_mul, h_mem_hyp_3092,
        map_pow, C_pow, ← hcard, ← Multiset.prod_replicate, ← Multiset.map_const',
            ← Multiset.prod_map_mul]
      exact congrArg _ (Multiset.map_congr rfl fun b _ => by rw [mul_sub, ← C_mul])
    · have h1 : (Q.map σ).IsRoot b := isRoot_of_mem_roots hb
      have h2 : Q.map σ ∣ Δ.map (σ.comp (algebraMap (𝓞 K) K)) := by
        rw [← Polynomial.map_map]
        exact Polynomial.map_dvd σ hQP
      exact eval_eq_zero_of_dvd_of_eval_eq_zero h2 h1
  have hint : ∀ j, IsIntegral ℤ (IsFinrankSubmoduleAbsLePred.coeff j) := by
    intro j
    obtain ⟨σ⟩ := (inferInstance : Nonempty (K →+* ℂ))
    obtain ⟨mvpoly_poly_coeff_eq_lem_106, hroots⟩ := key σ
    have ha : IsIntegral ℤ (σ c) := (RingOfIntegers.isIntegral_coe Δ.leadingCoeff).map σ.toIntAlgHom
    have hmem : IsFinrankSubmoduleAbsLePred.map σ ∈ lifts (algebraMap (integralClosure ℤ ℂ) ℂ) := by
      rw [mvpoly_poly_coeff_eq_lem_106]
      refine Subsemiring.multiset_prod_mem _ _ fun f hf => ?_
      obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.mp hf
      have hab : IsIntegral ℤ (σ c * b) :=
        combinatorics_graph_prop_lem_1556 (σ.comp (algebraMap (𝓞 K) K)) Δ (hroots b hb)
      exact (mem_lifts _).mpr ⟨C ⟨_, ha⟩ * X - C ⟨_, hab⟩, by simp⟩
    obtain ⟨x, hx⟩ := (lifts_iff_coeff_lifts _).mp hmem j
    have hσ : IsIntegral ℤ (σ (IsFinrankSubmoduleAbsLePred.coeff j)) := by
      rw [← coeff_map, ← hx]
      exact x.2
    exact (isIntegral_algHom_iff σ.toIntAlgHom σ.injective).mp hσ
  set B : ℝ := 2 * (n + 1) * Real.exp Λ with hB
  have hB1 : 1 ≤ B := by
    have := Real.one_le_exp hΛ
    have core_arithmetic_le_lem_1142 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith
  have h_step_hyp_43986 : ∀ j, house (IsFinrankSubmoduleAbsLePred.coeff j) ≤ B ^ r := by
    intro j
    refine (canonicalEmbedding.norm_le_iff _ _).mpr fun σ => ?_
    obtain ⟨mvpoly_poly_coeff_eq_lem_106, hroots⟩ := key σ
    set φ := σ.comp (algebraMap (𝓞 K) K) with hφ
    have h_inj_hyp_330 : Function.Injective φ := σ.injective.comp hinj
    have h_cont_hyp_160 : σ c ≠ 0 := (map_ne_zero_iff _ σ.injective).mpr hc
    have h_step_hyp_40776 : ∀ i, ‖(Δ.map φ).coeff i‖ ≤ Real.exp Λ := fun i => by
      rw [coeff_map]
      exact ((canonicalEmbedding.norm_le_iff _ _).mp le_rfl σ).trans (h_step_hyp_7268 i)
    have witt_subspace_prop_of_mvpoly_poly_lem_138 : ∀ b ∈ (Q.map σ).roots, max ‖σ c‖ ‖-(σ c * b)‖ ≤ (n + 1) * Real.exp Λ := by
      intro b hb
      have h1 := norm_le_of_coeff_nat_deg_lem_2 (Real.exp_pos Λ).le
        ((natDegree_map_eq_of_injective h_inj_hyp_330 _).le.trans h_log_nat_deg_le_hyp.1) h_step_hyp_40776 (hroots b hb)
      rw [leadingCoeff_map_of_injective h_inj_hyp_330] at h1
      have h2 : ‖σ c‖ ≤ Real.exp Λ := by
        have h3 := h_step_hyp_40776 Δ.natDegree
        rw [coeff_map] at h3
        exact h3
      have core_arithmetic_le_lem_1142 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      rw [norm_neg]
      refine max_le ?_ h1
      nlinarith [Real.exp_pos Λ]
    have hM : (IsFinrankSubmoduleAbsLePred.map σ).mahlerMeasure ≤ ((n + 1) * Real.exp Λ) ^ r := by
      rw [mvpoly_poly_coeff_eq_lem_106, prod_mahlerMeasure_eq_mahlerMeasure_prod, Multiset.map_map]
      have hcard : Multiset.card (Q.map σ).roots = r := by
        rw [IsAlgClosed.card_roots_eq_natDegree, natDegree_map]
      rw [← hcard]
      refine card_le_lem_496 (fun b _ => mahlerMeasure_nonneg _) fun b hb => ?_
      simp only [Function.comp_apply, sub_eq_add_neg, ← C_neg]
      rw [mahlerMeasure_C_mul_X_add_C h_cont_hyp_160]
      exact witt_subspace_prop_of_mvpoly_poly_lem_138 b hb
    have IsPolyCoeffNatDegLePred6 : (IsFinrankSubmoduleAbsLePred.map σ).natDegree = r := by rw [natDegree_map, h_nat_deg_hyp_42]
    calc ‖σ (IsFinrankSubmoduleAbsLePred.coeff j)‖ = ‖(IsFinrankSubmoduleAbsLePred.map σ).coeff j‖ := by rw [coeff_map]
      _ ≤ (IsFinrankSubmoduleAbsLePred.map σ).natDegree.choose j * (IsFinrankSubmoduleAbsLePred.map σ).mahlerMeasure :=
          norm_coeff_le_choose_mul_mahlerMeasure j _
      _ ≤ 2 ^ r * ((n + 1) * Real.exp Λ) ^ r := by
          rw [IsPolyCoeffNatDegLePred6]
          refine mul_le_mul ?_ hM (mahlerMeasure_nonneg           _) (by positivity)
          exact_mod_cast Nat.choose_le_two_pow r j
      _ = B ^ r := by rw [hB, ← mul_pow, mul_assoc]
  have hlift : IsFinrankSubmoduleAbsLePred ∈ lifts (algebraMap (𝓞 K) K) :=
    (lifts_iff_coeff_lifts _).mpr fun j => (IsIntegralClosure.isIntegral_iff (A := 𝓞 K)).mp (hint j)
  obtain ⟨R, hR⟩ := (mem_lifts _).mp hlift
  have h_step_hyp_59514 : ∀ j, ((R.coeff j : 𝓞 K) : K) = IsFinrankSubmoduleAbsLePred.coeff j := fun j => by rw [← hR, coeff_map]
  have h_deg_hyp_20 : R.natDegree = r := by rw [← natDegree_map_eq_of_injective hinj R, hR, h_nat_deg_hyp_42]
  have hL : 0 ≤ (n : ℝ) * (Λ + Real.log (4 * n + 4)) := by
    have : 0 ≤ Real.log (4 * n + 4) := Real.log_nonneg
        (by have := Nat.cast_nonneg (α := ℝ) n; linarith)
    positivity
  have hbound : ∀ j, Real.log (max 1 (house ((R.coeff j : 𝓞 K) : K))) ≤
      n * (Λ + Real.log (4 * n + 4)) := by
    intro j
    rw [h_step_hyp_59514]
    have hB0 : 0 < B := by linarith
    calc Real.log (max 1 (house (IsFinrankSubmoduleAbsLePred.coeff j))) ≤ Real.log (B ^ r) :=
          Real.log_le_log (by positivity) (max_le (one_le_pow₀ hB1) (h_step_hyp_43986 j))
      _ = r * (Λ + Real.log (2 * (n + 1))) := by
          rw [Real.log_pow, hB, Real.log_mul (by positivity) (Real.exp_pos Λ).ne', Real.log_exp,
              add_comm]
      _ ≤ n * (Λ + Real.log (4 * n + 4)) := by
          have core_arithmetic_le_lem_1142 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
          have h1 : Real.log (2 * (n + 1)) ≤ Real.log (4 * n + 4) :=
            Real.log_le_log (by positivity) (by linarith)
          have h2 : 0 ≤ Real.log (2 * (n + 1)) := Real.log_nonneg (by linarith)
          have hrn : (r : ℝ) ≤ n := by exact_mod_cast hr
          exact mul_le_mul hrn (by linarith) (by positivity) core_arithmetic_le_lem_1142
  refine ⟨R, ?_, ⟨k, ?_⟩, ?_⟩
  · rw [hR]
    refine h_separable_hyp_4.of_dvd ⟨C u⁻¹, ?_⟩
    rw [hRK, mul_right_comm, ← C_mul, mul_inv_cancel₀ hu, C_1, one_mul]
  · rw [hR]
    exact hk.trans (pow_dvd_pow_of_dvd (Dvd.intro_left _ hRK.symm) k)
  · refine ⟨by simp, fun i => ?_⟩
    rcases eq_or_ne i 0 with rfl | hi
    · rw [coeff_C_zero]
      exact ⟨h_deg_hyp_20 ▸ hr, hbound⟩
    · rw [coeff_C_of_ne_zero hi]
      refine ⟨by simp, fun j => ?_⟩
      simpa [house] using hL

end ExplicitBounds.ArtinGaloisNs1930
