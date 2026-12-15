import Proofs.WittSubspace.RelativeFormCoreArithmeticModelPart2
import Proofs.CoreArithmetic.RelativeFormCoreArithmeticLePart6

noncomputable section
namespace Arithmetic2.RelativeForm
open NumberField IsDedekindDomain NNReal

namespace ArtinGaloisNs406

private lemma artin_galois_eq_lem_7222 {e e' : ℝ≥0} (he : e ≠ 0) (matrix_linear_eq_zero_lem_1192 : e' ≠ 0) {f : ℕ} (hf : f ≠ 0)
    (hee : e' = e ^ f) (x : WithZero (Multiplicative ℤ)) :
    WithZeroMulInt.toNNReal matrix_linear_eq_zero_lem_1192 x = WithZeroMulInt.toNNReal he x ^ f := by
  subst hee
  by_cases hx : x = 0
  · rw [WithZeroMulInt.toNNReal_pos_apply _ hx, WithZeroMulInt.toNNReal_pos_apply _ hx, zero_pow hf]
  · rw [WithZeroMulInt.toNNReal_neg_apply _ hx, WithZeroMulInt.toNNReal_neg_apply _ hx,
        ← zpow_natCast,
      ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm]

variable {A B : Type} [Field A] [NumberField A] [Field B] [NumberField B] [Algebra A B]

private def primeSpectrumIdealPrimeSpectrumDef_12 (Q : HeightOneSpectrum (𝓞 B)) : HeightOneSpectrum (𝓞 A) where
  asIdeal := Q.asIdeal.comap (algebraMap (𝓞 A) (𝓞 B))
  isPrime := Ideal.comap_isPrime _ _
  ne_bot := Ideal.IsMaximal.ne_bot_of_isIntegral_int _

private lemma fin_place_eq_of_prime_spectrum_lem (Q : HeightOneSpectrum (𝓞 B)) :
    ∃ m : ℕ, 0 < m ∧ ∀ z : A, FinitePlace.mk Q (algebraMap A B z) =
        FinitePlace.mk (primeSpectrumIdealPrimeSpectrumDef_12 Q) z ^ m := by
  have : Q.asIdeal.LiesOver (primeSpectrumIdealPrimeSpectrumDef_12 (A := A) Q).asIdeal := ⟨rfl⟩
  have hf := Ideal.absNorm_pow_inertiaDeg (primeSpectrumIdealPrimeSpectrumDef_12 (A := A) Q).asIdeal Q.asIdeal
  set f := Q.asIdeal.inertiaDeg (𝓞 A)
  have core_arithmetic_eq_zero_lem_46 : f ≠ 0 := by
    rintro h0
    have := HeightOneSpectrum.one_lt_absNorm Q
    rw [← hf, h0, pow_zero] at this
    exact lt_irrefl _ this
  refine ⟨(primeSpectrumIdealPrimeSpectrumDef_12 (A := A) Q).asIdeal.ramificationIdx' Q.asIdeal * f,
    Nat.mul_pos (Nat.pos_of_ne_zero (Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver
        Q.asIdeal
      (primeSpectrumIdealPrimeSpectrumDef_12 (A := A) Q).ne_bot)) (Nat.pos_of_ne_zero core_arithmetic_eq_zero_lem_46), fun z => ?_⟩
  rw [FinitePlace.mk_apply, FinitePlace.mk_apply, FinitePlace.norm_embedding',
      FinitePlace.norm_embedding',
    ← HeightOneSpectrum.valuation_liesOver (K := A) B (primeSpectrumIdealPrimeSpectrumDef_12 (A := A) Q) Q z, map_pow,
    artin_galois_eq_lem_7222 (HeightOneSpectrum.absNorm_ne_zero (primeSpectrumIdealPrimeSpectrumDef_12 (A := A) Q)) _ core_arithmetic_eq_zero_lem_46
        (by exact_mod_cast hf.symm)]
  push_cast
  ring

private lemma artin_galois_eq_of_fin_place_lem_24 (w w' : FinitePlace A) {m m' : ℕ} (hm : 0 < m) (hm' : 0 < m')
    (h : ∀ z, w z ^ m = w' z ^ m') : w = w' := by
  rw [← FinitePlace.maximalIdeal_inj]
  ext x
  have key (v : FinitePlace A) {n : ℕ} (hn : 0 < n) : x ∈ v.maximalIdeal.asIdeal ↔ v x ^ n < 1 := by
    rw [← FinitePlace.norm_lt_one_iff_mem A, FinitePlace.norm_embedding_eq,
      pow_lt_one_iff_of_nonneg (apply_nonneg v _) hn.ne']
  rw [key w hm, key w' hm', h]

end ArtinGaloisNs406

open ArtinGaloisNs406 in
theorem artin_galois_eq_lem_5252 : ArtinGaloisNs406 := by
  intro A B _ _ _ _ ι
  let : Algebra A B := ι.toAlgebra
  refine ⟨fun W => ?_, fun W w w' ⟨m, hm, h⟩ ⟨m', hm', h'⟩ => artin_galois_eq_of_fin_place_lem_24 w w' hm hm' fun z => ?_,
    fun w => ?_⟩
  · obtain ⟨m, hm, h⟩ := fin_place_eq_of_prime_spectrum_lem (A := A) W.maximalIdeal
    refine ⟨FinitePlace.mk (primeSpectrumIdealPrimeSpectrumDef_12 W.maximalIdeal), m, hm, fun z => ?_⟩
    rw [← h, FinitePlace.mk_maximalIdeal]
    rfl
  · rw [← h, ← h']
  · obtain ⟨π, hπ⟩ := w.maximalIdeal.valuation_exists_uniformizer A
    exact ⟨π, by simp [order, hπ]⟩

end Arithmetic2.RelativeForm

end

namespace Arithmetic2.RelativeForm

open NumberField IsDedekindDomain

namespace WittSubspaceNs118

theorem padic_norm_ideal_eq_of_fin_place_ideal_norm_lem {F : Type} [Field F] [NumberField F] (P : FinitePlace F) (m : ℕ) :
    P (m : F) = ‖FinitePlace.embedding P.maximalIdeal (algebraMap (𝓞 F) F (m : 𝓞 F))‖ := by
  rw [FinitePlace.norm_embedding_eq, map_natCast (algebraMap (𝓞 F) F)]

theorem ideal_norm_ideal_le_of_fin_place_lem {F : Type} [Field F] [NumberField F] (P : FinitePlace F) :
    ∃ q : ℕ, q.Prime ∧ ((q : 𝓞 F) ∈ P.maximalIdeal.asIdeal) ∧
      (∀ m : ℕ, ¬ q ∣ m → (m : 𝓞 F) ∉ P.maximalIdeal.asIdeal) ∧
      q ≤ Ideal.absNorm P.maximalIdeal.asIdeal := by
  set v := P.maximalIdeal
  have : v.asIdeal.IsMaximal := v.isMaximal
  let _ : Field (𝓞 F ⧸ v.asIdeal) := Ideal.Quotient.field _
  let _ := Fintype.ofFinite (𝓞 F ⧸ v.asIdeal)
  obtain ⟨q, hchar, n, hq, hcard⟩ := FiniteField.card' (𝓞 F ⧸ v.asIdeal)
  refine ⟨q, hq, ?_, fun m hm hmem => ?_, ?_⟩
  · rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast]
    exact CharP.cast_eq_zero _ q
  · have h0 := Ideal.Quotient.eq_zero_iff_mem.mpr hmem
    rw [map_natCast, CharP.cast_eq_zero_iff _ q] at h0
    exact hm h0
  · rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card, hcard]
    exact Nat.le_self_pow n.ne_zero q

end WittSubspaceNs118

open WittSubspaceNs118 in
theorem witt_subspace_eq_lem_1266 : WittSubspaceNs118 := by
  intro F _ _ P
  obtain ⟨q, hq, h_mem_hyp_2904, hmem, hle⟩ := ideal_norm_ideal_le_of_fin_place_lem P
  refine ⟨q, hq, ?_, fun m hm => ?_, by exact_mod_cast hle⟩
  · rw [padic_norm_ideal_eq_of_fin_place_ideal_norm_lem]
    exact (FinitePlace.norm_lt_one_iff_mem _ _ _).mpr h_mem_hyp_2904
  · rw [padic_norm_ideal_eq_of_fin_place_ideal_norm_lem]
    exact (FinitePlace.norm_eq_one_iff_notMem _ _ _).mpr (hmem m hm)

end Arithmetic2.RelativeForm

noncomputable section
namespace Arithmetic2.RelativeForm
open NumberField Module Arithmetic2.One Arithmetic2.AllDegreesForm
open AbcStatement (ht logarithmicRadical)

namespace WittSubspaceNs740

theorem finrank_coeff_nat_deg_eq_zero_lem_2 {F : Type} [Field F] [NumberField F] (P : FinitePlace F) (n : ℕ) :
    P (n : F) ≤ 1 := by
  have hna : IsNonarchimedean (fun x : F => P x) := fun x y => FinitePlace.add_le P x y
  exact IsNonarchimedean.apply_natCast_le_one (by simp) (by simp) hna

theorem ideal_norm_ideal_eq_of_fin_place_lem_12 {F : Type} [Field F] [NumberField F] (h_step_hyp_31830 : WittSubspaceNs306)
    (P : FinitePlace F) {z : F}
    (hz : z ≠ 0) (hN : 0 < (Ideal.absNorm P.maximalIdeal.asIdeal : ℝ)) :
    P z * Real.exp (order P z * Real.log (Ideal.absNorm P.maximalIdeal.asIdeal)) = 1 := by
  rw [(h_step_hyp_31830 F P).1 z hz, mul_comm (order P z : ℝ), ← Real.rpow_def_of_pos hN, Real.rpow_intCast,
      zpow_neg]
  exact inv_mul_cancel₀ (zpow_ne_zero _ hN.ne')

theorem witt_subspace_prop_of_prime_lem_6 {k F : Type} [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F]
    (h_step_hyp_31830 : WittSubspaceNs306) (h_step_hyp_37434 : WittSubspaceNs118) (d : ℕ) (x₀ y : F) (e : FinitePlace F → ℤ)
    (P : FinitePlace F) (π : k)
    (hπ : algebraMap k F π ≠ 0) (he : order P (algebraMap k F π) = e P)
    (hA : P y * P (algebraMap k F π) ≤
      (4 * d * 4 ^ d * max 1 (P (d.factorial : F))⁻¹) ^ d * min (P x₀) (P (1 - x₀)))
    (hB : ∀ q : ℕ, q.Prime → d < q → P q < 1 →
      P y * P (algebraMap k F π) ≤ min (P x₀) (P (1 - x₀)) ∧
          (P x₀ = 1 → P y * P (algebraMap k F π) < 1)) :
    P y ≤ Real.exp (idealNormIdealLogDef_4 d x₀ e P) * min (P x₀) (P (1 - x₀)) := by
  obtain ⟨q, hq, h_eq_hyp_1520, -, h_dvd_hyp_110⟩ := h_step_hyp_37434 F P
  set N : ℝ := (Ideal.absNorm P.maximalIdeal.asIdeal : ℝ) with h_step_hyp_57466
  have hN : 0 < N := lt_of_lt_of_le (by exact_mod_cast hq.pos) h_dvd_hyp_110
  set E : ℝ := Real.exp (e P * Real.log N) with h_step_hyp_46612
  have h_eq_hyp_6258 : P (algebraMap k F π) * E = 1 := by
    rw [h_step_hyp_46612, ← he]; exact ideal_norm_ideal_eq_of_fin_place_lem_12 h_step_hyp_31830 P hπ hN
  have hE : 0 < E := Real.exp_pos _
  have hy : P y = P y * P (algebraMap k F π) * E := by rw [mul_assoc, h_eq_hyp_6258, mul_one]
  by_cases h : P (d.factorial : F) = 1
  · have h_diff_hyp_96 : d < q := by
      by_contra h'
      obtain ⟨m, hm⟩ := Nat.dvd_factorial hq.pos (not_lt.1 h')
      have mvpoly_poly_tot_deg_le_lem_206 : P (d.factorial : F) = P q * P m := by rw [hm]; push_cast; exact map_mul P _ _
      have := mul_le_of_le_one_right (apply_nonneg P (q : F)) (finrank_coeff_nat_deg_eq_zero_lem_2 P m)
      linarith
    obtain ⟨h1, h2⟩ := hB q hq h_diff_hyp_96 h_eq_hyp_1520
    by_cases hc : P x₀ = 1 ∧ P (1 - x₀) = 1
    · have hlt := h2 hc.1
      have core_arithmetic_exists_lem_630 : P (y * algebraMap k F π) * N ≤ P 1 :=
        (h_step_hyp_31830 F P).2 _ 1 one_ne_zero (by rw [map_mul, map_one]; exact hlt)
      rw [map_mul, map_one] at core_arithmetic_exists_lem_630
      have h_step_hyp_22378 : Real.exp (idealNormIdealLogDef_4 d x₀ e P) = E * N⁻¹ := by
        simp only [idealNormIdealLogDef_4, h, hc, and_self, ite_true]
        rw [← h_step_hyp_57466, h_step_hyp_46612, ← Real.exp_log (inv_pos.2 hN), ← Real.exp_add, Real.log_inv]
        ring_nf
      rw [h_step_hyp_22378, hc.1, hc.2, min_self, mul_one]
      calc P y = (P y * P (algebraMap k F π) * N) * (E * N⁻¹) := by
              rw [show P y * P (algebraMap k F π) * N * (E * N⁻¹) =
                  P y * P (algebraMap k F π) * E * (N * N⁻¹)
                by ring, mul_inv_cancel₀ hN.ne', mul_one, ← hy]
        _ ≤ 1 * (E * N⁻¹) := mul_le_mul_of_nonneg_right core_arithmetic_exists_lem_630 (by positivity)
        _ = E * N⁻¹ := one_mul _
    · have h_step_hyp_22378 : idealNormIdealLogDef_4 d x₀ e P = e P * Real.log N := by
        simp only [idealNormIdealLogDef_4, h, hc, ite_true, ite_false]; ring
      rw [h_step_hyp_22378, ← h_step_hyp_46612, hy, mul_comm E]
      exact mul_le_mul_of_nonneg_right h1 hE.le
  · have hpos : 0 < P (d.factorial : F) :=
      FinitePlace.pos_iff.2 (Nat.cast_ne_zero.2 d.factorial_ne_zero)
    have hlt : P (d.factorial : F) < 1 := lt_of_le_of_ne (finrank_coeff_nat_deg_eq_zero_lem_2 P _) h
    have hd : 0 < d := by
      rcases Nat.eq_zero_or_pos d with h0 | h0
      · exact absurd (by simp [h0]) h
      · exact h0
    have hmax : max 1 (P (d.factorial : F))⁻¹ = (P (d.factorial : F))⁻¹ :=
      max_eq_right ((one_le_inv₀ hpos).2 hlt.le)
    have h_ne_zero_hyp_1938 : (0 : ℝ) < 4 * d * 4 ^ d := by positivity
    have h_step_hyp_22378 : Real.exp (idealNormIdealLogDef_4 d x₀ e P) =
        E * ((4 * d * 4 ^ d) * (P (d.factorial : F))⁻¹) ^ d := by
      simp only [idealNormIdealLogDef_4, h, ite_false]
      rw [Real.exp_sub, Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log h_ne_zero_hyp_1938,
        Real.exp_log hpos, ← h_step_hyp_57466, h_step_hyp_46612]
      ring
    rw [hmax] at hA
    rw [h_step_hyp_22378, hy, mul_comm E, mul_assoc _ E, mul_comm E, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hA hE.le

end WittSubspaceNs740

open WittSubspaceNs740 in
theorem fin_place_eq_lem_24 : WittSubspaceNs740 := by
  intro h_le_hyp_15198 h_step_hyp_31830 h_step_hyp_37434 h_step_hyp_49530 h_step_hyp_20798 hTS h_finrank_le_hyp_28 k F _ _ _ _ _ d x₀ hd hx0 hx1
  choose w hw using (h_le_hyp_15198 k F (algebraMap k F)).1
  choose π hπ using (h_le_hyp_15198 k F (algebraMap k F)).2.2
  set e : FinitePlace F → ℤ := fun P => order P (algebraMap k F (π (w P)))
  have hU : IsFinPlacePropPred10 k e := fun P => ⟨w P, π (w P), hw P, hπ (w P), rfl⟩
  have hfin := h_finrank_le_hyp_28 k F d x₀ e hx0 hx1 hU
  refine ⟨hfin.toFinset, idealNormIdealLogDef_4 d x₀ e, ?_, ?_, ?_⟩
  · intro P hP
    simpa using hP
  · have h1 := hTS k F d x₀ e hfin.toFinset hx0 hx1 hU
    have h2 := h_step_hyp_20798 k F d x₀ e hfin.toFinset hU
    rw [← Finset.sum_filter_add_sum_filter_not _ (fun P => P (d.factorial : F) = 1)]
    have hsplit : (finrank ℚ F : ℝ) * (logarithmicRadical x₀ + discrFinrankLogDef_4 F + 10 * ((d : ℝ) + 1) ^ 3) =
        finrank ℚ F * (logarithmicRadical x₀ + discrFinrankLogDef_4 F) + finrank ℚ F * (10 * ((d : ℝ) + 1) ^ 3) := by ring
    rw [hsplit]
    exact add_le_add h1 h2
  · intro P w' u c e' h_step_hyp_52242 h_step_hyp_44144 hc hsym
    have hw' : w' = w P := (h_le_hyp_15198 k F (algebraMap k F)).2.1 P w' (w P) h_step_hyp_52242 (hw P)
    subst hw'
    have nat_deg_lt_fld_2 : π (w P) ≠ 0 := by
      intro h0
      have := hπ (w P)
      rw [h0] at this
      simp [order] at this
    obtain ⟨hA, hB⟩ := h_step_hyp_49530 k F d x₀ P (w P) (π (w P)) u c e' hd hx0 hx1 (hw P)
        (hπ (w P)) h_step_hyp_44144 hc hsym
    exact witt_subspace_prop_of_prime_lem_6 h_step_hyp_31830 h_step_hyp_37434 d x₀ (MatrixLinearNs108 x₀ u) e P (π (w P)) ((map_ne_zero _).2 nat_deg_lt_fld_2) rfl hA hB

end Arithmetic2.RelativeForm

end

noncomputable section
namespace Arithmetic2.RelativeForm
open Polynomial NumberField Module Arithmetic2.One

private theorem witt_subspace_eq_lem_2286 {k F : Type} [Field k] [NumberField k] [Field F] [NumberField F]
    [Algebra k F] {d : ℕ}
    (x₀ : F) (π : k) (u : Fin d → k) : MatrixLinearNs108 x₀ (π • u) = algebraMap k F π * MatrixLinearNs108 x₀ u := by
  have hsum : (∑ i, C ((π • u) i) * X ^ (i : ℕ)) = π • ∑ i, C (u i) * X ^ (i : ℕ) := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Pi.smul_apply, smul_eq_mul, C_mul, smul_eq_C_mul, mul_assoc]
  simp only [MatrixLinearNs108]
  rw [hsum, map_smul, map_smul, Algebra.smul_def]
  ring

private theorem polynomial_rings_eq_lem_3566 {k : Type} [Field k] [NumberField k] {d : ℕ} (t u : Fin d → k) (π : k)
    (f : MvPolynomial (Fin d) ℚ) :
    polynomialRingsDef_630 t (π • u) f = π * polynomialRingsDef_630 t u f := by
  simp only [polynomialRingsDef_630, Pi.smul_apply, smul_eq_mul]
  rw [mul_div_assoc', Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun l _ => by ring

private theorem witt_subspace_eq_zero_of_mvpoly_poly_lem_54 {k : Type} [Field k] [NumberField k] {d : ℕ} (t u : Fin d → k)
    (f : MvPolynomial (Fin d) ℚ)
    (h : MvPolynomial.aeval t f = 0) : polynomialRingsDef_630 t u f = 0 := by
  simp only [polynomialRingsDef_630, h, div_zero]

private theorem witt_subspace_prop_of_fin_place_lem_14 {K : Type} [Field K] [NumberField K]
    (v : FinitePlace K) :
    IsNonarchimedean v.1 :=
  fun x y => v.add_le x y

private theorem witt_subspace_le_of_fin_place_lem_104 {K : Type} [Field K] [NumberField K] (v : FinitePlace K)
    (n : ℤ) :
    v (n : K) ≤ 1 :=
  IsNonarchimedean.apply_intCast_le_one (f := v.1) (by simp) (by simp) (fun a => by simp)
    (witt_subspace_prop_of_fin_place_lem_14 v)

theorem witt_subspace_eq_lem_952 : IsWittSubspaceEqPred220 := by
  intro hSB h_step_hyp_31830 k F _ _ _ _ _ d x₀ P w π u c e hd hx0 hx1 h_ideal_hyp_142 hπ h_step_hyp_44144 hc hint
  obtain ⟨m, hm, h_eq_hyp_998⟩ := h_ideal_hyp_142
  have hN1 : (1 : ℝ) < Ideal.absNorm w.maximalIdeal.asIdeal := by
    exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal
  set N : ℝ := ((Ideal.absNorm w.maximalIdeal.asIdeal : ℕ) : ℝ)
  have val_fld_4070 : 0 < N := zero_lt_one.trans hN1
  have h_prod_le_hyp_2 : ∀ z : F, 0 ≤ P z := fun z => P.1.nonneg z
  have h_step_hyp_24090 : ∀ z : k, 0 ≤ w z := fun z => w.1.nonneg z
  have polynomial_rings_eq_lem_5442 : P (MatrixLinearNs108 x₀ u) * P (algebraMap k F π) = P (MatrixLinearNs108 x₀ (π • u)) := by
    rw [witt_subspace_eq_lem_2286, map_mul, mul_comm]
  by_cases nat_deg_lt_fld_2 : π = 0
  · have h0 : P (algebraMap k F π) = 0 := by simp [nat_deg_lt_fld_2]
    simp only [h0, mul_zero]
    have hb : 0 ≤ min (P x₀) (P (1 - x₀)) := le_min (h_prod_le_hyp_2 _) (h_prod_le_hyp_2 _)
    exact ⟨mul_nonneg (pow_nonneg (by positivity) _) hb, fun _ _ _ _ => ⟨hb, fun _ => zero_lt_one⟩⟩
  have h_val_hyp_266 : w π = N⁻¹ := by
    rw [(h_step_hyp_31830 k w).1 π nat_deg_lt_fld_2, hπ, zpow_neg_one]
  obtain ⟨γ, hγ⟩ := h_step_hyp_44144 π
  have hbound : ∀ f ∈ linearRecurrenceDef_122 (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ),
      P.1 (algebraMap k F (polynomialRingsDef_630 (coeffDef_90 k d x₀) (π • u) f)) ≤ 1 := by
    intro f hf
    change P _ ≤ 1
    rw [polynomial_rings_eq_lem_3566, h_eq_hyp_998]
    refine pow_le_one₀ (h_step_hyp_24090 _) ?_
    by_cases ha : MvPolynomial.aeval (coeffDef_90 k d x₀) f = 0
    · simp [witt_subspace_eq_zero_of_mvpoly_poly_lem_54 _ _ _ ha]
    have h := hint f hf ha
    set L := polynomialRingsDef_630 (coeffDef_90 k d x₀) u f
    set o : ℤ := order w ((d.factorial : k) ^ e * MvPolynomial.aeval (coeffDef_90 k d x₀) f)
    have hL : w L ≤ N := by
      calc w L = w ((L - c * o) + c * o) := by rw [sub_add_cancel]
        _ ≤ max (w (L - c * o)) (w (c * o)) := w.add_le _ _
        _ ≤ N := by
          refine max_le (h.trans hN1.le) ?_
          rw [map_mul]
          calc w c * w (o : k) ≤ N * 1 :=
                mul_le_mul hc (witt_subspace_le_of_fin_place_lem_104          w o) (h_step_hyp_24090 _) val_fld_4070.le
            _ = N := mul_one N
    rw [map_mul, h_val_hyp_266]
    calc N⁻¹ * w L ≤ N⁻¹ * N := mul_le_mul_of_nonneg_left hL (inv_nonneg.2 val_fld_4070.le)
      _ = 1 := inv_mul_cancel₀ val_fld_4070.ne'
  obtain ⟨h1, h2⟩ := hSB k F P.1 d x₀ (π • u) γ hd hx0 hx1 hγ
      (Or.inl (witt_subspace_prop_of_fin_place_lem_14 P)) hbound
  refine ⟨by rw [polynomial_rings_eq_lem_5442]; exact h1, fun q hq h_diff_hyp_96 h_eq_hyp_1520 => ?_⟩
  obtain ⟨h_step_hyp_34306, h2b⟩ := h2 q hq h_diff_hyp_96 h_eq_hyp_1520
  refine ⟨by rw [polynomial_rings_eq_lem_5442]; exact h_step_hyp_34306, fun hx => ?_⟩
  rw [polynomial_rings_eq_lem_5442]
  have h_step_hyp_31916 : P (d.factorial : F) = 1 :=
    Arithmetic2.RelativeForm.core_arithmetic_le_lem_3974 F P.1 q d.factorial hq (witt_subspace_prop_of_fin_place_lem_14 P) h_eq_hyp_1520
      (by rw [hq.dvd_factorial, not_le]; exact h_diff_hyp_96)
  have h_step_hyp_62676 : w (d.factorial : k) = 1 := by
    have h := h_eq_hyp_998 (d.factorial : k)
    rw [map_natCast, h_step_hyp_31916] at h
    exact (pow_eq_one_iff_of_nonneg (h_step_hyp_24090 _) hm.ne').1 h.symm
  refine h2b (N ^ m) (π * c) (one_lt_pow₀ hN1 hm.ne') ?_ ?_ hx
  · change P _ ≤ 1
    rw [h_eq_hyp_998, map_mul, h_val_hyp_266]
    refine pow_le_one₀ (mul_nonneg (inv_nonneg.2 val_fld_4070.le) (h_step_hyp_24090 _)) ?_
    calc N⁻¹ * w c ≤ N⁻¹ * N := mul_le_mul_of_nonneg_left hc (inv_nonneg.2 val_fld_4070.le)
      _ = 1 := inv_mul_cancel₀ val_fld_4070.ne'
  intro f hf ha
  have h_step_hyp_30152 : order w ((d.factorial : k) ^ e * MvPolynomial.aeval (coeffDef_90 k d x₀) f) =
      order w (MvPolynomial.aeval (coeffDef_90 k d x₀) f) := by
    have coeff_ne_zero_of_val_lem : (d.factorial : k) ^ e * MvPolynomial.aeval (coeffDef_90 k d x₀) f ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 d.factorial_ne_zero)) ha
    have core_arithmetic_eq_lem_15176 := (h_step_hyp_31830 k w).1 _ coeff_ne_zero_of_val_lem
    rw [map_mul, map_pow, h_step_hyp_62676, one_pow, one_mul, (h_step_hyp_31830 k w).1 _ ha] at core_arithmetic_eq_lem_15176
    have := zpow_right_injective₀ val_fld_4070 hN1.ne' core_arithmetic_eq_lem_15176
    omega
  refine ⟨order w (MvPolynomial.aeval (coeffDef_90 k d x₀) f), ?_, ?_⟩
  · change P _ = _
    rw [h_eq_hyp_998, (h_step_hyp_31830 k w).1 _ ha, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm]
  · change P _ < 1
    have h := hint f hf ha
    rw [polynomial_rings_eq_lem_3566, h_eq_hyp_998, show π * polynomialRingsDef_630 (coeffDef_90 k d x₀) u f -
        π * c * (order w (MvPolynomial.aeval (coeffDef_90 k d x₀) f) : k) =
            π * (polynomialRingsDef_630 (coeffDef_90 k d x₀) u f -
        c * (order w ((d.factorial : k) ^ e * MvPolynomial.aeval (coeffDef_90 k d x₀) f) : k)) by
          rw [h_step_hyp_30152]; ring,
      map_mul, h_val_hyp_266]
    refine pow_lt_one₀ (mul_nonneg (inv_nonneg.2 val_fld_4070.le) (h_step_hyp_24090 _)) ?_ hm.ne'
    calc N⁻¹ * w _ ≤ N⁻¹ * 1 := mul_le_mul_of_nonneg_left h (inv_nonneg.2 val_fld_4070.le)
      _ = N⁻¹ := mul_one _
      _ < 1 := inv_lt_one_of_one_lt₀ hN1

end Arithmetic2.RelativeForm

end
