module
public import Proofs.ArtinGalois.LocTensorLiouvilleUltra
public import Proofs.WittSubspace.LocEqCoprime4

@[expose] public section

noncomputable section
namespace Arithmetic2.WittSubspaceWeightNs10.Loc
open NumberField IsDedekindDomain Arithmetic2.WittSubspaceWeightNs10.Core

variable {L : Type} [Field L] [NumberField L]

theorem witt_subspace_le_lem_872 {c : WithZero (Multiplicative ℤ)} (hc : c ≤ 1) {k l : ℕ}
    (h : l ≤ k) : c ^ k ≤ c ^ l := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pow_add]
  exact mul_le_of_le_one_right' (pow_le_one' hc d)

theorem witt_subspace_eq_zero_lem_58 {x c : WithZero (Multiplicative ℤ)} (hc : c < 1)
    (h : ∀ a : ℕ, x ≤ c ^ a) : x = 0 := by
  by_contra hx
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact hx (le_antisymm (by simpa using h 1) zero_le')
  have hl : WithZero.log c < 0 := by
    rw [← WithZero.exp_lt_exp, WithZero.exp_log hc0, WithZero.exp_zero]
    exact hc
  obtain ⟨a, h_step_hyp_7092⟩ : ∃ a : ℕ, a = (-WithZero.log x).toNat + 1 := ⟨_, rfl⟩
  have ha := h a
  rw [← WithZero.exp_log hx, ← WithZero.exp_log hc0, ← WithZero.exp_nsmul, WithZero.exp_le_exp,
    nsmul_eq_mul] at ha
  have hb : (a : ℤ) * WithZero.log c ≤ -(a : ℤ) := by nlinarith
  omega

theorem val_le_lem_128 (w : CoreArithmeticInjNs2 L) (k : ℕ) : w.valuation L (k : L) ≤ 1 := by
  rw [← map_natCast (algebraMap (𝓞 L) L) k]
  exact HeightOneSpectrum.valuation_le_one (K := L) w _

theorem artin_galois_eq_of_prime_spectrum_ideal_lem_12 (w : CoreArithmeticInjNs2 L) {z : L} (hz : w.valuation L z ≤ 1) :
    ∃ s x : 𝓞 L, s ∉ w.asIdeal ∧ algebraMap (𝓞 L) L s * z = algebraMap (𝓞 L) L x := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 L) z
  have polynomial_rings_eq_lem_496 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have hbL : algebraMap (𝓞 L) L b ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 L) L)).2 polynomial_rings_eq_lem_496
  have hvb : w.intValuation b ≠ 0 := by
    rw [← HeightOneSpectrum.valuation_of_algebraMap (K := L)]
    exact (Valuation.ne_zero_iff _).2 hbL
  have diff_on_diff_exists_lem_8 : WithZero.log (w.intValuation b) ≤ 0 := by
    rw [← WithZero.exp_le_exp, WithZero.exp_log hvb, WithZero.exp_zero]
    exact w.intValuation_le_one b
  set k : ℕ := (-WithZero.log (w.intValuation b)).toNat with h_step_hyp_5224
  have hk : w.intValuation b = WithZero.exp (-(k : ℤ)) := by
    have e : -(k : ℤ) = WithZero.log (w.intValuation b) := by omega
    rw [e, WithZero.exp_log hvb]
  have h_le_hyp_774 : b ∈ w.asIdeal ^ k := (w.intValuation_le_pow_iff_mem b k).1 hk.le
  have h_ideal_hyp_152 : b ∉ w.asIdeal ^ (k + 1) := by
    intro h
    have h2 := (w.intValuation_le_pow_iff_mem b (k + 1)).2 h
    rw [hk, WithZero.exp_le_exp] at h2
    omega
  have hak : a ∈ w.asIdeal ^ k := by
    apply (w.intValuation_le_pow_iff_mem a k).1
    have e : algebraMap (𝓞 L) L a = algebraMap (𝓞 L) L a / algebraMap (𝓞 L) L b * algebraMap (𝓞 L) L b :=
      (div_mul_cancel₀ _ hbL).symm
    have h3 : w.valuation L (algebraMap (𝓞 L) L a) ≤ w.valuation L (algebraMap (𝓞 L) L b) := by
      rw [e, map_mul]
      exact mul_le_of_le_one_left' hz
    rw [HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.valuation_of_algebraMap] at h3
    exact h3.trans hk.le
  obtain ⟨J, matrix_eq_zero_lem_168⟩ : w.asIdeal ^ k ∣ Ideal.span {b} :=
    Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem _).2 h_le_hyp_774)
  have h_lt_hyp_1398 : ¬ J ≤ w.asIdeal := by
    intro hle
    apply h_ideal_hyp_152
    have h4 : Ideal.span {b} ≤ w.asIdeal ^ (k + 1) := by
      rw [matrix_eq_zero_lem_168, pow_succ]
      exact Ideal.mul_mono_right hle
    exact (Ideal.span_singleton_le_iff_mem _).1 h4
  obtain ⟨s, h_le_hyp_5314, h_step_hyp_14074⟩ := SetLike.not_le_iff_exists.1 h_lt_hyp_1398
  have hmem : a * s ∈ Ideal.span {b} := by
    rw [matrix_eq_zero_lem_168]
    exact Ideal.mul_mem_mul hak h_le_hyp_5314
  obtain ⟨x, hx⟩ := Ideal.mem_span_singleton'.1 hmem
  refine ⟨s, x, h_step_hyp_14074, ?_⟩
  rw [← mul_div_assoc, div_eq_iff hbL, ← map_mul, ← map_mul, mul_comm s a, ← hx]

theorem witt_subspace_eq_lem_96 (γ : L ≃ₐ[ℚ] L) (x : L) :
    (γ.toLinearMap - 1 : Module.End ℚ L) x = γ x - x := by
  simp

theorem val_le_lem_308 (w : CoreArithmeticInjNs2 L) (γ : L ≃ₐ[ℚ] L) {c : WithZero (Multiplicative ℤ)}
    (hc : c < 1) (h : ∀ y : 𝓞 L, w.valuation L (γ (algebraMap (𝓞 L) L y) - algebraMap (𝓞 L) L y) ≤ c)
    {z : L} (hz : w.valuation L z ≤ 1) : w.valuation L (γ z - z) ≤ c := by
  obtain ⟨s, x, hs, log_height_finrank_log_le_lem_8⟩ := artin_galois_eq_of_prime_spectrum_ideal_lem_12 w hz
  set S := algebraMap (𝓞 L) L s with hS
  set X := algebraMap (𝓞 L) L x with hX
  have h_mem_hyp_2832 : w.valuation L S = 1 := (HeightOneSpectrum.valuation_eq_one_iff_notMem (K := L) w (r := s)).2 hs
  have h_val_hyp_216 : w.valuation L (γ S) = 1 := by
    rw [← h_mem_hyp_2832]
    apply Valuation.map_eq_of_sub_lt
    rw [h_mem_hyp_2832]
    exact (h s).trans_lt hc
  have hS0 : S ≠ 0 := (Valuation.ne_zero_iff _).1 (by rw [h_mem_hyp_2832]; exact one_ne_zero)
  have h_ne_zero_hyp_1170 : γ S ≠ 0 := (Valuation.ne_zero_iff _).1 (by rw [h_val_hyp_216]; exact one_ne_zero)
  have h_eq_hyp_6500 : z = X / S := by
    rw [eq_div_iff hS0, mul_comm]
    exact log_height_finrank_log_le_lem_8
  have key : (γ z - z) * (S * γ S) = (γ X - X) * S - X * (γ S - S) := by
    rw [h_eq_hyp_6500, map_div₀]
    field_simp
    ring
  have core_arithmetic_eq_lem_15176 : w.valuation L (γ z - z) = w.valuation L ((γ X - X) * S - X * (γ S - S)) := by
    rw [← key, map_mul, map_mul, h_mem_hyp_2832, h_val_hyp_216, mul_one, mul_one]
  rw [core_arithmetic_eq_lem_15176]
  apply Valuation.map_sub_le
  · rw [map_mul, h_mem_hyp_2832, mul_one]
    exact h x
  · rw [map_mul]
    exact (mul_le_of_le_one_left' (HeightOneSpectrum.valuation_le_one (K := L) w x)).trans (h s)

theorem val_le_lem_46 (w : CoreArithmeticInjNs2 L) {q : ℕ} (hw : Over w q) (γ : L ≃ₐ[ℚ] L) {a : ℕ}
    (h : ∀ z : L, w.valuation L z ≤ 1 → w.valuation L (γ z - z) ≤ w.valuation L (q : L) ^ a)
    (k : ℕ) {z : L} (hz : w.valuation L z ≤ 1) :
    w.valuation L (((γ.toLinearMap - 1 : Module.End ℚ L) ^ k) z) ≤ w.valuation L (q : L) ^ (k * a) := by
  induction k with
  | zero => simpa using hz
  | succ k ih =>
    have polynomial_rings_eq_lem_1442 : (q : L) ≠ 0 := Nat.cast_ne_zero.2 hw.1.ne_zero
    set x := ((γ.toLinearMap - 1 : Module.End ℚ L) ^ k) z with hx
    set Q : L := (q : L) ^ (k * a) with hQ
    have h_ne_zero_hyp_604 : Q ≠ 0 := pow_ne_zero _ polynomial_rings_eq_lem_1442
    have h_step_hyp_46874 : w.valuation L Q = w.valuation L (q : L) ^ (k * a) := map_pow _ _ _
    have h_val_ne_zero_hyp_14 : w.valuation L Q ≠ 0 := (Valuation.ne_zero_iff _).2 h_ne_zero_hyp_604
    have hu : w.valuation L (x / Q) ≤ 1 := by
      rw [map_div₀, div_eq_mul_inv, ← mul_inv_cancel₀ h_val_ne_zero_hyp_14]
      have hxv := ih
      rw [h_step_hyp_46874] at h_val_ne_zero_hyp_14 ⊢
      gcongr
    have h_step_hyp_2086 : γ Q = Q := by simp [hQ]
    have h_step_hyp_14206 : γ x - x = Q * (γ (x / Q) - x / Q) := by
      rw [map_div₀, h_step_hyp_2086]
      field_simp
    rw [pow_succ', Module.End.mul_apply, witt_subspace_eq_lem_96, h_step_hyp_14206, map_mul, h_step_hyp_46874, Nat.succ_mul, pow_add]
    gcongr
    exact h _ hu

theorem sum_mem_lem_38 (γ : L ≃ₐ[ℚ] L) {n : ℕ} (hn : γ ^ n = 1) (y : L) :
    ∑ j ∈ Finset.range (n + 1), n.choose j • ((γ.toLinearMap - 1 : Module.End ℚ L) ^ j) y = y := by
  have deriv_coeff_nat_deg_le_lem_6 : ∀ k : ℕ, (γ.toLinearMap : Module.End ℚ L) ^ k = (γ ^ k).toLinearMap := by
    intro k
    induction k with
    | zero => ext x; simp
    | succ k ih => ext x; rw [pow_succ, Module.End.mul_apply, ih, pow_succ]; simp
  have h1 : ((γ.toLinearMap - 1 : Module.End ℚ L) + 1) ^ n = 1 := by
    rw [sub_add_cancel, deriv_coeff_nat_deg_le_lem_6, hn]
    ext x
    simp
  rw [(Commute.one_right (γ.toLinearMap - 1 : Module.End ℚ L)).add_pow n] at h1
  have h2 := LinearMap.congr_fun h1 y
  have h3 : ∀ j : ℕ, ((γ.toLinearMap - 1 : Module.End ℚ L) ^ j) ((n.choose j : L) * y) =
      (n.choose j : L) * ((γ.toLinearMap - 1 : Module.End ℚ L) ^ j) y := fun j => by
    rw [← nsmul_eq_mul, map_nsmul, nsmul_eq_mul]
  simpa [LinearMap.sum_apply, Module.End.natCast_apply, h3] using h2

theorem val_le_of_padic_val_card_lem (w : CoreArithmeticInjNs2 L) {q : ℕ} (hw : Over w q) (γ : L ≃ₐ[ℚ] L) {a : ℕ}
    (ha : padicValNat q (Nat.card (L ≃ₐ[ℚ] L)) + 1 ≤ a)
    (h : ∀ z : L, w.valuation L z ≤ 1 → w.valuation L (γ z - z) ≤ w.valuation L (q : L) ^ a)
    {z : L} (hz : w.valuation L z ≤ 1) : w.valuation L (γ z - z) ≤ w.valuation L (q : L) ^ (a + 1) := by
  set n := Nat.card (L ≃ₐ[ℚ] L) with hn
  set c := w.valuation L (q : L) with h_step_hyp_53444
  set δ : Module.End ℚ L := γ.toLinearMap - 1 with hδ
  have polynomial_rings_eq_lem_1442 : (q : L) ≠ 0 := Nat.cast_ne_zero.2 hw.1.ne_zero
  have hc0 : c ≠ 0 := (Valuation.ne_zero_iff _).2 polynomial_rings_eq_lem_1442
  have hc1 : c ≤ 1 := val_le_lem_128 w q
  have core_arithmetic_le_lem_1142 : n ≠ 0 := Nat.card_pos.ne'
  obtain ⟨n', hn'⟩ := Nat.exists_eq_succ_of_ne_zero core_arithmetic_le_lem_1142
  have coreArithmeticDef_2274 := sum_mem_lem_38 γ (pow_card_eq_one' (G := L ≃ₐ[ℚ] L)) z
  rw [← hn, hn', Finset.sum_range_succ', Finset.sum_range_succ'] at coreArithmeticDef_2274
  simp only [Nat.choose_zero_right, pow_zero, Module.End.one_apply, one_smul, zero_add, pow_one,
    Nat.choose_one_right] at coreArithmeticDef_2274
  rw [← hn'] at coreArithmeticDef_2274
  have hnd : n • δ z = -∑ j ∈ Finset.range n', n.choose (j + 1 + 1) • (δ ^ (j + 1 + 1)) z := by
    rw [hδ]
    linear_combination coreArithmeticDef_2274
  have h_step_hyp_35234 : w.valuation L (∑ j ∈ Finset.range n', n.choose (j + 1 + 1) • (δ ^ (j + 1 + 1)) z) ≤
      c ^ (2 * a) := by
    apply Valuation.map_sum_le
    intro j _
    rw [nsmul_eq_mul, map_mul]
    refine (mul_le_of_le_one_left' (val_le_lem_128 w _)).trans ?_
    refine (val_le_lem_46 w hw γ h (j + 1 + 1) hz).trans ?_
    exact witt_subspace_le_lem_872 hc1 (by nlinarith)
  have hm : w.valuation L (n : L) = c ^ padicValNat q n := padic_val_val_eq_lem_8 hw core_arithmetic_le_lem_1142
  have h3 : c ^ padicValNat q n * w.valuation L (δ z) ≤ c ^ padicValNat q n * c ^ (a + 1) := by
    have e : c ^ padicValNat q n * w.valuation L (δ z) =
        w.valuation L (∑ j ∈ Finset.range n', n.choose (j + 1 + 1) • (δ ^ (j + 1 + 1)) z) := by
      rw [← hm, ← map_mul, ← nsmul_eq_mul, hnd, Valuation.map_neg]
    rw [e, ← pow_add]
    exact h_step_hyp_35234.trans (witt_subspace_le_lem_872 hc1 (by omega))
  have abs_eq_lem_1044 : c ^ padicValNat q n ≠ 0 := pow_ne_zero _ hc0
  have h4 : w.valuation L (δ z) ≤ c ^ (a + 1) :=
    calc w.valuation L (δ z) = (c ^ padicValNat q n)⁻¹ * (c ^ padicValNat q n * w.valuation L (δ z)) := by
          rw [inv_mul_cancel_left₀ abs_eq_lem_1044]
      _ ≤ (c ^ padicValNat q n)⁻¹ * (c ^ padicValNat q n * c ^ (a + 1)) := by gcongr
      _ = c ^ (a + 1) := inv_mul_cancel_left₀ abs_eq_lem_1044 _
  rw [hδ, witt_subspace_eq_lem_96] at h4
  exact h4

end Arithmetic2.WittSubspaceWeightNs10.Loc

open NumberField IsDedekindDomain Arithmetic2.WittSubspaceWeightNs10.Core Arithmetic2.WittSubspaceWeightNs10.Loc in
theorem Arithmetic2.WittSubspaceWeightNs10.Loc.witt_subspace_eq_lem_634 : Arithmetic2.WittSubspaceWeightNs10.Loc.PadicValGaloisCardStruct := by
  intro L _ _ _ w q γ hw hγ
  by_contra hcon
  push_neg at hcon
  apply hγ
  set m := padicValNat q (Nat.card (L ≃ₐ[ℚ] L))
  set c := w.valuation L (q : L) with h_step_hyp_53444
  have hc1 : c < 1 := by
    rw [h_step_hyp_53444, ← map_natCast (algebraMap (𝓞 L) L) q]
    exact (w.valuation_lt_one_iff_mem (q : 𝓞 L)).2 hw.2
  have h0 : ∀ y : 𝓞 L, w.valuation L (γ (algebraMap (𝓞 L) L y) - algebraMap (𝓞 L) L y) ≤ c ^ (m + 1) := by
    intro y
    have hy := hcon (algebraMap (𝓞 L) L y) (RingOfIntegers.isIntegral_coe y)
    unfold ArtinGaloisNs3068 at hy
    rwa [← Nat.cast_succ, zpow_natCast, map_pow] at hy
  have abs_eq_lem_1044 : c ^ (m + 1) < 1 :=
    (witt_subspace_le_lem_872 hc1.le (Nat.le_add_left 1 m)).trans_lt (by rwa [pow_one])
  have core_arithmetic_eq_lem_7230 : ∀ a, m + 1 ≤ a → ∀ z : L, w.valuation L z ≤ 1 → w.valuation L (γ z - z) ≤ c ^ a := by
    intro a ha
    induction a, ha using Nat.le_induction with
    | base => exact fun z hz => val_le_lem_308 w γ abs_eq_lem_1044 h0 hz
    | succ a ha ih => exact fun z hz => val_le_of_padic_val_card_lem w hw γ ha ih hz
  have hfix : ∀ y : 𝓞 L, γ (algebraMap (𝓞 L) L y) = algebraMap (𝓞 L) L y := by
    intro y
    have core_arithmetic_eq_lem_15176 : w.valuation L (γ (algebraMap (𝓞 L) L y) - algebraMap (𝓞 L) L y) = 0 := by
      refine witt_subspace_eq_zero_lem_58 hc1 fun a => ?_
      refine (core_arithmetic_eq_lem_7230 (a + (m + 1)) (Nat.le_add_left _ _) _
        (HeightOneSpectrum.valuation_le_one (K := L) w y)).trans ?_
      exact witt_subspace_le_lem_872 hc1.le (Nat.le_add_right _ _)
    exact sub_eq_zero.1 ((Valuation.zero_iff _).1 core_arithmetic_eq_lem_15176)
  ext z
  obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 L) z
  rw [map_div₀, hfix, hfix, AlgEquiv.one_apply]
