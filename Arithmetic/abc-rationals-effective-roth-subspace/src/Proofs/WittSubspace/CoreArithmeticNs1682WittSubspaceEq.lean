import Proofs.ArtinGalois.CoreArithmeticNs1682GaloisStruct14

section

noncomputable section

namespace ExplicitBounds.CoreArithmeticNs1682

open NumberField IsDedekindDomain

variable {L : Type} [Field L] [NumberField L]

theorem witt_subspace_eq_lem_1188 (w : WittSubspaceNs940.primeSpectrumDef_62 L) {y y' : L} (hy : y ≠ 0) (hy' : y' ≠ 0) :
    WittSubspaceNs940.IsSubmoduleAbsSubmoduleExistsPred6 w (y * y') = WittSubspaceNs940.IsSubmoduleAbsSubmoduleExistsPred6 w y + WittSubspaceNs940.IsSubmoduleAbsSubmoduleExistsPred6 w y' := by
  unfold WittSubspaceNs940.IsSubmoduleAbsSubmoduleExistsPred6
  rw [map_mul, WithZero.log_mul ((Valuation.ne_zero_iff _).2 hy) ((Valuation.ne_zero_iff _).2 hy')]
  ring

theorem witt_subspace_eq_lem_1392 (w : WittSubspaceNs940.primeSpectrumDef_62 L) {y y' : L} (hy : y ≠ 0) (hy' : y' ≠ 0) :
    WittSubspaceNs940.IsSubmoduleAbsSubmoduleExistsPred6 w (y / y') = WittSubspaceNs940.IsSubmoduleAbsSubmoduleExistsPred6 w y - WittSubspaceNs940.IsSubmoduleAbsSubmoduleExistsPred6 w y' := by
  have h := witt_subspace_eq_lem_1188 w (div_ne_zero hy hy') hy'
  rw [div_mul_cancel₀ y hy'] at h
  omega

theorem artin_galois_eq_lem_18 (w : WittSubspaceNs940.primeSpectrumDef_62 L) (y : L) (n : ℕ) : WittSubspaceNs940.IsSubmoduleAbsSubmoduleExistsPred6 w (y ^ n) = n *
    WittSubspaceNs940.IsSubmoduleAbsSubmoduleExistsPred6 w y := by
  unfold WittSubspaceNs940.IsSubmoduleAbsSubmoduleExistsPred6
  rw [map_pow, WithZero.log_pow]
  ring

theorem artin_galois_eq_lem_102 (w : WittSubspaceNs940.primeSpectrumDef_62 L) (y : L) : WittSubspaceNs940.IsSubmoduleAbsSubmoduleExistsPred6 w (-y) =
    WittSubspaceNs940.IsSubmoduleAbsSubmoduleExistsPred6 w y := by
  unfold WittSubspaceNs940.IsSubmoduleAbsSubmoduleExistsPred6
  rw [Valuation.map_neg]

theorem val_iff_lem_292 (w : WittSubspaceNs940.primeSpectrumDef_62 L) {y : L} (hy : y ≠ 0) :
    (w.valuation L y ≤ 1 ↔ 0 ≤ WittSubspaceNs940.IsSubmoduleAbsSubmoduleExistsPred6 w y) ∧ (w.valuation L y = 1 ↔
        WittSubspaceNs940.IsSubmoduleAbsSubmoduleExistsPred6 w y = 0) := by
  have he := WithZero.exp_log ((Valuation.ne_zero_iff (w.valuation L)).2 hy)
  unfold WittSubspaceNs940.IsSubmoduleAbsSubmoduleExistsPred6
  refine ⟨?_, ⟨fun h ↦ by simp [h], fun h ↦ ?_⟩⟩
  · conv_lhs => rw [← he, ← WithZero.exp_zero, WithZero.exp_le_exp]
    omega
  · rw [← he, show WithZero.log (w.valuation L y) = 0 by omega, WithZero.exp_zero]

private theorem val_eq_lem_34 {w : WittSubspaceNs940.primeSpectrumDef_62 L} {q : ℕ} (hw :
    WittSubspaceNs940.LiesOver2 w q) {u : ℤ}
    (hu : ¬ (q : ℤ) ∣ u) : w.valuation L (u : L) = 1 := by
  rw [show (u : L) = algebraMap (𝓞 L) L (u : 𝓞 L) from (map_intCast _ _).symm,
    HeightOneSpectrum.valuation_eq_one_iff_notMem]
  intro hmem
  obtain ⟨a, b, hab⟩ := (Nat.prime_iff_prime_int.mp hw.1).coprime_iff_not_dvd.2 hu
  have h : ((a * q + b * u : ℤ) : 𝓞 L) ∈ w.asIdeal := by
    push_cast
    exact add_mem (Ideal.mul_mem_left _ _ hw.2) (Ideal.mul_mem_left _ _ hmem)
  rw [hab, Int.cast_one] at h
  exact w.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h)

theorem witt_subspace_ne_zero_lem_256 {w : WittSubspaceNs940.primeSpectrumDef_62 L} {q : ℕ} (hw : WittSubspaceNs940.LiesOver2 w q) : 0 <
    WittSubspaceNs940.IsSubmoduleAbsSubmoduleExistsPred6 w (q : L) := by
  have hlt : w.valuation L (q : L) < 1 := by
    rw [show (q : L) = algebraMap (𝓞 L) L (q : 𝓞 L) from (map_natCast _ _).symm,
      HeightOneSpectrum.valuation_lt_one_iff_mem]
    exact hw.2
  obtain ⟨h1, h2⟩ := val_iff_lem_292 w (Nat.cast_ne_zero.2 hw.1.ne_zero)
  exact (h1.1 hlt.le).lt_of_ne fun h ↦ hlt.ne (h2.2 h.symm)

theorem witt_subspace_eq_zero_lem_222 {w : WittSubspaceNs940.primeSpectrumDef_62 L} {q : ℕ} (hw : WittSubspaceNs940.LiesOver2 w q)
    {m : ℕ} (hm : ¬ q ∣ m) :
    WittSubspaceNs940.IsSubmoduleAbsSubmoduleExistsPred6 w (m : L) = 0 := by
  have hm0 : (m : L) ≠ 0 := Nat.cast_ne_zero.2 (by rintro rfl; exact hm (dvd_zero q))
  refine (val_iff_lem_292 w hm0).2.1 ?_
  exact_mod_cast val_eq_lem_34 hw (u := m) (by exact_mod_cast hm)

theorem padic_val_eq_lem_18 {w : WittSubspaceNs940.primeSpectrumDef_62 L} {q : ℕ} (hw : WittSubspaceNs940.LiesOver2 w q) {n : ℕ}
    (hn : n ≠ 0) :
    WittSubspaceNs940.IsSubmoduleAbsSubmoduleExistsPred6 w (n : L) = padicValNat q n * WittSubspaceNs940.IsSubmoduleAbsSubmoduleExistsPred6 w (q : L) := by
  have h_dvd_hyp_104 : ¬ q ∣ n / q ^ n.factorization q :=
    hw.1.coprime_iff_not_dvd.1 (Nat.coprime_ordCompl hw.1 hn)
  have hm0 : ((n / q ^ n.factorization q : ℕ) : L) ≠ 0 :=
    Nat.cast_ne_zero.2 fun h ↦ h_dvd_hyp_104 (h ▸ dvd_zero q)
  have polynomial_rings_eq_lem_1442 : (q : L) ≠ 0 := Nat.cast_ne_zero.2 hw.1.ne_zero
  conv_lhs => rw [← Nat.ordProj_mul_ordCompl_eq_self n q]
  rw [Nat.cast_mul, Nat.cast_pow, witt_subspace_eq_lem_1188 w (pow_ne_zero _ polynomial_rings_eq_lem_1442) hm0, artin_galois_eq_lem_18,
    witt_subspace_eq_zero_lem_222 hw h_dvd_hyp_104, Nat.factorization_def n hw.1, add_zero]

theorem padic_val_eq_lem_4 {w : WittSubspaceNs940.primeSpectrumDef_62 L} {q : ℕ} (hw : WittSubspaceNs940.LiesOver2 w q) {m : ℤ}
    (hm : m ≠ 0) :
    WittSubspaceNs940.IsSubmoduleAbsSubmoduleExistsPred6 w (m : L) = padicValInt q m * WittSubspaceNs940.IsSubmoduleAbsSubmoduleExistsPred6 w (q : L) := by
  have key : WittSubspaceNs940.IsSubmoduleAbsSubmoduleExistsPred6 w (m : L) = WittSubspaceNs940.IsSubmoduleAbsSubmoduleExistsPred6 w (m.natAbs : L) := by
    rcases Int.natAbs_eq m with h | h <;> conv_lhs => rw [h]
    · rw [Int.cast_natCast]
    · rw [Int.cast_neg, Int.cast_natCast, artin_galois_eq_lem_102]
  rw [key, padic_val_eq_lem_18 hw (Int.natAbs_ne_zero.2 hm)]
  rfl

theorem padic_val_eq_lem_6 {w : WittSubspaceNs940.primeSpectrumDef_62 L} {q : ℕ} (hw : WittSubspaceNs940.LiesOver2 w q) {a : ℚ}
    (ha : a ≠ 0) :
    WittSubspaceNs940.IsSubmoduleAbsSubmoduleExistsPred6 w (a : L) = padicValRat q a * WittSubspaceNs940.IsSubmoduleAbsSubmoduleExistsPred6 w (q : L) := by
  have hnum : a.num ≠ 0 := Rat.num_ne_zero.2 ha
  rw [Rat.cast_def, witt_subspace_eq_lem_1392 w (Int.cast_ne_zero.2 hnum) (Nat.cast_ne_zero.2 a.den_nz),
    padic_val_eq_lem_4 hw hnum, padic_val_eq_lem_18 hw a.den_nz, padicValRat]
  ring

theorem val_le_of_prime_spectrum_lem_26 (w : WittSubspaceNs940.primeSpectrumDef_62 L) {x : L} (hx : IsIntegral ℤ x) :
    w.valuation L x ≤ 1 :=
  w.valuation_le_one (⟨x, hx⟩ : 𝓞 L)

theorem witt_subspace_lt_lem_106 : PadicValValStruct := by
  intro L _ _ w q hw
  have hq : (0 : ℝ) < WittSubspaceNs940.IsSubmoduleAbsSubmoduleExistsPred6 w (q : L) := Int.cast_pos.2 (witt_subspace_ne_zero_lem_256 hw)
  refine ⟨fun a ha ↦ ?_, fun y y' hy hy' ↦ ?_, fun y hy ↦ ?_⟩
  · rw [WittSubspaceNs940.wittSubspaceDef_478, padic_val_eq_lem_6 hw ha, Int.cast_mul, mul_div_assoc, div_self
      hq.ne', mul_one]
  · rw [WittSubspaceNs940.wittSubspaceDef_478, WittSubspaceNs940.wittSubspaceDef_478, WittSubspaceNs940.wittSubspaceDef_478,
      witt_subspace_eq_lem_1188 w hy hy', Int.cast_add, add_div]
  · obtain ⟨h1, h2⟩ := val_iff_lem_292 w hy
    rw [h1, h2, WittSubspaceNs940.wittSubspaceDef_478, le_div_iff₀ hq, zero_mul, div_eq_zero_iff, or_iff_left
        hq.ne']
    constructor <;> norm_cast

theorem witt_subspace_ne_zero_lem_268 : PadicValAbsStruct2 := by
  intro L _ _ w q v y y' hw core_arithmetic_eq_lem_15176 hyy' hy hy'
  have abs_sum_le_lem_246 : (v : L) ≠ 0 := Int.cast_ne_zero.2 core_arithmetic_eq_lem_15176
  have hy0 := left_ne_zero_of_mul_eq_one hyy'
  have h_ne_zero_hyp_1612 := right_ne_zero_of_mul_eq_one hyy'
  have hint : ∀ z : L, z ≠ 0 → IsIntegral ℤ ((v : L) * z) → 0 ≤ WittSubspaceNs940.IsSubmoduleAbsSubmoduleExistsPred6 w (v : L) +
      WittSubspaceNs940.IsSubmoduleAbsSubmoduleExistsPred6 w z :=
    fun z hz h ↦ witt_subspace_eq_lem_1188 w abs_sum_le_lem_246 hz ▸
      (val_iff_lem_292 w (mul_ne_zero abs_sum_le_lem_246 hz)).1.1
        (val_le_of_prime_spectrum_lem_26 w h)
  have h1 := hint y hy0 hy
  have h2 := hint y' h_ne_zero_hyp_1612 hy'
  have h3 : WittSubspaceNs940.IsSubmoduleAbsSubmoduleExistsPred6 w y + WittSubspaceNs940.IsSubmoduleAbsSubmoduleExistsPred6 w y' = 0 := by
    rw [← witt_subspace_eq_lem_1188 w hy0 h_ne_zero_hyp_1612, hyy']
    simp [WittSubspaceNs940.IsSubmoduleAbsSubmoduleExistsPred6]
  rw [padic_val_eq_lem_4 hw core_arithmetic_eq_lem_15176] at h1 h2
  have IsConvexMeasureExistsPred82 : |WittSubspaceNs940.IsSubmoduleAbsSubmoduleExistsPred6 w y| ≤ (padicValInt q v : ℤ) * WittSubspaceNs940.IsSubmoduleAbsSubmoduleExistsPred6 w (q : L) :=
    abs_le.2 ⟨by linarith, by linarith⟩
  have hq : (0 : ℝ) < WittSubspaceNs940.IsSubmoduleAbsSubmoduleExistsPred6 w (q : L) := Int.cast_pos.2 (witt_subspace_ne_zero_lem_256 hw)
  rw [WittSubspaceNs940.wittSubspaceDef_478, abs_div, abs_of_pos hq, div_le_iff₀ hq]
  exact_mod_cast IsConvexMeasureExistsPred82

end ExplicitBounds.CoreArithmeticNs1682
