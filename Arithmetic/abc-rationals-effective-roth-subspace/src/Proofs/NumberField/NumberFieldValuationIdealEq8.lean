import Proofs.Galois.GaloisNumberFieldLog

section

noncomputable section

namespace aux_sym_4781.AuxNs2868

open NumberField IsDedekindDomain

variable {L : Type} [Field L] [NumberField L]

theorem aux_sym_3881 (w : aux_sym_8528.numberFieldDef_206 L) {y y' : L} (hy : y ≠ 0) (hy' : y' ≠ 0) :
    aux_sym_8528.aux_sym_5622 w (y * y') = aux_sym_8528.aux_sym_5622 w y + aux_sym_8528.aux_sym_5622 w y' := by
  unfold aux_sym_8528.aux_sym_5622
  rw [map_mul, WithZero.log_mul ((Valuation.ne_zero_iff _).2 hy) ((Valuation.ne_zero_iff _).2 hy')]
  ring

theorem aux_eq_lem_6547 (w : aux_sym_8528.numberFieldDef_206 L) {y y' : L} (hy : y ≠ 0) (hy' : y' ≠ 0) :
    aux_sym_8528.aux_sym_5622 w (y / y') = aux_sym_8528.aux_sym_5622 w y - aux_sym_8528.aux_sym_5622 w y' := by
  have h := aux_sym_3881 w (div_ne_zero hy hy') hy'
  rw [div_mul_cancel₀ y hy'] at h
  omega

theorem aux_lem_108 (w : aux_sym_8528.numberFieldDef_206 L) (y : L) (n : ℕ) : aux_sym_8528.aux_sym_5622 w (y ^ n) = n *
    aux_sym_8528.aux_sym_5622 w y := by
  unfold aux_sym_8528.aux_sym_5622
  rw [map_pow, WithZero.log_pow]
  ring

theorem aux_sym_285 (w : aux_sym_8528.numberFieldDef_206 L) (y : L) : aux_sym_8528.aux_sym_5622 w (-y) =
    aux_sym_8528.aux_sym_5622 w y := by
  unfold aux_sym_8528.aux_sym_5622
  rw [Valuation.map_neg]

theorem aux_iff_lem_1200 (w : aux_sym_8528.numberFieldDef_206 L) {y : L} (hy : y ≠ 0) :
    (w.valuation L y ≤ 1 ↔ 0 ≤ aux_sym_8528.aux_sym_5622 w y) ∧ (w.valuation L y = 1 ↔
        aux_sym_8528.aux_sym_5622 w y = 0) := by
  have he := WithZero.exp_log ((Valuation.ne_zero_iff (w.valuation L)).2 hy)
  unfold aux_sym_8528.aux_sym_5622
  refine ⟨?_, ⟨fun h ↦ by simp [h], fun h ↦ ?_⟩⟩
  · conv_lhs => rw [← he, ← WithZero.exp_zero, WithZero.exp_le_exp]
    omega
  · rw [← he, show WithZero.log (w.valuation L y) = 0 by omega, WithZero.exp_zero]

private theorem aux_eq_lem_1352 {w : aux_sym_8528.numberFieldDef_206 L} {q : ℕ} (hw :
    aux_sym_8528.auxDef_100 w q) {u : ℤ}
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

theorem aux_lem_27630 {w : aux_sym_8528.numberFieldDef_206 L} {q : ℕ} (hw : aux_sym_8528.auxDef_100 w q) : 0 <
    aux_sym_8528.aux_sym_5622 w (q : L) := by
  have hlt : w.valuation L (q : L) < 1 := by
    rw [show (q : L) = algebraMap (𝓞 L) L (q : 𝓞 L) from (map_natCast _ _).symm,
      HeightOneSpectrum.valuation_lt_one_iff_mem]
    exact hw.2
  obtain ⟨h1, h2⟩ := aux_iff_lem_1200 w (Nat.cast_ne_zero.2 hw.1.ne_zero)
  exact (h1.1 hlt.le).lt_of_ne fun h ↦ hlt.ne (h2.2 h.symm)

theorem aux_eq_zero_lem_1744 {w : aux_sym_8528.numberFieldDef_206 L} {q : ℕ} (hw : aux_sym_8528.auxDef_100 w q)
    {m : ℕ} (hm : ¬ q ∣ m) :
    aux_sym_8528.aux_sym_5622 w (m : L) = 0 := by
  have hm0 : (m : L) ≠ 0 := Nat.cast_ne_zero.2 (by rintro rfl; exact hm (dvd_zero q))
  refine (aux_iff_lem_1200 w hm0).2.1 ?_
  exact_mod_cast aux_eq_lem_1352 hw (u := m) (by exact_mod_cast hm)

theorem aux_eq_lem_7705 {w : aux_sym_8528.numberFieldDef_206 L} {q : ℕ} (hw : aux_sym_8528.auxDef_100 w q) {n : ℕ}
    (hn : n ≠ 0) :
    aux_sym_8528.aux_sym_5622 w (n : L) = padicValNat q n * aux_sym_8528.aux_sym_5622 w (q : L) := by
  have h_step_22107 : ¬ q ∣ n / q ^ n.factorization q :=
    hw.1.coprime_iff_not_dvd.1 (Nat.coprime_ordCompl hw.1 hn)
  have hm0 : ((n / q ^ n.factorization q : ℕ) : L) ≠ 0 :=
    Nat.cast_ne_zero.2 fun h ↦ h_step_22107 (h ▸ dvd_zero q)
  have aux_sym_2439 : (q : L) ≠ 0 := Nat.cast_ne_zero.2 hw.1.ne_zero
  conv_lhs => rw [← Nat.ordProj_mul_ordCompl_eq_self n q]
  rw [Nat.cast_mul, Nat.cast_pow, aux_sym_3881 w (pow_ne_zero _ aux_sym_2439) hm0, aux_lem_108,
    aux_eq_zero_lem_1744 hw h_step_22107, Nat.factorization_def n hw.1, add_zero]

theorem aux_eq_lem_2053 {w : aux_sym_8528.numberFieldDef_206 L} {q : ℕ} (hw : aux_sym_8528.auxDef_100 w q) {m : ℤ}
    (hm : m ≠ 0) :
    aux_sym_8528.aux_sym_5622 w (m : L) = padicValInt q m * aux_sym_8528.aux_sym_5622 w (q : L) := by
  have key : aux_sym_8528.aux_sym_5622 w (m : L) = aux_sym_8528.aux_sym_5622 w (m.natAbs : L) := by
    rcases Int.natAbs_eq m with h | h <;> conv_lhs => rw [h]
    · rw [Int.cast_natCast]
    · rw [Int.cast_neg, Int.cast_natCast, aux_sym_285]
  rw [key, aux_eq_lem_7705 hw (Int.natAbs_ne_zero.2 hm)]
  rfl

theorem aux_eq_lem_2671 {w : aux_sym_8528.numberFieldDef_206 L} {q : ℕ} (hw : aux_sym_8528.auxDef_100 w q) {a : ℚ}
    (ha : a ≠ 0) :
    aux_sym_8528.aux_sym_5622 w (a : L) = padicValRat q a * aux_sym_8528.aux_sym_5622 w (q : L) := by
  have hnum : a.num ≠ 0 := Rat.num_ne_zero.2 ha
  rw [Rat.cast_def, aux_eq_lem_6547 w (Int.cast_ne_zero.2 hnum) (Nat.cast_ne_zero.2 a.den_nz),
    aux_eq_lem_2053 hw hnum, aux_eq_lem_7705 hw a.den_nz, padicValRat]
  ring

theorem aux_le_lem_4310 (w : aux_sym_8528.numberFieldDef_206 L) {x : L} (hx : IsIntegral ℤ x) :
    w.valuation L x ≤ 1 :=
  w.valuation_le_one (⟨x, hx⟩ : 𝓞 L)

theorem aux_lem_19561 : numberFieldDef_68 := by
  intro L _ _ w q hw
  have hq : (0 : ℝ) < aux_sym_8528.aux_sym_5622 w (q : L) := Int.cast_pos.2 (aux_lem_27630 hw)
  refine ⟨fun a ha ↦ ?_, fun y y' hy hy' ↦ ?_, fun y hy ↦ ?_⟩
  · rw [aux_sym_8528.aux_sym_4704, aux_eq_lem_2671 hw ha, Int.cast_mul, mul_div_assoc, div_self
      hq.ne', mul_one]
  · rw [aux_sym_8528.aux_sym_4704, aux_sym_8528.aux_sym_4704, aux_sym_8528.aux_sym_4704,
      aux_sym_3881 w hy hy', Int.cast_add, add_div]
  · obtain ⟨h1, h2⟩ := aux_iff_lem_1200 w hy
    rw [h1, h2, aux_sym_8528.aux_sym_4704, le_div_iff₀ hq, zero_mul, div_eq_zero_iff, or_iff_left
        hq.ne']
    constructor <;> norm_cast

theorem aux_lem_28851 : numberFieldDef_186 := by
  intro L _ _ w q v y y' hw aux_sym_6589 hyy' hy hy'
  have aux_sym_10642 : (v : L) ≠ 0 := Int.cast_ne_zero.2 aux_sym_6589
  have hy0 := left_ne_zero_of_mul_eq_one hyy'
  have h_step_44101 := right_ne_zero_of_mul_eq_one hyy'
  have hint : ∀ z : L, z ≠ 0 → IsIntegral ℤ ((v : L) * z) → 0 ≤ aux_sym_8528.aux_sym_5622 w (v : L) +
      aux_sym_8528.aux_sym_5622 w z :=
    fun z hz h ↦ aux_sym_3881 w aux_sym_10642 hz ▸
      (aux_iff_lem_1200 w (mul_ne_zero aux_sym_10642 hz)).1.1
        (aux_le_lem_4310 w h)
  have h1 := hint y hy0 hy
  have h2 := hint y' h_step_44101 hy'
  have h3 : aux_sym_8528.aux_sym_5622 w y + aux_sym_8528.aux_sym_5622 w y' = 0 := by
    rw [← aux_sym_3881 w hy0 h_step_44101, hyy']
    simp [aux_sym_8528.aux_sym_5622]
  rw [aux_eq_lem_2053 hw aux_sym_6589] at h1 h2
  have aux_sym_5944 : |aux_sym_8528.aux_sym_5622 w y| ≤ (padicValInt q v : ℤ) * aux_sym_8528.aux_sym_5622 w (q : L) :=
    abs_le.2 ⟨by linarith, by linarith⟩
  have hq : (0 : ℝ) < aux_sym_8528.aux_sym_5622 w (q : L) := Int.cast_pos.2 (aux_lem_27630 hw)
  rw [aux_sym_8528.aux_sym_4704, abs_div, abs_of_pos hq, div_le_iff₀ hq]
  exact_mod_cast aux_sym_5944

end aux_sym_4781.AuxNs2868
