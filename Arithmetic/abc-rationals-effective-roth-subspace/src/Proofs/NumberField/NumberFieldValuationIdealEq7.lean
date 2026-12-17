import Proofs.General.OptionSum
import Proofs.Galois.GaloisNumberFieldLog

section

noncomputable section
namespace aux_sym_4781.aux_sym_9190.AuxNs6470.NumberFieldValuationNs4
open NumberField IsDedekindDomain

variable {L : Type} [Field L] [NumberField L]

private theorem aux_sym_3881 (w : aux_sym_8528.numberFieldDef_206 L) {y y' : L} (hy : y ≠ 0) (hy' : y' ≠
    0) :
    aux_sym_8528.aux_sym_5622 w (y * y') = aux_sym_8528.aux_sym_5622 w y + aux_sym_8528.aux_sym_5622 w y' := by
  unfold aux_sym_8528.aux_sym_5622
  rw [map_mul, WithZero.log_mul ((Valuation.ne_zero_iff _).2 hy) ((Valuation.ne_zero_iff _).2 hy')]
  ring

private theorem aux_eq_lem_6547 (w : aux_sym_8528.numberFieldDef_206 L) {y y' : L} (hy : y ≠ 0) (hy' : y' ≠
    0) :
    aux_sym_8528.aux_sym_5622 w (y / y') = aux_sym_8528.aux_sym_5622 w y - aux_sym_8528.aux_sym_5622 w y' := by
  have h := aux_sym_3881 w (div_ne_zero hy hy') hy'
  rw [div_mul_cancel₀ y hy'] at h
  omega

private theorem aux_eq_lem_16617 (w : aux_sym_8528.numberFieldDef_206 L) (y : L) (n : ℕ) : aux_sym_8528.aux_sym_5622 w (y
    ^ n) = n * aux_sym_8528.aux_sym_5622 w y := by
  unfold aux_sym_8528.aux_sym_5622
  rw [map_pow, WithZero.log_pow]
  ring

private theorem aux_lem_6324 (w : aux_sym_8528.numberFieldDef_206 L) (y : L) : aux_sym_8528.aux_sym_5622 w (-y) =
    aux_sym_8528.aux_sym_5622 w y := by
  unfold aux_sym_8528.aux_sym_5622
  rw [Valuation.map_neg]

private theorem aux_iff_lem_1200 (w : aux_sym_8528.numberFieldDef_206 L) {y : L} (hy : y ≠ 0) :
    (w.valuation L y ≤ 1 ↔ 0 ≤ aux_sym_8528.aux_sym_5622 w y) ∧ (w.valuation L y = 1 ↔
        aux_sym_8528.aux_sym_5622 w y = 0) := by
  have he := WithZero.exp_log ((Valuation.ne_zero_iff (w.valuation L)).2 hy)
  unfold aux_sym_8528.aux_sym_5622
  refine ⟨?_, ?_⟩
  · conv_lhs => rw [← he, ← WithZero.exp_zero, WithZero.exp_le_exp]
    constructor <;> intro h <;> omega
  · constructor
    · intro h1
      simp [h1]
    · intro h0
      rw [← he, show WithZero.log (w.valuation L y) = 0 by omega, WithZero.exp_zero]

private theorem aux_lem_27630 {w : aux_sym_8528.numberFieldDef_206 L} {q : ℕ} (hw : aux_sym_8528.auxDef_100 w q)
    : 0 < aux_sym_8528.aux_sym_5622 w (q : L) := by
  have aux_sym_2439 : (q : L) ≠ 0 := Nat.cast_ne_zero.2 hw.1.ne_zero
  have hlt : w.valuation L (q : L) < 1 := by
    have h : w.valuation L (algebraMap (𝓞 L) L (q : 𝓞 L)) < 1 :=
        (w.valuation_lt_one_iff_mem _).2 hw.2
    simpa using h
  have h := aux_iff_lem_1200 w aux_sym_2439
  have h1 := h.1.1 hlt.le
  have h2 : aux_sym_8528.aux_sym_5622 w (q : L) ≠ 0 := fun h0 => hlt.ne (h.2.2 h0)
  omega

private theorem aux_eq_zero_lem_1744 {w : aux_sym_8528.numberFieldDef_206 L} {q : ℕ} (hw :
    aux_sym_8528.auxDef_100 w q) {m : ℕ} (hm : ¬ q ∣ m) :
    aux_sym_8528.aux_sym_5622 w (m : L) = 0 := by
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact hm (dvd_zero q)
  have hmem : (m : 𝓞 L) ∉ w.asIdeal := by
    intro hmem
    obtain ⟨a, b, hab⟩ :=
      (Nat.isCoprime_iff_coprime.2 (hw.1.coprime_iff_not_dvd.2 hm)).map (Int.castRingHom (𝓞 L))
    simp only [eq_intCast, Int.cast_natCast] at hab
    apply w.isPrime.ne_top
    rw [Ideal.eq_top_iff_one, ← hab]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ a hw.2) (Ideal.mul_mem_left _ b hmem)
  have h1 : w.valuation L (m : L) = 1 := by
    have hle : w.valuation L (algebraMap (𝓞 L) L (m : 𝓞 L)) ≤ 1 := w.valuation_le_one _
    have hnlt : ¬ w.valuation L (algebraMap (𝓞 L) L (m : 𝓞 L)) < 1 :=
      fun h => hmem ((w.valuation_lt_one_iff_mem _).1 h)
    simp only [map_natCast] at hle hnlt
    exact le_antisymm hle (not_lt.1 hnlt)
  exact (aux_iff_lem_1200 w (Nat.cast_ne_zero.2 hm0)).2.1 h1

private theorem aux_eq_lem_7705 {w : aux_sym_8528.numberFieldDef_206 L} {q : ℕ} (hw : aux_sym_8528.auxDef_100 w q)
    {n : ℕ} (hn : n ≠ 0) :
    aux_sym_8528.aux_sym_5622 w (n : L) = padicValNat q n * aux_sym_8528.aux_sym_5622 w (q : L) := by
  have hsplit := Nat.ordProj_mul_ordCompl_eq_self n q
  have h_step_22107 : ¬ q ∣ n / q ^ n.factorization q :=
    hw.1.coprime_iff_not_dvd.1 (Nat.coprime_ordCompl hw.1 hn)
  have hm0 : ((n / q ^ n.factorization q : ℕ) : L) ≠ 0 := by
    refine Nat.cast_ne_zero.2 fun h => ?_
    rw [h] at h_step_22107
    exact h_step_22107 (dvd_zero q)
  have aux_sym_2439 : (q : L) ≠ 0 := Nat.cast_ne_zero.2 hw.1.ne_zero
  conv_lhs => rw [← hsplit]
  rw [Nat.cast_mul, Nat.cast_pow, aux_sym_3881 w (pow_ne_zero _ aux_sym_2439) hm0, aux_eq_lem_16617,
    aux_eq_zero_lem_1744 hw h_step_22107, Nat.factorization_def n hw.1, add_zero]

private theorem aux_eq_lem_2053 {w : aux_sym_8528.numberFieldDef_206 L} {q : ℕ} (hw : aux_sym_8528.auxDef_100 w q)
    {m : ℤ} (hm : m ≠ 0) :
    aux_sym_8528.aux_sym_5622 w (m : L) = padicValInt q m * aux_sym_8528.aux_sym_5622 w (q : L) := by
  have key : aux_sym_8528.aux_sym_5622 w (m : L) = aux_sym_8528.aux_sym_5622 w (m.natAbs : L) := by
    rcases Int.natAbs_eq m with h | h
    · conv_lhs => rw [h]
      rw [Int.cast_natCast]
    · conv_lhs => rw [h]
      rw [Int.cast_neg, Int.cast_natCast, aux_lem_6324]
  rw [key, aux_eq_lem_7705 hw (Int.natAbs_ne_zero.2 hm)]
  rfl

private theorem aux_eq_lem_2671 {w : aux_sym_8528.numberFieldDef_206 L} {q : ℕ} (hw : aux_sym_8528.auxDef_100 w q)
    {a : ℚ} (ha : a ≠ 0) :
    aux_sym_8528.aux_sym_5622 w (a : L) = padicValRat q a * aux_sym_8528.aux_sym_5622 w (q : L) := by
  have hnum : a.num ≠ 0 := Rat.num_ne_zero.2 ha
  rw [Rat.cast_def, aux_eq_lem_6547 w (Int.cast_ne_zero.2 hnum) (Nat.cast_ne_zero.2 a.den_nz),
    aux_eq_lem_2053 hw hnum, aux_eq_lem_7705 hw a.den_nz, padicValRat]
  ring

end aux_sym_4781.aux_sym_9190.AuxNs6470.NumberFieldValuationNs4

namespace aux_sym_4781.aux_sym_9190.AuxNs6470
open NumberField IsDedekindDomain NumberFieldValuationNs4

theorem aux_lem_28689 : AuxNs2868.numberFieldDef_68 := by
  intro L _ _ w q hw
  have hq : (0 : ℝ) < aux_sym_8528.aux_sym_5622 w (q : L) := Int.cast_pos.2 (aux_lem_27630 hw)
  refine ⟨fun a ha => ?_, fun y y' hy hy' => ?_, fun y hy => ?_⟩
  · unfold aux_sym_8528.aux_sym_4704
    rw [aux_eq_lem_2671 hw ha, Int.cast_mul, mul_div_assoc, div_self hq.ne', mul_one]
  · unfold aux_sym_8528.aux_sym_4704
    rw [aux_sym_3881 w hy hy', Int.cast_add, add_div]
  · obtain ⟨h1, h2⟩ := aux_iff_lem_1200 w hy
    unfold aux_sym_8528.aux_sym_4704
    refine ⟨h1.trans ?_, h2.trans ?_⟩
    · rw [le_div_iff₀ hq, zero_mul]
      constructor <;> intro h <;> exact_mod_cast h
    · rw [div_eq_zero_iff, or_iff_left hq.ne']
      constructor <;> intro h <;> exact_mod_cast h

end aux_sym_4781.aux_sym_9190.AuxNs6470
