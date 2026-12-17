module
public import Proofs.Measure.MeasureGaloisNumberField347
public import Proofs.Measure.MeasureGaloisNumberField380
import Proofs.Measure.MeasureGaloisNumberFieldLe405

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace aux_sym_9833.Field.AuxNs305
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10033 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace AuxNs2826

theorem aux_le_lem_8075 {X Λ N : ℝ} (hX : 300 ≤ X) (hΛ : X ^ 10 ≤ Λ) (hN : N ≤ 1000 * X ^ 6) :
    N / (1 / (8 * X) * Λ) ≤ 1 / 8 := by
  have h_step_54353 : 0 < X := by linarith
  have h_step_24673 : 0 < Λ := lt_of_lt_of_le (by positivity) hΛ
  have hd : 0 < 1 / (8 * X) * Λ := by positivity
  rw [div_le_iff₀ hd]
  have h3 : (300 : ℝ) ^ 3 ≤ X ^ 3 := pow_le_pow_left₀ (by norm_num) hX 3
  have h7 : 0 < X ^ 7 := by positivity
  have key : 64000 * X ^ 7 ≤ X ^ 10 := by
    have e : X ^ 10 = X ^ 3 * X ^ 7 := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_right (le_trans (by norm_num) h3) h7.le
  have e2 : 1 / 8 * (1 / (8 * X) * Λ) = Λ / (64 * X) := by field_simp; ring
  rw [e2, le_div_iff₀ (by positivity)]
  have aux_sym_7858 : 1000 * X ^ 6 * (64 * X) = 64000 * X ^ 7 := by ring
  have aux_sym_10106 : N * (64 * X) ≤ 1000 * X ^ 6 * (64 * X) := mul_le_mul_of_nonneg_right hN (by positivity)
  linarith

theorem zmod_eq_lem_223 {K : Type} [Field K] (P : ℕ) [CharP K P] {m : ℕ} (hm : 1 ≤ m) (y : ℕ) :
    (((y : ZMod (P ^ m)).val : ℕ) : K) = (y : K) := by
  rw [ZMod.val_natCast, CharP.natCast_eq_natCast K P]
  exact Nat.mod_mod_of_dvd y (dvd_pow_self P (by omega))

theorem aux_le_lem_8025 (c : ℤ) (i l : Fin 2) :
    ∃ x : ℤ, auxDef_653 ((c : ℤ) : 𝓞 L) i l = (x : 𝓞 L) ∧ x.natAbs ≤ c.natAbs + 1 := by
  fin_cases i <;> fin_cases l
  · exact ⟨1, by simp [auxDef_653], by omega⟩
  · exact ⟨-c, by simp [auxDef_653], by simp⟩
  · exact ⟨0, by simp [auxDef_653], by omega⟩
  · exact ⟨1, by simp [auxDef_653], by omega⟩

theorem number_field_eq_lem_5 (x : ℤ) : NumberField.house (((x : 𝓞 L) : L)) = ((x.natAbs : ℕ) : ℝ) := by
  rw [Nat.cast_natAbs, ← NumberField.house_intCast (K := L) x]
  congr 1

theorem aux_eq_zero_lem_676 (c : ℤ) : auxDef_653 ((c : ℤ) : 𝓞 L) 0 0 = 1 ∧ auxDef_653 ((c : ℤ) : 𝓞 L) 0 1 = -(c : 𝓞 L) ∧
    auxDef_653 ((c : ℤ) : 𝓞 L) 1 0 = 0 ∧ auxDef_653 ((c : ℤ) : 𝓞 L) 1 1 = 1 := by
  simp [auxDef_653]

theorem aux_le_lem_3652 {d a : ℝ} (h : d ^ 2 ≤ a) (ha : a ≤ 1 / 2) (h0 : 0 ≤ d) : d ≤ 1 := by
  nlinarith

theorem eq_zero_of_ring_hom_lem_2 {K : Type} [Field K] (f : 𝓞 L →+* K) (c : ℤ) :
    matrixRingHomDef_4 f (auxDef_653 ((c : ℤ) : 𝓞 L)) (aux_sym_10033.aux_sym_283 (((c : K)) : OnePoint K)) = 0 := by
  simp [matrixRingHomDef_4, auxDef_653, aux_sym_10033.aux_sym_283]


theorem aux_decl_373 {k aux_sym_3464 R B T aux_sym_9065 aux_sym_10316 h_step_42461 Hn hu aux_sym_4990 : ℝ} (hk : 3 ≤ k) (h_step_11261 : aux_sym_3464 = 0 ∨ 1 ≤ aux_sym_3464) (h_step_12507 : aux_sym_3464 ≤ R)
    (hB0 : 0 ≤ B) (hT : 1 ≤ T) (aux_sym_10160 : aux_sym_9065 ≤ T) (h_step_12026 : 0 ≤ aux_sym_10316) (h_step_29086 : 1 ≤ h_step_42461) (hcard : aux_sym_10316 * h_step_42461 ≤ T)
    (h_step_12313 : 1 ≤ Hn) (h_step_47044 : Real.log Hn ≤ 2 * T + 1) (hu0 : 0 ≤ hu) (huH : hu ≤ Hn)
    (h_step_52683 : aux_sym_4990 = (k + 2) * (R + B + T + 100)) :
    300 ≤ aux_sym_4990 ∧ k * aux_sym_3464 ≤ aux_sym_4990 ∧ k * B ≤ aux_sym_4990 ∧ B ≤ aux_sym_4990 ∧ aux_sym_9065 ≤ aux_sym_4990 ∧ 2 * R + 1 ≤ aux_sym_4990 ∧ aux_sym_10316 ≤ aux_sym_4990 ∧
      Real.log (2 * Hn * k * aux_sym_3464) ≤ aux_sym_4990 ∧ 0 ≤ Real.log (2 * Hn * k * aux_sym_3464) ∧
      Real.log (2 * (Hn + hu) * (k * aux_sym_3464 + 1)) ≤ aux_sym_4990 ∧ 0 ≤ Real.log (2 * (Hn + hu) * (k * aux_sym_3464 + 1)) := by
  have h_step_20010 : 0 ≤ aux_sym_3464 := by rcases h_step_11261 with h | h <;> linarith
  have h_step_12408 : 0 ≤ R := h_step_20010.trans h_step_12507
  have aux_sym_4786 : 0 ≤ T := by linarith
  have h_step_53081 : 0 < k := by linarith
  have aux_sym_6640 : 1 ≤ k := by linarith
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = R + B + T + 100 := ⟨_, rfl⟩
  have h_step_53433 : aux_sym_4990 = k * A + 2 * A := by rw [h_step_52683, hA]; ring
  have hA1 : 100 ≤ A := by rw [hA]; linarith
  have h_step_54914 : k ≤ k * A := le_mul_of_one_le_right h_step_53081.le (by linarith)
  have h_step_1191 : A ≤ k * A := le_mul_of_one_le_left (by linarith) aux_sym_6640
  have h_step_4423 : k * aux_sym_3464 ≤ k * A := mul_le_mul_of_nonneg_left (by linarith) h_step_53081.le
  have h_step_50299 : k * B ≤ k * A := mul_le_mul_of_nonneg_left (by linarith) h_step_53081.le
  have hTS : T ≤ aux_sym_4990 := by linarith
  have h_step_35103 : aux_sym_10316 ≤ T := by
    have := le_mul_of_one_le_right h_step_12026 h_step_29086
    linarith
  have h_step_41758 : 0 < Hn := by linarith
  have h_step_16945 : 0 ≤ k * aux_sym_3464 := mul_nonneg h_step_53081.le h_step_20010
  have hX1 : 0 < k * aux_sym_3464 + 1 := by linarith
  have h_step_34179 : 1 ≤ Hn + hu := by linarith
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, ?_, ?_, ?_, ?_⟩
  · rcases h_step_11261 with h0 | h_step_35570
    · rw [h0]
      simp only [mul_zero, Real.log_zero]
      linarith
    · rw [Real.log_mul (mul_pos (mul_pos two_pos h_step_41758) h_step_53081).ne' (by linarith : (0 : ℝ) < aux_sym_3464).ne',
        Real.log_mul (mul_pos two_pos h_step_41758).ne' h_step_53081.ne', Real.log_mul two_ne_zero h_step_41758.ne']
      have aux_sym_3262 := Real.log_le_sub_one_of_pos h_step_53081
      have aux_sym_8942 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < aux_sym_3464 by linarith)
      linarith [Real.log_two_lt_d9]
  · rcases h_step_11261 with h0 | h_step_35570
    · rw [h0]; simp
    · have h2 : (1 : ℝ) ≤ 2 * Hn := by linarith
      exact Real.log_nonneg (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h2 aux_sym_6640) h_step_35570)
  · have hpos : 0 < 2 * (Hn + hu) * (k * aux_sym_3464 + 1) := mul_pos (mul_pos two_pos (by linarith)) hX1
    have hle : 2 * (Hn + hu) * (k * aux_sym_3464 + 1) ≤ 4 * Hn * (k * aux_sym_3464 + 1) :=
      mul_le_mul_of_nonneg_right (by linarith) hX1.le
    refine (Real.log_le_log hpos hle).trans ?_
    rw [Real.log_mul (mul_pos (by norm_num) h_step_41758).ne' hX1.ne', Real.log_mul (by norm_num) h_step_41758.ne']
    have aux_sym_3490 : Real.log 4 ≤ 2 := by
      have aux_sym_755 : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
      linarith [Real.log_two_lt_d9]
    have aux_sym_8942 := Real.log_le_sub_one_of_pos hX1
    linarith
  · exact Real.log_nonneg (one_le_mul_of_one_le_of_one_le (by linarith) (by linarith))

theorem aux_lem_655 (w : AuxNs1686 L) {P : Nat.Primes} (hP : P ∈ w.aux_sym_5458) (n : ℕ) (a : 𝓞 L) :
    ∃ s : ℤ, ((s : ℤ) : ZMod ((P : ℕ) ^ n)) = w.aux_sym_3555 P n a ∧ ((s : ℤ) : aux_sym_7243 P) = w.ι P hP a := by
  refine ⟨(((w.ring_hom_zmod_fld P hP (n + 1) a).val : ℕ) : ℤ), ?_, ?_⟩
  · rw [Int.cast_natCast, w.fld_290 P hP n a, w.aux_lem_6856 hP]
  · rw [w.fld_2554 P hP a, Int.cast_natCast]
    have key : ∀ m : ℕ, (((w.ring_hom_zmod_fld P hP (m + 1) a).val : ℕ) : aux_sym_7243 P) =
        (((w.ring_hom_zmod_fld P hP 1 a).val : ℕ) : aux_sym_7243 P) := by
      intro m
      induction m with
      | zero => rfl
      | succ m ih =>
        rw [← ih, ← w.fld_290 P hP (m + 1) a]
        exact (zmod_eq_lem_223 (P : ℕ) (by omega) _).symm
    exact key n

theorem log_le_lem_768 {h T : ℝ} (h0 : 0 ≤ h) (hT : Real.log (1 + h) ≤ T) :
    Real.log ((⌈h⌉₊ + 1 : ℕ) : ℝ) ≤ T + 1 := by
  have h1 : ((⌈h⌉₊ + 1 : ℕ) : ℝ) ≤ 2 * (1 + h) := by
    push_cast
    linarith [Nat.ceil_lt_add_one h0]
  have hpos : (0 : ℝ) < ((⌈h⌉₊ + 1 : ℕ) : ℝ) := by positivity
  calc Real.log ((⌈h⌉₊ + 1 : ℕ) : ℝ) ≤ Real.log (2 * (1 + h)) := Real.log_le_log hpos h1
    _ = Real.log 2 + Real.log (1 + h) := Real.log_mul two_ne_zero (by linarith)
    _ ≤ T + 1 := by linarith [Real.log_two_lt_d9]

theorem log_finset_le_lem_2 {k : ℕ} (hk : 0 < k) (c : Fin k → ℤ) {T : ℝ} (aux_sym_5417 : ∀ v, Real.log (1 + |(c v : ℝ)|) ≤ T) :
    Real.log ((Finset.univ.sup (fun v => (c v).natAbs) + 1 : ℕ) : ℝ) ≤ T := by
  obtain ⟨v, -, aux_sym_6589⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨⟨0, hk⟩, Finset.mem_univ _⟩ (fun v => (c v).natAbs)
  have e : ((Finset.univ.sup (fun v => (c v).natAbs) + 1 : ℕ) : ℝ) = 1 + |(c v : ℝ)| := by
    rw [aux_sym_6589]
    push_cast
    rw [Nat.cast_natAbs, Int.cast_abs]
    ring
  rw [e]
  exact aux_sym_5417 v

theorem aux_le_lem_8443 {c S r X : ℝ} (hc : c ≤ S) (hr0 : 0 ≤ r) (hr : r ≤ S) (h_step_54353 : 0 ≤ X) (hX : X ≤ S) :
    c * r ^ 2 * X ≤ S ^ 4 := by
  have hS : 0 ≤ S := hr0.trans hr
  have hsq : r ^ 2 ≤ S ^ 2 := pow_le_pow_left₀ hr0 hr 2
  have h1 : r ^ 2 * X ≤ S ^ 2 * S := mul_le_mul hsq hX h_step_54353 (sq_nonneg _)
  have h2 : c * (r ^ 2 * X) ≤ S * (r ^ 2 * X) := mul_le_mul_of_nonneg_right hc (mul_nonneg (sq_nonneg _) h_step_54353)
  have h3 : S * (r ^ 2 * X) ≤ S * (S ^ 2 * S) := mul_le_mul_of_nonneg_left h1 hS
  have e : S * (S ^ 2 * S) = S ^ 4 := by ring
  have e' : c * r ^ 2 * X = c * (r ^ 2 * X) := by ring
  linarith

end AuxNs2826

end aux_sym_9833.Field.AuxNs305
