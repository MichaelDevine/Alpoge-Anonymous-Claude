module
public import Proofs.Galois.GaloisNumberFieldPolyDefs

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_10678.Loc
open NumberField IsDedekindDomain aux_sym_5167.aux_sym_10678.Core

variable {L : Type} [Field L] [NumberField L]

theorem eq_of_coprime_lem_13 {w : aux_sym_7730 L} {q c : ℕ} (hw : Over w q) (hc : Nat.Coprime q c) :
    w.valuation L (c : L) = 1 := by
  rw [← map_natCast (algebraMap (𝓞 L) L) c, HeightOneSpectrum.valuation_eq_one_iff_notMem]
  intro hmem
  obtain ⟨u, v, h⟩ := Nat.isCoprime_iff_coprime.2 hc
  have h' := congrArg (Int.cast : ℤ → 𝓞 L) h
  push_cast at h'
  have aux_sym_3753 : (1 : 𝓞 L) ∈ w.asIdeal :=
    h' ▸ add_mem (Ideal.mul_mem_left _ _ hw.2) (Ideal.mul_mem_left _ _ hmem)
  exact w.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 aux_sym_3753)

theorem aux_eq_lem_11140 {w : aux_sym_7730 L} {q m : ℕ} (hw : Over w q) (hm : m ≠ 0) :
    w.valuation L (m : L) = w.valuation L (q : L) ^ padicValNat q m := by
  have e := Nat.ordProj_mul_ordCompl_eq_self m q
  have hc := Nat.coprime_ordCompl hw.1 hm
  rw [Nat.factorization_def m hw.1] at e hc
  conv_lhs => rw [← e]
  rw [Nat.cast_mul, Nat.cast_pow, map_mul, map_pow, eq_of_coprime_lem_13 hw hc, mul_one]

theorem aux_eq_lem_3902 {w : aux_sym_7730 L} {q : ℕ} (hw : Over w q) {n : ℤ} (hn : n ≠ 0) :
    w.valuation L (n : L) = w.valuation L (q : L) ^ padicValInt q n := by
  obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · have hk : k ≠ 0 := by rintro rfl; simp at hn
    simpa [padicValInt] using aux_eq_lem_11140 hw hk
  · have hk : k ≠ 0 := by rintro rfl; simp at hn
    simpa [padicValInt] using aux_eq_lem_11140 hw hk

theorem aux_eq_lem_5866 {w : aux_sym_7730 L} {q : ℕ} (hw : Over w q) {r : ℚ} (hr : r ≠ 0) :
    w.valuation L (r : L) = w.valuation L (q : L) ^ padicValRat q r := by
  have aux_sym_2439 : (q : L) ≠ 0 := Nat.cast_ne_zero.2 hw.1.ne_zero
  have hx0 : w.valuation L (q : L) ≠ 0 := (Valuation.ne_zero_iff _).2 aux_sym_2439
  rw [Rat.cast_def, map_div₀, aux_eq_lem_3902 hw (Rat.num_ne_zero.2 hr),
    aux_eq_lem_11140 hw r.den_nz, padicValRat, zpow_sub₀ hx0, zpow_natCast, zpow_natCast]

end aux_sym_5167.aux_sym_10678.Loc

open NumberField IsDedekindDomain aux_sym_5167.aux_sym_10678.Core aux_sym_5167.aux_sym_10678.Loc in
theorem aux_sym_5167.aux_sym_10678.Loc.aux_lem_3769 : aux_sym_5167.aux_sym_10678.Loc.numberFieldDef_230 := by
  unfold aux_sym_5167.aux_sym_10678.Loc.numberFieldDef_230 aux_sym_5167.aux_sym_10678.Loc.aux_sym_10637
  intro L _ _ w q N r hw hr
  have aux_sym_2439 : (q : L) ≠ 0 := Nat.cast_ne_zero.2 hw.1.ne_zero
  have hx0 : 0 < w.valuation L (q : L) := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 aux_sym_2439)
  have hx1 : w.valuation L (q : L) < 1 := by
    rw [← map_natCast (algebraMap (𝓞 L) L) q]
    exact (w.valuation_lt_one_iff_mem (q : 𝓞 L)).2 hw.2
  rw [aux_eq_lem_5866 hw hr, map_zpow₀, zpow_le_zpow_iff_right_of_lt_one₀ hx0 hx1]
