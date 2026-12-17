module

public import Proofs.Measure.MeasureZmodDistDefs2
public import Proofs.Measure.MeasureGaloisNumberField105

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207

open aux_sym_9833

structure AuxStruct10 (c : ℕ) (B x : ℝ) (sc : AuxStruct286) (h : ℝ) : Prop where
  aux_sym_5686 : x ^ c ≤ sc.T
  n_eq : sc.n = ⌈x⌉₊
  aux_sym_2272 : sc.e ≤ (sc.T ^ c)⁻¹
  fld_2017 : h⁻¹ ≤ sc.τ
  fld_1323 : 100 * sc.T * h⁻¹ ≤ sc.τ
  fld_2143 : sc.T ^ c ≤ h
  aux_sym_4805 : (h * sc.T) ^ c ≤ sc.lo
  fld_1990 : (h * sc.T) ^ c ≤ sc.ω.Λ
  fld_1650 : sc.lo = (⌊sc.lo⌋₊ : ℝ)
  thin : sc.ω.AuxNs397 ⌊sc.lo⌋₊ (sc.T ^ c)⁻¹
  aux_sym_3345 : sc.Y ≤ 2 * sc.lo
  log_fld_51 : Real.log sc.Y ≤ B * Real.log x
  fld_2759 : (h * sc.T) ^ c ≤ sc.G
  fld_1383 : sc.G ^ c ≤ sc.ω.Λ

structure GaloisNumberFieldLogStruct {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : aux_sym_9833.Field.AuxNs305.AuxNs1686 L)
    (c : ℕ) (B x : ℝ) (sc : AuxStruct286) (h : ℝ) : Prop extends AuxStruct10 c B x sc h where
  fld_916 : w.AuxNs1736 sc.ω ⌊sc.lo⌋₊ (sc.T ^ c)⁻¹
  aux_sym_5715 : w.aux_sym_9065 ^ 10 ≤ Real.log x


structure AuxNs1948 (c : ℕ) (B x : ℝ) (sc : AuxStruct286) (h : ℝ) : Prop where
  aux_sym_5686 : x ^ c ≤ sc.T
  aux_sym_9024 : sc.n ≤ ⌈x⌉₊
  aux_sym_2272 : sc.e ≤ (sc.T ^ c)⁻¹
  fld_2017 : h⁻¹ ≤ sc.τ
  fld_2143 : sc.T ^ c ≤ h
  aux_sym_4805 : (h * sc.T) ^ c ≤ sc.lo
  fld_1990 : (h * sc.T) ^ c ≤ sc.ω.Λ
  fld_1650 : sc.lo = (⌊sc.lo⌋₊ : ℝ)
  thin : sc.ω.AuxNs397 ⌊sc.lo⌋₊ (sc.T ^ c)⁻¹
  aux_sym_3345 : sc.Y ≤ 2 * sc.lo
  log_fld_51 : Real.log sc.Y ≤ B * Real.log x
  fld_2759 : (h * sc.T) ^ c ≤ sc.G
  fld_1383 : sc.G ^ c ≤ sc.ω.Λ

theorem AuxStruct10.toD {c : ℕ} {B x : ℝ} {sc : AuxStruct286} {h : ℝ} (hs : AuxStruct10 c B x sc h) : AuxNs1948 c B x sc h :=
  ⟨hs.aux_sym_5686, hs.n_eq.le, hs.aux_sym_2272, hs.fld_2017, hs.fld_2143, hs.aux_sym_4805, hs.fld_1990, hs.fld_1650, hs.thin, hs.aux_sym_3345,
    hs.log_fld_51, hs.fld_2759, hs.fld_1383⟩

theorem _root_.aux_sym_9833.AuxStruct286.log_le_lem_622 (sc : AuxStruct286) (m : ℕ) (hm : m ≤ sc.n) : m * Real.log sc.Y ≤ sc.T := by
  rcases le_or_gt 0 (Real.log sc.Y) with hY | hY
  · calc (m : ℝ) * Real.log sc.Y ≤ sc.n * Real.log sc.Y :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hm) hY
      _ ≤ sc.T := sc.log_fld_46
  · have h0 : (m : ℝ) * Real.log sc.Y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg m) hY.le
    linarith [sc.aux_sym_5686]

def _root_.aux_sym_9833.AuxStruct286.auxDef_6434 (sc : AuxStruct286) (m : ℕ) (h1 : 1 ≤ m) (hm : m ≤ sc.n) : AuxStruct286 :=
  { sc with n := m, aux_sym_1418 := h1, log_fld_46 := sc.log_le_lem_622 m hm }

theorem _root_.aux_sym_9833.AuxStruct286.aux_le_lem_8795 (sc : AuxStruct286) (T₁ : ℝ) (h2 : 100 ≤ T₁) (h3 : T₁ ≤ sc.T) :
    sc.e ≤ 1 / T₁ :=
  sc.aux_sym_2272.trans (one_div_le_one_div_of_le (by linarith) h3)

theorem _root_.aux_sym_9833.AuxStruct286.aux_le_lem_2185 (sc : AuxStruct286) (T₁ : ℝ) (h2 : 100 ≤ T₁) (h3 : T₁ ≤ sc.T) :
    sc.τ ≤ (sc.e / T₁) ^ 4 := by
  have he := sc.aux_sym_1729
  have aux_sym_9572 : 0 < T₁ := by linarith
  have h : sc.e / sc.T ≤ sc.e / T₁ := div_le_div_of_nonneg_left he.le aux_sym_9572 h3
  have h0 : 0 ≤ sc.e / sc.T := div_nonneg he.le (by linarith [sc.aux_sym_5686])
  exact sc.fld_2523.trans (pow_le_pow_left₀ h0 h 4)

def _root_.aux_sym_9833.AuxStruct286.auxDef_7188 (sc : AuxStruct286) (T₁ : ℝ) (h1 : sc.n * Real.log sc.Y ≤ T₁) (h2 : 100 ≤ T₁)
    (h3 : T₁ ≤ sc.T) : AuxStruct286 where
  ω := sc.ω
  n := sc.n
  T := T₁
  e := sc.e
  τ := sc.τ
  G := sc.G
  lo := sc.lo
  Y := sc.Y
  aux_sym_7862 := sc.aux_sym_7862
  aux_sym_1418 := sc.aux_sym_1418
  log_fld_46 := h1
  aux_sym_5686 := h2
  aux_sym_10381 := h3.trans sc.aux_sym_10381
  aux_sym_1729 := sc.aux_sym_1729
  aux_sym_2272 := aux_sym_9833.AuxStruct286.aux_le_lem_8795 sc T₁ h2 h3
  aux_sym_3445 := sc.aux_sym_3445
  fld_2523 := aux_sym_9833.AuxStruct286.aux_le_lem_2185 sc T₁ h2 h3
  fld_1990 := sc.fld_1990

end aux_sym_10207
