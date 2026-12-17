module
public import Proofs.Measure.MeasurableMeasureGalois14
public import Proofs.Galois.GaloisNumberFieldAlgHomLe70
public import Proofs.Measure.MeasureGaloisNumberFieldEq146

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_9833.Field.AuxNs305
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833.Field

theorem nnreal_le_lem_23 (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (h : expNnrealDef_4 L) :
    ∃ c : ℕ, ∀ (w : AuxNs1686 L) (β : L ≃ₐ[ℚ] L) (sc : AuxStruct286) (g : aux_sym_6503) (T' : ℝ), sc.T ≤ T' →
    T'⁻¹ ≤ sc.e → w.AuxNs5751 c sc g T' → (g.β * T') ^ c ≤ sc.G → sc.τ ≤ (T' ^ c)⁻¹ → g.β⁻¹ ≤ sc.τ →
    ∀ (a : ℕ → ℝ → ℝ≥0) (q : ℕ) [NeZero q], AuxNs5949 sc.n a → g.AuxNs4445 a → (∀ m μ, a m μ ≤ 1) →
      sc.Y ^ sc.n * (g.β * T') ^ c ≤ q → (Fintype.card w.D : ℝ) * Real.log q ≤ sc.T →
      Nonempty (w.AuxNs3805 sc β q a) := by
  obtain ⟨cH, hH⟩ := h 1
  refine ⟨cH + 40, ?_⟩
  intro w β sc g T' hT h_step_14050 hW hG hτ h_step_37521 a q _ ha h_step_23016 hle aux_sym_903 hq
  have h_step_49552 : 100 ≤ T' := sc.aux_sym_5686.trans hT
  have aux_sym_9572 : 1 ≤ T' := by linarith
  have aux_sym_4786 : 0 < T' := by linarith
  obtain ⟨⟨hK, h_step_27655, h_step_54648, hlo, hΛ, -, -, -⟩, h_step_49311, aux_sym_10160⟩ := id hW
  have h_step_10953 : 1 < g.β := (one_lt_pow₀ (by linarith : (1 : ℝ) < T') (by omega)).trans_le h_step_54648
  have h_step_45884 : 1 < g.β * T' := by nlinarith
  have h_step_16801 : 0 < g.β * T' := by linarith
  have h_step_46027 : (g.β * T') ^ cH ≤ (g.β * T') ^ (cH + 40) := pow_le_pow_right₀ h_step_45884.le (by omega)
  have aux_sym_5665 : T' ^ cH ≤ T' ^ (cH + 40) := pow_le_pow_right₀ aux_sym_9572 (by omega)
  have h_step_12965 : T' ^ (cH + 40) ≤ (g.β * T') ^ (cH + 40) :=
    pow_le_pow_left₀ aux_sym_4786.le (le_mul_of_one_le_left aux_sym_4786.le h_step_10953.le) _
  have aux_sym_1538 : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.card_le_lem_2
  have hdc : (Fintype.card w.D : ℝ) ≤ w.aux_sym_9065 := w.card_le_lem_138
  have hc1 : 1 ≤ w.aux_sym_9065 := aux_sym_1538.trans hdc
  have h_step_53920 : (Fintype.card w.D : ℝ) ≤ T' := hdc.trans ((le_self_pow₀ hc1 (by norm_num)).trans aux_sym_10160)
  have aux_sym_2439 : (0 : ℝ) < q := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne q))
  have h_step_31768 : 0 ≤ Real.log q :=
    Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne q))
  have h_step_7959 : Real.log q ≤ sc.T := le_trans (le_mul_of_one_le_left h_step_31768 aux_sym_1538) hq
  obtain ⟨P, hP⟩ := Finset.nonempty_of_sum_ne_zero (s := sc.ω.S) (f := sc.ω.w) (by rw [sc.ω.aux_sym_7409]; norm_num)
  have hY : 0 ≤ sc.Y := le_trans (by positivity) (sc.aux_sym_7862 P hP).2
  have h_step_46660 : (T' / T'⁻¹) ^ 20 ≤ sc.ω.Λ := by
    rw [div_inv_eq_mul, ← pow_two, ← pow_mul]
    calc T' ^ (2 * 20) ≤ (g.β * T') ^ (2 * 20) :=
          pow_le_pow_left₀ aux_sym_4786.le (le_mul_of_one_le_left aux_sym_4786.le h_step_10953.le) _
      _ ≤ (g.β * T') ^ (cH + 40) := pow_le_pow_right₀ h_step_45884.le (by omega)
      _ ≤ sc.ω.Λ := hΛ
  let sc' : AuxStruct286 :=
    { ω := sc.ω, n := sc.n, T := T', e := T'⁻¹, τ := (T'⁻¹ / T') ^ 4, G := T', lo := sc.lo, Y := sc.Y,
      aux_sym_7862 := sc.aux_sym_7862, aux_sym_1418 := sc.aux_sym_1418, log_fld_46 := sc.log_fld_46.trans hT, aux_sym_5686 := h_step_49552,
      aux_sym_10381 := le_rfl, aux_sym_1729 := inv_pos.2 aux_sym_4786, aux_sym_2272 := (one_div T').ge, aux_sym_3445 := by positivity,
      fld_2523 := le_rfl, fld_1990 := h_step_46660 }
  have hW' : w.AuxNs5751 cH sc' g sc'.T := (AuxNs1686.AuxNs5751.aux_lem_21635 w hW aux_sym_9572 (by omega) : w.AuxNs5751 cH sc g T')
  have h_step_9610 : sc'.Y ^ sc'.n * (g.β * sc'.T) ^ cH ≤ q :=
    (mul_le_mul_of_nonneg_left h_step_46027 (pow_nonneg hY _)).trans aux_sym_903
  have hq' : (q : ℝ) ≤ Real.exp sc'.T := (Real.log_le_iff_le_exp aux_sym_2439).1 (h_step_7959.trans hT)
  obtain ⟨J⟩ := hH w β sc' g hW' a q ha h_step_23016 hle h_step_9610 hq'
  have hR : T' ^ cH ≤ sc.G := aux_sym_5665.trans (h_step_12965.trans hG)
  have hB : g.β * T' ^ cH ≤ sc.G := by
    refine le_trans ?_ hG
    rw [mul_pow]
    exact mul_le_mul (le_self_pow₀ h_step_10953.le (by omega)) (aux_sym_5665) (by positivity) (by positivity)
  have he : (T' ^ 1)⁻¹ ≤ sc.e := by rwa [pow_one]
  have hτ' : sc.τ ≤ (T' ^ (4 * 1 + 4))⁻¹ :=
    hτ.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ aux_sym_9572 (by omega)))
  obtain ⟨J', -⟩ := AuxNs1686.AuxStruct96.mono w J hR hB he hτ' he
  have h_step_6888 : w.AuxStruct101 sc.ω := AuxNs1686.AuxNs1736.aux_sym_1790 w h_step_49311
  have hsupp : ∀ m μ, a m μ ≠ 0 → 1 < μ ∧ μ < sc.lo := by
    intro m μ hμ
    obtain ⟨i, hi, h_step_27829⟩ : ∃ i < g.K, μ ∈ g.aux_sym_2084 i := by
      by_contra aux_sym_8036
      push Not at aux_sym_8036
      exact hμ (h_step_23016.2 m μ aux_sym_8036)
    obtain ⟨h_step_19882, h_step_33373⟩ := h_step_27829
    have hη := g.fld_2681
    have e1 : 1 ≤ Real.exp (i * g.η) := Real.one_le_exp (by positivity)
    have e2 : Real.exp ((i + 1) * g.η) ≤ Real.exp (g.K * g.η) := by
      gcongr
      exact_mod_cast hi
    refine ⟨by nlinarith, ?_⟩
    calc μ ≤ g.β * Real.exp ((i + 1) * g.η) := h_step_33373
      _ ≤ g.β * T' := by gcongr; exact e2.trans h_step_27655
      _ < (g.β * T') ^ (cH + 40) := lt_self_pow₀ h_step_45884 (by omega)
      _ ≤ sc.lo := hlo
  have h_step_24901 : 10 * (Fintype.card w.D : ℝ) * sc.Y ^ sc.n ≤ sc.τ * q := by
    have h2 : (g.β * T') ^ 2 ≤ (g.β * T') ^ (cH + 40) := pow_le_pow_right₀ h_step_45884.le (by omega)
    have h_step_45916 : 0 < g.β := by linarith
    have h_step_54443 : 10 ≤ g.β * T' := by nlinarith
    have h_step_42554 : 10 * (Fintype.card w.D : ℝ) * g.β ≤ (g.β * T') ^ (cH + 40) := by
      refine le_trans ?_ h2
      calc 10 * (Fintype.card w.D : ℝ) * g.β ≤ 10 * T' * g.β :=
            mul_le_mul_of_nonneg_right (by linarith) h_step_45916.le
        _ = 10 * (g.β * T') := by ring
        _ ≤ (g.β * T') * (g.β * T') := mul_le_mul_of_nonneg_right h_step_54443 h_step_16801.le
        _ = (g.β * T') ^ 2 := by ring
    calc 10 * (Fintype.card w.D : ℝ) * sc.Y ^ sc.n
        = g.β⁻¹ * (10 * (Fintype.card w.D : ℝ) * g.β) * sc.Y ^ sc.n := by field_simp
      _ ≤ g.β⁻¹ * (g.β * T') ^ (cH + 40) * sc.Y ^ sc.n := by gcongr
      _ = g.β⁻¹ * (sc.Y ^ sc.n * (g.β * T') ^ (cH + 40)) := by ring
      _ ≤ sc.τ * q := mul_le_mul h_step_37521 aux_sym_903 (by positivity) sc.aux_sym_3445.le
  exact ⟨{ toAuxStruct96 := J', aux_sym_1790 := h_step_6888, aux_sym_3831 := ha, le_one := hle, supp := hsupp, «hat» := h_step_24901,
            log_fld_15 := hq }⟩

end aux_sym_9833.Field.AuxNs305
