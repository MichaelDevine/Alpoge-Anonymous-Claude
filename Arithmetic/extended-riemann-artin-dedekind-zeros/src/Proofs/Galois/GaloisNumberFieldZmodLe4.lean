module

public import Proofs.Galois.GaloisNumberFieldNnreal14
public import Proofs.Metric.ZmodDistLog2

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace aux_sym_10207.AuxNs3715

open aux_sym_9833 aux_sym_9833.Field aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {β₀ A a : ℝ} {c : ℕ} {B : ℝ} {AuxStruct101 : aux_sym_2318 L β₀ A a c B} {K₀ Q cH aux_sym_10075 h_step_22687 aux_sym_1105 : ℕ}
  (R : AuxNs3715 AuxStruct101 K₀ Q cH aux_sym_10075 h_step_22687 aux_sym_1105)

theorem log_card_le_lem_62 {X : R.AuxStruct203 → aux_sym_1797 → aux_sym_8728 AuxStruct101.w.D AuxStruct101.q} {aux_sym_7894 : Fin AuxStruct101.I → aux_sym_1797 → aux_sym_8728 AuxStruct101.w.D R.q'}
    (h : R.auxDef_12946 X aux_sym_7894) (hQq : ((Q : ℝ) ^ R.r') ≤ AuxStruct101.q) :
    aux_sym_2804 (R.aux_sym_4354 X aux_sym_7894) ^ 2 ≤ ((AuxStruct101.I : ℝ) + Fintype.card R.AuxStruct203) * Fintype.card AuxStruct101.w.D * Real.log AuxStruct101.q := by
  have := AuxStruct101.fld_337
  have hQ : NeZero (Q ^ R.r') := ⟨pow_ne_zero _ R.prime_fld.ne_zero⟩
  have hL := R.aux_lem_4513 h
  rw [show R.aux_sym_4354 X aux_sym_7894 = aux_sym_9505 AuxStruct101.w.W _ from rfl, aux_eq_lem_12804 hL]
  refine le_trans (aux_sym_9833.log_card_le_lem_38 hL) ?_
  simp only [Fintype.card_prod, Fintype.card_pi, ZMod.card, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  push_cast
  have aux_sym_1386 : (1 : ℝ) ≤ AuxStruct101.q := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
  have h_step_8187 : (0 : ℝ) < (Q : ℝ) ^ R.r' := pow_pos (by exact_mod_cast R.prime_fld.pos) _
  have hlq : 0 ≤ Real.log AuxStruct101.q := Real.log_nonneg aux_sym_1386
  have h_step_28002 : Real.log ((Q : ℝ) ^ R.r') ≤ Real.log AuxStruct101.q := Real.log_le_log h_step_8187 hQq
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow]
  simp only [Real.log_pow] at h_step_28002 ⊢
  nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card AuxStruct101.w.D), Nat.cast_nonneg (α := ℝ) AuxStruct101.I,
    Nat.cast_nonneg (α := ℝ) (Fintype.card R.AuxStruct203),
    mul_le_mul_of_nonneg_left h_step_28002 (mul_nonneg (Nat.cast_nonneg (α := ℝ) AuxStruct101.I) (Nat.cast_nonneg (α := ℝ) (Fintype.card AuxStruct101.w.D)))]

theorem aux_lem_18852 {k : ℝ} (hk : 0 ≤ k) (hx : 1 ≤ AuxStruct101.x) (hq : (R.q₀ : ℝ) ≤ 2 * AuxStruct101.x ^ k) :
    (R.aux_decl_444 : ℝ) ≤ 2 * k * AuxStruct101.x + 4 := by
  have hη : 0 < AuxStruct101.η := lt_of_lt_of_le (Real.rpow_pos_of_pos (by linarith) _) AuxStruct101.fld_2507
  have aux_sym_706 : 0 < R.aux_sym_3124 := div_pos hη (by exact_mod_cast R.fld_972)
  have hf1 : R.aux_sym_3124 ≤ 1 / 50 := by
    have aux_sym_10106 : AuxStruct101.x ^ (-6 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx (by norm_num)
    have := R.fld_60
    have : AuxStruct101.η * AuxStruct101.x ^ (-6 : ℝ) ≤ AuxStruct101.η := mul_le_of_le_one_right hη.le aux_sym_10106
    show AuxStruct101.η / R.M₀ ≤ 1 / 50
    linarith [AuxStruct101.fld_1681]
  have hW : 1 / 2 ≤ R.aux_sym_3124 * logDef_82 R.aux_sym_3124 := by
    have h1 : Real.log 2 / R.aux_sym_3124 - 1 < logDef_82 R.aux_sym_3124 := Nat.sub_one_lt_floor _
    have h2 : R.aux_sym_3124 * (Real.log 2 / R.aux_sym_3124 - 1) = Real.log 2 - R.aux_sym_3124 := by field_simp
    have h3 := Real.log_two_gt_d9
    nlinarith
  have aux_sym_2439 : (1 : ℝ) ≤ R.q₀ := by exact_mod_cast R.prime_fld_3.one_lt.le
  have h_step_45126 : 0 ≤ R.auxDef_5804 := Real.log_nonneg aux_sym_2439
  have h_step_22294 : R.auxDef_5804 ≤ 1 + k * AuxStruct101.x := by
    have hxk : 0 < AuxStruct101.x ^ k := Real.rpow_pos_of_pos (by linarith) _
    have h1 : R.auxDef_5804 ≤ Real.log (2 * AuxStruct101.x ^ k) := Real.log_le_log (by linarith) hq
    rw [Real.log_mul (by norm_num) hxk.ne', Real.log_rpow (by linarith)] at h1
    have h2 : Real.log AuxStruct101.x ≤ AuxStruct101.x := le_trans (Real.log_le_sub_one_of_pos (by linarith)) (by linarith)
    have h3 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    nlinarith
  have hy : R.auxDef_5804 / (R.aux_sym_3124 * logDef_82 R.aux_sym_3124) ≤ 2 * R.auxDef_5804 := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  have hc := Nat.ceil_lt_add_one (show 0 ≤ R.auxDef_5804 / (R.aux_sym_3124 * logDef_82 R.aux_sym_3124) from div_nonneg h_step_45126 (by linarith))
  show ((⌈R.auxDef_5804 / (R.aux_sym_3124 * logDef_82 R.aux_sym_3124)⌉₊ + 1 : ℕ) : ℝ) ≤ _
  push_cast
  linarith

theorem aux_le_lem_3559 : (AuxStruct101.N : ℝ) ≤ AuxStruct101.I * AuxStruct101.x := by
  have h := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin AuxStruct101.N)))
    (t := (Finset.univ : Finset (Fin AuxStruct101.I))) (f := AuxStruct101.aux_sym_7739) (fun _ _ => Finset.mem_univ _)
  rw [Finset.card_univ, Fintype.card_fin] at h
  rw [h]
  push_cast
  calc (∑ b : Fin AuxStruct101.I, ((Finset.univ.filter fun ν => AuxStruct101.aux_sym_7739 ν = b).card : ℝ)) ≤ ∑ _b : Fin AuxStruct101.I, AuxStruct101.x :=
        Finset.sum_le_sum fun b _ => AuxStruct101.finset_card_fld b
    _ = AuxStruct101.I * AuxStruct101.x := by simp

end aux_sym_10207.AuxNs3715
