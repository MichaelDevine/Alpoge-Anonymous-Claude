module
public import Proofs.WittSubspace.CorollariesWittSubspaceExistsPart2
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.QExpansion
import Mathlib.NumberTheory.TsumDivisorsAntidiagonal

@[expose] public section

namespace Corollaries

open UpperHalfPlane Complex Real
open scoped ModularForm MatrixGroups

private def IsCoreArithmeticEqPred2458 (N : ℕ) (c : ℤ) : Prop := c ≡ 1 [ZMOD N] ∨ c ≡ -1 [ZMOD N]

private instance (N : ℕ) (c : ℤ) : Decidable (IsCoreArithmeticEqPred2458 N c) := by
  unfold IsCoreArithmeticEqPred2458; infer_instance

private def zmodDef_184 (N h : ℕ) (c : ℤ) : ZMod h :=
  if c ≡ 1 [ZMOD N] then (((c - 1) / N : ℤ) : ZMod h) else (((c + 1) / N : ℤ) : ZMod h)

private def polynomial_rings_le_lem_1496 (N h n : ℕ) (s : ZMod h) : ℚ :=
  ((h : ℚ) ^ 4)⁻¹ * ∑ x ∈ n.divisorsAntidiagonal,
    if IsCoreArithmeticEqPred2458 N x.1 ∧ zmodDef_184 N h x.1 * x.2 = s then (x.2 : ℚ) ^ 3 else 0

private noncomputable def coreArithmeticDef_424 : ℂ := 3 / (2 * π) ^ 4

private lemma matrix_abs_exists_lem_8 (N i : ℕ) : matrixDetDef_74 N ^ i = matrixDetDef_74 (N * i) := by
  induction i with
  | zero =>
    rw [pow_zero, mul_zero]
    ext a b
    fin_cases a <;> fin_cases b <;> simp [matrixDetDef_74]
  | succ i ih =>
    rw [pow_succ, ih]
    ext a b
    rw [Matrix.SpecialLinearGroup.coe_mul]
    fin_cases a <;> fin_cases b <;> simp [matrixDetDef_74, Matrix.mul_apply, Fin.sum_univ_two]
    ring

private def coreArithmeticDef_2702 (K : ℕ) : ℤ × ℤ ≃ (Fin 2 → ℤ) where
  toFun p := ![p.1 - K * p.2, p.2]
  invFun v := (v 0 + K * v 1, v 1)
  left_inv p := by simp
  right_inv v := by
    ext j
    fin_cases j <;> simp

private lemma core_arithmetic_prop_of_sum_lem_80 (M K : ℕ) (τ : ℍ) :
    (sumDef_166 M ∣[(4 : ℤ)] matrixDetDef_74 K) τ = ∑' p : ℤ × ℤ,
      if IsCoreArithmeticEqPred2458 M (p.1 - K * p.2) then 1 / ((p.1 : ℂ) * τ + p.2) ^ 4 else 0 := by
  have hden : denom (matrixDetDef_74 K) τ ≠ 0 := denom_ne_zero _ _
  rw [ModularForm.SL_slash_apply, sumDef_166, ← tsum_mul_right]
  have h1 : ∀ v : {v : Fin 2 → ℤ // v 0 ≡ 1 [ZMOD M] ∨ v 0 ≡ -1 [ZMOD M]},
      EisensteinSeries.eisSummand 4 v (matrixDetDef_74 K • τ) *
        denom (matrixDetDef_74 K) τ ^ (-(4 : ℤ)) =
        EisensteinSeries.eisSummand 4
          (Matrix.vecMul (v : Fin 2 → ℤ) (matrixDetDef_74 K : Matrix (Fin 2) (Fin 2) ℤ)) τ := by
    intro v
    rw [EisensteinSeries.eisSummand_SL2_apply, mul_comm, ← mul_assoc, ← zpow_add₀ hden]
    simp
  simp_rw [h1]
  refine (tsum_subtype {v : Fin 2 → ℤ | v 0 ≡ 1 [ZMOD M] ∨ v 0 ≡ -1 [ZMOD M]}
    (fun v ↦ EisensteinSeries.eisSummand 4
      (Matrix.vecMul v (matrixDetDef_74 K : Matrix (Fin 2) (Fin 2) ℤ)) τ)).trans ?_
  rw [← (coreArithmeticDef_2702 K).tsum_eq]
  refine tsum_congr fun p ↦ ?_
  simp only [Set.indicator, Set.mem_ofPred_eq, coreArithmeticDef_2702, Equiv.coe_fn_mk, IsCoreArithmeticEqPred2458]
  congr 1
  simp [EisensteinSeries.eisSummand, matrixDetDef_74, Matrix.vecMul, dotProduct,
    Fin.sum_univ_two, zpow_neg, one_div]
  ring_nf

private lemma core_arithmetic_prop_lem_1160 (M K : ℕ) (τ : ℍ) :
    Summable fun p : ℤ × ℤ ↦ if IsCoreArithmeticEqPred2458 M (p.1 - K * p.2) then
      1 / ((p.1 : ℂ) * τ + p.2) ^ 4 else 0 := by
  have hs : Summable fun p : ℤ × ℤ ↦ ‖EisensteinSeries.eisSummand 4 ![p.1, p.2] τ‖ :=
    (finTwoArrowEquiv ℤ).symm.summable_iff.mpr
      (EisensteinSeries.summable_norm_eisSummand (by norm_num) τ)
  refine Summable.of_norm_bounded hs fun p ↦ ?_
  split_ifs
  · simp [EisensteinSeries.eisSummand, zpow_neg, one_div]
  · simp

private lemma core_arithmetic_iff_lem_654 (M : ℕ) (x : ℤ) :
    IsCoreArithmeticEqPred2458 M (-x) ↔ IsCoreArithmeticEqPred2458 M x := by
  unfold IsCoreArithmeticEqPred2458
  constructor <;> rintro (h | h)
  · exact Or.inr (by simpa using h.neg)
  · exact Or.inl (by simpa using h.neg)
  · exact Or.inr (by simpa using h.neg)
  · exact Or.inl (by simpa using h.neg)

private lemma core_arithmetic_not_lem_14 (N h : ℕ) (hN : 2 < N) (x : ℤ) (hx : (N : ℤ) ∣ x) :
    ¬ IsCoreArithmeticEqPred2458 (N * h) x := by
  rintro (h' | h') <;>
  · have h2 := (Int.ModEq.of_mul_right (h : ℤ) (by push_cast at h'; exact h')).dvd
    have h3 : (N : ℤ) ∣ 1 := by simpa using dvd_add h2 hx
    have := Int.eq_one_of_dvd_one (by positivity) h3
    omega

private lemma core_arithmetic_prop_of_sum_lem_74 (f : ℤ × ℤ → ℂ) (hf : Summable f)
    (hneg : ∀ p, f (-p) = f p) (h0 : ∀ d, f (0, d) = 0) :
    ∑' p, f p = 2 * ∑' c : ℕ+, ∑' d : ℤ, f (c, d) := by
  rw [hf.tsum_prod, tsum_int_eq_zero_add_two_mul_tsum_pnat (fun c ↦ ?_) hf.prod]
  · simp [h0]
  · change ∑' d, f (-c, d) = ∑' d, f (c, d)
    conv_lhs => rw [← (Equiv.neg ℤ).tsum_eq]
    congr 1
    ext d
    simpa using hneg (c, d)

private lemma core_arithmetic_prop_of_sum_lem_16 (N h i : ℕ) (hN : 2 < N) (τ : ℍ) :
    (∑' p : ℤ × ℤ, if IsCoreArithmeticEqPred2458 (N * h) (p.1 - (N * i : ℕ) * p.2) then
      1 / ((p.1 : ℂ) * τ + p.2) ^ 4 else 0) = 2 * ∑' c : ℕ+, ∑' d : ℤ,
      if IsCoreArithmeticEqPred2458 (N * h) (c - (N * i : ℕ) * d) then
        1 / (((c : ℕ) : ℂ) * τ + d) ^ 4 else 0 := by
  rw [core_arithmetic_prop_of_sum_lem_74 _ (core_arithmetic_prop_lem_1160 _ _ τ) (fun p ↦ ?_) (fun d ↦ ?_)]
  · simp only [Int.cast_natCast]
  · obtain ⟨c, d⟩ := p
    simp only [Prod.fst_neg, Prod.snd_neg, Int.cast_neg]
    simp only [show -c - ((N * i : ℕ) : ℤ) * -d = -(c - (N * i : ℕ) * d) by ring,
      core_arithmetic_iff_lem_654, show -(c : ℂ) * τ + -d = -(c * τ + d) by ring, neg_pow,
      show ((-1 : ℂ)) ^ 4 = 1 by norm_num, one_mul]
  · simp only [ite_eq_right_iff]
    refine fun hc ↦ absurd hc (core_arithmetic_not_lem_14 N h hN _ ?_)
    push_cast
    exact Dvd.dvd.sub (dvd_zero _) ((dvd_mul_right _ _).mul_right _)

private lemma core_arithmetic_not_lem_28 {N : ℕ} (hN : 2 < N) {c : ℤ} (h1 : c ≡ 1 [ZMOD N])
    (h2 : c ≡ -1 [ZMOD N]) : False := by
  have h3 : (N : ℤ) ∣ 2 := by simpa using (h2.symm.trans h1).dvd
  have := Int.le_of_dvd (by norm_num) h3
  omega

private lemma core_arithmetic_prop_lem_3384 {N h i : ℕ} {c d e : ℤ}
    (H : c - ((N * i : ℕ) : ℤ) * d ≡ e [ZMOD ((N * h : ℕ) : ℤ)]) : c ≡ e [ZMOD N] := by
  rw [Int.modEq_iff_dvd] at H ⊢
  have h1 : (N : ℤ) ∣ e - (c - ((N * i : ℕ) : ℤ) * d) :=
    dvd_trans (by push_cast; exact Dvd.intro _ rfl) H
  have h2 : e - c = (e - (c - ((N * i : ℕ) : ℤ) * d)) - N * (i * d) := by push_cast; ring
  rw [h2]
  exact dvd_sub h1 (Dvd.intro _ rfl)

private lemma zmod_iff_lem_58 {N h i : ℕ} (hN : 0 < N) {c d e t : ℤ} (hc : c - e = N * t) :
    c - ((N * i : ℕ) : ℤ) * d ≡ e [ZMOD ((N * h : ℕ) : ℤ)] ↔
      ((i * d : ℤ) : ZMod h) = ((t : ℤ) : ZMod h) := by
  rw [Int.modEq_iff_dvd, ZMod.intCast_eq_intCast_iff_dvd_sub]
  have h1 : e - (c - ((N * i : ℕ) : ℤ) * d) = (N : ℤ) * -(t - i * d) := by
    push_cast; linear_combination -hc
  rw [h1, mul_neg, dvd_neg, Nat.cast_mul, mul_dvd_mul_iff_left (by exact_mod_cast hN.ne')]

private lemma zmod_iff_lem_38 (N h i : ℕ) (hN : 2 < N) (c d : ℤ) :
    IsCoreArithmeticEqPred2458 (N * h) (c - (N * i : ℕ) * d) ↔
      IsCoreArithmeticEqPred2458 N c ∧ ((i * d : ℤ) : ZMod h) = zmodDef_184 N h c := by
  have val_fld_4070 : (N : ℤ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  unfold IsCoreArithmeticEqPred2458 zmodDef_184
  by_cases h1 : c ≡ 1 [ZMOD N]
  · obtain ⟨t, ht⟩ := Int.ModEq.dvd h1.symm
    have hm : ¬ c ≡ -1 [ZMOD N] := fun h2 ↦ core_arithmetic_not_lem_28 hN h1 h2
    rw [ite_eq_left_of_eq_true _ _ (eq_true h1), ht, Int.mul_ediv_cancel_left _ val_fld_4070,
      ← zmod_iff_lem_58 (by omega) ht]
    exact ⟨fun H ↦ ⟨Or.inl h1, H.resolve_right fun H' ↦ hm (core_arithmetic_prop_lem_3384 H')⟩,
      fun H ↦ Or.inl H.2⟩
  · by_cases h2 : c ≡ -1 [ZMOD N]
    · obtain ⟨t, ht⟩ := Int.ModEq.dvd h2.symm
      have ht' : c + 1 = N * t := by rw [← ht]; ring
      rw [ite_eq_right_of_eq_false _ _ (eq_false h1), ht', Int.mul_ediv_cancel_left _ val_fld_4070,
        ← zmod_iff_lem_58 (by omega) ht]
      exact ⟨fun H ↦ ⟨Or.inr h2, H.resolve_left fun H' ↦ h1 (core_arithmetic_prop_lem_3384 H')⟩,
        fun H ↦ Or.inr H.2⟩
    · exact ⟨fun H ↦ H.elim (fun H' ↦ absurd (core_arithmetic_prop_lem_3384 H') h1)
        (fun H' ↦ absurd (core_arithmetic_prop_lem_3384 H') h2),
        fun H ↦ H.1.elim (absurd · h1) (absurd · h2)⟩

private lemma zmod_eq_lem_1054 (h : ℕ) [NeZero h] (D : ZMod h) (c : ℕ) (τ : ℍ) :
    cexp (2 * π * Complex.I * (((c : ℂ) * τ + (D.val : ℂ)) / h)) =
      ZMod.stdAddChar D * Function.Periodic.qParam h τ ^ c := by
  rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply, Function.Periodic.qParam, ← Complex.exp_nat_mul,
    ← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma zmod_prop_of_sum_lem_8 (h : ℕ) [NeZero h] (D : ZMod h) (c : ℕ+) (τ : ℍ) :
    (∑' d : ℤ, if (d : ZMod h) = D then 1 / (((c : ℕ) : ℂ) * τ + d) ^ 4 else 0) =
      ((h : ℂ) ^ 4)⁻¹ * ((2 * π) ^ 4 / 6) * ∑' m : ℕ+, (m : ℂ) ^ 3 *
        (ZMod.stdAddChar D ^ (m : ℕ) * Function.Periodic.qParam h τ ^ ((c : ℕ) * m)) := by
  have hh : (h : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne h)
  have h_ne_zero_hyp_296 : (h : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne h)
  set z : ℍ := ⟨(((c : ℕ) : ℂ) * τ + (D.val : ℂ)) / h, by
    have : 0 < ((c : ℕ) : ℝ) * τ.im / h :=
      div_pos (mul_pos (by exact_mod_cast c.pos) τ.im_pos) (by positivity)
    simp only [Complex.div_natCast_im, Complex.add_im, Complex.mul_im, Complex.natCast_re,
      Complex.natCast_im, zero_mul, add_zero, UpperHalfPlane.coe_im]
    exact this⟩ with hz
  have deriv_card_coeff_prop_lem : (z : ℂ) = (((c : ℕ) : ℂ) * τ + (D.val : ℂ)) / h := rfl
  have hinj : Function.Injective fun j : ℤ ↦ (D.val : ℤ) + h * j := by
    intro a b hab
    simpa [NeZero.ne h] using hab
  have hsupp : Function.support (fun d : ℤ ↦
      if (d : ZMod h) = D then 1 / (((c : ℕ) : ℂ) * τ + d) ^ 4 else 0) ⊆
      Set.range fun j : ℤ ↦ (D.val : ℤ) + h * j := by
    intro d hd
    by_cases h_le_hyp_12744 : (d : ZMod h) = D
    · have : ((d : ℤ) : ZMod h) = ((D.val : ℤ) : ZMod h) := by simpa using h_le_hyp_12744
      obtain ⟨j, hj⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp this.symm
      exact ⟨j, by linarith⟩
    · simp [h_le_hyp_12744] at hd
  rw [← hinj.tsum_eq hsupp]
  have h_abs_hyp_36 : ∀ j : ℤ, (if (((D.val : ℤ) + h * j : ℤ) : ZMod h) = D then
      1 / (((c : ℕ) : ℂ) * τ + (((D.val : ℤ) + h * j : ℤ) : ℂ)) ^ 4 else 0) =
      ((h : ℂ) ^ 4)⁻¹ * (1 / ((z : ℂ) + j) ^ (3 + 1)) := by
    intro j
    rw [ite_eq_left_of_eq_true _ _ (eq_true (by simp))]
    rw [deriv_card_coeff_prop_lem]
    push_cast
    field_simp
    rw [add_assoc]
  simp_rw [h_abs_hyp_36]
  rw [tsum_mul_left, EisensteinSeries.qExpansion_identity_pnat (k := 3) (by norm_num) z, deriv_card_coeff_prop_lem]
  simp_rw [zmod_eq_lem_1054, mul_pow, ← pow_mul]
  rw [show (3 + 1 : ℕ) = 4 from rfl, Complex.I_pow_four]
  norm_num [Nat.factorial]
  ring

private lemma zmod_eq_of_sum_lem_18 {h : ℕ} [NeZero h] (i : ℕ) (u s : ZMod h) (hu : u * i = 1)
    (a : ℂ) : ∑ d : ZMod h, (if s = i * d then a else 0) * ZMod.stdAddChar d =
      a * ZMod.stdAddChar (u * s) := by
  have key : ∀ d : ZMod h, s = i * d ↔ d = u * s := by
    intro d
    constructor
    · rintro rfl
      rw [← mul_assoc, hu, one_mul]
    · rintro rfl
      rw [← mul_assoc, mul_comm (i : ZMod h) u, hu, one_mul]
  simp_rw [key, ite_mul, zero_mul]
  simp

private lemma sum_zmod_mem_lem_4 (N h i : ℕ) [NeZero h] (u : ZMod h) (hu : u * i = 1) (n : ℕ) :
    ∑ d : ZMod h, (polynomial_rings_le_lem_1496 N h n (i * d) : ℂ) * ZMod.stdAddChar d =
      ((h : ℂ) ^ 4)⁻¹ * ∑ x ∈ n.divisorsAntidiagonal, if IsCoreArithmeticEqPred2458 N x.1 then
        (x.2 : ℂ) ^ 3 * ZMod.stdAddChar (u * (zmodDef_184 N h x.1 * (x.2 : ZMod h))) else 0 := by
  simp only [polynomial_rings_le_lem_1496]
  push_cast
  simp_rw [mul_assoc, ← Finset.mul_sum, Finset.sum_mul]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hx : IsCoreArithmeticEqPred2458 N x.1
  · simp only [hx, true_and, ite_true, apply_ite (Rat.cast : ℚ → ℂ), Rat.cast_pow,
      Rat.cast_natCast, Rat.cast_zero]
    exact zmod_eq_of_sum_lem_18 i u _ hu _
  · simp [hx]

private lemma has_sum_sum_zmod_prop_lem (N h i : ℕ) [NeZero h] (u : ZMod h) (hu : u * i = 1) (τ : ℍ) :
    HasSum (fun n : ℕ ↦ (∑ d : ZMod h, (polynomial_rings_le_lem_1496 N h n (i * d) : ℂ) * ZMod.stdAddChar d) *
      Function.Periodic.qParam h τ ^ n)
      (∑' c : ℕ+, if IsCoreArithmeticEqPred2458 N c then
        ((h : ℂ) ^ 4)⁻¹ * ∑' m : ℕ+, (m : ℂ) ^ 3 *
        (ZMod.stdAddChar (u * zmodDef_184 N h c) ^ (m : ℕ) *
          Function.Periodic.qParam h τ ^ ((c : ℕ) * m)) else 0) := by
  have hq : ‖Function.Periodic.qParam h τ‖ < 1 := UpperHalfPlane.norm_qParam_lt_one h τ
  set T : ℕ+ × ℕ+ → ℂ := fun p ↦ if IsCoreArithmeticEqPred2458 N p.1 then ((h : ℂ) ^ 4)⁻¹ *
    ((p.2 : ℂ) ^ 3 * (ZMod.stdAddChar (u * zmodDef_184 N h p.1) ^ (p.2 : ℕ) *
      Function.Periodic.qParam h τ ^ ((p.1 : ℕ) * p.2))) else 0 with h_step_hyp_60652
  have hT : Summable T := by
    refine Summable.of_norm_bounded (g := fun p : ℕ+ × ℕ+ ↦ ‖((h : ℂ) ^ 4)⁻¹‖ *
      ((p.2 : ℝ) ^ 3 * ‖Function.Periodic.qParam h τ‖ ^ ((p.1 : ℕ) * p.2))) ?_ ?_
    · exact (summable_prod_mul_pow 3 (r := ‖Function.Periodic.qParam (h : ℝ) τ‖)
        (by simpa using hq)).mul_left _
    · intro p
      simp only [h_step_hyp_60652]
      split_ifs
      · simp [norm_pow, ZMod.stdAddChar_apply]
      · simp only [norm_zero]
        positivity
  have h1 : (∑' c : ℕ+, if IsCoreArithmeticEqPred2458 N c then
        ((h : ℂ) ^ 4)⁻¹ * ∑' m : ℕ+, (m : ℂ) ^ 3 *
      (ZMod.stdAddChar (u * zmodDef_184 N h c) ^ (m : ℕ) *
        Function.Periodic.qParam h τ ^ ((c : ℕ) * m)) else 0) = ∑' p, T p := by
    rw [hT.tsum_prod]
    refine tsum_congr fun c ↦ ?_
    simp only [h_step_hyp_60652]
    split_ifs <;> simp [tsum_mul_left]
  rw [h1]
  have h3 := (sigmaAntidiagonalEquivProd.hasSum_iff.mpr hT.hasSum).sigma
    (fun n ↦ hasSum_fintype _)
  refine (Function.Injective.hasSum_iff PNat.coe_injective ?_).mp ?_
  · intro x hx
    have hx0 : x = 0 := by
      by_contra coeff_ne_zero_of_val_lem
      exact hx ⟨⟨x, Nat.pos_of_ne_zero coeff_ne_zero_of_val_lem⟩, rfl⟩
    subst hx0
    simp [polynomial_rings_le_lem_1496]
  · convert h3 using 1
    funext n
    simp only [Function.comp_apply, sum_zmod_mem_lem_4 N h i u hu]
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_coe_sort]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hx := (Nat.mem_divisorsAntidiagonal.mp x.2).1
    simp only [h_step_hyp_60652, sigmaAntidiagonalEquivProd, divisorsAntidiagonalFactors, Equiv.coe_fn_mk,
      PNat.mk_coe]
    by_cases hc : IsCoreArithmeticEqPred2458 N ((x : ℕ × ℕ).1 : ℤ)
    · simp only [hc, ite_true]
      rw [hx, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul,
        mul_comm (((x : ℕ × ℕ).2 : ℕ) : ZMod h)]
      ring_nf
    · simp [hc]

private lemma has_sum_sum_dvd_of_coprime_lem (N h i : ℕ) [NeZero h] (hN : 2 < N) (hi : i.Coprime h) (τ : ℍ) :
    HasSum (fun n : ℕ ↦ (∑ d : ZMod h, (polynomial_rings_le_lem_1496 N h n (i * d) : ℂ) * ZMod.stdAddChar d) *
      Function.Periodic.qParam h τ ^ n)
      (coreArithmeticDef_424 * (sumDef_166 (N * h) ∣[(4 : ℤ)] (matrixDetDef_74 N ^ i)) τ) := by
  set u : ZMod h := (((ZMod.unitOfCoprime i hi)⁻¹ : (ZMod h)ˣ) : ZMod h) with h_step_hyp_27284
  have hu : u * i = 1 := by
    rw [h_step_hyp_27284, ← ZMod.coe_unitOfCoprime i hi, ← Units.val_mul, inv_mul_cancel, Units.val_one]
  convert has_sum_sum_zmod_prop_lem N h i u hu τ using 1
  rw [matrix_abs_exists_lem_8, core_arithmetic_prop_of_sum_lem_80, core_arithmetic_prop_of_sum_lem_16 N h i hN, ← mul_assoc,
    ← tsum_mul_left]
  congr 1
  ext c
  have hiff : ∀ d : ℤ, ((i * d : ℤ) : ZMod h) = zmodDef_184 N h c ↔
      (d : ZMod h) = u * zmodDef_184 N h c := by
    intro d
    push_cast
    constructor
    · intro e
      rw [← e, ← mul_assoc, hu, one_mul]
    · intro e
      rw [e, ← mul_assoc, mul_comm (i : ZMod h) u, hu, one_mul]
  by_cases hc : IsCoreArithmeticEqPred2458 N c
  · have hcol : (fun d : ℤ ↦ if IsCoreArithmeticEqPred2458 (N * h) (c - (N * i : ℕ) * d) then
        1 / (((c : ℕ) : ℂ) * τ + d) ^ 4 else 0) = fun d : ℤ ↦
          if (d : ZMod h) = u * zmodDef_184 N h c then
            1 / (((c : ℕ) : ℂ) * τ + d) ^ 4 else 0 := by
      ext d
      simp only [zmod_iff_lem_38 N h i hN, hiff d, hc, true_and]
    rw [hcol, zmod_prop_of_sum_lem_8, coreArithmeticDef_424]
    simp only [hc, ite_true]
    field_simp
    ring
  · have hcol : (fun d : ℤ ↦ if IsCoreArithmeticEqPred2458 (N * h) (c - (N * i : ℕ) * d) then
        1 / (((c : ℕ) : ℂ) * τ + d) ^ 4 else 0) = fun _ ↦ 0 := by
      ext d
      simp only [zmod_iff_lem_38 N h i hN, hc, false_and, ite_false]
    rw [hcol]
    simp only [hc, ite_false]
    simp

theorem core_arithmetic_eq_lem_9934 : IsHasSumCoprimeSumExistsPred := by
  refine ⟨coreArithmeticDef_424, by simp [coreArithmeticDef_424, Real.pi_ne_zero], ?_⟩
  intro M h _ h_le_hyp_3720 hN
  have hM : M / h * h = M := Nat.div_mul_cancel h_le_hyp_3720
  have hM2 : 2 < M := lt_of_lt_of_le hN (Nat.div_le_self M h)
  refine ⟨fun n ↦ ∑ x ∈ n.divisorsAntidiagonal,
    if IsCoreArithmeticEqPred2458 M x.1 then (x.2 : ℤ) ^ 3 else 0,
    polynomial_rings_le_lem_1496 (M / h) h, ?_, ?_⟩
  · intro τ
    have key := has_sum_sum_dvd_of_coprime_lem M 1 0 hM2 (Nat.coprime_one_right 0) τ
    simp only [mul_one, pow_zero, SlashAction.slash_one, Nat.cast_one] at key
    convert key using 2 with n
    simp only [polynomial_rings_le_lem_1496, Nat.cast_one, one_pow, inv_one, one_mul, mul_eq_mul_right_iff]
    refine Or.inl ?_
    rw [Fintype.sum_subsingleton _ 0, AddChar.map_zero_eq_one, mul_one]
    push_cast
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp only [eq_iff_true_of_subsingleton, and_true]
    split_ifs <;> simp
  · intro i hi τ
    have key := has_sum_sum_dvd_of_coprime_lem (M / h) h i hN hi τ
    rwa [hM] at key

end Corollaries
