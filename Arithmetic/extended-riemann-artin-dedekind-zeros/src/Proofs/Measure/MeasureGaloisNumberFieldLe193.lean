module

public import Proofs.Measure.MeasureGaloisNumberField61
public import Proofs.General.LogSqrtLe12
public import Proofs.Measure.MeasurableMeasureGaloisLe3
public import Proofs.Galois.GaloisNumberFieldAlgHomLe31
public import Proofs.Galois.GaloisNumberFieldFinrank2
public import Proofs.Galois.GaloisNumberFieldDistEq8

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace aux_sym_10207

open MeasureTheory
open aux_sym_9833 aux_sym_9833.Field aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_1256.aux_sym_1069 aux_sym_10020

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

set_option maxHeartbeats 800000 in
theorem AuxNs3715.sqrt_le_lem_57 :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ h_step_22687 : ℕ, c₀ ≤ h_step_22687 → ∀ (aux_sym_10075 aux_sym_1105 c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (AuxStruct101 : aux_sym_2318 L β₀ A a c B) (R : AuxNs3715 AuxStruct101 K₀ Q cH aux_sym_10075 h_step_22687 aux_sym_1105), x₀ ≤ AuxStruct101.x →
    ∀ (X : R.AuxStruct203 → aux_sym_1797 → aux_sym_8728 AuxStruct101.w.D AuxStruct101.q) (aux_sym_7894 : Fin AuxStruct101.I → aux_sym_1797 → aux_sym_8728 AuxStruct101.w.D R.q'), R.auxDef_12946 X aux_sym_7894 →
      (∀ p ∈ R.aux_sym_4293, ∀ v : Fin AuxStruct101.I → AuxNs3964.AuxNs4072 L, (∀ b, (R.L' p).auxDef_13387 AuxStruct101.aux_sym_3042 (AuxStruct101.aux_sym_2818 p.1) (v b)) →
        aux_sym_2804 (R.auxDef_2135 p.1 p.2 v X aux_sym_7894) ≤ AuxStruct101.aux_sym_2818 p.1 * Real.sqrt AuxStruct101.I * AuxStruct101.x ^ 2) ∧
      aux_sym_2804 (R.aux_sym_4493 X aux_sym_7894) ≤ AuxStruct101.a₀ * Real.sqrt AuxStruct101.I * AuxStruct101.x ^ 4 := by
  intro β₀ A a K₀ Q cH
  obtain ⟨c2, aux_sym_514⟩ := AuxNs1279.aux_decl_282 (L := L) β₀ A a K₀ Q cH
  refine ⟨max 4 c2, fun h_step_22687 h_step_21470 aux_sym_10075 aux_sym_1105 c B => ?_⟩
  have h_step_8279 : 4 ≤ h_step_22687 := le_trans (le_max_left _ _) h_step_21470
  obtain ⟨aux_sym_9368, hx2⟩ := aux_sym_514 h_step_22687 (le_trans (le_max_right _ _) h_step_21470) aux_sym_10075 aux_sym_1105 c B
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) := ⟨_, rfl⟩
  have aux_sym_1538 : (1 : ℝ) ≤ d := by rw [hd]; exact_mod_cast Fintype.card_pos
  have aux_sym_6653 : (0 : ℝ) ≤ d := by linarith
  obtain ⟨aux_sym_5432, h_step_4308⟩ : ∃ aux_sym_5432 : ℝ, aux_sym_5432 = (a + 12) * cH + 10 * (a + 8) := ⟨_, rfl⟩
  obtain ⟨aux_sym_8455, h_step_1054⟩ : ∃ aux_sym_8455 : ℝ,
      aux_sym_8455 = 40 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * ((a + 12) * cH + 11 * (a + 31)) := ⟨_, rfl⟩
  obtain ⟨aux_sym_9616, -, hx3⟩ := LogSqrtNs7.aux_decl_39 d (max 1 aux_sym_5432) (max 1 aux_sym_8455) aux_sym_6653
    (le_trans zero_le_one (le_max_left _ _)) (le_trans zero_le_one (le_max_left _ _))
  refine ⟨max (max aux_sym_9368 aux_sym_9616) 16, fun AuxStruct101 R hx X aux_sym_7894 h_step_4137 => ?_⟩
  haveI := AuxStruct101.fld_337
  have h_step_30910 : aux_sym_9368 ≤ AuxStruct101.x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have h_step_13223 : aux_sym_9616 ≤ AuxStruct101.x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have h_step_49250 : (16 : ℝ) ≤ AuxStruct101.x := le_trans (le_max_right _ _) hx
  obtain ⟨-, h_step_50795, -⟩ := hx2 AuxStruct101 R h_step_30910
  have hx1 : (1 : ℝ) ≤ AuxStruct101.x := by linarith
  have hx0 : (0 : ℝ) < AuxStruct101.x := by linarith
  have h_step_13038 : 0 ≤ Real.log AuxStruct101.x := Real.log_nonneg hx1
  have h_step_11413 : 0 < Real.log AuxStruct101.x := Real.log_pos (by linarith)
  have h_step_13788 : Real.log AuxStruct101.x ≤ AuxStruct101.x := by have := Real.log_le_sub_one_of_pos hx0; linarith
  have hcc : 1 ≤ c := le_trans R.fld_471 R.fld_2797
  have hT : (100 : ℝ) ≤ AuxStruct101.sc.T := AuxStruct101.sc.aux_sym_5686
  have h_step_13241 : AuxStruct101.sc.T ≤ AuxStruct101.sc.T ^ c := le_self_pow₀ (by linarith) (by omega)
  have h_step_35652 : AuxStruct101.sc.T ≤ AuxStruct101.h := le_trans h_step_13241 AuxStruct101.aux_sym_4392.fld_2143
  have hh : 0 < AuxStruct101.h := by linarith
  have h_step_36435 : AuxStruct101.h ≤ AuxStruct101.h * AuxStruct101.sc.T := le_mul_of_one_le_right (by linarith) (by linarith)
  have h_step_50605 : AuxStruct101.h ≤ AuxStruct101.sc.lo :=
    le_trans h_step_36435 (le_trans (le_self_pow₀ (by nlinarith) (by omega)) AuxStruct101.aux_sym_4392.aux_sym_4805)
  have h_step_11548 : (1 : ℝ) ≤ AuxStruct101.sc.lo := by linarith
  have ha0 : 0 < AuxStruct101.a₀ := by show 0 < AuxStruct101.h * AuxStruct101.x; exact mul_pos hh hx0
  have h_step_18536 : (AuxStruct101.aux_sym_3042 : ℝ) ≤ AuxStruct101.x * Real.log AuxStruct101.x ^ 2 + 1 := by
    unfold aux_sym_2318.aux_sym_3042; exact (Nat.ceil_lt_add_one (mul_nonneg hx0.le (sq_nonneg _))).le
  have h_step_14225 : 1 ≤ AuxStruct101.aux_sym_3042 := by unfold aux_sym_2318.aux_sym_3042; exact Nat.ceil_pos.mpr (mul_pos hx0 (pow_pos h_step_11413 2))
  have h_step_9174 : (1 : ℝ) ≤ AuxStruct101.aux_sym_3042 := by exact_mod_cast h_step_14225
  have h_step_54865 : (0 : ℝ) < R.q₀ := by exact_mod_cast R.prime_fld_3.pos
  have h_step_31063 : (1 : ℝ) ≤ R.q₀ := by exact_mod_cast R.prime_fld_3.one_lt.le
  have aux_sym_4735 : 1 ≤ aux_sym_5432 := by
    have ha := R.fld_404
    have h_step_39626 : (1 : ℝ) ≤ cH := by exact_mod_cast R.fld_471
    rw [h_step_4308]; nlinarith
  have hxq : AuxStruct101.x ≤ (R.q₀ : ℝ) :=
    calc AuxStruct101.x = AuxStruct101.x ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ AuxStruct101.x ^ aux_sym_5432 := Real.rpow_le_rpow_of_exponent_le hx1 aux_sym_4735
      _ ≤ R.q₀ := by rw [h_step_4308]; exact R.fld_986
  have h_step_34006 : 2 ≤ Real.log R.q₀ := by
    rw [Real.le_log_iff_exp_le h_step_54865]
    have he := Real.exp_one_lt_d9
    have he0 := Real.exp_pos 1
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    nlinarith
  have h_step_49658 : 0 ≤ Real.log R.q₀ := by linarith
  have h_step_34260 : Real.log R.q₀ ≤ Real.log 2 + max 1 aux_sym_5432 * Real.log AuxStruct101.x := by
    have h1 : Real.log R.q₀ ≤ Real.log (2 * AuxStruct101.x ^ aux_sym_5432) :=
      Real.log_le_log h_step_54865 (by rw [h_step_4308]; exact R.fld_2985)
    rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hx0 _).ne', Real.log_rpow hx0] at h1
    have := mul_le_mul_of_nonneg_right (le_max_right 1 aux_sym_5432) h_step_13038
    linarith
  have h_step_34391 : (100 : ℝ) ≤ R.Z := R.aux_sym_5516
  have h_step_38502 : 0 ≤ Real.log R.Z := Real.log_nonneg (by linarith)
  have h_step_46810 : Real.log R.Z ≤ max 1 aux_sym_8455 * Real.log AuxStruct101.x := by
    have h1 := Real.log_le_log (by linarith) R.aux_sym_3820
    rw [Real.log_rpow hx0] at h1
    have h2 : (40 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * ((a + 12) * cH + 11 * (a + 31))) * Real.log AuxStruct101.x ≤
        max 1 aux_sym_8455 * Real.log AuxStruct101.x :=
      mul_le_mul_of_nonneg_right (by rw [← h_step_1054]; exact le_max_right 1 aux_sym_8455) h_step_13038
    push_cast at h1 h2 ⊢
    linarith
  have h_step_1383 : AuxStruct101.x * Real.log AuxStruct101.x ^ 2 ≤ R.Z := by
    have h3 : AuxStruct101.x * Real.log AuxStruct101.x ^ 2 ≤ AuxStruct101.x ^ 3 := by
      have : Real.log AuxStruct101.x ^ 2 ≤ AuxStruct101.x ^ 2 := pow_le_pow_left₀ h_step_13038 h_step_13788 2
      calc AuxStruct101.x * Real.log AuxStruct101.x ^ 2 ≤ AuxStruct101.x * AuxStruct101.x ^ 2 := mul_le_mul_of_nonneg_left this hx0.le
        _ = AuxStruct101.x ^ 3 := by ring
    have h4 : AuxStruct101.x ^ (3 : ℕ) ≤ AuxStruct101.x ^ (4 * (a + 30)) := by
      rw [← Real.rpow_natCast]
      apply Real.rpow_le_rpow_of_exponent_le hx1
      have := R.fld_404
      push_cast
      linarith
    have h5 : AuxStruct101.x ^ (4 * (a + 30)) ≤ R.Z :=
      le_trans (le_mul_of_one_le_left (Real.rpow_pos_of_pos hx0 _).le (one_le_pow₀ h_step_31063)) R.alg_hom_card_fld
    linarith
  have h_step_42392 := hx3 AuxStruct101.x h_step_13223 (Real.log R.q₀) (Real.log R.Z) AuxStruct101.aux_sym_3042 h_step_49658 h_step_34260 h_step_38502 h_step_46810
    (Nat.cast_nonneg _) h_step_18536
  have h_step_1847 : (R.q' : ℝ) = (Q : ℝ) ^ R.r' * (R.q₀ : ℝ) ^ AuxStruct101.sc.n := by simp [AuxNs3715.q']
  have h_step_27720 : (0 : ℝ) < R.q' := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne R.q')
  have h_step_2772 : (1 : ℝ) ≤ AuxStruct101.sc.lo ^ 3 := one_le_pow₀ h_step_11548
  have h_step_22689 : (R.q' : ℝ) * AuxStruct101.sc.lo ^ 3 ≤ AuxStruct101.q := by rw [h_step_1847]; exact R.fld_1505
  have h_step_32714 : (R.q' : ℝ) ≤ AuxStruct101.q := by nlinarith
  have h_step_29451 : Real.log R.q' ≤ Real.log AuxStruct101.q := Real.log_le_log h_step_27720 h_step_32714
  have h_step_7959 : Real.log AuxStruct101.q ≤ 2 * AuxStruct101.x ^ 2 := AuxStruct101.aux_sym_1894
  have hN : (AuxStruct101.N : ℝ) ≤ AuxStruct101.I * AuxStruct101.x := by
    have h := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin AuxStruct101.N)))
      (t := (Finset.univ : Finset (Fin AuxStruct101.I))) (f := AuxStruct101.aux_sym_7739) (by intro x _; exact Finset.mem_univ _)
    rw [Finset.card_univ, Fintype.card_fin] at h
    have h' : (AuxStruct101.N : ℝ) = ∑ b : Fin AuxStruct101.I,
        (((Finset.univ.filter fun ν => AuxStruct101.aux_sym_7739 ν = b).card : ℕ) : ℝ) := by exact_mod_cast h
    rw [h']
    calc ∑ b : Fin AuxStruct101.I, (((Finset.univ.filter fun ν => AuxStruct101.aux_sym_7739 ν = b).card : ℕ) : ℝ)
        ≤ ∑ _b : Fin AuxStruct101.I, AuxStruct101.x := Finset.sum_le_sum fun b _ => AuxStruct101.finset_card_fld b
      _ = AuxStruct101.I * AuxStruct101.x := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hpc : (R.aux_decl_444 : ℝ) ≤ 3 * Real.log R.q₀ := by
    unfold AuxNs3715.aux_decl_444 AuxNs3715.auxDef_5804 AuxNs3715.aux_sym_3124
    have hη : 0 < AuxStruct101.η := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) AuxStruct101.fld_2507
    have hM : (1 : ℝ) ≤ R.M₀ := by exact_mod_cast R.fld_972
    exact aux_le_lem_7306 (div_pos hη (by linarith))
      (le_trans (div_le_self hη.le hM) (le_trans AuxStruct101.fld_1681 (by norm_num))) h_step_34006
  have hI0 : (0 : ℝ) ≤ AuxStruct101.I := Nat.cast_nonneg _
  have h_step_32987 : (Fintype.card R.AuxStruct203 : ℝ) + AuxStruct101.I ≤ AuxStruct101.I * (AuxStruct101.x + 3 * Real.log R.q₀ + 1) := by
    have : Fintype.card R.AuxStruct203 = AuxStruct101.N + AuxStruct101.I * R.aux_decl_444 := by
      simp [AuxNs3715.AuxStruct203, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    rw [this]
    push_cast
    have h1 := mul_le_mul_of_nonneg_left hpc hI0
    linarith
  have h_step_45764 : (Fintype.card AuxStruct101.w.D : ℝ) = d := by rw [hd, AuxNs6602.alg_hom_card_eq_lem_2 AuxStruct101.w.toAuxStruct6]
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = 2 * d * (AuxStruct101.x + 3 * Real.log R.q₀ + 1) := ⟨_, rfl⟩
  have hS0 : 0 ≤ S := by rw [hS]; have := mul_nonneg aux_sym_6653 (by linarith : (0 : ℝ) ≤ AuxStruct101.x + 3 * Real.log R.q₀ + 1); linarith
  have h_step_34892 : ((Fintype.card R.AuxStruct203 : ℝ) + AuxStruct101.I) * (d * (2 * AuxStruct101.x ^ 2)) ≤ AuxStruct101.I * (AuxStruct101.x ^ 2 * S) := by
    have := mul_le_mul_of_nonneg_right h_step_32987 (mul_nonneg aux_sym_6653 (by positivity : (0 : ℝ) ≤ 2 * AuxStruct101.x ^ 2))
    rw [hS]; linarith
  have hP0 : (0 : ℝ) ≤ Fintype.card R.AuxStruct203 := Nat.cast_nonneg _
  have hUp : AuxNs2909 fun o => ((fun k => X k o), fun b => aux_sym_7894 b o) := h_step_4137
  have h_step_35108 : AuxNs2909 (fun o b => aux_sym_7894 b o) := aux_sym_10511 (E := fun o k => X k o) hUp
  have h_step_612 : ∀ b, AuxNs2909 (aux_sym_7894 b) := fun b => ((aux_iff_lem_1763 (E := fun b o => aux_sym_7894 b o)).1 h_step_35108).1 b
  let e : (R.AuxStruct203 → aux_sym_8728 AuxStruct101.w.D AuxStruct101.q) × (Fin AuxStruct101.I → aux_sym_8728 AuxStruct101.w.D R.q') ≃
      (R.AuxStruct203 → aux_sym_8728 AuxStruct101.w.D AuxStruct101.q) × (Fin AuxStruct101.I → aux_sym_8728 AuxStruct101.w.D R.q') :=
    { toFun := fun z => (fun k => z.1 k + zmodDef_268 (AuxStruct101.w.aux_decl_33 1) AuxStruct101.q (-aux_sym_1850 (AuxStruct101.w.aux_decl_33 1) (z.2 (R.auxDef_8728 k))), z.2)
      invFun := fun z => (fun k => z.1 k - zmodDef_268 (AuxStruct101.w.aux_decl_33 1) AuxStruct101.q (-aux_sym_1850 (AuxStruct101.w.aux_decl_33 1) (z.2 (R.auxDef_8728 k))), z.2)
      left_inv := fun z => Prod.ext (funext fun k => add_sub_cancel_right _ _) rfl
      right_inv := fun z => Prod.ext (funext fun k => sub_add_cancel _ _) rfl }
  have h_step_27866 : AuxNs2909 (aux_sym_352 (fun o k => R.auxDef_7638 X aux_sym_7894 k o) (fun o b => aux_sym_7894 b o)) := aux_lem_17925 hUp e
  have h_step_43301 : AuxNs2909 (fun o k => R.auxDef_7638 X aux_sym_7894 k o) := aux_sym_9113 h_step_27866
  have h_step_24999 : aux_sym_2804 (R.aux_sym_4146 X aux_sym_7894) ^ 2 = R.logCardDef_2 := by
    unfold AuxNs3715.aux_sym_4146
    rw [aux_eq_lem_12804 h_step_43301.1, log_card_eq_lem_8 h_step_43301]
    unfold AuxNs3715.logCardDef_2
    simp only [Fintype.card_fun, ZMod.card, Nat.cast_pow, Real.log_pow]
    ring
  have h_step_27513 : R.logCardDef_2 ≤ AuxStruct101.I * (AuxStruct101.x ^ 2 * S) := by
    unfold AuxNs3715.logCardDef_2
    rw [h_step_45764]
    have h1 := mul_le_mul_of_nonneg_left h_step_7959 (mul_nonneg hP0 aux_sym_6653)
    have h0 := mul_nonneg hI0 (mul_nonneg aux_sym_6653 (by positivity : (0 : ℝ) ≤ 2 * AuxStruct101.x ^ 2))
    linarith
  have h_step_44322 : aux_sym_2804 (R.aux_sym_4146 X aux_sym_7894) ≤ Real.sqrt AuxStruct101.I * (AuxStruct101.x * Real.sqrt S) := by
    rw [← Real.sqrt_sq (aux_sym_6881 (R.aux_sym_4146 X aux_sym_7894))]
    exact LogSqrtNs7.aux_le_lem_468 hI0 hx0.le (by rw [h_step_24999]; exact h_step_27513)
  have h_step_55675 : auxDef_10189 (fun o => ((fun b => zmodDef_268 (AuxStruct101.w.aux_decl_33 1) (Q ^ R.r') (AuxStruct101.w.algHomDef_175 1 (aux_sym_7894 b) o)),
      fun k => R.auxDef_7638 X aux_sym_7894 k o)) (fun o => ((fun k => X k o), fun b => aux_sym_7894 b o)) := by
    intro ω ω' hω
    obtain ⟨h1, h2⟩ := Prod.mk.inj hω
    have hX : ∀ k, X k ω = X k ω' := fun k => congrFun h1 k
    have h_step_42629 : ∀ b, aux_sym_7894 b ω = aux_sym_7894 b ω' := fun b => congrFun h2 b
    simp only [AuxNs3715.auxDef_7638, aux_sym_9833.Field.AuxNs305.AuxNs1686.auxDef_6287, aux_sym_9833.Field.AuxNs305.AuxNs1686.algHomDef_175, hX, h_step_42629]
  have hL2 : Loc (fun o => ((fun b => zmodDef_268 (AuxStruct101.w.aux_decl_33 1) (Q ^ R.r') (AuxStruct101.w.algHomDef_175 1 (aux_sym_7894 b) o)),
      fun k => R.auxDef_7638 X aux_sym_7894 k o)) := by
    obtain ⟨I, hI⟩ := hUp.1
    exact ⟨I, fun ω ω' hω => h_step_55675 ω ω' (hI hω)⟩
  have hcard : Real.log (Fintype.card ((R.AuxStruct203 → aux_sym_8728 AuxStruct101.w.D AuxStruct101.q) × (Fin AuxStruct101.I → aux_sym_8728 AuxStruct101.w.D R.q'))) =
      Fintype.card R.AuxStruct203 * (Fintype.card AuxStruct101.w.D * Real.log AuxStruct101.q) +
        AuxStruct101.I * (Fintype.card AuxStruct101.w.D * Real.log R.q') := by
    rw [Fintype.card_prod, Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
      (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
    simp only [Fintype.card_fun, ZMod.card, Nat.cast_pow, Real.log_pow, Fintype.card_fin]
    try ring
  have h_step_17489 : aux_sym_2804 (R.aux_sym_4354 X aux_sym_7894) ^ 2 ≤ AuxStruct101.I * (AuxStruct101.x ^ 2 * S) := by
    unfold AuxNs3715.aux_sym_4354
    rw [aux_eq_lem_12804 hL2]
    refine le_trans (aux_le_lem_9674 hUp.1 h_step_55675) ?_
    rw [log_card_eq_lem_8 hUp, hcard, h_step_45764]
    have e1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h_step_7959 aux_sym_6653) hP0
    have e2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h_step_29451.trans h_step_7959) aux_sym_6653) hI0
    linarith only [e1, e2, h_step_34892]
  have aux_sym_4641 : aux_sym_2804 (R.aux_sym_4354 X aux_sym_7894) ≤ Real.sqrt AuxStruct101.I * (AuxStruct101.x * Real.sqrt S) := by
    rw [← Real.sqrt_sq (aux_sym_6881 (R.aux_sym_4354 X aux_sym_7894))]
    exact LogSqrtNs7.aux_le_lem_468 hI0 hx0.le h_step_17489
  have h_step_39703 : ∀ p ∈ R.aux_sym_4293, (p.1.1.P : ℕ) ≤ R.q₀ ^ 2 := by
    intro p hp
    have hK : K₀ < (p.1.1.P : ℕ) := (Finset.mem_filter.1 hp).2
    rcases (R.mem_supp p.1).1 p.2 with h | h
    · exact h.2
    · have := R.fld_1327; omega
  have hmn : AuxStruct101.aux_sym_3042 ≤ R.sc'.n := by rw [R.n'_eq]; unfold aux_sym_2318.aux_sym_3042; exact Nat.ceil_mono h_step_1383
  obtain ⟨aux_sym_6687, h_step_29834⟩ : ∃ aux_sym_6687 : ℝ, aux_sym_6687 = Real.sqrt (d * AuxStruct101.aux_sym_3042 * Real.log R.Z + 1) := ⟨_, rfl⟩
  have h_step_5343 : 0 ≤ d * AuxStruct101.aux_sym_3042 * Real.log R.Z + 1 := by
    exact add_nonneg (mul_nonneg (mul_nonneg aux_sym_6653 (Nat.cast_nonneg AuxStruct101.aux_sym_3042)) h_step_38502) zero_le_one
  have aux_sym_2202 : ∀ p ∈ R.aux_sym_4293, ∀ v : Fin AuxStruct101.I → AuxNs3964.AuxNs4072 L,
      (∀ b, (R.L' p).auxDef_13387 AuxStruct101.aux_sym_3042 (AuxStruct101.aux_sym_2818 p.1) (v b)) → aux_sym_2804 (R.auxDef_2135 p.1 p.2 v X aux_sym_7894) ≤
      AuxStruct101.aux_sym_2818 p.1 * (Real.sqrt AuxStruct101.I * (aux_sym_6687 + AuxStruct101.x * Real.sqrt S)) := by
    intro p hp v aux_sym_6589
    have h_step_25930 : (5 : ℝ) ≤ (p.1.1.P : ℕ) := by exact_mod_cast (R.pl p.1 p.2).aux_sym_10850
    have hP0 : (0 : ℝ) < (p.1.1.P : ℕ) := by linarith only [h_step_25930]
    have h_step_27993 : 0 < AuxStruct101.aux_sym_2818 p.1 := by
      unfold aux_sym_2318.aux_sym_2818; exact div_pos (mul_pos (by linarith only [h_step_9174]) ha0) hP0
    have h_step_1921 := R.fld_1504 p.1 p.2
    have hZT : R.Z ≤ R.sc'.T :=
      le_trans (le_self_pow₀ (by linarith only [h_step_34391] : (1 : ℝ) ≤ R.Z) (by omega : h_step_22687 ≠ 0)) h_step_1921.2.1
    have h_step_42946 : (R.L' p).g.β ≤ AuxStruct101.aux_sym_2818 p.1 := by
      show (R.pl p.1 p.2).g.β ≤ _
      rw [R.fld_551, R.β_eq]
      unfold aux_sym_2318.aux_sym_2818 aux_sym_2318.a₀
      have h_step_8840 : ((p.1.1.P : ℕ) : ℝ) ≤ (R.q₀ : ℝ) ^ 3 := by
        have : ((p.1.1.P : ℕ) : ℝ) ≤ (R.q₀ : ℝ) ^ 2 := by exact_mod_cast h_step_39703 p hp
        exact le_trans this (pow_le_pow_right₀ h_step_31063 (by norm_num))
      have hhx : 0 < AuxStruct101.h * AuxStruct101.x := mul_pos hh hx0
      calc AuxStruct101.h * AuxStruct101.x / (R.q₀ : ℝ) ^ 3 ≤ AuxStruct101.h * AuxStruct101.x / ((p.1.1.P : ℕ) : ℝ) :=
            div_le_div_of_nonneg_left hhx.le hP0 h_step_8840
        _ ≤ AuxStruct101.aux_sym_3042 * (AuxStruct101.h * AuxStruct101.x) / ((p.1.1.P : ℕ) : ℝ) :=
            div_le_div_of_nonneg_right (le_mul_of_one_le_left hhx.le h_step_9174) hP0.le
    have aux_sym_7163 : ∀ b, AuxNs5212 AuxStruct101.w R.sc' R.aux_sym_2847 R.B' AuxStruct101.aux_sym_3042 ((R.L' p).aux_sym_8338 (v b)) := fun b => by
      obtain ⟨-, -, -, hon, -⟩ := aux_sym_6589 b
      exact ⟨h_step_14225, hmn, (R.L' p).g, (R.L' p).aux_sym_7415, (R.L' p).fld_2971, hon⟩
    have hb : ∀ b, aux_sym_2804 ((R.L' p).A • R.ℛ.aux_sym_3555 ((R.L' p).aux_sym_8338 (v b)) R.q' (aux_sym_7894 b)) ^ 2 ≤
        AuxStruct101.aux_sym_2818 p.1 ^ 2 * (d * AuxStruct101.aux_sym_3042 * Real.log R.Z + 1) := by
      intro b
      obtain ⟨-, -, hAv, hon, -⟩ := aux_sym_6589 b
      have := AuxNs5123.alg_hom_log_le_lem_6 (R.L' p) R.fld_1098 hZT h_step_27993 hon h_step_14225 hmn hAv h_step_42946 h_step_50795 (h_step_612 b)
      rw [hd]; exact this
    have hy : ∀ b, AuxNs3846 ((R.L' p).A • R.ℛ.aux_sym_3555 ((R.L' p).aux_sym_8338 (v b)) R.q' (aux_sym_7894 b)) := fun b =>
      (R.ℛ.aux_sym_3123 (aux_sym_7894 b) (aux_sym_7163 b) h_step_50795 (h_step_612 b)).smul _
    have hf : ∀ b, aux_sym_34 (aux_sym_7894 b) ((R.L' p).A • R.ℛ.aux_sym_3555 ((R.L' p).aux_sym_8338 (v b)) R.q' (aux_sym_7894 b)) := fun b =>
      AuxNs5123.of_nnreal_lem_478 AuxStruct101.w (R.ℛ.fix (aux_sym_7894 b) (aux_sym_7163 b) h_step_50795 (h_step_612 b)) _
    have aux_sym_903 := AuxNs5123.finset_sum_eq_lem_74 AuxStruct101.w (X := aux_sym_7894) h_step_35108
      (fun b => (R.L' p).A • R.ℛ.aux_sym_3555 ((R.L' p).aux_sym_8338 (v b)) R.q' (aux_sym_7894 b)) hy hf
    have h_step_15241 : aux_sym_2804 (aux_sym_4518 Finset.univ fun b => (R.L' p).A • R.ℛ.aux_sym_3555 ((R.L' p).aux_sym_8338 (v b)) R.q' (aux_sym_7894 b)) ≤
        AuxStruct101.aux_sym_2818 p.1 * (Real.sqrt AuxStruct101.I * aux_sym_6687) := by
      apply LogSqrtNs7.aux_le_lem_3979
        (mul_nonneg h_step_27993.le (mul_nonneg (Real.sqrt_nonneg _) (by rw [h_step_29834]; exact Real.sqrt_nonneg _)))
      rw [aux_sym_903]
      calc ∑ b, aux_sym_2804 ((R.L' p).A • R.ℛ.aux_sym_3555 ((R.L' p).aux_sym_8338 (v b)) R.q' (aux_sym_7894 b)) ^ 2
          ≤ ∑ _b : Fin AuxStruct101.I, AuxStruct101.aux_sym_2818 p.1 ^ 2 * (d * AuxStruct101.aux_sym_3042 * Real.log R.Z + 1) :=
            Finset.sum_le_sum fun b _ => hb b
        _ = (AuxStruct101.aux_sym_2818 p.1 * (Real.sqrt AuxStruct101.I * aux_sym_6687)) ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_pow, mul_pow,
              Real.sq_sqrt hI0, h_step_29834, Real.sq_sqrt h_step_5343]
            ring
    calc aux_sym_2804 (R.auxDef_2135 p.1 p.2 v X aux_sym_7894)
        ≤ aux_sym_2804 (aux_sym_4518 Finset.univ fun b => (R.L' p).A • R.ℛ.aux_sym_3555 ((R.L' p).aux_sym_8338 (v b)) R.q' (aux_sym_7894 b)) +
            aux_sym_2804 ((AuxStruct101.aux_sym_2818 p.1).toNNReal • R.aux_sym_4146 X aux_sym_7894) := AuxNs5123.aux_le_lem_3726 _ _
      _ ≤ AuxStruct101.aux_sym_2818 p.1 * (Real.sqrt AuxStruct101.I * aux_sym_6687) + AuxStruct101.aux_sym_2818 p.1 * (Real.sqrt AuxStruct101.I * (AuxStruct101.x * Real.sqrt S)) := by
            rw [aux_eq_lem_14871, Real.coe_toNNReal _ h_step_27993.le]
            exact add_le_add h_step_15241 (mul_le_mul_of_nonneg_left h_step_44322 h_step_27993.le)
      _ = AuxStruct101.aux_sym_2818 p.1 * (Real.sqrt AuxStruct101.I * (aux_sym_6687 + AuxStruct101.x * Real.sqrt S)) := by ring
  refine ⟨fun p hp v aux_sym_6589 => ?_, ?_⟩
  · have h_step_27993 : 0 ≤ AuxStruct101.aux_sym_2818 p.1 := by
      unfold aux_sym_2318.aux_sym_2818
      exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) ha0.le) (Nat.cast_nonneg _)
    calc aux_sym_2804 (R.auxDef_2135 p.1 p.2 v X aux_sym_7894) ≤ AuxStruct101.aux_sym_2818 p.1 * (Real.sqrt AuxStruct101.I * (aux_sym_6687 + AuxStruct101.x * Real.sqrt S)) :=
          aux_sym_2202 p hp v aux_sym_6589
      _ ≤ AuxStruct101.aux_sym_2818 p.1 * (Real.sqrt AuxStruct101.I * AuxStruct101.x ^ 2) := by
          apply mul_le_mul_of_nonneg_left _ h_step_27993
          apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
          rw [h_step_29834, hS]; exact h_step_42392.1
      _ = AuxStruct101.aux_sym_2818 p.1 * Real.sqrt AuxStruct101.I * AuxStruct101.x ^ 2 := by ring
  · have h_step_19783 : 0 ≤ AuxStruct101.aux_sym_2363 := by unfold aux_sym_2318.aux_sym_2363; exact mul_nonneg (by positivity) ha0.le
    have hu : aux_sym_2804 (R.aux_sym_4493 X aux_sym_7894) ≤ AuxStruct101.aux_sym_2363 * (Real.sqrt AuxStruct101.I * (AuxStruct101.x * Real.sqrt S)) := by
      unfold AuxNs3715.aux_sym_4493
      rw [aux_eq_lem_14871, Real.coe_toNNReal          _ h_step_19783]
      exact mul_le_mul_of_nonneg_left         aux_sym_4641 h_step_19783
    have h2 : 2 * Real.sqrt S ≤               AuxStruct101.x := by rw [hS]; exact h_step_42392.2
    have hI' : 0 ≤ AuxStruct101.a₀ * Real.sqrt     AuxStruct101.I := mul_nonneg ha0.le (Real.sqrt_nonneg _)
    calc aux_sym_2804 (R.aux_sym_4493 X aux_sym_7894) ≤ AuxStruct101.aux_sym_2363 * (Real.sqrt AuxStruct101.I * (AuxStruct101.x * Real.sqrt S)) := hu
      _ = AuxStruct101.a₀ * Real.sqrt AuxStruct101.I    * (AuxStruct101.x ^ 3 * (2 * Real.sqrt S)) := by unfold aux_sym_2318.aux_sym_2363; ring
      _ ≤ AuxStruct101.a₀ * Real.sqrt AuxStruct101.I    * (AuxStruct101.x ^ 3 * AuxStruct101.x) := by
          apply mul_le_mul_of_nonneg_left     _ hI'
          exact mul_le_mul_of_nonneg_left     h2 (pow_nonneg hx0.le 3)
      _ = AuxStruct101.a₀ * Real.sqrt AuxStruct101.I    * AuxStruct101.x ^ 4 := by ring

end aux_sym_10207

namespace aux_sym_10207.MeasureGaloisNs114

open aux_sym_9833 aux_sym_9833.Field aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem sqrt_le_lem_53 :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ h_step_22687 : ℕ, c₀ ≤ h_step_22687 → ∀ (aux_sym_10075 aux_sym_1105 c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (AuxStruct101 : aux_sym_2318 L β₀ A a c B) (R : AuxNs3715 AuxStruct101 K₀ Q cH aux_sym_10075 h_step_22687 aux_sym_1105), x₀ ≤ AuxStruct101.x →
    ∀ p ∈ R.aux_sym_4293, ∀ v : Fin AuxStruct101.I → AuxNs3964.AuxNs4072 L, (∀ b, (R.L' p).auxDef_13387 AuxStruct101.aux_sym_3042 (AuxStruct101.aux_sym_2818 p.1) (v b)) →
    ∀ (X : R.AuxStruct203 → aux_sym_1797 → aux_sym_8728 AuxStruct101.w.D AuxStruct101.q) (aux_sym_7894 : Fin AuxStruct101.I → aux_sym_1797 → aux_sym_8728 AuxStruct101.w.D R.q'), R.auxDef_12946 X aux_sym_7894 →
      aux_sym_2804 (R.auxDef_2135 p.1 p.2 v X aux_sym_7894) ≤ AuxStruct101.aux_sym_2818 p.1 * Real.sqrt AuxStruct101.I * AuxStruct101.x ^ 2 := by
  intro β₀ A a K₀ Q cH
  obtain ⟨c₀, hc₀⟩ := AuxNs3715.sqrt_le_lem_57 (L := L) β₀ A a K₀ Q cH
  refine ⟨c₀, fun h_step_22687 h_step_21470 aux_sym_10075 aux_sym_1105 c B => ?_⟩
  obtain ⟨x₀, hx₀⟩ := hc₀ h_step_22687 h_step_21470 aux_sym_10075 aux_sym_1105 c B
  exact ⟨x₀, fun AuxStruct101 R hx p hp v aux_sym_6589 X aux_sym_7894 h_step_4137 => (hx₀ AuxStruct101 R hx X aux_sym_7894 h_step_4137).1 p hp v aux_sym_6589⟩

theorem sqrt_le_lem_77 :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ h_step_22687 : ℕ, c₀ ≤ h_step_22687 → ∀ (aux_sym_10075 aux_sym_1105 c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (AuxStruct101 : aux_sym_2318 L β₀ A a c B) (R : AuxNs3715 AuxStruct101 K₀ Q cH aux_sym_10075 h_step_22687 aux_sym_1105), x₀ ≤ AuxStruct101.x →
    ∀ (X : R.AuxStruct203 → aux_sym_1797 → aux_sym_8728 AuxStruct101.w.D AuxStruct101.q) (aux_sym_7894 : Fin AuxStruct101.I → aux_sym_1797 → aux_sym_8728 AuxStruct101.w.D R.q'), R.auxDef_12946 X aux_sym_7894 →
      aux_sym_2804 (R.aux_sym_4493 X aux_sym_7894) ≤ AuxStruct101.a₀ * Real.sqrt AuxStruct101.I * AuxStruct101.x ^ 4 := by
  intro β₀ A a K₀ Q cH
  obtain ⟨c₀, hc₀⟩ := AuxNs3715.sqrt_le_lem_57 (L := L) β₀ A a K₀ Q cH
  refine ⟨c₀, fun h_step_22687 h_step_21470 aux_sym_10075 aux_sym_1105 c B => ?_⟩
  obtain ⟨x₀, hx₀⟩ := hc₀ h_step_22687 h_step_21470 aux_sym_10075 aux_sym_1105 c B
  exact ⟨x₀, fun AuxStruct101 R hx X aux_sym_7894 h_step_4137 => (hx₀ AuxStruct101 R hx X aux_sym_7894 h_step_4137).2⟩

end aux_sym_10207.MeasureGaloisNs114

end
