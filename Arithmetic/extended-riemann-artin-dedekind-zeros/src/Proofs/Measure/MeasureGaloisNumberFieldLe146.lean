module

public import Proofs.Measure.MeasureGaloisNumberField138
public import Proofs.ZMod.ZmodPrimeNnreal25
public import Proofs.Galois.GaloisNumberFieldAlgHomLe21
public import Proofs.Measure.MeasurableMeasureGaloisLe3
public import Proofs.Galois.GaloisNumberFieldFinrankEq6
public import Proofs.Galois.GaloisNumberFieldAlgHomLe31
public import Proofs.Galois.GaloisNumberFieldFinrank2
public import Proofs.Galois.GaloisNumberFieldDistEq8
public import Proofs.ZMod.RingHomZmodCard
public import Proofs.Measure.MeasureNumberFieldZmod

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace aux_sym_10207

open aux_sym_9833 aux_sym_9833.Field aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace AuxNs3919

open aux_sym_4249.aux_sym_1256.aux_sym_1069

set_option maxHeartbeats 800000 in
theorem aux_le_lem_4292 :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ h_step_22687 : ℕ, c₀ ≤ h_step_22687 → ∀ (aux_sym_10075 aux_sym_1105 c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (AuxStruct101 : aux_sym_2318 L β₀ A a c B) (R : AuxNs3715 AuxStruct101 K₀ Q cH aux_sym_10075 h_step_22687 aux_sym_1105), x₀ ≤ AuxStruct101.x →
    ∀ (X : R.AuxStruct203 → aux_sym_1797 → aux_sym_8728 AuxStruct101.w.D AuxStruct101.q) (aux_sym_7894 : Fin AuxStruct101.I → aux_sym_1797 → aux_sym_8728 AuxStruct101.w.D R.q'), R.auxDef_12946 X aux_sym_7894 →
    haveI := AuxStruct101.fld_337
    haveI : NeZero (Q ^ R.r') := ⟨pow_ne_zero _ R.prime_fld.ne_zero⟩
    AuxNs2909 (aux_sym_8669 R X aux_sym_7894) ∧ AuxNs2909 (aux_sym_5670 R X aux_sym_7894) ∧ Real.log (Fintype.card (R.AuxStruct203 → aux_sym_8728 AuxStruct101.w.D AuxStruct101.q)) ≤ R.Z ∧
      Real.log (Fintype.card ((Fin AuxStruct101.I → aux_sym_8728 AuxStruct101.w.D (Q ^ R.r')) × (R.AuxStruct203 → aux_sym_8728 AuxStruct101.w.D AuxStruct101.q))) ≤ R.Z := by
  intro β₀ A a K₀ Q cH
  obtain ⟨aux_sym_4544, h_step_21260⟩ := AuxNs3715.aux_lem_53 (L := L) β₀ A a K₀ Q cH
  refine ⟨aux_sym_4544, fun h_step_22687 h_step_21470 aux_sym_10075 aux_sym_1105 c B => ?_⟩
  obtain ⟨aux_sym_3929, h_step_13333⟩ := h_step_21260 h_step_22687 h_step_21470 aux_sym_10075 aux_sym_1105 c B
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) := ⟨_, rfl⟩
  have aux_sym_1538 : (1 : ℝ) ≤ d := by rw [hd]; exact_mod_cast Fintype.card_pos
  have aux_sym_6653 : (0 : ℝ) ≤ d := by linarith
  obtain ⟨aux_sym_5432, h_step_4308⟩ : ∃ aux_sym_5432 : ℝ, aux_sym_5432 = (a + 12) * cH + 10 * (a + 8) := ⟨_, rfl⟩
  refine ⟨max aux_sym_3929 16, fun AuxStruct101 R hx X aux_sym_7894 h_step_4137 => ?_⟩
  haveI := AuxStruct101.fld_337
  haveI : NeZero (Q ^ R.r') := ⟨pow_ne_zero _ R.prime_fld.ne_zero⟩
  have h_step_49250 : (16 : ℝ) ≤ AuxStruct101.x := le_trans (le_max_right _ _) hx
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h_step_27513⟩ := h_step_13333 AuxStruct101 R (le_trans (le_max_left _ _) hx)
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
  refine ⟨h_step_43301, ?_, ?_, ?_⟩
  ·
    have hdvd : Q ^ R.r' ∣ R.q' := by unfold AuxNs3715.q'; exact Dvd.intro _ rfl
    let φ : ZMod R.q' →+ ZMod (Q ^ R.r') := (ZMod.castHom hdvd (ZMod (Q ^ R.r'))).toAddMonoidHom
    have hφ : Function.Surjective φ := ZMod.ringHom_surjective (ZMod.castHom hdvd (ZMod (Q ^ R.r')))
    let f : (Fin AuxStruct101.I → aux_sym_8728 AuxStruct101.w.D R.q') →+ (Fin AuxStruct101.I → aux_sym_8728 AuxStruct101.w.D (Q ^ R.r')) :=
      AddMonoidHom.compLeft (AddMonoidHom.compLeft φ AuxStruct101.w.D) (Fin AuxStruct101.I)
    have aux_sym_6822 : Function.Surjective f := fun y =>
      ⟨fun b j => (hφ (y b j)).choose, funext fun b => funext fun j => (hφ (y b j)).choose_spec⟩
    have h_step_43223 : AuxNs234 f := aux_sym_10207.aux_sym_5838.RingHomZmodNs5.aux_lem_28237 f aux_sym_6822
    have h_step_12413 := aux_sym_4249.aux_sym_1256.AuxNs2909.swap h_step_27866
    have h2 := aux_sym_4249.aux_sym_1256.aux_sym_4366.aux_lem_18343 h_step_12413 h_step_43223 (aux_sym_4249.aux_sym_1256.aux_lem_18682 (Equiv.refl _))
    convert h2 using 1
    funext o
    refine Prod.ext ?_ rfl
    funext b j
    show zmodDef_268 (AuxStruct101.w.aux_decl_33 1) (Q ^ R.r') (AuxStruct101.w.algHomDef_175 1 (aux_sym_7894 b) o) j = φ (aux_sym_7894 b o j)
    simp only [aux_sym_9833.Field.AuxNs305.AuxNs1686.algHomDef_175]
    rw [aux_sym_10207.AuxNs3964.MeasureNumberFieldNs6.zmod_eq_lem_206]
    simp only [φ, RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_coe, ZMod.castHom_apply, ZMod.cast_eq_val]
  ·
    have hc1 : Real.log (Fintype.card (R.AuxStruct203 → aux_sym_8728 AuxStruct101.w.D AuxStruct101.q)) = R.logCardDef_2 := by
      unfold AuxNs3715.logCardDef_2
      simp only [Fintype.card_fun, ZMod.card, Nat.cast_pow, Real.log_pow]
      ring
    rw [hc1]; exact h_step_27513
  ·
    have aux_sym_514 : Real.log (Fintype.card ((Fin AuxStruct101.I → aux_sym_8728 AuxStruct101.w.D (Q ^ R.r')) × (R.AuxStruct203 → aux_sym_8728 AuxStruct101.w.D AuxStruct101.q))) =
        AuxStruct101.I * (Fintype.card AuxStruct101.w.D * (R.r' * Real.log Q)) + R.logCardDef_2 := by
      rw [Fintype.card_prod, Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
        (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
      unfold AuxNs3715.logCardDef_2
      simp only [Fintype.card_fun, ZMod.card, Nat.cast_pow, Real.log_pow, Fintype.card_fin]
      ring
    rw [aux_sym_514]
    have h_step_18664 : (0 : ℝ) < Q := by exact_mod_cast R.prime_fld.pos
    have h_step_37700 : (Q : ℝ) ^ R.r' ≤ R.q' := by
      rw [h_step_1847]; exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ h_step_31063)
    have h_step_32595 : R.r' * Real.log Q ≤ Real.log AuxStruct101.q := by
      rw [← Real.log_pow]; exact (Real.log_le_log (by positivity) h_step_37700).trans h_step_29451
    have h_step_21210 : 0 ≤ Real.log AuxStruct101.q := by linarith [AuxStruct101.log_fld_26, sq_nonneg AuxStruct101.x]
    have h_step_29811 : R.logCardDef_2 = Fintype.card R.AuxStruct203 * (Fintype.card AuxStruct101.w.D * Real.log AuxStruct101.q) := by
      unfold AuxNs3715.logCardDef_2; ring
    have hD0 : (0 : ℝ) ≤ Fintype.card AuxStruct101.w.D := Nat.cast_nonneg _
    have hsum : AuxStruct101.I * (Fintype.card AuxStruct101.w.D * (R.r' * Real.log Q)) + R.logCardDef_2 ≤
        ((Fintype.card R.AuxStruct203 : ℝ) + AuxStruct101.I) * (d * (2 * AuxStruct101.x ^ 2)) := by
      rw [h_step_29811, h_step_45764]
      have h1 : AuxStruct101.I * (d * (R.r' * Real.log Q)) ≤ AuxStruct101.I * (d * (2 * AuxStruct101.x ^ 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h_step_32595.trans h_step_7959) aux_sym_6653) hI0
      have h2 : (Fintype.card R.AuxStruct203 : ℝ) * (d * Real.log AuxStruct101.q) ≤ Fintype.card R.AuxStruct203 * (d * (2 * AuxStruct101.x ^ 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h_step_7959 aux_sym_6653) hP0
      linarith
    refine hsum.trans (h_step_34892.trans ?_)
    obtain ⟨G, hG⟩ : ∃ G : ℕ, G = Fintype.card (L ≃ₐ[ℚ] L) := ⟨_, rfl⟩
    have aux_sym_4939 : 1 ≤ G := by rw [hG]; exact Fintype.card_pos
    have aux_sym_5010 : (2 : ℝ) ≤ R.q₀ := by exact_mod_cast R.prime_fld_3.two_le
    have h_step_44310 : d ≤ (R.q₀ : ℝ) ^ G := by
      rw [hd, ← hG]
      calc (G : ℝ) ≤ 2 ^ G := by exact_mod_cast (Nat.lt_two_pow_self).le
        _ ≤ (R.q₀ : ℝ) ^ G := pow_le_pow_left₀ (by norm_num) aux_sym_5010 G
    have h_step_31768 : Real.log R.q₀ ≤ R.q₀ := (Real.log_le_sub_one_of_pos h_step_54865).trans (by linarith)
    have aux_sym_4548 : S ≤ 2 * d * (5 * R.q₀) := by
      have aux_sym_7472 : AuxStruct101.x + 3 * Real.log R.q₀ + 1 ≤ 5 * R.q₀ := by linarith
      rw [hS]; exact mul_le_mul_of_nonneg_left aux_sym_7472 (by linarith)
    have hxa : AuxStruct101.x ^ a * AuxStruct101.x ^ 2 ≤ AuxStruct101.x ^ (4 * (a + 30)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hx0]
      exact Real.rpow_le_rpow_of_exponent_le hx1 (by push_cast; linarith [R.fld_404])
    have h_step_28835 : 10 * (R.q₀ : ℝ) ^ (G + 1) ≤ (R.q₀ : ℝ) ^ (10 * G) := by
      have h_step_21241 : (2 : ℝ) ^ 8 ≤ (R.q₀ : ℝ) ^ (9 * G - 1) :=
        (pow_le_pow_left₀ (by norm_num) aux_sym_5010 8).trans (pow_le_pow_right₀ (by linarith) (by omega))
      have he : (R.q₀ : ℝ) ^ (10 * G) = (R.q₀ : ℝ) ^ (G + 1) * (R.q₀ : ℝ) ^ (9 * G - 1) := by
        rw [← pow_add]; congr 1; omega
      rw [he]
      have : (0 : ℝ) ≤ (R.q₀ : ℝ) ^ (G + 1) := by positivity
      nlinarith
    have h_step_41586 : 0 ≤ AuxStruct101.x ^ a := Real.rpow_nonneg hx0.le _
    have h_step_41037 : 0 ≤ AuxStruct101.x ^ (4 * (a + 30)) := Real.rpow_nonneg hx0.le _
    have aux_sym_5944 := R.alg_hom_card_fld
    rw [← hG] at aux_sym_5944
    calc (AuxStruct101.I : ℝ) * (AuxStruct101.x ^ 2 * S) ≤ AuxStruct101.x ^ a * (AuxStruct101.x ^ 2 * (2 * d * (5 * R.q₀))) :=
          mul_le_mul AuxStruct101.aux_sym_4974 (mul_le_mul_of_nonneg_left aux_sym_4548 (by positivity)) (by positivity) h_step_41586
      _ = 10 * (d * R.q₀) * (AuxStruct101.x ^ a * AuxStruct101.x ^ 2) := by ring
      _ ≤ 10 * ((R.q₀ : ℝ) ^ G * R.q₀) * AuxStruct101.x ^ (4 * (a + 30)) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h_step_44310 (by linarith)) (by norm_num))
            hxa (by positivity) (by positivity)
      _ = 10 * (R.q₀ : ℝ) ^ (G + 1) * AuxStruct101.x ^ (4 * (a + 30)) := by ring
      _ ≤ (R.q₀ : ℝ) ^ (10 * G) * AuxStruct101.x ^ (4 * (a + 30)) := mul_le_mul_of_nonneg_right h_step_28835 h_step_41037
      _ ≤ R.Z := aux_sym_5944

end AuxNs3919

end aux_sym_10207
