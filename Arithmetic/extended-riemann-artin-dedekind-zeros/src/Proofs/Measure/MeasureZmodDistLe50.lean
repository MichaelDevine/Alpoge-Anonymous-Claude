module
public import Proofs.Measure.MeasureLogNnrealDefs
public import Proofs.Measure.MeasureDistSqrt2
public import Proofs.Measure.MeasureLogNnreal11
public import Proofs.Measure.MeasureZmodDistLe4
public import Proofs.Measure.MeasureNnrealFinset6
public import Proofs.Measure.MeasureZmodDistLe21
public import Proofs.Measure.MeasurableMeasureIntegrableEq28
public import Proofs.Measure.MeasureZmodNnrealLe13
public import Proofs.Measure.MeasureZmodPrime146

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs77.AuxNs3855.AuxNs3131

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207

namespace MeasureZmodNs85

theorem log_le_of_exp_lem_17 {T x : ℝ} (hT : 1 ≤ T)
    (aux_sym_7415 : T ^ (1 / 2000 : ℝ) + 21 * Real.log T ≤ T ^ (1 / 1000 : ℝ))
    (hlo : Real.exp (T ^ (1 / 2000 : ℝ)) ≤ x) (hhi : x ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 21) :
    T ^ (1 / 2000 : ℝ) ≤ Real.log x ∧ Real.log x ≤ T ^ (1 / 1000 : ℝ) := by
  have hE : 0 < Real.exp (T ^ (1 / 2000 : ℝ)) := Real.exp_pos _
  have aux_sym_4786 : 0 < T := by linarith
  constructor
  · calc T ^ (1 / 2000 : ℝ) = Real.log (Real.exp (T ^ (1 / 2000 : ℝ))) := (Real.log_exp _).symm
      _ ≤ Real.log x := Real.log_le_log hE hlo
  · calc Real.log x ≤ Real.log (Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 21) := Real.log_le_log (hE.trans_le hlo) hhi
      _ = T ^ (1 / 2000 : ℝ) + 21 * Real.log T := by
        rw [Real.log_mul hE.ne' (by positivity), Real.log_exp, Real.log_pow]; push_cast; ring
      _ ≤ _ := aux_sym_7415

theorem log_le_lem_96 {T : ℝ} (hT : 4 ≤ T)
    (aux_sym_7415 : T ^ (1 / 2000 : ℝ) + 21 * Real.log T ≤ T ^ (1 / 1000 : ℝ)) {q : ℕ} (hq : 0 < q)
    (h_step_38262 : Real.log q ≤ T ^ (1 / 2000 : ℝ)) :
    ∃ Q Q₂ : ℕ, 0 < Q ∧ 0 < Q₂ ∧ (q : ℝ) * T ^ 10 ≤ Q ∧ (Q : ℝ) * T ^ 10 ≤ Q₂ ∧
      (T ^ (1 / 2000 : ℝ) ≤ Real.log Q ∧ Real.log Q ≤ T ^ (1 / 1000 : ℝ)) ∧
      (T ^ (1 / 2000 : ℝ) ≤ Real.log Q₂ ∧ Real.log Q₂ ≤ T ^ (1 / 1000 : ℝ)) := by
  have aux_sym_9572 : (1 : ℝ) ≤ T := by linarith
  have aux_sym_4735 : 1 ≤ Real.exp (T ^ (1 / 2000 : ℝ)) := Real.one_le_exp (by positivity)
  have h_step_53901 : (1 : ℝ) ≤ T ^ 10 := one_le_pow₀ aux_sym_9572
  have h_step_25955 : 1 ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 10 := one_le_mul_of_one_le_of_one_le aux_sym_4735 h_step_53901
  have h_step_49614 : (q : ℝ) ≤ Real.exp (T ^ (1 / 2000 : ℝ)) := by
    have aux_sym_2439 : (0 : ℝ) < q := by exact_mod_cast hq
    calc (q : ℝ) = Real.exp (Real.log q) := (Real.exp_log aux_sym_2439).symm
      _ ≤ _ := Real.exp_le_exp.mpr h_step_38262
  have h2 : Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 10 + 1 ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 11 / 2 := by
    have h4 : Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 10 * 4 ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 10 * T :=
      mul_le_mul_of_nonneg_left hT (by positivity)
    calc Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 10 + 1 ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 10 * 4 / 2 := by linarith
      _ ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 10 * T / 2 := by linarith
      _ = Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 11 / 2 := by ring
  obtain ⟨Q, h_step_6071, h_step_18382⟩ : ∃ Q : ℕ, (Q : ℝ) ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 11 / 2 ∧
      Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 10 ≤ Q :=
    ⟨⌊Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 11 / 2⌋₊, Nat.floor_le (by positivity), by
      have h1 := Nat.lt_floor_add_one (Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 11 / 2)
      linarith⟩
  obtain ⟨Q₂, h_step_50756, h_step_52998⟩ : ∃ Q₂ : ℕ, (Q : ℝ) * T ^ 10 ≤ Q₂ ∧ (Q₂ : ℝ) < Q * T ^ 10 + 1 :=
    ⟨⌈(Q : ℝ) * T ^ 10⌉₊, Nat.le_ceil _, Nat.ceil_lt_add_one (by positivity)⟩
  have hC : 4 ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 21 := by
    have h := mul_le_mul (mul_le_mul h_step_25955 h_step_53901 zero_le_one (by positivity)) hT (by norm_num) (by positivity)
    calc (4 : ℝ) = 1 * 1 * 4 := by norm_num
      _ ≤ _ := h
      _ = Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 21 := by ring
  have hA : (Q : ℝ) * T ^ 10 ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 21 / 2 := by
    calc (Q : ℝ) * T ^ 10 ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 11 / 2 * T ^ 10 :=
          mul_le_mul_of_nonneg_right h_step_6071 (by positivity)
      _ = Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 21 / 2 := by ring
  have h_step_4984 : Real.exp (T ^ (1 / 2000 : ℝ)) ≤ Q := (le_mul_of_one_le_right (by positivity) h_step_53901).trans h_step_18382
  have h_step_2166 : (Q : ℝ) ≤ Q * T ^ 10 := le_mul_of_one_le_right (by positivity) h_step_53901
  have h_step_17208 : (0 : ℝ) < Q := lt_of_lt_of_le (by positivity) h_step_4984
  have h_step_11541 : T ^ 11 ≤ T ^ 21 := pow_le_pow_right₀ aux_sym_9572 (by norm_num)
  have hEpos : 0 < Real.exp (T ^ (1 / 2000 : ℝ)) := Real.exp_pos _
  have h_step_49834 : (Q : ℝ) ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 21 := by
    have : Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 11 ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 21 :=
      mul_le_mul_of_nonneg_left h_step_11541 hEpos.le
    have : 0 ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 11 := by positivity
    linarith
  refine ⟨Q, Q₂, by exact_mod_cast h_step_17208, by exact_mod_cast (lt_of_lt_of_le h_step_17208 (h_step_2166.trans h_step_50756)), ?_, h_step_50756,
    log_le_of_exp_lem_17 aux_sym_9572 aux_sym_7415 h_step_4984 h_step_49834, log_le_of_exp_lem_17 aux_sym_9572 aux_sym_7415 (h_step_4984.trans (h_step_2166.trans h_step_50756)) (by linarith)⟩
  exact (mul_le_mul_of_nonneg_right h_step_49614 (by positivity)).trans h_step_18382


theorem of_nnreal_lem_240 {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : aux_sym_9833.AuxNs5949 n a) (t : ℝ≥0) :
    aux_sym_9833.AuxNs5949 n (t • a) := by
  obtain ⟨hm, ⟨B, hB⟩, hanti, hz⟩ := ha
  refine ⟨fun j => (hm j).const_smul t, ⟨t * B, fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (hB j μ) (by positivity)
  · simp only [Pi.smul_apply, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (hanti j μ) (by positivity)
  · funext μ; simp [hz j hj]

theorem of_nnreal_lem_485 {aux_sym_8744 : aux_sym_6503} {a : ℕ → ℝ → ℝ≥0} (ha : aux_sym_8744.AuxNs4445 a) (t : ℝ≥0) :
    aux_sym_8744.AuxNs4445 (t • a) := by
  refine ⟨fun m i hi μ hμ μ' hμ' => ?_, fun m μ hμ => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]; rw [ha.1 m i hi μ hμ μ' hμ']
  · simp only [Pi.smul_apply, smul_eq_mul]; rw [ha.2 m μ hμ, mul_zero]

variable {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {q q' : ℕ} [NeZero q] [NeZero q']

theorem zmod_lem_117 : AuxNs234 (fun a : ZMod q × ZMod q' => a.1 - ((a.2.val : ℕ) : ZMod q)) := by
  intro c
  have e : {a : ZMod q × ZMod q' // a.1 - ((a.2.val : ℕ) : ZMod q) = c} ≃ ZMod q' :=
    { toFun := fun a => a.1.2
      invFun := fun x => ⟨(c + ((x.val : ℕ) : ZMod q), x), by simp⟩
      left_inv := by
        rintro ⟨⟨z, x⟩, h⟩
        simp only [Subtype.mk.injEq, Prod.mk.injEq, and_true]
        rw [← h]; ring
      right_inv := fun x => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod, ZMod.card, ZMod.card, mul_comm]

theorem zmod_of_log_nnreal_lem_2 (hT : aux_sym_7357.auxDef_12108 sc) {Q : ℕ} [NeZero Q] (h_step_49029 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ))
    (hq : (q : ℝ) * sc.T ^ 10 ≤ Q) (hq' : (q' : ℝ) * sc.T ^ 4 ≤ q) {a : ℕ → ℝ → ℝ≥0} (J : w.AuxNs3805 sc Q a)
    {y : AuxStruct302 w (ZMod q × ZMod q')} {δ : ℝ}
    (h : Le (fun (B : ZMod Q) (d : ZMod q × ZMod q') =>
      B + (((d.1 - ((d.2.val : ℕ) : ZMod q)).val : ℕ) : ZMod Q) + ((d.2.val : ℕ) : ZMod Q)) J.toAuxStruct96.toAuxStruct302 y δ) :
    Le (fun (B : ZMod Q) (d : ZMod q × ZMod q') => B + ((d.1.val : ℕ) : ZMod Q)) J.toAuxStruct96.toAuxStruct302 y
      (δ + 2 * aux_sym_7357.aux_decl_302 sc 1) := by
  refine ⟨fun d => (Equiv.addRight _).bijective, fun A X h_step_34477 => ?_⟩
  let e : ZMod q × ZMod q' ≃ ZMod q × ZMod q' :=
    { toFun := fun v => (v.1 - ((v.2.val : ℕ) : ZMod q), v.2)
      invFun := fun v => (v.1 + ((v.2.val : ℕ) : ZMod q), v.2)
      left_inv := fun v => by simp
      right_inv := fun v => by simp }
  have hE : AuxNs2909 (aux_sym_352 A fun o => e (X o)) :=
    aux_lem_24513 (AuxNs207.aux_lem_18682 ((Equiv.refl (ZMod Q)).prodCongr e)) _ h_step_34477
  obtain ⟨hA, h_step_37732, hIE⟩ := aux_sym_3104.1 hE
  obtain ⟨hX1, hβ, hI1⟩ := aux_sym_3104.1 (show AuxNs2909 (aux_sym_352 (fun o => (X o).1 - (((X o).2.val : ℕ) : ZMod q))
    (fun o => (X o).2)) from h_step_37732)
  have hκ : ∀ x : ZMod q', |(((x.val : ℕ) : ℤ) : ℝ)| * sc.T ^ 4 ≤ q := by
    intro x
    have hx : (x.val : ℝ) ≤ q' := by exact_mod_cast (ZMod.val_lt x).le
    have aux_sym_2708 : (0 : ℝ) ≤ sc.T ^ 4 := by positivity
    calc |(((x.val : ℕ) : ℤ) : ℝ)| * sc.T ^ 4 = (x.val : ℝ) * sc.T ^ 4 := by
          rw [Int.cast_natCast, abs_of_nonneg (by positivity)]
      _ ≤ q' * sc.T ^ 4 := mul_le_mul_of_nonneg_right hx aux_sym_2708
      _ ≤ q := hq'
  have hw := aux_sym_7357.AuxNs3961.zmod_dist_le_of_log_lem_14 hT h_step_49029 hq J (A := A) (X := fun o => (X o).1 - (((X o).2.val : ℕ) : ZMod q))
    (β := fun o => (X o).2) hA hX1 hβ.1 (show Indep A (aux_sym_352 _ _) from hIE) hI1 (fun x : ZMod q' => ((x.val : ℕ) : ℤ)) hκ
  have h1 := h.2 A X h_step_34477
  calc dist (J.toAuxStruct96.toAuxStruct302.Y A ⊞₂ y.Y X)
        (J.toAuxStruct96.toAuxStruct302.Y (fun o => A o + (((X o).1.val : ℕ) : ZMod Q)) ⊞₂ y.Y X)
      ≤ dist (J.toAuxStruct96.toAuxStruct302.Y A ⊞₂ y.Y X) (J.toAuxStruct96.toAuxStruct302.Y (fun o =>
            A o + ((((X o).1 - (((X o).2.val : ℕ) : ZMod q)).val : ℕ) : ZMod Q) + (((X o).2.val : ℕ) : ZMod Q)) ⊞₂ y.Y X)
        + dist (J.toAuxStruct96.toAuxStruct302.Y (fun o =>
            A o + ((((X o).1 - (((X o).2.val : ℕ) : ZMod q)).val : ℕ) : ZMod Q) + (((X o).2.val : ℕ) : ZMod Q)) ⊞₂ y.Y X)
          (J.toAuxStruct96.toAuxStruct302.Y (fun o => A o + (((X o).1.val : ℕ) : ZMod Q)) ⊞₂ y.Y X) := dist_triangle _ _ _
    _ ≤ δ + 2 * aux_sym_7357.aux_decl_302 sc 1 := by
        refine add_le_add h1 ((dist_le_lem_246 _ _ _).trans ?_)
        have hw' := hw
        simp only [Int.cast_natCast, sub_add_cancel] at hw'
        exact hw'


theorem aux_le_lem_6258 {sc : AuxStruct286} (hT : aux_sym_7357.auxDef_12108 sc) :
    aux_sym_7357.aux_decl_302 sc 1 + 10 * (aux_sym_7357.aux_decl_302 sc 1 + aux_sym_7357.aux_decl_302 sc 1 + 2 * aux_sym_7357.aux_decl_302 sc 1) * sc.T ^ (1 / 1000 : ℝ) ≤ aux_sym_7357.aux_decl_302 sc 2 ∧
    ∀ x : ℝ, 0 ≤ x → x ^ 2 ≤ 2 * sc.T ^ (1 / 1000 : ℝ) → x ≤ sc.T ^ (1 / 2 : ℝ) / 2 := by
  have h_step_24191 : (2 : ℝ) ^ 9000 ≤ (10 : ℝ) ^ 5000 := by
    calc (2 : ℝ) ^ 9000 = 8 ^ 3000 := by rw [show (9000 : ℕ) = 3 * 3000 from rfl, pow_mul]; norm_num
      _ ≤ 10 ^ 3000 := pow_le_pow_left₀ (by norm_num) (by norm_num) _
      _ ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have aux_sym_4786 : (0 : ℝ) < sc.T := lt_of_lt_of_le (by positivity) hT.1
  set r := sc.T ^ (1 / 9000 : ℝ) with hr
  have hr0 : 0 < r := Real.rpow_pos_of_pos aux_sym_4786 _
  have h_step_19766 : ∀ x : ℝ, sc.T ^ x = r ^ (9000 * x) := fun x => by
    rw [hr, ← Real.rpow_mul aux_sym_4786.le]; ring_nf
  have aux_sym_4352 : (2 : ℝ) ≤ r := by
    have h : ((2 : ℝ) ^ (9000 : ℕ) : ℝ) ≤ sc.T := h_step_24191.trans hT.1
    calc (2 : ℝ) = ((2 : ℝ) ^ (9000 : ℕ)) ^ (1 / 9000 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      _ ≤ r := Real.rpow_le_rpow (by positivity) h (by norm_num)
  have hr1 : (1 : ℝ) ≤ r := by linarith
  have e1 : aux_sym_7357.aux_decl_302 sc 1 = r ^ (-3000 : ℝ) := by unfold aux_sym_7357.aux_decl_302; rw [h_step_19766]; norm_num
  have e2 : aux_sym_7357.aux_decl_302 sc 2 = r ^ (-1000 : ℝ) := by unfold aux_sym_7357.aux_decl_302; rw [h_step_19766]; norm_num
  have aux_sym_7858 : sc.T ^ (1 / 1000 : ℝ) = r ^ (9 : ℕ) := by rw [h_step_19766, ← Real.rpow_natCast]; norm_num
  have aux_sym_755 : sc.T ^ (1 / 2 : ℝ) = r ^ (4500 : ℕ) := by rw [h_step_19766, ← Real.rpow_natCast]; norm_num
  have aux_sym_10106 : (64 : ℝ) ≤ r ^ 6 := by
    have := pow_le_pow_left₀ (by norm_num) aux_sym_4352 6; norm_num at this; linarith
  have h_step_256 : (1 : ℝ) ≤ r ^ 9 := one_le_pow₀ hr1
  refine ⟨?_, fun x hx0 hx => ?_⟩
  · have key : 1 + 40 * r ^ 9 ≤ r ^ (2000 : ℝ) := by
      rw [show (2000 : ℝ) = ((2000 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      calc 1 + 40 * r ^ 9 ≤ 64 * r ^ 9 := by linarith
        _ ≤ r ^ 6 * r ^ 9 := mul_le_mul_of_nonneg_right aux_sym_10106 (by positivity)
        _ = r ^ 15 := by ring
        _ ≤ r ^ 2000 := pow_le_pow_right₀ hr1 (by norm_num)
    rw [e1, e2, aux_sym_7858]
    calc r ^ (-3000 : ℝ) + 10 * (r ^ (-3000 : ℝ) + r ^ (-3000 : ℝ) + 2 * r ^ (-3000 : ℝ)) * r ^ 9
        = r ^ (-3000 : ℝ) * (1 + 40 * r ^ 9) := by ring
      _ ≤ r ^ (-3000 : ℝ) * r ^ (2000 : ℝ) := mul_le_mul_of_nonneg_left key (by positivity)
      _ = r ^ (-1000 : ℝ) := by rw [← Real.rpow_add hr0]; norm_num
  · rw [aux_sym_7858] at hx
    rw [aux_sym_755]
    have h_step_34892 : 2 * r ^ 9 ≤ (r ^ 4500 / 2) ^ 2 := by
      have h1 : r ^ 15 ≤ r ^ 9000 := pow_le_pow_right₀ hr1 (by norm_num)
      have h2 : 8 * r ^ 9 ≤ r ^ 15 := by
        calc 8 * r ^ 9 ≤ r ^ 6 * r ^ 9 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          _ = r ^ 15 := by ring
      calc 2 * r ^ 9 ≤ r ^ 9000 / 4 := by linarith
        _ = (r ^ 4500 / 2) ^ 2 := by ring
    by_contra hc
    push_neg at hc
    have := pow_lt_pow_left₀ hc (by positivity) (two_ne_zero)
    linarith

end MeasureZmodNs85

variable {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {aux_sym_8744 : aux_sym_6503} {q q' : ℕ} [NeZero q] [NeZero q']
  {p g g' top : ℕ → ℝ → ℝ≥0} {lam : ℝ≥0}

theorem zmod_le_of_nnreal_lem_3 (H : AuxStruct10 w sc aux_sym_8744 q q' p g g' top lam)
    {h_step_16259 : ZmodDistLogStruct2 w sc q ((1 - lam) • g')} {h_step_2587 : ZmodDistLogStruct2 w sc q' ((1 - lam) • g)} (h_step_6654 : aux_sym_7357.ZmodNnrealStruct h_step_16259)
    (h_step_23532 : aux_sym_7357.ZmodNnrealStruct h_step_2587) {d : ℕ → ℝ → ℝ≥0} (hd : aux_sym_9833.AuxNs5949 sc.n d) (hdt : aux_sym_8744.AuxNs4445 d)
    (h_step_34941 : ∀ j μ, d j μ ≤ top j μ) {h_step_152 : ZmodDistLogStruct2 w sc q d} (h_step_2941 : aux_sym_7357.ZmodNnrealStruct h_step_152)
    {Z : aux_sym_1797 → ZMod q} {X' : aux_sym_1797 → ZMod q'} (h_step_24688 : AuxNs2909 fun o => (Z o, X' o)) :
    aux_sym_9833.integralNnrealFinsetDef sc.n ((1 - lam) • g) d - aux_sym_7357.aux_decl_302 sc 2 ≤
      aux_sym_6129 (h_step_16259.Y (fun o => Z o - ((X' o).val : ZMod q)) ⊞₂ h_step_2587.Y X') (h_step_152.Y Z) := by
  classical
  have h_step_42247 : (10 : ℝ) ≤ sc.T := le_trans (le_self_pow₀ (by norm_num) (by norm_num)) H.aux_sym_4140.1
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith
  have aux_sym_2708 : (4 : ℝ) ≤ sc.T := by linarith
  have h_step_27044 : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  obtain ⟨Q, Q₂, h_step_17208, h_step_11263, h_step_3981, h_step_46730, ⟨h_step_18382, h_step_6071⟩, ⟨h_step_50756, h_step_52998⟩⟩ :=
    MeasureZmodNs85.log_le_lem_96 aux_sym_2708 H.aux_sym_7415 h_step_27044 H.aux_sym_1981
  haveI : NeZero Q := ⟨h_step_17208.ne'⟩
  haveI : NeZero Q₂ := ⟨h_step_11263.ne'⟩
  obtain ⟨-, sg, h_step_24422, -⟩ := H.aux_sym_3831
  obtain ⟨-, tg, tg', -⟩ := H.tiles
  have hg' : ∀ j μ, ((1 - lam) • g') j μ ≤ top j μ := fun j μ => by
    simp only [Pi.smul_apply, smul_eq_mul]
    exact le_trans (le_add_of_nonneg_left (by positivity)) (H.le_top j μ)
  have hgg : ∀ j μ, ((1 - lam) • g) j μ ≤ ((1 - lam) • g') j μ := fun j μ => by
    simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (H.aux_sym_1786 j μ) (by positivity)
  have hg : ∀ j μ, ((1 - lam) • g) j μ ≤ top j μ := fun j μ => (hgg j μ).trans (hg' j μ)
  have aux_sym_8460 := H.aux_sym_8401 _ (MeasureZmodNs85.of_nnreal_lem_240 h_step_24422 (1 - lam)) (MeasureZmodNs85.of_nnreal_lem_485 tg' (1 - lam)) hg'
  have aux_sym_5898 := H.aux_sym_8401 _ (MeasureZmodNs85.of_nnreal_lem_240 sg (1 - lam)) (MeasureZmodNs85.of_nnreal_lem_485 tg (1 - lam)) hg
  have aux_sym_2788 := H.aux_sym_8401 d hd hdt h_step_34941
  have aux_sym_2264 : w.AuxNs3805 sc Q ((1 - lam) • g') := (aux_sym_8460.1 Q h_step_18382 h_step_6071).some
  have aux_sym_10635 : w.AuxNs3805 sc Q ((1 - lam) • g) := (aux_sym_5898.1 Q h_step_18382 h_step_6071).some
  have h_step_54470 : w.AuxNs3805 sc Q₂ ((1 - lam) • g) := (aux_sym_5898.1 Q₂ h_step_50756 h_step_52998).some
  have aux_sym_5860 : w.AuxNs3805 sc Q d := (aux_sym_2788.1 Q h_step_18382 h_step_6071).some
  have hq : (q' : ℝ) * sc.T ^ 4 ≤ q :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ aux_sym_9572 (by norm_num)) (by positivity)).trans H.qq
  have h_step_43537 : (q : ℝ) ≤ Q := (le_mul_of_one_le_right (by positivity) (one_le_pow₀ aux_sym_9572)).trans h_step_3981
  have h_step_46539 : (q' : ℝ) * sc.T ^ 10 ≤ Q := H.qq.trans h_step_43537
  have L1 := aux_sym_7357.of_log_lem_28 hgg aux_sym_10635 aux_sym_2264 h_step_46730 h_step_52998 h_step_54470 h_step_6654 h_step_3981 h_step_6071 H.aux_sym_4140
  have L2 := aux_sym_7357.of_log_lem_28 (fun _ _ => le_rfl) aux_sym_10635 aux_sym_10635 h_step_46730 h_step_52998 h_step_54470 h_step_23532 h_step_46539 h_step_6071 H.aux_sym_4140
  have h_step_45781 := aux_lem_28672 L1 (MeasureZmodNs85.zmod_lem_117 (q := q) (q' := q'))
  have h_step_3929 := aux_lem_28672 L2 (aux_lem_22134 (Φ := ZMod q) (Γ := ZMod q'))
  set u := aux_sym_254 _ (MeasureZmodNs85.zmod_lem_117 (q := q) (q' := q')) h_step_16259.toAuxStruct302 with hu
  set v := aux_sym_254 _ (aux_lem_22134 (Φ := ZMod q) (Γ := ZMod q')) h_step_2587.toAuxStruct302 with aux_sym_6589
  have aux_sym_1090 := aux_lem_278 h_step_45781 v
  have M2 := aux_lem_32163 (aux_lem_278 h_step_3929 u) (y' := add u v) (e := 0) (fun X _ => by
    rw [dist_le_zero]; exact aux_sym_7494 _ _)
  have M := aux_lem_6171 aux_sym_1090 M2
  have M' := MeasureZmodNs85.zmod_of_log_nnreal_lem_2 H.aux_sym_4140 h_step_6071 h_step_3981 hq aux_sym_10635 (y := add u v) (δ := aux_sym_7357.aux_decl_302 sc 1 + (aux_sym_7357.aux_decl_302 sc 1 + 2 * 0)) M
  obtain ⟨E, hE, -⟩ := aux_sym_4249.aux_sym_1256.aux_lem_9289 (ZMod Q) h_step_24688.1
  have h_step_43695 : (1 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := Real.one_le_rpow aux_sym_9572 (by norm_num)
  have hsq : sc.T ^ (1 / 1000 : ℝ) ≤ (sc.T ^ (1 / 1000 : ℝ)) ^ 2 := by nlinarith
  have hga : integralNnrealFinsetDef sc.n ((1 - lam) • g) ((1 - lam) • g) ≤ (sc.T ^ (1 / 1000 : ℝ)) ^ 2 :=
    ((aux_sym_7357.MeasurableMeasureNs100.log_le_of_zmod_nnreal_lem_2 aux_sym_10635 hE).trans H.aux_sym_4140.2.1).trans hsq
  have hgd : integralNnrealFinsetDef sc.n d d ≤ (sc.T ^ (1 / 1000 : ℝ)) ^ 2 :=
    ((aux_sym_7357.MeasurableMeasureNs100.log_le_of_zmod_nnreal_lem_2 aux_sym_5860 hE).trans H.aux_sym_4140.2.1).trans hsq
  obtain ⟨hfin, hnb⟩ := MeasureZmodNs85.aux_le_lem_6258 H.aux_sym_4140
  have hy : ∀ X : aux_sym_1797 → ZMod q × ZMod q', AuxNs2909 X → aux_sym_2804 ((add u v).Y X) ≤ sc.T ^ (1 / 2 : ℝ) := by
    intro X hX
    have h1 := aux_sym_7357.AuxNs2771.le_of_zmod_lem_68 H.aux_sym_4140 aux_sym_2264 h_step_6654
      (aux_lem_24513 (MeasureZmodNs85.zmod_lem_117 (q := q) (q' := q')) X hX)
    have h2 := aux_sym_7357.AuxNs2771.le_of_zmod_lem_68 H.aux_sym_4140 aux_sym_10635 h_step_23532 (aux_lem_24513 aux_lem_22134 X hX)
    have n1 := hnb _ (aux_sym_6881 _) h1
    have aux_sym_6544 := hnb _ (aux_sym_6881 _) h2
    calc aux_sym_2804 ((add u v).Y X) ≤ aux_sym_2804 (u.Y X) + aux_sym_2804 (v.Y X) := aux_sym_7357.aux_sym_7504.aux_le_lem_3726 _ _
      _ ≤ sc.T ^ (1 / 2 : ℝ) / 2 + sc.T ^ (1 / 2 : ℝ) / 2 := add_le_add n1 aux_sym_6544
      _ = sc.T ^ (1 / 2 : ℝ) := by ring
  have hip := aux_sym_7357.le_of_zmod_log_lem_8 H.aux_sym_4140 h_step_43695 le_rfl hga hgd (χ := Prod.fst) aux_lem_22755 aux_sym_10635 (add u v) hy M' h_step_3981 h_step_6071 aux_sym_5860
    h_step_2941 h_step_24688
  have h_step_12015 : (add u v).Y (fun o => (Z o, X' o)) = h_step_16259.Y (fun o => Z o - ((X' o).val : ZMod q)) ⊞₂ h_step_2587.Y X' := rfl
  rw [h_step_12015] at hip
  linarith

end aux_sym_10207.AuxNs77.AuxNs3855.AuxNs3131
