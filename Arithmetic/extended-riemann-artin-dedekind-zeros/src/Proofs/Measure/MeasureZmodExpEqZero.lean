module

public import Proofs.Measure.MeasureLogNnrealDefs
public import Proofs.Measure.MeasureNnreal10
public import Proofs.Measure.MeasureZmodDist46
public import Proofs.Measure.MeasureZmodDistLe50
public import Proofs.Measure.MeasureZmodDist19
public import Proofs.Measure.MeasureIntegrableZmodLe
public import Proofs.Measure.MeasurableMeasureIntegrableEq29
public import Proofs.Measure.MeasureDistSqrt
public import Proofs.Measure.MeasureDistNnrealLe9
public import Proofs.Measure.MeasurableMeasureIntegrable95
public import Proofs.Measure.MeasureFilterContinuousEq3

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs77.AuxNs3855.AuxNs3131.AuxNs3143

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_1256.aux_sym_1069 aux_sym_10020 AuxNs355

theorem aux_eq_zero_lem_1111 {w : aux_sym_9833.AuxNs1686} {Γ Δ : Type} {Z : aux_sym_1797 → Γ} {Z' : aux_sym_1797 → Δ} (h : Indep Z Z') (hZ' : Loc Z')
    {y : w.A.M.F} (hy : y.aux_sym_181 = 0) (hfix : aux_sym_34 Z y) : aux_sym_6129 y (aux_sym_9505 w.A.toAuxStruct53 Z') = 0 := by
  have aux_sym_6804 : AuxNs3846 (0 : w.A.M.F) := fun p _ => by simp
  have h' := (dist_eq_lem_155 h (aux_lem_17726 hy) aux_sym_6804 (by rw [aux_sym_4274]; exact aux_lem_17726 hy) hfix (aux_lem_5172 Z).1.zero
    (aux_lem_5172 Z').1.zero (aux_sym_9660 (W := w.A.toAuxStruct53) hZ')).2.1
  rw [aux_sym_4274, aux_sym_3680, aux_eq_zero_lem_235, aux_eq_zero_lem_1076, add_zero] at h'
  exact h'

theorem of_nnreal_lem_346 {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : AuxNs5949 n a) (t : ℝ≥0) : AuxNs5949 n (t • a) := by
  obtain ⟨hm, ⟨B, hB⟩, hanti, hz⟩ := ha
  refine ⟨fun m => (hm m).const_smul t, ⟨t * B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm' => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (hB m μ) bot_le
  · simp only [Pi.smul_apply, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (hanti m μ) bot_le
  · funext μ; simp [hz m hm']

theorem aux_lem_8366 {n : ℕ} {a b : ℕ → ℝ → ℝ≥0} (ha : AuxNs5949 n a) (hb : AuxNs5949 n b) : AuxNs5949 n (a + b) := by
  obtain ⟨am, ⟨A, hA⟩, aux_sym_1895, az⟩ := ha
  obtain ⟨aux_sym_2756, ⟨B, hB⟩, aux_sym_10261, aux_sym_490⟩ := hb
  refine ⟨fun m => (am m).add (aux_sym_2756 m), ⟨A + B, fun m μ => add_le_add (hA m μ) (hB m μ)⟩,
    fun m μ => add_le_add (aux_sym_1895 m μ) (aux_sym_10261 m μ), fun m hm => ?_⟩
  simp [az m hm, aux_sym_490 m hm]

theorem of_nnreal_lem_332 {aux_sym_8744 : aux_sym_6503} {a : ℕ → ℝ → ℝ≥0} (h : aux_sym_8744.AuxNs4445 a) (t : ℝ≥0) : aux_sym_8744.AuxNs4445 (t • a) := by
  refine ⟨fun m i hi μ hμ μ' hμ' => ?_, fun m μ hμ => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]; rw [h.1 m i hi μ hμ μ' hμ']
  · simp only [Pi.smul_apply, smul_eq_mul]; rw [h.2 m μ hμ, mul_zero]

theorem of_nnreal_lem_304 {aux_sym_8744 : aux_sym_6503} {a b : ℕ → ℝ → ℝ≥0} (ha : aux_sym_8744.AuxNs4445 a) (hb : aux_sym_8744.AuxNs4445 b) :
    aux_sym_8744.AuxNs4445 (a + b) := by
  refine ⟨fun m i hi μ hμ μ' hμ' => ?_, fun m μ hμ => ?_⟩
  · simp only [Pi.add_apply]; rw [ha.1 m i hi μ hμ μ' hμ', hb.1 m i hi μ hμ μ' hμ']
  · simp only [Pi.add_apply]; rw [ha.2 m μ hμ, hb.2 m μ hμ, add_zero]

theorem nnreal_le_lem_26 {a b : ℕ → ℝ → ℝ≥0} (h : ∀ j μ, a j μ ≤ b j μ) (j : ℕ) (μ : ℝ) :
    ((1 / 2 : ℝ≥0) • (a + b)) j μ ≤ b j μ := by
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  have h1 := h j μ
  have e : (1 / 2 : ℝ≥0) * (b j μ + b j μ) = b j μ := by rw [← two_mul, ← mul_assoc]; norm_num
  calc (1 / 2 : ℝ≥0) * (a j μ + b j μ) ≤ (1 / 2 : ℝ≥0) * (b j μ + b j μ) :=
        mul_le_mul_of_nonneg_left (add_le_add h1 le_rfl) bot_le
    _ = b j μ := e

theorem log_le_of_exp_lem_28 {T x : ℝ} (hT : 1 ≤ T)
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

theorem log_le_lem_90 {T : ℝ} (hT : 4 ≤ T)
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
    log_le_of_exp_lem_28 aux_sym_9572 aux_sym_7415 h_step_4984 h_step_49834, log_le_of_exp_lem_28 aux_sym_9572 aux_sym_7415 (h_step_4984.trans (h_step_2166.trans h_step_50756)) (by linarith)⟩
  exact (mul_le_mul_of_nonneg_right h_step_49614 (by positivity)).trans h_step_18382

theorem aux_le_lem_7699 {sc : AuxStruct286} (hT : aux_sym_7357.auxDef_12108 sc) {N : ℝ} (aux_sym_6804 : 0 ≤ N) (hN : N ≤ 2 * sc.T ^ (1 / 1000 : ℝ)) :
    1 / sc.T + aux_sym_7357.aux_decl_302 sc 2 ^ 2 / 50 + aux_sym_7357.aux_decl_302 sc 2 + N * (4 * aux_sym_7357.aux_decl_302 sc 2 + sc.T ^ (-(1 / 20 : ℝ)) + 1 / sc.T) ≤
      aux_sym_7357.aux_decl_302 sc 3 := by
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have aux_sym_4786 : (0 : ℝ) < sc.T := by linarith
  have aux_sym_5187 : aux_sym_7357.aux_decl_302 sc 2 = sc.T ^ (-(1 / 9 : ℝ)) := by unfold aux_sym_7357.aux_decl_302; norm_num
  have h_step_9279 : aux_sym_7357.aux_decl_302 sc 3 = sc.T ^ (-(1 / 27 : ℝ)) := by unfold aux_sym_7357.aux_decl_302; norm_num
  set b := sc.T ^ (-(1 / 20 : ℝ)) with hb
  set s := sc.T ^ (1 / 1000 : ℝ) with hs
  have aux_sym_989 : 0 ≤ b := Real.rpow_nonneg aux_sym_4786.le _
  have hs1 : 1 ≤ s := Real.one_le_rpow aux_sym_9572 (by norm_num)
  have h_step_27726 : aux_sym_7357.aux_decl_302 sc 2 ≤ b := by rw [aux_sym_5187]; exact Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
  have h_step_50953 : 0 ≤ aux_sym_7357.aux_decl_302 sc 2 := by rw [aux_sym_5187]; exact Real.rpow_nonneg aux_sym_4786.le _
  have h_step_19302 : aux_sym_7357.aux_decl_302 sc 2 ≤ 1 := by rw [aux_sym_5187]; exact Real.rpow_le_one_of_one_le_of_nonpos aux_sym_9572 (by norm_num)
  have h_step_44532 : 1 / sc.T ≤ b := by
    rw [hb, one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
  have hsq : aux_sym_7357.aux_decl_302 sc 2 ^ 2 / 50 ≤ b := by nlinarith
  have aux_sym_8090 : s * b = sc.T ^ (-(49 / 1000 : ℝ)) := by rw [hs, hb, ← Real.rpow_add aux_sym_4786]; norm_num
  have h12 : (20 : ℝ) ≤ sc.T ^ (323 / 27000 : ℝ) := by
    have e1 : (10 : ℝ) ^ (50 : ℝ) = ((10 : ℝ) ^ (5000 : ℝ)) ^ (1 / 100 : ℝ) := by
      rw [← Real.rpow_mul (by norm_num)]; norm_num
    have e2 : (10 : ℝ) ^ (5000 : ℝ) = (10 : ℝ) ^ (5000 : ℕ) := by exact_mod_cast Real.rpow_natCast (10 : ℝ) 5000
    have aux_sym_7858 : (10 : ℝ) ^ (50 : ℝ) = (10 : ℝ) ^ (50 : ℕ) := by exact_mod_cast Real.rpow_natCast (10 : ℝ) 50
    have h1 : (10 : ℝ) ^ (50 : ℝ) ≤ sc.T ^ (1 / 100 : ℝ) := by
      rw [e1, e2]; exact Real.rpow_le_rpow (by positivity) hT.1 (by norm_num)
    have h2 : sc.T ^ (1 / 100 : ℝ) ≤ sc.T ^ (323 / 27000 : ℝ) := Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
    have h3 : (20 : ℝ) ≤ (10 : ℝ) ^ (50 : ℝ) := by rw [aux_sym_7858]; norm_num
    linarith
  have hsplit : sc.T ^ (-(1 / 27 : ℝ)) = sc.T ^ (-(49 / 1000 : ℝ)) * sc.T ^ (323 / 27000 : ℝ) := by
    rw [← Real.rpow_add aux_sym_4786]; norm_num
  have aux_sym_6142 : 0 ≤ sc.T ^ (-(49 / 1000 : ℝ)) := Real.rpow_nonneg aux_sym_4786.le _
  have hfin : 20 * (s * b) ≤ aux_sym_7357.aux_decl_302 sc 3 := by
    rw [aux_sym_8090, h_step_9279, hsplit]; nlinarith
  have aux_sym_7472 : 4 * aux_sym_7357.aux_decl_302 sc 2 + b + 1 / sc.T ≤ 6 * b := by linarith
  have h_step_16038 : N * (4 * aux_sym_7357.aux_decl_302 sc 2 + b + 1 / sc.T) ≤ 2 * s * (6 * b) :=
    mul_le_mul hN aux_sym_7472 (by positivity) (by positivity)
  have h_step_12589 : b ≤ s * b := le_mul_of_one_le_left aux_sym_989 hs1
  nlinarith

end aux_sym_10207.AuxNs77.AuxNs3855.AuxNs3131.AuxNs3143

namespace aux_sym_10207.AuxNs77.AuxNs3855.AuxNs3131

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207

variable {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {aux_sym_8744 : aux_sym_6503} {q q' : ℕ} [NeZero q] [NeZero q']
  {p g g' top : ℕ → ℝ → ℝ≥0} {lam : ℝ≥0}

theorem zmod_le_lem_10 (H : AuxStruct10 w sc aux_sym_8744 q q' p g g' top lam)
    {ζ₁ : ZmodDistLogStruct2 w sc q (p + (1 - lam) • g')} {ζ₂ : ZmodDistLogStruct2 w sc q' g} {ζ : ZmodDistLogStruct2 w sc q (p + (1 - lam) • g)}
    (hζ₁ : aux_sym_7357.ZmodNnrealStruct ζ₁) (hζ₂ : aux_sym_7357.ZmodNnrealStruct ζ₂) (hζ : aux_sym_7357.ZmodNnrealStruct ζ)
    {Z : aux_sym_1797 → ZMod q} {X' : aux_sym_1797 → ZMod q'} (h_step_24688 : AuxNs2909 fun o => (Z o, X' o)) :
    aux_sym_2804 (ζ.Y Z) ^ 2 - aux_sym_7357.aux_decl_302 sc 3 ≤ aux_sym_6129 ((ζ₁.Y (fun o => Z o - ((X' o).val : ZMod q)) ⊞₂ (1 - lam) • ζ₂.Y X') ⊞₂ lam • aux_sym_9505 w.A.toAuxStruct53 X') (ζ.Y Z) := by
  classical
  have hT := H.aux_sym_4140
  have h_step_42247 : (10 : ℝ) ≤ sc.T := le_trans (le_self_pow₀ (by norm_num) (by norm_num)) hT.1
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith
  have aux_sym_2708 : (4 : ℝ) ≤ sc.T := by linarith
  have aux_sym_4786 : (0 : ℝ) < sc.T := by linarith
  have h_step_27044 : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  obtain ⟨Q, Q₂, h_step_17208, h_step_11263, h_step_3981, h_step_46730, ⟨h_step_18382, h_step_6071⟩, ⟨h_step_50756, h_step_52998⟩⟩ :=
    AuxNs3143.log_le_lem_90 aux_sym_2708 H.aux_sym_7415 h_step_27044 H.aux_sym_1981
  haveI : NeZero Q := ⟨h_step_17208.ne'⟩
  haveI : NeZero Q₂ := ⟨h_step_11263.ne'⟩
  obtain ⟨⟨h_step_50171, h_step_35904⟩, ⟨h_step_16259, h_step_6654⟩, ⟨h_step_2587, h_step_23532⟩, -, -⟩ := aux_exists_lem_395 H
  have aux_sym_5944 : AuxNs2909 Z := AuxNs2909.aux_decl_90 (E' := X') h_step_24688
  have hX' : AuxNs2909 X' := AuxNs2909.snd (E := Z) h_step_24688
  have hI : Indep Z X' := AuxNs2909.aux_lem_150 h_step_24688
  have sp := H.aux_sym_3831.1
  have sg := H.aux_sym_3831.2.1
  have stop := H.aux_sym_3831.2.2.2
  have aux_sym_5862 := H.tiles.1
  have tg := H.tiles.2.1
  have h_step_5630 := H.tiles.2.2.2
  have aux_sym_10852 := AuxNs3143.of_nnreal_lem_346 sg (1 - lam)
  have aux_sym_5855 := AuxNs3143.of_nnreal_lem_332 tg (1 - lam)
  have aux_sym_6198 := AuxNs3143.aux_lem_8366 sp aux_sym_10852
  have ta := AuxNs3143.of_nnreal_lem_304 aux_sym_5862 aux_sym_5855
  have hcg : ∀ j μ, ((1 - lam) • g) j μ ≤ (1 - lam) * g' j μ := fun j μ => by
    simp only [Pi.smul_apply, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (H.aux_sym_1786 j μ) bot_le
  have hat : ∀ j μ, (p + (1 - lam) • g) j μ ≤ top j μ := fun j μ => by
    rw [Pi.add_apply]
    exact le_trans (add_le_add le_rfl (hcg j μ)) (H.le_top j μ)
  have hpa : ∀ j μ, p j μ ≤ (p + (1 - lam) • g) j μ := fun j μ => by rw [Pi.add_apply]; exact le_self_add
  have hca : ∀ j μ, ((1 - lam) • g) j μ ≤ (p + (1 - lam) • g) j μ := fun j μ => by
    rw [Pi.add_apply]; exact le_add_self
  have aux_sym_2202 : ∀ j μ, p j μ ≤ top j μ := fun j μ => (hpa j μ).trans (hat j μ)
  have hct : ∀ j μ, ((1 - lam) • g) j μ ≤ top j μ := fun j μ => (hca j μ).trans (hat j μ)
  have aux_sym_6939 := AuxNs3143.of_nnreal_lem_346 (AuxNs3143.aux_lem_8366 sp aux_sym_6198) (1 / 2)
  have aux_sym_2179 := AuxNs3143.of_nnreal_lem_332 (AuxNs3143.of_nnreal_lem_304 aux_sym_5862 ta) (1 / 2)
  have hm1 : ∀ j μ, ((1 / 2 : ℝ≥0) • (p + (p + (1 - lam) • g))) j μ ≤ top j μ := fun j μ =>
    (AuxNs3143.nnreal_le_lem_26 hpa j μ).trans (hat j μ)
  obtain ⟨aux_sym_3377⟩ := (H.aux_sym_8401 p sp aux_sym_5862 aux_sym_2202).1 Q h_step_18382 h_step_6071
  obtain ⟨h_step_17093⟩ := (H.aux_sym_8401 p sp aux_sym_5862 aux_sym_2202).1 Q₂ h_step_50756 h_step_52998
  obtain ⟨aux_sym_2264⟩ := (H.aux_sym_8401 _ aux_sym_6198 ta hat).1 Q h_step_18382 h_step_6071
  obtain ⟨aux_sym_7179⟩ := (H.aux_sym_8401 top stop h_step_5630 fun _ _ => le_rfl).1 Q h_step_18382 h_step_6071
  obtain ⟨h_step_17123⟩ := (H.aux_sym_8401 _ aux_sym_6939 aux_sym_2179 hm1).1 Q h_step_18382 h_step_6071
  obtain ⟨h_step_41135, h_step_5834⟩ := (H.aux_sym_8401 _ aux_sym_6939 aux_sym_2179 hm1).2.1
  have hsupp : ∀ b : ℕ → ℝ → ℝ≥0, (∀ j μ, b j μ ≤ top j μ) → ∀ m μ, b m μ ≠ 0 → 1 < μ ∧ μ < sc.lo :=
    fun b hb m μ h => aux_sym_7179.supp m μ fun h0 => h (le_antisymm ((hb m μ).trans h0.le) zero_le)
  have aux_sym_3753 : ∀ b : ℕ → ℝ → ℝ≥0, (∀ j μ, b j μ ≤ top j μ) → ∀ m μ, b m μ ≤ 1 :=
    fun b hb m μ => (hb m μ).trans (aux_sym_7179.le_one m μ)
  have aux_sym_1264 : integralNnrealFinsetDef sc.n (p + (1 - lam) • g) (p + (1 - lam) • g) =
      integralNnrealFinsetDef sc.n p (p + (1 - lam) • g) + integralNnrealFinsetDef sc.n ((1 - lam) • g) (p + (1 - lam) • g) :=
    aux_sym_7357.MeasurableMeasureNs120.eq_of_integrable_nnreal_lem_3 sc.n p ((1 - lam) • g) (p + (1 - lam) • g)
      (aux_sym_7357.MeasurableMeasureNs120.integrable_of_measurable_nnreal_lem_6 sp.1 aux_sym_6198.1 (aux_sym_3753 p aux_sym_2202) (aux_sym_3753 _ hat) (hsupp p aux_sym_2202))
      (aux_sym_7357.MeasurableMeasureNs120.integrable_of_measurable_nnreal_lem_6 aux_sym_10852.1 aux_sym_6198.1 (aux_sym_3753 _ hct) (aux_sym_3753 _ hat) (hsupp _ hct))
  obtain ⟨P, hP⟩ : sc.ω.S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have h1 := sc.ω.aux_sym_7409
    rw [h] at h1
    simp at h1
  have hw := sc.aux_sym_7862 P hP
  have h7 : (7 : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast sc.ω.aux_sym_9979 P hP
  have h_step_40752 : (1 : ℝ) ≤ sc.Y := by linarith [hw.2]
  have h_step_8739 : integralNnrealFinsetDef sc.n (p + (1 - lam) • g) (p + (1 - lam) • g) ≤ sc.T ^ (1 / 1000 : ℝ) :=
    (log_le_of_measurable_nnreal_lem_2 aux_sym_6198.1 (aux_sym_3753 _ hat) h_step_40752 fun m μ h => by
      obtain ⟨h1, h2⟩ := hsupp _ hat m μ h
      exact ⟨h1, h2.trans_le (hw.1.trans hw.2)⟩).trans hT.2.1
  have hn := abs_le.mp (hζ.aux_sym_9005 Z aux_sym_5944)
  have aux_sym_6804 := aux_sym_6881 (ζ.Y Z)
  have hs1 : (1 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := Real.one_le_rpow aux_sym_9572 (by norm_num)
  have h_step_47183 : 1 / sc.T ≤ 1 := (div_le_one aux_sym_4786).2 aux_sym_9572
  have h_step_41110 : aux_sym_2804 (ζ.Y Z) ≤ 2 * sc.T ^ (1 / 1000 : ℝ) := by nlinarith [hn.2, h_step_8739, h_step_47183, hs1, aux_sym_6804]
  have hq : (q' : ℝ) * sc.T ^ 4 ≤ q :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ aux_sym_9572 (by norm_num)) (by positivity)).trans H.qq
  have h_step_55426 : (q' : ℝ) ≤ q := (le_mul_of_one_le_right (by positivity) (one_le_pow₀ aux_sym_9572)).trans hq
  have h_step_43537 : (q : ℝ) ≤ Q := (le_mul_of_one_le_right (by positivity) (one_le_pow₀ aux_sym_9572)).trans h_step_3981
  have h_step_27720 : (0 : ℝ) < q' := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q')
  have hshift := aux_sym_7357.dist_le_of_zmod_log_lem_8 (a := p) (θ := lam) H.aux_sym_6990 H.aux_sym_1290 h_step_3981 h_step_6071 hT aux_sym_3377 h_step_46730 h_step_52998 h_step_17093 h_step_35904
    (β := X') hX'.1 hX'
    (by
      rw [hX'.H, ZMod.card]
      exact (Real.log_le_log h_step_27720 (h_step_55426.trans h_step_43537)).trans h_step_6071)
    aux_sym_5944 hI (fun d : ZMod q' => -((d.val : ℕ) : ℤ)) (fun d => by
      have aux_sym_6589 : ((d.val : ℕ) : ℝ) ≤ q' := by exact_mod_cast (ZMod.val_lt d).le
      have habs : |((-((d.val : ℕ) : ℤ) : ℤ) : ℝ)| = ((d.val : ℕ) : ℝ) := by
        push_cast; rw [abs_neg]; exact abs_of_nonneg (by positivity)
      rw [habs]
      calc ((d.val : ℕ) : ℝ) * sc.T ^ 4 ≤ (q' : ℝ) * sc.T ^ 4 :=
            mul_le_mul_of_nonneg_right aux_sym_6589 (by positivity)
        _ ≤ (q : ℝ) := hq)
  have h_step_45126 : aux_sym_76 Z ((fun d : ZMod q' => -((d.val : ℕ) : ℤ)) ∘ X') = fun o => Z o - ((X' o).val : ZMod q) := by
    funext o; simp [aux_sym_76, sub_eq_add_neg]
  rw [h_step_45126] at hshift
  have h1 := aux_sym_7357.le_of_zmod_log_lem_10 h_step_3981 h_step_6071 hT aux_sym_3377 aux_sym_2264 h_step_17123 h_step_5834 h_step_35904 hζ aux_sym_5944
  have hsum := zmod_dist_le_lem_21 H hζ₁ hζ₂ h_step_35904 h_step_6654 h_step_23532 h_step_24688
  have hF0 : aux_sym_6129 (ζ.Y Z) (aux_sym_9505 w.A.toAuxStruct53 X') = 0 :=
    AuxNs3143.aux_eq_zero_lem_1111 hI hX'.1 (ζ.mean Z aux_sym_5944) (ζ.fix Z aux_sym_5944)
  have h_step_2030 : integralNnrealFinsetDef sc.n ((1 - lam) • g) (p + (1 - lam) • g) - aux_sym_7357.aux_decl_302 sc 2 ≤
      aux_sym_6129 (h_step_16259.Y (fun o => Z o - ((X' o).val : ZMod q)) ⊞₂ h_step_2587.Y X') (ζ.Y Z) :=
    zmod_le_of_nnreal_lem_3 H h_step_6654 h_step_23532 aux_sym_6198 ta hat hζ h_step_24688
  set l := ζ.Y Z with hl
  set F := aux_sym_9505 w.A.toAuxStruct53 X' with hF
  set aux_sym_3093 : aux_sym_1797 → ZMod q := fun o => Z o - ((X' o).val : ZMod q) with h_step_4577
  set e := h_step_50171.Y aux_sym_3093 ⊞₂ lam • F with he
  set e' := h_step_50171.Y Z ⊞₂ lam • F with aux_sym_7719
  set f := h_step_16259.Y aux_sym_3093 ⊞₂ h_step_2587.Y X' with hf
  set aux_sym_5514 := (ζ₁.Y aux_sym_3093 ⊞₂ (1 - lam) • ζ₂.Y X') ⊞₂ lam • F with hQp
  have L1 := (abs_le.mp ((aux_sym_4249.aux_sym_10020.aux_le_lem_3977 l aux_sym_5514 (e ⊞₂ f)).trans
    (mul_le_mul_of_nonneg_left hsum aux_sym_6804))).1
  have L2 := aux_sym_4249.aux_sym_10020.aux_lem_27896 l e f
  have aux_sym_6390 := (abs_le.mp ((aux_sym_4249.aux_sym_10020.aux_le_lem_3977 l e e').trans (mul_le_mul_of_nonneg_left hshift aux_sym_6804))).1
  have aux_sym_1764 := aux_sym_4249.aux_sym_10020.aux_lem_27896 l (h_step_50171.Y Z) (lam • F)
  have aux_sym_3740 : aux_sym_6129 l (lam • F) = 0 := by rw [aux_sym_4249.aux_sym_10020.eq_of_nnreal_lem_359, hF0, mul_zero]
  have aux_sym_10416 : aux_sym_6129 l f = aux_sym_6129 f l := aux_sym_4249.aux_sym_10020.aux_sym_876 l f
  have aux_sym_5162 : aux_sym_6129 l (h_step_50171.Y Z) = aux_sym_6129 (h_step_50171.Y Z) l := aux_sym_4249.aux_sym_10020.aux_sym_876 _ _
  have aux_sym_10759 := (abs_le.mp h1).1
  have hnum := AuxNs3143.aux_le_lem_7699 hT aux_sym_6804 h_step_41110
  have hpos : 0 ≤ aux_sym_2804 l * (sc.T ^ (-(1 / 20 : ℝ)) + 1 / sc.T) := by positivity
  have aux_sym_4200 : aux_sym_2804 l * (4 * aux_sym_7357.aux_decl_302 sc 2 + sc.T ^ (-(1 / 20 : ℝ)) + 1 / sc.T) =
      aux_sym_2804 l * (3 * aux_sym_7357.aux_decl_302 sc 2) + aux_sym_2804 l * aux_sym_7357.aux_decl_302 sc 2 + aux_sym_2804 l * (sc.T ^ (-(1 / 20 : ℝ)) + 1 / sc.T) := by ring
  rw [aux_sym_4249.aux_sym_10020.aux_sym_876]
  have h_step_45781 : -(aux_sym_2804 l * (3 * aux_sym_7357.aux_decl_302 sc 2)) ≤ aux_sym_6129 l aux_sym_5514 - aux_sym_6129 l (e ⊞₂ f) := L1
  have h_step_3929 : aux_sym_6129 l e + aux_sym_6129 l f ≤ aux_sym_6129 l (e ⊞₂ f) := L2
  have A1 : aux_sym_6129 l e + aux_sym_6129 l f - aux_sym_2804 l * (3 * aux_sym_7357.aux_decl_302 sc 2) ≤ aux_sym_6129 l aux_sym_5514 := by linarith [h_step_45781, h_step_3929]
  have A2 : aux_sym_6129 l (h_step_50171.Y Z) - aux_sym_2804 l * aux_sym_7357.aux_decl_302 sc 2 ≤ aux_sym_6129 l e := by linarith [aux_sym_6390, aux_sym_1764, aux_sym_3740]
  have aux_sym_8971 : integralNnrealFinsetDef sc.n p (p + (1 - lam) • g) - aux_sym_7357.aux_decl_302 sc 2 ^ 2 / 100 ≤ aux_sym_6129 l (h_step_50171.Y Z) := by linarith [aux_sym_5162, aux_sym_10759]
  have aux_sym_705 : integralNnrealFinsetDef sc.n ((1 - lam) • g) (p + (1 - lam) • g) - aux_sym_7357.aux_decl_302 sc 2 ≤ aux_sym_6129 l f := by linarith [aux_sym_10416, h_step_2030]
  have aux_sym_8648 : aux_sym_2804 l ^ 2 ≤ integralNnrealFinsetDef sc.n (p + (1 - lam) • g) (p + (1 - lam) • g) + 1 / sc.T := by linarith [hn.1]
  have he0 : 0 ≤ aux_sym_7357.aux_decl_302 sc 2 ^ 2 := sq_nonneg _
  linarith [A1, A2, aux_sym_8971, aux_sym_705, aux_sym_8648, aux_sym_1264, hnum, hpos, aux_sym_4200]

end aux_sym_10207.AuxNs77.AuxNs3855.AuxNs3131
