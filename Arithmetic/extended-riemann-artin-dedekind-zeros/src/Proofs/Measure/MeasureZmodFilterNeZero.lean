module
public import Proofs.Measure.MeasureZmodFilter23
public import Proofs.Measure.MeasureZmodFilter41
public import Proofs.Measure.MeasurableMeasureZmod34
public import Proofs.Measure.MeasureFilterExpNeZero2
public import Proofs.Measure.MeasurableMeasureZmodEq9
public import Proofs.Measure.MeasureZmodFilter5
public import Proofs.Measure.MeasureZmodFilterLe31
public import Proofs.Measure.MeasurableMeasureZmod20
public import Proofs.Measure.MeasureExpLogLe3
public import Proofs.Measure.MeasureZmodPrime122
public import Proofs.Measure.MeasureZmodPrime126
public import Proofs.Measure.MeasureExpNnrealEq
public import Proofs.General.LogLe71
public import Proofs.ZMod.ZmodNnreal9
public import Proofs.Measure.MeasureExpNnreal

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.aux_sym_142.AuxNs1394
open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_10207.AuxNs829 aux_sym_10207.Filter aux_sym_10207.aux_sym_142

set_option maxHeartbeats 800000 in
theorem zmod_dist_ne_zero_lem_5 (hTS : AuxNs77.zmodExpLogDef_2) (h_step_8873 : aux_sym_9833.expNnrealDef_4) : ∃ c₀ : ℕ, ∀ ce : ℕ, c₀ ≤ ce → ∀ A : ℕ,
    ∃ C c : ℕ, 1 ≤ C ∧ ∀ (w : aux_sym_9833.AuxNs1686) (sc : AuxStruct286) (g : aux_sym_6503), AuxNs1240 c₀ sc g →
    aux_sym_4585 c sc g sc.T → (g.β * sc.T) ^ c ≤ sc.G → aux_sym_7357.auxDef_12108 sc → sc.G ^ c ≤ sc.ω.Λ → sc.e = (sc.T ^ ce)⁻¹ →
    ∀ (Θ : ℝ) (r : ℕ), 1 ≤ r → r ≤ sc.n → (r : ℝ) ≤ Θ → 100 ≤ Θ → Θ ^ c ≤ sc.T →
      sc.n * Real.log sc.Y ≤ Θ → Real.log (g.β * sc.T) ≤ Θ → g.η ≤ 1 / 10 →
    ∀ (ϖ : ℝ≥0) (i₀ : ℕ), ⌈C * Real.log Θ / g.η⌉₊ ≤ i₀ → i₀ + ⌈Real.log 2 / g.η⌉₊ ≤ g.K →
      (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η)) →
    ∀ f : ℕ → ℕ, (∀ i, f i ≤ sc.n) →
      (∀ i, f i ≠ 0 → i < g.K ∧ g.aux_sym_2084 i ⊆ Set.Icc (3 * (ϖ : ℝ)) (4 * ϖ)) →
      sc.ω.AuxNs6603 (Θ ^ (-(A : ℝ))) fun P =>
        ∀ E : aux_sym_1797 → Unit × Fin (r + 1) → ZMod ((P : ℕ) ^ sc.n), AuxNs2909 E →
          dist (aux_sym_10693 (w := w) sc.n ϖ r 0 g f P E) (zmodDef_54 (w := w) sc.n (aux_sym_305.aux_sym_2849 r (finsetSumDef_115 g f)) P E) ≤
            Θ ^ (-(A : ℝ)) := by
  obtain ⟨aux_sym_6792, h_step_13890⟩ := exp_log_ne_zero_lem_12 hTS h_step_8873
  obtain ⟨cS, h_step_54327⟩ := exp_log_ne_zero_lem_11
  refine ⟨aux_sym_6792 + cS, fun ce hce A => ?_⟩
  obtain ⟨aux_sym_7783, h_step_13564, h_step_53019⟩ := h_step_13890 ce (by omega) (2 * A + 10)
  obtain ⟨cF, hF⟩ := aux_sym_10207.aux_sym_5838.AuxNs5409.log_nnreal_le_lem_10 h_step_8873 ce
  obtain ⟨c, hc⟩ : ∃ c : ℕ, c = h_step_13564 + cS + cF + (10000 + 20 * ce) + 2000000 + 1000 * (cF + 31) +
      729 * (2 * A + 10) := ⟨_, rfl⟩
  refine ⟨aux_sym_7783 + 1, c, by omega, ?_⟩
  intro w sc g h_step_5876 h_step_36235 h_step_26254 h_step_50137 h_step_29810 he Θ r hr1 hrn h_step_8765 hΘ aux_sym_7601 h_step_55190 h_step_35486 hη ϖ i₀ hi₀ h_step_19059 hϖ f aux_sym_875 hf
  rcases sc.ω.S.eq_empty_or_nonempty with hS | ⟨P₀, hP₀⟩
  · refine AuxNs26.AuxNs6603.mono sc.ω (AuxNs26.aux_lem_2689 sc.ω (Q := fun _ => False) fun P hP => ?_)
      (Real.rpow_nonneg (by linarith) _) fun _ _ h => h.elim
    rw [hS] at hP
    exact absurd hP (Finset.notMem_empty P)
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith [sc.aux_sym_5686]
  have aux_sym_4786 : 0 < sc.T := by linarith
  have h_step_36657 : (1 : ℝ) ≤ Θ := by linarith
  have h_step_23845 : 0 < Θ := by linarith
  have aux_sym_4939 : (1 : ℝ) ≤ sc.G := aux_sym_9572.trans sc.aux_sym_10381
  have h_step_298 : (100 : ℝ) ≤ sc.G := sc.aux_sym_5686.trans sc.aux_sym_10381
  obtain ⟨-, aux_sym_4200, h_step_49283, h_step_38957, -, -, -, -⟩ := id h_step_36235
  have h_step_45916 : 0 < g.β := g.fld_2271
  have h_step_6493 : sc.T ^ 2 ≤ g.β := (pow_le_pow_right₀ aux_sym_9572 (by omega)).trans h_step_49283
  have h_step_23329 : 100 * sc.T ≤ sc.T ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right sc.aux_sym_5686 aux_sym_4786.le
  have h_step_7662 : 100 ≤ g.β := by linarith [sc.aux_sym_5686]
  have h_step_50370 : 100 ≤ g.β * sc.T := h_step_7662.trans (le_mul_of_one_le_right h_step_45916.le aux_sym_9572)
  have h_step_12965 : sc.T ≤ g.β * sc.T := le_mul_of_one_le_left aux_sym_4786.le (by linarith)
  have h_step_17974 : (1 : ℝ) ≤ g.β * sc.T := by linarith
  have h_step_54443 : 10 * (g.β * sc.T) ≤ (g.β * sc.T) ^ 2 := by
    rw [sq]; exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have h_step_2699 : (g.β * sc.T) ^ 2 ≤ sc.lo := (pow_le_pow_right₀ h_step_17974 (by omega)).trans h_step_38957
  have h_step_46761 : g.β * sc.T ≤ sc.G :=
    (le_self_pow₀ h_step_17974 (by omega : c ≠ 0)).trans h_step_26254
  have h_step_29171 : Θ ≤ sc.T := (le_self_pow₀ h_step_36657 (by omega)).trans aux_sym_7601
  have h_step_47289 : i₀ ≤ g.K := by omega
  have h_step_34010 : 1 ≤ Real.exp (i₀ * g.η) := Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) g.fld_2681.le)
  have h_step_34463 : Real.exp (i₀ * g.η) ≤ sc.T :=
    le_trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by exact_mod_cast h_step_47289) g.fld_2681.le)) aux_sym_4200
  have h_step_18296 : g.β ≤ g.β * Real.exp (i₀ * g.η) := le_mul_of_one_le_right h_step_45916.le h_step_34010
  have h_step_37717 : g.β * Real.exp (i₀ * g.η) ≤ g.β * sc.T := mul_le_mul_of_nonneg_left h_step_34463 h_step_45916.le
  have h_step_3930 : sc.T ≤ (ϖ : ℝ) := by rw [hϖ]; linarith
  have h_step_27148 : (ϖ : ℝ) ≤ sc.G := by rw [hϖ]; linarith
  have h_step_2318 : (0 : ℝ) < ϖ := by linarith
  have h_step_47700 : 0 < ϖ := by exact_mod_cast h_step_2318
  have h_step_34436 : ∀ P ∈ sc.ω.S, 7 ≤ (P : ℕ) ∧ r < (P : ℕ) ∧ 4 * (ϖ : ℝ) < ((P : ℕ) : ℝ) ∧
      ((P : ℕ) : ℝ) ≤ sc.Y := by
    intro P hP
    have hw := sc.aux_sym_7862 P hP
    have h4 : 4 * (ϖ : ℝ) < sc.lo := by rw [hϖ]; linarith
    have h_step_32379 : (r : ℝ) < sc.lo := by linarith
    have h7 : (7 : ℝ) ≤ sc.lo := by linarith
    refine ⟨by exact_mod_cast h7.trans hw.1, by exact_mod_cast h_step_32379.trans_le hw.1, by linarith [hw.1], hw.2⟩
  have h_step_10118 : (7 : ℝ) ≤ sc.Y := by
    have h := h_step_34436 P₀ hP₀
    have : (7 : ℝ) ≤ ((P₀ : ℕ) : ℝ) := by exact_mod_cast h.1
    linarith [h.2.2.2]
  have h_step_40752 : (1 : ℝ) ≤ sc.Y := by linarith
  have h_step_29079 : (1 : ℝ) ≤ sc.Y ^ sc.n := one_le_pow₀ h_step_40752
  have h_step_5984 : 0 ≤ Real.log sc.Y := Real.log_nonneg h_step_40752
  have h_step_34828 : 0 ≤ sc.n * Real.log sc.Y := mul_nonneg (Nat.cast_nonneg _) h_step_5984
  have h_step_15248 : 0 ≤ Real.log (g.β * sc.T) := Real.log_nonneg h_step_17974
  have h_step_23350 : sc.Y ^ sc.n ≠ 0 := ne_of_gt (lt_of_lt_of_le one_pos h_step_29079)
  have h_step_16801 : g.β * sc.T ≠ 0 := ne_of_gt (lt_of_lt_of_le one_pos h_step_17974)
  have aux_sym_7560 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have aux_sym_5102 : ∀ k m : ℕ, 0 < m → k * m ≤ c → Θ ^ k ≤ sc.T ^ (1 / (m : ℝ)) := fun k m hm aux_sym_9143 =>
    AuxNs3728.aux_le_lem_7465 h_step_36657 aux_sym_7601 (by exact_mod_cast hm) (by exact_mod_cast aux_sym_9143)
  have h_step_8675 : Θ ^ 2 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h := aux_sym_5102 2 1000 (by norm_num) (by omega)
    norm_num at h ⊢
    exact h
  have h_step_23722 : 100 * Θ ≤ Θ ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right hΘ h_step_23845.le
  have hcF : cF ≤ c := by omega
  have h_step_14774 : Real.log (sc.Y ^ sc.n) ≤ Θ := by rw [Real.log_pow]; exact h_step_55190
  have h_step_44279 : Θ ^ (cF + 31) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h := aux_sym_5102 (cF + 31) 1000 (by norm_num) (by omega)
    norm_num at h ⊢
    exact h
  obtain ⟨q, q', aux_sym_2439, h_step_53183, h_step_40849, h_step_9267, h_step_49549, h_step_12648, h_step_12471⟩ := AuxNs3728.log_le_lem_170 (r := r) (c := cF) h_step_29079
    h_step_14774 h_step_50370 h_step_35486 aux_sym_9572 h_step_12965 h_step_8765 hΘ h_step_44279 h_step_45916 rfl h_step_5876.1.2
  haveI : NeZero q := ⟨aux_sym_2439.ne'⟩
  haveI : NeZero q' := ⟨h_step_53183.ne'⟩
  have h_step_5451 : Real.log q ≤ sc.T := by
    have h_step_25416 : 0 ≤ Real.log q' := Real.log_nonneg (Nat.one_le_cast.2 h_step_53183)
    have h1 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
      calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
        _ = sc.T := Real.rpow_one _
    linarith
  set R : ℕ := ⌈(ϖ : ℝ) * sc.G ^ 2⌉₊ with h_step_29834
  have h_step_13195 : (ϖ : ℝ) * sc.G ^ 2 ≤ R := Nat.le_ceil _
  have h_step_42408 : (R : ℝ) ≤ sc.G ^ 4 := by
    have h1 : (R : ℝ) < (ϖ : ℝ) * sc.G ^ 2 + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 : (ϖ : ℝ) * sc.G ^ 2 ≤ sc.G * sc.G ^ 2 := mul_le_mul_of_nonneg_right h_step_27148 (sq_nonneg _)
    have h3 : (1 : ℝ) ≤ sc.G ^ 3 := one_le_pow₀ aux_sym_4939
    have h4 : 100 * sc.G ^ 3 ≤ sc.G * sc.G ^ 3 := mul_le_mul_of_nonneg_right h_step_298 (by linarith)
    have e1 : sc.G * sc.G ^ 2 = sc.G ^ 3 := by ring
    have e2 : sc.G * sc.G ^ 3 = sc.G ^ 4 := by ring
    linarith
  obtain ⟨J⟩ := hF w sc g (aux_sym_4585.aux_lem_21635 h_step_36235 aux_sym_9572 hcF) ((pow_le_pow_right₀ h_step_17974 hcF).trans h_step_26254) he h_step_5876.1.2
    (nnrealFinsetIndicatorDef_6 g f) q (aux_sym_10207.MeasureZmodNs45.aux_lem_1722 g f aux_sym_875) (AuxNs3728.aux_lem_25533 g f)
    (AuxNs3728.aux_le_lem_3636 g f) h_step_9267 h_step_5451
  have h_step_13127 : cS ≤ c := by omega
  have h_step_45126 := h_step_54327 w sc g (AuxNs1240.mono (by omega) h_step_5876) ((pow_le_pow_right₀ h_step_17974 h_step_13127).trans h_step_26254) h_step_50137
    ((pow_le_pow_right₀ aux_sym_4939 h_step_13127).trans h_step_29810) Θ r r 0 hr1 (by simp) hrn h_step_8765 hΘ ((pow_le_pow_right₀ h_step_36657 h_step_13127).trans aux_sym_7601)
    h_step_55190 h_step_35486 hη ϖ i₀ h_step_19059 hϖ f aux_sym_875 hf R h_step_13195 h_step_42408 q q' h_step_40849 h_step_49549 h_step_12471 J
  have h_step_41159 : sc.G ^ 100 ≤ sc.ω.Λ := (pow_le_pow_right₀ aux_sym_4939 (by omega)).trans h_step_29810
  have aux_sym_1068 : (r : ℝ) + ((0 : ℕ) : ℝ) + 4 ≤ sc.T ^ (1 / 1000 : ℝ) := by push_cast; linarith
  have h_step_37700 : (3 : ℝ) ^ r * ((r : ℝ) + 1) * (q' : ℝ) * sc.T ^ 10 ≤ (q : ℝ) :=
    le_trans (le_of_eq (by ring)) h_step_40849
  have aux_sym_8683 := (log_le_of_nnreal_lem_11 (w := w) h_step_50137 aux_sym_1068 (aux_sym_10207.MeasureZmodNs45.aux_lem_1722 g f aux_sym_875)
    (AuxNs3728.aux_le_lem_3636 g f) J h_step_37700 h_step_49549 h_step_12471 h_step_41159 h_step_3930 h_step_27148 h_step_13195 h_step_42408).1
  have h_step_5250 : 10 * aux_sym_7357.aux_decl_302 sc 5 ≤ sc.T ^ (-(1 / 400 : ℝ)) := by
    unfold aux_sym_7357.aux_decl_302
    exact AuxNs3728.aux_le_lem_4355 h_step_50137.1
  have hZT : (100 * Θ) ^ 1000000 ≤ sc.T := by
    calc (100 * Θ) ^ 1000000 ≤ (Θ ^ 2) ^ 1000000 := pow_le_pow_left₀ (by positivity) h_step_23722 _
      _ = Θ ^ 2000000 := by rw [← pow_mul]
      _ ≤ Θ ^ c := pow_le_pow_right₀ h_step_36657 (by omega)
      _ ≤ sc.T := aux_sym_7601
  have hτ' : 0 < sc.τ / sc.T := div_pos sc.aux_sym_3445 aux_sym_4786
  have h_step_52148 : sc.τ / sc.T ≤ sc.τ := div_le_self sc.aux_sym_3445.le aux_sym_9572
  have hcard : (Fintype.card (Unit × Fin (r + 1)) : ℝ) ≤ 100 * Θ := by
    simp only [Fintype.card_prod, Fintype.card_unit, Fintype.card_fin, one_mul]
    push_cast
    linarith
  have h_step_28835 : 10 * sc.Y ^ sc.n ≤ sc.τ / sc.T * q' := by
    rw [div_mul_eq_mul_div, le_div_iff₀ aux_sym_4786]
    linarith
  have h_step_10355 : sc.G ^ (10000 + 20 * ce) ≤ sc.ω.Λ := (pow_le_pow_right₀ aux_sym_4939 (by omega)).trans h_step_29810
  have M2 := aux_sym_6058.zmod_le_of_log_card_lem h_step_50137 he h_step_10355 (by linarith : (100 : ℝ) ≤ 100 * Θ) hZT (by linarith) hτ' h_step_52148 hcard
    (q := fun _ : Unit × Fin (r + 1) => q') (fun _ => h_step_28835) (fun _ => by linarith) h_step_5250 aux_sym_8683
    (fun P => AuxNs4769.of_nnreal_lem_228 sc.n ϖ r 0 g aux_sym_875 P) h_step_45126
  have h_step_48520 : h_step_13564 ≤ c := by omega
  have h_step_51758 : ⌈(aux_sym_7783 : ℝ) * Real.log Θ / g.η⌉₊ ≤ i₀ := by
    refine le_trans (Nat.ceil_mono ?_) hi₀
    refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (Real.log_nonneg h_step_36657)) g.fld_2681.le
    push_cast
    linarith
  have aux_sym_1090 := AuxNs26.mem_of_finset_lem_74 sc.ω (Finset.range (r + 1)) (fun _ => Θ ^ (-((2 * A + 10 : ℕ) : ℝ)))
    (fun k P => distDef_23 (Θ ^ (-((2 * A + 10 : ℕ) : ℝ)))
      (zmodDef_54 (w := w) sc.n (aux_sym_305.aux_decl_837 r k (aux_sym_305.aux_sym_3755 r (r - k) k (finsetSumDef_115 g f))) P) (aux_sym_10693 sc.n ϖ r 0 g f P))
    (fun k hk => h_step_53019 w sc g (AuxNs1240.mono (by omega) h_step_5876) (aux_sym_4585.aux_lem_21635 h_step_36235 aux_sym_9572 h_step_48520)
      ((pow_le_pow_right₀ h_step_17974 h_step_48520).trans h_step_26254) h_step_50137 ((pow_le_pow_right₀ aux_sym_4939 h_step_48520).trans h_step_29810) he Θ r k hr1
      (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)) hrn h_step_8765 hΘ ((pow_le_pow_right₀ h_step_36657 h_step_48520).trans aux_sym_7601) h_step_55190 h_step_35486 hη
      ϖ i₀ h_step_51758 h_step_19059 hϖ f aux_sym_875 hf)
  set a : ℝ := Θ ^ A with h_step_6211
  have ha : 1 ≤ a := one_le_pow₀ h_step_36657
  have h_step_3243 : Θ ^ (2 * A + 10) = a ^ 2 * Θ ^ 10 := by rw [h_step_6211]; ring
  have hA' : Θ ^ (-((2 * A + 10 : ℕ) : ℝ)) = (a ^ 2 * Θ ^ 10)⁻¹ := by
    rw [Real.rpow_neg h_step_23845.le, Real.rpow_natCast, h_step_3243]
  have hA : Θ ^ (-(A : ℝ)) = a⁻¹ := by rw [Real.rpow_neg h_step_23845.le, Real.rpow_natCast]
  have aux_sym_10642 : 0 ≤ (a ^ 2 * Θ ^ 10)⁻¹ := by positivity
  have h_step_1806 : ∀ j ≤ 6, aux_sym_7357.aux_decl_302 sc j ≤ (a ^ 2 * Θ ^ 10)⁻¹ := by
    intro j hj
    have h1 := AuxNs3728.aux_le_lem_8176 aux_sym_9572 hj
    have h2 : Θ ^ (2 * A + 10) ≤ sc.T ^ (1 / 729 : ℝ) := by
      have h := aux_sym_5102 (2 * A + 10) 729 (by norm_num) (by omega)
      norm_num at h ⊢
      exact h
    unfold aux_sym_7357.aux_decl_302
    refine h1.trans ?_
    rw [Real.rpow_neg aux_sym_4786.le, ← h_step_3243]
    exact inv_anti₀ (by positivity) h2
  have h5 := h_step_1806 5 (by norm_num)
  have aux_sym_10106 := h_step_1806 6 le_rfl
  have h_step_28278 : 0 ≤ aux_sym_7357.aux_decl_302 sc 5 := Real.rpow_nonneg aux_sym_4786.le _
  have h_step_14821 : 0 ≤ aux_sym_7357.aux_decl_302 sc 6 := Real.rpow_nonneg aux_sym_4786.le _
  have h_step_8821 : 62 * (a ^ 2 * Θ ^ 10)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one (by positivity)]
    have h1 : (100 : ℝ) ^ 10 ≤ Θ ^ 10 := pow_le_pow_left₀ (by norm_num) hΘ 10
    have h2 : Θ ^ 10 ≤ a ^ 2 * Θ ^ 10 := le_mul_of_one_le_left (by positivity) (one_le_pow₀ ha)
    norm_num at h1
    linarith
  rw [hA]
  refine AuxNs26.AuxNs6603.mono sc.ω (AuxNs26.AuxNs6603.aux_decl_400 sc.ω aux_sym_1090 M2) ?_ fun P hP hQ E hE => ?_
  · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hA']
    have := AuxNs3728.aux_le_lem_6610 hΘ ha h_step_8765 h_step_14821 aux_sym_10106
    push_cast
    linarith
  · obtain ⟨h7, h_step_29253, h_step_56132, h_step_43370⟩ := h_step_34436 P hP
    have h_step_44527 := AuxNs3728.of_nnreal_lem_104 w.aux_sym_545 g f aux_sym_875 hf P (by linarith) h_step_56132
    have aux_sym_6035 : 0 ≤ (a ^ 2 * Θ ^ 10)⁻¹ + (20 * aux_sym_7357.aux_decl_302 sc 6 + 4 * (10 * aux_sym_7357.aux_decl_302 sc 5) + aux_sym_7357.aux_decl_302 sc 6) := by
      linarith
    have h_step_45482 : (a ^ 2 * Θ ^ 10)⁻¹ + (20 * aux_sym_7357.aux_decl_302 sc 6 + 4 * (10 * aux_sym_7357.aux_decl_302 sc 5) + aux_sym_7357.aux_decl_302 sc 6) ≤
        62 * (a ^ 2 * Θ ^ 10)⁻¹ := by linarith
    have hd := AuxNs3728.dist_log_le_of_zmod_lem_13 (w := w) hr1 sc.aux_sym_1418 h_step_47700 g f P h7 h_step_29253 h_step_44527 aux_sym_6035 (by linarith)
      (fun k hk => by
        intro E₁ E₂ h
        refine (hQ.1 k (Finset.mem_range.2 (by omega)) E₁ E₂ h).trans ?_
        rw [hA']
        linarith)
      (fun E hE => (hQ.2 E hE).trans (by linarith)) hE
    refine hd.trans ?_
    have hP0 : (0 : ℝ) < ((P : ℕ) : ℝ) := by exact_mod_cast P.2.pos
    have hL : ((r : ℝ) + 1) * sc.n * Real.log (P : ℕ) ≤ ((r : ℝ) + 1) * Θ := by
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact le_trans (mul_le_mul_of_nonneg_left (Real.log_le_log hP0 h_step_43370) (Nat.cast_nonneg _)) h_step_55190
    exact AuxNs3728.aux_le_lem_3846 hΘ ha (Nat.cast_nonneg r) h_step_8765 hL aux_sym_6035 h_step_45482

end aux_sym_10207.aux_sym_142.AuxNs1394
