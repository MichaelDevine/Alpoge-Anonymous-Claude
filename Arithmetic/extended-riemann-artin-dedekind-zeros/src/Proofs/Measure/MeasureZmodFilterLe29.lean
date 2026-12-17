module
public import Proofs.Measure.MeasureZmodFilter41
public import Proofs.Measure.MeasureZmodFilter46
public import Proofs.Measure.MeasureMatrixZmodEq17
public import Proofs.Topology.FilterLogNnreal4
public import Proofs.Topology.FilterNnrealLe2
public import Proofs.Measure.MeasureExpNnreal
public import Proofs.Measure.MeasureZmodDistLe
public import Proofs.Measure.MeasureDistSqrt2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.AuxNs77
open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs829 aux_sym_10207.Filter

theorem aux_le_lem_9946 {Θ T : ℝ} (hΘ : 1 ≤ Θ) {c k n : ℕ} (hn : 0 < n) (hk : k * n ≤ c)
    (h : Θ ^ c ≤ T) : Θ ^ k ≤ T ^ (1 / (n : ℝ)) := by
  have h0 : (0 : ℝ) ≤ Θ ^ k := by positivity
  have h1 : Θ ^ k = ((Θ ^ k) ^ n) ^ (1 / (n : ℝ)) := by
    rw [← Real.rpow_natCast (Θ ^ k) n, ← Real.rpow_mul h0, mul_one_div_cancel (by exact_mod_cast hn.ne'), Real.rpow_one]
  rw [h1]
  refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
  rw [← pow_mul]
  exact (pow_le_pow_right₀ hΘ hk).trans h

theorem aux_le_lem_9775 {Θ : ℝ} (h : 100 ≤ Θ) :
    2 * Θ ≤ Θ ^ 2 ∧ Θ * (2 * Θ) ≤ Θ ^ 3 ∧ 2 * (Θ + Θ) ≤ Θ ^ 2 ∧ Θ * Θ ≤ Θ ^ 3 := by
  have h1 := mul_nonneg (sq_nonneg Θ) (sub_nonneg.2 h)
  exact ⟨by nlinarith, by nlinarith [sq_nonneg Θ], by nlinarith, by nlinarith [sq_nonneg Θ]⟩

theorem log_card_le_lem_25 (hTS : zmodExpLogDef_2) : ∃ c₀ : ℕ, ∀ ce : ℕ, c₀ ≤ ce → ∃ C₀ C c : ℕ,
    ∀ (w : aux_sym_9833.AuxNs1686) (sc : AuxStruct286) (g : aux_sym_6503), AuxNs1240 c₀ sc g →
    aux_sym_4585 c sc g sc.T → (g.β * sc.T) ^ c ≤ sc.G → sc.G ^ c ≤ sc.ω.Λ → sc.e = (sc.T ^ ce)⁻¹ → aux_sym_7357.auxDef_12108 sc →
    ∀ (ε Θ : ℝ) (m κ : ℕ), 0 < ε → ε ≤ 1 / 10 → g.η ≤ 1 / 10 → κ = ⌈ε⁻¹ ^ 2⌉₊ → 1 ≤ m → m ≤ sc.n →
      (m : ℝ) ≤ Θ → (κ : ℝ) ≤ Θ → ε⁻¹ ≤ Θ → sc.n * Real.log sc.Y ≤ Θ → 100 ≤ Θ → (C : ℝ) ≤ Θ → Θ ^ c ≤ sc.T →
    ∀ (ϖ : ℝ≥0) (i₀ kl aux_sym_2565 : ℕ), kl ≤ i₀ → i₀ + aux_sym_2565 ≤ g.K →
      (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η)) → aux_sym_2565 = ⌈Real.log 2 / g.η⌉₊ →
      kl = ⌈Real.log ε⁻¹ / g.η⌉₊ →
    ∀ (G : Type) [Fintype G] [DecidableEq G] [Nonempty G] (q q' : ℕ) [NeZero q] [NeZero q']
      (Y : AuxNs269 → AuxStruct302 w (auxDef_993 G κ m → ZMod q)) (ρ : AuxNs269 → ℕ),
      (Fintype.card G : ℝ) ≤ sc.T → (∀ v, (ρ v : ℝ) ≤ Θ) → (q' : ℝ) ≤ q → Real.log q ≤ Θ →
      (Fintype.card (auxDef_993 G κ m) : ℝ) ≤ Θ →
    ∀ (Rx : ℕ) (o : ℝ),
      (∀ i : Fin 3, AuxNs207.AuxNs5581 (AuxStruct302.smul (aux_sym_4323 (aux_sym_1160 i))
        (aux_sym_86.aux_sym_201 (fun _ : auxDef_993 G κ m => q') (aux_sym_1160 i) (ρ (aux_sym_1160 i) : ℝ≥0) (Y (aux_sym_1160 i)))) (Rx / ϖ) o) →
    ∀ (N₁ : ℕ) [NeZero N₁], (N₁ : ℝ) * (C : ℝ) ^ (2 * m) * ((κ : ℝ) * m) ^ (2 * C) * sc.T ^ (2 * c) ≤ q' →
      ((C : ℝ) / ε) ^ (2 * m) * sc.T ^ c ≤ N₁ →
    ∀ ζ : ∀ α : auxDef_993 G κ m, ZmodDistLogStruct2 w sc N₁ (nnrealFinsetIndicatorDef_8 g i₀ kl aux_sym_2565 (α.1.2, α.2)), (∀ α, aux_sym_7357.ZmodNnrealStruct (ζ α)) →
      Le (zmodDef_292 (q := fun _ => N₁)) (nnrealDef_221 ϖ Rx fun v => aux_sym_86.aux_sym_201 (fun _ : auxDef_993 G κ m => q') v (ρ v : ℝ≥0) (Y v))
        (AuxNs207.add (AuxStruct302.aux_sym_8746 (5 * m + sum_aux_3 fun v => (ρ v : ℝ≥0)))
          (AuxStruct302.smul (5 * m : ℝ≥0) (AuxStruct302.aux_decl_151 fun α => (ζ α).toAuxStruct302)))
        (C₀ * (C * m ^ 3 * √ε + aux_sym_7357.aux_decl_302 sc 5 + o + aux_sym_7357.aux_decl_302 sc 7) * √(Fintype.card (auxDef_993 G κ m))) := by
  classical
  obtain ⟨c₀, h_step_19776⟩ := hTS
  refine ⟨c₀, fun ce hce => ?_⟩
  obtain ⟨aux_sym_9327, aux_sym_9258, aux_sym_10075, hT⟩ := h_step_19776 ce hce
  obtain ⟨aux_sym_2962, h_step_24712, cN, hN⟩ := AuxNs259.AuxNs6601.aux_le_lem_5575 aux_sym_9258 aux_sym_10075
  refine ⟨aux_sym_9327, max aux_sym_9258 ⌈aux_sym_2962⌉₊, aux_sym_10075 + cN + aux_sym_9258 + 3000, ?_⟩
  intro w sc g h_step_5876 h_step_36235 h_step_26254 h_step_29810 he h_step_50137 ε Θ m κ hε0 aux_sym_3785 hη hκ hm1 hmn h_step_22233 h_step_14765 h_step_49939 h_step_34514 h_step_16016 h_step_36125 aux_sym_7601 ϖ i₀ kl aux_sym_2565
    aux_sym_8910 hi₀ hϖ h_step_22961 h_step_9585 G _ _ _ q q' _ _ Y ρ h_step_13020 h_step_771 h_step_22689 h_step_7959 h_step_45788 Rx o h_step_2299 N₁ _ h_step_1414 h_step_5504 ζ hζ
  set C : ℕ := max aux_sym_9258 ⌈aux_sym_2962⌉₊ with h_step_29206
  set c : ℕ := aux_sym_10075 + cN + aux_sym_9258 + 3000 with h_step_47321
  have h_step_49552 : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith
  have h_step_36657 : (1 : ℝ) ≤ Θ := by linarith
  have h_step_46483 : (aux_sym_9258 : ℝ) ≤ C := by exact_mod_cast le_max_left _ _
  have h_step_15754 : aux_sym_2962 ≤ (C : ℝ) := (Nat.le_ceil aux_sym_2962).trans (by exact_mod_cast le_max_right _ _)
  have h_step_10953 : (1 : ℝ) ≤ g.β := (one_le_pow₀ aux_sym_9572).trans h_step_36235.2.2.1
  have h_step_45884 : (1 : ℝ) ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le h_step_10953 aux_sym_9572
  have aux_sym_4939 : (1 : ℝ) ≤ sc.G := (one_le_pow₀ h_step_45884).trans h_step_26254
  have h_step_36762 : aux_sym_4585 aux_sym_10075 sc g sc.T := aux_sym_9833.aux_sym_4585.aux_lem_21635 h_step_36235 aux_sym_9572 (by omega)
  have h_step_11188 : (g.β * sc.T) ^ aux_sym_10075 ≤ sc.G := (pow_le_pow_right₀ h_step_45884 (by omega)).trans h_step_26254
  have h_step_1407 : sc.G ^ aux_sym_10075 ≤ sc.ω.Λ := (pow_le_pow_right₀ aux_sym_4939 (by omega)).trans h_step_29810
  have h_step_29171 : Θ ^ aux_sym_10075 ≤ sc.T := (pow_le_pow_right₀ h_step_36657 (by omega)).trans aux_sym_7601
  have h_step_9480 : 1 ≤ κ := by
    rw [hκ]
    exact Nat.succ_le_of_lt (Nat.ceil_pos.2 (by positivity))
  have h_step_37601 : 1 ≤ N₁ := Nat.one_le_iff_ne_zero.mpr (NeZero.ne N₁)
  have hcast : ((κ * m : ℕ) : ℝ) ^ (2 * (C : ℝ)) = ((κ : ℝ) * m) ^ (2 * C) := by
    rw [show (2 * (C : ℝ)) = ((2 * C : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
    push_cast
    ring
  obtain ⟨N, hN1, h_step_23114, h_step_27431, hNB, h_step_26125, h_step_10073⟩ := hN (C : ℝ) h_step_15754 c (by omega) sc.T ε κ m N₁ q' h_step_49552 hε0 aux_sym_3785
    hm1 h_step_9480 h_step_37601 (by rw [hcast]; exact_mod_cast h_step_1414) (by exact_mod_cast h_step_5504)
  haveI : NeZero N := ⟨by omega⟩
  have h_step_33088 : Real.log N ≤ Θ := by
    have aux_sym_6804 : (0 : ℝ) < N := by exact_mod_cast hN1
    exact (Real.log_le_log aux_sym_6804 (h_step_23114.trans h_step_22689)).trans h_step_7959
  obtain ⟨𝓔, -, hinj, aux_sym_2965, aux_sym_3246⟩ := hT w sc g h_step_5876 h_step_36762 h_step_11188 h_step_1407 he h_step_50137 ε Θ m κ hε0 aux_sym_3785 hη hκ hm1 hmn h_step_22233
    h_step_14765 h_step_49939 h_step_34514 h_step_16016 (h_step_46483.trans h_step_36125) h_step_29171 ϖ i₀ kl aux_sym_2565 aux_sym_8910 hi₀ hϖ h_step_22961 h_step_9585 N h_step_27431 h_step_33088
  have aux_sym_4200 : (1 : ℝ) ≤ Real.exp (i₀ * g.η) := Real.one_le_exp (by have := g.fld_2681.le; positivity)
  have h_step_5132 : (2 / 5 : ℝ) ≤ ϖ := by
    have : (1 : ℝ) ≤ g.β * Real.exp (i₀ * g.η) := one_le_mul_of_one_le_of_one_le h_step_10953 aux_sym_4200
    rw [hϖ]
    linarith
  have h_step_24962 : Θ ^ aux_sym_9258 * 100 ≤ sc.T := by
    have h1 : Θ ^ aux_sym_9258 * Θ ≤ sc.T := by
      rw [← pow_succ]
      exact (pow_le_pow_right₀ h_step_36657 (by omega)).trans aux_sym_7601
    have h2 : (0 : ℝ) ≤ Θ ^ aux_sym_9258 := by positivity
    exact (mul_le_mul_of_nonneg_left h_step_16016 h2).trans h1
  have h_step_47700 : (0 : ℝ) ≤ ϖ := ϖ.2
  have h_step_3930 : 40 ≤ (ϖ : ℝ) * sc.T := by linarith [mul_le_mul h_step_5132 h_step_49552 (by norm_num) h_step_47700]
  have hR1 : (ϖ : ℝ) * Θ ^ aux_sym_9258 ≤ (⌈(ϖ : ℝ) * Θ ^ aux_sym_9258⌉₊ : ℕ) := Nat.le_ceil _
  have h_step_2433 : ((⌈(ϖ : ℝ) * Θ ^ aux_sym_9258⌉₊ : ℕ) : ℝ) ≤ ϖ * sc.T := by
    have h1 := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ ϖ * Θ ^ aux_sym_9258 by positivity)
    have h3 : (ϖ : ℝ) * (Θ ^ aux_sym_9258 * 100) ≤ ϖ * sc.T := mul_le_mul_of_nonneg_left h_step_24962 h_step_47700
    linarith [h1, h3, h_step_3930]
  obtain ⟨-, -, -, aux_sym_10764⟩ := aux_sym_3246 _ hR1 h_step_2433
  have hM1 : (1 : ℝ) ≤ √(Fintype.card (auxDef_993 G κ m) : ℝ) := by
    haveI : Nonempty (Fin κ) := ⟨⟨0, by omega⟩⟩
    rw [Real.one_le_sqrt]
    exact_mod_cast Fintype.card_pos
  have h_step_51215 : (0 : ℝ) ≤ aux_sym_7357.aux_decl_302 sc 5 := by unfold aux_sym_7357.aux_decl_302; positivity
  have h_step_7507 : Θ ^ 3 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have := aux_le_lem_9946 h_step_36657 (k := 3) (n := 1000) (by norm_num) (by omega) aux_sym_7601
    convert this using 2 <;> norm_num
  have h_step_8675 : Θ ^ 2 ≤ sc.T ^ (1 / 100 : ℝ) := by
    have := aux_le_lem_9946 h_step_36657 (k := 2) (n := 100) (by norm_num) (by omega) aux_sym_7601
    convert this using 2 <;> norm_num
  have h_step_18324 : Θ ^ 2 ≤ sc.T := (pow_le_pow_right₀ h_step_36657 (by omega)).trans aux_sym_7601
  obtain ⟨h_step_11001, h_step_51689, h_step_4271, h_step_41210⟩ := aux_le_lem_9775 h_step_16016
  have hM : (Fintype.card (auxDef_993 G κ m) : ℝ) * (2 * Θ) ≤ sc.T ^ (1 / 1000 : ℝ) :=
    ((mul_le_mul_of_nonneg_right h_step_45788 (by linarith)).trans h_step_51689).trans h_step_7507
  have hr : ∀ v, (m : ℝ) + (ρ v : ℝ) ≤ sc.T := fun v => by linarith [h_step_771 v]
  have hS : Real.log (∏ _α : auxDef_993 G κ m, (q : ℝ)) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    rw [Finset.prod_const, Real.log_pow, Finset.card_univ]
    refine le_trans ?_ h_step_7507
    have h_step_17229 : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q))
    have h1 : (Fintype.card (auxDef_993 G κ m) : ℝ) * Real.log q ≤ Θ * Θ := mul_le_mul h_step_45788 h_step_7959 h_step_17229 (by linarith)
    linarith
  have hΛ : 2 * (Θ + Θ) ≤ sc.T ^ (1 / 100 : ℝ) := by linarith
  have aux_sym_3024 : ∀ v, AuxNs207.AuxNs462 (aux_sym_86.aux_sym_201 (fun _ : auxDef_993 G κ m => q') v (ρ v : ℝ≥0) (Y v))
      (Real.log (∏ _α : auxDef_993 G κ m, (q : ℝ))) (2 * (Θ + Θ)) 0 := by
    intro v
    refine AuxNs207.aux_lem_4921 (aux_sym_86.of_zmod_log_lem_3 (q' := fun _ : auxDef_993 G κ m => q') v (ρ v : ℝ≥0) (Y v) le_rfl) ?_ le_rfl
    push_cast
    linarith [h_step_771 v]
  have hle : ∀ v, Le (zmodFinsetDef_19 𝓔 N) (aux_sym_86.aux_sym_201 (fun _ : auxDef_993 G κ m => q') v (ρ v : ℝ≥0) (Y v))
      (AuxStruct302.aux_decl_151 fun _ : G => AuxNs207.nnreal_aux (ρ v : ℝ≥0) id (auxDef_66 (w := w) m v (finsetDef_400 𝓔 N)))
      (aux_sym_7357.aux_decl_302 sc 5 * √(Fintype.card (auxDef_993 G κ m) : ℝ)) := fun v =>
    AuxNs207.aux_lem_29511 (FilterLogNs2.nnreal_of_log_finset_lem h_step_50137 v 𝓔 N _ Θ hinj aux_sym_2965 hNB h_step_22689 h_step_7959 h_step_16016 (ρ v)
      (h_step_771 v) (hr v) hM (Y v)) (le_mul_of_one_le_right h_step_51215 hM1)
  have h_step_24673 : (0 : ℝ) ≤ 2 * (Θ + Θ) := by linarith
  let h_step_36115 : AuxNs269 → Prop := fun v => ∃ i : Fin 3, aux_sym_1160 i = v
  let x : AuxNs269 → AuxStruct302 w (∀ _ : auxDef_993 G κ m, ZMod q') := fun v =>
    if h_step_36115 v then aux_sym_86.aux_sym_201 (fun _ : auxDef_993 G κ m => q') v (ρ v : ℝ≥0) (Y v) else AuxNs207.aux_sym_256
  have hxB : ∀ i : Fin 3, x (aux_sym_1160 i) =
      aux_sym_86.aux_sym_201 (fun _ : auxDef_993 G κ m => q') (aux_sym_1160 i) (ρ (aux_sym_1160 i) : ℝ≥0) (Y (aux_sym_1160 i)) :=
    fun i => if_pos ⟨i, rfl⟩
  have h_step_43319 : ∀ v, AuxNs207.AuxNs462 (x v) (Real.log (∏ _α : auxDef_993 G κ m, (q : ℝ))) (2 * (Θ + Θ)) 0 := by
    intro v
    by_cases aux_sym_6589 : h_step_36115 v
    · have hxv : x v = aux_sym_86.aux_sym_201 (fun _ : auxDef_993 G κ m => q') v (ρ v : ℝ≥0) (Y v) := if_pos aux_sym_6589
      rw [hxv]
      exact aux_sym_3024 v
    · have hxv : x v = AuxNs207.aux_sym_256 := if_neg aux_sym_6589
      rw [hxv]
      intro X X' _ _ τ _ _ _
      simp only [AuxNs207.aux_sym_256, dist_self, zero_add]
      exact mul_nonneg h_step_24673 (by unfold aux_sym_406; positivity)
  have hle' : ∀ v, Le (zmodFinsetDef_19 𝓔 N) (x v)
      (AuxStruct302.aux_decl_151 fun _ : G => AuxNs207.nnreal_aux (ρ v : ℝ≥0) id (auxDef_66 (w := w) m v (finsetDef_400 𝓔 N)))
      (aux_sym_7357.aux_decl_302 sc 5 * √(Fintype.card (auxDef_993 G κ m) : ℝ)) := by
    intro v
    by_cases aux_sym_6589 : h_step_36115 v
    · have hxv : x v = aux_sym_86.aux_sym_201 (fun _ : auxDef_993 G κ m => q') v (ρ v : ℝ≥0) (Y v) := if_pos aux_sym_6589
      rw [hxv]
      exact hle v
    · have hxv : x v = AuxNs207.aux_sym_256 := if_neg aux_sym_6589
      rw [hxv]
      refine ⟨(hle v).1, fun A X _ => ?_⟩
      simp only [AuxNs207.aux_sym_256, dist_self]
      exact mul_nonneg h_step_51215 (Real.sqrt_nonneg _)
  have h_step_47504 : ∀ v, AuxNs207.AuxNs5581 (AuxStruct302.smul (aux_sym_4323 v) (x v)) (Rx / ϖ) o := by
    intro v
    by_cases aux_sym_6589 : h_step_36115 v
    · obtain ⟨i, rfl⟩ := aux_sym_6589
      rw [hxB i]
      exact h_step_2299 i
    · have hxv : x v = AuxNs207.aux_sym_256 := if_neg aux_sym_6589
      rw [hxv]
      intro X hX
      obtain ⟨u, -, hu⟩ := h_step_2299 0 X hX
      refine ⟨0, aux_sym_4249.aux_sym_1256.AuxNs6519.aux_lem_21286 (by positivity), ?_⟩
      have h0 : (AuxStruct302.smul (aux_sym_4323 v) (AuxNs207.aux_sym_256 : AuxStruct302 w (∀ _ : auxDef_993 G κ m, ZMod q'))).Y X = 0 := by
        simp [AuxStruct302.smul, AuxNs207.aux_sym_256]
      rw [h0, dist_self]
      exact dist_nonneg.trans hu
  have hx := aux_sym_10764 G (fun _ => q') x ρ (aux_sym_7357.aux_decl_302 sc 5) (Real.log (∏ _α : auxDef_993 G κ m, (q : ℝ))) (2 * (Θ + Θ)) 0
    h_step_13020 hS hΛ h_step_771 (fun _ => hNB) h_step_43319 Rx o h_step_47504 hle' N₁ h_step_26125 h_step_10073 ζ hζ
  have h_step_30410 : nnrealDef_221 ϖ Rx x = nnrealDef_221 ϖ Rx fun v => aux_sym_86.aux_sym_201 (fun _ : auxDef_993 G κ m => q') v (ρ v : ℝ≥0) (Y v) := by
    unfold nnrealDef_221
    simp only [hxB]
  rw [h_step_30410] at hx
  refine AuxNs207.aux_lem_29511 hx ?_
  have h1 : (aux_sym_9258 : ℝ) * m ^ 3 * √ε ≤ (C : ℝ) * m ^ 3 * √ε := by gcongr
  have aux_sym_7333 : (0 : ℝ) ≤ √(Fintype.card (auxDef_993 G κ m) : ℝ) := Real.sqrt_nonneg _
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)) aux_sym_7333

end aux_sym_10207.AuxNs77
