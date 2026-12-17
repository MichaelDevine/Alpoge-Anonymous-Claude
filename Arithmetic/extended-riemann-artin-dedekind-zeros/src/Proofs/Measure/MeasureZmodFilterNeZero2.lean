module
public import Proofs.Measure.MeasureZmodFilter23
public import Proofs.Measure.MeasureZmodFilter41
public import Proofs.Measure.MeasurableMeasureZmod34
public import Proofs.Measure.MeasureZmodFilterLe29
public import Proofs.Measure.MeasureFilterDist23
public import Proofs.Measure.MeasureDistNnreal17
public import Proofs.Measure.MeasureDistSqrt2
public import Proofs.Measure.MeasureZmodDistEq
public import Proofs.ZMod.ZmodNnrealFinsetEq2
public import Proofs.General.ExpLogNnrealLe10
public import Proofs.General.ExpLogLe25
public import Proofs.General.ExpLogLe18
public import Proofs.General.CardLe16

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.aux_sym_142.AuxNs4769
open aux_sym_10207.aux_sym_142
open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_10207.AuxNs829 aux_sym_10207.Filter

theorem exp_log_ne_zero_lem_3 (hTS : AuxNs77.zmodExpLogDef_2) : ∃ c₀ : ℕ, ∀ ce : ℕ, c₀ ≤ ce → ∀ A : ℕ, ∃ C c : ℕ,
    ∀ (w : aux_sym_9833.AuxNs1686) (sc : AuxStruct286) (g : aux_sym_6503), AuxNs1240 c₀ sc g →
    aux_sym_4585 c sc g sc.T → (g.β * sc.T) ^ c ≤ sc.G → aux_sym_7357.auxDef_12108 sc → sc.G ^ c ≤ sc.ω.Λ → sc.e = (sc.T ^ ce)⁻¹ →
    ∀ (Θ : ℝ) (r m k : ℕ), 1 ≤ m → m + k = r → r ≤ sc.n → (r : ℝ) ≤ Θ → 100 ≤ Θ → Θ ^ c ≤ sc.T →
      sc.n * Real.log sc.Y ≤ Θ → Real.log (g.β * sc.T) ≤ Θ → g.η ≤ 1 / 10 →
    ∀ (ϖ : ℝ≥0) (i₀ : ℕ), ⌈C * Real.log Θ / g.η⌉₊ ≤ i₀ → i₀ + ⌈Real.log 2 / g.η⌉₊ ≤ g.K →
      (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η)) →
    ∀ f : ℕ → ℕ, (∀ i, f i ≤ sc.n) →
      (∀ i, f i ≠ 0 → i < g.K ∧ g.aux_sym_2084 i ⊆ Set.Icc (3 * (ϖ : ℝ)) (4 * ϖ)) →
    ∀ (q q' N₁ R : ℕ) [NeZero q] [NeZero q'] [NeZero N₁],
      Θ ^ ((c : ℝ) * Θ) ≤ N₁ → (N₁ : ℝ) * Θ ^ ((c : ℝ) * Θ) ≤ q' → (q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ q →
      Real.log q ^ c ≤ sc.T → 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * q' → 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * N₁ →
      (ϖ : ℝ) * sc.G ^ 2 ≤ R → (R : ℝ) ≤ sc.G ^ 3 →
    ∀ (J : w.AuxNs3805 sc q (nnrealFinsetIndicatorDef_6 g f))
      (aux_sym_7561 : ∀ α : Unit × Fin (m + 1),
        w.AuxNs3805 sc N₁ (AuxNs77.nnrealFinsetIndicatorDef_8 g (κ := 1) i₀ ⌈C * Real.log Θ / g.η⌉₊ ⌈Real.log 2 / g.η⌉₊ ((0 : Fin 1), α.2))),
      Le zmodDef_292 (zmodNnrealDef m k J q' ϖ R)
        (AuxStruct302.auxDef_12680 (AuxStruct302.aux_decl_151 fun _ : Unit × Fin (m + 1) => AuxStruct302.aux_sym_8746 ((5 * r - k : ℕ) : ℝ≥0))
          (AuxStruct302.smul (5 * m : ℝ≥0) (AuxStruct302.aux_decl_151 fun α => (aux_sym_7561 α).toAuxStruct96.toAuxStruct302))) (Θ ^ (-(A : ℝ))) := by
  obtain ⟨c₀, hE⟩ := AuxNs77.log_card_le_lem_25 hTS
  refine ⟨c₀, fun ce hce A => ?_⟩
  obtain ⟨C₀, aux_sym_1549, aux_sym_9789, hE⟩ := hE ce hce
  let C : ℕ := 2 * (A + C₀ + aux_sym_1549 + 10)
  let c : ℕ := 10 ^ 5 * (A + C₀ + C + aux_sym_1549 + aux_sym_9789 + 10) ^ 2
  refine ⟨C, c, ?_⟩
  intro w sc g h_step_5876 h_step_36235 h_step_26254 h_step_50137 h_step_29810 he Θ r m k hm h_step_54531 hrn h_step_8765 hΘ aux_sym_7601 h_step_55190 h_step_45884 hη ϖ i₀ hi₀ h_step_19059 hϖ f aux_sym_875 hf
    q q' N₁ R _ _ _ hN₁ hq' hq h_step_7959 h_step_12471 h_step_10027 hR h_step_50127 J aux_sym_7561
  let ε : ℝ := Θ ^ (-(C : ℝ))
  let κ : ℕ := ⌈ε⁻¹ ^ 2⌉₊
  let aux_sym_2771 : ℝ := max (Real.log q) (Θ ^ (2 * C + 2 + aux_sym_1549))
  let ρ : AuxNs269 → ℕ := fun v => match v with
    | none => k
    | some _ => 0
  have hρ : ∀ v, ((ρ v : ℕ) : ℝ≥0) = aux_sym_8906 k v := by
    intro v; cases v <;> simp [ρ, aux_sym_8906]
  let kl : ℕ := ⌈(C : ℝ) * Real.log Θ / g.η⌉₊
  let aux_sym_2565 : ℕ := ⌈Real.log 2 / g.η⌉₊
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) h_step_50137.1
  have aux_sym_4786 : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos aux_sym_9572
  have h_step_36657 : (1 : ℝ) ≤ Θ := by linarith
  have h_step_23845 : (0 : ℝ) < Θ := by linarith
  have hX1 : 1 ≤ A + C₀ + C + aux_sym_1549 + aux_sym_9789 + 10 := by omega
  have h_step_31711 : 10 ^ 5 * (A + C₀ + C + aux_sym_1549 + aux_sym_9789 + 10) ≤ c := by
    show _ ≤ 10 ^ 5 * (A + C₀ + C + aux_sym_1549 + aux_sym_9789 + 10) ^ 2
    rw [sq]; exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (by omega))
  have h_step_44304 : c = 10 ^ 5 * (A + C₀ + C + aux_sym_1549 + aux_sym_9789 + 10) ^ 2 := rfl
  have h_step_26865 : ∀ a b : ℕ, a ≤ 10 ^ 4 * (A + C₀ + C + aux_sym_1549 + aux_sym_9789 + 10) → b ≤ A + C₀ + C + aux_sym_1549 + aux_sym_9789 + 10 → a * b ≤ c := by
    intro a b ha hb
    calc a * b ≤ (10 ^ 4 * (A + C₀ + C + aux_sym_1549 + aux_sym_9789 + 10)) * (A + C₀ + C + aux_sym_1549 + aux_sym_9789 + 10) := Nat.mul_le_mul ha hb
      _ ≤ c := by
        rw [h_step_44304, sq, Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (by norm_num)
  have h_step_45107 : (2 * C + 2 + aux_sym_1549) * aux_sym_9789 ≤ c := h_step_26865 _ _ (by omega) (by omega)
  have h_step_1212 : (4 * C + 6) * aux_sym_1549 + 2 * C + 2 * aux_sym_9789 ≤ c := by
    have e1 : (4 * C + 6) * aux_sym_1549 ≤ (6 * C + 2 * aux_sym_9789 + 6) * aux_sym_1549 := Nat.mul_le_mul_right _ (by omega)
    have e2 : (6 * C + 2 * aux_sym_9789 + 6) * (aux_sym_1549 + 1) = (6 * C + 2 * aux_sym_9789 + 6) * aux_sym_1549 + (6 * C + 2 * aux_sym_9789 + 6) := by ring
    have aux_sym_7858 := h_step_26865 (6 * C + 2 * aux_sym_9789 + 6) (aux_sym_1549 + 1) (by omega) (by omega)
    omega
  have h_step_21150 : 3 ^ 8 * (A + C₀ + 10) ≤ c := by omega
  have h_step_8237 : 1000 * (2 * C + 2) ≤ c := by omega
  have h_step_37008 : aux_sym_9789 ≤ c := by omega
  have h_step_1769 : 2000 ≤ c := by omega
  have hc0 : (0 : ℝ) < c := by exact_mod_cast (show 0 < c by omega)
  have h_step_41210 : Θ ≤ sc.T ^ ((c : ℝ)⁻¹) := by
    have h := Real.rpow_le_rpow (pow_nonneg h_step_23845.le c) aux_sym_7601 (inv_nonneg.mpr hc0.le)
    rwa [Real.pow_rpow_inv_natCast h_step_23845.le (by omega : c ≠ 0)] at h
  have h_step_18305 : ∀ a : ℕ, 1000 * a ≤ c → Θ ^ a ≤ sc.T ^ ((1 : ℝ) / 1000) := by
    intro a ha
    have h1 : Θ ^ a ≤ (sc.T ^ ((c : ℝ)⁻¹)) ^ a := pow_le_pow_left₀ h_step_23845.le h_step_41210 a
    rw [← Real.rpow_natCast (sc.T ^ _) a, ← Real.rpow_mul aux_sym_4786.le] at h1
    refine h1.trans (Real.rpow_le_rpow_of_exponent_le aux_sym_9572 ?_)
    rw [inv_mul_le_iff₀ hc0]
    have : ((1000 * a : ℕ) : ℝ) ≤ c := by exact_mod_cast ha
    push_cast at this; linarith
  have h_step_2671 : ∀ a b : ℕ, a ≤ b → Θ ^ a ≤ Θ ^ b := fun a b h => pow_le_pow_right₀ h_step_36657 h
  have h_step_40976 : ε⁻¹ = Θ ^ C := by
    simp only [ε]; rw [Real.rpow_neg h_step_23845.le, inv_inv, Real.rpow_natCast]
  have hε0 : 0 < ε := Real.rpow_pos_of_pos h_step_23845 _
  have aux_sym_3785 : ε ≤ 1 / 10 := by
    have h1 : (1 : ℝ) ≤ Θ ^ C := one_le_pow₀ h_step_36657
    have h2 : (100 : ℝ) ≤ Θ ^ C := le_trans hΘ (by simpa using h_step_2671 1 C (by omega))
    have : ε = (Θ ^ C)⁻¹ := by rw [← h_step_40976, inv_inv]
    rw [this]; rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  have h_step_9480 : 1 ≤ κ := by
    have : (0 : ℝ) < ε⁻¹ ^ 2 := by positivity
    exact Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr this).ne'
  have h_step_12081 : (κ : ℝ) ≤ 2 * Θ ^ (2 * C) := by
    have h1 := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ ε⁻¹ ^ 2 by positivity)
    have h2 : ε⁻¹ ^ 2 = Θ ^ (2 * C) := by rw [h_step_40976, ← pow_mul, mul_comm]
    have h3 : (1 : ℝ) ≤ Θ ^ (2 * C) := one_le_pow₀ h_step_36657
    simp only [κ]; rw [h2] at h1 ⊢; linarith
  have h_step_53334 : Θ ^ (2 * C + 2 + aux_sym_1549) ≤ aux_sym_2771 := le_max_right _ _
  have h_step_15224 : ∀ a : ℕ, a ≤ 2 * C + 2 + aux_sym_1549 → Θ ^ a ≤ aux_sym_2771 := fun a h => (h_step_2671 a _ h).trans h_step_53334
  have h_step_38868 : Θ ≤ aux_sym_2771 := by simpa using h_step_15224 1 (by omega)
  have h_step_37784 : (m : ℝ) ≤ r := by exact_mod_cast (show m ≤ r by omega)
  have hmn : m ≤ sc.n := by omega
  have h_step_35833 : (m : ℝ) ≤ aux_sym_2771 := by linarith
  have h_step_126 : (Fintype.card (AuxNs77.auxDef_993 Unit κ m) : ℝ) = κ * (m + 1) := by
    simp [AuxNs77.auxDef_993]
  have h_step_7273 : (κ : ℝ) * (m + 1) ≤ Θ ^ (2 * C + 2) := by
    have h1 : (m : ℝ) + 1 ≤ 2 * Θ := by linarith
    have h2 : (0 : ℝ) ≤ κ := Nat.cast_nonneg _
    calc (κ : ℝ) * (m + 1) ≤ (2 * Θ ^ (2 * C)) * (2 * Θ) := by gcongr
      _ = 4 * Θ * Θ ^ (2 * C) := by ring
      _ ≤ Θ * Θ * Θ ^ (2 * C) := by gcongr; linarith
      _ = Θ ^ (2 * C + 2) := by ring
  have h_step_31147 : (κ : ℝ) ≤ aux_sym_2771 := by
    have : (κ : ℝ) ≤ κ * (m + 1) := le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith [(Nat.cast_nonneg m : (0:ℝ) ≤ m)])
    linarith [h_step_15224 (2 * C + 2) (by omega)]
  have h_step_12516 : (Fintype.card (AuxNs77.auxDef_993 Unit κ m) : ℝ) ≤ aux_sym_2771 := by
    rw [h_step_126]; linarith [h_step_15224 (2 * C + 2) (by omega)]
  have h_step_8142 : ε⁻¹ ≤ aux_sym_2771 := by rw [h_step_40976]; exact h_step_15224 C (by omega)
  have h_step_39358 : sc.n * Real.log sc.Y ≤ aux_sym_2771 := by linarith
  have h_step_27833 : 100 ≤ aux_sym_2771 := by linarith
  have h_step_26717 : (aux_sym_1549 : ℝ) ≤ aux_sym_2771 := by
    have h1 := one_add_mul_le_pow (show (-2 : ℝ) ≤ Θ - 1 by linarith) aux_sym_1549
    have h2 : (aux_sym_1549 : ℝ) ≤ 1 + aux_sym_1549 * (Θ - 1) := by
      have h0 : (0 : ℝ) ≤ aux_sym_1549 := Nat.cast_nonneg _
      have h4 : (aux_sym_1549 : ℝ) * 1 ≤ aux_sym_1549 * (Θ - 1) := mul_le_mul_of_nonneg_left (by linarith) h0
      linarith
    have h3 : (1 + (Θ - 1)) ^ aux_sym_1549 = Θ ^ aux_sym_1549 := by ring_nf
    linarith [h_step_15224 aux_sym_1549 (by omega)]
  have h_step_44781 : kl = ⌈Real.log ε⁻¹ / g.η⌉₊ := by
    rw [h_step_40976, Real.log_pow]
  have h_step_13020 : (Fintype.card Unit : ℝ) ≤ sc.T := by simpa using aux_sym_9572
  have h_step_44825 : ∀ v, (ρ v : ℝ) ≤ aux_sym_2771 := by
    intro v; cases v
    · show (k : ℝ) ≤ aux_sym_2771
      have : (k : ℝ) ≤ r := by exact_mod_cast (show k ≤ r by omega)
      linarith
    · show ((0 : ℕ) : ℝ) ≤ aux_sym_2771
      simp; linarith
  have h_step_22233 : (m : ℝ) ≤ Θ := by linarith
  obtain ⟨h_step_22689, hQ, aux_sym_5417, h_step_35264, h_step_53113, h_step_31466⟩ :=
    ExpLogNs15.log_le_lem_378 h_step_50137 h_step_1769 h_step_36657 (show m ≤ r by omega) hq' hq h_step_7959
  obtain ⟨h_step_6013, h_step_16839, h_step_823⟩ := ExpLogNs13.aux_lem_13900 h_step_37008 h_step_5876 h_step_50137 h_step_36235 h_step_26254 h_step_29810
  obtain ⟨h_step_3930, h_step_27148⟩ := ExpLogNs13.le_of_exp_nnreal_lem_3 h_step_5876 h_step_50137 hϖ hR h_step_50127
  have h_step_39840 := ExpLogNs13.exp_le_lem_118 h_step_5876 h_step_50137 h_step_45884
  obtain ⟨h_step_28343, h_step_31901⟩ := ExpLogNs37.le_of_exp_lem_32 (κ := κ) h_step_1212 hΘ rfl h_step_22233 h_step_12081 h_step_39840 hN₁ hq'
  have h_step_34489 : aux_sym_2771 ^ aux_sym_9789 ≤ sc.T := by
    simp only [aux_sym_2771]
    rcases max_choice (Real.log q) (Θ ^ (2 * C + 2 + aux_sym_1549)) with h | h <;> rw [h]
    · exact h_step_31466 aux_sym_9789 h_step_37008
    · rw [← pow_mul]; exact (h_step_2671 _ c h_step_45107).trans aux_sym_7601
  have h_step_18793 : (m : ℝ) + k + 4 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h1 : (m : ℝ) + k = r := by exact_mod_cast h_step_54531
    have h2 : Θ + 4 ≤ Θ ^ 2 := by
      have h4 : Θ * 100 ≤ Θ * Θ := mul_le_mul_of_nonneg_left hΘ h_step_23845.le
      rw [sq]; linarith
    have h3 := h_step_18305 2 (by omega)
    linarith
  have hnm : (Fintype.card ((Unit × Fin κ) × Fin (m + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h1 : (Fintype.card ((Unit × Fin κ) × Fin (m + 1)) : ℝ) = κ * (m + 1) := by simp
    rw [h1]; exact h_step_7273.trans (h_step_18305 _ h_step_8237)
  have h_step_47236 : Real.log q ≤ aux_sym_2771 := le_max_left _ _
  have hR₁ : Fintype.card (Unit × Fin κ) * R ≤ κ * R := by simp
  haveI : Nonempty (Unit × Fin κ) := ⟨((), ⟨0, h_step_9480⟩)⟩
  have hcell : ∀ α : AuxNs77.auxDef_993 Unit κ m, ∃ z : ZmodDistLogStruct2 w sc N₁ (AuxNs77.nnrealFinsetIndicatorDef_8 g i₀ kl aux_sym_2565 (α.1.2, α.2)),
      z.toAuxStruct302 = (aux_sym_7561 ((), α.2)).toAuxStruct96.toAuxStruct302 ∧ aux_sym_7357.ZmodNnrealStruct z := fun α =>
    aux_sym_7357.eq_of_log_nnreal_lem_2 h_step_50137 h_step_35264 (aux_sym_7561 ((), α.2))
  choose ζ hζ using hcell
  have aux_sym_1041 := aux_sym_142.le_of_log_nnreal_lem_2 (w := w) h_step_50137 (Φ := Unit × Fin κ) (m := m) (k := k) (q := q) (q' := q')
    (a := fun _ => nnrealFinsetIndicatorDef_6 g f) (fun _ => J.aux_sym_3831) (fun _ => J.le_one) (fun _ => J) h_step_18793 hnm hQ aux_sym_5417 h_step_12471 h_step_3930 h_step_27148
    (R' := R) (R₁ := κ * R) hR hR₁
  let Y : AuxNs269 → AuxStruct302 w (AuxNs77.auxDef_993 Unit κ m → ZMod q) := fun v =>
    aux_sym_86.zmodNnrealDef_29 (Q := fun _ : AuxNs77.auxDef_993 Unit κ m => q) (aux_sym_8906 k v) fun _ => J
  have h_step_2299 : ∀ i : Fin 3, AuxNs207.AuxNs5581 (AuxStruct302.smul (aux_sym_4323 (aux_sym_1160 i))
      (aux_sym_86.aux_sym_201 (fun _ : AuxNs77.auxDef_993 Unit κ m => q') (aux_sym_1160 i) (ρ (aux_sym_1160 i) : ℝ≥0) (Y (aux_sym_1160 i))))
      ((κ * R : ℕ) / ϖ) (aux_sym_7357.aux_decl_302 sc 5) := by
    intro i
    rw [hρ]
    refine aux_sym_1041.2 (aux_sym_1160 i) ?_
    intro u hu
    fin_cases i <;> simp [aux_sym_1160] at hu <;> subst hu <;> norm_num
  have h_step_31680 := hE w sc g h_step_5876 h_step_6013 h_step_16839 h_step_823 he h_step_50137 ε aux_sym_2771 m κ hε0 aux_sym_3785 hη rfl hm hmn h_step_35833 h_step_31147 h_step_8142
    h_step_39358 h_step_27833 h_step_26717 h_step_34489 ϖ i₀ kl aux_sym_2565 hi₀ h_step_19059 hϖ rfl h_step_44781 Unit q q' Y ρ h_step_13020 h_step_44825 h_step_22689 h_step_47236 h_step_12516
    (κ * R) (aux_sym_7357.aux_decl_302 sc 5) h_step_2299 N₁ h_step_31901 h_step_28343 ζ (fun α => (hζ α).2)
  have hpc : (5 * m : ℝ≥0) + AuxNs77.sum_aux_3 (aux_sym_8906 k) = ((5 * r - k : ℕ) : ℝ≥0) := by
    have h5 : 5 * r - k = 5 * m + 4 * k := by omega
    rw [h5]
    simp [AuxNs77.sum_aux_3, Fin.sum_univ_three, aux_sym_1160, aux_sym_4323, aux_sym_8906]
  have hζ1 : ∀ α, (ζ α).toAuxStruct302 = (aux_sym_7561 ((), α.2)).toAuxStruct96.toAuxStruct302 := fun α => (hζ α).1
  simp only [hρ, hζ1] at h_step_31680
  have h1 := AuxNs207.aux_lem_9056 h_step_31680 aux_sym_1041.1
  rw [hpc] at h1
  have h2 := ZmodNnrealNs7.zmod_of_nnreal_lem_28 (zmodNnrealDef m k J q' ϖ R) (fun β => (aux_sym_7561 β).toAuxStruct96.toAuxStruct302) _ _ h1
  have h3 := aux_sym_142.aux_lem_26397 zmodDef_292 _ _ h_step_9480 h2
  refine AuxNs207.aux_lem_29511 h3 ?_
  exact CardNs.aux_le_lem_4353 (C := C) rfl h_step_21150 hΘ aux_sym_7601 rfl h_step_22233 h_step_9480

end aux_sym_10207.aux_sym_142.AuxNs4769

end
