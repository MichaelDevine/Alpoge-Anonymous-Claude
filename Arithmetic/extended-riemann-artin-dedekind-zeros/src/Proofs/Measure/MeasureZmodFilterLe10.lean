module
public import Proofs.Measure.MeasureZmodFilter22
public import Proofs.Measure.MeasureZmodFilter30
public import Proofs.Measure.MeasureZmodFilter24
public import Proofs.Measure.MeasureZmodFilterEqZero2
public import Proofs.Measure.MeasureDistNnrealLe5
public import Proofs.Measure.MeasureZmodDistLe
public import Proofs.Measure.MeasureDistSqrt2
public import Proofs.Measure.MeasureZmodFinsetIff2
public import Proofs.Measure.MeasurableMeasureEnnreal3

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs77

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs829 aux_sym_10207.Filter

namespace AuxNs3708

theorem aux_le_lem_10279 (v : AuxNs269) : ((aux_sym_4323 v : ℝ≥0) : ℝ) ≤ 4 := by
  rcases v with _ | _ <;> norm_num [aux_sym_4323]

theorem aux_le_lem_5682 {T τ S Λ : ℝ} (hT : 100 ≤ T) (h_step_31128 : 0 ≤ τ) (hτ : τ ≤ 2 / T)
    (hS : S ≤ T ^ (1 / 1000 : ℝ)) (hΛ : Λ ≤ T ^ (1 / 100 : ℝ)) :
    4 * max Λ 0 * aux_sym_406 τ S ≤ 8 * T ^ (-((1 / 3 : ℝ) ^ 7)) := by
  have aux_sym_4786 : 0 ≤ T := by linarith
  have h_step_41466 : 0 < T := by linarith
  have aux_sym_9572 : 1 ≤ T := by linarith
  have hsq : √T * √T = T := Real.mul_self_sqrt aux_sym_4786
  have aux_sym_4074 : 2 ≤ √T := by
    rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith)
  have h_step_30092 : 0 < √T := by linarith
  have h_step_44630 : 2 / T ≤ T ^ (-(1 / 2 : ℝ)) := by
    rw [Real.rpow_neg aux_sym_4786, ← Real.sqrt_eq_rpow, div_le_iff₀ h_step_41466]
    calc (2 : ℝ) ≤ √T := aux_sym_4074
      _ = (√T)⁻¹ * T := by rw [eq_comm, inv_mul_eq_iff_eq_mul₀ h_step_30092.ne', hsq]
  have h_step_37908 : τ ≤ T ^ (-(1 / 2 : ℝ)) := hτ.trans h_step_44630
  have hA : τ ^ ((3 : ℝ) / 4) ≤ T ^ (-(3 / 8 : ℝ)) := by
    calc τ ^ ((3 : ℝ) / 4) ≤ (T ^ (-(1 / 2 : ℝ))) ^ ((3 : ℝ) / 4) :=
          Real.rpow_le_rpow h_step_31128 h_step_37908 (by norm_num)
      _ = T ^ (-(3 / 8 : ℝ)) := by rw [← Real.rpow_mul aux_sym_4786]; norm_num
  have hB : τ * S ≤ T ^ (-(3 / 8 : ℝ)) := by
    calc τ * S ≤ τ * T ^ (1 / 1000 : ℝ) := mul_le_mul_of_nonneg_left hS h_step_31128
      _ ≤ T ^ (-(1 / 2 : ℝ)) * T ^ (1 / 1000 : ℝ) :=
          mul_le_mul_of_nonneg_right h_step_37908 (Real.rpow_nonneg aux_sym_4786 _)
      _ = T ^ (-(1 / 2 : ℝ) + 1 / 1000) := (Real.rpow_add h_step_41466 _ _).symm
      _ ≤ T ^ (-(3 / 8 : ℝ)) := Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
  have aux_sym_5406 : (T ^ (-(3 / 16 : ℝ))) ^ 2 = T ^ (-(3 / 8 : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul aux_sym_4786]; norm_num
  have hk : aux_sym_406 τ S ≤ 2 * T ^ (-(3 / 16 : ℝ)) := by
    unfold aux_sym_406
    calc √(3 * τ ^ ((3 : ℝ) / 4) + τ * S) ≤ √((2 * T ^ (-(3 / 16 : ℝ))) ^ 2) :=
          Real.sqrt_le_sqrt (by rw [mul_pow, aux_sym_5406]; linarith)
      _ = 2 * T ^ (-(3 / 16 : ℝ)) := Real.sqrt_sq (by positivity [Real.rpow_nonneg aux_sym_4786 (-(3 / 16 : ℝ))])
  have h_step_46660 : max Λ 0 ≤ T ^ (1 / 100 : ℝ) := max_le hΛ (Real.rpow_nonneg aux_sym_4786 _)
  have aux_sym_6142 : 0 ≤ aux_sym_406 τ S := Real.sqrt_nonneg _
  calc 4 * max Λ 0 * aux_sym_406 τ S ≤ 4 * T ^ (1 / 100 : ℝ) * (2 * T ^ (-(3 / 16 : ℝ))) :=
        mul_le_mul (mul_le_mul_of_nonneg_left h_step_46660 (by norm_num)) hk aux_sym_6142
          (mul_nonneg (by norm_num) (Real.rpow_nonneg aux_sym_4786 _))
    _ = 8 * T ^ ((1 / 100 : ℝ) + -(3 / 16 : ℝ)) := by rw [Real.rpow_add h_step_41466]; ring
    _ ≤ 8 * T ^ (-((1 / 3 : ℝ) ^ 7)) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)) (by norm_num)

theorem le_of_exp_lem_48 (sc : AuxStruct286) (g : aux_sym_6503) {ϖ : ℝ} (i₀ : ℕ)
    (hϖ : ϖ = 2 / 5 * (g.β * Real.exp (i₀ * g.η))) (h_step_37521 : g.β⁻¹ ≤ sc.τ) :
    0 < ϖ ∧ 2 / ϖ ≤ aux_sym_7357.aux_decl_302 sc 7 := by
  have hT := sc.aux_sym_5686
  have aux_sym_4786 : 0 ≤ sc.T := by linarith
  have h_step_41466 : 0 < sc.T := by linarith
  have aux_sym_9572 : 1 ≤ sc.T := by linarith
  have hβ := g.fld_2271
  have hex : 1 ≤ Real.exp (i₀ * g.η) := Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) g.fld_2681.le)
  have h_step_615 : 2 / 5 * g.β ≤ ϖ := by rw [hϖ]; nlinarith
  have h_step_2318 : 0 < ϖ := lt_of_lt_of_le (by positivity) h_step_615
  refine ⟨h_step_2318, ?_⟩
  have h1 : 2 / ϖ ≤ 5 * g.β⁻¹ := by
    calc 2 / ϖ ≤ 2 / (2 / 5 * g.β) := div_le_div_of_nonneg_left (by norm_num) (by positivity) h_step_615
      _ = 5 * g.β⁻¹ := by field_simp
  have he := sc.aux_sym_2272
  have h_step_1284 := sc.aux_sym_1729
  have h2 : sc.e / sc.T ≤ 1 / sc.T / sc.T := div_le_div_of_nonneg_right he aux_sym_4786
  have h3 : (sc.e / sc.T) ^ 4 ≤ (1 / sc.T / sc.T) ^ 4 := pow_le_pow_left₀ (by positivity) h2 4
  have h4 : 5 * (1 / sc.T / sc.T) ^ 4 ≤ (sc.T ^ 7)⁻¹ := by
    have h7 : 0 < sc.T ^ 7 := pow_pos h_step_41466 7
    rw [show (1 / sc.T / sc.T) ^ 4 = 1 / (sc.T * sc.T ^ 7) by field_simp]
    rw [inv_eq_one_div, mul_one_div, div_le_div_iff₀ (by positivity) h7]
    nlinarith
  have h5 : (sc.T ^ 7)⁻¹ ≤ aux_sym_7357.aux_decl_302 sc 7 := by
    unfold aux_sym_7357.aux_decl_302
    rw [show (sc.T ^ 7)⁻¹ = sc.T ^ (-(7 : ℝ)) by
      rw [Real.rpow_neg aux_sym_4786, show (7 : ℝ) = ((7 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]]
    exact Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
  have aux_sym_10106 := sc.fld_2523
  linarith

end AuxNs3708

open AuxNs3708 in
theorem zmod_exp_le_lem : ∀ c₀ ce : ℕ, ∃ C₀ : ℕ, ∀ (C c : ℕ), 8 ≤ C → 2 ≤ c → ∀ (w : aux_sym_9833.AuxNs1686) (sc : AuxStruct286) (g : aux_sym_6503), AuxNs1240 c₀ sc g →
    aux_sym_4585 c sc g sc.T → (g.β * sc.T) ^ c ≤ sc.G → sc.G ^ c ≤ sc.ω.Λ → sc.e = (sc.T ^ ce)⁻¹ → aux_sym_7357.auxDef_12108 sc →
    ∀ (ε Θ : ℝ) (m κ : ℕ), 0 < ε → ε ≤ 1 / 10 → g.η ≤ 1 / 10 → κ = ⌈ε⁻¹ ^ 2⌉₊ → 1 ≤ m → m ≤ sc.n →
      (m : ℝ) ≤ Θ → (κ : ℝ) ≤ Θ → ε⁻¹ ≤ Θ → Real.log sc.Y ≤ Θ → 100 ≤ Θ → (C : ℝ) ≤ Θ → Θ ^ c ≤ sc.T →
    ∀ (ϖ : ℝ≥0) (i₀ kl aux_sym_2565 : ℕ), kl ≤ i₀ → i₀ + aux_sym_2565 ≤ g.K →
      (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η)) → aux_sym_2565 = ⌈Real.log 2 / g.η⌉₊ →
      kl = ⌈Real.log ε⁻¹ / g.η⌉₊ →
    ∀ (N : ℕ) [NeZero N], ((C : ℝ) / ε) ^ (2 * m) * ((κ : ℝ) * m) ^ C * sc.T ^ c ≤ N → Real.log N ≤ Θ →
    ∀ 𝓔 : Finset (AuxStruct196 κ m → ℤ), 𝓔.Nonempty → Function.Injective (finsetDef_400 𝓔 N) →
      (∀ x α, |(finsetDef_400 𝓔 N x α : ℝ)| ≤ N * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C) →
    ∀ R : ℕ, (ϖ : ℝ) * Θ ^ C ≤ R → (R : ℝ) ≤ ϖ * sc.T →
      AuxNs207.aux_sym_7087 (aux_sym_10576 (w := w) 𝓔 N ϖ R) (AuxNs207.nnreal_aux (5 * m : ℝ≥0) id (aux_sym_2578 𝓔 N ϖ R)) (aux_sym_7357.aux_decl_302 sc 6) →
      AuxNs207.AuxNs462 (aux_sym_2578 (w := w) 𝓔 N ϖ R) (Θ ^ C) (100 * m) (aux_sym_7357.aux_decl_302 sc 7) →
      (∀ (N₁ : ℕ) [NeZero N₁], (N₁ : ℝ) * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C * sc.T ^ c ≤ N →
          ((C : ℝ) / ε) ^ m * sc.T ^ c ≤ N₁ →
          ∀ ζ : ∀ α : AuxStruct196 κ m, ZmodDistLogStruct2 w sc N₁ (nnrealFinsetIndicatorDef_8 g i₀ kl aux_sym_2565 α), (∀ α, aux_sym_7357.ZmodNnrealStruct (ζ α)) →
            Le (zmodFinsetDef_5 (𝓔 := 𝓔) (N₁ := N₁)) (aux_sym_2578 (w := w) 𝓔 N ϖ R)
              (AuxStruct302.smul (5 * m : ℝ≥0) (AuxStruct302.aux_decl_151 fun α => (ζ α).toAuxStruct302))
              (C * m ^ 3 * √(ε * κ) + aux_sym_7357.aux_decl_302 sc 7)) →
    ∀ (G : Type) [Fintype G] [DecidableEq G] [Nonempty G] (q : auxDef_993 G κ m → ℕ) [∀ α, NeZero (q α)]
    (x : AuxNs269 → AuxStruct302 w (∀ α, ZMod (q α))) (ρ : AuxNs269 → ℕ) (δ' S Λ e : ℝ), (Fintype.card G : ℝ) ≤ sc.T →
    S ≤ sc.T ^ (1 / 1000 : ℝ) → Λ ≤ sc.T ^ (1 / 100 : ℝ) → (∀ v, (ρ v : ℝ) ≤ Θ) →
    (∀ α, (N : ℝ) * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C * sc.T ^ 4 ≤ q α) →
    (∀ v, AuxNs207.AuxNs462 (x v) S Λ e) → ∀ (Rx : ℕ) (o : ℝ), (∀ v, AuxNs207.AuxNs5581 (AuxStruct302.smul (aux_sym_4323 v) (x v)) (Rx / ϖ) o) →
    (∀ v, Le (zmodFinsetDef_19 𝓔 N) (x v)
      (AuxStruct302.aux_decl_151 fun _ : G => AuxNs207.nnreal_aux (ρ v : ℝ≥0) id (auxDef_66 (w := w) m v (finsetDef_400 𝓔 N))) (δ' * √(Fintype.card (auxDef_993 G κ m)))) →
    ∀ (N₁ : ℕ) [NeZero N₁], (N₁ : ℝ) * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C * sc.T ^ c ≤ N →
      ((C : ℝ) / ε) ^ m * sc.T ^ c ≤ N₁ →
    ∀ ζ : ∀ α : auxDef_993 G κ m, ZmodDistLogStruct2 w sc N₁ (nnrealFinsetIndicatorDef_8 g i₀ kl aux_sym_2565 (α.1.2, α.2)), (∀ α, aux_sym_7357.ZmodNnrealStruct (ζ α)) →
      Le (zmodDef_292 (q := fun _ => N₁)) (nnrealDef_221 ϖ Rx x)
    (AuxNs207.add (AuxStruct302.aux_sym_8746 (5 * m + sum_aux_3 fun v => (ρ v : ℝ≥0))) (AuxStruct302.smul (5 * m : ℝ≥0) (AuxStruct302.aux_decl_151 fun α => (ζ α).toAuxStruct302)))
    (C₀ * (C * m ^ 3 * √ε + δ' + e + o + aux_sym_7357.aux_decl_302 sc 7) * √(Fintype.card (auxDef_993 G κ m))) := by
  intro c₀ ce
  obtain ⟨C₁, hC₁⟩ := aux_le_lem_7739 c₀ ce
  refine ⟨2 * C₁ + 100, ?_⟩
  intro C c hC hc w sc g h_step_5876 h_step_36235 h_step_26254 h_step_29810 he h_step_50137 ε Θ m κ hε aux_sym_3785 hη hκ hm hmn h_step_22233 h_step_14765 h_step_49939 h_step_34514 hΘ h_step_36125 aux_sym_7601
    ϖ i₀ kl aux_sym_2565 aux_sym_8910 h_step_22961 hϖ h_step_31064 h_step_131 N _ h_step_18730 h_step_5841 𝓔 h_step_34279 hinj aux_sym_7917 R hR1 h_step_2433 h_step_42453 aux_sym_3024 h_step_24489 G _ _ _ q _ x ρ δ' S Λ e
    hG hS hΛ hρ hq h_step_11099 Rx o h_step_2299 hx N₁ _ hN₁ hN₁' ζ hζ
  classical
  have h1 := hC₁ C c hC (by omega) w sc g h_step_5876 h_step_36235 he.ge h_step_26254 h_step_29810 h_step_50137 ε Θ m κ hε aux_sym_3785 hη hκ hm hmn h_step_22233 h_step_14765
    h_step_49939 h_step_34514 hΘ h_step_36125 aux_sym_7601 ϖ i₀ kl aux_sym_2565 aux_sym_8910 h_step_22961 hϖ h_step_31064 h_step_131 N h_step_18730 h_step_5841 𝓔 h_step_34279 hinj aux_sym_7917 R hR1 h_step_2433 h_step_42453 aux_sym_3024 G q x ρ
    δ' S Λ e hG hS hΛ hρ hq h_step_11099 Rx o h_step_2299 hx
  have h2 := card_of_zmod_nnreal_lem (w := w) (N₁ := N₁) 𝓔 (aux_sym_2578 (w := w) 𝓔 N ϖ R) (fun α => (ζ α).toAuxStruct302) (5 * m : ℝ≥0)
    ((5 * m : ℝ≥0) + sum_aux_3 fun v => (ρ v : ℝ≥0)) (C * m ^ 3 * √(ε * κ) + aux_sym_7357.aux_decl_302 sc 7)
    (fun g' => h_step_24489 N₁ hN₁ hN₁' (fun β => ζ ((g', β.1), β.2)) (fun β => hζ _))
  have hT := sc.aux_sym_5686
  have aux_sym_4786 : 0 ≤ sc.T := by linarith
  have h_step_41466 : 0 < sc.T := by linarith
  have aux_sym_9572 : 1 ≤ sc.T := by linarith
  have h_step_9480 : 1 ≤ κ := by rw [hκ]; exact Nat.ceil_pos.mpr (by positivity)
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h_step_8571 : (1 : ℝ) ≤ κ := by exact_mod_cast h_step_9480
  have aux_sym_4939 : (1 : ℝ) ≤ Fintype.card G := by exact_mod_cast Fintype.card_pos
  have h_step_43725 : (Fintype.card (auxDef_993 G κ m) : ℝ) = Fintype.card G * κ * (m + 1) := by
    simp only [auxDef_993, Fintype.card_prod, Fintype.card_fin]; push_cast; ring
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = √(Fintype.card (auxDef_993 G κ m) : ℝ) := ⟨_, rfl⟩
  rw [← hP] at h1 ⊢
  have h_step_16459 : (1 : ℝ) ≤ m + 1 := le_add_of_nonneg_left (Nat.cast_nonneg m)
  have h_step_24126 : (1 : ℝ) ≤ κ * (m + 1) := one_le_mul_of_one_le_of_one_le h_step_8571 h_step_16459
  have hM1 : (1 : ℝ) ≤ Fintype.card (auxDef_993 G κ m) := by
    rw [h_step_43725]; exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le aux_sym_4939 h_step_8571) h_step_16459
  have hP1 : 1 ≤ P := by
    rw [hP, show (1 : ℝ) = √1 from Real.sqrt_one.symm]; exact Real.sqrt_le_sqrt hM1
  have hP0 : 0 ≤ P := by linarith
  have aux_sym_4104 : √(Fintype.card G : ℝ) ≤ P := by
    rw [hP]; apply Real.sqrt_le_sqrt; rw [h_step_43725, mul_assoc]
    exact le_mul_of_one_le_right (Nat.cast_nonneg _) h_step_24126
  have h_step_46224 : √(Fintype.card G : ℝ) * √(ε * κ) ≤ √ε * P := by
    rw [hP, ← Real.sqrt_mul (Nat.cast_nonneg _), ← Real.sqrt_mul hε.le]
    apply Real.sqrt_le_sqrt
    rw [h_step_43725]
    have h0 : 0 ≤ ε * (Fintype.card G * κ) := by positivity
    calc (Fintype.card G : ℝ) * (ε * κ) = ε * (Fintype.card G * κ) * 1 := by ring
      _ ≤ ε * (Fintype.card G * κ) * (m + 1) := mul_le_mul_of_nonneg_left h_step_16459 h0
      _ = ε * (Fintype.card G * κ * (m + 1)) := by ring
  have h_step_37854 : 0 ≤ (C : ℝ) * m ^ 3 := by positivity
  have hB1 : √(Fintype.card G : ℝ) * ((C : ℝ) * m ^ 3 * √(ε * κ)) ≤ (C : ℝ) * m ^ 3 * √ε * P := by
    calc √(Fintype.card G : ℝ) * ((C : ℝ) * m ^ 3 * √(ε * κ))
        = (C : ℝ) * m ^ 3 * (√(Fintype.card G : ℝ) * √(ε * κ)) := by ring
      _ ≤ (C : ℝ) * m ^ 3 * (√ε * P) := mul_le_mul_of_nonneg_left h_step_46224 h_step_37854
      _ = (C : ℝ) * m ^ 3 * √ε * P := by ring
  have : Nonempty ↥𝓔 := h_step_34279.to_subtype
  obtain ⟨aux_sym_10280, -, -, aux_sym_4735, -⟩ := aux_sym_4249.aux_sym_1256.aux_lem_31689 (∀ α, ZMod (q α)) ∅
  obtain ⟨E2, -, -, aux_sym_2947, -⟩ := aux_sym_4249.aux_sym_1256.aux_lem_31689 ((∀ α, ZMod (q α)) × (G → aux_sym_8954 𝓔 N)) ∅
  have h_step_50018 : aux_sym_406 0 S = 0 := by
    simp [aux_sym_406, Real.zero_rpow (show (3 : ℝ) / 4 ≠ 0 by norm_num)]
  have he0 : 0 ≤ e := by
    have := h_step_11099 none aux_sym_10280 aux_sym_10280 aux_sym_4735 aux_sym_4735 0 le_rfl zero_le_one
      (aux_sym_4249.aux_sym_1256.aux_sym_1069.aux_eq_zero_lem_86 fun o h => h rfl).le
    rw [h_step_50018, dist_self, mul_zero, add_zero] at this
    exact this
  have h_step_6475 : 0 ≤ o := by
    obtain ⟨u, -, hu⟩ := h_step_2299 none aux_sym_10280 aux_sym_4735
    exact dist_nonneg.trans hu
  have aux_sym_6035 : 0 ≤ δ' := by
    have := (hx none).2 (fun o => (E2 o).1) (fun o => (E2 o).2) aux_sym_2947
    have h0 : 0 ≤ δ' * P := by rw [hP]; exact dist_nonneg.trans this
    by_contra hneg
    exact absurd h0 (not_le.mpr (mul_neg_of_neg_of_pos (lt_of_not_ge hneg) (lt_of_lt_of_le one_pos hP1)))
  have h_step_32593 : 0 ≤ aux_sym_7357.aux_decl_302 sc 7 := Real.rpow_nonneg aux_sym_4786 _
  obtain ⟨h_step_2318, aux_sym_5852⟩ := le_of_exp_lem_48 sc g i₀ hϖ h_step_5876.1.2
  have h_step_7321 : 0 < ϖ := by exact_mod_cast h_step_2318
  have aux_sym_2202 : AuxNs207.auxDef_4804 (![0, 1, 2] : Fin 3 → ℤ) (1, 0) := ⟨by norm_num, fun v => by simp⟩
  have hz : ∀ i : Fin 3, AuxNs207.AuxNs462 (AuxStruct302.smul (aux_sym_4323 (aux_sym_1160 i)) (x (aux_sym_1160 i))) S (4 * max Λ 0) (4 * e) := by
    intro i
    refine AuxNs207.aux_lem_4921 (AuxNs207.of_nnreal_lem_76 _ (h_step_11099 _)) ?_ ?_
    · have h4 := aux_le_lem_10279 (aux_sym_1160 i)
      have hc0 : (0 : ℝ) ≤ (aux_sym_4323 (aux_sym_1160 i) : ℝ) := NNReal.coe_nonneg _
      calc ((aux_sym_4323 (aux_sym_1160 i) : ℝ≥0) : ℝ) * Λ ≤ (aux_sym_4323 (aux_sym_1160 i) : ℝ) * max Λ 0 :=
            mul_le_mul_of_nonneg_left (le_max_left _ _) hc0
        _ ≤ 4 * max Λ 0 := mul_le_mul_of_nonneg_right h4 (le_max_right _ _)
    · exact mul_le_mul_of_nonneg_right (aux_le_lem_10279 _) he0
  have h_step_25907 := AuxNs207.of_nnreal_lem_179 aux_sym_11033 aux_sym_2202 (by norm_num) h_step_7321 Rx
    (z := fun i => AuxStruct302.smul (aux_sym_4323 (aux_sym_1160 i)) (x (aux_sym_1160 i))) hz
  have hM := AuxNs207.of_nnreal_lem_76 3 h_step_25907
  have aux_sym_6804 : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  obtain ⟨h_step_47148, h_step_19812⟩ : ∃ h_step_47148 : ℝ, h_step_47148 = ((Fintype.card (auxDef_993 G κ m) * N₁ : ℕ) : ℝ) / N := ⟨_, rfl⟩
  have h_step_12748 : 0 ≤ h_step_47148 := by rw [h_step_19812]; positivity
  have h_step_5782 : ((Fintype.card (auxDef_993 G κ m) * N₁ : ℕ) : ℝ) ≤ h_step_47148 * N := by rw [h_step_19812]; exact (div_mul_cancel₀ _ aux_sym_6804.ne').ge
  have h_step_30422 : h_step_47148 ≤ 2 / sc.T := by
    rw [h_step_19812, div_le_div_iff₀ aux_sym_6804 h_step_41466]
    push_cast
    rw [h_step_43725]
    have a1 : (κ : ℝ) * m ≤ ((κ : ℝ) * m) ^ C := le_self_pow₀ (one_le_mul_of_one_le_of_one_le h_step_8571 hm1) (by omega)
    have a2 : (1 : ℝ) ≤ (C : ℝ) ^ m := one_le_pow₀ (by exact_mod_cast (show 1 ≤ C by omega))
    have a3 : sc.T ^ 2 ≤ sc.T ^ c := pow_le_pow_right₀ aux_sym_9572 hc
    have aux_sym_6438 : (N₁ : ℝ) * (κ * m) * sc.T ^ 2 ≤ N₁ * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C * sc.T ^ c := by
      calc (N₁ : ℝ) * (κ * m) * sc.T ^ 2 = N₁ * 1 * (κ * m) * sc.T ^ 2 := by ring
        _ ≤ N₁ * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C * sc.T ^ c := by gcongr
    have aux_sym_6135 : (m : ℝ) + 1 ≤ 2 * m := by linarith
    calc (Fintype.card G : ℝ) * κ * (m + 1) * N₁ * sc.T ≤ sc.T * κ * (2 * m) * N₁ * sc.T := by gcongr
      _ = 2 * ((N₁ : ℝ) * (κ * m) * sc.T ^ 2) := by ring
      _ ≤ 2 * N := by linarith
  have h_step_47597 : h_step_47148 ≤ 1 := h_step_30422.trans (by rw [div_le_one h_step_41466]; linarith)
  have h_step_3873 := finset_card_le_lem_15 (N := N) (N₁ := N₁) 𝓔 q h_step_5782
  have hact : ∀ d : auxDef_993 G κ m → ZMod N₁,
      Function.Bijective fun a : (∀ α, ZMod (q α)) => zmodDef_292 (q := fun _ => N₁) a d := by
    intro d
    have : (fun a : (∀ α, ZMod (q α)) => zmodDef_292 (q := fun _ => N₁) a d) =
        fun a => a + fun α => (((d α).val : ℕ) : ZMod (q α)) := by
      funext a α; rfl
    rw [this]; exact (Equiv.addRight _).bijective
  have h3 := AuxNs207.aux_lem_18612 (h_step_36454 := zmodDef_292 (q := fun _ => N₁)) h1 h2 hact h_step_12748 h_step_47597
    (by convert h_step_3873 using 4) hM
  have aux_sym_4132 : 4 * max Λ 0 * aux_sym_406 h_step_47148 S ≤ 8 * aux_sym_7357.aux_decl_302 sc 7 := aux_le_lem_5682 hT h_step_12748 h_step_30422 hS hΛ
  refine AuxNs207.aux_lem_29511 h3 ?_
  have aux_sym_6142 : 0 ≤ aux_sym_406 h_step_47148 S := Real.sqrt_nonneg _
  have f2 : √(Fintype.card G : ℝ) * aux_sym_7357.aux_decl_302 sc 7 ≤ aux_sym_7357.aux_decl_302 sc 7 * P :=
    (mul_le_mul_of_nonneg_right aux_sym_4104 h_step_32593).trans_eq (mul_comm _ _)
  have aux_sym_2616 : e ≤ e * P := le_mul_of_one_le_right he0 hP1
  have aux_sym_9157 : aux_sym_7357.aux_decl_302 sc 7 ≤ aux_sym_7357.aux_decl_302 sc 7 * P := le_mul_of_one_le_right h_step_32593 hP1
  have h_step_11817 : 0 ≤ √ε := Real.sqrt_nonneg _
  have g1 : 0 ≤ (C₁ : ℝ) * ((C : ℝ) * m ^ 3 * √ε) * P := by positivity
  have g2 : 0 ≤ (C₁ : ℝ) * e * P := by positivity
  have aux_sym_8244 : 0 ≤ δ' * P := mul_nonneg aux_sym_6035 hP0
  have aux_sym_10718 : 0 ≤ o * P := mul_nonneg h_step_6475 hP0
  have aux_sym_1654 : 0 ≤ (C : ℝ) * m ^ 3 * √ε * P := by positivity
  have aux_sym_4651 : 0 ≤ e * P := mul_nonneg he0 hP0
  have aux_sym_421 : 0 ≤ aux_sym_7357.aux_decl_302 sc 7 * P := mul_nonneg h_step_32593 hP0
  push_cast
  linarith only [hB1, f2, aux_sym_2616, aux_sym_9157, aux_sym_5852, aux_sym_4132, g1, g2, aux_sym_8244, aux_sym_10718, aux_sym_1654, aux_sym_4651, aux_sym_421]

end aux_sym_10207.AuxNs77
