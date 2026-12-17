module
public import Proofs.Measure.MeasureZmodFilterLe2
public import Proofs.Measure.MeasureZmodFilter39
public import Proofs.Measure.MeasureFilterLog5
public import Proofs.Measure.MeasureZmodFilterExists2
public import Proofs.Measure.MeasureZmodFilterEq
public import Proofs.Measure.MeasureDistSqrt2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs77.AuxNs909

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs829 aux_sym_10207.Filter

namespace AuxNs6680

theorem aux_le_lem_9480 {T τ S : ℝ} (hT : 100 ≤ T) (h_step_31128 : 0 ≤ τ) (hτ : τ ≤ 2 / T) (hS : S ≤ T ^ (1 / 1000 : ℝ)) :
    aux_sym_406 τ S ≤ 2 * T ^ (-((1 / 3 : ℝ) ^ 7)) := by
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
      _ = 2 * T ^ (-(3 / 16 : ℝ)) := Real.sqrt_sq (mul_nonneg (by norm_num) (Real.rpow_nonneg aux_sym_4786 _))
  exact hk.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)) (by norm_num))

theorem le_of_exp_lem_33 (sc : AuxStruct286) (g : aux_sym_6503) {ϖ : ℝ} (i₀ : ℕ) (hT : 2500 ≤ sc.T)
    (hϖ : ϖ = 2 / 5 * (g.β * Real.exp (i₀ * g.η))) (h_step_37521 : g.β⁻¹ ≤ sc.τ) :
    0 < ϖ ∧ 1000 / ϖ ≤ aux_sym_7357.aux_decl_302 sc 7 := by
  have aux_sym_4786 : 0 ≤ sc.T := by linarith
  have h_step_41466 : 0 < sc.T := by linarith
  have aux_sym_9572 : 1 ≤ sc.T := by linarith
  have hβ := g.fld_2271
  have hex : 1 ≤ Real.exp (i₀ * g.η) := Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) g.fld_2681.le)
  have h_step_615 : 2 / 5 * g.β ≤ ϖ := by
    rw [hϖ]
    have := mul_le_mul_of_nonneg_left hex hβ.le
    linarith
  have h_step_2318 : 0 < ϖ := lt_of_lt_of_le (by positivity) h_step_615
  refine ⟨h_step_2318, ?_⟩
  have h1 : 1000 / ϖ ≤ 2500 * g.β⁻¹ := by
    calc 1000 / ϖ ≤ 1000 / (2 / 5 * g.β) := div_le_div_of_nonneg_left (by norm_num) (by positivity) h_step_615
      _ = 2500 * g.β⁻¹ := by field_simp; ring
  have h2 : sc.e / sc.T ≤ 1 / sc.T / sc.T := div_le_div_of_nonneg_right sc.aux_sym_2272 aux_sym_4786
  have h3 : (sc.e / sc.T) ^ 4 ≤ (1 / sc.T / sc.T) ^ 4 :=
    pow_le_pow_left₀ (div_nonneg sc.aux_sym_1729.le aux_sym_4786) h2 4
  have h4 : 2500 * (1 / sc.T / sc.T) ^ 4 ≤ (sc.T ^ 7)⁻¹ := by
    have h7 : 0 < sc.T ^ 7 := pow_pos h_step_41466 7
    rw [show (1 / sc.T / sc.T) ^ 4 = 1 / (sc.T * sc.T ^ 7) by field_simp]
    rw [inv_eq_one_div, mul_one_div, div_le_div_iff₀ (by positivity) h7]
    linarith [mul_le_mul_of_nonneg_right hT h7.le]
  have h5 : (sc.T ^ 7)⁻¹ ≤ aux_sym_7357.aux_decl_302 sc 7 := by
    unfold aux_sym_7357.aux_decl_302
    rw [show (sc.T ^ 7)⁻¹ = sc.T ^ (-(7 : ℝ)) by
      rw [Real.rpow_neg aux_sym_4786, show (7 : ℝ) = ((7 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]]
    exact Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
  have aux_sym_10106 := sc.fld_2523
  linarith

theorem aux_le_lem_7465 {Θ T : ℝ} {C j : ℕ} (hΘ : 1 ≤ Θ) (aux_sym_7601 : Θ ^ (1000 * C) ≤ T) (hj : j ≤ C) :
    Θ ^ j ≤ T ^ (1 / 1000 : ℝ) := by
  have h0 : 0 ≤ Θ ^ j := by positivity
  have h1 : (Θ ^ j) ^ 1000 ≤ T := by
    rw [← pow_mul]; exact (pow_le_pow_right₀ hΘ (by omega)).trans aux_sym_7601
  have h2 := Real.rpow_le_rpow (by positivity) h1 (by positivity : (0 : ℝ) ≤ ((1000 : ℕ) : ℝ)⁻¹)
  rw [Real.pow_rpow_inv_natCast h0 (by norm_num)] at h2
  convert h2 using 2
  norm_num

end AuxNs6680

open AuxNs6680 in
theorem exp_log_eq_zero_lem : ∃ C₁ c₁ : ℕ, ∀ C c : ℕ, C₁ ≤ C → c₁ ≤ c →
    ∀ {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {g : aux_sym_6503} {ε Θ : ℝ} {κ m N q' : ℕ} [NeZero N] [NeZero q']
      {𝓔 : Finset (AuxStruct196 κ m → ℤ)} {ϖ : ℝ≥0} {R i₀ kl aux_sym_2565 : ℕ},
    AuxNs1240 c sc g → aux_sym_7357.auxDef_12108 sc → 0 < ε → κ = ⌈ε⁻¹ ^ 2⌉₊ → (m : ℝ) ≤ Θ → (κ : ℝ) ≤ Θ → 100 ≤ Θ →
    (C : ℝ) ≤ Θ → Θ ^ c ≤ sc.T → (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η)) → (ϖ : ℝ) * Θ ^ C ≤ R →
    (R : ℝ) ≤ ϖ * sc.T → Function.Injective (finsetDef_400 𝓔 N) →
    (∀ x α, |(finsetDef_400 𝓔 N x α : ℝ)| ≤ N * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C) → Real.log N ≤ Θ → sc.T ^ c ≤ N →
    Θ ^ (1000 * C) ≤ sc.T → 1 ≤ m → (q' : ℝ) * sc.T ^ c ≤ N →
    AuxNs207.AuxNs462 (aux_sym_2578 (w := w) 𝓔 N ϖ R) (Θ ^ C) (100 * m) (aux_sym_7357.aux_decl_302 sc 7) →
    ∀ ζ : ∀ β : AuxStruct196 κ 0, ZmodDistLogStruct2 w sc q' (nnrealFinsetIndicatorDef_5 g i₀ kl aux_sym_2565 β), (∀ β, aux_sym_7357.ZmodNnrealStruct (ζ β)) →
    Le (auxDef_4222 (k := 0) 𝓔 N (N₁ := q')) (aux_sym_2578 (w := w) 𝓔 N ϖ R)
      (AuxNs207.add (AuxStruct302.aux_sym_8746 ((m - 0 : ℕ) : ℝ≥0)) (AuxStruct302.smul ((4 * m + 0 : ℕ) : ℝ≥0) (AuxStruct302.aux_decl_151 fun β => (ζ β).toAuxStruct302)))
      (C₁ * ((m + 1) * aux_sym_7357.aux_decl_302 sc 7)) := by
  obtain ⟨aux_sym_8072, h_step_33172⟩ := nnreal_finset_le_lem_6
  refine ⟨4 * aux_sym_8072 + 208, 12, ?_⟩
  intro C c hC hc w sc g ε Θ κ m N q' _ _ 𝓔 ϖ R i₀ kl aux_sym_2565 h_step_5876 h_step_50137 hε hκ h_step_22233 h_step_14765 hΘ h_step_36125 aux_sym_7601 hϖ hR1 h_step_2433
    hinj aux_sym_7917 h_step_33088 h_step_37502 h_step_32936 hm hq' aux_sym_3024 ζ hζ
  have h_step_3777 : 8 ≤ C := by omega
  have hT : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have aux_sym_4786 : (0 : ℝ) ≤ sc.T := by linarith
  have h_step_41466 : (0 : ℝ) < sc.T := by linarith
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith
  have h_step_17044 : (2500 : ℝ) ≤ sc.T := le_trans ((by norm_num : (2500 : ℝ) ≤ 10 ^ 4).trans
    (pow_le_pow_right₀ (by norm_num) (by norm_num) : (10 : ℝ) ^ 4 ≤ 10 ^ 5000)) h_step_50137.1
  have h_step_36657 : (1 : ℝ) ≤ Θ := by linarith
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h_step_32593 : 0 ≤ aux_sym_7357.aux_decl_302 sc 7 := Real.rpow_nonneg aux_sym_4786 _
  have h_step_13241 : sc.T ≤ sc.T ^ c := le_self_pow₀ aux_sym_9572 (by omega)
  have h_step_8625 : Real.log sc.T ≤ Θ := (Real.log_le_log h_step_41466 (h_step_13241.trans h_step_37502)).trans h_step_33088
  have hS : Θ ^ C ≤ sc.T ^ (1 / 1000 : ℝ) := AuxNs6680.aux_le_lem_7465 h_step_36657 h_step_32936 le_rfl
  have h_step_10300 : Θ ≤ sc.T ^ (1 / 1000 : ℝ) := by
    simpa using AuxNs6680.aux_le_lem_7465 (j := 1) h_step_36657 h_step_32936 (by omega)
  have h_step_7507 : Θ ^ 3 ≤ sc.T ^ (1 / 1000 : ℝ) := AuxNs6680.aux_le_lem_7465 h_step_36657 h_step_32936 (by omega)
  have h_step_30688 : (κ : ℝ) * (m + 1) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have e1 : (κ : ℝ) * (m + 1) ≤ Θ * (Θ + 1) := mul_le_mul h_step_14765 (by linarith) (by positivity) (by linarith)
    have e2 : Θ * (Θ + 1) ≤ Θ ^ 3 := by
      have : Θ + 1 ≤ Θ * Θ := by nlinarith only [hΘ]
      calc Θ * (Θ + 1) ≤ Θ * (Θ * Θ) := mul_le_mul_of_nonneg_left this (by linarith)
        _ = Θ ^ 3 := by ring
    linarith
  have h_step_53945 : Real.log N ≤ sc.T ^ (1 / 1000 : ℝ) := h_step_33088.trans h_step_10300
  have hF : 100 ≤ ⌊sc.T⌋₊ := Nat.le_floor (by exact_mod_cast hT)
  have aux_sym_2568 : (1 : ℝ) ≤ (⌊sc.T⌋₊ : ℝ) := by exact_mod_cast (show 1 ≤ ⌊sc.T⌋₊ by omega)
  have h_step_33908 : (⌊sc.T⌋₊ : ℝ) ≤ sc.T := Nat.floor_le aux_sym_4786
  have h_step_41530 : sc.T ≤ 2 * (⌊sc.T⌋₊ : ℝ) := by
    have := Nat.lt_floor_add_one sc.T
    linarith
  obtain ⟨aux_sym_10933, h_step_35146⟩ : ∃ aux_sym_10933 : ℕ, aux_sym_10933 = q' * ⌊sc.T⌋₊ ^ 8 := ⟨_, rfl⟩
  have h_step_37156 : aux_sym_10933 ≠ 0 := by rw [h_step_35146]; exact mul_ne_zero (NeZero.ne q') (pow_ne_zero _ (by omega))
  have : NeZero aux_sym_10933 := ⟨h_step_37156⟩
  have h_step_41019 : (aux_sym_10933 : ℝ) = q' * (⌊sc.T⌋₊ : ℝ) ^ 8 := by rw [h_step_35146]; push_cast; ring
  have h_step_55689 : (aux_sym_10933 : ℝ) * sc.T ^ 4 ≤ N := by
    rw [h_step_41019]
    have a1 : (⌊sc.T⌋₊ : ℝ) ^ 8 ≤ sc.T ^ 8 := pow_le_pow_left₀ (by positivity) h_step_33908 8
    have a2 : sc.T ^ 12 ≤ sc.T ^ c := pow_le_pow_right₀ aux_sym_9572 hc
    have aux_sym_2439 : (0 : ℝ) ≤ q' := Nat.cast_nonneg _
    calc (q' : ℝ) * (⌊sc.T⌋₊ : ℝ) ^ 8 * sc.T ^ 4 ≤ q' * sc.T ^ 8 * sc.T ^ 4 := by gcongr
      _ = q' * sc.T ^ 12 := by ring
      _ ≤ q' * sc.T ^ c := mul_le_mul_of_nonneg_left a2 aux_sym_2439
      _ ≤ N := hq'
  have h_step_18338 : Real.log aux_sym_10933 ≤ Θ := by
    have h_step_37605 : (1 : ℝ) ≤ aux_sym_10933 := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h_step_37156
    have : (aux_sym_10933 : ℝ) ≤ N := by
      have := mul_le_mul_of_nonneg_left (one_le_pow₀ aux_sym_9572 : (1 : ℝ) ≤ sc.T ^ 4) (by linarith : (0 : ℝ) ≤ aux_sym_10933)
      linarith
    exact (Real.log_le_log (by linarith) this).trans h_step_33088
  have h_step_4274 : Function.Injective (finsetDef_400 ({0} : Finset (AuxStruct196 κ 0 → ℤ)) aux_sym_10933) := by
    intro x y hxy
    have hx0 := Finset.mem_singleton.mp x.1.2
    have hy0 := Finset.mem_singleton.mp y.1.2
    refine Prod.ext (Subtype.ext (hx0.trans hy0.symm)) (funext fun α => ?_)
    have h := congrFun hxy α
    simp only [finsetDef_400, hx0, hy0, Pi.zero_apply, mul_zero, zero_add, Nat.cast_inj] at h
    exact ZMod.val_injective _ h
  have hB0 : ∀ x α, |(finsetDef_400 ({0} : Finset (AuxStruct196 κ 0 → ℤ)) aux_sym_10933 x α : ℝ)| ≤ aux_sym_10933 := by
    intro x α
    have hx0 := Finset.mem_singleton.mp x.1.2
    simp only [finsetDef_400, hx0, Pi.zero_apply, mul_zero, zero_add, Int.cast_natCast]
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast (ZMod.val_lt _).le
  have h_step_26612 : ∀ v, Le (zmodFinsetDef_29 𝓔 N ({0} : Finset (AuxStruct196 κ 0 → ℤ)) aux_sym_10933) (auxDef_66 (w := w) m v (finsetDef_400 𝓔 N))
      (AuxNs207.nnreal_aux (nnrealDef_215 m 0 v) id (auxDef_66 (w := w) 0 v (finsetDef_400 ({0} : Finset (AuxStruct196 κ 0 → ℤ)) aux_sym_10933))) (aux_sym_7357.aux_decl_302 sc 7) :=
    fun v => of_log_finset_lem_4 h_step_50137 (by omega) hinj h_step_4274 hB0 h_step_55689 h_step_53945 h_step_30688 v
  obtain ⟨h_step_2318, h_step_47979⟩ := AuxNs6680.le_of_exp_lem_33 sc g i₀ h_step_17044 hϖ h_step_5876.1.2
  have h_step_615 : 0 < ϖ := by exact_mod_cast h_step_2318
  have ho : 100 / (ϖ : ℝ) ≤ aux_sym_7357.aux_decl_302 sc 7 :=
    (div_le_div_of_nonneg_right (by norm_num) h_step_2318.le).trans h_step_47979
  have h_step_47183 : (sc.T)⁻¹ ≤ aux_sym_7357.aux_decl_302 sc 7 := by
    unfold aux_sym_7357.aux_decl_302
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
  have hmono : ∀ {Γ : Type} [Fintype Γ] {y : AuxStruct302 w Γ} {aux_sym_6930 : ℝ},
      AuxNs207.AuxNs5581 y aux_sym_6930 (sc.T)⁻¹ → AuxNs207.AuxNs5581 y aux_sym_6930 (aux_sym_7357.aux_decl_302 sc 7) :=
    fun h X hX => (h X hX).imp fun _ hu => ⟨hu.1, hu.2.trans h_step_47183⟩
  have h_step_30797 : ∀ v, AuxNs207.AuxNs5581 (AuxStruct302.smul (aux_sym_4323 v) (auxDef_66 (w := w) m v (finsetDef_400 𝓔 N))) ((R : ℝ) / ϖ) (aux_sym_7357.aux_decl_302 sc 7) :=
    fun v => hmono (AuxNs6680.of_log_nnreal_lem_9 hΘ h_step_14765 h_step_22233 hm h_step_3777 h_step_36125 h_step_2318 hR1 hinj aux_sym_7917 h_step_33088 h_step_8625 v)
  obtain ⟨aux_sym_8976, h_step_54573, R₀, h_step_10874⟩ := AuxNs6680.finset_exists_of_log_nnreal_lem (w := w) (sc := sc) (κ := κ) (m := m) (aux_sym_10933 := aux_sym_10933)
    hΘ h_step_14765 h_step_22233 h_step_3777 h_step_2318 hR1 h_step_18338 h_step_8625
  obtain ⟨h_step_9884, h_step_35814⟩ := AuxNs6680.nnreal_finset_lem (w := w) (sc := sc) (g := g) (κ := κ) (aux_sym_10933 := aux_sym_10933) (N₁ := q')
    (R := R) (i₀ := i₀) (kl := kl) (aux_sym_2565 := aux_sym_2565) h_step_615 h_step_47979
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, τ = ((κ * (0 + 1) * q' : ℕ) : ℝ) / aux_sym_10933 := ⟨_, rfl⟩
  have h_step_3393 : (0 : ℝ) < aux_sym_10933 := by exact_mod_cast Nat.pos_of_ne_zero h_step_37156
  have h_step_31128 : 0 ≤ τ := by rw [hτ]; positivity
  have h_step_42157 : ((κ * (0 + 1) * q' : ℕ) : ℝ) ≤ τ * aux_sym_10933 := by rw [hτ]; exact (div_mul_cancel₀ _ h_step_3393.ne').ge
  have h_step_16622 : (κ : ℝ) ≤ (⌊sc.T⌋₊ : ℝ) := by
    have h_step_51629 : (κ : ℝ) ≤ sc.T := h_step_14765.trans ((le_self_pow₀ h_step_36657 (by omega)).trans aux_sym_7601)
    exact_mod_cast Nat.le_floor h_step_51629
  have h_step_53543 : τ ≤ 2 / sc.T := by
    rw [hτ, div_le_div_iff₀ h_step_3393 h_step_41466, h_step_41019]
    push_cast
    have aux_sym_2439 : (0 : ℝ) ≤ q' := Nat.cast_nonneg _
    have h_step_1530 : (⌊sc.T⌋₊ : ℝ) ^ 2 ≤ (⌊sc.T⌋₊ : ℝ) ^ 8 := pow_le_pow_right₀ aux_sym_2568 (by norm_num)
    have e1 : (κ : ℝ) * sc.T ≤ (⌊sc.T⌋₊ : ℝ) * (2 * (⌊sc.T⌋₊ : ℝ)) :=
      mul_le_mul h_step_16622 h_step_41530 aux_sym_4786 (by positivity)
    have e2 : (κ : ℝ) * sc.T ≤ 2 * (⌊sc.T⌋₊ : ℝ) ^ 8 := by nlinarith only [e1, h_step_1530]
    have aux_sym_7858 := mul_le_mul_of_nonneg_left e2 aux_sym_2439
    linarith
  have hτ1 : τ ≤ 1 := h_step_53543.trans (by rw [div_le_one h_step_41466]; linarith)
  have hk := AuxNs6680.aux_le_lem_9480 hT h_step_31128 h_step_53543 hS
  have h := h_step_33172 (w := w) (sc := sc) (g := g) (κ := κ) (m := m) (k := 0) (N := N) (aux_sym_10933 := aux_sym_10933) (N₁ := q')
    (𝓔 := 𝓔) (h_step_31778 := ({0} : Finset (AuxStruct196 κ 0 → ℤ))) (ϖ := ϖ) (R := R) (R₀ := R₀) (i₀ := i₀) (kl := kl) (aux_sym_2565 := aux_sym_2565)
    (δ := aux_sym_7357.aux_decl_302 sc 7) (δ' := aux_sym_7357.aux_decl_302 sc 7) (o := aux_sym_7357.aux_decl_302 sc 7) (e := aux_sym_7357.aux_decl_302 sc 7) (S := Θ ^ C) (τ := τ)
    h_step_50137 (by omega) h_step_615 ho hS hinj h_step_4274 (Finset.singleton_nonempty 0) h_step_30797 (fun v => hmono (aux_sym_8976 v))
    (fun v => hmono (h_step_54573 v)) h_step_32593 h_step_32593 h_step_32593 h_step_26612 aux_sym_3024 h_step_31128 hτ1 h_step_42157 (hmono h_step_10874) h_step_9884 ζ hζ (h_step_35814 ζ)
  refine AuxNs207.aux_lem_29511 h ?_
  have aux_sym_5336 : 100 * (m : ℝ) * aux_sym_406 τ (Θ ^ C) ≤ 100 * m * (2 * aux_sym_7357.aux_decl_302 sc 7) :=
    mul_le_mul_of_nonneg_left hk (by positivity)
  have g1 : 0 ≤ (m : ℝ) * aux_sym_7357.aux_decl_302 sc 7 := by positivity
  have g2 : 0 ≤ (aux_sym_8072 : ℝ) * ((m : ℝ) * aux_sym_7357.aux_decl_302 sc 7) := by positivity
  push_cast
  linarith only [aux_sym_5336, g1, g2, h_step_32593]

end aux_sym_10207.AuxNs77.AuxNs909
