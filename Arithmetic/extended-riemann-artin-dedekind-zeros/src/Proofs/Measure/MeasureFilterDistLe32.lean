module
public import Proofs.Measure.MeasureZmodFilterLe2
public import Proofs.Measure.MeasureZmodFilter39
public import Proofs.Measure.MeasureFilterDistLe17
public import Proofs.Measure.MeasureDistSqrt2
public import Proofs.General.ExpLogSqrtLe18

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs77.AuxNs909

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs829 aux_sym_10207.Filter

theorem exp_log_le_lem_72 : ∃ C₁ c₁ : ℕ, ∀ C c : ℕ, C₁ ≤ C → c₁ ≤ c →
    ∀ {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {g : aux_sym_6503} {ε Θ : ℝ} {κ m k N aux_sym_10933 q' : ℕ} [NeZero N] [NeZero aux_sym_10933] [NeZero q']
      {𝓔 : Finset (AuxStruct196 κ m → ℤ)} {h_step_31778 : Finset (AuxStruct196 κ k → ℤ)} {ϖ : ℝ≥0} {R i₀ kl aux_sym_2565 : ℕ} {δ : ℝ},
    AuxNs1240 c sc g → aux_sym_7357.auxDef_12108 sc → 0 < ε → κ = ⌈ε⁻¹ ^ 2⌉₊ → (m : ℝ) ≤ Θ → (κ : ℝ) ≤ Θ → 100 ≤ Θ →
    (C : ℝ) ≤ Θ → Θ ^ c ≤ sc.T → (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η)) → (ϖ : ℝ) * Θ ^ C ≤ R →
    (R : ℝ) ≤ ϖ * sc.T → Function.Injective (finsetDef_400 𝓔 N) →
    (∀ x α, |(finsetDef_400 𝓔 N x α : ℝ)| ≤ N * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C) → Real.log N ≤ Θ → sc.T ^ c ≤ N →
    Θ ^ (1000 * C) ≤ sc.T → 1 ≤ k → k < m → Function.Injective (finsetDef_400 h_step_31778 aux_sym_10933) → h_step_31778.Nonempty →
    (∀ x α, |(finsetDef_400 h_step_31778 aux_sym_10933 x α : ℝ)| ≤ aux_sym_10933 * (C : ℝ) ^ k * ((κ : ℝ) * k) ^ C) →
    (aux_sym_10933 : ℝ) * (C : ℝ) ^ k * ((κ : ℝ) * k) ^ C * sc.T ^ 4 ≤ N → (q' : ℝ) * sc.T ^ c ≤ aux_sym_10933 →
    AuxNs207.AuxNs462 (aux_sym_2578 (w := w) 𝓔 N ϖ R) (Θ ^ C) (100 * m) (aux_sym_7357.aux_decl_302 sc 7) →
    AuxNs207.aux_sym_7087 (aux_sym_10576 (w := w) h_step_31778 aux_sym_10933 ϖ R) (AuxNs207.nnreal_aux (5 * k : ℝ≥0) id (aux_sym_2578 h_step_31778 aux_sym_10933 ϖ R)) (aux_sym_7357.aux_decl_302 sc 6) → 0 ≤ δ →
    ∀ ζ : ∀ β : AuxStruct196 κ k, ZmodDistLogStruct2 w sc q' (nnrealFinsetIndicatorDef_5 g i₀ kl aux_sym_2565 β), (∀ β, aux_sym_7357.ZmodNnrealStruct (ζ β)) →
    Le (zmodFinsetDef_5 (𝓔 := h_step_31778) (N₁ := q')) (aux_sym_2578 (w := w) h_step_31778 aux_sym_10933 ϖ R)
      (AuxStruct302.smul (5 * k : ℝ≥0) (AuxStruct302.aux_decl_151 fun β => (ζ β).toAuxStruct302)) δ →
    Le (auxDef_4222 (k := k) 𝓔 N (N₁ := q')) (aux_sym_2578 (w := w) 𝓔 N ϖ R)
      (AuxNs207.add (AuxStruct302.aux_sym_8746 ((m - k : ℕ) : ℝ≥0)) (AuxStruct302.smul ((4 * m + k : ℕ) : ℝ≥0) (AuxStruct302.aux_decl_151 fun β => (ζ β).toAuxStruct302)))
      (C₁ * (δ + (m + 1) * aux_sym_7357.aux_decl_302 sc 7)) := by
  obtain ⟨Co, aux_sym_3753⟩ := AuxNs77.nnreal_finset_le_lem_6
  refine ⟨3 * Co + 108, 12, ?_⟩
  intro C c hC hc w sc g ε Θ κ m k N aux_sym_10933 q' _ _ _ 𝓔 h_step_31778 ϖ R i₀ kl aux_sym_2565 δ h_step_5876 h_step_50137 hε hκ h_step_22233 h_step_14765 hΘ h_step_36125 h_step_41210 hϖ
    h_step_11696 h_step_5519 hinj aux_sym_7917 h_step_33088 h_step_52714 aux_sym_7601 aux_sym_6640 aux_sym_9143 h_step_23218 aux_sym_8036 h_step_35905 h_step_35146 hq' aux_sym_3024 h_step_42453 hδ ζ hζ hle
  have h_step_49552 : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have aux_sym_4786 : (0 : ℝ) < sc.T := by linarith
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith
  have h_step_14160 : (62500 : ℝ) ≤ sc.T :=
    le_trans (by norm_num : (62500 : ℝ) ≤ 10 ^ 5) (le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) h_step_50137.1)
  have aux_sym_9197 : 1 ≤ C := by omega
  have h_step_36657 : (1 : ℝ) ≤ Θ := by linarith
  have hm1 : 1 ≤ m := by omega
  have h_step_16459 : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hkm' : (k : ℝ) ≤ m := by exact_mod_cast aux_sym_9143.le
  have h_step_21676 : (k : ℝ) ≤ Θ := hkm'.trans h_step_22233
  have h_step_9480 : (1 : ℝ) ≤ κ := by
    have : 0 < κ := by rw [hκ]; exact Nat.ceil_pos.mpr (by positivity)
    exact_mod_cast this
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  have h_step_37605 : (1 : ℝ) ≤ aux_sym_10933 := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne aux_sym_10933)
  have h_step_3349 : (1 : ℝ) ≤ C := by exact_mod_cast aux_sym_9197
  have h_step_14675 : Θ ^ 1000 ≤ sc.T := le_trans (pow_le_pow_right₀ h_step_36657 (by omega)) aux_sym_7601
  have h_step_10300 : Θ ≤ sc.T ^ (1 / 1000 : ℝ) := MeasureFilterNs25.aux_le_lem_5744 (by linarith) h_step_14675
  have h_step_34500 : Θ ^ C ≤ sc.T ^ (1 / 1000 : ℝ) :=
    MeasureFilterNs25.aux_le_lem_5744 (by positivity) (by rw [← pow_mul, mul_comm]; exact aux_sym_7601)
  have h_step_13744 : Θ ^ 2 ≤ sc.T := le_trans (pow_le_pow_right₀ h_step_36657 (by norm_num)) h_step_14675
  have h_step_18841 : Θ ^ 3 ≤ Θ ^ C := pow_le_pow_right₀ h_step_36657 (by omega)
  have h_step_33582 : Θ ^ 11 ≤ Θ ^ C := pow_le_pow_right₀ h_step_36657 (by omega)
  have h_step_8625 : Real.log sc.T ≤ Θ := by
    have h_step_13241 : sc.T ≤ sc.T ^ c := le_self_pow₀ aux_sym_9572 (by omega)
    exact (Real.log_le_log aux_sym_4786 (h_step_13241.trans h_step_52714)).trans h_step_33088
  have h_step_6475 : 0 < aux_sym_7357.aux_decl_302 sc 6 := Real.rpow_pos_of_pos aux_sym_4786 _
  have h_step_6791 : aux_sym_7357.aux_decl_302 sc 6 ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos aux_sym_9572 (by norm_num)
  have hlo : Real.log (aux_sym_7357.aux_decl_302 sc 6)⁻¹ ≤ Θ := by
    unfold aux_sym_7357.aux_decl_302
    rw [Real.log_inv, Real.log_rpow aux_sym_4786]
    have : 0 ≤ Real.log sc.T := Real.log_nonneg aux_sym_9572
    linarith
  have h_step_43234 : aux_sym_7357.aux_decl_302 sc 6 ≤ aux_sym_7357.aux_decl_302 sc 7 := Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
  have h_step_49655 : 0 ≤ aux_sym_7357.aux_decl_302 sc 7 := (Real.rpow_pos_of_pos aux_sym_4786 _).le
  have h_step_45884 : sc.T ^ c ≤ g.β := h_step_5876.2.2.2.1
  have h_step_47700 : 0 < (ϖ : ℝ) := by rw [hϖ]; have := g.fld_2271; positivity
  have h_step_3930 : 2 / 5 * sc.T ≤ (ϖ : ℝ) := by
    rw [hϖ]
    have he : 1 ≤ Real.exp (i₀ * g.η) := Real.one_le_exp (by have := g.fld_2681; positivity)
    have h_step_13241 : sc.T ≤ sc.T ^ c := le_self_pow₀ aux_sym_9572 (by omega)
    have h_step_45916 := g.fld_2271
    have : sc.T ≤ g.β * Real.exp (i₀ * g.η) := h_step_13241.trans (h_step_45884.trans (le_mul_of_one_le_right h_step_45916.le he))
    linarith
  have h_step_21238 : Θ ^ C ≤ (R : ℝ) / ϖ := by rw [le_div_iff₀ h_step_47700, mul_comm]; exact h_step_11696
  have h_step_40367 : 100 / (ϖ : ℝ) ≤ aux_sym_7357.aux_decl_302 sc 6 := by
    have h1 : 100 / (ϖ : ℝ) ≤ 250 / sc.T := by rw [div_le_div_iff₀ h_step_47700 aux_sym_4786]; linarith
    exact h1.trans (MeasureFilterNs25.aux_le_lem_7296 sc h_step_14160)
  have h_step_55689 : (aux_sym_10933 : ℝ) ≤ N := by
    have hP1 : 1 ≤ (C : ℝ) ^ k := one_le_pow₀ h_step_3349
    have hP2 : 1 ≤ ((κ : ℝ) * k) ^ C :=
      one_le_pow₀ (one_le_mul_of_one_le_of_one_le h_step_9480 (by exact_mod_cast aux_sym_6640))
    have h_step_9506 : 1 ≤ sc.T ^ 4 := one_le_pow₀ aux_sym_9572
    calc (aux_sym_10933 : ℝ) ≤ aux_sym_10933 * (C : ℝ) ^ k := le_mul_of_one_le_right (by positivity) hP1
      _ ≤ aux_sym_10933 * (C : ℝ) ^ k * ((κ : ℝ) * k) ^ C := le_mul_of_one_le_right (by positivity) hP2
      _ ≤ aux_sym_10933 * (C : ℝ) ^ k * ((κ : ℝ) * k) ^ C * sc.T ^ 4 := le_mul_of_one_le_right (by positivity) h_step_9506
      _ ≤ N := h_step_35146
  have h_step_39523 : Real.log aux_sym_10933 ≤ Θ := (Real.log_le_log (by linarith) h_step_55689).trans h_step_33088
  obtain ⟨h_step_21482, h_step_18517⟩ := MeasureFilterNs25.log_le_lem_801 (A := (N : ℝ)) (κ := (κ : ℝ)) (j := m) (C := C) hΘ hN1 h_step_33088
    aux_sym_9197 h_step_36125 h_step_9480 h_step_14765 hm1 h_step_22233
  obtain ⟨h_step_18855, h_step_26247⟩ := MeasureFilterNs25.log_le_lem_801 (A := (aux_sym_10933 : ℝ)) (κ := (κ : ℝ)) (j := k) (C := C) hΘ h_step_37605 h_step_39523
    aux_sym_9197 h_step_36125 h_step_9480 h_step_14765 aux_sym_6640 h_step_21676
  have h_step_18324 : 100 * Θ ≤ Θ ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right hΘ (by linarith)
  have h_step_49177 : Θ * (Θ + 1) = Θ ^ 2 + Θ := by ring
  have h_step_24126 : (κ : ℝ) * (m + 1) ≤ 2 * Θ ^ 2 := by
    have := mul_le_mul h_step_14765 (by linarith : (m : ℝ) + 1 ≤ Θ + 1) (by positivity) (by linarith)
    linarith
  have h_step_50489 : (κ : ℝ) * (k + 1) ≤ 2 * Θ ^ 2 := by
    have := mul_le_mul h_step_14765 (by linarith : (k : ℝ) + 1 ≤ Θ + 1) (by positivity) (by linarith)
    linarith
  have h_step_19795 : ∀ v : AuxNs269, ((aux_sym_4323 v : ℝ≥0) : ℝ) ≤ 4 := fun v => by cases v <;> norm_num [aux_sym_4323]
  have h_step_38994 : Real.log (aux_sym_7357.aux_decl_302 sc 6)⁻¹ ≤ Θ ^ 2 := hlo.trans (by linarith)
  have h_step_7544 : ∀ v, AuxNs207.AuxNs5581 (AuxStruct302.smul (aux_sym_4323 v) (auxDef_66 (w := w) m v (finsetDef_400 𝓔 N))) (R / ϖ) (aux_sym_7357.aux_decl_302 sc 6) := by
    intro v X hX
    obtain ⟨u, hu, hd⟩ := MeasureFilterNs25.dist_le_of_log_finset_lem (w := w) hinj h_step_21482 aux_sym_7917 hΘ hm1 h_step_22233 h_step_24126 h_step_18517
      (δ := aux_sym_7357.aux_decl_302 sc 6 / 4) (by positivity) (by linarith)
      (MeasureFilterNs25.log_le_lem_583 h_step_6475 (by norm_num) hlo (by linarith) hΘ) v X hX
    refine ⟨aux_sym_4323 v • u, (hu.smul (aux_sym_4323 v)).mono ?_, ?_⟩
    · calc ((aux_sym_4323 v : ℝ≥0) : ℝ) * Θ ^ 10 ≤ 4 * Θ ^ 10 := mul_le_mul_of_nonneg_right (h_step_19795 v) (by positivity)
        _ ≤ Θ * Θ ^ 10 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = Θ ^ 11 := by ring
        _ ≤ Θ ^ C := h_step_33582
        _ ≤ R / ϖ := h_step_21238
    · change dist (aux_sym_4323 v • u) (aux_sym_4323 v • (auxDef_66 (w := w) m v (finsetDef_400 𝓔 N)).Y X) ≤ aux_sym_7357.aux_decl_302 sc 6
      rw [aux_sym_10020.dist_eq_of_nnreal_lem]
      calc ((aux_sym_4323 v : ℝ≥0) : ℝ) * dist u ((auxDef_66 (w := w) m v (finsetDef_400 𝓔 N)).Y X) ≤ 4 * (aux_sym_7357.aux_decl_302 sc 6 / 4) :=
            mul_le_mul (h_step_19795 v) hd dist_nonneg (by norm_num)
        _ = aux_sym_7357.aux_decl_302 sc 6 := by ring
  have h_step_51488 : ∀ v, AuxNs207.AuxNs5581 (AuxStruct302.smul (aux_sym_4323 v) (auxDef_66 (w := w) k v (finsetDef_400 h_step_31778 aux_sym_10933))) (R / ϖ) (aux_sym_7357.aux_decl_302 sc 6) := by
    intro v X hX
    obtain ⟨u, hu, hd⟩ := MeasureFilterNs25.dist_le_of_log_finset_lem (w := w) h_step_23218 h_step_18855 h_step_35905 hΘ aux_sym_6640 h_step_21676 h_step_50489 h_step_26247
      (δ := aux_sym_7357.aux_decl_302 sc 6 / 4) (by positivity) (by linarith)
      (MeasureFilterNs25.log_le_lem_583 h_step_6475 (by norm_num) hlo (by linarith) hΘ) v X hX
    refine ⟨aux_sym_4323 v • u, (hu.smul (aux_sym_4323 v)).mono ?_, ?_⟩
    · calc ((aux_sym_4323 v : ℝ≥0) : ℝ) * Θ ^ 10 ≤ 4 * Θ ^ 10 := mul_le_mul_of_nonneg_right (h_step_19795 v) (by positivity)
        _ ≤ Θ * Θ ^ 10 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = Θ ^ 11 := by ring
        _ ≤ Θ ^ C := h_step_33582
        _ ≤ R / ϖ := h_step_21238
    · change dist (aux_sym_4323 v • u) (aux_sym_4323 v • (auxDef_66 (w := w) k v (finsetDef_400 h_step_31778 aux_sym_10933)).Y X) ≤ aux_sym_7357.aux_decl_302 sc 6
      rw [aux_sym_10020.dist_eq_of_nnreal_lem]
      calc ((aux_sym_4323 v : ℝ≥0) : ℝ) * dist u ((auxDef_66 (w := w) k v (finsetDef_400 h_step_31778 aux_sym_10933)).Y X) ≤ 4 * (aux_sym_7357.aux_decl_302 sc 6 / 4) :=
            mul_le_mul (h_step_19795 v) hd dist_nonneg (by norm_num)
        _ = aux_sym_7357.aux_decl_302 sc 6 := by ring
  have hρ : ∀ v : AuxNs269, ((nnrealDef_215 m k v : ℝ≥0) : ℝ) ≤ Θ := by
    intro v
    cases v with
    | none => simp only [nnrealDef_215, NNReal.coe_zero]; linarith
    | some a =>
      simp only [nnrealDef_215, NNReal.coe_natCast]
      exact (Nat.cast_le.mpr (Nat.sub_le m k)).trans h_step_22233
  have h_step_10635 : 0 < aux_sym_7357.aux_decl_302 sc 6 / (8 * Θ) := by positivity
  have h_step_21177 : aux_sym_7357.aux_decl_302 sc 6 / (8 * Θ) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith
  have h_step_43144 : Real.log (aux_sym_7357.aux_decl_302 sc 6 / (8 * Θ))⁻¹ ≤ Θ ^ 2 :=
    MeasureFilterNs25.log_le_lem_583 h_step_6475 (by linarith) hlo (by linarith) hΘ
  have h_step_24123 : ∀ v, AuxNs207.AuxNs5581 (AuxStruct302.smul (aux_sym_4323 v) (AuxNs207.nnreal_aux (nnrealDef_215 m k v) id (auxDef_66 (w := w) k v (finsetDef_400 h_step_31778 aux_sym_10933))))
      (R / ϖ) (aux_sym_7357.aux_decl_302 sc 6) := by
    intro v X hX
    obtain ⟨u₁, hu₁, hd₁⟩ := MeasureFilterNs25.dist_le_of_log_finset_lem (w := w) h_step_23218 h_step_18855 h_step_35905 hΘ aux_sym_6640 h_step_21676 h_step_50489 h_step_26247 h_step_10635 h_step_21177 h_step_43144 v X hX
    obtain ⟨aux_sym_2424, hu₂, hd₂⟩ := MeasureFilterNs25.dist_le_of_log_lem (w := w) h_step_23218 h_step_18855 h_step_35905 hΘ h_step_50489 h_step_26247 h_step_10635 h_step_21177 h_step_43144 X hX
    refine ⟨aux_sym_4323 v • (u₁ ⊞₂ nnrealDef_215 m k v • aux_sym_2424), ((hu₁.box (hu₂.smul (nnrealDef_215 m k v))).smul (aux_sym_4323 v)).mono ?_, ?_⟩
    · have hr0 : ((nnrealDef_215 m k v : ℝ≥0) : ℝ) * Θ ^ 8 ≤ Θ * Θ ^ 8 :=
        mul_le_mul_of_nonneg_right (hρ v) (by positivity)
      have aux_sym_1340 : Θ * Θ ^ 8 ≤ Θ ^ 10 := by
        have : Θ ^ 10 = Θ ^ 2 * Θ ^ 8 := by ring
        rw [this]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      calc ((aux_sym_4323 v : ℝ≥0) : ℝ) * (Θ ^ 10 + ((nnrealDef_215 m k v : ℝ≥0) : ℝ) * Θ ^ 8) ≤ 4 * (Θ ^ 10 + Θ ^ 10) :=
            mul_le_mul (h_step_19795 v) (by linarith) (by positivity) (by norm_num)
        _ ≤ Θ * Θ ^ 10 := by
            have h_step_42554 : (0 : ℝ) ≤ Θ ^ 10 := by positivity
            have := mul_le_mul_of_nonneg_right (show (8 : ℝ) ≤ Θ by linarith) h_step_42554
            linarith
        _ = Θ ^ 11 := by ring
        _ ≤ Θ ^ C := h_step_33582
        _ ≤ R / ϖ := h_step_21238
    · have h_step_54461 : dist aux_sym_2424 (aux_sym_9505 w.A.toAuxStruct53 fun o => id (X o)) ≤ aux_sym_7357.aux_decl_302 sc 6 / (8 * Θ) := hd₂
      change dist (aux_sym_4323 v • (u₁ ⊞₂ nnrealDef_215 m k v • aux_sym_2424))
        (aux_sym_4323 v • ((auxDef_66 (w := w) k v (finsetDef_400 h_step_31778 aux_sym_10933)).Y X ⊞₂ nnrealDef_215 m k v • aux_sym_9505 w.A.toAuxStruct53 fun o => id (X o)))
        ≤ aux_sym_7357.aux_decl_302 sc 6
      rw [aux_sym_10020.dist_eq_of_nnreal_lem]
      have hb := aux_sym_10020.dist_lem_19 u₁ (nnrealDef_215 m k v • aux_sym_2424) ((auxDef_66 (w := w) k v (finsetDef_400 h_step_31778 aux_sym_10933)).Y X)
        (nnrealDef_215 m k v • aux_sym_9505 w.A.toAuxStruct53 fun o => id (X o))
      rw [aux_sym_10020.dist_eq_of_nnreal_lem] at hb
      have h_step_25798 : ((nnrealDef_215 m k v : ℝ≥0) : ℝ) * dist aux_sym_2424 (aux_sym_9505 w.A.toAuxStruct53 fun o => id (X o)) ≤
          Θ * (aux_sym_7357.aux_decl_302 sc 6 / (8 * Θ)) := mul_le_mul (hρ v) h_step_54461 dist_nonneg (by linarith)
      have hsum : dist (u₁ ⊞₂ nnrealDef_215 m k v • aux_sym_2424)
          ((auxDef_66 (w := w) k v (finsetDef_400 h_step_31778 aux_sym_10933)).Y X ⊞₂ nnrealDef_215 m k v • aux_sym_9505 w.A.toAuxStruct53 fun o => id (X o)) ≤
          aux_sym_7357.aux_decl_302 sc 6 / (8 * Θ) + Θ * (aux_sym_7357.aux_decl_302 sc 6 / (8 * Θ)) := by linarith
      have e1 : aux_sym_7357.aux_decl_302 sc 6 / (8 * Θ) + Θ * (aux_sym_7357.aux_decl_302 sc 6 / (8 * Θ)) = aux_sym_7357.aux_decl_302 sc 6 * ((1 + Θ) / (8 * Θ)) := by
        field_simp
      have e2 : (1 + Θ) / (8 * Θ) ≤ 1 / 4 := by
        rw [div_le_iff₀ (by positivity)]; linarith
      calc ((aux_sym_4323 v : ℝ≥0) : ℝ) * dist (u₁ ⊞₂ nnrealDef_215 m k v • aux_sym_2424)
            ((auxDef_66 (w := w) k v (finsetDef_400 h_step_31778 aux_sym_10933)).Y X ⊞₂ nnrealDef_215 m k v • aux_sym_9505 w.A.toAuxStruct53 fun o => id (X o))
          ≤ 4 * (aux_sym_7357.aux_decl_302 sc 6 * (1 / 4)) := by
            rw [e1] at hsum
            exact mul_le_mul (h_step_19795 v) (hsum.trans (mul_le_mul_of_nonneg_left e2 h_step_6475.le)) dist_nonneg (by norm_num)
        _ = aux_sym_7357.aux_decl_302 sc 6 := by ring
  have h_step_5497 : AuxNs207.AuxNs5581 (AuxStruct302.aux_sym_8746 (w := w) (Γ := aux_sym_8954 h_step_31778 aux_sym_10933) 1) ((⌈(ϖ : ℝ) * Θ ^ 8⌉₊ : ℕ) / ϖ) (aux_sym_7357.aux_decl_302 sc 6) := by
    intro X hX
    obtain ⟨u, hu, hd⟩ := MeasureFilterNs25.dist_le_of_log_lem (w := w) h_step_23218 h_step_18855 h_step_35905 hΘ h_step_50489 h_step_26247 h_step_6475 h_step_6791 h_step_38994 X hX
    refine ⟨(1 : ℝ≥0) • u, (hu.smul 1).mono ?_, ?_⟩
    · rw [NNReal.coe_one, one_mul, le_div_iff₀ h_step_47700, mul_comm]
      exact Nat.le_ceil _
    · change dist ((1 : ℝ≥0) • u) ((1 : ℝ≥0) • aux_sym_9505 w.A.toAuxStruct53 X) ≤ aux_sym_7357.aux_decl_302 sc 6
      rw [aux_sym_10020.dist_eq_of_nnreal_lem, NNReal.coe_one, one_mul]
      exact hd
  have h_step_8977 : Real.log N ≤ sc.T ^ (1 / 1000 : ℝ) := h_step_33088.trans h_step_10300
  have h_step_30688 : (κ : ℝ) * (m + 1) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have : 2 * Θ ^ 2 ≤ Θ ^ 3 := by
      have e : Θ ^ 3 = Θ * Θ ^ 2 := by ring
      rw [e]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    exact h_step_24126.trans (this.trans (h_step_18841.trans h_step_34500))
  have h_step_26612 : ∀ v, Le (zmodFinsetDef_29 𝓔 N h_step_31778 aux_sym_10933) (auxDef_66 (w := w) m v (finsetDef_400 𝓔 N))
      (AuxNs207.nnreal_aux (nnrealDef_215 m k v) id (auxDef_66 (w := w) k v (finsetDef_400 h_step_31778 aux_sym_10933))) (aux_sym_7357.aux_decl_302 sc 7) := fun v =>
    AuxNs77.of_log_finset_lem_4 (B := (aux_sym_10933 : ℝ) * (C : ℝ) ^ k * ((κ : ℝ) * k) ^ C) h_step_50137 aux_sym_9143 hinj h_step_23218 h_step_35905 h_step_35146 h_step_8977 h_step_30688 v
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, τ = ((κ * (k + 1) * q' : ℕ) : ℝ) / aux_sym_10933 := ⟨_, rfl⟩
  have h_step_37156 : (0 : ℝ) < aux_sym_10933 := by linarith
  have h_step_31128 : 0 ≤ τ := by rw [hτ]; positivity
  have h_step_42157 : ((κ * (k + 1) * q' : ℕ) : ℝ) ≤ τ * aux_sym_10933 := by rw [hτ, div_mul_cancel₀ _ h_step_37156.ne']
  have h_step_18755 : τ ≤ (sc.T ^ 9)⁻¹ := by
    rw [hτ, div_le_iff₀ h_step_37156, inv_mul_eq_div, le_div_iff₀ (by positivity)]
    push_cast
    have aux_sym_2439 : (0 : ℝ) ≤ q' := by positivity
    have h_step_46783 : (κ : ℝ) * (k + 1) ≤ sc.T ^ 2 := by
      have : 2 * sc.T ≤ sc.T ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right (by linarith) aux_sym_4786.le
      linarith
    have h_step_51044 : sc.T ^ 2 * sc.T ^ 9 ≤ sc.T ^ c := by
      rw [← pow_add]; exact pow_le_pow_right₀ aux_sym_9572 (by omega)
    calc (κ : ℝ) * (k + 1) * q' * sc.T ^ 9 = q' * ((κ : ℝ) * (k + 1) * sc.T ^ 9) := by ring
      _ ≤ q' * (sc.T ^ 2 * sc.T ^ 9) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right h_step_46783 (by positivity)) aux_sym_2439
      _ ≤ q' * sc.T ^ c := mul_le_mul_of_nonneg_left h_step_51044 aux_sym_2439
      _ ≤ aux_sym_10933 := hq'
  have hτ1 : τ ≤ 1 := h_step_18755.trans (inv_le_one_of_one_le₀ (one_le_pow₀ aux_sym_9572))
  have h_step_38219 : 0 < ϖ := NNReal.coe_pos.mp h_step_47700
  have key := aux_sym_3753 (w := w) (sc := sc) (g := g) (κ := κ) (m := m) (k := k) (N := N) (aux_sym_10933 := aux_sym_10933) (N₁ := q')
    (𝓔 := 𝓔) (h_step_31778 := h_step_31778) (ϖ := ϖ) (R := R) (R₀ := ⌈(ϖ : ℝ) * Θ ^ 8⌉₊) (i₀ := i₀) (kl := kl) (aux_sym_2565 := aux_sym_2565)
    (δ := δ) (δ' := aux_sym_7357.aux_decl_302 sc 7) (o := aux_sym_7357.aux_decl_302 sc 6) (e := aux_sym_7357.aux_decl_302 sc 7) (S := Θ ^ C) (τ := τ)
    h_step_50137 aux_sym_9143 h_step_38219 h_step_40367 h_step_34500 hinj h_step_23218 aux_sym_8036 h_step_7544 h_step_24123 h_step_51488 h_step_49655 hδ h_step_49655 h_step_26612 aux_sym_3024 h_step_31128 hτ1 h_step_42157 h_step_5497 h_step_42453 ζ hζ hle
  refine AuxNs207.aux_lem_29511 key ?_
  have hS2 : Θ ^ C ≤ sc.T ^ 2 := by
    have h1 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
      calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
        _ = sc.T := Real.rpow_one _
    exact h_step_34500.trans (h1.trans (le_self_pow₀ aux_sym_9572 (by norm_num)))
  have h_step_29808 : aux_sym_406 τ (Θ ^ C) ≤ aux_sym_7357.aux_decl_302 sc 7 :=
    (aux_sym_10207.aux_sym_5838.AuxNs5084.aux_le_lem_3611 h_step_49552 h_step_31128 h_step_18755 (by positivity) hS2).trans
      (MeasureFilterNs25.aux_le_lem_7724 sc h_step_49552)
  have aux_sym_6142 : 0 ≤ aux_sym_406 τ (Θ ^ C) := by unfold aux_sym_406; exact Real.sqrt_nonneg _
  have hm0 : (0 : ℝ) ≤ m := by positivity
  have h_step_46992 : (0 : ℝ) ≤ Co := by positivity
  have a1 : ((m : ℝ) + 1) * aux_sym_7357.aux_decl_302 sc 6 ≤ ((m : ℝ) + 1) * aux_sym_7357.aux_decl_302 sc 7 :=
    mul_le_mul_of_nonneg_left h_step_43234 (by positivity)
  have a2 : (Co : ℝ) * (((m : ℝ) + 1) * aux_sym_7357.aux_decl_302 sc 6) ≤ Co * (((m : ℝ) + 1) * aux_sym_7357.aux_decl_302 sc 7) :=
    mul_le_mul_of_nonneg_left a1 h_step_46992
  have a3 : 100 * (m : ℝ) * aux_sym_406 τ (Θ ^ C) ≤ 100 * ((m : ℝ) + 1) * aux_sym_7357.aux_decl_302 sc 7 := by
    have := mul_le_mul (show 100 * (m : ℝ) ≤ 100 * ((m : ℝ) + 1) by linarith) h_step_29808 aux_sym_6142 (by positivity)
    linarith
  push_cast
  linarith [mul_nonneg h_step_46992 hδ, mul_nonneg h_step_46992 h_step_49655, mul_nonneg hm0 h_step_49655, mul_nonneg (mul_nonneg h_step_46992 hm0) h_step_49655]

end aux_sym_10207.AuxNs77.AuxNs909
