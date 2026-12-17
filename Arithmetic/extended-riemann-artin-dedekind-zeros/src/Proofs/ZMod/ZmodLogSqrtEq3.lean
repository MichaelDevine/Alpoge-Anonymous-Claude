module

public import Proofs.Topology.ZmodFilterExp2
public import Proofs.Galois.GaloisNumberFieldLogDefs
public import Proofs.General.LogNnrealDefs3
public import Proofs.Galois.GaloisNumberField5
public import Proofs.Measure.MeasureExpLog2
public import Proofs.General.ExpLogNnrealDefs3
public import Proofs.Measure.MeasureZmodLog9
public import Proofs.Measure.MeasureZmodLog5
public import Proofs.Measure.MeasureLogNnreal11
public import Proofs.Measure.MeasureZmodDistEq
public import Proofs.Measure.MeasureDistSqrt2
public import Proofs.Measure.MeasureDistNnreal6
public import Proofs.Measure.MeasureDistNnrealLe5
public import Proofs.Finset.LogNnrealFinsetLe7
public import Proofs.Finset.ExpLogNnrealLe12
public import Proofs.Metric.ZmodDistLog5
public import Proofs.ZMod.ZmodNnrealFinset4

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs259.aux_sym_6797

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_5838 aux_sym_10207.AuxNs5455

open Classical

private theorem aux_eq_lem_10179 {w : AuxNs1686} {Γ : Type} [Fintype Γ] {ξ ζ : AuxStruct302 w Γ} (h : ξ.Y = ζ.Y) : ξ = ζ := by
  cases ξ
  cases ζ
  simp only at h
  subst h
  rfl

private theorem zmod_bijective_lem_12 {σ : Type} {Q q : σ → ℕ} (d : ∀ α, ZMod (q α)) :
    Function.Bijective fun a : (∀ α, ZMod (Q α)) => zmodDef_292 a d := by
  refine ⟨fun a a' h => ?_, fun b => ⟨fun α => b α - ((d α).val : ZMod (Q α)), ?_⟩⟩
  · funext α
    have := congrFun h α
    simp only [zmodDef_292] at this
    exact add_right_cancel this
  · funext α
    simp only [zmodDef_292, sub_add_cancel]

private abbrev aux_sym_9388 {σ : Type} {q₁ q₁' q₃ : ℕ} (d : (Box fun _ : σ => q₁) × (Box fun _ : σ => q₁'))
    (c : Box fun _ : σ => q₃) : (Box fun _ : σ => q₁) × (Box fun _ : σ => q₁') :=
  (d.1, zmodDef_292 d.2 c)

private theorem aux_bijective_lem_57 {σ : Type} {q₁ q₁' q₃ : ℕ} (c : Box fun _ : σ => q₃) :
    Function.Bijective fun d : (Box fun _ : σ => q₁) × (Box fun _ : σ => q₁') => aux_sym_9388 d c := by
  have hb := zmod_bijective_lem_12 (Q := fun _ : σ => q₁') c
  refine ⟨fun d d' h => ?_, fun e => ?_⟩
  · simp only [aux_sym_9388, Prod.mk.injEq] at h
    exact Prod.ext h.1 (hb.1 h.2)
  · obtain ⟨u, hu⟩ := hb.2 e.2
    exact ⟨(e.1, u), Prod.ext rfl hu⟩

private theorem aux_bijective_lem_7 {σ : Type} {q q₂ q₃ : ℕ} (c : Box fun _ : σ => q₃) :
    Function.Bijective fun p : (Box fun _ : σ => q) × (Box fun _ : σ => q₂) => auxDef_7392 p c := by
  have hb := zmod_bijective_lem_12 (Q := fun _ : σ => q₂) c
  refine ⟨fun d d' h => ?_, fun e => ?_⟩
  · simp only [auxDef_7392, Prod.mk.injEq] at h
    exact Prod.ext h.1 (hb.1 h.2)
  · obtain ⟨u, hu⟩ := hb.2 e.2
    exact ⟨(e.1, u), Prod.ext rfl hu⟩

private theorem aux_le_lem_7232 {T τ S : ℝ} (hT : 2 ≤ T) (h_step_31128 : 0 ≤ τ) (hτ : τ ≤ (T ^ 9)⁻¹) (hS : S ≤ T)
    (hS0 : 0 ≤ S) : aux_sym_9833.aux_sym_406 τ S ≤ (T ^ 2)⁻¹ := by
  have aux_sym_4786 : 0 < T := by linarith
  have aux_sym_9572 : 1 ≤ T := by linarith
  unfold aux_sym_9833.aux_sym_406
  have aux_sym_4030 : τ ^ ((3 : ℝ) / 4) ≤ (T ^ 6)⁻¹ := by
    have h1 : τ ^ ((3 : ℝ) / 4) ≤ ((T ^ 9)⁻¹) ^ ((3 : ℝ) / 4) := Real.rpow_le_rpow h_step_31128 hτ (by norm_num)
    have h2 : ((T ^ 9)⁻¹) ^ ((3 : ℝ) / 4) = (T ^ ((27 : ℝ) / 4))⁻¹ := by
      rw [Real.inv_rpow (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul aux_sym_4786.le]
      norm_num
    have aux_sym_8197 : T ^ (6 : ℝ) = T ^ (6 : ℕ) := by exact_mod_cast Real.rpow_natCast T 6
    have h3 : (T ^ ((27 : ℝ) / 4))⁻¹ ≤ (T ^ 6)⁻¹ := by
      apply inv_anti₀ (by positivity)
      rw [← aux_sym_8197]
      exact Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
    linarith
  have h_step_24743 : τ * S ≤ (T ^ 8)⁻¹ := by
    calc τ * S ≤ (T ^ 9)⁻¹ * T := mul_le_mul hτ hS hS0 (by positivity)
      _ = (T ^ 8)⁻¹ := by field_simp
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  set u : ℝ := (T ^ 2)⁻¹ with hu
  have hu0 : 0 < u := by positivity
  have h_step_14865 : u ≤ 1 / 4 := by
    rw [hu, inv_le_comm₀ (by positivity) (by norm_num)]
    nlinarith
  have aux_sym_8197 : (T ^ 6)⁻¹ = u ^ 3 := by rw [hu, inv_pow, ← pow_mul]
  have aux_sym_8291 : (T ^ 8)⁻¹ = u ^ 4 := by rw [hu, inv_pow, ← pow_mul]
  rw [aux_sym_8197] at aux_sym_4030
  rw [aux_sym_8291] at h_step_24743
  nlinarith [pow_pos hu0 2, pow_pos hu0 3, pow_pos hu0 4]

private theorem aux_le_lem_696 {sc : AuxStruct286} (hT : aux_sym_7357.auxDef_12108 sc) {h_step_45206 τ : ℝ}
    (hΛ : h_step_45206 ≤ sc.T ^ (1 / 100 : ℝ)) (h_step_31128 : 0 ≤ τ) (hτ : τ ≤ (sc.T ^ 9)⁻¹) {s : ℝ} (hs : 1 ≤ s) :
    2 * (h_step_45206 * aux_sym_9833.aux_sym_406 ((sc.T ^ 9)⁻¹) (sc.T ^ (1 / 1000 : ℝ)) + aux_sym_7357.aux_decl_302 sc 3) +
        (h_step_45206 + 20) * aux_sym_9833.aux_sym_406 τ (sc.T ^ (1 / 1000 : ℝ)) + (4 * aux_sym_7357.aux_decl_302 sc 4 + aux_sym_7357.aux_decl_302 sc 1) * s ≤
      aux_sym_7357.aux_decl_302 sc 9 * s := by
  have h_step_40367 : (100 : ℝ) ≤ sc.T := le_trans (le_trans (by norm_num : (100 : ℝ) ≤ 10 ^ 3)
    (pow_le_pow_right₀ (by norm_num) (by norm_num))) hT.1
  have h_step_36011 : (11 : ℝ) ≤ sc.T ^ (1 / 100 : ℝ) := by
    have h1 := Real.rpow_le_rpow (by positivity) hT.1 (by norm_num : (0 : ℝ) ≤ 1 / 100)
    have h2 : ((10 : ℝ) ^ (5000 : ℕ)) ^ (1 / 100 : ℝ) = (10 : ℝ) ^ (50 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast]
      norm_num
    rw [h2] at h1
    exact le_trans (by norm_num) h1
  have aux_sym_4786 : (0 : ℝ) < sc.T := by linarith
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith
  have h_step_22516 : ∀ {x : ℝ}, x ≤ 1 → sc.T ^ x ≤ sc.T := fun hx => by
    simpa using Real.rpow_le_rpow_of_exponent_le aux_sym_9572 hx
  have hS : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := h_step_22516 (by norm_num)
  have hS0 : (0 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by positivity
  have h_step_4333 := aux_le_lem_7232 (by linarith) (by positivity) le_rfl hS hS0
  have h_step_36527 := aux_le_lem_7232 (by linarith) h_step_31128 hτ hS hS0
  have h_step_34305 : h_step_45206 ≤ sc.T := le_trans hΛ (h_step_22516 (by norm_num))
  have h_step_25475 : (0 : ℝ) ≤ aux_sym_9833.aux_sym_406 ((sc.T ^ 9)⁻¹) (sc.T ^ (1 / 1000 : ℝ)) := Real.sqrt_nonneg _
  have h_step_12013 : (0 : ℝ) ≤ aux_sym_9833.aux_sym_406 τ (sc.T ^ (1 / 1000 : ℝ)) := Real.sqrt_nonneg _
  have h_step_4950 : sc.T * (sc.T ^ 2)⁻¹ = sc.T⁻¹ := by field_simp
  have hA : h_step_45206 * aux_sym_9833.aux_sym_406 ((sc.T ^ 9)⁻¹) (sc.T ^ (1 / 1000 : ℝ)) ≤ sc.T⁻¹ := by
    rw [← h_step_4950]; exact mul_le_mul h_step_34305 h_step_4333 h_step_25475 aux_sym_4786.le
  have hB : (h_step_45206 + 20) * aux_sym_9833.aux_sym_406 τ (sc.T ^ (1 / 1000 : ℝ)) ≤ 2 * sc.T⁻¹ := by
    rw [← h_step_4950, ← mul_assoc]; exact mul_le_mul (by linarith) h_step_36527 h_step_12013 (by linarith)
  have h_step_1806 : ∀ k : ℕ, aux_sym_7357.aux_decl_302 sc k = sc.T ^ (-((1 / 3 : ℝ) ^ k)) := fun _ => rfl
  have h_step_51153 : ∀ k : ℕ, k ≤ 4 → aux_sym_7357.aux_decl_302 sc k ≤ aux_sym_7357.aux_decl_302 sc 4 := fun k hk => by
    rw [h_step_1806, h_step_1806]
    apply Real.rpow_le_rpow_of_exponent_le aux_sym_9572
    apply neg_le_neg
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
  have h_step_39840 : sc.T⁻¹ ≤ aux_sym_7357.aux_decl_302 sc 4 := by
    rw [h_step_1806, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
  have h_step_11541 : 11 * aux_sym_7357.aux_decl_302 sc 4 ≤ aux_sym_7357.aux_decl_302 sc 9 := by
    have hp : (11 : ℝ) ≤ sc.T ^ ((1 / 3 : ℝ) ^ 4 - (1 / 3 : ℝ) ^ 9) :=
      le_trans h_step_36011 (Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num))
    rw [h_step_1806, h_step_1806]
    calc 11 * sc.T ^ (-((1 / 3 : ℝ) ^ 4)) ≤
          sc.T ^ ((1 / 3 : ℝ) ^ 4 - (1 / 3 : ℝ) ^ 9) * sc.T ^ (-((1 / 3 : ℝ) ^ 4)) :=
          mul_le_mul_of_nonneg_right hp (by positivity)
      _ = sc.T ^ (-((1 / 3 : ℝ) ^ 9)) := by rw [← Real.rpow_add aux_sym_4786]; ring_nf
  have he1 := h_step_51153 1 (by norm_num)
  have h_step_9279 := h_step_51153 3 (by norm_num)
  have he0 : (0 : ℝ) ≤ aux_sym_7357.aux_decl_302 sc 1 := by rw [h_step_1806]; positivity
  have h_step_26553 : (0 : ℝ) ≤ aux_sym_7357.aux_decl_302 sc 3 := by rw [h_step_1806]; positivity
  have h_step_10087 : (0 : ℝ) ≤ sc.T⁻¹ := by positivity
  have hs0 : (0 : ℝ) ≤ s := by linarith
  nlinarith [mul_le_mul_of_nonneg_left hs (add_nonneg (add_nonneg h_step_10087 h_step_26553) h_step_10087)]

private theorem aux_le_lem_7859 {ce c : ℕ} (hce : 20 ≤ ce) (hc : 3000 ≤ c) {Θ B x : ℝ} {sc : AuxStruct286} {h η : ℝ}
    {M : ℕ} (hS : AuxNs4777.LogStruct9 ce c B x sc h) (hst : LogStruct c Θ sc h η M) :
    aux_sym_7357.auxDef_12108 sc ∧ Θ ≤ sc.T ^ (1 / 1000 : ℝ) ∧ Θ * (sc.T ^ 10)⁻¹ ≤ (sc.T ^ 9)⁻¹ ∧ 1 ≤ sc.T := by
  have h_step_16016 : (100 : ℝ) ≤ Θ := hst.ge
  have h_step_36657 : (1 : ℝ) ≤ Θ := le_trans (by norm_num) h_step_16016
  have aux_sym_5406 : Θ ^ 3000 ≤ sc.T := le_trans (pow_le_pow_right₀ h_step_36657 hc) hst.pow_le
  have aux_sym_7601 : Θ ≤ sc.T := le_trans (le_self_pow₀ h_step_36657 (by norm_num)) aux_sym_5406
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := le_trans h_step_36657 aux_sym_7601
  have aux_sym_4786 : (0 : ℝ) < sc.T := by linarith
  have h_step_2030 : Θ ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h0 : (0 : ℝ) ≤ Θ := by linarith
    rw [show (1 / 1000 : ℝ) = (1000 : ℝ)⁻¹ by norm_num, Real.le_rpow_inv_iff_of_pos h0 aux_sym_4786.le (by norm_num),
      show (1000 : ℝ) = ((1000 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact le_trans (pow_le_pow_right₀ h_step_36657 (by norm_num)) aux_sym_5406
  refine ⟨⟨?_, le_trans hst.aux_sym_4386 h_step_2030, ?_⟩, h_step_2030, ?_, aux_sym_9572⟩
  · calc (10 : ℝ) ^ 5000 ≤ (10 : ℝ) ^ 6000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
      _ = (100 : ℝ) ^ 3000 := by rw [show (100 : ℝ) = 10 ^ 2 by norm_num, ← pow_mul]
      _ ≤ Θ ^ 3000 := pow_le_pow_left₀ (by norm_num) h_step_16016 _
      _ ≤ sc.T := aux_sym_5406
  · rw [hS.aux_sym_3761, Real.rpow_neg aux_sym_4786.le, show (20 : ℝ) = ((20 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ aux_sym_9572 hce)
  · calc Θ * (sc.T ^ 10)⁻¹ ≤ sc.T * (sc.T ^ 10)⁻¹ := mul_le_mul_of_nonneg_right aux_sym_7601 (by positivity)
      _ = (sc.T ^ 9)⁻¹ := by field_simp

theorem log_sqrt_le_lem_40 (hH : expNnrealDef_4) : ∃ (h_step_15061 : ℕ) (C : ℝ), ∀ ce : ℕ, h_step_15061 ≤ ce → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (Θ B x : ℝ) (w : AuxNs1686) (sc : AuxStruct286) (h η : ℝ) (σ : Type) [Fintype σ] [DecidableEq σ]
      (q q₁ q₁' q₂ q₃ : ℕ) [NeZero q] [NeZero q₁] [NeZero q₁'] [NeZero q₂] [NeZero q₃] (a b : σ → aux_sym_2427)
      (m r : ℕ) (k₀ : ℤ) (D R o ν e U δ δ₁ aux_sym_10453 h_step_45206 em : ℝ),
    AuxNs327 ce c Θ B x sc h η σ q q₁ q₁' q₂ q₃ a b m r k₀ D R o e U δ δ₁ aux_sym_10453 h_step_45206 em →
    ∀ Y : SqrtNnrealCardStruct w sc h η σ q q₁ a b (1 / 2) (1 / 2) D R o ν e (3 * sc.n * Real.log sc.Y) U δ δ₁ aux_sym_10453 h_step_45206 em,
    ∀ ζ : ∀ α, ZmodDistLogStruct2 w sc q₃ ((b α).aux_sym_3831 h η), (∀ α, aux_sym_7357.ZmodNnrealStruct (ζ α)) →
      Le auxDef_7392 (aux_sym_7357.zmod_nnreal_aux (1 / 2) (fun _ : σ => q₂) Y.y) (AuxStruct302.smul (1 / 2) (AuxStruct302.aux_decl_151 fun α => (ζ α).toAuxStruct302))
        ((C * δ₁ + C * em + aux_sym_7357.aux_decl_302 sc 9) * Real.sqrt (Fintype.card σ)) := by
  obtain ⟨h_step_29579, aux_sym_5952⟩ := ExpLogNs3.aux_le_lem_535 hH
  obtain ⟨h_step_25233, hM⟩ := log_le_lem_717 hH
  refine ⟨max (max h_step_29579 h_step_25233) 20, 3, fun ce hce => ?_⟩
  obtain ⟨aux_sym_2291, h_step_15598⟩ := aux_sym_5952 ce (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hce)
  obtain ⟨aux_sym_3979, hcM⟩ := hM ce (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hce)
  refine ⟨max (max aux_sym_2291 aux_sym_3979) 3000, fun c hc => ?_⟩
  intro Θ B x w sc h η σ _ _ q q₁ q₁' q₂ q₃ _ _ _ _ _ a b m r k₀ D R o ν e U δ δ₁ aux_sym_10453 h_step_45206 em H Y ζ hζ
  obtain ⟨hT, aux_sym_7601, h_step_16562, aux_sym_9572⟩ :=
    aux_le_lem_7859 (le_trans (le_max_right _ _) hce) (le_trans (le_max_right _ _) hc) H.aux_sym_4392 H.step
  have hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := le_trans H.step.names aux_sym_7601
  have h_step_53901 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ aux_sym_9572
  have hle : ∀ {u v : ℕ}, (u : ℝ) * sc.T ^ 10 ≤ v → (u : ℝ) ≤ v := fun h' =>
    le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) h_step_53901) h'
  have h_step_31138 : (q₃ : ℝ) ≤ q₁' := hle H.fld_41
  have h_step_20977 : (q₁' : ℝ) ≤ q₁ := hle H.fld_234
  have h_step_10218 : (q₁ : ℝ) ≤ q := hle H.fld_1934
  have aux_sym_5417 : ∀ (u : ℕ) [NeZero u], (u : ℝ) ≤ q → Real.log u ≤ sc.T ^ (1 / 1000 : ℝ) := fun u _ hu => by
    have hu0 : (0 : ℝ) < u := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne u))
    exact le_trans (Real.log_le_log hu0 hu) (le_trans H.log_fld_15 aux_sym_7601)
  have aux_sym_733 := h_step_15598 c (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hc) Θ B x w sc h η σ q q₁ q₁' q₂ q₃
    a b m r k₀ D R o e U δ δ₁ aux_sym_10453 h_step_45206 em H
  have J₁ : ∀ α, w.AuxNs3805 sc q₁ ((b α).aux_sym_3831 h η) := fun α =>
    (aux_sym_733 α q₁ (le_trans h_step_31138 h_step_20977) h_step_10218).some
  have J₁' : ∀ α, w.AuxNs3805 sc q₁' ((b α).aux_sym_3831 h η) := fun α =>
    (aux_sym_733 α q₁' h_step_31138 (le_trans h_step_20977 h_step_10218)).some
  have J₀ : ∀ α, w.AuxNs3805 sc q ((b α).aux_sym_3831 h η) := fun α =>
    (aux_sym_733 α q (le_trans h_step_31138 (le_trans h_step_20977 h_step_10218)) le_rfl).some
  choose ζ₁ h_step_53963 hζ₁ using fun α => aux_sym_7357.eq_of_log_nnreal_lem_2 hT (aux_sym_5417 q₁ h_step_10218) (J₁ α)
  choose h_step_44507 h_step_51712 h_step_3580 using fun α => aux_sym_7357.eq_of_log_nnreal_lem_2 hT (aux_sym_5417 q₁' (le_trans h_step_20977 h_step_10218)) (J₁' α)
  have h1 := aux_sym_7357.of_zmod_nnreal_lem_57 (q := fun _ : σ => q) (q' := fun _ : σ => q₂) (q₁ := fun _ : σ => q₁)
    (q₁' := fun _ : σ => q₁') (1 / 2) Y.y _ (Y.upper ζ₁ hζ₁) Y.mod hT hσ (fun _ => H.fld_1934)
    (fun _ => H.fld_330) (fun _ => H.fld_234)
  have hq4 : (q₁' : ℝ) * sc.T ^ 4 ≤ q₁ := le_trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ aux_sym_9572 (by norm_num)) (Nat.cast_nonneg _)) H.fld_234
  have h2 := AuxNs207.aux_lem_32163 h1 (ZmodDistNs6.card_of_log_nnreal_lem_8 (q := fun _ : σ => q₁)
    (q' := fun _ : σ => q₁') (Q := fun _ : σ => q) hT hσ ζ₁ h_step_44507 hζ₁ h_step_3580 (fun _ => hq4) (fun _ => H.fld_1934)
    (fun _ => aux_sym_5417 q le_rfl) J₀ J₁ J₁')
  have hfc : ∀ α, Le (aux_sym_7357.zmodDef_178 q₁' q₃) (h_step_44507 α).toAuxStruct302 (ζ α).toAuxStruct302 (aux_sym_7357.aux_decl_302 sc 1) := fun α => by
    rw [h_step_51712 α]
    exact aux_sym_7357.of_log_lem_28 (fun _ _ => le_rfl) (J₁' α) (J₁' α) H.fld_234 (aux_sym_5417 q₁ h_step_10218) (J₁ α) (hζ α)
      H.fld_41 (aux_sym_5417 q₁' (le_trans h_step_20977 h_step_10218)) hT
  have hpi : Le zmodDef_292 (AuxStruct302.aux_decl_151 fun α => (h_step_44507 α).toAuxStruct302) (AuxStruct302.aux_decl_151 fun α => (ζ α).toAuxStruct302)
      (Real.sqrt (∑ _α : σ, aux_sym_7357.aux_decl_302 sc 1 ^ 2)) := AuxNs207.sqrt_sum_lem_2 hfc
  have aux_sym_7610 := MeasureDistNs.aux_lem_13668 (AuxNs207.aux_lem_6993 hpi (1 / 2))
    (aux_lem_22134 (Φ := Box fun _ : σ => q₁)) (act' := aux_sym_9388) aux_bijective_lem_57 (fun _ _ => rfl)
  have hpz := MeasureDistNs.of_nnreal_lem_32 (w := w) (act := (aux_sym_9388 : _ → (Box fun _ : σ => q₃) → _)) aux_bijective_lem_57
    (1 / 2) (Prod.fst : (Box fun _ : σ => q₁) × (Box fun _ : σ => q₁') → _) (fun _ _ => rfl)
  have aux_sym_1264 := AuxNs207.aux_lem_398 hpz aux_sym_7610
  have aux_sym_903 : AuxStruct302.box (AuxStruct302.aux_sym_8746 (1 / 2)) (AuxStruct302.smul (1 / 2) (AuxStruct302.aux_decl_151 fun α => (h_step_44507 α).toAuxStruct302)) =
      AuxNs207.add (nnreal_aux (1 / 2) Prod.fst (aux_sym_256 : AuxStruct302 w ((Box fun _ : σ => q₁) × (Box fun _ : σ => q₁'))))
        (aux_sym_254 Prod.snd aux_lem_22134 (AuxStruct302.smul (1 / 2) (AuxStruct302.aux_decl_151 fun α => (h_step_44507 α).toAuxStruct302))) := by
    apply aux_eq_lem_10179
    funext Z
    simp [AuxStruct302.box, AuxStruct302.auxDef_1428, AuxNs207.add, AuxStruct302.auxDef_12680, nnreal_aux, aux_sym_256, aux_sym_254, AuxStruct302.aux_sym_254, AuxStruct302.aux_sym_8746, AuxStruct302.smul]
  have aux_sym_6647 : AuxNs207.add (aux_sym_256 : AuxStruct302 w (Box fun _ : σ => q₃)) (AuxStruct302.smul (1 / 2) (AuxStruct302.aux_decl_151 fun α => (ζ α).toAuxStruct302)) =
      AuxStruct302.smul (1 / 2) (AuxStruct302.aux_decl_151 fun α => (ζ α).toAuxStruct302) := by
    apply aux_eq_lem_10179
    funext X
    simp [AuxNs207.add, AuxStruct302.auxDef_12680, aux_sym_256]
  rw [aux_sym_6647, ← aux_sym_903] at aux_sym_1264
  have hMod := hcM c (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hc) Θ B x w sc h η σ q q₁ q₁' q₂ q₃
    a b m r k₀ D R o ν e U δ δ₁ aux_sym_10453 h_step_45206 em H Y
  have h_step_52796 : (0 : ℝ) < q₁' := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q₁'))
  have h_step_45626 : (0 : ℝ) < sc.T ^ 10 := by positivity
  have h_step_31128 : (0 : ℝ) ≤ (Fintype.card σ : ℝ) * q₃ / q₁' := by positivity
  have h_step_7461 : (Fintype.card σ : ℝ) * q₃ / q₁' ≤ (sc.T ^ 9)⁻¹ := by
    have h3 : (q₃ : ℝ) / q₁' ≤ (sc.T ^ 10)⁻¹ := by
      rw [div_le_iff₀ h_step_52796]
      calc (q₃ : ℝ) = q₃ * sc.T ^ 10 * (sc.T ^ 10)⁻¹ := by field_simp
        _ ≤ q₁' * (sc.T ^ 10)⁻¹ := mul_le_mul_of_nonneg_right H.fld_41 (inv_nonneg.mpr h_step_45626.le)
        _ = (sc.T ^ 10)⁻¹ * q₁' := mul_comm _ _
    calc (Fintype.card σ : ℝ) * q₃ / q₁' = (Fintype.card σ : ℝ) * ((q₃ : ℝ) / q₁') := mul_div_assoc _ _ _
      _ ≤ Θ * (sc.T ^ 10)⁻¹ :=
          mul_le_mul H.step.names h3 (by positivity) (le_trans (by norm_num) H.step.ge)
      _ ≤ _ := h_step_16562
  have hτ1 : (Fintype.card σ : ℝ) * q₃ / q₁' ≤ 1 := le_trans h_step_7461 (inv_le_one_of_one_le₀ (one_le_pow₀ aux_sym_9572))
  have hW := ZmodNnrealNs2.finset_card_le_lem_15 (σ := σ) q q₂ q₁ q₁' q₃ (by exact_mod_cast h_step_31138)
  have h3 := AuxNs207.aux_lem_18612 (act := aux_sym_7357.zmodDef_226) (aux_sym_9388 := aux_sym_9388) (h_step_36454 := auxDef_7392) h2 aux_sym_1264 aux_bijective_lem_7 h_step_31128 hτ1
    (by convert hW) hMod
  refine AuxNs207.aux_lem_29511 h3 ?_
  have hs1 : (1 : ℝ) ≤ Real.sqrt (Fintype.card σ) := by
    have : (1 : ℝ) ≤ Fintype.card σ := by
      have := Fintype.card_pos_iff.mpr H.nonempty
      exact_mod_cast this
    exact Real.one_le_sqrt.mpr this
  have h_step_45179 : (0 : ℝ) ≤ aux_sym_7357.aux_decl_302 sc 1 := Real.rpow_nonneg (by linarith) _
  have hsq : Real.sqrt (∑ _α : σ, aux_sym_7357.aux_decl_302 sc 1 ^ 2) = aux_sym_7357.aux_decl_302 sc 1 * Real.sqrt (Fintype.card σ) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq h_step_45179,
      mul_comm]
  have htail := aux_le_lem_696 hT H.fld_795 h_step_31128 h_step_7461 hs1
  rw [hsq]
  rw [H.fld_402]
  have hem := mul_le_mul_of_nonneg_left hs1 H.fld_2485
  have hd := mul_nonneg H.fld_2953 (le_trans zero_le_one hs1)
  norm_num
  nlinarith [htail, hem, hd]

end aux_sym_10207.AuxNs259.aux_sym_6797
