module
public import Proofs.Measure.MeasureZmodFilterDefs3
public import Proofs.Measure.MeasureZmodDistLe61

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.Filter.MeasureZmodNs56

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_1256.aux_sym_1069 aux_sym_10020 aux_sym_10207.AuxNs829 aux_sym_10207.Filter

theorem sum_le_lem_164 {ι : Type} [Fintype ι] (A : ι → aux_sym_1797 → Prop) :
    aux_sym_297 (fun o => ∃ i, A i o) ≤ ∑ i, aux_sym_297 (A i) := by
  unfold aux_sym_297
  have e : {o : aux_sym_1797 | ∃ i, A i o} = ⋃ i, {o | A i o} := by ext; simp
  rw [e]
  exact measureReal_iUnion_fintype_le _

theorem aux_le_lem_857 {A B : aux_sym_1797 → Prop} (h : ∀ o, A o → B o) : aux_sym_297 A ≤ aux_sym_297 B := by
  unfold aux_sym_297
  exact measureReal_mono (fun o ho => h o ho) (measure_ne_top _ _)

theorem card_le_lem_271 (N N₁ : ℕ) [NeZero N] :
    (Finset.univ.filter fun a : ZMod N => N ≤ a.val + N₁).card ≤ N₁ := by
  calc (Finset.univ.filter fun a : ZMod N => N ≤ a.val + N₁).card
      ≤ (Finset.Ico (N - N₁) N).card := by
        refine Finset.card_le_card_of_injOn (fun a => a.val) ?_ ?_
        · intro a ha
          have ha' : N ≤ a.val + N₁ := by simpa using ha
          have hl := ZMod.val_lt a
          simp only [Finset.mem_coe, Finset.mem_Ico, Finset.coe_Ico, Set.mem_Ico]
          omega
        · intro a _ b _ h
          exact ZMod.val_injective N h
    _ = N - (N - N₁) := Nat.card_Ico _ _
    _ ≤ N₁ := by omega

theorem le_of_zmod_lem_22 {N N₁ : ℕ} [NeZero N] {ξ : aux_sym_1797 → ZMod N} (hξ : AuxNs2909 ξ) :
    aux_sym_297 (fun o => N ≤ (ξ o).val + N₁) ≤ (N₁ : ℝ) / N := by
  rw [aux_eq_lem_2616 hξ (fun a : ZMod N => N ≤ a.val + N₁)]
  unfold aux_sym_10343.aux_sym_297
  rw [ZMod.card]
  have hN : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  have h' : ((Finset.univ.filter fun a : ZMod N => N ≤ a.val + N₁).card : ℝ) ≤ N₁ := by
    exact_mod_cast card_le_lem_271 N N₁
  convert div_le_div_of_nonneg_right h' hN.le using 3
  congr 1
  ext a
  simp

theorem aux_le_lem_6713 {T a : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) (ha : 1 / 1000 ≤ a) : 16 ≤ T ^ a := by
  have h0 : (16 : ℝ) ^ (1000 : ℕ) ≤ (10 : ℝ) ^ 5000 := by
    calc (16 : ℝ) ^ (1000 : ℕ) ≤ ((10 : ℝ) ^ 5) ^ (1000 : ℕ) :=
          pow_le_pow_left₀ (by norm_num) (by norm_num) 1000
      _ = (10 : ℝ) ^ 5000 := by rw [← pow_mul]
  have h1 : (16 : ℝ) ^ (1000 : ℕ) ≤ T := le_trans h0 hT
  have aux_sym_9572 : (1 : ℝ) ≤ T := le_trans (one_le_pow₀ (by norm_num)) h1
  calc (16 : ℝ) = ((16 : ℝ) ^ (1000 : ℕ)) ^ (1 / 1000 : ℝ) := by
        rw [← Real.rpow_natCast (16 : ℝ) 1000, ← Real.rpow_mul (by norm_num)]; norm_num
    _ ≤ T ^ (1 / 1000 : ℝ) := Real.rpow_le_rpow (by positivity) h1 (by norm_num)
    _ ≤ T ^ a := Real.rpow_le_rpow_of_exponent_le aux_sym_9572 ha

theorem aux_le_lem_7812 {Θ T : ℝ} {κ m r : ℕ} (hΘ : 100 ≤ Θ) (hκ : (κ : ℝ) ≤ Θ) (hm : m ≤ r)
    (hr : (r : ℝ) ≤ Θ) (aux_sym_7601 : Θ ^ 3000 ≤ T) : ((κ * (m + 1) : ℕ) : ℝ) ≤ T ^ (1 / 1000 : ℝ) := by
  have h_step_23845 : 0 ≤ Θ := by linarith
  have h_step_7507 : Θ ^ 3 ≤ T ^ (1 / 1000 : ℝ) := by
    calc Θ ^ 3 = ((Θ ^ 3) ^ (1000 : ℕ)) ^ (1 / 1000 : ℝ) := by
          rw [← Real.rpow_natCast (Θ ^ 3) 1000, ← Real.rpow_mul (by positivity)]; norm_num
      _ ≤ T ^ (1 / 1000 : ℝ) :=
          Real.rpow_le_rpow (by positivity) (by rw [← pow_mul]; exact aux_sym_7601) (by norm_num)
  have hm' : (m : ℝ) ≤ Θ := le_trans (by exact_mod_cast hm) hr
  have h_step_18868 : (0 : ℝ) ≤ κ := Nat.cast_nonneg _
  have h2 : (m : ℝ) + 1 ≤ Θ ^ 2 := by nlinarith
  have h3 : (κ : ℝ) * ((m : ℝ) + 1) ≤ Θ * Θ ^ 2 :=
    mul_le_mul hκ h2 (by positivity) h_step_23845
  have e : Θ * Θ ^ 2 = Θ ^ 3 := by ring
  push_cast
  linarith

theorem aux_le_lem_107 {T k τ S : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) (hk : k ≤ T ^ (1 / 1000 : ℝ))
    (h_step_31128 : 0 ≤ τ) (hτ : τ ≤ T ^ (-2 : ℝ)) (hS0 : 0 ≤ S) (hST : S ≤ T) :
    T ^ (-((1 / 3 : ℝ) ^ 1)) * √k + 8 * aux_sym_406 τ S ≤ T ^ (-((1 / 3 : ℝ) ^ 2)) := by
  have aux_sym_9572 : (1 : ℝ) ≤ T := le_trans (one_le_pow₀ (by norm_num)) hT
  have h_step_17156 : 16 ≤ T ^ (1 / 4 : ℝ) := aux_le_lem_6713 hT (by norm_num)
  have h2' : 2 ≤ T ^ (5 / 36 : ℝ) := le_trans (by norm_num) (aux_le_lem_6713 hT (by norm_num))
  clear hT
  have aux_sym_4786 : (0 : ℝ) < T := lt_of_lt_of_le one_pos aux_sym_9572
  have hsk : √k ≤ T ^ (1 / 2000 : ℝ) := by
    calc √k ≤ √(T ^ (1 / 1000 : ℝ)) := Real.sqrt_le_sqrt hk
      _ = T ^ (1 / 2000 : ℝ) := by rw [Real.sqrt_eq_rpow, ← Real.rpow_mul aux_sym_4786.le]; norm_num
  have ha : T ^ (-((1 / 3 : ℝ) ^ 1)) * √k ≤ T ^ (-(1 / 4 : ℝ)) := by
    calc T ^ (-((1 / 3 : ℝ) ^ 1)) * √k ≤ T ^ (-((1 / 3 : ℝ) ^ 1)) * T ^ (1 / 2000 : ℝ) :=
          mul_le_mul_of_nonneg_left hsk (by positivity)
      _ = T ^ (-((1 / 3 : ℝ) ^ 1) + 1 / 2000) := by rw [Real.rpow_add aux_sym_4786]
      _ ≤ T ^ (-(1 / 4 : ℝ)) := Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
  have h1 : τ ^ ((3 : ℝ) / 4) ≤ T ^ (-(3 : ℝ) / 2) := by
    calc τ ^ ((3 : ℝ) / 4) ≤ (T ^ (-2 : ℝ)) ^ ((3 : ℝ) / 4) := Real.rpow_le_rpow h_step_31128 hτ (by norm_num)
      _ = T ^ (-(3 : ℝ) / 2) := by rw [← Real.rpow_mul aux_sym_4786.le]; norm_num
  have h2 : τ * S ≤ T ^ (-2 : ℝ) * T := mul_le_mul hτ hST hS0 (by positivity)
  have h3 : T ^ (-2 : ℝ) * T = T ^ (-1 : ℝ) := by
    rw [← Real.rpow_add_one aux_sym_4786.ne']; norm_num
  have h4 : T ^ (-(3 : ℝ) / 2) ≤ T ^ (-1 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
  have h5 : 3 * τ ^ ((3 : ℝ) / 4) + τ * S ≤ 4 * T ^ (-1 : ℝ) := by linarith
  have aux_sym_10106 : aux_sym_406 τ S ≤ 2 * T ^ (-(1 / 2 : ℝ)) := by
    unfold aux_sym_406
    calc √(3 * τ ^ ((3 : ℝ) / 4) + τ * S) ≤ √(4 * T ^ (-1 : ℝ)) := Real.sqrt_le_sqrt h5
      _ = 2 * T ^ (-(1 / 2 : ℝ)) := by
        have aux_sym_755 : √(4 : ℝ) = 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
        rw [Real.sqrt_mul (by norm_num), aux_sym_755, Real.sqrt_eq_rpow (T ^ (-1 : ℝ)), ← Real.rpow_mul aux_sym_4786.le]
        norm_num
  have h7 : 16 * T ^ (-(1 / 2 : ℝ)) ≤ T ^ (-(1 / 4 : ℝ)) := by
    have e : T ^ (-(1 / 4 : ℝ)) = T ^ (1 / 4 : ℝ) * T ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.rpow_add aux_sym_4786]; norm_num
    rw [e]
    exact mul_le_mul_of_nonneg_right h_step_17156 (by positivity)
  have h_step_21241 : 2 * T ^ (-(1 / 4 : ℝ)) ≤ T ^ (-((1 / 3 : ℝ) ^ 2)) := by
    have e : T ^ (-((1 / 3 : ℝ) ^ 2)) = T ^ (5 / 36 : ℝ) * T ^ (-(1 / 4 : ℝ)) := by
      rw [← Real.rpow_add aux_sym_4786]; norm_num
    rw [e]
    exact mul_le_mul_of_nonneg_right h2' (by positivity)
  linarith

theorem eq_of_zmod_finset_lem_16 {κ m N N₁ : ℕ} [NeZero N] [NeZero N₁] {𝓔 : Finset (AuxStruct196 κ m → ℤ)}
    {Q : Fin (m + 1) → ℕ} (x : aux_sym_8954 𝓔 N) (d : AuxStruct196 κ m → ZMod N₁) (b : aux_sym_2880 (κ := κ) Q)
    (h : ∀ α, (x.2 α).val + N₁ < N) :
    zmodFinsetDef_12 1 b (zmodFinsetDef_5 x d) = zmodDef_292 (Q := fun α : AuxStruct196 κ m => Q α.2) (q := fun _ => N₁) (zmodFinsetDef_12 1 b x) d := by
  funext α
  have hlt := h α
  have hd : (d α).val < N₁ := ZMod.val_lt _
  have aux_sym_6589 : (((d α).val : ℕ) : ZMod N).val = (d α).val := ZMod.val_natCast_of_lt (by omega)
  have hsum : (x.2 α + (((d α).val : ℕ) : ZMod N)).val = (x.2 α).val + (d α).val := by
    rw [ZMod.val_add, aux_sym_6589, Nat.mod_eq_of_lt (by omega)]
  simp only [zmodFinsetDef_12, zmodFinsetDef_5, zmodDef_292, finsetDef_400, hsum]
  push_cast
  ring

theorem zmod_dist_le_lem_32 (hH : expNnrealDef_4) : ∃ C c : ℕ, ∀ (w : aux_sym_9833.AuxNs1686) (sc : AuxStruct286) (g : aux_sym_6503), aux_sym_6649 c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl aux_sym_2565 : ℕ),
      AuxNs6858 C c sc g ε Θ r κ m N ϖ i₀ kl aux_sym_2565 →
    ∀ 𝓔 : Finset (AuxStruct196 κ m → ℤ), Function.Injective (finsetDef_400 𝓔 N) →
    ∀ aux_sym_2776 : ℝ, (∀ x α, |(finsetDef_400 𝓔 N x α : ℝ)| ≤ aux_sym_2776) → Real.log aux_sym_2776 ≤ Θ ^ 2 →
    ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)], (∀ i, aux_sym_2776 * sc.T ^ c ≤ Q i) →
      (∀ i, Real.log (Q i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ J : ∀ α : AuxStruct196 κ m, w.AuxNs3805 sc (Q α.2) (nnrealFinsetIndicatorDef_5 g i₀ kl aux_sym_2565 α),
    ∀ (N₁ : ℕ) [NeZero N₁], (N₁ : ℝ) * sc.T ^ 10 ≤ N → (N : ℝ) ≤ 2 * N₁ * sc.T ^ 10 →
    ∀ (X₀ : aux_sym_1797 → aux_sym_8954 𝓔 N) (D : aux_sym_1797 → (AuxStruct196 κ m → ZMod N₁)) (B' : aux_sym_1797 → aux_sym_2880 (κ := κ) Q),
      AuxNs2909 (fun o => (X₀ o, D o, B' o)) →
      dist ((AuxStruct302.aux_decl_151 fun α => (J α).toAuxStruct96.toAuxStruct302).Y (fun o => zmodFinsetDef_12 1 (B' o) (zmodFinsetDef_5 (X₀ o) (D o))) ⊞₂ aux_sym_9505 w.A.toAuxStruct53 B')
        ((AuxStruct302.aux_decl_151 fun α => (J α).toAuxStruct96.toAuxStruct302).Y
            (fun o => zmodDef_292 (Q := fun α : AuxStruct196 κ m => Q α.2) (q := fun _ => N₁) (zmodFinsetDef_12 1 (B' o) (X₀ o)) (D o)) ⊞₂ aux_sym_9505 w.A.toAuxStruct53 B') ≤ aux_sym_7357.aux_decl_302 sc 2 := by
  refine ⟨1, 3000, ?_⟩
  intro w sc g hE ε Θ r κ m N _ ϖ i₀ kl aux_sym_2565 hS 𝓔 _ aux_sym_2776 _ _ Q _ _ h_step_49029 J N₁ _ hN₁ _ X₀ D B' hU
  have hT := hE.aux_sym_4140
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have aux_sym_4786 : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos aux_sym_9572
  have hc : Fintype.card (AuxStruct196 κ m) = κ * (m + 1) := by simp [AuxStruct196]
  have hcard : (Fintype.card (AuxStruct196 κ m) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    rw [hc]; exact aux_le_lem_7812 hS.aux_sym_1209 hS.fld_2473 hS.fld_1062 hS.r_le hS.fld_748
  have aux_sym_9449 : (0 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by positivity
  set S : ℝ := ∑ α : AuxStruct196 κ m, Real.log (Q α.2) with h_step_38171
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun α _ =>
    Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne (Q α.2)))
  have hST : S ≤ sc.T := by
    have h1 : S ≤ (Fintype.card (AuxStruct196 κ m) : ℝ) * (sc.T ^ (1 / 1000 : ℝ) / 2) := by
      calc S ≤ ∑ _α : AuxStruct196 κ m, sc.T ^ (1 / 1000 : ℝ) / 2 := Finset.sum_le_sum fun α _ => h_step_49029 α.2
        _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have h2 := mul_le_mul_of_nonneg_right hcard (by positivity : (0 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) / 2)
    have e : sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (1 / 1000 : ℝ) = sc.T ^ (1 / 500 : ℝ) := by
      rw [← Real.rpow_add aux_sym_4786]; norm_num
    have h_step_7192 : sc.T ^ (1 / 500 : ℝ) ≤ sc.T := by
      simpa using Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (show (1 / 500 : ℝ) ≤ 1 by norm_num)
    nlinarith
  set τ : ℝ := (Fintype.card (AuxStruct196 κ m) : ℝ) * ((N₁ : ℝ) / N) with h_step_20118
  have aux_sym_6804 : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  have h_step_43002 : (N₁ : ℝ) / N ≤ (sc.T ^ 10)⁻¹ := by
    rw [div_le_iff₀ aux_sym_6804, inv_mul_eq_div, le_div_iff₀ (pow_pos aux_sym_4786 10)]
    exact hN₁
  have h_step_31128 : 0 ≤ τ := by positivity
  have hτ2 : τ ≤ sc.T ^ (-2 : ℝ) := by
    have hle : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
      simpa using Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (show (1 / 1000 : ℝ) ≤ 1 by norm_num)
    have aux_sym_1340 : sc.T * (sc.T ^ 10)⁻¹ = (sc.T ^ 9)⁻¹ := by field_simp
    have e2 : sc.T ^ (-2 : ℝ) = (sc.T ^ 2)⁻¹ := by rw [Real.rpow_neg aux_sym_4786.le, Real.rpow_two]
    calc τ ≤ sc.T ^ (1 / 1000 : ℝ) * (sc.T ^ 10)⁻¹ := mul_le_mul hcard h_step_43002 (by positivity) aux_sym_9449
      _ ≤ sc.T * (sc.T ^ 10)⁻¹ := mul_le_mul_of_nonneg_right hle (by positivity)
      _ = (sc.T ^ 9)⁻¹ := aux_sym_1340
      _ ≤ (sc.T ^ 2)⁻¹ := inv_anti₀ (pow_pos aux_sym_4786 2) (pow_le_pow_right₀ aux_sym_9572 (by norm_num))
      _ = sc.T ^ (-2 : ℝ) := e2.symm
  have hτ1 : τ ≤ 1 := hτ2.trans (Real.rpow_le_one_of_one_le_of_nonpos aux_sym_9572 (by norm_num))
  have aux_sym_3024 := aux_sym_7357.card_of_log_nnreal_lem_13 hT hcard (Q := fun α : AuxStruct196 κ m => Q α.2)
    (fun α => by linarith [h_step_49029 α.2]) J (S := S) le_rfl
  have hξ : ∀ α : AuxStruct196 κ m, AuxNs2909 (fun o => (X₀ o).2 α) := by
    intro α
    have h1 := AuxNs207.aux_lem_24513 AuxNs207.aux_lem_22755 _ hU
    have h2 := AuxNs207.aux_lem_24513 AuxNs207.aux_lem_22134 _ h1
    have h3 := AuxNs207.aux_lem_24513
      (AuxNs207.aux_lem_18682 (Equiv.piSplitAt α fun _ : AuxStruct196 κ m => ZMod N)) _ h2
    exact AuxNs207.aux_lem_24513 AuxNs207.aux_lem_22755 _ h3
  have h_step_3390 : Function.Injective fun p : aux_sym_8954 𝓔 N × (AuxStruct196 κ m → ZMod N₁) × aux_sym_2880 (κ := κ) Q =>
      (p.1, p.2.1, zmodFinsetDef_12 1 p.2.2 (zmodFinsetDef_5 p.1 p.2.1)) := by
    rintro ⟨x, d, b⟩ ⟨x', d', b'⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, h3⟩ := h
    have hb : b = b' := by
      funext α
      simpa [zmodFinsetDef_12] using congrFun h3 α
    rw [hb]
  have h_step_36169 : Function.Injective fun p : aux_sym_8954 𝓔 N × (AuxStruct196 κ m → ZMod N₁) × aux_sym_2880 (κ := κ) Q =>
      (p.1, p.2.1, zmodDef_292 (Q := fun α : AuxStruct196 κ m => Q α.2) (q := fun _ => N₁) (zmodFinsetDef_12 1 p.2.2 p.1) p.2.1) := by
    rintro ⟨x, d, b⟩ ⟨x', d', b'⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, h3⟩ := h
    have hb : b = b' := by
      funext α
      simpa [zmodDef_292, zmodFinsetDef_12] using congrFun h3 α
    rw [hb]
  have aux_sym_8118 : AuxNs2909 (fun o => zmodFinsetDef_12 1 (B' o) (zmodFinsetDef_5 (X₀ o) (D o))) := by
    have h1 := AuxNs207.aux_lem_24513
      (aux_lem_11283 (Finite.injective_iff_bijective.mp h_step_3390)) _ hU
    have h2 := AuxNs207.aux_lem_24513 AuxNs207.aux_lem_22134 _ h1
    exact AuxNs207.aux_lem_24513 AuxNs207.aux_lem_22134 _ h2
  have aux_sym_3777 : AuxNs2909 (fun o =>
      zmodDef_292 (Q := fun α : AuxStruct196 κ m => Q α.2) (q := fun _ => N₁) (zmodFinsetDef_12 1 (B' o) (X₀ o)) (D o)) := by
    have h1 := AuxNs207.aux_lem_24513
      (aux_lem_11283 (Finite.injective_iff_bijective.mp h_step_36169)) _ hU
    have h2 := AuxNs207.aux_lem_24513 AuxNs207.aux_lem_22134 _ h1
    exact AuxNs207.aux_lem_24513 AuxNs207.aux_lem_22134 _ h2
  have himp : ∀ o, zmodFinsetDef_12 1 (B' o) (zmodFinsetDef_5 (X₀ o) (D o)) ≠
      zmodDef_292 (Q := fun α : AuxStruct196 κ m => Q α.2) (q := fun _ => N₁) (zmodFinsetDef_12 1 (B' o) (X₀ o)) (D o) →
      ∃ α : AuxStruct196 κ m, N ≤ ((X₀ o).2 α).val + N₁ := by
    intro o ho
    by_contra hc
    push_neg at hc
    exact ho (eq_of_zmod_finset_lem_16 (X₀ o) (D o) (B' o) hc)
  have hpr : aux_sym_297 (fun o => zmodFinsetDef_12 1 (B' o) (zmodFinsetDef_5 (X₀ o) (D o)) ≠
      zmodDef_292 (Q := fun α : AuxStruct196 κ m => Q α.2) (q := fun _ => N₁) (zmodFinsetDef_12 1 (B' o) (X₀ o)) (D o)) ≤ τ := by
    calc _ ≤ aux_sym_297 (fun o => ∃ α : AuxStruct196 κ m, N ≤ ((X₀ o).2 α).val + N₁) := aux_le_lem_857 himp
      _ ≤ ∑ α : AuxStruct196 κ m, aux_sym_297 (fun o => N ≤ ((X₀ o).2 α).val + N₁) := sum_le_lem_164 _
      _ ≤ ∑ _α : AuxStruct196 κ m, (N₁ : ℝ) / N := Finset.sum_le_sum fun α _ => le_of_zmod_lem_22 (hξ α)
      _ = τ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hd := aux_sym_3024 _ _ aux_sym_8118 aux_sym_3777 τ h_step_31128 hτ1 hpr
  refine (dist_lem_19 _ _ _ _).trans ?_
  rw [dist_self, add_zero]
  exact hd.trans (aux_le_lem_107 hT.1 hcard h_step_31128 hτ2 hS0 hST)

end aux_sym_10207.Filter.MeasureZmodNs56
