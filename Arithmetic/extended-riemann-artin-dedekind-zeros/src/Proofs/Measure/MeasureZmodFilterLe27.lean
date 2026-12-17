module
public import Proofs.Measure.MeasureZmodFilterDefs3
public import Proofs.Measure.MeasureLogNnreal11
public import Proofs.Measure.MeasureDistSqrt2
public import Proofs.Measure.MeasureDistNnreal6
public import Proofs.Measure.MeasureDistNnrealLe5
public import Proofs.Measure.MeasureZmodDistLe
public import Proofs.Measure.MeasureZmodDistLe61
public import Proofs.Measure.MeasureZmodFilterLe4

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.Filter.AuxNs685

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs829 aux_sym_10207.Filter aux_sym_10207.Pair

theorem zmod_log_le_lem_13 (hH : expNnrealDef_4) : ∃ C c : ℕ, ∀ (w : aux_sym_9833.AuxNs1686) (sc : AuxStruct286) (g : aux_sym_6503), aux_sym_6649 c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl aux_sym_2565 : ℕ),
      AuxNs6858 C c sc g ε Θ r κ m N ϖ i₀ kl aux_sym_2565 →
    ∀ 𝓔 : Finset (AuxStruct196 κ m → ℤ), Function.Injective (finsetDef_400 𝓔 N) →
    ∀ aux_sym_2776 : ℝ, (∀ x α, |(finsetDef_400 𝓔 N x α : ℝ)| ≤ aux_sym_2776) → Real.log aux_sym_2776 ≤ Θ ^ 2 →
    ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)], (∀ i, aux_sym_2776 * sc.T ^ c ≤ Q i) →
      (∀ i, Real.log (Q i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ J : ∀ α : AuxStruct196 κ m, w.AuxNs3805 sc (Q α.2) (nnrealFinsetIndicatorDef_5 g i₀ kl aux_sym_2565 α),
    ∀ (N₁ : ℕ) [NeZero N₁], (N₁ : ℝ) * sc.T ^ 10 ≤ N → ((C : ℝ) / ε) ^ r * sc.T ^ c ≤ N₁ →
    (∀ (α : AuxStruct196 κ m) (Q₂ : ℕ) [NeZero Q₂], sc.T ^ (1 / 2000 : ℝ) ≤ Real.log Q₂ →
      Real.log Q₂ ≤ sc.T ^ (1 / 1000 : ℝ) → Nonempty (w.AuxNs3805 sc Q₂ (nnrealFinsetIndicatorDef_5 g i₀ kl aux_sym_2565 α))) →
    ∀ ζ : ∀ α : AuxStruct196 κ m, ZmodDistLogStruct2 w sc N₁ (nnrealFinsetIndicatorDef_5 g i₀ kl aux_sym_2565 α), (∀ α, aux_sym_7357.ZmodNnrealStruct (ζ α)) →
      Le (fun (p : aux_sym_2880 (κ := κ) Q × aux_sym_8954 𝓔 N) (D : AuxStruct196 κ m → ZMod N₁) => (p.1, zmodFinsetDef_5 p.2 D))
        (AuxNs207.nnreal_aux 1 Prod.fst (AuxNs207.aux_sym_254 (fun p : aux_sym_2880 (κ := κ) Q × aux_sym_8954 𝓔 N => zmodFinsetDef_12 1 p.1 p.2) of_finset_lem_362
          (AuxStruct302.aux_decl_151 fun α => (J α).toAuxStruct96.toAuxStruct302)))
        (AuxStruct302.aux_decl_151 fun α => (ζ α).toAuxStruct302) (aux_sym_7357.aux_decl_302 sc 5) := by
  refine ⟨0, 4000, ?_⟩
  intro w sc g hE ε Θ r κ m N _ ϖ i₀ kl aux_sym_2565 hS 𝓔 hinj aux_sym_2776 h_step_29691 h_step_33487 Q _ hQ h_step_49029 J N₁ _ hN₁ hN₁' hsup ζ hζ
  rcases 𝓔.eq_empty_or_nonempty with h_step_34279 | h_step_34279
  · have h_step_4308 : IsEmpty (aux_sym_8954 𝓔 N) := ⟨fun x => by have h := x.1.2; simp [h_step_34279] at h⟩
    refine ⟨fun D => ⟨fun a => isEmptyElim a, fun a => isEmptyElim a⟩, fun A X _ => ?_⟩
    exact isEmptyElim (A (Classical.arbitrary _))
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith [sc.aux_sym_5686]
  have hΘ : (100 : ℝ) ≤ Θ := hS.aux_sym_1209
  have h_step_26633 : Θ ^ 4 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h := Real.rpow_le_rpow (by positivity) hS.fld_748 (show (0 : ℝ) ≤ 1 / 1000 by norm_num)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h
    have aux_sym_755 : ((4000 : ℕ) : ℝ) * (1 / 1000) = ((4 : ℕ) : ℝ) := by norm_num
    rw [aux_sym_755, Real.rpow_natCast] at h
    exact h
  have hcard : (Fintype.card (AuxStruct196 κ m) : ℝ) ≤ Θ ^ 4 := by
    have hc : Fintype.card (AuxStruct196 κ m) = κ * (m + 1) := by simp [AuxStruct196, Fintype.card_prod, Fintype.card_fin]
    rw [hc]; push_cast
    have hm : (m : ℝ) ≤ Θ := le_trans (by exact_mod_cast hS.fld_1062) hS.r_le
    have hk : (κ : ℝ) ≤ Θ := hS.fld_2473
    have aux_sym_6142 : (0 : ℝ) ≤ κ := Nat.cast_nonneg _
    have h1 := mul_le_mul hk (show (m : ℝ) + 1 ≤ Θ + 1 by linarith) (by positivity) (by linarith)
    have h2 : Θ * (Θ + 1) ≤ Θ ^ 4 := by
      have : Θ + 1 ≤ Θ ^ 3 := by nlinarith [sq_nonneg Θ]
      calc Θ * (Θ + 1) ≤ Θ * Θ ^ 3 := mul_le_mul_of_nonneg_left this (by linarith)
        _ = Θ ^ 4 := by ring
    linarith
  have h_step_24761 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ 10 := by
    rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
  have h_step_42854 : ∀ i, (N₁ : ℝ) * sc.T ^ 10 ≤ Q i := by
    intro i
    obtain ⟨e, he⟩ := h_step_34279
    have h_step_9480 : 0 < κ := by rw [hS.fld_690]; exact Nat.ceil_pos.mpr (by have := hS.ε_pos; positivity)
    have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
    have aux_sym_6612 := h_step_29691 (⟨e, he⟩, fun _ => 0) (⟨0, h_step_9480⟩, 0)
    have r1 := h_step_29691 (⟨e, he⟩, fun _ => ((N - 1 : ℕ) : ZMod N)) (⟨0, h_step_9480⟩, 0)
    simp only [finsetDef_400, ZMod.val_zero, ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.sub_lt hN1 one_pos)] at aux_sym_6612 r1
    push_cast [Nat.cast_sub hN1] at aux_sym_6612 r1
    have hR : (N : ℝ) - 1 ≤ 2 * aux_sym_2776 := by
      rw [abs_le] at aux_sym_6612 r1; linarith [aux_sym_6612.1, aux_sym_6612.2, r1.1, r1.2]
    have h_step_21995 : 0 ≤ aux_sym_2776 := le_trans (abs_nonneg _) aux_sym_6612
    have h_step_37601 : (1 : ℝ) ≤ N₁ := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N₁)
    have h_step_53901 : sc.T ≤ sc.T ^ 10 := le_self_pow₀ aux_sym_9572 (by norm_num)
    have aux_sym_2708 : sc.T ≤ sc.T ^ 4000 := le_self_pow₀ aux_sym_9572 (by norm_num)
    have h_step_38920 : sc.T ^ 10 ≤ N₁ * sc.T ^ 10 := le_mul_of_one_le_left (by positivity) h_step_37601
    have h_step_47396 : aux_sym_2776 * 4 ≤ aux_sym_2776 * sc.T ^ 4000 := mul_le_mul_of_nonneg_left (by linarith [sc.aux_sym_5686]) h_step_21995
    linarith [hQ i, sc.aux_sym_5686]
  have h_step_50461 : ∀ i, Real.log (Q i) ≤ sc.T ^ (1 / 1000 : ℝ) := fun i =>
    (h_step_49029 i).trans (by have := Real.rpow_nonneg (show (0 : ℝ) ≤ sc.T by linarith [sc.aux_sym_5686]) (1 / 1000 : ℝ); linarith)
  have h_step_19614 : (0 : ℝ) < sc.T := by linarith
  have h_step_52225 : (10 : ℝ) ^ 8 ≤ sc.T ^ (1 / 1000 : ℝ) :=
    le_trans (by nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hΘ 4]) h_step_26633
  have h_step_53901 : sc.T ^ 10 = (sc.T ^ (1 / 1000 : ℝ)) ^ 10000 := by
    rw [← Real.rpow_natCast (sc.T ^ (1 / 1000 : ℝ)), ← Real.rpow_mul h_step_19614.le, ← Real.rpow_natCast]
    norm_num
  have aux_sym_10464 : sc.T ^ (1 / 2000 : ℝ) = √(sc.T ^ (1 / 1000 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul h_step_19614.le]; norm_num
  have h1 : ∀ α : AuxStruct196 κ m, Le (aux_sym_7357.zmodDef_178 (Q α.2) N₁) (J α).toAuxStruct96.toAuxStruct302 (ζ α).toAuxStruct302 (aux_sym_7357.aux_decl_302 sc 1) := by
    intro α
    have hq : (0 : ℝ) < Q α.2 := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (Q α.2))
    obtain ⟨hA, hB, hC, hD⟩ := exp_log_le_lem_51 h_step_52225 hq (h_step_49029 α.2)
    have : NeZero ⌊Real.exp (sc.T ^ (1 / 1000 : ℝ))⌋₊ := ⟨by omega⟩
    obtain ⟨J₂⟩ := hsup α ⌊Real.exp (sc.T ^ (1 / 1000 : ℝ))⌋₊ (by rw [aux_sym_10464]; exact hC) hB
    exact aux_sym_10207.aux_sym_7357.of_log_lem_28 (fun _ _ => le_rfl) (J α) (J α) (by rw [h_step_53901]; exact hA) hB J₂ (hζ α)
      (h_step_42854 α.2) (h_step_50461 α.2) hE.aux_sym_4140
  have h2 := aux_sym_10207.AuxNs207.sqrt_sum_lem_2 h1
  have h_step_43223 := of_finset_lem_362 (κ := κ) (m := m) (N := N) (𝓔 := 𝓔) (Q := Q)
  set F : AuxStruct302 w (aux_sym_2880 (κ := κ) Q) := AuxStruct302.aux_decl_151 fun α => (J α).toAuxStruct96.toAuxStruct302 with hF
  set f : aux_sym_2880 (κ := κ) Q × aux_sym_8954 𝓔 N → aux_sym_2880 (κ := κ) Q := fun p => zmodFinsetDef_12 1 p.1 p.2 with hf
  let wrap : aux_sym_8954 𝓔 N → (AuxStruct196 κ m → ZMod N₁) → AuxStruct196 κ m → ℕ := fun x D α =>
    if N ≤ (x.2 α).val + (D α).val then N else 0
  let h_step_55459 : aux_sym_2880 (κ := κ) Q × aux_sym_8954 𝓔 N → (AuxStruct196 κ m → ZMod N₁) → aux_sym_2880 (κ := κ) Q × aux_sym_8954 𝓔 N := fun p D =>
    (fun α => p.1 α + ((wrap p.2 D α : ℕ) : ZMod (Q α.2)), zmodFinsetDef_5 p.2 D)
  have h_step_26125 : N₁ ≤ N := by
    have h_step_53592 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ aux_sym_9572
    have : (N₁ : ℝ) ≤ N := le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) h_step_53592) hN₁
    exact_mod_cast this
  have h_step_36114 : ∀ D, Function.Bijective fun p => h_step_55459 p D := by
    intro D
    refine ⟨fun p q h => ?_, fun q => ?_⟩
    · have e2 : zmodFinsetDef_5 p.2 D = zmodFinsetDef_5 q.2 D := congrArg Prod.snd h
      have e1 := congrArg Prod.fst h
      have hx : p.2 = q.2 := by
        simp only [zmodFinsetDef_5, Prod.mk.injEq] at e2
        refine Prod.ext e2.1 (funext fun α => ?_)
        have := congrFun e2.2 α
        simp only [zmodDef_292] at this
        exact add_right_cancel this
      refine Prod.ext (funext fun α => ?_) hx
      have := congrFun e1 α
      simp only [h_step_55459, hx] at this
      exact add_right_cancel this
    · set x : aux_sym_8954 𝓔 N := (q.2.1, fun α => q.2.2 α - ((D α).val : ZMod N)) with h_step_5469
      have hsx : zmodFinsetDef_5 x D = q.2 := by
        refine Prod.ext rfl (funext fun α => ?_)
        simp [x, zmodFinsetDef_5, zmodDef_292]
      refine ⟨(fun α => q.1 α - ((wrap x D α : ℕ) : ZMod (Q α.2)), x), ?_⟩
      refine Prod.ext (funext fun α => ?_) hsx
      simp [h_step_55459]
  have h_step_2030 : ∀ (ξ : ZMod N) (d : ZMod N₁),
      (ξ + ((d.val : ℕ) : ZMod N)).val + (if N ≤ ξ.val + d.val then N else 0) = ξ.val + d.val := by
    intro ξ d
    have hξ : ξ.val < N := ZMod.val_lt ξ
    have hd : d.val < N := lt_of_lt_of_le (ZMod.val_lt d) h_step_26125
    rw [ZMod.val_add, ZMod.val_natCast, Nat.mod_eq_of_lt hd]
    split_ifs with h
    · rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]
      omega
    · rw [Nat.mod_eq_of_lt (by omega)]
      simp
  have hcomm : ∀ p D, f (h_step_55459 p D) = (fun α => aux_sym_7357.zmodDef_178 (Q α.2) N₁ (f p α) (D α)) := by
    intro p D
    funext α
    have hk := congrArg (fun n : ℕ => (n : ZMod (Q α.2))) (h_step_2030 (p.2.2 α) (D α))
    push_cast at hk
    simp only [f, h_step_55459, wrap, zmodFinsetDef_12, zmodFinsetDef_5, zmodDef_292, finsetDef_400, aux_sym_7357.zmodDef_178, one_mul]
    push_cast
    linear_combination hk
  have h3 := aux_sym_10207.AuxNs207.MeasureDistNs.aux_lem_13668 h2 h_step_43223 h_step_36114 hcomm
  let aux_sym_7487 : aux_sym_2880 (κ := κ) Q × aux_sym_8954 𝓔 N → (AuxStruct196 κ m → ZMod N₁) → aux_sym_2880 (κ := κ) Q × aux_sym_8954 𝓔 N := fun p D =>
    (p.1, zmodFinsetDef_5 p.2 D)
  have hshift : ∀ D : AuxStruct196 κ m → ZMod N₁, Function.Bijective fun x : aux_sym_8954 𝓔 N => zmodFinsetDef_5 x D := by
    intro D
    refine ⟨fun x y h => ?_, fun y => ⟨(y.1, fun α => y.2 α - ((D α).val : ZMod N)), ?_⟩⟩
    · simp only [zmodFinsetDef_5, Prod.mk.injEq] at h
      refine Prod.ext h.1 (funext fun α => ?_)
      have := congrFun h.2 α
      simp only [zmodDef_292] at this
      exact add_right_cancel this
    · refine Prod.ext rfl (funext fun α => ?_)
      simp [zmodFinsetDef_5, zmodDef_292]
  have h_step_8060 : ∀ D, Function.Bijective fun p => aux_sym_7487 p D := by
    intro D
    refine ⟨fun p q h => ?_, fun q => ?_⟩
    · have e1 := congrArg Prod.fst h
      have e2 := congrArg Prod.snd h
      exact Prod.ext e1 ((hshift D).1 e2)
    obtain ⟨x, hx⟩ := (hshift D).2 q.2
    exact ⟨(q.1, x), Prod.ext rfl hx⟩
  set τ : ℝ := (Fintype.card (AuxStruct196 κ m) : ℝ) * N₁ / N with h_step_20118
  have h_step_31128 : 0 ≤ τ := by positivity
  have hτ1 : τ ≤ 1 := by
    have aux_sym_6804 : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
    rw [h_step_20118, div_le_one aux_sym_6804]
    calc (Fintype.card (AuxStruct196 κ m) : ℝ) * N₁ ≤ sc.T ^ 10 * N₁ :=
          mul_le_mul_of_nonneg_right (hcard.trans (h_step_26633.trans h_step_24761)) (Nat.cast_nonneg _)
      _ ≤ N := by linarith [hN₁]
  have hτ : (((Finset.univ.filter fun p : (aux_sym_2880 (κ := κ) Q × aux_sym_8954 𝓔 N) × (AuxStruct196 κ m → ZMod N₁) =>
      aux_sym_7487 p.1 p.2 ≠ h_step_55459 p.1 p.2).card : ℝ) ≤
      τ * (Fintype.card (aux_sym_2880 (κ := κ) Q × aux_sym_8954 𝓔 N) * Fintype.card (AuxStruct196 κ m → ZMod N₁))) := by
    classical
    have aux_sym_6804 : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
    have hα : ∀ α : AuxStruct196 κ m, ((Finset.univ.filter fun q : (aux_sym_2880 (κ := κ) Q × aux_sym_8954 𝓔 N) × (AuxStruct196 κ m → ZMod N₁) =>
        N ≤ (q.1.2.2 α).val + (q.2 α).val).card : ℝ) ≤
        N₁ * (Fintype.card (aux_sym_2880 (κ := κ) Q × aux_sym_8954 𝓔 N) * Fintype.card (AuxStruct196 κ m → ZMod N₁)) / N := by
      intro α
      have h := finset_card_le_of_zmod_lem_11 N N₁ (fun q : (aux_sym_2880 (κ := κ) Q × aux_sym_8954 𝓔 N) × (AuxStruct196 κ m → ZMod N₁) => q.1.2.2 α)
        (fun q => (q.2 α).val) (fun q => (ZMod.val_lt _).le)
        (fun t q => ((q.1.1, (q.1.2.1, q.1.2.2 + Pi.single α t)), q.2)) ?_ ?_ (fun _ _ => rfl)
      · rw [Fintype.card_prod] at h
        rw [le_div_iff₀ aux_sym_6804]
        have h' := (Nat.cast_le (α := ℝ)).mpr h
        push_cast at h'
        linarith
      · intro t
        refine ⟨fun a b h => ?_, fun b => ⟨((b.1.1, (b.1.2.1, b.1.2.2 - Pi.single α t)), b.2), ?_⟩⟩
        · simp only [Prod.mk.injEq, add_left_inj] at h
          exact Prod.ext (Prod.ext h.1.1 (Prod.ext h.1.2.1 h.1.2.2)) h.2
        · simp
      · intro t q; simp
    have hsub : (Finset.univ.filter fun p : (aux_sym_2880 (κ := κ) Q × aux_sym_8954 𝓔 N) × (AuxStruct196 κ m → ZMod N₁) =>
        aux_sym_7487 p.1 p.2 ≠ h_step_55459 p.1 p.2) ⊆ Finset.univ.biUnion fun α : AuxStruct196 κ m =>
        Finset.univ.filter fun q : (aux_sym_2880 (κ := κ) Q × aux_sym_8954 𝓔 N) × (AuxStruct196 κ m → ZMod N₁) =>
          N ≤ (q.1.2.2 α).val + (q.2 α).val := by
      intro q hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion] at hq ⊢
      refine Classical.byContradiction fun hc => hq (Prod.ext (funext fun α => ?_) rfl)
      simp [aux_sym_7487, h_step_55459, wrap, show ¬ N ≤ (q.1.2.2 α).val + (q.2 α).val from fun h => hc ⟨α, h⟩]
    have h1 : ((Finset.univ.filter fun p : (aux_sym_2880 (κ := κ) Q × aux_sym_8954 𝓔 N) × (AuxStruct196 κ m → ZMod N₁) =>
        aux_sym_7487 p.1 p.2 ≠ h_step_55459 p.1 p.2).card : ℝ) ≤ ∑ α : AuxStruct196 κ m,
        ((Finset.univ.filter fun q : (aux_sym_2880 (κ := κ) Q × aux_sym_8954 𝓔 N) × (AuxStruct196 κ m → ZMod N₁) =>
          N ≤ (q.1.2.2 α).val + (q.2 α).val).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    refine (h1.trans (Finset.sum_le_sum fun α _ => hα α)).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, h_step_20118]
    ring
  have h_step_12348 : (Fintype.card (AuxStruct196 κ m) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := hcard.trans h_step_26633
  have aux_sym_3307 := aux_sym_10207.aux_sym_7357.card_of_log_nnreal_lem_13 hE.aux_sym_4140 h_step_12348 (fun α => h_step_50461 α.2) J le_rfl
  have hM := aux_sym_10207.AuxNs207.aux_lem_29905 h_step_43223 aux_sym_3307
  have h4 := aux_sym_10207.AuxNs207.of_finset_card_lem_15 h3 h_step_8060 h_step_31128 hτ1 (by convert hτ) hM
  have h5 := aux_sym_10207.AuxNs207.MeasureDistNs.of_nnreal_lem_32 (w := w) (Δ := AuxStruct196 κ m → ZMod N₁) h_step_8060 1
    (Prod.fst : aux_sym_2880 (κ := κ) Q × aux_sym_8954 𝓔 N → aux_sym_2880 (κ := κ) Q) (fun _ _ => rfl)
  have aux_sym_10106 := aux_sym_10207.AuxNs207.aux_lem_398 h4 h5
  have hn1 : AuxNs207.aux_sym_7087 (AuxNs207.add (AuxNs207.aux_sym_254 f h_step_43223 F) (AuxNs207.nnreal_aux 1 Prod.fst AuxNs207.aux_sym_256))
      (AuxNs207.nnreal_aux 1 Prod.fst (AuxNs207.aux_sym_254 f h_step_43223 F)) 0 := by
    intro X _
    simp [AuxNs207.add, AuxStruct302.auxDef_12680, AuxNs207.nnreal_aux, AuxNs207.aux_sym_256, aux_sym_3680]
  have hn2 : AuxNs207.aux_sym_7087 (AuxNs207.add (AuxStruct302.aux_decl_151 fun α => (ζ α).toAuxStruct302) AuxNs207.aux_sym_256) (AuxStruct302.aux_decl_151 fun α => (ζ α).toAuxStruct302) 0 := by
    intro X _
    simp [AuxNs207.add, AuxStruct302.auxDef_12680, AuxNs207.aux_sym_256, aux_sym_4274]
  have h7 := aux_sym_10207.AuxNs207.aux_lem_32163 (aux_sym_10207.AuxNs207.aux_lem_9056 aux_sym_10106 hn1) hn2
  refine ⟨h7.1, fun A X h_step_34477 => (h7.2 A X h_step_34477).trans ?_⟩
  have he1 : 0 ≤ aux_sym_7357.aux_decl_302 sc 1 := by unfold aux_sym_7357.aux_decl_302; positivity
  have hsum : √(∑ _α : AuxStruct196 κ m, aux_sym_7357.aux_decl_302 sc 1 ^ 2) = aux_sym_7357.aux_decl_302 sc 1 * √(Fintype.card (AuxStruct196 κ m) : ℝ) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq he1, mul_comm]
  have aux_sym_4786 : (0 : ℝ) < sc.T := by linarith
  have hu : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
    calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
      _ = sc.T := Real.rpow_one _
  have h_step_7461 : τ ≤ sc.T ^ (-9 : ℝ) := by
    have aux_sym_6804 : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
    have h_step_32434 : sc.T ^ (-9 : ℝ) * sc.T ^ 10 = sc.T := by
      rw [← Real.rpow_natCast, ← Real.rpow_add aux_sym_4786]; norm_num
    rw [h_step_20118, div_le_iff₀ aux_sym_6804]
    have h_step_46961 : (0 : ℝ) ≤ N₁ := Nat.cast_nonneg _
    have hp : 0 ≤ sc.T ^ (-9 : ℝ) := Real.rpow_nonneg aux_sym_4786.le _
    calc (Fintype.card (AuxStruct196 κ m) : ℝ) * N₁ ≤ sc.T * N₁ :=
          mul_le_mul_of_nonneg_right (h_step_12348.trans hu) h_step_46961
      _ = sc.T ^ (-9 : ℝ) * (N₁ * sc.T ^ 10) := by
          rw [show sc.T ^ (-9 : ℝ) * (N₁ * sc.T ^ 10) = (sc.T ^ (-9 : ℝ) * sc.T ^ 10) * N₁ by ring, h_step_32434]
      _ ≤ sc.T ^ (-9 : ℝ) * N := mul_le_mul_of_nonneg_left hN₁ hp
  have hS : ∑ α : AuxStruct196 κ m, Real.log (Q α.2) ≤ sc.T := by
    calc ∑ α : AuxStruct196 κ m, Real.log (Q α.2) ≤ ∑ _α : AuxStruct196 κ m, sc.T ^ (1 / 1000 : ℝ) :=
          Finset.sum_le_sum fun α _ => h_step_50461 α.2
      _ = (Fintype.card (AuxStruct196 κ m) : ℝ) * sc.T ^ (1 / 1000 : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (1 / 1000 : ℝ) :=
          mul_le_mul_of_nonneg_right h_step_12348 (Real.rpow_nonneg aux_sym_4786.le _)
      _ = sc.T ^ (2 / 1000 : ℝ) := by rw [← Real.rpow_add aux_sym_4786]; norm_num
      _ ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
      _ = sc.T := Real.rpow_one _
  have hfin := aux_le_lem_6357 hE.aux_sym_4140 h_step_12348 h_step_31128 h_step_7461 hS
  rw [hsum]
  linarith

end aux_sym_10207.Filter.AuxNs685
