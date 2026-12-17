module
public import Proofs.ZMod.ZmodLogNnreal3
public import Proofs.Metric.DistNnrealFinsetLe11
public import Proofs.Metric.ZmodDistLog4
public import Proofs.ZMod.ZmodNnreal8
public import Proofs.Metric.DistNnrealEq6

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace aux_sym_9833
open aux_sym_4249 aux_sym_10020 aux_sym_4249.aux_sym_1256 ZmodNnrealNs6

variable {w : AuxNs1686} {sc : AuxStruct286} {g : aux_sym_6503} {σ : Type} [Fintype σ] [DecidableEq σ] {S : σ → AuxNs38 g}
  {hi : σ → ℝ} {q : σ → ℕ} [∀ α, NeZero (q α)] {J : ∀ α, w.AuxNs3805 sc (q α) (S α).aux_sym_3831} {P : Nat.Primes}
  {s : σ → ℝ} {cS : ℕ}

private theorem aux_le_lem_6847 {C : aux_sym_1797 → ℕ} (h : Loc C) : ∃ M : ℕ, ∀ ω, C ω ≤ M := by
  obtain ⟨M, hM⟩ := h.aux_lem_204.bddAbove
  exact ⟨M, fun ω => hM ⟨ω, rfl⟩⟩

private theorem aux_le_lem_8037 {τ τ' L L' : ℝ} (h0 : 0 ≤ τ) (h : τ ≤ τ') (h' : τ' ≤ 1 / 2) (hL : 0 ≤ L)
    (h_step_14446 : L ≤ L') : aux_sym_2300 τ L ≤ aux_sym_2300 τ' L' := by
  unfold aux_sym_2300
  apply Real.sqrt_le_sqrt
  have h1 : Real.binEntropy τ ≤ Real.binEntropy τ' :=
    Real.binEntropy_strictMonoOn.monotoneOn ⟨h0, by linarith⟩ ⟨by linarith, by linarith⟩ h
  nlinarith [mul_le_mul h h_step_14446 hL (by linarith)]

private theorem aux_le_lem_9020 {T P D q Ω h : ℝ} (hT : 100 ≤ T) (hP : 1 ≤ P) (h_step_44540 : P ≤ T) (hh : 1 ≤ h)
    (hq : 0 < q) (h_step_54887 : T ^ 41 ≤ Ω) (h_step_11005 : Ω * T ^ 41 ≤ D) (hD : P * h * D * T ^ 41 ≤ q) :
    10 * (P * D / q + Ω / D + P / Ω) ≤ 30 * (T ^ 40)⁻¹ := by
  have aux_sym_4786 : 0 < T := by linarith
  have h_step_31637 : 0 < T ^ 40 := pow_pos aux_sym_4786 40
  have h_step_22870 : T ^ 41 = T * T ^ 40 := by ring
  have h_step_16064 : 0 < Ω := lt_of_lt_of_le (pow_pos aux_sym_4786 41) h_step_54887
  have hD0 : 0 < D := by nlinarith [pow_pos aux_sym_4786 41]
  have e1 : P * D / q ≤ (T ^ 40)⁻¹ := by
    rw [div_le_iff₀ hq, inv_mul_eq_div, le_div_iff₀ h_step_31637]
    have : P * D * T ^ 40 ≤ P * h * D * T ^ 41 := by
      rw [h_step_22870]
      have h_step_49761 : 0 ≤ P * D * T ^ 40 := by positivity
      nlinarith [mul_le_mul hh (by linarith : (1 : ℝ) ≤ T) zero_le_one (by linarith : (0 : ℝ) ≤ h)]
    linarith
  have e2 : Ω / D ≤ (T ^ 40)⁻¹ := by
    rw [div_le_iff₀ hD0, inv_mul_eq_div, le_div_iff₀ h_step_31637]
    have : Ω * T ^ 40 ≤ Ω * T ^ 41 := by
      rw [h_step_22870]; nlinarith [mul_pos h_step_16064 h_step_31637]
    linarith
  have aux_sym_7858 : P / Ω ≤ (T ^ 40)⁻¹ := by
    rw [div_le_iff₀ h_step_16064, inv_mul_eq_div, le_div_iff₀ h_step_31637]
    rw [h_step_22870] at h_step_54887
    nlinarith
  linarith

theorem finset_card_le_of_log_lem_4 (ST : AuxNs4477 w sc g S hi q J P s cS)
    (h_step_26655 : ∀ α, (S α).AuxNs1162 (hi α)) (hf : ∀ α i, (S α).f i ≤ sc.n) (hP : (P : ℝ) ≤ sc.T)
    (hσ : (Fintype.card σ : ℝ) ≤ sc.T) (hs : ∀ α, s α = 0 ∨ g.β / sc.T ≤ s α ∧ s α ≤ g.β * sc.T)
    {s₀ : ℝ≥0} (hs₀ : ∀ α, s α ≤ s₀) (h_step_55897 : (s₀ : ℝ) ≤ g.β * sc.T) {z : ℝ} (hq : ∀ α, Real.log (q α) ≤ z)
    (hz : z ≤ sc.T)
    (Ω : σ → ℕ) (h_step_12600 : ∀ α, 1 ≤ Ω α) (h_step_54887 : ∀ α, sc.T ^ 41 ≤ Ω α) (h_step_11005 : ∀ α, (Ω α : ℝ) * sc.T ^ 41 ≤ ST.D α)
    {v : σ → ℕ} [∀ α, NeZero (v α)] (aux_sym_6589 : ∀ α, Real.log (v α) ≤ z)
    (X : aux_sym_1797 → ∀ α, ZMod (q α)) (Rx : aux_sym_1797 → ∀ α, Fin (v α)) (G : aux_sym_1797 → ST.AuxNs4832)
    (Y₀ : aux_sym_1797 → ∀ α, ZMod (ST.D α)) (X'' : aux_sym_1797 → ∀ α, ZMod (q α))
    (hU : AuxNs2909 (aux_sym_352 (fun ω α => ((X'' ω α, Y₀ ω α), Rx ω α)) G))
    (hX : ∀ ω α, X ω α = X'' ω α - ((P * (Y₀ ω α).val : ℕ) : ZMod (q α))) :
    (w.A.pl P).b (w.nnrealFinsetDef J fun α ω => X ω α)
        ((w.A.pl P).aux_sym_344 (aux_sym_4646 w.A.toAuxStruct53 (fun α ω => X'' ω α) (fun α => (s α).toNNReal) ⊞₂
          nnrealDef_171 ST s₀ G)) -
        Fintype.card σ * s₀ * (200 * Fintype.card σ * ST.aux_sym_5316.e * sc.T) -
        3 * sc.T * (Fintype.card σ * s₀ * (2 * aux_sym_2300 (30 * (sc.T ^ 40)⁻¹) (2 * sc.T))) ≤
      (w.A.pl P).b (w.nnrealFinsetDef J fun α ω => X ω α)
        ((w.A.pl P).aux_sym_344 ((aux_sym_4518 Finset.univ fun α => (s α).toNNReal • aux_sym_9505 w.A.toAuxStruct53
          (fun ω => (((X ω α).val : ZMod (P : ℕ)), (X ω α).val / Ω α, Rx ω α))) ⊞₂ nnrealDef_171 ST s₀ G)) := by
  classical
  have : NeZero (P : ℕ) := ⟨P.prop.ne_zero⟩
  have hT : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have aux_sym_4786 : (0 : ℝ) < sc.T := by linarith
  have aux_sym_8118 : AuxNs2909 fun ω α => ((X'' ω α, Y₀ ω α), Rx ω α) := aux_sym_4249.aux_sym_1256.aux_sym_1069.aux_sym_9113 hU
  have hG : AuxNs2909 G := aux_sym_4249.aux_sym_1256.aux_sym_1069.aux_sym_10511 hU
  have h_step_4069 : ∀ α, AuxNs2909 (aux_sym_352 (fun ω => X'' ω α) (fun ω => Y₀ ω α)) := fun α =>
    aux_sym_4249.aux_sym_1256.aux_sym_1069.aux_sym_9113
      (((aux_iff_lem_1763 (E := fun α ω => ((X'' ω α, Y₀ ω α), Rx ω α))).mp aux_sym_8118).1 α)
  let e : (∀ α, (ZMod (q α) × ZMod (ST.D α)) × Fin (v α)) ≃
      (∀ α, ZMod (q α)) × (∀ α, ZMod (ST.D α) × Fin (v α)) :=
    { toFun := fun f => (fun α => (f α).1.1 - ((P * ((f α).1.2).val : ℕ) : ZMod (q α)),
        fun α => ((f α).1.2, (f α).2))
      invFun := fun g => fun α => ((g.1 α + ((P * ((g.2 α).1).val : ℕ) : ZMod (q α)), (g.2 α).1), (g.2 α).2)
      left_inv := fun f => by funext α; simp
      right_inv := fun g => by ext <;> simp }
  have h_step_36681 : AuxNs2909 fun ω α => X ω α := by
    have h2 := aux_sym_4249.aux_sym_1256.aux_sym_1069.aux_lem_17925 aux_sym_8118 e
    have h3 : (fun ω => e (fun α => ((X'' ω α, Y₀ ω α), Rx ω α))) =
        aux_sym_352 (fun ω α => X ω α) (fun ω α => (Y₀ ω α, Rx ω α)) := by
      funext ω; simp [e, aux_sym_352, hX]
    rw [h3] at h2
    exact aux_sym_4249.aux_sym_1256.aux_sym_1069.aux_sym_9113 h2
  have h_step_6166 : ∀ α, AuxNs2909 fun ω => X ω α := fun α => ((aux_iff_lem_1763 (E := fun α ω => X ω α)).mp h_step_36681).1 α
  have h_step_8070 := fun α => zmod_lem_4 (q := q α) (D := ST.D α) (Ω := Ω α) (P := (P : ℕ)) P.prop.one_lt.le
    (h_step_12600 α) (h_step_4069 α)
  choose C Y' hCf h_step_38903 h_step_30774 h_step_1729 h_step_8798 cf cg hcf hcg using h_step_8070
  have h_step_15928 : ∀ α, Loc (aux_sym_352 (fun ω => X'' ω α) (fun ω => Y₀ ω α)) := fun α => (h_step_4069 α).1
  have hM : ∀ α, ∃ M : ℕ, ∀ ω, C α ω ≤ M := fun α => aux_le_lem_6847 ((h_step_15928 α).aux_decl_1006 (hCf α))
  choose M hM using hM
  let aux_sym_2554 : ∀ α, aux_sym_1797 → Fin (M α + 1) := fun α ω => ⟨C α ω, Nat.lt_succ_of_le (hM α ω)⟩
  have h_step_27643 : ∀ α, auxDef_10189 (aux_sym_2554 α) (C α) := fun α ω ω' h => Fin.ext h
  have h_step_23800 : ∀ α, auxDef_10189 (C α) (aux_sym_2554 α) := fun α ω ω' h => congrArg Fin.val h
  have h_step_24234 : ∀ α, auxDef_10189 (aux_sym_2554 α) (aux_sym_352 (fun ω => X'' ω α) (fun ω => Y₀ ω α)) :=
    fun α ω ω' h => h_step_27643 α ω ω' (hCf α ω ω' h)
  let aux_sym_6202 : ∀ α, aux_sym_1797 → ZMod (P : ℕ) × Fin (q α) := fun α ω =>
    (((X ω α).val : ZMod (P : ℕ)), ⟨(X ω α).val / Ω α, lt_of_le_of_lt (Nat.div_le_self _ _) (ZMod.val_lt _)⟩)
  have h_step_53592 : (1 : ℝ) ≤ sc.T ^ 40 := one_le_pow₀ (by linarith)
  have hτ : ∀ α, 10 * (((P : ℕ) : ℝ) * (ST.D α : ℝ) / (q α : ℝ) + (Ω α : ℝ) / (ST.D α : ℝ) +
      ((P : ℕ) : ℝ) / (Ω α : ℝ)) ≤ 30 * (sc.T ^ 40)⁻¹ := fun α =>
    aux_le_lem_9020 hT (by exact_mod_cast P.prop.one_lt.le) hP (h_step_53592.trans ST.fld_2143)
      (Nat.cast_pos.mpr (NeZero.pos _)) (h_step_54887 α) (h_step_11005 α) (ST.fld_813 α)
  have hτ2 : 30 * (sc.T ^ 40)⁻¹ ≤ 1 / 2 := by
    have : (100 : ℝ) ≤ sc.T ^ 40 := hT.trans (le_self_pow₀ (by linarith) (by norm_num))
    rw [← div_eq_mul_inv, div_le_iff₀ (by linarith)]; linarith
  have h_step_27044 : ∀ α, (0 : ℝ) < q α := fun α => Nat.cast_pos.mpr (NeZero.pos _)
  have h_step_19598 : ∀ α, (0 : ℝ) < ST.D α := fun α => Nat.cast_pos.mpr (NeZero.pos _)
  have h_step_12366 : ∀ α, (ST.D α : ℝ) ≤ q α := by
    intro α
    have h1 := ST.fld_813 α
    have hP1 : (1 : ℝ) ≤ (P : ℝ) := by exact_mod_cast P.prop.one_lt.le
    have h_step_23650 : (1 : ℝ) ≤ ST.h := h_step_53592.trans ST.fld_2143
    have h_step_22870 : (1 : ℝ) ≤ sc.T ^ 41 := one_le_pow₀ (by linarith)
    have : (ST.D α : ℝ) ≤ (P : ℝ) * ST.h * ST.D α * sc.T ^ 41 := by
      have a1 : (1 : ℝ) ≤ (P : ℝ) * ST.h := one_le_mul_of_one_le_of_one_le hP1 h_step_23650
      have a2 : (1 : ℝ) ≤ (P : ℝ) * ST.h * sc.T ^ 41 := one_le_mul_of_one_le_of_one_le a1 h_step_22870
      nlinarith [h_step_19598 α]
    linarith
  have h_step_46413 : ∀ α, 0 ≤ Real.log (q α) + Real.log (ST.D α) := fun α =>
    add_nonneg (Real.log_nonneg (by exact_mod_cast NeZero.one_le)) (Real.log_nonneg (by exact_mod_cast NeZero.one_le))
  have aux_sym_5417 : ∀ α, Real.log (q α) + Real.log (ST.D α) ≤ 2 * sc.T := fun α => by
    have a := Real.log_le_log (h_step_19598 α) (h_step_12366 α)
    linarith [hq α]
  have hφ : ∀ α, dist (aux_sym_9505 w.A.toAuxStruct53 (aux_sym_352 (fun ω => X'' ω α) (aux_sym_2554 α)))
      (aux_sym_9505 w.A.toAuxStruct53 (aux_sym_352 (aux_sym_6202 α) (Y' α))) ≤ 2 * aux_sym_2300 (30 * (sc.T ^ 40)⁻¹) (2 * sc.T) := by
    intro α
    have e1 : aux_sym_9505 w.A.toAuxStruct53 (aux_sym_352 (fun ω => X'' ω α) (aux_sym_2554 α)) =
        aux_sym_9505 w.A.toAuxStruct53 (aux_sym_352 (fun ω => X'' ω α) (C α)) :=
      aux_eq_lem_12077 (fun ω ω' h => by
          simp only [aux_sym_352, Prod.mk.injEq] at h ⊢; exact ⟨h.1, h_step_27643 α ω ω' h.2⟩)
        (fun ω ω' h => by
          simp only [aux_sym_352, Prod.mk.injEq] at h ⊢; exact ⟨h.1, h_step_23800 α ω ω' h.2⟩)
    have e2 : aux_sym_9505 w.A.toAuxStruct53 (aux_sym_352 (aux_sym_6202 α) (Y' α)) =
        aux_sym_9505 w.A.toAuxStruct53 (aux_sym_352 (fun ω => ((((X'' ω α - ((P * (Y₀ ω α).val : ℕ) : ZMod (q α))).val :
          ZMod (P : ℕ))), (X'' ω α - ((P * (Y₀ ω α).val : ℕ) : ZMod (q α))).val / Ω α)) (Y' α)) :=
      aux_eq_lem_12077 (fun ω ω' h => by
          simp only [aux_sym_352, aux_sym_6202, Prod.mk.injEq, Fin.mk.injEq, ← hX] at h ⊢; exact h)
        (fun ω ω' h => by
          simp only [aux_sym_352, aux_sym_6202, Prod.mk.injEq, Fin.mk.injEq, ← hX] at h ⊢; exact h)
    rw [e1, e2]
    have hcd := zmod_dist_le_lem_22 w.A.toAuxStruct53 (h_step_4069 α) (C α) (Y' α) (hCf α) (h_step_30774 α) ((hτ α).trans hτ2)
      (cf α) (cg α) (hcf α) (hcg α)
    refine hcd.trans (mul_le_mul_of_nonneg_left
      (aux_le_lem_8037 (by positivity) (hτ α) hτ2 (h_step_46413 α) (aux_sym_5417 α)) (by norm_num))
  have h_step_7751 : w.nnrealFinsetDef ST.aux_sym_2506 (fun α ω => X ω α) = w.nnrealFinsetDef J (fun α ω => X ω α) := by
    simp only [AuxNs1686.nnrealFinsetDef, ST.aux_sym_6057]
  have h_step_34066 : w.nnrealFinsetDef_6 J (fun _ => 1) (fun α ω => X ω α) = w.nnrealFinsetDef J (fun α ω => X ω α) := by
    simp only [AuxNs1686.nnrealFinsetDef_6, AuxNs1686.nnrealFinsetDef, one_smul]
  have hy0 : (w.nnrealFinsetDef J (fun α ω => X ω α)).aux_sym_181 = 0 := h_step_34066 ▸ w.of_nnreal_lem_455 J (fun _ => 1) h_step_36681
  have hy : aux_sym_34 (fun ω α => X ω α) (w.nnrealFinsetDef J (fun α ω => X ω α)) := h_step_34066 ▸ w.of_nnreal_lem_291 J (fun _ => 1) h_step_36681
  have h_step_14260 : aux_sym_2804 (w.nnrealFinsetDef J (fun α ω => X ω α)) ≤ 3 * sc.T :=
    le_of_log_nnreal_lem_3 ST h_step_26655 hf hP hσ hs hs₀ h_step_55897 hq hz (fun α ω => X ω α) h_step_36681
  have h_step_6475 : 0 ≤ 200 * (Fintype.card σ : ℝ) * ST.aux_sym_5316.e * sc.T := by
    rw [ST.e'']; positivity
  have ho : ∀ α, -(200 * (Fintype.card σ : ℝ) * ST.aux_sym_5316.e * sc.T) ≤
      aux_sym_6129 (w.nnrealFinsetDef J (fun α ω => X ω α)) (aux_sym_9505 w.A.toAuxStruct53 (aux_sym_2554 α)) := by
    intro α
    have h_step_46249 : Loc (aux_sym_2554 α) := (h_step_15928 α).aux_decl_1006 (h_step_24234 α)
    have hH : H (aux_sym_2554 α) ≤ ST.aux_sym_5316.T := by
      have a1 := aux_le_lem_9674 (h_step_15928 α) (h_step_24234 α)
      have a2 := (h_step_4069 α).H
      rw [a2] at a1
      rw [ST.fld_1516.2.2.2.2]
      simp only [Fintype.card_prod, ZMod.card, Nat.cast_mul] at a1
      rw [Real.log_mul (h_step_27044 α).ne' (h_step_19598 α).ne'] at a1
      linarith [aux_sym_5417 α]
    have := w.card_le_of_nnreal_lem_7 ST.aux_sym_2506 (fun α ω => X ω α) h_step_6166 (aux_sym_2554 α) h_step_46249 hH
    rw [h_step_7751, ST.fld_1516.2.2.2.2] at this
    linarith
  obtain ⟨hr0, hr⟩ := (of_nnreal_lem_212 ST s₀).2 G hG
  have hI : distDef_18 w.A := fun ℓ x x' hx hx' => dist_eq_lem_26 w.exact ℓ hx hx'
  have hXe : ∀ α, (fun ω => X ω α) = fun ω => X'' ω α - ((P * (Y₀ ω α).val : ℕ) : ZMod (q α)) :=
    fun α => funext fun ω => hX ω α
  have h_step_21152 : ∀ α, Indep (aux_sym_2554 α) (fun ω => X'' ω α) := fun α =>
    (h_step_38903 α).mono (h_step_27643 α) (aux_sym_4249.aux_sym_1256.aux_sym_1069.aux_lem_22342 _)
  have hXY : ∀ α, AuxNs2909 (aux_sym_352 (fun ω => X ω α) (Y' α)) := fun α => by rw [hXe α]; exact h_step_8798 α
  have h_step_12171 : ∀ α, auxDef_10189 (aux_sym_352 (fun ω => X ω α) (Y' α)) (aux_sym_352 (fun ω => X'' ω α) (fun ω => Y₀ ω α)) := by
    intro α ω ω' h
    simp only [aux_sym_352, Prod.mk.injEq] at h ⊢
    refine ⟨by rw [hX, hX, h.1, h.2], h_step_30774 α ω ω' ?_⟩
    simp only [aux_sym_352, Prod.mk.injEq]
    exact ⟨by rw [h.1, h.2], h.2⟩
  have h_step_11379 : ∀ α, auxDef_10189 (aux_sym_352 (fun ω => X'' ω α) (fun ω => Y₀ ω α)) (aux_sym_352 (fun ω => X ω α) (Y' α)) := by
    intro α ω ω' h
    simp only [aux_sym_352, Prod.mk.injEq] at h ⊢
    have hy₀ : Y₀ ω α = Y₀ ω' α := h_step_1729 α ω ω' (by
      simp only [aux_sym_352, Prod.mk.injEq]
      exact ⟨by rw [← hX, ← hX, h.1], h.2⟩)
    refine ⟨?_, hy₀⟩
    calc X'' ω α = X ω α + ((P * (Y₀ ω α).val : ℕ) : ZMod (q α)) := by rw [hX]; ring
      _ = X ω' α + ((P * (Y₀ ω' α).val : ℕ) : ZMod (q α)) := by rw [h.1, hy₀]
      _ = X'' ω' α := by rw [hX]; ring
  have h_step_41553 : ∀ α, auxDef_10189 (aux_sym_6202 α) (fun ω => X ω α) := fun α ω ω' h => by
    simp only [aux_sym_6202] at h ⊢
    simp only [h]
  have key := card_le_of_dist_nnreal_lem hI P (fun α ω => X'' ω α) (fun α ω => Y₀ ω α) (fun α ω => X ω α) Y'
    (fun α ω => Rx ω α) aux_sym_2554 aux_sym_6202 G hU h_step_24234 h_step_21152 hXY h_step_12171 h_step_11379 h_step_41553 hφ hy0 hy h_step_6475 ho hr0 hr
    (fun α => (s α).toNNReal) (fun α => Real.toNNReal_le_iff_le_coe.mpr (hs₀ α))
  have h_step_14397 : aux_sym_4646 w.A.toAuxStruct53 (fun α => aux_sym_352 (aux_sym_6202 α) (fun ω => Rx ω α)) (fun α => (s α).toNNReal) =
      aux_sym_4518 Finset.univ fun α => (s α).toNNReal • aux_sym_9505 w.A.toAuxStruct53
        (fun ω => (((X ω α).val : ZMod (P : ℕ)), (X ω α).val / Ω α, Rx ω α)) := by
    unfold aux_sym_4646
    congr 1; funext α; congr 1
    exact aux_eq_lem_12077 (fun ω ω' h => by simp only [aux_sym_352, aux_sym_6202, Prod.mk.injEq, Fin.mk.injEq] at h ⊢; tauto)
      (fun ω ω' h => by simp only [aux_sym_352, aux_sym_6202, Prod.mk.injEq, Fin.mk.injEq] at h ⊢; tauto)
  rw [h_step_14397] at key
  have hK : 0 ≤ (Fintype.card σ : ℝ) * s₀ * (2 * aux_sym_2300 (30 * (sc.T ^ 40)⁻¹) (2 * sc.T)) := by
    have : 0 ≤ aux_sym_2300 (30 * (sc.T ^ 40)⁻¹) (2 * sc.T) := Real.sqrt_nonneg _
    positivity
  have hmul := mul_le_mul_of_nonneg_right h_step_14260 hK
  linarith

end aux_sym_9833
