module

public import Proofs.Measure.MeasureZmodLog4
public import Proofs.General.AuxModule151
public import Proofs.Measure.MeasureMatrixDet16
public import Proofs.Measure.MeasureDistNnreal3
public import Proofs.Measure.MeasureDistSqrt2
public import Proofs.Measure.MeasureZmodDistLe61
public import Proofs.Measure.MeasureZmodDistLe24
public import Proofs.Measure.MeasureZmodDistLe19
public import Proofs.General.LogLe70

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.aux_sym_7357.MeasureZmodNs136

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207

private theorem finset_card_lem_11 {ι : Type} [Fintype ι] [DecidableEq ι] {Z : ι → Type} [∀ i, Fintype (Z i)]
    [∀ i, DecidableEq (Z i)] (α : ι) (P : Z α → Prop) [DecidablePred P] :
    (Finset.univ.filter fun b : (∀ i, Z i) => P (b α)).card * Fintype.card (Z α) =
      (Finset.univ.filter P).card * Fintype.card (∀ i, Z i) := by
  have h_step_10179 : (Finset.univ.filter fun b : (∀ i, Z i) => P (b α)) =
      Fintype.piFinset (Function.update (fun i => (Finset.univ : Finset (Z i))) α (Finset.univ.filter P)) := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · intro h i
      by_cases hi : i = α
      · subst hi; simpa using h
      · simp [Function.update_of_ne hi]
    · intro h
      simpa using h α
  rw [h_step_10179, Fintype.card_piFinset, Fintype.card_pi,
    Finset.prod_eq_mul_prod_sdiff_singleton_of_mem (Finset.mem_univ α),
    Finset.prod_eq_mul_prod_sdiff_singleton_of_mem (Finset.mem_univ α) (fun i => Fintype.card (Z i))]
  simp only [Function.update_self]
  rw [Finset.prod_congr rfl (g := fun i => Fintype.card (Z i)) (fun i hi => by
    rw [Function.update_of_ne (by simpa using hi)]; rfl)]
  ring

private theorem card_le_lem_326 {Q m : ℕ} [NeZero Q] :
    (Finset.univ.filter fun x : ZMod Q => Q < x.val + m).card ≤ m := by
  have hinj : Set.InjOn (fun x : ZMod Q => x.val + m - Q)
      (Finset.univ.filter fun x : ZMod Q => Q < x.val + m : Set (ZMod Q)) := by
    intro x hx y hy hxy
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hx hy
    apply ZMod.val_injective
    simp only at hxy
    omega
  calc _ ≤ (Finset.range m).card := Finset.card_le_card_of_injOn _ (fun x hx => by
          simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, Finset.mem_coe,
            Finset.mem_range] at hx ⊢
          have := ZMod.val_lt x
          omega) hinj
    _ = m := Finset.card_range m

variable {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ}
  [∀ α, NeZero (q α)] {p : σ → ℕ → ℝ → ℝ≥0} {lo U δ : ℝ}

omit [Fintype σ] [DecidableEq σ] in
private theorem aux_bijective_lem_11 {Q q : σ → ℕ} (d : ∀ α, ZMod (q α)) :
    Function.Bijective fun b : (∀ α, ZMod (Q α)) => zmodDef_292 b d :=
  (Equiv.addRight fun α => (((d α).val : ℕ) : ZMod (Q α))).bijective

private theorem aux_le_lem_9939 (hT : auxDef_12108 sc) {M S c : ℝ} (hM1 : M = 0 ∨ 1 ≤ M) (hM : M ≤ 2 * sc.T ^ (1 / 1000 : ℝ))
    (hS0 : 0 ≤ S) (hS : S ≤ M * sc.T ^ (1 / 1000 : ℝ)) (hc0 : 0 ≤ c) (hc : c ≤ 25 / sc.T) :
    2 * (M * c) + 8 * aux_sym_406 (M * sc.T ^ (-4 : ℝ)) S ≤ aux_decl_302 sc 1 * √M := by
  have h_step_42554 : (1 : ℝ) ≤ (10 : ℝ) ^ 5000 := one_le_pow₀ (by norm_num)
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := le_trans h_step_42554 hT.1
  have aux_sym_4786 : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos aux_sym_9572
  rcases hM1 with h0 | h1
  · subst h0
    simp [aux_sym_406, Real.zero_rpow (by norm_num : ((3 : ℝ) / 4) ≠ 0)]
  have aux_sym_7333 : (0 : ℝ) ≤ M := le_trans zero_le_one h1
  have h_step_14262 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
    have := Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num : (1 / 1000 : ℝ) ≤ 1)
    rwa [Real.rpow_one] at this
  have h_step_26114 : M ≤ sc.T := by
    have := aux_sym_10207.aux_sym_7357.LogNnrealNs4.aux_le_lem_3718 hT
    have := Real.rpow_nonneg aux_sym_4786.le (1 / 1000 : ℝ)
    linarith
  set τ := M * sc.T ^ (-4 : ℝ) with h_step_20118
  have h_step_31128 : 0 ≤ τ := mul_nonneg aux_sym_7333 (Real.rpow_nonneg aux_sym_4786.le _)
  have h_step_20523 : τ ≤ sc.T ^ (-3 : ℝ) := by
    have aux_sym_7858 : sc.T * sc.T ^ (-4 : ℝ) = sc.T ^ (-3 : ℝ) := by
      rw [show (-3 : ℝ) = 1 + -4 by norm_num, Real.rpow_add aux_sym_4786, Real.rpow_one]
    rw [← aux_sym_7858]
    exact mul_le_mul_of_nonneg_right h_step_26114 (Real.rpow_nonneg aux_sym_4786.le _)
  have aux_sym_5406 : τ ^ ((3 : ℝ) / 4) ≤ sc.T ^ (-1 : ℝ) := by
    have h := Real.rpow_le_rpow h_step_31128 h_step_20523 (by norm_num : (0 : ℝ) ≤ 3 / 4)
    rw [← Real.rpow_mul aux_sym_4786.le] at h
    refine h.trans (Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num))
  have h_step_24743 : τ * S ≤ sc.T ^ (-1 : ℝ) := by
    have hS2 : S ≤ sc.T * sc.T := hS.trans (mul_le_mul h_step_26114 h_step_14262 (Real.rpow_nonneg aux_sym_4786.le _) aux_sym_4786.le)
    have e1 : sc.T ^ (-3 : ℝ) * (sc.T * sc.T) = sc.T ^ (-1 : ℝ) := by
      rw [show (-1 : ℝ) = -3 + 1 + 1 by norm_num, Real.rpow_add aux_sym_4786, Real.rpow_add aux_sym_4786, Real.rpow_one]
      ring
    rw [← e1]
    exact mul_le_mul h_step_20523 hS2 hS0 (Real.rpow_nonneg aux_sym_4786.le _)
  have h_step_6520 : (sc.T ^ (-(1 / 2) : ℝ)) ^ 2 = sc.T ^ (-1 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul aux_sym_4786.le]; norm_num
  have hk : aux_sym_406 τ S ≤ 2 * sc.T ^ (-(1 / 2) : ℝ) := by
    unfold aux_sym_406
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, h_step_6520]
    have h4 : (0 : ℝ) ≤ sc.T ^ (-1 : ℝ) := Real.rpow_nonneg aux_sym_4786.le _
    nlinarith
  have h_step_29685 : M * c ≤ 50 * sc.T ^ (-(1 / 2) : ℝ) := by
    have hsq : sc.T ^ (1 / 1000 : ℝ) * sc.T⁻¹ ≤ sc.T ^ (-(1 / 2) : ℝ) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add aux_sym_4786]
      exact Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
    calc M * c ≤ (2 * sc.T ^ (1 / 1000 : ℝ)) * (25 / sc.T) :=
          mul_le_mul hM hc hc0 (mul_nonneg (by norm_num) (Real.rpow_nonneg aux_sym_4786.le _))
      _ = 50 * (sc.T ^ (1 / 1000 : ℝ) * sc.T⁻¹) := by ring
      _ ≤ 50 * sc.T ^ (-(1 / 2) : ℝ) := by linarith
  have aux_sym_10106 : (1000 : ℝ) ≤ sc.T ^ (1 / 6 : ℝ) := by
    have h := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ (1000 : ℝ) ^ (6 : ℕ))
      (le_trans (by rw [show (1000 : ℝ) ^ (6 : ℕ) = 10 ^ 18 by norm_num]; exact pow_le_pow_right₀ (by norm_num) (by norm_num)) hT.1 : (1000 : ℝ) ^ (6 : ℕ) ≤ sc.T) (by norm_num : (0 : ℝ) ≤ 1 / 6)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at h
    norm_num at h
    exact h
  have hsplit : sc.T ^ (-(1 / 2) : ℝ) = sc.T ^ (-(1 / 3) : ℝ) * (sc.T ^ (1 / 6 : ℝ))⁻¹ := by
    rw [← Real.rpow_neg aux_sym_4786.le, ← Real.rpow_add aux_sym_4786]; norm_num
  have h_step_1806 : aux_decl_302 sc 1 = sc.T ^ (-(1 / 3) : ℝ) := by unfold aux_decl_302; norm_num
  have hsq : 1 ≤ √M := Real.one_le_sqrt.mpr h1
  have h_step_4308 : 0 ≤ sc.T ^ (-(1 / 3) : ℝ) := Real.rpow_nonneg aux_sym_4786.le _
  have hinv : (sc.T ^ (1 / 6 : ℝ))⁻¹ ≤ 1 / 1000 := by
    rw [inv_le_comm₀ (by positivity) (by norm_num)]; norm_num; exact aux_sym_10106
  have h_step_7688 : 116 * sc.T ^ (-(1 / 2) : ℝ) ≤ sc.T ^ (-(1 / 3) : ℝ) := by
    rw [hsplit]
    have := mul_le_mul_of_nonneg_left hinv h_step_4308
    nlinarith
  rw [h_step_1806]
  calc 2 * (M * c) + 8 * aux_sym_406 τ S ≤ 116 * sc.T ^ (-(1 / 2) : ℝ) := by
        have := Real.rpow_nonneg aux_sym_4786.le (-(1 / 2) : ℝ); linarith
    _ ≤ sc.T ^ (-(1 / 3) : ℝ) := h_step_7688
    _ ≤ sc.T ^ (-(1 / 3) : ℝ) * √M := le_mul_of_one_le_right h_step_4308 hsq

private theorem zmod_finset_le_lem_29 (hT : auxDef_12108 sc) {Q₀ Q : σ → ℕ} [∀ α, NeZero (Q₀ α)] [∀ α, NeZero (Q α)]
    (hq : ∀ α, (q α : ℝ) * sc.T ^ 4 ≤ Q α) :
    ((Finset.univ.filter fun p : (∀ α, ZMod (Q₀ α)) × (∀ α, ZMod (Q α)) × (∀ α, ZMod (q α)) =>
        zmodDef_292 (zmodDef_292 p.1 p.2.1) p.2.2 ≠ zmodDef_292 p.1 (zmodDef_292 p.2.1 p.2.2)).card : ℝ) ≤
      (Fintype.card σ * sc.T ^ (-4 : ℝ)) * (Fintype.card (∀ α, ZMod (Q₀ α)) *
        Fintype.card (∀ α, ZMod (Q α)) * Fintype.card (∀ α, ZMod (q α))) := by
  classical
  have aux_sym_4786 : (0 : ℝ) < sc.T := lt_of_lt_of_le (by positivity) hT.1
  set A : σ → Finset ((∀ α, ZMod (Q₀ α)) × (∀ α, ZMod (Q α)) × (∀ α, ZMod (q α))) := fun α =>
    Finset.univ ×ˢ ((Finset.univ.filter fun b : (∀ α, ZMod (Q α)) => Q α < (b α).val + q α) ×ˢ Finset.univ)
    with h_step_53407
  have hsub : (Finset.univ.filter fun p : (∀ α, ZMod (Q₀ α)) × (∀ α, ZMod (Q α)) × (∀ α, ZMod (q α)) =>
      zmodDef_292 (zmodDef_292 p.1 p.2.1) p.2.2 ≠ zmodDef_292 p.1 (zmodDef_292 p.2.1 p.2.2)) ⊆ Finset.univ.biUnion A := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, h_step_53407, Finset.mem_product, Finset.mem_filter]
    by_contra hcon
    have aux_sym_3246 : ∀ α, (p.2.1 α).val + q α ≤ Q α := fun α => not_lt.mp fun h => hcon ⟨α, by simp [h]⟩
    apply hp
    funext α
    have hlt : (p.2.1 α).val + (p.2.2 α).val < Q α := by
      have h1 := aux_sym_3246 α
      have h2 := ZMod.val_lt (p.2.2 α)
      omega
    have hd : (((p.2.2 α).val : ℕ) : ZMod (Q α)).val = (p.2.2 α).val := by
      rw [ZMod.val_natCast]; exact Nat.mod_eq_of_lt (by omega)
    have h1 : (p.2.1 α + (((p.2.2 α).val : ℕ) : ZMod (Q α))).val = (p.2.1 α).val + (p.2.2 α).val := by
      rw [ZMod.val_add_of_lt (by rw [hd]; exact hlt), hd]
    simp only [zmodDef_292]
    rw [h1]
    push_cast
    ring
  have hA : ∀ α, ((A α).card : ℝ) ≤ sc.T ^ (-4 : ℝ) * (Fintype.card (∀ α, ZMod (Q₀ α)) *
        Fintype.card (∀ α, ZMod (Q α)) * Fintype.card (∀ α, ZMod (q α))) := by
    intro α
    have hc := finset_card_lem_11 (Z := fun α => ZMod (Q α)) α (fun x : ZMod (Q α) => Q α < x.val + q α)
    have ht := card_le_lem_326 (Q := Q α) (m := q α)
    rw [ZMod.card] at hc
    have hc' : ((Finset.univ.filter fun b : (∀ α, ZMod (Q α)) => Q α < (b α).val + q α).card : ℝ) * Q α ≤
        q α * Fintype.card (∀ α, ZMod (Q α)) := by
      have := congrArg (fun n : ℕ => (n : ℝ)) hc
      simp only [Nat.cast_mul] at this
      rw [this]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast ht) (by positivity)
    have h_step_18664 : (0 : ℝ) < Q α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (Q α))
    have h_step_38262 : (q α : ℝ) ≤ Q α * sc.T ^ (-4 : ℝ) := by
      rw [Real.rpow_neg aux_sym_4786.le, show ((4 : ℝ)) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      rw [le_mul_inv_iff₀ (by positivity)]
      exact hq α
    have hfb : ((Finset.univ.filter fun b : (∀ α, ZMod (Q α)) => Q α < (b α).val + q α).card : ℝ) ≤
        sc.T ^ (-4 : ℝ) * Fintype.card (∀ α, ZMod (Q α)) := by
      have h3 : ((Finset.univ.filter fun b : (∀ α, ZMod (Q α)) => Q α < (b α).val + q α).card : ℝ) * Q α ≤
          (sc.T ^ (-4 : ℝ) * Fintype.card (∀ α, ZMod (Q α))) * Q α := by
        calc _ ≤ _ := hc'
          _ ≤ (Q α * sc.T ^ (-4 : ℝ)) * Fintype.card (∀ α, ZMod (Q α)) :=
            mul_le_mul_of_nonneg_right h_step_38262 (by positivity)
          _ = _ := by ring
      exact le_of_mul_le_mul_right h3 h_step_18664
    simp only [h_step_53407, Finset.card_product, Finset.card_univ, Nat.cast_mul]
    have h0 : (0 : ℝ) ≤ Fintype.card (∀ α, ZMod (Q₀ α)) := by positivity
    have h4 : (0 : ℝ) ≤ Fintype.card (∀ α, ZMod (q α)) := by positivity
    calc (Fintype.card (∀ α, ZMod (Q₀ α)) : ℝ) *
          (((Finset.univ.filter fun b : (∀ α, ZMod (Q α)) => Q α < (b α).val + q α).card : ℝ) *
            Fintype.card (∀ α, ZMod (q α)))
        ≤ (Fintype.card (∀ α, ZMod (Q₀ α)) : ℝ) *
          ((sc.T ^ (-4 : ℝ) * Fintype.card (∀ α, ZMod (Q α))) * Fintype.card (∀ α, ZMod (q α))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hfb h4) h0
      _ = _ := by ring
  calc _ ≤ ((Finset.univ.biUnion A).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
    _ ≤ ∑ α, ((A α).card : ℝ) := by exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ _α : σ, sc.T ^ (-4 : ℝ) * (Fintype.card (∀ α, ZMod (Q₀ α)) *
        Fintype.card (∀ α, ZMod (Q α)) * Fintype.card (∀ α, ZMod (q α))) := Finset.sum_le_sum fun α _ => hA α
    _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]; ring

theorem card_of_zmod_log_lem_2 (hT : auxDef_12108 sc) (hσ : (Fintype.card σ : ℝ) ≤ 2 * sc.T ^ (1 / 1000 : ℝ)) (y : AuxStruct302 w (∀ α, ZMod (q α))) {Q₀ Q : σ → ℕ} [∀ α, NeZero (Q₀ α)]
    [∀ α, NeZero (Q α)] (h_step_183 : ∀ α, Real.log (Q₀ α) ≤ sc.T ^ (1 / 1000 : ℝ)) (J₀ : ∀ α, w.AuxNs3805 sc (Q₀ α) (p α))
    (h₀ : Le zmodDef_292 (AuxStruct302.aux_decl_151 fun α => (J₀ α).toAuxStruct96.toAuxStruct302) y (δ * √(Fintype.card σ)))
    (hq : ∀ α, (q α : ℝ) * sc.T ^ 4 ≤ Q α) (hQ : ∀ α, (Q α : ℝ) * sc.T ^ 4 ≤ Q₀ α)
    (J : ∀ α, w.AuxNs3805 sc (Q α) (p α)) :
    Le zmodDef_292 (AuxStruct302.aux_decl_151 fun α => (J α).toAuxStruct96.toAuxStruct302) y ((δ + 2 * aux_decl_302 sc 1) * √(Fintype.card σ)) := by
  classical
  have hj := aux_sym_10207.MeasureZmodNs65.zmod_lem_119 (Q₀ := Q₀) (Q := Q)
  have hMod := MeasureZmodNs27.card_of_log_nnreal_lem_13 hT hσ h_step_183 J₀ (le_refl (∑ α, Real.log (Q₀ α)))
  have hn := aux_sym_10207.MeasureZmodNs65.card_of_log_nnreal_lem_7 hT hQ h_step_183 J₀ J
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have h_step_13602 : (0 : ℝ) ≤ Fintype.card σ * sc.T ^ (-4 : ℝ) := by positivity
  have hτ₁ : (Fintype.card σ : ℝ) * sc.T ^ (-4 : ℝ) ≤ 1 := by
    have h_step_19614 : (0 : ℝ) < sc.T := by linarith
    have h_step_53569 : 2 * sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
      have := LogNnrealNs4.aux_le_lem_3718 hT
      have := Real.rpow_nonneg h_step_19614.le (1 / 1000 : ℝ)
      linarith
    calc (Fintype.card σ : ℝ) * sc.T ^ (-4 : ℝ) ≤ sc.T * sc.T ^ (-4 : ℝ) :=
          mul_le_mul_of_nonneg_right (hσ.trans h_step_53569) (by positivity)
      _ = sc.T ^ (1 + -4 : ℝ) := by rw [Real.rpow_add h_step_19614, Real.rpow_one]
      _ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos aux_sym_9572 (by norm_num)
  have hτ : ((Finset.univ.filter fun p : (∀ α, ZMod (Q₀ α)) × (∀ α, ZMod (Q α)) × (∀ α, ZMod (q α)) =>
        zmodDef_292 (zmodDef_292 p.1 p.2.1) p.2.2 ≠ zmodDef_292 p.1 (zmodDef_292 p.2.1 p.2.2)).card : ℝ) ≤
      (Fintype.card σ * sc.T ^ (-4 : ℝ)) * (Fintype.card (∀ α, ZMod (Q₀ α)) *
        Fintype.card (∀ α, ZMod (Q α)) * Fintype.card (∀ α, ZMod (q α))) :=
    zmod_finset_le_lem_29 hT hq
  have key := AuxNs207.aux_lem_32676 (aux_sym_7418 := ∀ α, ZMod (Q₀ α)) (Γ := ∀ α, ZMod (Q₀ α)) (Γ' := ∀ α, ZMod (Q α))
    (Δ := ∀ α, ZMod (q α)) (act := fun b d => zmodDef_292 b d) (act' := fun b d => zmodDef_292 b d)
    (j := fun a => zmodDef_292 a.1 a.2) (ξ := AuxStruct302.aux_decl_151 fun α => (J₀ α).toAuxStruct96.toAuxStruct302)
    (aux_sym_444 := AuxStruct302.aux_decl_151 fun α => (J α).toAuxStruct96.toAuxStruct302) (y := y)
    (fun d => aux_bijective_lem_11 d) hj 1 hn hMod h_step_13602 hτ₁ (by convert hτ) h₀
  refine aux_lem_29511 key ?_
  have hM1 : (Fintype.card σ : ℝ) = 0 ∨ 1 ≤ (Fintype.card σ : ℝ) := by
    rcases Nat.eq_zero_or_pos (Fintype.card σ) with h | h
    · left; simp [h]
    · right; exact_mod_cast h
  have hS0 : (0 : ℝ) ≤ ∑ α, Real.log (Q₀ α) := Finset.sum_nonneg fun α _ =>
    Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne (Q₀ α)))
  have hS : ∑ α, Real.log (Q₀ α) ≤ (Fintype.card σ : ℝ) * sc.T ^ (1 / 1000 : ℝ) := by
    calc ∑ α, Real.log (Q₀ α) ≤ ∑ _α : σ, sc.T ^ (1 / 1000 : ℝ) := Finset.sum_le_sum fun α _ => h_step_183 α
      _ = (Fintype.card σ : ℝ) * sc.T ^ (1 / 1000 : ℝ) := by
        simp [Finset.sum_const, nsmul_eq_mul]
  have aux_sym_4786 : (0 : ℝ) < sc.T := by linarith
  set v := sc.T⁻¹ with aux_sym_6589
  have aux_sym_10642 : 0 < v := inv_pos.mpr aux_sym_4786
  have h_step_37996 : v * sc.T = 1 := inv_mul_cancel₀ aux_sym_4786.ne'
  have hv1 : v ≤ 1 / 100 := by
    rw [aux_sym_6589, one_div]; exact inv_anti₀ (by norm_num) sc.aux_sym_5686
  have aux_sym_2708 : (sc.T ^ 4)⁻¹ = v ^ 4 := by rw [aux_sym_6589, inv_pow]
  have h_step_28715 : sc.τ ≤ v ^ 4 := by
    have h2 : sc.e / sc.T ≤ v := by
      rw [div_eq_mul_inv, ← aux_sym_6589]
      have := sc.aux_sym_2272
      calc sc.e * v ≤ 1 * v := mul_le_mul_of_nonneg_right (this.trans (by
            rw [one_div]; exact inv_le_one_of_one_le₀ aux_sym_9572)) aux_sym_10642.le
        _ = v := one_mul v
    exact sc.fld_2523.trans (pow_le_pow_left₀ (div_nonneg sc.aux_sym_1729.le aux_sym_4786.le) h2 4)
  have hf : aux_sym_2300 (2 * (sc.T ^ 4)⁻¹ + sc.τ) sc.T ≤ 3 * (2 * v) := by
    rw [aux_sym_2708]
    have hx0 : 0 ≤ 2 * v ^ 4 + sc.τ := by have := sc.aux_sym_3445; positivity
    have hx3 : 2 * v ^ 4 + sc.τ ≤ 3 * v ^ 4 := by linarith
    have h_step_4784 : v ^ 4 ≤ v ^ 2 * (1 / 100) ^ 2 := by
      rw [show v ^ 4 = v ^ 2 * v ^ 2 by ring]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ aux_sym_10642.le hv1 2) (by positivity)
    apply aux_le_lem_1205 hx0 (by positivity)
    · nlinarith
    · nlinarith
    · have hs : √(2 * v ^ 4 + sc.τ) * sc.T ≤ 1 := by
        have hle : 2 * v ^ 4 + sc.τ ≤ v ^ 2 := by nlinarith
        have h1 : √(2 * v ^ 4 + sc.τ) ≤ v := by
          calc √(2 * v ^ 4 + sc.τ) ≤ √(v ^ 2) := Real.sqrt_le_sqrt hle
            _ = v := Real.sqrt_sq aux_sym_10642.le
        calc √(2 * v ^ 4 + sc.τ) * sc.T ≤ v * sc.T := mul_le_mul_of_nonneg_right h1 aux_sym_4786.le
          _ = 1 := h_step_37996
      calc (2 * v ^ 4 + sc.τ) * sc.T = √(2 * v ^ 4 + sc.τ) * (√(2 * v ^ 4 + sc.τ) * sc.T) := by
            rw [← mul_assoc, Real.mul_self_sqrt hx0]
        _ ≤ √(2 * v ^ 4 + sc.τ) * 1 := mul_le_mul_of_nonneg_left hs (Real.sqrt_nonneg _)
        _ = √(2 * v ^ 4 + sc.τ) := mul_one _
  have he : 50 * sc.e ≤ v := by
    have h_step_41701 : sc.T ^ (-20 : ℝ) ≤ sc.T ^ (-2 : ℝ) := Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
    have h2 : sc.T ^ (-2 : ℝ) = v ^ 2 := by
      rw [Real.rpow_neg aux_sym_4786.le, aux_sym_6589, inv_pow]; norm_cast
    have : v ^ 2 ≤ v * (1 / 100) := by
      rw [sq]; exact mul_le_mul_of_nonneg_left hv1 aux_sym_10642.le
    linarith [hT.2.2]
  have hc0 : (0 : ℝ) ≤ 50 * sc.e + 4 * aux_sym_2300 (2 * (sc.T ^ 4)⁻¹ + sc.τ) sc.T := by
    have := sc.aux_sym_1729; unfold aux_sym_2300; positivity
  have hc : 50 * sc.e + 4 * aux_sym_2300 (2 * (sc.T ^ 4)⁻¹ + sc.τ) sc.T ≤ 25 / sc.T := by
    rw [div_eq_mul_inv, ← aux_sym_6589]; linarith
  have hb := aux_le_lem_9939 hT hM1 hσ hS0 hS hc0 hc
  have aux_sym_4200 : (δ + 2 * aux_decl_302 sc 1) * √(Fintype.card σ : ℝ) =
      δ * √(Fintype.card σ : ℝ) + aux_decl_302 sc 1 * √(Fintype.card σ : ℝ) + aux_decl_302 sc 1 * √(Fintype.card σ : ℝ) := by ring
  rw [aux_sym_4200]
  linarith

end aux_sym_10207.aux_sym_7357.MeasureZmodNs136
