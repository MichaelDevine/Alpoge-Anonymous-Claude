module
public import Proofs.Measure.MeasureExpLogDefs
public import Proofs.Measure.MeasureZmodFilter46
public import Proofs.Measure.MeasureZmodLog14
public import Proofs.ZMod.ZmodNnrealFinsetEqZero
public import Proofs.Measure.MeasureZmodDistLe13
public import Proofs.Measure.MeasurableMeasureIntegrableEq28
public import Proofs.Measure.MeasurableMeasureZmod49
public import Proofs.Measure.MeasureZmodFilter11

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs200.AuxNs6849.AuxNs3795

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.AuxNs829 aux_sym_10207.AuxNs200

private theorem eq_of_nnreal_lem_329 {w : aux_sym_9833.AuxNs1686} {Γ : Type} [Fintype Γ] (c : ℝ≥0) (y : AuxStruct302 w Γ) :
    aux_sym_1607 (AuxStruct302.smul c y) = c * aux_sym_1607 y := by
  unfold aux_sym_1607
  split_ifs with h
  · exact aux_eq_lem_14871 _ _
  · simp

private theorem aux_le_lem_2311 {w : aux_sym_9833.AuxNs1686} {Γ : Type} [Fintype Γ] (y : AuxStruct302 w Γ) : 0 ≤ aux_sym_1607 y := by
  unfold aux_sym_1607
  split_ifs
  · exact aux_sym_6881 _
  · exact le_refl _

private theorem card_sum_le_of_nnreal_lem_8 {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {σ : Type} [Fintype σ] [DecidableEq σ] {q : ℕ}
    [NeZero q] {a : σ → ℕ → ℝ → ℝ≥0} (ζ : ∀ x, ZmodDistLogStruct2 w sc q (a x)) (hζ : ∀ x, aux_sym_7357.ZmodNnrealStruct (ζ x)) :
    aux_sym_1607 (AuxStruct302.aux_decl_151 fun x => (ζ x).toAuxStruct302) ^ 2 ≤
      ∑ x, integralNnrealFinsetDef sc.n (a x) (a x) + (Fintype.card σ : ℝ) / sc.T := by
  have hT : (0 : ℝ) < sc.T := by linarith [sc.aux_sym_5686]
  have h_step_12408 : 0 ≤ ∑ x, integralNnrealFinsetDef sc.n (a x) (a x) + (Fintype.card σ : ℝ) / sc.T :=
    add_nonneg (Finset.sum_nonneg fun x _ => le_of_nnreal_lem_14 _ _ _) (div_nonneg (Nat.cast_nonneg _) hT.le)
  unfold aux_sym_1607
  split_ifs with h
  · obtain ⟨hU, hI⟩ := (aux_iff_lem_1763 (E := fun x o => h.choose o x)).mp h.choose_spec
    have hx : ∀ x, ((ζ x).toAuxStruct302.Y fun o => h.choose o x).aux_sym_181 = 0 ∧
        aux_sym_34 (fun o => h.choose o x) ((ζ x).toAuxStruct302.Y fun o => h.choose o x) :=
      fun x => ⟨(ζ x).toAuxStruct302.mean _ (hU x), (ζ x).toAuxStruct302.fix _ (hU x)⟩
    obtain ⟨-, hn, -⟩ := aux_sym_2044 hI hx hx
    have hper : ∀ x, aux_sym_2804 ((ζ x).toAuxStruct302.Y fun o => h.choose o x) ^ 2 ≤ integralNnrealFinsetDef sc.n (a x) (a x) + 1 / sc.T :=
      fun x => by
        have := (hζ x).aux_sym_9005 _ (hU x)
        linarith [(abs_le.mp this).2]
    show aux_sym_2804 (aux_sym_4518 Finset.univ fun x => (ζ x).toAuxStruct302.Y fun o => h.choose o x) ^ 2 ≤ _
    rw [hn]
    calc ∑ x, aux_sym_2804 ((ζ x).toAuxStruct302.Y fun o => h.choose o x) ^ 2
        ≤ ∑ x, (integralNnrealFinsetDef sc.n (a x) (a x) + 1 / sc.T) := Finset.sum_le_sum fun x _ => hper x
      _ = ∑ x, integralNnrealFinsetDef sc.n (a x) (a x) + (Fintype.card σ : ℝ) / sc.T := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          ring
  · simpa using h_step_12408

theorem card_sum_le_lem_24 {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ]
    [DecidableEq Φ] {k₀ : ℤ} {q₁ aux_sym_4692 : ℕ} [NeZero q₁] [NeZero aux_sym_4692]
    (ζ : ∀ x : aux_sym_4585 Φ β r, ZmodDistLogStruct2 w sc q₁ ((auxDef_11121 (β := β) h η k₀ x).aux_sym_3831 h η)) (hζ : ∀ x, aux_sym_7357.ZmodNnrealStruct (ζ x))
    (v : Fin 3) (Z : aux_sym_1797 → aux_sym_5838.Box fun _ : aux_sym_4585 Φ β r => aux_sym_4692) (aux_sym_5944 : AuxNs2909 Z) :
    aux_sym_2804 ((aux_sym_9018 (some (auxDef_8627 v)) aux_sym_4692 (AuxStruct302.aux_decl_151 fun x => (ζ x).toAuxStruct302)).Y Z) ^ 2 ≤
      ∑ x : aux_sym_4585 Φ β r, integralNnrealFinsetDef sc.n ((auxDef_11121 (β := β) h η k₀ x).aux_sym_3831 h η) ((auxDef_11121 (β := β) h η k₀ x).aux_sym_3831 h η) +
        (Fintype.card (aux_sym_4585 Φ β r) : ℝ) / sc.T := by
  rw [← aux_eq_lem_14495 _ Z aux_sym_5944]
  set P := AuxStruct302.aux_decl_151 fun x => (ζ x).toAuxStruct302 with hP
  have hle : aux_sym_1607 (aux_sym_9018 (β := β) (some (auxDef_8627 v)) aux_sym_4692 P) ≤ aux_sym_1607 P := by
    unfold aux_sym_9018
    rw [eq_of_nnreal_lem_329]
    have h1 := aux_sym_86.le_of_zmod_nnreal_lem_15 (q' := fun _ : aux_sym_4585 Φ β r => aux_sym_4692) (some (auxDef_8627 v)) (2 * r : ℝ≥0)
      (AuxStruct302.smul (aux_sym_3513 β r : ℝ≥0) P)
    rw [eq_of_nnreal_lem_329] at h1
    by_cases hρ : (aux_sym_3513 β r : ℝ≥0) = 0
    · rw [hρ, inv_zero, NNReal.coe_zero, zero_mul]
      exact aux_le_lem_2311 _
    · calc ((aux_sym_3513 β r : ℝ≥0)⁻¹ : ℝ≥0) * aux_sym_1607 _ ≤ ((aux_sym_3513 β r : ℝ≥0)⁻¹ : ℝ≥0) * ((aux_sym_3513 β r : ℝ≥0) * aux_sym_1607 P) :=
            mul_le_mul_of_nonneg_left h1 (NNReal.coe_nonneg _)
        _ = aux_sym_1607 P := by
            rw [← mul_assoc, NNReal.coe_inv, inv_mul_cancel₀ (by exact_mod_cast hρ), one_mul]
  have h0 := aux_le_lem_2311 (aux_sym_9018 (β := β) (some (auxDef_8627 v)) aux_sym_4692 P)
  calc aux_sym_1607 (aux_sym_9018 (some (auxDef_8627 v)) aux_sym_4692 P) ^ 2 ≤ aux_sym_1607 P ^ 2 := pow_le_pow_left₀ h0 hle 2
    _ ≤ _ := card_sum_le_of_nnreal_lem_8 ζ hζ

def logSqrtSumDef : Prop :=
  ∃ c : ℕ, ∃ C : ℝ, ∀ {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {k₀ : ℤ}
    {Θ z lo U h_step_38513 US zc : ℝ} {aux_sym_3342 Q q₁ aux_sym_4692 : ℕ} [NeZero aux_sym_3342] [NeZero Q] [NeZero q₁] [NeZero aux_sym_4692],
    aux_sym_25 h η β r k₀ → AuxNs1240 c Θ w sc h η β r Φ k₀ z lo U h_step_38513 US zc 0 0 0 0 0 →
    4 ^ aux_sym_637 β r * (aux_sym_637 β r + 1) * sc.T ^ 10 * Q ≤ aux_sym_3342 → 4 ^ aux_sym_637 β r * (aux_sym_637 β r + 1) * sc.T ^ 10 * aux_sym_4692 ≤ q₁ →
    sc.T ^ C * aux_sym_4692 ≤ Q → 10 * sc.Y ^ sc.n * sc.T ^ 2 ≤ sc.τ * Q → h_step_38513 ≤ Real.log aux_sym_3342 → Real.log aux_sym_3342 ≤ US → zc ≤ Real.log q₁ → zc ≤ Real.log aux_sym_4692 → h_step_38513 ≤ Real.log Q → Real.log q₁ ≤ z →
    ∀ J : ∀ x : aux_sym_4585 Φ β r, w.AuxNs3805 sc aux_sym_3342 ((auxDef_11121 (β := β) h η k₀ x).aux_sym_3831 h η),
        ∀ (v : Fin 3) (B' : aux_sym_1797 → aux_sym_5838.Box fun _ : aux_sym_4585 Φ β r => Q) (Z : aux_sym_1797 → aux_sym_5838.Box fun _ : aux_sym_4585 Φ β r => aux_sym_4692),
          AuxNs2909 (fun o => (B' o, Z o)) →
            Real.sqrt (∑ x : aux_sym_4585 Φ β r, integralNnrealFinsetDef sc.n ((auxDef_11121 (β := β) h η k₀ x).aux_sym_3831 h η) ((auxDef_11121 (β := β) h η k₀ x).aux_sym_3831 h η)) - C * aux_sym_7357.aux_decl_302 sc 5 ≤ aux_sym_2804 ((aux_sym_9018 (some (auxDef_8627 v)) Q (AuxStruct302.aux_decl_151 fun x => (J x).toAuxStruct96.toAuxStruct302)).Y (fun o => zmodDef_292 (B' o) (Z o)))

theorem le_of_nnreal_lem_127 (n : ℕ) (a b : ℕ → ℝ → ℝ≥0) : 0 ≤ integralNnrealFinsetDef n a b := by
  unfold integralNnrealFinsetDef
  exact Finset.sum_nonneg fun m _ => MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun μ hμ =>
    div_nonneg (mul_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)) (le_of_lt hμ)

theorem aux_le_lem_9011 {s e x : ℝ} (hs : 0 ≤ s) (he : 0 ≤ e) (h : s - e ≤ x) :
    s ^ 2 - 2 * s * e ≤ x ^ 2 := by
  rcases le_or_gt e s with aux_sym_2136 | aux_sym_2136
  · have h0 : 0 ≤ s - e := by linarith
    have h1 : (s - e) ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ h0 h 2
    nlinarith
  · nlinarith

theorem aux_le_lem_7263 {Θ T : ℝ} {c : ℕ} (hT : 1 ≤ T) (hc : 729 ≤ c) (hΘ : Θ ^ c ≤ T) :
    Θ ≤ T ^ (1 / 729 : ℝ) := by
  rcases le_or_gt Θ 1 with h1 | h1
  · exact h1.trans (Real.one_le_rpow hT (by norm_num))
  · have h_step_22734 : Θ ^ (729 : ℕ) ≤ T := (pow_le_pow_right₀ h1.le hc).trans hΘ
    have h_step_23845 : 0 ≤ Θ := by linarith
    calc Θ = (Θ ^ (729 : ℕ)) ^ (1 / 729 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul h_step_23845]; norm_num
      _ ≤ T ^ (1 / 729 : ℝ) := Real.rpow_le_rpow (by positivity) h_step_22734 (by norm_num)

theorem aux_le_lem_4559 {Θ : ℝ} {sc : AuxStruct286} {c : ℕ} (hc : 729 ≤ c) (hΘ : Θ ^ c ≤ sc.T) :
    Θ * aux_sym_7357.aux_decl_302 sc 5 ≤ aux_sym_7357.aux_decl_302 sc 6 ^ 2 := by
  have hT : (1 : ℝ) ≤ sc.T := by linarith [sc.aux_sym_5686]
  have aux_sym_4786 : (0 : ℝ) < sc.T := by linarith
  have h1 := aux_le_lem_7263 hT hc hΘ
  unfold aux_sym_7357.aux_decl_302
  have e : (sc.T ^ (-((1 / 3 : ℝ) ^ 6))) ^ 2 = sc.T ^ ((1 / 729 : ℝ) + -((1 / 3 : ℝ) ^ 5)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul aux_sym_4786.le]; norm_num
  rw [e, Real.rpow_add aux_sym_4786]
  exact mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg aux_sym_4786.le _)

def logCardSumDef_4 : Prop :=
  ∃ c : ℕ, ∃ C : ℝ, ∀ {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {k₀ : ℤ}
    {Θ z lo U h_step_38513 US zc : ℝ} {aux_sym_3342 Q q₁ aux_sym_4692 : ℕ} [NeZero aux_sym_3342] [NeZero Q] [NeZero q₁] [NeZero aux_sym_4692],
    aux_sym_25 h η β r k₀ → AuxNs1240 c Θ w sc h η β r Φ k₀ z lo U h_step_38513 US zc 0 0 0 0 0 →
    4 ^ aux_sym_637 β r * (aux_sym_637 β r + 1) * sc.T ^ 10 * Q ≤ aux_sym_3342 → 4 ^ aux_sym_637 β r * (aux_sym_637 β r + 1) * sc.T ^ 10 * aux_sym_4692 ≤ q₁ →
    sc.T ^ C * aux_sym_4692 ≤ Q → 10 * sc.Y ^ sc.n * sc.T ^ 2 ≤ sc.τ * Q → h_step_38513 ≤ Real.log aux_sym_3342 → Real.log aux_sym_3342 ≤ US → zc ≤ Real.log q₁ → zc ≤ Real.log aux_sym_4692 → h_step_38513 ≤ Real.log Q → Real.log q₁ ≤ z →
    ∀ J : ∀ x : aux_sym_4585 Φ β r, w.AuxNs3805 sc aux_sym_3342 ((auxDef_11121 (β := β) h η k₀ x).aux_sym_3831 h η),
        ∀ (v : Fin 3) (B' : aux_sym_1797 → aux_sym_5838.Box fun _ : aux_sym_4585 Φ β r => Q) (Z : aux_sym_1797 → aux_sym_5838.Box fun _ : aux_sym_4585 Φ β r => aux_sym_4692),
          AuxNs2909 (fun o => (B' o, Z o)) →
            (∑ x : aux_sym_4585 Φ β r, integralNnrealFinsetDef sc.n ((auxDef_11121 (β := β) h η k₀ x).aux_sym_3831 h η) ((auxDef_11121 (β := β) h η k₀ x).aux_sym_3831 h η)) - C * aux_sym_7357.aux_decl_302 sc 6 ^ 2 * (Fintype.card (aux_sym_4585 Φ β r) : ℝ) ≤ aux_sym_2804 ((aux_sym_9018 (some (auxDef_8627 v)) Q (AuxStruct302.aux_decl_151 fun x => (J x).toAuxStruct96.toAuxStruct302)).Y (fun o => zmodDef_292 (B' o) (Z o))) ^ 2

theorem card_sum_le_lem_11 {c : ℕ} {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ]
    {k₀ : ℤ} {Θ z lo U h_step_38513 US zc : ℝ} {aux_sym_3342 : ℕ} [NeZero aux_sym_3342]
    (hR : AuxNs1240 c Θ w sc h η β r Φ k₀ z lo U h_step_38513 US zc 0 0 0 0 0)
    (J : ∀ x : aux_sym_4585 Φ β r, w.AuxNs3805 sc aux_sym_3342 ((auxDef_11121 (β := β) h η k₀ x).aux_sym_3831 h η)) :
    (∑ x : aux_sym_4585 Φ β r, integralNnrealFinsetDef sc.n ((auxDef_11121 (β := β) h η k₀ x).aux_sym_3831 h η) ((auxDef_11121 (β := β) h η k₀ x).aux_sym_3831 h η)) ≤ Θ * (Fintype.card (aux_sym_4585 Φ β r) : ℝ) := by
  obtain ⟨X, Y, hXY, -⟩ := aux_sym_9833.AuxNs4253.aux_exists_lem_75 aux_sym_3342 aux_sym_3342
  have hX : AuxNs2909 X := aux_sym_4249.aux_sym_1256.AuxNs2909.aux_decl_90 hXY
  calc (∑ x : aux_sym_4585 Φ β r, integralNnrealFinsetDef sc.n ((auxDef_11121 (β := β) h η k₀ x).aux_sym_3831 h η) ((auxDef_11121 (β := β) h η k₀ x).aux_sym_3831 h η)) ≤ ∑ _x : aux_sym_4585 Φ β r, Θ :=
        Finset.sum_le_sum fun x _ => (aux_sym_10207.aux_sym_7357.MeasurableMeasureNs100.log_le_of_zmod_nnreal_lem_2 (J x) hX).trans hR.env.log_fld_55
    _ = Θ * (Fintype.card (aux_sym_4585 Φ β r) : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]; rfl

theorem aux_lem_6363 (h₁ : logSqrtSumDef) : logCardSumDef_4 := by
  obtain ⟨c₁, C₁, h₁⟩ := h₁
  set K : ℝ := 4 * |C₁| with hK
  refine ⟨max c₁ 729, max C₁ K, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U h_step_38513 US zc aux_sym_3342 Q q₁ aux_sym_4692 _ _ _ _ hN hR h_step_31429 hq₁ hQ hY hl₁ hl₂ h_step_894 h_step_52479 h_step_214 h_step_10529
    J v B' Z hU
  have hR₁ := hR.mono (le_max_left c₁ 729)
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith [sc.aux_sym_5686]
  have hQ₁ : sc.T ^ C₁ * (aux_sym_4692 : ℝ) ≤ Q :=
    le_trans (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (le_max_left _ _))
      (Nat.cast_nonneg _)) hQ
  have hA := h₁ hN hR₁ h_step_31429 hq₁ hQ₁ hY hl₁ hl₂ h_step_894 h_step_52479 h_step_214 h_step_10529 J v B' Z hU
  have hB := card_sum_le_lem_11 hR J
  set N : ℝ := (∑ x : aux_sym_4585 Φ β r, integralNnrealFinsetDef sc.n ((auxDef_11121 (β := β) h η k₀ x).aux_sym_3831 h η) ((auxDef_11121 (β := β) h η k₀ x).aux_sym_3831 h η)) with h_step_50861
  set x : ℝ := aux_sym_2804 ((aux_sym_9018 (some (auxDef_8627 v)) Q (AuxStruct302.aux_decl_151 fun x => (J x).toAuxStruct96.toAuxStruct302)).Y (fun o => zmodDef_292 (B' o) (Z o))) with h_step_5469
  set M : ℝ := (Fintype.card (aux_sym_4585 Φ β r) : ℝ) with hM
  have aux_sym_7333 : 0 ≤ M := Nat.cast_nonneg _
  have h_step_23845 : 0 ≤ Θ := le_trans (Nat.cast_nonneg _) hR.fld_2346
  have h_step_18935 : 0 ≤ aux_sym_7357.aux_decl_302 sc 5 := by unfold aux_sym_7357.aux_decl_302; exact Real.rpow_nonneg (by linarith) _
  have h_step_24773 : 0 ≤ aux_sym_7357.aux_decl_302 sc 6 ^ 2 := sq_nonneg _
  have h_step_15447 : Θ * aux_sym_7357.aux_decl_302 sc 5 ≤ aux_sym_7357.aux_decl_302 sc 6 ^ 2 :=
    aux_le_lem_4559 (le_max_right _ _) hR.env.fld_1300
  have h_step_1224 : aux_sym_7357.aux_decl_302 sc 5 ≤ aux_sym_7357.aux_decl_302 sc 6 ^ 2 := by
    have := aux_le_lem_4559 (Θ := 1) (sc := sc) (c := 729) le_rfl (by rw [one_pow]; exact aux_sym_9572)
    simpa using this
  have aux_sym_6804 : 0 ≤ N := by
    rw [h_step_50861]; exact Finset.sum_nonneg fun _ _ => le_of_nnreal_lem_127 _ _ _
  have hs := aux_le_lem_9011 (Real.sqrt_nonneg N) (mul_nonneg (abs_nonneg C₁) h_step_18935)
    (le_trans (by nlinarith [le_abs_self C₁, Real.sqrt_nonneg N]) hA)
  rw [Real.sq_sqrt aux_sym_6804] at hs
  have hsN : Real.sqrt N ≤ (1 + Θ) * M := by
    rw [Real.sqrt_le_left (by positivity)]
    rcases Nat.eq_zero_or_pos (Fintype.card (aux_sym_4585 Φ β r)) with h0 | h0
    · have : M = 0 := by rw [hM, h0]; simp
      rw [this] at hB ⊢; nlinarith
    · have h1 : (1 : ℝ) ≤ M := by rw [hM]; exact_mod_cast h0
      nlinarith
  have h_step_2030 : 2 * Real.sqrt N * (|C₁| * aux_sym_7357.aux_decl_302 sc 5) ≤ K * aux_sym_7357.aux_decl_302 sc 6 ^ 2 * M := by
    have h3 : 2 * Real.sqrt N * (|C₁| * aux_sym_7357.aux_decl_302 sc 5) ≤ 2 * ((1 + Θ) * M) * (|C₁| * aux_sym_7357.aux_decl_302 sc 5) :=
      mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (abs_nonneg _) h_step_18935)
    have h4 : 2 * ((1 + Θ) * M) * (|C₁| * aux_sym_7357.aux_decl_302 sc 5) =
        2 * |C₁| * M * (aux_sym_7357.aux_decl_302 sc 5 + Θ * aux_sym_7357.aux_decl_302 sc 5) := by ring
    have h5 : 2 * |C₁| * M * (aux_sym_7357.aux_decl_302 sc 5 + Θ * aux_sym_7357.aux_decl_302 sc 5) ≤ 2 * |C₁| * M * (2 * aux_sym_7357.aux_decl_302 sc 6 ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have aux_sym_10106 : 2 * |C₁| * M * (2 * aux_sym_7357.aux_decl_302 sc 6 ^ 2) = K * aux_sym_7357.aux_decl_302 sc 6 ^ 2 * M := by rw [hK]; ring
    linarith
  have hfin : K * aux_sym_7357.aux_decl_302 sc 6 ^ 2 * M ≤ max C₁ K * aux_sym_7357.aux_decl_302 sc 6 ^ 2 * M :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) h_step_24773) aux_sym_7333
  linarith

end aux_sym_10207.AuxNs200.AuxNs6849.AuxNs3795
