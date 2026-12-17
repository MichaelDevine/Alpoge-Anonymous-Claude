module

public import Proofs.Measure.MeasureZmodFilterDefs3
public import Proofs.Measure.MeasureDistSqrtLe
public import Proofs.Measure.MeasureZmodPrimeLe45
public import Proofs.Measure.MeasureZmodFilterLe17
public import Proofs.Metric.ZmodDistLog2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.Filter.AuxNs3637

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs829 aux_sym_10207.Filter

theorem sqrt_le_lem_38 {T h : ℝ} (hT : 1 ≤ T) (hh : Real.sqrt h ≤ T) :
    (T ^ 3)⁻¹ + Real.sqrt (2 * (T ^ 3)⁻¹ + 2 * (T ^ 3)⁻¹ * Real.sqrt h) ≤ 3 / T := by
  have aux_sym_4786 : 0 < T := by linarith
  set t : ℝ := (T ^ 3)⁻¹ with ht
  have aux_sym_9449 : 0 ≤ t := by positivity
  have htT : t * T = (T ^ 2)⁻¹ := by
    rw [ht, show T ^ 3 = T ^ 2 * T by ring, mul_inv, mul_assoc, inv_mul_cancel₀ aux_sym_4786.ne', mul_one]
  have h1 : t * Real.sqrt h ≤ t * T := mul_le_mul_of_nonneg_left hh aux_sym_9449
  have h2 : t * 1 ≤ t * T := mul_le_mul_of_nonneg_left hT aux_sym_9449
  have h4 : (2 / T) ^ 2 = 4 * (t * T) := by rw [htT]; ring
  have hsq : 2 * t + 2 * t * Real.sqrt h ≤ (2 / T) ^ 2 := by rw [h4]; nlinarith
  have hs : Real.sqrt (2 * t + 2 * t * Real.sqrt h) ≤ 2 / T :=
    calc Real.sqrt (2 * t + 2 * t * Real.sqrt h) ≤ Real.sqrt ((2 / T) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = 2 / T := Real.sqrt_sq (by positivity)
  have h_step_37723 : t ≤ 1 / T := by
    rw [ht, one_div]
    have h3 : T ≤ T ^ 3 :=
      calc T = T * 1 := (mul_one T).symm
        _ ≤ T * T ^ 2 := mul_le_mul_of_nonneg_left (one_le_pow₀ hT) aux_sym_4786.le
        _ = T ^ 3 := by ring
    exact inv_anti₀ aux_sym_4786 h3
  calc t + Real.sqrt (2 * t + 2 * t * Real.sqrt h) ≤ 1 / T + 2 / T := add_le_add h_step_37723 hs
    _ = 3 / T := by ring

theorem aux_le_lem_2415 (sc : AuxStruct286) (hT : (100 : ℝ) ≤ sc.T) : 6 / sc.T ≤ aux_sym_7357.aux_decl_302 sc 4 := by
  have aux_sym_4786 : 0 < sc.T := by linarith
  have aux_sym_9572 : 1 ≤ sc.T := by linarith
  show 6 / sc.T ≤ sc.T ^ (-((1 / 3 : ℝ) ^ 4))
  rw [show ((1 / 3 : ℝ) ^ 4) = 1 / 81 by norm_num]
  have h_step_40367 : (100 : ℝ) ^ (1 / 2 : ℝ) = 10 := by
    rw [← Real.sqrt_eq_rpow, show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h_step_42554 : (10 : ℝ) ≤ sc.T ^ (1 / 2 : ℝ) := by
    rw [← h_step_40367]
    exact Real.rpow_le_rpow (by norm_num) hT (by norm_num)
  have h80 : sc.T ^ (1 / 2 : ℝ) ≤ sc.T ^ (80 / 81 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
  have hsplit : sc.T ^ (80 / 81 : ℝ) = sc.T * sc.T ^ (-(1 / 81 : ℝ)) := by
    rw [show (80 / 81 : ℝ) = 1 + -(1 / 81) by norm_num, Real.rpow_add aux_sym_4786, Real.rpow_one]
  rw [div_le_iff₀ aux_sym_4786, mul_comm, ← hsplit]
  linarith

theorem le_of_log_lem_60 {κ m : ℕ} (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)] {T : ℝ}
    (hQ : ∀ i, Real.log (Q i) ≤ T) {B : aux_sym_1797 → aux_sym_2880 (κ := κ) Q} (hB : Loc B) :
    H B ≤ (κ * (m + 1) : ℝ) * T := by
  classical
  refine (aux_sym_9833.log_card_le_lem_38 hB).trans ?_
  rw [Fintype.card_pi]
  simp only [ZMod.card]
  rw [Nat.cast_prod, Real.log_prod (fun α _ => by exact_mod_cast (NeZero.ne (Q α.2)))]
  calc ∑ α : AuxStruct196 κ m, Real.log (Q α.2) ≤ ∑ _α : AuxStruct196 κ m, T := Finset.sum_le_sum fun α _ => hQ α.2
    _ = (κ * (m + 1) : ℝ) * T := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
        nsmul_eq_mul]
      push_cast
      ring

theorem of_zmod_finset_lem_14 {w : aux_sym_9833.AuxNs1686} {κ m N : ℕ} [NeZero N] (𝓔 : Finset (AuxStruct196 κ m → ℤ)) {Q : Fin (m + 1) → ℕ}
    [∀ i, NeZero (Q i)] (J : ∀ α : AuxStruct196 κ m, AuxStruct302 w (ZMod (Q α.2))) (B : aux_sym_1797 → aux_sym_2880 (κ := κ) Q)
    (X : aux_sym_1797 → aux_sym_8954 𝓔 N) (h : AuxNs2909 (aux_sym_352 B X)) :
    (aux_sym_5996 (N := N) 𝓔 J).Y X =
      aux_decl_921 X ((AuxStruct302.aux_decl_151 J).Y (fun o => zmodFinsetDef_12 1 (B o) (X o)) ⊞₂ aux_sym_9505 w.A.toAuxStruct53 B) := by
  refine (AuxStruct302.aux_eq_lem_10801 (AuxNs207.nnreal_aux (1 : ℝ≥0) Prod.fst (AuxNs207.aux_sym_254 (fun p : aux_sym_2880 (κ := κ) Q × aux_sym_8954 𝓔 N =>
    zmodFinsetDef_12 1 p.1 p.2) of_finset_lem_362 (AuxStruct302.aux_decl_151 J))) B X h).trans ?_
  show aux_decl_921 X ((AuxNs207.aux_sym_254 (fun p : aux_sym_2880 (κ := κ) Q × aux_sym_8954 𝓔 N => zmodFinsetDef_12 1 p.1 p.2) of_finset_lem_362
    (AuxStruct302.aux_decl_151 J)).Y (aux_sym_352 B X) ⊞₂ (1 : ℝ≥0) • aux_sym_9505 w.A.toAuxStruct53 (fun o => (aux_sym_352 B X o).1)) = _
  rw [one_smul]
  rfl

theorem dist_sqrt_le_of_zmod_lem {w : aux_sym_9833.AuxNs1686} {κ m N : ℕ} [NeZero N] {𝓔 : Finset (AuxStruct196 κ m → ℤ)}
    {Q Q₂ : Fin (m + 1) → ℕ} [∀ i, NeZero (Q i)] [∀ i, NeZero (Q₂ i)]
    (P : AuxStruct302 w (aux_sym_2880 (κ := κ) Q)) (P₂ : AuxStruct302 w (aux_sym_2880 (κ := κ) Q₂)) {B : aux_sym_1797 → aux_sym_2880 (κ := κ) Q} {X : aux_sym_1797 → aux_sym_8954 𝓔 N}
    {V : aux_sym_1797 → aux_sym_2880 (κ := κ) Q₂} (hBX : AuxNs2909 (aux_sym_352 B X)) (h_step_22935 : AuxNs2909 V) (hV : Indep V (aux_sym_352 B X)) {t : ℝ}
    (hd : ∀ D : aux_sym_1797 → aux_sym_2880 (κ := κ) Q₂, AuxNs2909 (fun o => (B o, X o, D o)) →
      dist (P.Y (fun o => zmodFinsetDef_12 1 (B o) (X o)) ⊞₂ aux_sym_9505 w.A.toAuxStruct53 D)
        (P₂.Y (fun o => zmodFinsetDef_12 1 (fun α => D o α + (((B o α).val : ℕ) : ZMod (Q₂ α.2))) (X o)) ⊞₂
          aux_sym_9505 w.A.toAuxStruct53 D) ≤ t)
    (hip : aux_sym_6129 (P.Y (fun o => zmodFinsetDef_12 1 (B o) (X o))) (aux_sym_9505 w.A.toAuxStruct53 B) ≤ t) :
    dist (aux_decl_921 X (P.Y (fun o => zmodFinsetDef_12 1 (B o) (X o)) ⊞₂ aux_sym_9505 w.A.toAuxStruct53 B))
      (aux_decl_921 X (P₂.Y (fun o => zmodFinsetDef_12 1 (V o) (X o)) ⊞₂ aux_sym_9505 w.A.toAuxStruct53 V)) ≤
      t + Real.sqrt (2 * t + 2 * t * Real.sqrt (H B)) := by
  classical
  have hX : AuxNs2909 X := aux_sym_1069.aux_sym_10511 hBX
  have h_step_39105 : Indep V X := hV.mono (aux_sym_1069.aux_lem_22342 V) (aux_sym_1069.aux_sym_2975 B X)
  have h_step_49104 : AuxNs2909 (aux_sym_352 V X) := aux_sym_3104.2 ⟨h_step_22935, hX, h_step_39105⟩
  obtain ⟨ι, hι⟩ : ∃ ι : aux_sym_2880 (κ := κ) Q → aux_sym_2880 (κ := κ) Q₂,
      ι = fun (b : aux_sym_2880 (κ := κ) Q) (α : AuxStruct196 κ m) => (((b α).val : ℕ) : ZMod (Q₂ α.2)) := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : aux_sym_1797 → aux_sym_2880 (κ := κ) Q₂, D = fun o => V o - ι (B o) := ⟨_, rfl⟩
  have h_step_8360 : (fun o => D o + ι (B o)) = V := by
    funext o
    rw [hD]
    exact sub_add_cancel _ _
  have hU : AuxNs2909 fun o => (B o, X o, D o) := by
    let e : aux_sym_2880 (κ := κ) Q₂ × (aux_sym_2880 (κ := κ) Q × aux_sym_8954 𝓔 N) ≃ aux_sym_2880 (κ := κ) Q × aux_sym_8954 𝓔 N × aux_sym_2880 (κ := κ) Q₂ :=
      { toFun := fun p => (p.2.1, p.2.2, p.1 - ι p.2.1)
        invFun := fun p => (p.2.2 + ι p.1, (p.1, p.2.1))
        left_inv := fun p => by simp
        right_inv := fun p => by simp }
    have h := AuxNs2909.comp (aux_sym_3104.2 ⟨h_step_22935, hBX, hV⟩) (aux_sym_1256.aux_lem_18682 e)
    rw [hD]
    exact h
  have hres : (fun o => zmodFinsetDef_12 (𝓔 := 𝓔) (N := N) 1
      (fun α : AuxStruct196 κ m => D o α + (((B o α).val : ℕ) : ZMod (Q₂ α.2))) (X o)) = fun o => zmodFinsetDef_12 1 (V o) (X o) := by
    funext o
    congr 1
    funext α
    rw [hD, hι]
    simp
  have hd' := hd D hU
  rw [hres] at hd'
  have hs := AuxNs204.dist_sqrt_le_lem w.A hU ι
    (a := (AuxNs207.aux_sym_254 (fun p : aux_sym_2880 (κ := κ) Q × aux_sym_8954 𝓔 N => zmodFinsetDef_12 1 p.1 p.2) of_finset_lem_362 P).Y (aux_sym_352 B X))
    (a₂ := (AuxNs207.aux_sym_254 (fun p : aux_sym_2880 (κ := κ) Q₂ × aux_sym_8954 𝓔 N => zmodFinsetDef_12 1 p.1 p.2) of_finset_lem_362 P₂).Y (aux_sym_352 V X))
    ((AuxNs207.aux_sym_254 _ of_finset_lem_362 P).mean _ hBX) ((AuxNs207.aux_sym_254 _ of_finset_lem_362 P).fix _ hBX)
    ((AuxNs207.aux_sym_254 _ of_finset_lem_362 P₂).mean _ h_step_49104)
    (by rw [h_step_8360]; exact (AuxNs207.aux_sym_254 _ of_finset_lem_362 P₂).fix _ h_step_49104) hd' hip
  rw [h_step_8360] at hs
  exact hs.2.1

theorem log_nnreal_le_lem_7 (hH : expNnrealDef_4) : ∃ C₀ c₀ : ℕ, ∀ C c : ℕ, C₀ ≤ C → c₀ ≤ c →
    ∀ (w : aux_sym_9833.AuxNs1686) (sc : AuxStruct286) (g : aux_sym_6503), aux_sym_6649 c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl aux_sym_2565 : ℕ),
      AuxNs6858 C c sc g ε Θ r κ m N ϖ i₀ kl aux_sym_2565 →
    ∀ 𝓔 : Finset (AuxStruct196 κ m → ℤ), Function.Injective (finsetDef_400 𝓔 N) →
    ∀ aux_sym_2776 : ℝ, (∀ x α, |(finsetDef_400 𝓔 N x α : ℝ)| ≤ aux_sym_2776) → Real.log aux_sym_2776 ≤ Θ ^ 2 →
    ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)], (∀ i, aux_sym_2776 * sc.T ^ c ≤ Q i) →
      (∀ i, Real.log (Q i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ J : ∀ α : AuxStruct196 κ m, w.AuxNs3805 sc (Q α.2) (nnrealFinsetIndicatorDef_5 g i₀ kl aux_sym_2565 α),
    ∀ (Q' : Fin (m + 1) → ℕ) [∀ i, NeZero (Q' i)], (∀ i, aux_sym_2776 * sc.T ^ c ≤ Q' i) →
      (∀ i, Real.log (Q' i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ J' : ∀ α : AuxStruct196 κ m, w.AuxNs3805 sc (Q' α.2) (nnrealFinsetIndicatorDef_5 g i₀ kl aux_sym_2565 α),
      AuxNs207.aux_sym_7087 (aux_sym_5996 (N := N) 𝓔 fun α => (J α).toAuxStruct96.toAuxStruct302)
        (aux_sym_5996 (N := N) 𝓔 fun α => (J' α).toAuxStruct96.toAuxStruct302) (aux_sym_7357.aux_decl_302 sc 4) := by
  classical
  obtain ⟨C₁, c₁, h_step_36154⟩ := AuxNs4755.log_nnreal_le_lem_47 hH 3
  obtain ⟨C₂, c₂, h_step_16052⟩ := AuxNs4755.aux_lem_6477 hH 3
  refine ⟨max C₁ C₂, max (max c₁ c₂) 3, ?_⟩
  intro C c hC hc w sc g h_step_31412 ε Θ r κ m N _ ϖ i₀ kl aux_sym_2565 hS 𝓔 hinj aux_sym_2776 h_step_15686 h_step_33487 Q _ hQ h_step_49029 J Q' _ hQ' h_step_50461 J' X
    hX
  have hC₁ : C₁ ≤ C := le_trans (le_max_left _ _) hC
  have hC₂ : C₂ ≤ C := le_trans (le_max_right _ _) hC
  have hc₁ : c₁ ≤ c := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hc
  have hc₂ : c₂ ≤ c := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hc
  have hc3 : 3 ≤ c := le_trans (le_max_right _ _) hc
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith [sc.aux_sym_5686]
  have h_step_18305 : sc.T ^ (1 / 1000 : ℝ) / 2 ≤ sc.T := by
    have h1 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
      simpa using Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (show (1 / 1000 : ℝ) ≤ 1 by norm_num)
    have h0 : 0 ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_nonneg (by linarith) _
    linarith
  have hΘ : (100 : ℝ) ≤ Θ := hS.aux_sym_1209
  have h_step_7507 : Θ ^ 3 ≤ sc.T := (pow_le_pow_right₀ (by linarith) hc3).trans hS.fld_748
  have h_step_33781 : (κ : ℝ) * (m + 1) ≤ sc.T := by
    have hm : (m : ℝ) ≤ Θ := (Nat.cast_le.2 hS.fld_1062).trans hS.r_le
    have hk : (κ : ℝ) ≤ Θ := hS.fld_2473
    have h1 : (κ : ℝ) * (m + 1) ≤ Θ * (Θ + 1) :=
      mul_le_mul hk (by linarith) (by positivity) (by linarith)
    nlinarith
  have h_step_789 : ∀ {Q₀ : Fin (m + 1) → ℕ} [∀ i, NeZero (Q₀ i)],
      (∀ i, Real.log (Q₀ i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) → ∀ B₀ : aux_sym_1797 → aux_sym_2880 (κ := κ) Q₀, Loc B₀ →
      Real.sqrt (H B₀) ≤ sc.T := by
    intro Q₀ _ h_step_38679 B₀ hB₀
    have h := le_of_log_lem_60 Q₀ (fun i => (h_step_38679 i).trans h_step_18305) hB₀
    have h2 : H B₀ ≤ sc.T ^ 2 := h.trans (by nlinarith)
    calc Real.sqrt (H B₀) ≤ Real.sqrt (sc.T ^ 2) := Real.sqrt_le_sqrt h2
      _ = sc.T := Real.sqrt_sq (by linarith)
  obtain ⟨Q₂, hQ₂, K, hK⟩ := h_step_16052 C c hC₂ hc₂ w sc g h_step_31412 ε Θ r κ m N ϖ i₀ kl aux_sym_2565 hS 𝓔 hinj aux_sym_2776 h_step_15686 h_step_33487
    (fun i => max (Q i) (Q' i)) (fun i => by
      show Real.log ((max (Q i) (Q' i) : ℕ) : ℝ) ≤ _
      rcases le_total (Q i) (Q' i) with h | h
      · rw [max_eq_right h]; exact h_step_50461 i
      · rw [max_eq_left h]; exact h_step_49029 i)
  obtain ⟨B, h_step_53770, hBX⟩ := aux_lem_9289 (aux_sym_2880 (κ := κ) Q) hX.1
  have h_step_39383 : AuxNs2909 (aux_sym_352 B X) := aux_sym_3104.2 ⟨h_step_53770, hX, hBX⟩
  obtain ⟨B', h_step_11954, h_step_50810⟩ := aux_lem_9289 (aux_sym_2880 (κ := κ) Q') h_step_39383.1
  have h_step_3762 : AuxNs2909 (aux_sym_352 B' (aux_sym_352 B X)) := aux_sym_3104.2 ⟨h_step_11954, h_step_39383, h_step_50810⟩
  obtain ⟨V, h_step_22935, h_step_1174⟩ := aux_lem_9289 (aux_sym_2880 (κ := κ) Q₂) h_step_3762.1
  have hB'X : Indep B' X := h_step_50810.mono (aux_sym_1069.aux_lem_22342 B') (aux_sym_1069.aux_sym_2975 B X)
  have h_step_20029 : AuxNs2909 (aux_sym_352 B' X) := aux_sym_3104.2 ⟨h_step_11954, hX, hB'X⟩
  have h_step_14270 : Indep V (aux_sym_352 B X) :=
    h_step_1174.mono (aux_sym_1069.aux_lem_22342 V) (aux_sym_1069.aux_sym_2975 B' (aux_sym_352 B X))
  have h_step_43573 : Indep V (aux_sym_352 B' X) := h_step_1174.mono (aux_sym_1069.aux_lem_22342 V) (fun ω ω' h => by
    simp only [aux_sym_352, Prod.mk.injEq] at h ⊢
    exact ⟨h.1, h.2.2⟩)
  have hs₁ := dist_sqrt_le_of_zmod_lem (AuxStruct302.aux_decl_151 fun α => (J α).toAuxStruct96.toAuxStruct302) (AuxStruct302.aux_decl_151 K) h_step_39383 h_step_22935 h_step_14270
    (hK Q hQ (fun i => le_max_left _ _) J B X)
    (h_step_36154 C c hC₁ hc₁ w sc g h_step_31412 ε Θ r κ m N ϖ i₀ kl aux_sym_2565 hS 𝓔 hinj aux_sym_2776 h_step_15686 h_step_33487 Q hQ h_step_49029 J B X h_step_39383)
  have hs₂ := dist_sqrt_le_of_zmod_lem (AuxStruct302.aux_decl_151 fun α => (J' α).toAuxStruct96.toAuxStruct302) (AuxStruct302.aux_decl_151 K) h_step_20029 h_step_22935 h_step_43573
    (hK Q' hQ' (fun i => le_max_right _ _) J' B' X)
    (h_step_36154 C c hC₁ hc₁ w sc g h_step_31412 ε Θ r κ m N ϖ i₀ kl aux_sym_2565 hS 𝓔 hinj aux_sym_2776 h_step_15686 h_step_33487 Q' hQ' h_step_50461 J' B' X h_step_20029)
  rw [of_zmod_finset_lem_14 𝓔 _ B X h_step_39383, of_zmod_finset_lem_14 𝓔 _ B' X h_step_20029]
  refine (dist_triangle_right _ _ (aux_decl_921 X ((AuxStruct302.aux_decl_151 K).Y (fun o => zmodFinsetDef_12 1 (V o) (X o)) ⊞₂
    aux_sym_9505 w.A.toAuxStruct53 V))).trans ?_
  calc _ ≤ 3 / sc.T + 3 / sc.T :=
        add_le_add (hs₁.trans (sqrt_le_lem_38 aux_sym_9572 (h_step_789 h_step_49029 B h_step_53770.1))) (hs₂.trans (sqrt_le_lem_38 aux_sym_9572 (h_step_789 h_step_50461 B' h_step_11954.1)))
    _ = 6 / sc.T := by ring
    _ ≤ aux_sym_7357.aux_decl_302 sc 4 := aux_le_lem_2415 sc sc.aux_sym_5686

end aux_sym_10207.Filter.AuxNs3637
