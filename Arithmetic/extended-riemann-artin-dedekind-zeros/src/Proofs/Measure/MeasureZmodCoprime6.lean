module
public import Proofs.Measure.MeasureZmodNnreal9
public import Proofs.Measure.MeasureZmodDistDefs3
public import Proofs.Measure.MeasureNnreal6
public import Proofs.Measure.MeasurableMeasureIntegrable95
public import Proofs.Measure.MeasureDistLogLe18
public import Proofs.Measure.MeasureZmodNnrealLe8
public import Proofs.Measure.MeasureDistLogDefs
public import Proofs.Measure.MeasureZmodLogLe7
public import Proofs.Measure.MeasureZmodCoprime8
public import Proofs.Measure.MeasureZmodDist18
public import Proofs.Measure.MeasureLogSqrt
public import Proofs.Measure.MeasureZmodExpEq
public import Proofs.Measure.MeasureZmodDistLe15
public import Proofs.Measure.MeasureZmodLog11
public import Proofs.Measure.MeasureZmodPrimeEq60
public import Proofs.Measure.MeasureDistExpLe2
public import Proofs.Metric.DistNnrealEqZero2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs4588.MeasureZmodNs123

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207

theorem of_zmod_finset_lem_16 {σ : Type} [Fintype σ] [DecidableEq σ] {N : ℕ} {q q' aux_sym_9563 : σ → ℕ}
    [∀ α, NeZero (q α)] [∀ α, NeZero (aux_sym_9563 α)] [∀ α, NeZero (q' α)] (ch : Finset σ)
    (X₁ : ∀ k : σ × Fin N, aux_sym_1797 → ZMod (q k.1)) (E : ∀ k : σ × Fin N, aux_sym_1797 → ZMod (aux_sym_9563 k.1))
    (X' : ∀ k : σ × Fin N, aux_sym_1797 → ZMod (q' k.1)) (hU : AuxNs2909 (fun ω k => (X₁ k ω, E k ω, X' k ω))) :
    AuxNs2909 (fun ω k => zmodFinsetDef_18 ch X₁ E X' k ω) := by
  let h : ∀ k : σ × Fin N, ZMod (aux_sym_9563 k.1) × ZMod (q' k.1) → ZMod (q k.1) := fun k b =>
    if k.1 ∈ ch then (b.1.val : ZMod (q k.1)) + ((aux_sym_9563 k.1 * b.2.val : ℕ) : ZMod (q k.1)) else 0
  let sh : ∀ k : σ × Fin N, ZMod (q k.1) × ZMod (aux_sym_9563 k.1) × ZMod (q' k.1) ≃
      ZMod (q k.1) × ZMod (aux_sym_9563 k.1) × ZMod (q' k.1) := fun k =>
    { toFun := fun p => (p.1 + h k p.2, p.2)
      invFun := fun p => (p.1 - h k p.2, p.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  have h1 := aux_sym_4249.AuxNs1028.AuxNs1232.aux_lem_17925 hU (Equiv.piCongrRight sh)
  have h2 : (fun ω => (Equiv.piCongrRight sh) (fun k => (X₁ k ω, E k ω, X' k ω))) =
      fun ω k => (zmodFinsetDef_18 ch X₁ E X' k ω, (E k ω, X' k ω)) := by
    funext ω k
    simp only [Equiv.piCongrRight_apply, sh, h, Equiv.coe_fn_mk, zmodFinsetDef_18]
    by_cases hk : k.1 ∈ ch <;> simp [hk, add_assoc]
  rw [h2] at h1
  exact aux_lem_19558 h1

theorem le_of_nnreal_lem_36 (n : ℕ) (a : ℕ → ℝ → ℝ≥0) : 0 ≤ integralNnrealFinsetDef_5 n a :=
  Finset.sum_nonneg fun _ _ => MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun _ _ => NNReal.coe_nonneg _

theorem zmod_coprime_le_lem_4 (hH : expNnrealDef_4) : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : AuxNs1686), distDef_18 w.A →
    ∀ (sc : AuxStruct286) (g : aux_sym_6503) (S z : ℝ), aux_sym_7899 c sc g S z →
    ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (N : ℕ) (a : σ → ℕ → ℝ → ℝ≥0) (q Ω : σ → ℕ)
      [∀ α, NeZero (q α)], Frame c sc g S z N a q Ω → 0 < Fintype.card σ →
    ∀ (J : ∀ α, w.AuxNs3805 sc (q α) (a α)) (M : σ → ℕ), (∀ α, (q α : ℝ) * (g.β * sc.T) ^ c ≤ M α) →
      (∀ α, Real.log (M α) + z ≤ sc.T / 2) →
      (∀ α (Q : ℕ) [NeZero Q], M α ≤ Q → Q ≤ M α * q α → Nonempty (w.AuxNs3805 sc Q (a α))) →
    ∀ (ch : Finset σ) (q' : σ → ℕ) [∀ α, NeZero (q' α)],
      (∀ α ∈ ch, (5 : ℝ) ^ sc.n * sc.T ^ c ≤ q' α) → (∀ α ∈ ch, (q' α : ℝ) * (g.β * sc.T) ^ (2 * c) ≤ q α) →
    ∀ (ζ' : ∀ α, α ∈ ch → ZmodDistLogStruct2 w sc (q' α) (a α)),
      (∀ α (h : α ∈ ch) (X : aux_sym_1797 → ZMod (q' α)), AuxNs2909 X →
        |aux_sym_2804 ((ζ' α h).Y X) ^ 2 - integralNnrealFinsetDef sc.n (a α) (a α)| ≤ 1 / sc.T) →
    ∀ (y : AuxStruct302 w (∀ k : σ × Fin N, ZMod (q k.1))) (R D o ε : ℝ),
      (∀ X : aux_sym_1797 → ∀ k : σ × Fin N, ZMod (q k.1), AuxNs2909 X → w.aux_sym_49 (y.Y X) R D o ∧
        dist (y.Y X) (w.zmodNnrealDef_11 N J fun k ω => X ω k) ≤ ε * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ)) →
      1 ≤ R → R ≤ sc.T → 0 ≤ D → D ≤ g.β * sc.T → 0 ≤ o → o ≤ (S ^ 10)⁻¹ → 0 ≤ ε → ε ≤ 1 →
    ∀ (m : ℕ) (Q : Fin m → Nat.Primes) (A : Fin m → Finset σ), (m : ℝ) ≤ z → Function.Injective Q →
      (∀ j, sc.T / 4 ≤ (Q j : ℝ) ∧ (Q j : ℝ) ≤ sc.T) → ∑ j, Real.log (Q j) ≤ 2 * z → (∀ j, A j ⊆ ch) →
      (∀ j, ∀ X : ∀ k : σ × Fin N, aux_sym_1797 → ZMod (q k.1), AuxNs2909 (fun ω k => X k ω) →
        N * ∑ α ∈ A j, integralNnrealFinsetDef_5 sc.n (a α) - 2 * ((Fintype.card σ * N : ℕ) : ℝ) * g.β / z ^ 2 ≤
          w.auxDef_10495 (Q j) (w.zmodNnrealDef_11 N J X) (w.aux_decl_8 N (expDef_80 sc g) Ω (Q j) (A j) X)) →
    ∀ (aux_sym_9563 : σ → ℕ) [∀ α, NeZero (aux_sym_9563 α)], (∀ α ∈ ch, aux_sym_9563 α = finsetProdDef_17 Q A α) →
      (∀ α ∈ ch, ∀ P ∈ sc.ω.S, Nat.Coprime (aux_sym_9563 α) P) →
      (∀ α ∈ ch, (aux_sym_9563 α : ℝ) * q' α * (g.β * sc.T) ^ (2 * c) ≤ q α) →
    ∀ (C : aux_sym_1797 → AuxNs204 N ch q aux_sym_9563) (Z : aux_sym_1797 → aux_sym_5188 N ch q q'), AuxNs2909 (aux_sym_352 C Z) →
      ∃ R₁ D₁ : ℝ, R₁ ≤ 4 * sc.T ^ 2 ∧
        R₁ + 1 ≤ 2 * R + S ^ 11 * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ) * Real.log sc.T ∧
        D₁ ≤ 2 * g.β * sc.T ∧
        D₁ ≤ D - N * ∑ j, Real.log (Q j) * ∑ α ∈ A j, integralNnrealFinsetDef_5 sc.n (a α) +
          ((Fintype.card σ * N : ℕ) : ℝ) * g.β * (20 * ε * sc.n * z ^ 2 + 9 / z) ∧
        w.aux_sym_49 (pre N ch q q' aux_sym_9563 y (S ^ 10).toNNReal C Z) R₁ D₁ (o + 1 / sc.T) := by
  obtain ⟨aux_sym_5538, aux_sym_7773, h_step_30120⟩ := log_sqrt_eq_zero_lem_5
  obtain ⟨aux_sym_2016, hI⟩ := MeasureZmodNs57.zmod_coprime_le_lem_7 hH
  obtain ⟨aux_sym_519, hB⟩ := MeasureZmodNs20.zmod_dist_le_lem_8 hH
  obtain ⟨cN, h_step_46287⟩ := AuxNs4877.log_sqrt_le_lem_6 aux_sym_5538 aux_sym_7773
  refine ⟨max (max (max aux_sym_2016 aux_sym_519) cN) 2, ?_⟩
  intro c hc w hw sc g S z hmid σ _ _ N a q Ω _ hfr hσ J M hM1 hM2 hM3 ch q' _ h_step_39069 h_step_23821 ζ' hζ' y R D o ε hy
    hR1 h_step_2433 hD1 aux_sym_8433 h_step_6791 h_step_38745 aux_sym_3785 hε2 m Q A hm hQ h_step_49029 hL hA' hprim aux_sym_9563 _ h_step_45970 hcop h_step_52059 C Z h_step_48370
  have h_step_51065 : aux_sym_2016 ≤ c := by omega
  have h_step_30259 : aux_sym_519 ≤ c := by omega
  have h_step_7475 : cN ≤ c := by omega
  have aux_sym_514 : 2 ≤ c := by omega
  have hz : (100 : ℝ) ≤ z := hmid.fld_935
  have hS1 : (1 : ℝ) ≤ S := by linarith [hmid.aux_sym_7790]
  have h_step_36010 : (1 : ℝ) ≤ S ^ 10 := one_le_pow₀ hS1
  have hT : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith
  have hN1 : (1 : ℝ) ≤ N := le_trans (one_le_pow₀ hS1) hfr.aux_sym_3267
  have hcs : (1 : ℝ) ≤ Fintype.card σ := by exact_mod_cast hσ
  have h_step_22929 : (1 : ℝ) ≤ ((Fintype.card σ * N : ℕ) : ℝ) := by
    push_cast
    nlinarith
  have h_step_22024 : (1 : ℝ) ≤ 3 * z * ((Fintype.card σ * N : ℕ) : ℝ) := by nlinarith
  have h_step_36448 : (1 : ℝ) ≤ Real.sqrt (3 * z * ((Fintype.card σ * N : ℕ) : ℝ)) := by
    have := Real.sqrt_le_sqrt h_step_22024
    rwa [Real.sqrt_one] at this
  have hρ : ((S ^ 10).toNNReal : ℝ) = S ^ 10 := Real.coe_toNNReal _ (by positivity)
  have h_step_6297 : 0 ≤ expDef_80 sc g := by
    unfold expDef_80
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) g.fld_2271.le) (Real.exp_pos _).le
  have ht : ((expDef_80 sc g).toNNReal : ℝ) = expDef_80 sc g := Real.coe_toNNReal _ h_step_6297
  obtain ⟨X₁, E, X', hU, hrm, -, -, -⟩ := aux_lem_20899 N ch q q' aux_sym_9563 w C Z h_step_48370
  have h_step_12402 : AuxNs2909 (fun ω k => aux_decl_216 N ch q q' aux_sym_9563 (C ω, Z ω) k) := by
    have e : (fun ω k => aux_decl_216 N ch q q' aux_sym_9563 (C ω, Z ω) k) = fun ω k => zmodFinsetDef_18 ch X₁ E X' k ω := by
      funext ω k
      exact hrm k ω
    rw [e]
    exact of_zmod_finset_lem_16 ch X₁ E X' hU
  obtain ⟨hyA, h_step_33282⟩ := hy _ h_step_12402
  have hC : AuxNs2909 C := h_step_48370.aux_decl_90
  have h_step_52281 : aux_sym_4249.aux_sym_1256.H C ≤ 3 * z * ((Fintype.card σ * N : ℕ) : ℝ) :=
    MeasureZmodNs108.card_le_of_log_finset_lem N ch q aux_sym_9563 (by linarith) hfr.log_fld_15 Q A h_step_45970 hL C hC
  have hnx : aux_sym_2804 (aux_sym_9505 w.A.toAuxStruct53 C) ^ 2 ≤ 3 * z * ((Fintype.card σ * N : ℕ) : ℝ) := by
    rw [aux_eq_lem_12804 hC.1]
    exact h_step_52281
  have h_step_40561 : aux_sym_2804 (aux_sym_9505 w.A.toAuxStruct53 C) ≤ Real.sqrt (3 * z * ((Fintype.card σ * N : ℕ) : ℝ)) :=
    (le_abs_self _).trans (Real.abs_le_sqrt hnx)
  have h4 : (1 : ℝ) ≤ 4 * sc.T * S ^ 10 := by nlinarith
  have hδ1 : 1 / (4 * sc.T * S ^ 10) ≤ 1 := by
    rw [div_le_one (by linarith)]
    exact h4
  obtain ⟨yr, hyr, hdr, -⟩ := dist_log_le_lem_12 w.aux_sym_8186 hC.1 h_step_36448 (by positivity) hδ1
    (by rw [Real.sq_sqrt (by linarith)]; exact h_step_52281)
  have h_step_50180 : w.aux_sym_49 ((S ^ 10).toNNReal • aux_sym_9505 w.A.toAuxStruct53 C)
      (AuxNs4877.logSqrtDef sc.T S (3 * z * ((Fintype.card σ * N : ℕ) : ℝ)))
      (AuxNs4877.sqrtDef_27 S (3 * z * ((Fintype.card σ * N : ℕ) : ℝ))) (1 / (4 * sc.T)) := by
    have h0 : w.aux_sym_49 ((S ^ 10).toNNReal • aux_sym_9505 w.A.toAuxStruct53 C)
        (((S ^ 10).toNNReal : ℝ) * (20 * Real.sqrt (3 * z * ((Fintype.card σ * N : ℕ) : ℝ)) *
          (1 + Real.log (Real.sqrt (3 * z * ((Fintype.card σ * N : ℕ) : ℝ)) / (1 / (4 * sc.T * S ^ 10))))))
        (((S ^ 10).toNNReal : ℝ) * (2000 * (Real.sqrt (3 * z * ((Fintype.card σ * N : ℕ) : ℝ)) + 1)))
        (((S ^ 10).toNNReal : ℝ) * (1 / (4 * sc.T * S ^ 10))) :=
      ⟨(S ^ 10).toNNReal • yr, IsRat.smul w.aux_sym_8186 hyr _, by
        rw [aux_sym_10020.dist_eq_of_nnreal_lem]
        exact mul_le_mul_of_nonneg_left hdr (NNReal.coe_nonneg _)⟩
    refine aux_sym_9833.AuxNs1686.aux_sym_49.mono _ h0 ?_ ?_ ?_
    · rw [hρ]
      exact le_of_eq rfl
    · rw [hρ]
      exact le_of_eq rfl
    · rw [hρ]
      apply le_of_eq
      field_simp
  have h_step_20785 : (1 : ℝ) ≤ AuxNs4877.logSqrtDef sc.T S (3 * z * ((Fintype.card σ * N : ℕ) : ℝ)) := by
    unfold AuxNs4877.logSqrtDef
    have h_step_21392 : (1 : ℝ) ≤ Real.sqrt (3 * z * ((Fintype.card σ * N : ℕ) : ℝ)) / (1 / (4 * sc.T * S ^ 10)) := by
      rw [one_div, div_inv_eq_mul]
      exact one_le_mul_of_one_le_of_one_le h_step_36448 h4
    have hl := Real.log_nonneg h_step_21392
    have h1 := mul_le_mul h_step_36448 (by linarith : (1 : ℝ) ≤ 1 + Real.log
      (Real.sqrt (3 * z * ((Fintype.card σ * N : ℕ) : ℝ)) / (1 / (4 * sc.T * S ^ 10)))) zero_le_one (by positivity)
    have h2 : (1 : ℝ) ≤ 20 * Real.sqrt (3 * z * ((Fintype.card σ * N : ℕ) : ℝ)) *
        (1 + Real.log (Real.sqrt (3 * z * ((Fintype.card σ * N : ℕ) : ℝ)) / (1 / (4 * sc.T * S ^ 10)))) := by
      linarith
    exact one_le_mul_of_one_le_of_one_le h_step_36010 h2
  have h_step_36804 : (1 : ℝ≥0) ≤ (S ^ 10).toNNReal := by
    have : (1 : ℝ) ≤ ((S ^ 10).toNNReal : ℝ) := by rw [hρ]; exact h_step_36010
    exact_mod_cast this
  have h_step_54339 : o ≤ 1 := h_step_38745.trans (inv_le_one_of_one_le₀ h_step_36010)
  have h_step_26368 := h_step_30120 w (y.Y fun ω k => aux_decl_216 N ch q q' aux_sym_9563 (C ω, Z ω) k) (aux_sym_9505 w.A.toAuxStruct53 C) R D o
    (3 * z * ((Fintype.card σ * N : ℕ) : ℝ))
    (AuxNs4877.logSqrtDef sc.T S (3 * z * ((Fintype.card σ * N : ℕ) : ℝ)))
    (AuxNs4877.sqrtDef_27 S (3 * z * ((Fintype.card σ * N : ℕ) : ℝ))) sc.T (S ^ 10).toNNReal
    (expDef_80 sc g).toNNReal (Finset.univ.image Q)
    (fun P => w.auxDef_10495 P (y.Y fun ω k => aux_decl_216 N ch q q' aux_sym_9563 (C ω, Z ω) k)
      ((expDef_80 sc g).toNNReal • aux_sym_9505 w.A.toAuxStruct53 C))
    (y.mean _ h_step_12402) hyA (aux_lem_23461 hC.1) hnx h_step_50180 hR1 h_step_22024 h_step_20785
    (by unfold AuxNs4877.sqrtDef_27; positivity) hT h_step_6791 h_step_54339 h_step_36804 (fun P _ => le_rfl)
  have h_step_9408 : ∑ P ∈ Finset.univ.image Q, Real.log P = ∑ j, Real.log (Q j) :=
    Finset.sum_image fun i _ j _ h => hQ h
  have h_step_37358 : ∑ P ∈ Finset.univ.image Q, Real.log P * w.auxDef_10495 P (y.Y fun ω k => aux_decl_216 N ch q q' aux_sym_9563 (C ω, Z ω) k)
        ((expDef_80 sc g).toNNReal • aux_sym_9505 w.A.toAuxStruct53 C) =
      ∑ j, Real.log (Q j) * w.auxDef_10495 (Q j) (y.Y fun ω k => aux_decl_216 N ch q q' aux_sym_9563 (C ω, Z ω) k)
        ((expDef_80 sc g).toNNReal • aux_sym_9505 w.A.toAuxStruct53 C) :=
    Finset.sum_image fun i _ j _ h => hQ h
  have h_step_6634 : ∀ j, 0 ≤ Real.log (Q j) := fun j => Real.log_nonneg (by
    have := (Q j).prop.two_le
    exact_mod_cast (by omega : 1 ≤ (Q j : ℕ)))
  have h_step_51467 := hB c h_step_30259 w hw sc g S z hmid σ N a q Ω hfr J ch q' m Q A hQ h_step_49029 hA' hprim aux_sym_9563 h_step_45970 h_step_52059 C Z h_step_48370
    (y.Y fun ω k => aux_decl_216 N ch q q' aux_sym_9563 (C ω, Z ω) k) ε (3 * z * ((Fintype.card σ * N : ℕ) : ℝ)) aux_sym_3785 h_step_33282 hnx
  have h_step_45360 : N * ∑ j, Real.log (Q j) * ∑ α ∈ A j, integralNnrealFinsetDef_5 sc.n (a α) -
      (∑ j, Real.log (Q j)) * (2 * ((Fintype.card σ * N : ℕ) : ℝ) * g.β / z ^ 2 +
        ((Fintype.card σ * N : ℕ) : ℝ) * g.β / S ^ 2 + ε * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ) *
        expDef_80 sc g * Real.sqrt (3 * z * ((Fintype.card σ * N : ℕ) : ℝ))) ≤
      ∑ j, Real.log (Q j) * w.auxDef_10495 (Q j) (y.Y fun ω k => aux_decl_216 N ch q q' aux_sym_9563 (C ω, Z ω) k)
        ((expDef_80 sc g).toNNReal • aux_sym_9505 w.A.toAuxStruct53 C) := by
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    have := mul_le_mul_of_nonneg_left (h_step_51467 j) (h_step_6634 j)
    linarith
  have hIp := hI c h_step_51065 w hw sc g S z hmid σ N a q Ω hfr J M hM1 hM2 hM3 ch q' h_step_39069 h_step_23821 ζ' hζ' m Q A hm hQ h_step_49029 hL
    hA' aux_sym_9563 h_step_45970 hcop h_step_52059 C Z h_step_48370
  have h_step_55401 : aux_sym_6129 (y.Y fun ω k => aux_decl_216 N ch q q' aux_sym_9563 (C ω, Z ω) k) (aux_sym_9505 w.A.toAuxStruct53 C) ≤
      100 * ((Fintype.card σ * N : ℕ) : ℝ) / Real.sqrt sc.T + ε * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ) *
        Real.sqrt (3 * z * ((Fintype.card σ * N : ℕ) : ℝ)) := by
    have hd := aux_sym_4249.aux_sym_10020.dist_le_lem_5 (aux_sym_9505 w.A.toAuxStruct53 C) (y.Y fun ω k => aux_decl_216 N ch q q' aux_sym_9563 (C ω, Z ω) k)
      (w.zmodNnrealDef_11 N J fun k ω => aux_decl_216 N ch q q' aux_sym_9563 (C ω, Z ω) k)
    rw [aux_sym_876 (aux_sym_9505 w.A.toAuxStruct53 C), aux_sym_876 (aux_sym_9505 w.A.toAuxStruct53 C)] at hd
    have hm := mul_le_mul h_step_40561 h_step_33282 dist_nonneg (Real.sqrt_nonneg _)
    linarith
  have h_step_43403 : (sc.n : ℝ) * (g.K * g.η) ≤ z := by
    have h1 := Real.add_one_le_exp (g.K * g.η)
    have h2 : g.K * g.η ≤ 1 := by linarith [hmid.aux_sym_4968]
    calc (sc.n : ℝ) * (g.K * g.η) ≤ sc.n * 1 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
      _ ≤ z := by linarith [hmid.aux_sym_9024]
  have he : 100 * sc.e * sc.T ≤ 1 := by
    have h1 : sc.e ≤ (sc.T ^ 2)⁻¹ :=
      hmid.aux_sym_7415.1.1.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ aux_sym_9572 aux_sym_514))
    calc 100 * sc.e * sc.T ≤ 100 * (sc.T ^ 2)⁻¹ * sc.T := by gcongr
      _ = 100 / sc.T := by field_simp
      _ ≤ 1 := by rw [div_le_one (by linarith)]; exact hT
  have h_step_20499 := aux_sym_10207.AuxNs4287.MeasureZmodNs48.card_le_of_nnreal_lem_2 w (fun k : σ × Fin N => J k.1) (fun k => hfr.tiles k.1) h_step_43403 he
    (fun k ω => aux_decl_216 N ch q q' aux_sym_9563 (C ω, Z ω) k) h_step_12402
  rw [Fintype.card_prod, Fintype.card_fin] at h_step_20499
  have h_step_29079 : aux_sym_2804 (y.Y fun ω k => aux_decl_216 N ch q q' aux_sym_9563 (C ω, Z ω) k) ≤
      Real.sqrt (((Fintype.card σ * N : ℕ) : ℝ) * (z + 1)) + ε * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ) := by
    have h1 := aux_sym_10207.aux_sym_5838.MeasureZmodNs31.dist_le_lem_198 (y.Y fun ω k => aux_decl_216 N ch q q' aux_sym_9563 (C ω, Z ω) k)
      (w.zmodNnrealDef_11 N J fun k ω => aux_decl_216 N ch q q' aux_sym_9563 (C ω, Z ω) k)
    have h2 : aux_sym_2804 (w.zmodNnrealDef_11 N J fun k ω => aux_decl_216 N ch q q' aux_sym_9563 (C ω, Z ω) k) ≤
        Real.sqrt (((Fintype.card σ * N : ℕ) : ℝ) * (z + 1)) := by
      exact h_step_20499
    linarith
  obtain ⟨h_step_47396, hRS, h_step_6344, h_step_21322⟩ := h_step_46287 c h_step_7475 sc g S z hmid σ N a q Ω hfr hσ R D o ε (∑ j, Real.log (Q j))
    (N * ∑ j, Real.log (Q j) * ∑ α ∈ A j, integralNnrealFinsetDef_5 sc.n (a α))
    (aux_sym_6129 (y.Y fun ω k => aux_decl_216 N ch q q' aux_sym_9563 (C ω, Z ω) k) (aux_sym_9505 w.A.toAuxStruct53 C))
    (aux_sym_2804 (y.Y fun ω k => aux_decl_216 N ch q q' aux_sym_9563 (C ω, Z ω) k)) hR1 h_step_2433 hD1 aux_sym_8433 h_step_6791 h_step_38745 aux_sym_3785 hε2
    (Finset.sum_nonneg fun j _ => h_step_6634 j) hL
    (mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun j _ =>
      mul_nonneg (h_step_6634 j) (Finset.sum_nonneg fun α _ => le_of_nnreal_lem_36 _ _)))
    h_step_55401 (aux_sym_10020.aux_sym_6881 _) h_step_29079
  refine ⟨_, _, h_step_47396, hRS, h_step_6344, h_step_21322, ?_⟩
  refine aux_sym_9833.AuxNs1686.aux_sym_49.mono _ h_step_26368 le_rfl ?_ le_rfl
  rw [h_step_9408, h_step_37358, hρ, ht]
  unfold AuxNs4877.aux_decl_633
  linarith [h_step_45360]

end aux_sym_10207.AuxNs4588.MeasureZmodNs123
