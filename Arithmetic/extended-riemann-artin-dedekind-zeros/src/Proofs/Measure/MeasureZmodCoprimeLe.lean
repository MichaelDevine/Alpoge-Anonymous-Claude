module
public import Proofs.Measure.MeasureZmodNnreal9
public import Proofs.Measure.MeasureZmodDistDefs3
public import Proofs.Measure.MeasureNnreal6
public import Proofs.Measure.MeasurableMeasureIntegrable95
public import Proofs.Measure.MeasureZmodCoprime5
public import Proofs.Measure.MeasureZmodNnreal11
public import Proofs.Measure.MeasureZmodDistLe40
public import Proofs.Measure.MeasureNnrealEq2
public import Proofs.Measure.MeasureZmodNnreal16
public import Proofs.Measure.MeasurePrimeFilterLe12

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs4588

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207

theorem zmod_coprime_le_lem (hH : expNnrealDef_4) : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : AuxNs1686), distDef_18 w.A →
    ∀ (sc : AuxStruct286) (g : aux_sym_6503) (S z : ℝ), aux_sym_7899 c sc g S z →
    ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (N : ℕ) (a : σ → ℕ → ℝ → ℝ≥0) (q Ω : σ → ℕ)
      [∀ α, NeZero (q α)], Frame c sc g S z N a q Ω →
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
    ∀ (aux_sym_9563 : σ → ℕ) [∀ α, NeZero (aux_sym_9563 α)], (∀ α ∈ ch, ∀ P ∈ sc.ω.S, Nat.Coprime (aux_sym_9563 α) P) →
      (∀ α ∈ ch, (aux_sym_9563 α : ℝ) * q' α * (g.β * sc.T) ^ (2 * c) ≤ q α) →
    ∀ (C : aux_sym_1797 → AuxNs204 N ch q aux_sym_9563) (Z : aux_sym_1797 → aux_sym_5188 N ch q q'), AuxNs2909 (aux_sym_352 C Z) →
      dist (aux_decl_921 Z (pre N ch q q' aux_sym_9563 y (S ^ 10).toNNReal C Z))
          ((AuxStruct302.box (AuxStruct302.aux_decl_151 fun k : {k : σ × Fin N // k.1 ∈ ch} => (ζ' k.1.1 k.2).toAuxStruct302)
            (AuxStruct302.aux_decl_151 fun k : {k : σ × Fin N // k.1 ∉ ch} => (J k.1.1).toAuxStruct302)).Y Z) ≤
        (ε + S ^ 10 * sc.T ^ (-(1 / 4 : ℝ))) * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ) := by
  obtain ⟨c₀, hc₀⟩ := MeasureZmodNs61.zmod_coprime_le_lem_6 hH
  refine ⟨c₀, ?_⟩
  intro c hc w hw sc g S z h_step_8966 σ _ _ N a q Ω _ h_step_34781 J M hM h_step_11176 h_step_53537 ch q' _ h5 h_step_22689 ζ' hζ' y R D o ε hy
    hR1 hRT hD0 h_step_24382 h_step_6475 ho hε0 aux_sym_3785 aux_sym_9563 _ hcop h_step_52059 C Z h_step_48370
  obtain ⟨X₁, E, X', hU, hrm, h_step_39879, hch, hoff⟩ := AuxNs4588.aux_lem_20899 N ch q q' aux_sym_9563 w C Z h_step_48370
  set ρ : ℝ≥0 := (S ^ 10).toNNReal with hρ
  have h_step_4953 : (100 : ℝ) ≤ S := h_step_8966.fld_935.trans h_step_8966.aux_sym_7790
  have hT : 0 < sc.T := by linarith [sc.aux_sym_5686]
  have h_step_36804 : 1 ≤ ρ := by
    rw [hρ, ← Real.toNNReal_one]
    exact Real.toNNReal_le_toNNReal (one_le_pow₀ (by linarith))
  have hδ : ∀ (k : σ × Fin N) (hk : k.1 ∈ ch),
      dist ((J k.1).Y (zmodFinsetDef_18 ch X₁ E X' k) ⊞₂ ρ • aux_sym_9505 w.A.toAuxStruct53 (aux_sym_352 (X₁ k) (E k)))
        ((ζ' k.1 hk).Y (X' k) ⊞₂ ρ • aux_sym_9505 w.A.toAuxStruct53 (aux_sym_352 (X₁ k) (E k))) ^ 2 ≤ 100 / Real.sqrt sc.T := by
    intro k hk
    have h_step_22528 : AuxNs2909 (fun o => (X₁ k o, E k o, X' k o)) :=
      ((aux_iff_lem_1763 (E := fun k o => (X₁ k o, E k o, X' k o))).1 hU).1 k
    have h1 := (hc₀ c hc w hw sc g S z h_step_8966 (a k.1) (h_step_34781.tiles k.1) (q k.1) (h_step_34781.log_fld_15 k.1) (J k.1) (M k.1)
      (hM k.1) (h_step_11176 k.1) (h_step_53537 k.1) (q' k.1) (h5 k.1 hk) (ζ' k.1 hk) (hζ' k.1 hk) (aux_sym_9563 k.1) (hcop k.1 hk)
      (h_step_52059 k.1 hk) (X₁ k) (E k) (X' k) h_step_22528).2 ρ h_step_36804
    have hrv : zmodFinsetDef_18 ch X₁ E X' k = fun o => X₁ k o + ((E k o).val : ZMod (q k.1)) +
        ((aux_sym_9563 k.1 * (X' k o).val : ℕ) : ZMod (q k.1)) := by
      funext o
      simp only [zmodFinsetDef_18, if_pos hk]
    rw [hrv]
    exact h1
  have aux_sym_8200 := AuxNs3689.dist_finset_le_of_zmod_lem_2 J ζ' X₁ E X' hU ρ (by positivity) hδ
  have aux_sym_8526 := AuxNs3689.finset_mem_of_zmod_nnreal_lem J ζ' Z X₁ E X' hU (fun k hk ω => (hch k hk ω).2.2) hoff
  have h_step_7080 : AuxNs2909 (fun ω k => zmodFinsetDef_18 ch X₁ E X' k ω) := AuxNs3689.of_zmod_lem_100 X₁ E X' hU
  have h_step_33282 := (hy (fun ω k => zmodFinsetDef_18 ch X₁ E X' k ω) h_step_7080).2
  have h_step_50909 : (fun o => AuxNs4588.aux_decl_216 N ch q q' aux_sym_9563 (C o, Z o)) = fun o k => zmodFinsetDef_18 ch X₁ E X' k o := by
    funext o k
    exact hrm k o
  have hpre : AuxNs4588.pre N ch q q' aux_sym_9563 y ρ C Z =
      y.Y (fun o k => zmodFinsetDef_18 ch X₁ E X' k o) ⊞₂ ρ • w.zmodFinsetDef_3 ch X₁ E := by
    unfold AuxNs4588.pre
    rw [h_step_50909, h_step_39879]
  have hcan := AuxNs3689.eq_of_nnreal_lem_406 (w := w)
    (AuxStruct302.box (AuxStruct302.aux_decl_151 fun k : {k : σ × Fin N // k.1 ∈ ch} => (ζ' k.1.1 k.2).toAuxStruct302)
      (AuxStruct302.aux_decl_151 fun k : {k : σ × Fin N // k.1 ∉ ch} => (J k.1.1).toAuxStruct302)) C Z h_step_48370 ρ
  have aux_sym_1930 : (0 : ℝ) ≤ ((Fintype.card σ * N : ℕ) : ℝ) := Nat.cast_nonneg _
  have hsq : (sc.T ^ (-(1 / 4 : ℝ))) ^ 2 = (Real.sqrt sc.T)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hT.le, Real.sqrt_eq_rpow, ← Real.rpow_neg hT.le]
    norm_num
  have h_step_14798 : (100 : ℝ) ≤ S ^ 20 := h_step_4953.trans (le_self_pow₀ (by linarith) (by norm_num))
  have key : 100 / Real.sqrt sc.T ≤ (S ^ 10 * sc.T ^ (-(1 / 4 : ℝ))) ^ 2 := by
    rw [mul_pow, hsq, ← pow_mul, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right h_step_14798 (inv_nonneg.2 (Real.sqrt_nonneg _))
  have hB : 0 ≤ S ^ 10 * sc.T ^ (-(1 / 4 : ℝ)) * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ) :=
    mul_nonneg (mul_nonneg (pow_nonneg (by linarith) _) (Real.rpow_nonneg hT.le _)) (Real.sqrt_nonneg _)
  have h2 : dist (w.zmodNnrealDef_11 N J (zmodFinsetDef_18 ch X₁ E X') ⊞₂ ρ • w.zmodFinsetDef_3 ch X₁ E)
      ((aux_sym_4518 Finset.univ fun k : σ × Fin N =>
        if h : k.1 ∈ ch then (ζ' k.1 h).Y (X' k) else (J k.1).Y (X₁ k)) ⊞₂ ρ • w.zmodFinsetDef_3 ch X₁ E) ≤
      S ^ 10 * sc.T ^ (-(1 / 4 : ℝ)) * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ) := by
    refine (pow_le_pow_iff_left₀ dist_nonneg hB two_ne_zero).1 ?_
    rw [mul_pow, Real.sq_sqrt aux_sym_1930]
    calc _ ≤ ((Fintype.card σ * N : ℕ) : ℝ) * (100 / Real.sqrt sc.T) := aux_sym_8200
      _ ≤ ((Fintype.card σ * N : ℕ) : ℝ) * (S ^ 10 * sc.T ^ (-(1 / 4 : ℝ))) ^ 2 :=
        mul_le_mul_of_nonneg_left key aux_sym_1930
      _ = _ := mul_comm _ _
  have h1 : dist (y.Y (fun o k => zmodFinsetDef_18 ch X₁ E X' k o) ⊞₂ ρ • w.zmodFinsetDef_3 ch X₁ E)
      (w.zmodNnrealDef_11 N J (zmodFinsetDef_18 ch X₁ E X') ⊞₂ ρ • w.zmodFinsetDef_3 ch X₁ E) ≤
      ε * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ) :=
    (aux_sym_4249.aux_sym_1256.AuxNs1721.dist_lem_17 _ _ _).trans h_step_33282
  calc dist (aux_decl_921 Z (AuxNs4588.pre N ch q q' aux_sym_9563 y ρ C Z))
        ((AuxStruct302.box (AuxStruct302.aux_decl_151 fun k : {k : σ × Fin N // k.1 ∈ ch} => (ζ' k.1.1 k.2).toAuxStruct302)
          (AuxStruct302.aux_decl_151 fun k : {k : σ × Fin N // k.1 ∉ ch} => (J k.1.1).toAuxStruct302)).Y Z)
      = dist (aux_decl_921 Z (AuxNs4588.pre N ch q q' aux_sym_9563 y ρ C Z))
        (aux_decl_921 Z ((AuxStruct302.box (AuxStruct302.aux_decl_151 fun k : {k : σ × Fin N // k.1 ∈ ch} => (ζ' k.1.1 k.2).toAuxStruct302)
          (AuxStruct302.aux_decl_151 fun k : {k : σ × Fin N // k.1 ∉ ch} => (J k.1.1).toAuxStruct302)).Y Z ⊞₂ ρ • aux_sym_9505 w.A.toAuxStruct53 C)) := by
        rw [hcan]
    _ ≤ dist (AuxNs4588.pre N ch q q' aux_sym_9563 y ρ C Z)
        ((AuxStruct302.box (AuxStruct302.aux_decl_151 fun k : {k : σ × Fin N // k.1 ∈ ch} => (ζ' k.1.1 k.2).toAuxStruct302)
          (AuxStruct302.aux_decl_151 fun k : {k : σ × Fin N // k.1 ∉ ch} => (J k.1.1).toAuxStruct302)).Y Z ⊞₂ ρ • aux_sym_9505 w.A.toAuxStruct53 C) :=
        aux_sym_4249.aux_sym_1256.AuxNs1721.dist_le_lem_83 Z _ _
    _ ≤ dist (y.Y (fun o k => zmodFinsetDef_18 ch X₁ E X' k o) ⊞₂ ρ • w.zmodFinsetDef_3 ch X₁ E)
          (w.zmodNnrealDef_11 N J (zmodFinsetDef_18 ch X₁ E X') ⊞₂ ρ • w.zmodFinsetDef_3 ch X₁ E) +
        dist (w.zmodNnrealDef_11 N J (zmodFinsetDef_18 ch X₁ E X') ⊞₂ ρ • w.zmodFinsetDef_3 ch X₁ E)
          ((aux_sym_4518 Finset.univ fun k : σ × Fin N =>
            if h : k.1 ∈ ch then (ζ' k.1 h).Y (X' k) else (J k.1).Y (X₁ k)) ⊞₂ ρ • w.zmodFinsetDef_3 ch X₁ E) := by
        rw [hpre, h_step_39879, aux_sym_8526]
        exact dist_triangle _ _ _
    _ ≤ ε * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ) +
        S ^ 10 * sc.T ^ (-(1 / 4 : ℝ)) * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ) := add_le_add h1 h2
    _ = (ε + S ^ 10 * sc.T ^ (-(1 / 4 : ℝ))) * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ) := by ring

end aux_sym_10207.AuxNs4588
