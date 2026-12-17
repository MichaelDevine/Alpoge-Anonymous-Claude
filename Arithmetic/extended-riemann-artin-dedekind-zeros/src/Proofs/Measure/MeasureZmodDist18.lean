module
public import Proofs.Measure.MeasureZmodNnreal9
public import Proofs.Measure.MeasureZmodDistDefs3
public import Proofs.Measure.MeasureNnreal6
public import Proofs.Measure.MeasurableMeasureIntegrable95
public import Proofs.Measure.MeasureDistLogLe18
public import Proofs.Measure.MeasureZmodNnrealLe8
public import Proofs.Measure.MeasureDistLogDefs
public import Proofs.Metric.DistNnreal4
public import Proofs.Finset.LogNnrealFinsetEq2
public import Proofs.Measure.MeasureZmodPrimeEq60
public import Proofs.Measure.MeasureZmodLog11
public import Proofs.Measure.MeasureFilterDistEqZero4

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs4588.MeasureZmodNs20

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207

private theorem of_zmod_lem_100 {σ : Type} [Fintype σ] [DecidableEq σ] {N : ℕ} {q q' aux_sym_9563 : σ → ℕ}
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

theorem zmod_dist_le_lem_8 (hH : expNnrealDef_4) : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : AuxNs1686), distDef_18 w.A →
    ∀ (sc : AuxStruct286) (g : aux_sym_6503) (S z : ℝ), aux_sym_7899 c sc g S z →
    ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (N : ℕ) (a : σ → ℕ → ℝ → ℝ≥0) (q Ω : σ → ℕ)
      [∀ α, NeZero (q α)], Frame c sc g S z N a q Ω →
    ∀ (J : ∀ α, w.AuxNs3805 sc (q α) (a α)) (ch : Finset σ) (q' : σ → ℕ) [∀ α, NeZero (q' α)]
      (m : ℕ) (Q : Fin m → Nat.Primes) (A : Fin m → Finset σ), Function.Injective Q →
      (∀ j, sc.T / 4 ≤ (Q j : ℝ) ∧ (Q j : ℝ) ≤ sc.T) → (∀ j, A j ⊆ ch) →
      (∀ j, ∀ X : ∀ k : σ × Fin N, aux_sym_1797 → ZMod (q k.1), AuxNs2909 (fun ω k => X k ω) →
        N * ∑ α ∈ A j, integralNnrealFinsetDef_5 sc.n (a α) - 2 * ((Fintype.card σ * N : ℕ) : ℝ) * g.β / z ^ 2 ≤
          w.auxDef_10495 (Q j) (w.zmodNnrealDef_11 N J X) (w.aux_decl_8 N (expDef_80 sc g) Ω (Q j) (A j) X)) →
    ∀ (aux_sym_9563 : σ → ℕ) [∀ α, NeZero (aux_sym_9563 α)], (∀ α ∈ ch, aux_sym_9563 α = finsetProdDef_17 Q A α) →
      (∀ α ∈ ch, (aux_sym_9563 α : ℝ) * q' α * (g.β * sc.T) ^ (2 * c) ≤ q α) →
    ∀ (C : aux_sym_1797 → AuxNs204 N ch q aux_sym_9563) (Z : aux_sym_1797 → aux_sym_5188 N ch q q'), AuxNs2909 (aux_sym_352 C Z) →
    ∀ (y₀ : w.A.M.F) (ε Hx : ℝ), 0 ≤ ε →
      dist y₀ (w.zmodNnrealDef_11 N J fun k ω => aux_decl_216 N ch q q' aux_sym_9563 (C ω, Z ω) k) ≤
        ε * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ) →
      aux_sym_2804 (aux_sym_9505 w.A.toAuxStruct53 C) ^ 2 ≤ Hx →
    ∀ j, N * ∑ α ∈ A j, integralNnrealFinsetDef_5 sc.n (a α) - 2 * ((Fintype.card σ * N : ℕ) : ℝ) * g.β / z ^ 2 -
        ((Fintype.card σ * N : ℕ) : ℝ) * g.β / S ^ 2 -
        ε * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ) * expDef_80 sc g * Real.sqrt Hx ≤
      w.auxDef_10495 (Q j) y₀ ((expDef_80 sc g).toNNReal • aux_sym_9505 w.A.toAuxStruct53 C) := by
  obtain ⟨c₀, hR⟩ := zmod_nnreal_le_lem_2 hH
  refine ⟨c₀, ?_⟩
  intro c hc w hw sc g S z h_step_8966 σ _ _ N a q Ω _ h_step_34781 J ch q' _ m Q A hQ h_step_49029 hA hyp aux_sym_9563 _ h_step_45970 h_step_48168 C Z h_step_48370 y₀ ε Hx
    hε hy₀ h_step_39941 j
  obtain ⟨X₁, E, X', hU, hrm, h_step_39879, -, -⟩ := AuxNs4588.aux_lem_20899 N ch q q' aux_sym_9563 w C Z h_step_48370
  have hUV : AuxNs2909 (fun ω k => zmodFinsetDef_18 ch X₁ E X' k ω) := of_zmod_lem_100 ch X₁ E X' hU
  have h1 := hyp j (zmodFinsetDef_18 ch X₁ E X') hUV
  have h2 := hR c hc w hw sc g S z h_step_8966 σ N a q Ω h_step_34781 J ch q' aux_sym_9563 m Q A hQ h_step_49029 hA h_step_45970 h_step_48168 X₁ E X' hU j
  rw [← h_step_39879] at h2
  have h_step_20499 : w.zmodNnrealDef_11 N J (fun k ω => aux_decl_216 N ch q q' aux_sym_9563 (C ω, Z ω) k) = w.zmodNnrealDef_11 N J (zmodFinsetDef_18 ch X₁ E X') := by
    congr 1; funext k ω; exact hrm k ω
  rw [h_step_20499] at hy₀
  set y := w.zmodNnrealDef_11 N J (zmodFinsetDef_18 ch X₁ E X') with hy
  set t : ℝ := expDef_80 sc g with ht
  set x := t.toNNReal • aux_sym_9505 w.A.toAuxStruct53 C with hx
  have aux_sym_9449 : 0 ≤ t := by
    rw [ht]; unfold expDef_80
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) g.fld_2271.le) (Real.exp_pos _).le
  have hxm : x.aux_sym_181 = 0 := by
    rw [hx, aux_sym_6440.aux_sym_1080, aux_eq_zero_lem_1234 w.A.toAuxStruct53 (aux_sym_1069.aux_sym_9113 h_step_48370).1, mul_zero]
  have key := ((w.A.pl (Q j)).dist_nnreal_eq_zero_lem y y₀).2.2.2.2 ((w.A.pl (Q j)).aux_sym_344 x) AuxNs423.o
    ((w.A.pl (Q j)).dist_nnreal_eq_zero_lem x x).2.1 (w.A.pl (Q j)).aux_eq_zero_lem_1065
  simp only [(w.A.pl (Q j)).aux_eq_zero_lem_492, sub_zero] at key
  rw [(w.A.pl (Q j)).dist_eq_lem_21, aux_eq_lem_12444 hxm] at key
  have hc' : dist y.aux_sym_2728 y₀.aux_sym_2728 ≤ dist y y₀ := aux_sym_6440.dist_le_lem_184 (aux_eq_lem_4943 w.A) y y₀
  have h_step_27243 : aux_sym_2804 (aux_sym_9505 w.A.toAuxStruct53 C) ≤ Real.sqrt Hx := by
    have := Real.abs_le_sqrt h_step_39941
    rwa [abs_of_nonneg (aux_sym_10020.aux_sym_6881 _)] at this
  have hnx : aux_sym_2804 x = t * aux_sym_2804 (aux_sym_9505 w.A.toAuxStruct53 C) := by
    rw [hx, aux_sym_10020.aux_eq_lem_14871, Real.coe_toNNReal _ aux_sym_9449]
  have hd : dist y y₀ ≤ ε * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ) := by rw [dist_comm]; exact hy₀
  have aux_sym_8200 : dist y.aux_sym_2728 y₀.aux_sym_2728 * aux_sym_2804 x ≤
      ε * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ) * t * Real.sqrt Hx := by
    rw [hnx]
    calc dist y.aux_sym_2728 y₀.aux_sym_2728 * (t * aux_sym_2804 (aux_sym_9505 w.A.toAuxStruct53 C))
        ≤ (ε * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ)) * (t * Real.sqrt Hx) :=
          mul_le_mul (hc'.trans hd) (mul_le_mul_of_nonneg_left h_step_27243 aux_sym_9449)
            (mul_nonneg aux_sym_9449 (aux_sym_10020.aux_sym_6881 _)) (mul_nonneg hε (Real.sqrt_nonneg _))
      _ = ε * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ) * t * Real.sqrt Hx := by ring
  have hb : w.auxDef_10495 (Q j) y x - w.auxDef_10495 (Q j) y₀ x ≤
      ε * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ) * t * Real.sqrt Hx := by
    unfold AuxNs1686.auxDef_10495
    exact (le_abs_self _).trans (key.trans aux_sym_8200)
  linarith

end aux_sym_10207.AuxNs4588.MeasureZmodNs20
