module
public import Proofs.Measure.MeasureZmodNnreal9
public import Proofs.Measure.MeasureZmodDistDefs3
public import Proofs.Measure.MeasureNnreal6
public import Proofs.Measure.MeasurableMeasureIntegrable95
public import Proofs.Measure.MeasureZmodCoprime6
public import Proofs.Measure.MeasureZmodCoprimeEqZero
public import Proofs.Measure.MeasureLogSqrtLe8

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs4588

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207

theorem zmod_coprime_le_lem_2 (hH : expNnrealDef_4) : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : AuxNs1686), distDef_18 w.A →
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
    ∀ (m : ℕ) (Q : Fin m → Nat.Primes) (A : Fin m → Finset σ), (m : ℝ) ≤ z → Function.Injective Q →
      (∀ j, sc.T / 4 ≤ (Q j : ℝ) ∧ (Q j : ℝ) ≤ sc.T) → ∑ j, Real.log (Q j) ≤ 2 * z → (∀ j, A j ⊆ ch) →
      (∀ j, ∀ X : ∀ k : σ × Fin N, aux_sym_1797 → ZMod (q k.1), AuxNs2909 (fun ω k => X k ω) →
        N * ∑ α ∈ A j, integralNnrealFinsetDef_5 sc.n (a α) - 2 * ((Fintype.card σ * N : ℕ) : ℝ) * g.β / z ^ 2 ≤
          w.auxDef_10495 (Q j) (w.zmodNnrealDef_11 N J X) (w.aux_decl_8 N (expDef_80 sc g) Ω (Q j) (A j) X)) →
    ∀ (aux_sym_9563 : σ → ℕ) [∀ α, NeZero (aux_sym_9563 α)], (∀ α ∈ ch, aux_sym_9563 α = finsetProdDef_17 Q A α) →
      (∀ α ∈ ch, ∀ P ∈ sc.ω.S, Nat.Coprime (aux_sym_9563 α) P) →
      (∀ α ∈ ch, (aux_sym_9563 α : ℝ) * q' α * (g.β * sc.T) ^ (2 * c) ≤ q α) →
    ∀ (C : aux_sym_1797 → AuxNs204 N ch q aux_sym_9563) (Z : aux_sym_1797 → aux_sym_5188 N ch q q'), AuxNs2909 (aux_sym_352 C Z) →
      w.aux_sym_49 (aux_decl_921 Z (pre N ch q q' aux_sym_9563 y (S ^ 10).toNNReal C Z))
        (2 * R + S ^ 11 * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ) * Real.log sc.T)
        (D - N * ∑ j, Real.log (Q j) * ∑ α ∈ A j, integralNnrealFinsetDef_5 sc.n (a α) +
          ((Fintype.card σ * N : ℕ) : ℝ) * g.β * (20 * ε * sc.n * z ^ 2 + 10 / z))
        (o + 2 / sc.T) := by
  obtain ⟨aux_sym_10311, hA⟩ := MeasureZmodNs123.zmod_coprime_le_lem_4 hH
  obtain ⟨aux_sym_519, hB⟩ := MeasureLogNs11.aux_le_lem_4622
  refine ⟨max aux_sym_10311 aux_sym_519, ?_⟩
  intro c hc w hw sc g S z hmid σ _ _ N a q Ω _ hfr J M hM1 hM2 hM3 ch q' _ h_step_39069 h_step_23821 ζ' hζ' y R D o ε hy hR1
    h_step_2433 hD1 aux_sym_8433 h_step_6791 h_step_38745 aux_sym_3785 hε2 m Q A hm hQ h_step_49029 hL hA' hprim aux_sym_9563 _ h_step_45970 hcop h_step_52059 C Z h_step_48370
  by_cases hσ : Fintype.card σ = 0
  · exact MeasureZmodNs72.zmod_coprime_eq_zero_lem c w hw sc g S z hmid σ N a q Ω hfr hσ J M hM1 hM2 hM3 ch q' h_step_39069 h_step_23821 ζ'
      hζ' y R D o ε hy hR1 h_step_2433 hD1 aux_sym_8433 h_step_6791 h_step_38745 aux_sym_3785 hε2 m Q A hm hQ h_step_49029 hL hA' hprim aux_sym_9563 h_step_45970 hcop h_step_52059 C Z h_step_48370
  obtain ⟨R₁, D₁, hR₁, hR₁', h_step_41229, h_step_9364, hap⟩ := hA c (le_of_max_le_left hc) w hw sc g S z hmid σ N a q Ω hfr
    (Nat.pos_of_ne_zero hσ) J M hM1 hM2 hM3 ch q' h_step_39069 h_step_23821 ζ' hζ' y R D o ε hy hR1 h_step_2433 hD1 aux_sym_8433 h_step_6791 h_step_38745 aux_sym_3785 hε2
    m Q A hm hQ h_step_49029 hL hA' hprim aux_sym_9563 h_step_45970 hcop h_step_52059 C Z h_step_48370
  have hS : (1 : ℝ) ≤ S := by linarith [hmid.fld_935, hmid.aux_sym_7790]
  have hN : (1 : ℝ) ≤ N := le_trans (one_le_pow₀ hS) hfr.aux_sym_3267
  have hcs : (1 : ℝ) ≤ Fintype.card σ := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hσ
  have h_step_24035 : (1 : ℝ) ≤ ((Fintype.card σ * N : ℕ) : ℝ) := by
    push_cast
    nlinarith
  have hP := hB c (le_of_max_le_right hc) w sc g S z hmid ((Fintype.card σ * N : ℕ) : ℝ) h_step_24035 Z h_step_48370.snd _ R₁ D₁ _ hap hR₁ h_step_41229
  have hT : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have aux_sym_9572 : 1 / (2 * sc.T) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith
  have aux_sym_8526 : ((Fintype.card σ * N : ℕ) : ℝ) * g.β * (20 * ε * sc.n * z ^ 2 + 9 / z) + ((Fintype.card σ * N : ℕ) : ℝ) * g.β / z =
      ((Fintype.card σ * N : ℕ) : ℝ) * g.β * (20 * ε * sc.n * z ^ 2 + 10 / z) := by
    ring
  refine aux_sym_9833.AuxNs1686.aux_sym_49.mono _ hP ?_ ?_ (le_of_eq (by ring))
  · linarith
  · linarith

end aux_sym_10207.AuxNs4588
