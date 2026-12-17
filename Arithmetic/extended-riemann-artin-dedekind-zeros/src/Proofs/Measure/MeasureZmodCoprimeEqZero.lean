module
public import Proofs.Measure.MeasureZmodNnreal9
public import Proofs.Measure.MeasureZmodDistDefs3
public import Proofs.Measure.MeasureNnreal6
public import Proofs.Measure.MeasurableMeasureIntegrable95
public import Proofs.Measure.MeasureFilterDistEq10

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs4588.MeasureZmodNs72

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207

theorem zmod_coprime_eq_zero_lem : ∀ c : ℕ, ∀ (w : AuxNs1686), distDef_18 w.A →
    ∀ (sc : AuxStruct286) (g : aux_sym_6503) (S z : ℝ), aux_sym_7899 c sc g S z →
    ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (N : ℕ) (a : σ → ℕ → ℝ → ℝ≥0) (q Ω : σ → ℕ)
      [∀ α, NeZero (q α)], Frame c sc g S z N a q Ω → Fintype.card σ = 0 →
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
  intro c w hw sc g S z hmid σ _ _ N a q Ω _ hfr hσ J M hM1 hM2 hM3 ch q' _ h_step_39069 h_step_23821 ζ' hζ' y R D o ε hy hR1
    h_step_2433 hD1 aux_sym_8433 h_step_6791 h_step_38745 aux_sym_3785 hε2 m Q A hm hQ h_step_49029 hL hA' hprim aux_sym_9563 _ h_step_45970 hcop h_step_52059 C Z h_step_48370
  haveI : IsEmpty σ := Fintype.card_eq_zero_iff.mp hσ
  haveI : IsEmpty {k : σ × Fin N // k.1 ∈ ch} := ⟨fun k => isEmptyElim k.1.1⟩
  haveI : IsEmpty {k : σ × Fin N // k.1 ∉ ch} := ⟨fun k => isEmptyElim k.1.1⟩
  have hX : AuxNs2909 (fun o => aux_decl_216 N ch q q' aux_sym_9563 (C o, Z o)) := by
    let e : (AuxNs204 N ch q aux_sym_9563 × aux_sym_5188 N ch q q') ≃ (∀ k : σ × Fin N, ZMod (q k.1)) :=
      { toFun := aux_decl_216 N ch q q' aux_sym_9563
        invFun := fun _ => (fun k => isEmptyElim k, fun k => isEmptyElim k, fun k => isEmptyElim k)
        left_inv := fun _ => Prod.ext (funext fun k => isEmptyElim k)
          (Prod.ext (funext fun k => isEmptyElim k) (funext fun k => isEmptyElim k))
        right_inv := fun _ => funext fun k => isEmptyElim k }
    have h1 : (fun o => aux_decl_216 N ch q q' aux_sym_9563 (C o, Z o)) = e ∘ aux_sym_352 C Z := funext fun _ => rfl
    rw [h1]
    exact h_step_48370.comp (aux_lem_18682 e)
  have hfix : aux_sym_34 Z (y.Y fun o => aux_decl_216 N ch q q' aux_sym_9563 (C o, Z o)) :=
    (y.fix _ hX).mono fun _ _ _ => by
      first
        | exact funext fun k => isEmptyElim k
        | exact Prod.ext (funext fun k => isEmptyElim k) (funext fun k => isEmptyElim k)
  have hF : aux_sym_9505 w.A.toAuxStruct53 C = 0 := by
    have hC : C = fun _ => (fun k => isEmptyElim k : AuxNs204 N ch q aux_sym_9563) := funext fun _ => funext fun k => isEmptyElim k
    rw [hC]
    exact aux_eq_zero_lem_579 _
  have hpre : aux_decl_921 Z (pre N ch q q' aux_sym_9563 y (S ^ 10).toNNReal C Z) = y.Y fun o => aux_decl_216 N ch q q' aux_sym_9563 (C o, Z o) := by
    simp only [pre, hF, aux_sym_10020.eq_zero_of_nnreal_lem, aux_sym_10020.aux_sym_4274]
    exact AuxNs4126.aux_eq_lem_10327 hfix
  have hap := (hy _ hX).1
  have e1 : ((Fintype.card σ * N : ℕ) : ℝ) = 0 := by simp [hσ]
  have aux_sym_7858 : ∀ j, ∑ α ∈ A j, integralNnrealFinsetDef_5 sc.n (a α) = 0 := fun j => by simp [Finset.eq_empty_of_isEmpty (A j)]
  have hT : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have aux_sym_10464 : 0 < 2 / sc.T := div_pos two_pos (by linarith)
  rw [hpre]
  refine aux_sym_9833.AuxNs1686.aux_sym_49.mono _ hap ?_ ?_ ?_
  · simp only [e1, Real.sqrt_zero, mul_zero, zero_mul, add_zero]
    linarith
  · simp only [e1, aux_sym_7858, mul_zero, zero_mul, Finset.sum_const_zero, sub_zero, add_zero, le_refl]
  · linarith

end aux_sym_10207.AuxNs4588.MeasureZmodNs72
