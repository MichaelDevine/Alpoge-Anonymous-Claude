module

public import Proofs.Measure.MeasureZmodNnreal9
public import Proofs.Measure.MeasureZmodDistDefs3
public import Proofs.Measure.MeasureNnreal6
public import Proofs.Measure.MeasurableMeasureIntegrable95
public import Proofs.Measure.MeasureDistLogLe18
public import Proofs.Measure.MeasureZmodNnrealLe8
public import Proofs.Measure.MeasureDistLogDefs
public import Proofs.Measure.MeasureZmodCoprime5
import Proofs.Measure.MeasureZmodCoprimeEq2
import Proofs.ZMod.ZmodNnrealFinsetEqZero
import Proofs.Finset.LogNnrealFinsetEq2
import Proofs.ZMod.ZmodFinsetCard20
import Proofs.Metric.DistNnrealFinset19

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs4588.MeasureZmodNs57

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207

namespace AuxNs3431

theorem aux_lem_26484 {A : aux_sym_279} {Γ Δ : Type} {Y : aux_sym_1797 → Γ} {Z : aux_sym_1797 → Δ} (h : auxDef_10189 Y Z) {y : A.M.F}
    (hy : aux_sym_34 Y y) : aux_sym_34 Z y := by
  intro g hg
  apply hy g
  funext ω
  exact h _ _ (congrFun hg ω)

end AuxNs3431

open AuxNs3431 in
theorem zmod_coprime_le_lem_7 (hH : expNnrealDef_4) : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : AuxNs1686), distDef_18 w.A →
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
    ∀ (m : ℕ) (Q : Fin m → Nat.Primes) (A : Fin m → Finset σ), (m : ℝ) ≤ z → Function.Injective Q →
      (∀ j, sc.T / 4 ≤ (Q j : ℝ) ∧ (Q j : ℝ) ≤ sc.T) → ∑ j, Real.log (Q j) ≤ 2 * z → (∀ j, A j ⊆ ch) →
    ∀ (aux_sym_9563 : σ → ℕ) [∀ α, NeZero (aux_sym_9563 α)], (∀ α ∈ ch, aux_sym_9563 α = finsetProdDef_17 Q A α) →
      (∀ α ∈ ch, ∀ P ∈ sc.ω.S, Nat.Coprime (aux_sym_9563 α) P) →
      (∀ α ∈ ch, (aux_sym_9563 α : ℝ) * q' α * (g.β * sc.T) ^ (2 * c) ≤ q α) →
    ∀ (C : aux_sym_1797 → AuxNs204 N ch q aux_sym_9563) (Z : aux_sym_1797 → aux_sym_5188 N ch q q'), AuxNs2909 (aux_sym_352 C Z) →
      aux_sym_6129 (w.zmodNnrealDef_11 N J fun k ω => aux_decl_216 N ch q q' aux_sym_9563 (C ω, Z ω) k) (aux_sym_9505 w.A.toAuxStruct53 C) ≤
        100 * ((Fintype.card σ * N : ℕ) : ℝ) / Real.sqrt sc.T := by
  classical
  obtain ⟨c₁, h₁⟩ := aux_sym_10207.MeasureZmodNs61.zmod_coprime_le_lem_6 hH
  refine ⟨c₁, ?_⟩
  intro c hc w hw sc g S z h_step_8966 σ _ _ N a q Ω _ hF J M hM h_step_12873 h_step_4686 ch q' _ h_step_39069 h_step_23821 ζ' hζ' m Q A _ _ _ _ _ aux_sym_9563 _
    _ hcop h_step_52059 C Z h_step_48370
  obtain ⟨X₁, E, X', hU, h_step_18435, hcell, -, -⟩ := aux_lem_20899 N ch q q' aux_sym_9563 w C Z h_step_48370
  have aux_sym_6589 : (fun k ω => aux_decl_216 N ch q q' aux_sym_9563 (C ω, Z ω) k) = zmodFinsetDef_18 ch X₁ E X' :=
    funext fun k => funext fun ω => h_step_18435 k ω
  rw [aux_sym_6589, hcell]
  set V : ∀ k : σ × Fin N, aux_sym_1797 → ZMod (q k.1) × ZMod (aux_sym_9563 k.1) × ZMod (q' k.1) :=
    fun k ω => (X₁ k ω, E k ω, X' k ω) with h_step_49860
  have hUV : AuxNs2909 fun ω k => V k ω := hU
  have h_step_23585 : AuxNs2970 V := (aux_iff_lem_1763.1 hUV).2
  have h_step_43665 : ∀ k, AuxNs2909 (V k) := (aux_iff_lem_1763.1 hUV).1
  have h_step_52766 : ∀ k, AuxNs2909 (zmodFinsetDef_18 ch X₁ E X' k) := by
    intro k
    let hk : ZMod (aux_sym_9563 k.1) × ZMod (q' k.1) → ZMod (q k.1) := fun b =>
      if k.1 ∈ ch then (b.1.val : ZMod (q k.1)) + ((aux_sym_9563 k.1 * b.2.val : ℕ) : ZMod (q k.1)) else 0
    let e : ZMod (q k.1) × ZMod (aux_sym_9563 k.1) × ZMod (q' k.1) ≃ ZMod (q k.1) × ZMod (aux_sym_9563 k.1) × ZMod (q' k.1) :=
      { toFun := fun p => (p.1 + hk p.2, p.2)
        invFun := fun p => (p.1 - hk p.2, p.2)
        left_inv := fun p => by simp
        right_inv := fun p => by simp }
    have h1 := aux_sym_1069.aux_lem_17925 (h_step_43665 k) e
    have h2 : (fun ω => e (V k ω)) = aux_sym_352 (zmodFinsetDef_18 ch X₁ E X' k) (fun ω => (E k ω, X' k ω)) := by
      funext ω
      simp only [e, hk, Equiv.coe_fn_mk, zmodFinsetDef_18, aux_sym_352, h_step_49860]
      by_cases hk' : k.1 ∈ ch <;> simp [hk', add_assoc]
    rw [h2] at h1
    exact AuxNs2909.aux_decl_90 h1
  have h_step_55675 : ∀ k, auxDef_10189 (zmodFinsetDef_18 ch X₁ E X' k) (V k) := by
    intro k ω ω' h
    simp only [h_step_49860, Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3⟩ := h
    simp only [zmodFinsetDef_18, h1, h2, h3]
  let aux_sym_3824 : ∀ k : σ × Fin N, ZMod (q k.1) × ZMod (aux_sym_9563 k.1) × ZMod (q' k.1) → ZMod (q k.1) × ZMod (aux_sym_9563 k.1) :=
    fun _ x => (x.1, x.2.1)
  have hV2 : AuxNs2970 fun k => aux_sym_3824 k ∘ V k := aux_sym_9833.aux_lem_30452 h_step_23585 aux_sym_3824
  have hL2 : ∀ k, Loc (aux_sym_3824 k ∘ V k) := hV2.1
  have h_step_16059 : ∀ k, aux_sym_352 (X₁ k) (E k) = aux_sym_3824 k ∘ V k := fun k => funext fun ω => rfl
  obtain ⟨𝒦, h_step_11735, hmem, -⟩ := aux_mem_lem_1470 (W := w.A.toAuxStruct53) hV2
    (x := fun k => aux_sym_9505 w.A.toAuxStruct53 (aux_sym_3824 k ∘ V k)) fun k => ⟨aux_lem_13361 (hL2 k), aux_sym_9660 (hL2 k)⟩
  set y : σ × Fin N → w.A.M.F := fun k => if k.1 ∈ ch then aux_sym_9505 w.A.toAuxStruct53 (aux_sym_352 (X₁ k) (E k)) else 0
    with h_step_11123
  have hcp : w.zmodFinsetDef_3 ch X₁ E = aux_sym_4518 Finset.univ y := by
    unfold AuxNs1686.zmodFinsetDef_3
    exact MeasureZmodNs28.finset_eq_lem_82 h_step_11735 (fun k : σ × Fin N => k.1 ∈ ch) fun k _ => by rw [h_step_16059 k]; exact hmem k
  set x : σ × Fin N → w.A.M.F := fun k => (J k.1).Y (zmodFinsetDef_18 ch X₁ E X' k) with h_step_5469
  have hx : ∀ k, (x k).aux_sym_181 = 0 ∧ aux_sym_34 (V k) (x k) := fun k =>
    ⟨(J k.1).mean _ (h_step_52766 k), aux_lem_26484 (h_step_55675 k) ((J k.1).fix _ (h_step_52766 k))⟩
  have hy : ∀ k, (y k).aux_sym_181 = 0 ∧ aux_sym_34 (V k) (y k) := by
    intro k
    by_cases hk : k.1 ∈ ch
    · simp only [h_step_11123, if_pos hk]
      rw [h_step_16059 k]
      refine ⟨aux_sym_9833.aux_eq_zero_lem_1234 _ (hL2 k), aux_lem_26484 (fun ω ω' h => by simp only [Function.comp, h]) (aux_sym_9660 (hL2 k))⟩
    · simp only [h_step_11123, if_neg hk]
      exact ⟨aux_sym_6440.aux_sym_8397, (aux_lem_5172 _).1.zero⟩
  have h_step_20499 : w.zmodNnrealDef_11 N J (zmodFinsetDef_18 ch X₁ E X') = aux_sym_4518 Finset.univ x := by
    unfold AuxNs1686.zmodNnrealDef_11 AuxNs1686.nnrealFinsetDef
    rfl
  rw [h_step_20499, hcp, (aux_sym_9833.aux_sym_2044 h_step_23585 hx hy).2.2]
  have aux_sym_4786 : 0 ≤ 100 / Real.sqrt sc.T := by positivity
  have h_step_12338 : ∀ k : σ × Fin N, aux_sym_6129 (x k) (y k) ≤ 100 / Real.sqrt sc.T := by
    intro k
    by_cases hk : k.1 ∈ ch
    · have h_step_43767 := (h₁ c hc w hw sc g S z h_step_8966 (a k.1) (hF.tiles k.1) (q k.1) (hF.log_fld_15 k.1) (J k.1) (M k.1)
        (hM k.1) (h_step_12873 k.1) (h_step_4686 k.1) (q' k.1) (h_step_39069 k.1 hk) (ζ' k.1 hk) (hζ' k.1 hk) (aux_sym_9563 k.1) (hcop k.1 hk)
        (h_step_52059 k.1 hk) (X₁ k) (E k) (X' k) (h_step_43665 k)).1
      have hxk : x k = (J k.1).Y fun o => X₁ k o + ((E k o).val : ZMod (q k.1)) +
          ((aux_sym_9563 k.1 * (X' k o).val : ℕ) : ZMod (q k.1)) := by
        show (J k.1).Y (zmodFinsetDef_18 ch X₁ E X' k) = _
        congr 1
        funext o
        simp [zmodFinsetDef_18, hk]
      rw [hxk]
      simp only [h_step_11123, if_pos hk]
      exact (le_abs_self _).trans h_step_43767
    · simp only [h_step_11123, if_neg hk, aux_eq_zero_lem_235]
      exact aux_sym_4786
  calc ∑ k, aux_sym_6129 (x k) (y k) ≤ ∑ _k : σ × Fin N, 100 / Real.sqrt sc.T := Finset.sum_le_sum fun k _ => h_step_12338 k
    _ = 100 * ((Fintype.card σ * N : ℕ) : ℝ) / Real.sqrt sc.T := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
      ring

end aux_sym_10207.AuxNs4588.MeasureZmodNs57

end
