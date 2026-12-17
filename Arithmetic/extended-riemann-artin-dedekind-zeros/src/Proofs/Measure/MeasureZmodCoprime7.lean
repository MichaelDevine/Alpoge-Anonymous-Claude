module
public import Proofs.Measure.MeasureIntegralZmodDefs
public import Proofs.Measure.MeasureZmodDistLe70
public import Proofs.Measure.MeasureZmodExpLe4
public import Proofs.Measure.MeasureZmodNnrealLe8
public import Proofs.Measure.MeasureDistLogLe18
public import Proofs.Measure.MeasureZmodDistDefs3
public import Proofs.Measure.MeasureNnreal6
public import Proofs.Measure.MeasureZmodPrimeNeZero7
public import Proofs.Measure.MeasurableMeasureIntegrable95
public import Proofs.Measure.MeasureZmodCoprimeLe
public import Proofs.Measure.MeasureZmodCoprimeLe3

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

namespace AuxNs4588

section Helpers

variable (N : ℕ) {σ : Type} [Fintype σ] [DecidableEq σ] (ch : Finset σ) (q q' aux_sym_9563 : σ → ℕ)
  [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] [∀ α, NeZero (aux_sym_9563 α)]

theorem aux_lem_16801 : AuxNs234 (aux_decl_216 N ch q q' aux_sym_9563) := by
  intro c
  let e : {p : AuxNs204 N ch q aux_sym_9563 × aux_sym_5188 N ch q q' // aux_decl_216 N ch q q' aux_sym_9563 p = c} ≃
      (∀ k : {k : σ × Fin N // k.1 ∈ ch}, ZMod (aux_sym_9563 k.1.1)) ×
        (∀ k : {k : σ × Fin N // k.1 ∈ ch}, ZMod (q' k.1.1)) :=
    { toFun := fun p => (fun k => (p.1.1 k).2, p.1.2.1)
      invFun := fun ex => ⟨(fun k => (c k.1 - (((ex.1 k).val : ℕ) : ZMod (q k.1.1)) -
          ((aux_sym_9563 k.1.1 * (ex.2 k).val : ℕ) : ZMod (q k.1.1)), ex.1 k), ex.2, fun k => c k.1), by
        funext k
        by_cases h : k.1 ∈ ch
        · simp only [aux_decl_216, dif_pos h]
          abel
        · simp only [aux_decl_216, dif_neg h]⟩
      left_inv := by
        rintro ⟨⟨C, X', Z⟩, rfl⟩
        refine Subtype.ext (Prod.ext (funext fun k => Prod.ext ?_ rfl) (Prod.ext rfl (funext fun k => ?_)))
        · simp only [aux_decl_216, dif_pos k.2]
          abel
        · simp only [aux_decl_216, dif_neg k.2]
      right_inv := fun ex => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card,
    Fintype.card_congr (Equiv.piEquivPiSubtypeProd (fun k : σ × Fin N => k.1 ∈ ch) fun k => ZMod (q k.1))]
  simp only [Fintype.card_prod, Fintype.card_pi, ZMod.card]
  rw [Finset.prod_mul_distrib]
  ring

theorem aux_lem_32811 {Γ Δ : Type} [Fintype Γ] [Fintype Δ] : AuxNs234 (Prod.fst : Γ × Δ → Γ) := by
  intro c
  let e : {p : Γ × Δ // p.1 = c} ≃ Δ :=
    { toFun := fun p => p.1.2
      invFun := fun d => ⟨(c, d), rfl⟩
      left_inv := by
        rintro ⟨⟨a, d⟩, rfl⟩
        rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod, mul_comm]

theorem log_sum_le_of_finset_lem_7 {σ : Type} [DecidableEq σ] {m : ℕ} (Q : Fin m → Nat.Primes) (A : Fin m → Finset σ)
    (ch : Finset σ) (hA : ∀ j, A j ⊆ ch) (d L : σ → ℝ) (hd : ∀ α, 0 ≤ d α)
    (hL : ∀ α ∈ ch, L α ≤ Real.log (finsetProdDef_17 Q A α)) :
    ∑ α ∈ ch, d α * L α ≤ ∑ j, Real.log (Q j) * ∑ α ∈ A j, d α := by
  have hsplit : ∀ α, Real.log (finsetProdDef_17 Q A α) =
      ∑ j ∈ Finset.univ.filter (fun j => α ∈ A j), Real.log (Q j) := by
    intro α
    unfold finsetProdDef_17
    rw [Nat.cast_prod, Real.log_prod]
    intro j _
    exact_mod_cast (Q j).2.ne_zero
  calc ∑ α ∈ ch, d α * L α ≤ ∑ α ∈ ch, d α * Real.log (finsetProdDef_17 Q A α) :=
        Finset.sum_le_sum fun α hα => mul_le_mul_of_nonneg_left (hL α hα) (hd α)
    _ = ∑ α ∈ ch, ∑ j ∈ Finset.univ.filter (fun j => α ∈ A j), d α * Real.log (Q j) := by
        simp only [hsplit, Finset.mul_sum]
    _ = ∑ j, ∑ α ∈ A j, d α * Real.log (Q j) := by
        rw [Finset.sum_comm' (t' := Finset.univ) (s' := A)]
        intro α j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_true]
        exact ⟨fun h => h.2, fun h => ⟨hA j h, h⟩⟩
    _ = ∑ j, Real.log (Q j) * ∑ α ∈ A j, d α := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun α _ => mul_comm _ _

end Helpers

end AuxNs4588

section AuxNs4832

variable (N : ℕ) {σ : Type} [Fintype σ] [DecidableEq σ] (ch : Finset σ) (q q' aux_sym_9563 : σ → ℕ)

abbrev zmodDef_177 : Type := ∀ k : {k : σ × Fin N // k.1 ∈ ch}, ZMod (q k.1.1) × ZMod (aux_sym_9563 k.1.1)

abbrev zmodDef_49 : Type :=
  (∀ k : {k : σ × Fin N // k.1 ∈ ch}, ZMod (q' k.1.1)) × (∀ k : {k : σ × Fin N // k.1 ∉ ch}, ZMod (q k.1.1))

def zmodDef_61 (p : zmodDef_177 N ch q aux_sym_9563 × zmodDef_49 N ch q q') : ∀ k : σ × Fin N, ZMod (q k.1) := fun k =>
  if h : k.1 ∈ ch then
    (p.1 ⟨k, h⟩).1 + (((p.1 ⟨k, h⟩).2.val : ℕ) : ZMod (q k.1)) + ((aux_sym_9563 k.1 * (p.2.1 ⟨k, h⟩).val : ℕ) : ZMod (q k.1))
  else p.2.2 ⟨k, h⟩

variable [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] [∀ α, NeZero (aux_sym_9563 α)]

theorem aux_lem_22114 (Z : aux_sym_1797 → zmodDef_177 N ch q aux_sym_9563 × zmodDef_49 N ch q q') (aux_sym_5944 : AuxNs2909 Z) :
    AuxNs2909 fun o => zmodDef_61 N ch q q' aux_sym_9563 (Z o) :=
  AuxNs2909.comp aux_sym_5944 (AuxNs4588.aux_lem_16801 N ch q q' aux_sym_9563)

theorem aux_lem_20910 (Z : aux_sym_1797 → zmodDef_177 N ch q aux_sym_9563 × zmodDef_49 N ch q q') (aux_sym_5944 : AuxNs2909 Z) :
    AuxNs2909 fun o => (Z o).1 :=
  AuxNs2909.comp aux_sym_5944 AuxNs4588.aux_lem_32811

def aux_sym_3663 {w : AuxNs1686} (y : AuxStruct302 w (∀ k : σ × Fin N, ZMod (q k.1))) (ρ : ℝ≥0) : AuxStruct302 w (zmodDef_49 N ch q q') :=
  AuxStruct302.proj (AuxStruct302.auxDef_12680 (y.aux_sym_254 (zmodDef_61 N ch q q' aux_sym_9563) (aux_lem_22114 N ch q q' aux_sym_9563))
    ((AuxStruct302.aux_sym_8746 (Γ := zmodDef_177 N ch q aux_sym_9563) ρ).aux_sym_254 Prod.fst (aux_lem_20910 N ch q q' aux_sym_9563)))

end AuxNs4832

theorem zmod_coprime_le_lem_5 (hH : expNnrealDef_4) : ∃ c : ℕ, ∀ (w : AuxNs1686), distDef_18 w.A →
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
    ∃ (aux_sym_9563 : σ → ℕ) (_ : ∀ α, NeZero (aux_sym_9563 α)),
      (∀ α ∈ ch, ∀ P ∈ sc.ω.S, Nat.Coprime (aux_sym_9563 α) P) ∧
      (∀ α ∈ ch, (aux_sym_9563 α : ℝ) * q' α * (g.β * sc.T) ^ (2 * c) ≤ q α) ∧
      (∀ α ∈ ch, Real.log (q α) - Real.log (q' α) - (2 * c + 1) * Real.log (g.β * sc.T) ≤ Real.log (aux_sym_9563 α)) ∧
      ∀ Z : aux_sym_1797 → zmodDef_49 N ch q q', AuxNs2909 Z →
        dist ((aux_sym_3663 N ch q q' aux_sym_9563 y (S ^ 10).toNNReal).Y Z)
            ((AuxStruct302.box (AuxStruct302.aux_decl_151 fun k : {k : σ × Fin N // k.1 ∈ ch} => (ζ' k.1.1 k.2).toAuxStruct302)
              (AuxStruct302.aux_decl_151 fun k : {k : σ × Fin N // k.1 ∉ ch} => (J k.1.1).toAuxStruct302)).Y Z) ≤
          (ε + S ^ 10 * sc.T ^ (-(1 / 4 : ℝ))) * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ) ∧
        w.aux_sym_49 ((aux_sym_3663 N ch q q' aux_sym_9563 y (S ^ 10).toNNReal).Y Z)
          (2 * R + S ^ 11 * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ) * Real.log sc.T)
          (D - N * ∑ α ∈ ch, integralNnrealFinsetDef_5 sc.n (a α) *
              (Real.log (q α) - Real.log (q' α) - (2 * c + 1) * Real.log (g.β * sc.T)) +
            ((Fintype.card σ * N : ℕ) : ℝ) * g.β * (20 * ε * sc.n * z ^ 2 + 10 / z))
          (o + 2 / sc.T) := by
  obtain ⟨aux_sym_6792, hP⟩ := zmod_log_le_lem_9 hH
  obtain ⟨aux_sym_2016, hI⟩ := AuxNs4588.zmod_coprime_le_lem hH
  obtain ⟨cH, h_step_42719⟩ := AuxNs4588.zmod_coprime_le_lem_2 hH
  obtain ⟨c, h_step_48520, h_step_51065, h_step_39626, hc1⟩ : ∃ c : ℕ, aux_sym_6792 ≤ c ∧ aux_sym_2016 ≤ c ∧ cH ≤ c ∧ 1 ≤ c :=
    ⟨max (max aux_sym_6792 aux_sym_2016) (max cH 1), by omega, by omega, by omega, by omega⟩
  refine ⟨c, ?_⟩
  intro w hw sc g S z h_step_8966 σ _ _ N a q Ω _ h_step_34781 J M hM h_step_11176 h_step_53537 ch q' _ h_step_31937 h_step_22689 ζ' hζ' y R D o ε hy hR1 hRT
    hD0 h_step_28697 h_step_6475 h_step_6791 hε0 aux_sym_3785
  obtain ⟨m, Q, A, hm, h_step_41937, h_step_49029, h_step_40760, hA, hb, aux_sym_8200⟩ :=
    hP c h_step_48520 w hw sc g S z h_step_8966 σ N a q Ω h_step_34781 J ch q' (fun α => NeZero.one_le) h_step_22689
  have h_step_8794 : ∀ j, A j ⊆ ch := fun j => by rw [hA j]; exact Finset.filter_subset _ _
  let aux_sym_9563 : σ → ℕ := fun α => if α ∈ ch then finsetProdDef_17 Q A α else 1
  have h_step_28600 : ∀ α, aux_sym_9563 α ≠ 0 := by
    intro α
    by_cases h : α ∈ ch
    · simp only [aux_sym_9563, if_pos h, finsetProdDef_17]
      exact Finset.prod_ne_zero_iff.mpr fun j _ => (Q j).2.ne_zero
    · simp only [aux_sym_9563, if_neg h]
      exact one_ne_zero
  haveI h_step_4458 : ∀ α, NeZero (aux_sym_9563 α) := fun α => ⟨h_step_28600 α⟩
  have h_step_39835 : ∀ α ∈ ch, aux_sym_9563 α = finsetProdDef_17 Q A α := fun α h => if_pos h
  have h_step_19834 : sc.T < sc.lo := by
    obtain ⟨_, _, _, h_step_49283, h_step_38957, _⟩ := h_step_8966.aux_sym_7415
    have hT := sc.aux_sym_5686
    have hc0 : c ≠ 0 := by omega
    have h1 : sc.T ≤ sc.T ^ c := le_self_pow₀ (by linarith) hc0
    have hβ : sc.T ≤ g.β := h1.trans h_step_49283
    have h2 : g.β * sc.T ≤ (g.β * sc.T) ^ c := le_self_pow₀ (by nlinarith) hc0
    nlinarith
  have hcop : ∀ α ∈ ch, ∀ P ∈ sc.ω.S, Nat.Coprime (aux_sym_9563 α) P := by
    intro α hα P hP'
    rw [h_step_39835 α hα]
    unfold finsetProdDef_17
    apply Nat.Coprime.prod_left
    intro j _
    rw [Nat.coprime_primes (Q j).2 P.2]
    intro h_step_12015
    have h1 : ((Q j : ℕ) : ℝ) ≤ sc.T := (h_step_49029 j).2
    have h2 : sc.lo ≤ ((P : ℕ) : ℝ) := (sc.aux_sym_7862 P hP').1
    have h3 : ((Q j : ℕ) : ℝ) = ((P : ℕ) : ℝ) := by exact_mod_cast h_step_12015
    linarith
  have hb1 : ∀ α ∈ ch, (aux_sym_9563 α : ℝ) * q' α * (g.β * sc.T) ^ (2 * c) ≤ q α := fun α h => by
    rw [h_step_39835 α h]; exact (aux_sym_8200 α h).1
  refine ⟨aux_sym_9563, h_step_4458, hcop, hb1, fun α h => by rw [h_step_39835 α h]; exact (aux_sym_8200 α h).2, fun Z aux_sym_5944 => ?_⟩
  obtain ⟨C, hC, h_step_10133⟩ := aux_lem_9289 (AuxNs4588.AuxNs204 N ch q aux_sym_9563) aux_sym_5944.1
  have h_step_48370 : AuxNs2909 (aux_sym_352 C Z) := aux_sym_3104.mpr ⟨hC, aux_sym_5944, h_step_10133⟩
  have h_step_11414 : (aux_sym_3663 N ch q q' aux_sym_9563 y (S ^ 10).toNNReal).Y Z =
      aux_decl_921 Z (AuxNs4588.pre N ch q q' aux_sym_9563 y (S ^ 10).toNNReal C Z) := by
    rw [aux_sym_3663, AuxStruct302.aux_eq_lem_10801 _ C Z h_step_48370]
    rfl
  rw [h_step_11414]
  refine ⟨hI c h_step_51065 w hw sc g S z h_step_8966 σ N a q Ω h_step_34781 J M hM h_step_11176 h_step_53537 ch q' h_step_31937 h_step_22689 ζ' hζ' y R D o ε hy hR1
    hRT hD0 h_step_28697 h_step_6475 h_step_6791 hε0 aux_sym_3785 aux_sym_9563 hcop hb1 C Z h_step_48370, ?_⟩
  refine AuxNs1686.aux_sym_49.mono _ (h_step_42719 c h_step_39626 w hw sc g S z h_step_8966 σ N a q Ω h_step_34781 J M hM h_step_11176 h_step_53537 ch q' h_step_31937 h_step_22689 ζ' hζ' y R D o ε hy hR1
    hRT hD0 h_step_28697 h_step_6475 h_step_6791 hε0 aux_sym_3785 m Q A hm h_step_41937 h_step_49029 h_step_40760 h_step_8794 hb aux_sym_9563 h_step_39835 hcop hb1 C Z h_step_48370) le_rfl ?_ le_rfl
  have aux_sym_1538 : ∀ α, 0 ≤ integralNnrealFinsetDef_5 sc.n (a α) := fun α =>
    Finset.sum_nonneg fun _ _ => MeasureTheory.integral_nonneg fun _ => NNReal.coe_nonneg _
  have hL := AuxNs4588.log_sum_le_of_finset_lem_7 Q A ch h_step_8794 (fun α => integralNnrealFinsetDef_5 sc.n (a α))
    (fun α => Real.log (q α) - Real.log (q' α) - (2 * c + 1) * Real.log (g.β * sc.T)) aux_sym_1538
    (fun α h => (aux_sym_8200 α h).2)
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have := mul_le_mul_of_nonneg_left hL hN
  linarith

end aux_sym_10207
