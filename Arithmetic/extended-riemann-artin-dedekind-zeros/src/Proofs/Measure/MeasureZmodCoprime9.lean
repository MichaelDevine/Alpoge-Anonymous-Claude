module
public import Proofs.Measure.MeasureZmodCoprime7
import Proofs.Measure.MeasureFilterDist22

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

section Box

variable (N : ℕ) {σ : Type} [Fintype σ] [DecidableEq σ] (ch : Finset σ) (q q' aux_sym_9563 : σ → ℕ)

def auxDef_9962 (k : σ × Fin N) : ℕ := if k.1 ∈ ch then q' k.1 else q k.1

variable [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] [∀ α, NeZero (aux_sym_9563 α)]

instance h_step_16606 (k : σ × Fin N) : NeZero (auxDef_9962 N ch q q' k) :=
  ⟨by unfold auxDef_9962; split_ifs <;> exact NeZero.ne _⟩

def zmodDef_294 (b : ∀ k : σ × Fin N, ZMod (auxDef_9962 N ch q q' k)) : zmodDef_49 N ch q q' :=
  (fun k => ((b k.1).val : ZMod (q' k.1.1)), fun k => ((b k.1).val : ZMod (q k.1.1)))

omit [∀ α, NeZero (aux_sym_9563 α)] in
theorem aux_injective_lem_292 : Function.Injective (zmodDef_294 N ch q q') := by
  intro b b' h_step_51704
  funext k
  apply ZMod.val_injective
  by_cases h : k.1 ∈ ch
  · have h1 := congrArg (fun x : zmodDef_49 N ch q q' => (x.1 ⟨k, h⟩).val) h_step_51704
    simp only [zmodDef_294, ZMod.val_natCast] at h1
    have hq : auxDef_9962 N ch q q' k = q' k.1 := by simp [auxDef_9962, h]
    rwa [Nat.mod_eq_of_lt ((ZMod.val_lt (b k)).trans_eq hq),
      Nat.mod_eq_of_lt ((ZMod.val_lt (b' k)).trans_eq hq)] at h1
  · have h1 := congrArg (fun x : zmodDef_49 N ch q q' => (x.2 ⟨k, h⟩).val) h_step_51704
    simp only [zmodDef_294, ZMod.val_natCast] at h1
    have hq : auxDef_9962 N ch q q' k = q k.1 := by simp [auxDef_9962, h]
    rwa [Nat.mod_eq_of_lt ((ZMod.val_lt (b k)).trans_eq hq),
      Nat.mod_eq_of_lt ((ZMod.val_lt (b' k)).trans_eq hq)] at h1

theorem zmod_card_eq_lem_7 :
    Fintype.card (∀ k : σ × Fin N, ZMod (auxDef_9962 N ch q q' k)) = Fintype.card (zmodDef_49 N ch q q') := by
  simp only [Fintype.card_pi, Fintype.card_prod, ZMod.card]
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun k : σ × Fin N => k.1 ∈ ch)]
  congr 1
  · exact Finset.prod_congr rfl fun k _ => by simp [auxDef_9962, k.2]
  · exact Finset.prod_congr rfl fun k _ => by simp [auxDef_9962, k.2]

theorem aux_bijective_lem_50 : Function.Bijective (zmodDef_294 N ch q q') :=
  (Fintype.bijective_iff_injective_and_card _).2 ⟨aux_injective_lem_292 N ch q q', zmod_card_eq_lem_7 N ch q q'⟩

theorem of_zmod_lem_113 (Z : aux_sym_1797 → ∀ k : σ × Fin N, ZMod (auxDef_9962 N ch q q' k)) (aux_sym_5944 : AuxNs2909 Z) :
    AuxNs2909 fun o => zmodDef_294 N ch q q' (Z o) :=
  AuxNs2796.aux_lem_29502 aux_sym_5944 (aux_bijective_lem_50 N ch q q')

def zmodNnrealDef_36 {w : AuxNs1686} (y : AuxStruct302 w (∀ k : σ × Fin N, ZMod (q k.1))) (ρ : ℝ≥0) :
    AuxStruct302 w (∀ k : σ × Fin N, ZMod (auxDef_9962 N ch q q' k)) :=
  (aux_sym_3663 N ch q q' aux_sym_9563 y ρ).aux_sym_254 (zmodDef_294 N ch q q') (of_zmod_lem_113 N ch q q')

theorem of_zmod_nnreal_lem_49 {w : AuxNs1686} (y : AuxStruct302 w (∀ k : σ × Fin N, ZMod (q k.1))) (ρ : ℝ≥0)
    (C : aux_sym_1797 → zmodDef_177 N ch q aux_sym_9563) (Z : aux_sym_1797 → ∀ k : σ × Fin N, ZMod (auxDef_9962 N ch q q' k)) (h : AuxNs2909 (aux_sym_352 C Z)) :
    (zmodNnrealDef_36 N ch q q' aux_sym_9563 y ρ).Y Z =
      aux_decl_921 Z (y.Y (fun o => zmodDef_61 N ch q q' aux_sym_9563 (C o, zmodDef_294 N ch q q' (Z o))) ⊞₂ ρ • aux_sym_9505 w.A.toAuxStruct53 C) := by
  have hK : AuxNs2909 (aux_sym_352 C fun o => zmodDef_294 N ch q q' (Z o)) :=
    AuxNs2796.aux_lem_29502 h (Function.bijective_id.prodMap (aux_bijective_lem_50 N ch q q'))
  show (aux_sym_3663 N ch q q' aux_sym_9563 y ρ).Y (fun o => zmodDef_294 N ch q q' (Z o)) = _
  rw [aux_sym_3663, AuxStruct302.aux_eq_lem_10801 _ C _ hK,
    aux_eq_lem_9214 (Z := fun o => zmodDef_294 N ch q q' (Z o)) (Z' := Z) (fun ω ω' e => by simp only [e])
      (fun ω ω' e => aux_injective_lem_292 N ch q q' e)]
  rfl

end Box

theorem zmod_coprime_le_lem_3 (hH : expNnrealDef_4) : ∃ c : ℕ, ∀ (w : AuxNs1686), distDef_18 w.A →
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
      ∀ Z : aux_sym_1797 → (∀ k : σ × Fin N, ZMod (auxDef_9962 N ch q q' k)), AuxNs2909 Z →
        dist ((zmodNnrealDef_36 N ch q q' aux_sym_9563 y (S ^ 10).toNNReal).Y Z)
            (((AuxStruct302.box (AuxStruct302.aux_decl_151 fun k : {k : σ × Fin N // k.1 ∈ ch} => (ζ' k.1.1 k.2).toAuxStruct302)
              (AuxStruct302.aux_decl_151 fun k : {k : σ × Fin N // k.1 ∉ ch} => (J k.1.1).toAuxStruct302)).aux_sym_254
              (zmodDef_294 N ch q q') (of_zmod_lem_113 N ch q q')).Y Z) ≤
          (ε + S ^ 10 * sc.T ^ (-(1 / 4 : ℝ))) * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ) ∧
        w.aux_sym_49 ((zmodNnrealDef_36 N ch q q' aux_sym_9563 y (S ^ 10).toNNReal).Y Z)
          (2 * R + S ^ 11 * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ) * Real.log sc.T)
          (D - N * ∑ α ∈ ch, integralNnrealFinsetDef_5 sc.n (a α) *
              (Real.log (q α) - Real.log (q' α) - (2 * c + 1) * Real.log (g.β * sc.T)) +
            ((Fintype.card σ * N : ℕ) : ℝ) * g.β * (20 * ε * sc.n * z ^ 2 + 10 / z))
          (o + 2 / sc.T) := by
  obtain ⟨c, hc⟩ := zmod_coprime_le_lem_5 hH
  refine ⟨c, fun w hw sc g S z hM σ _ _ N a q Ω _ hF J M hM₁ hM₂ h_step_10582 ch q' _ hq₁ hq₂ ζ' hζ y R D o ε hy
    hR₁ hR₂ h_step_41229 h_step_1551 ho₁ ho₂ hε₁ hε₂ => ?_⟩
  obtain ⟨aux_sym_9563, h_step_45970, h₁, h₂, h₃, h₄⟩ := hc w hw sc g S z hM σ N a q Ω hF J M hM₁ hM₂ h_step_10582 ch q' hq₁ hq₂ ζ' hζ y R D
    o ε hy hR₁ hR₂ h_step_41229 h_step_1551 ho₁ ho₂ hε₁ hε₂
  exact ⟨aux_sym_9563, h_step_45970, h₁, h₂, h₃, fun Z aux_sym_5944 => h₄ _ (of_zmod_lem_113 N ch q q' Z aux_sym_5944)⟩

end aux_sym_10207
