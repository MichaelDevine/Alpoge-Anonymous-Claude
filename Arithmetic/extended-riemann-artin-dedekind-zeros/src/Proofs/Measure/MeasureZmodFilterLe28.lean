module

public import Proofs.Measure.MeasureZmodFilter12

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.aux_sym_86.MeasureZmodNs92

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs829 aux_sym_10207.Filter aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_86 aux_sym_10207.aux_sym_86.MeasureZmodNs111

variable {w : aux_sym_9833.AuxNs1686}

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} {Q Q' : Φ × Fin (r + 1) → ℕ}
  [∀ α, NeZero (Q α)] [∀ α, NeZero (Q' α)]

theorem dist_le_of_zmod_nnreal_lem_18 (v : AuxNs269) (ρ₀ : ℝ≥0) (Y : AuxStruct302 w (∀ α, ZMod (Q α))) (X : aux_sym_1797 → ∀ α, ZMod (Q' α))
    (A₁ A₂ : aux_sym_1797 → ∀ α, ZMod (Q α)) (h₁ : AuxNs2909 (aux_sym_352 X A₁)) (h₂ : AuxNs2909 (aux_sym_352 X A₂)) {I I₁ : Finset aux_sym_247}
    (hd : Disjoint I I₁) (hI : DependsOn (aux_sym_352 X A₁) (I : Set aux_sym_247)) (hI₁ : DependsOn A₂ (I₁ : Set aux_sym_247)) :
    dist (zmodNnrealFinsetDef_17 v ρ₀ Y (aux_sym_352 X A₁)) ((aux_sym_201 Q' v ρ₀ Y).Y X) ^ 2 ≤
      dist (zmodNnrealFinsetDef_17 v ρ₀ Y (aux_sym_352 X A₁)) (zmodNnrealFinsetDef_17 v ρ₀ Y (aux_sym_352 X A₂)) ^ 2 / 2 := by
  have hX : DependsOn X (I : Set aux_sym_247) := fun x y h => congrArg Prod.fst (hI h)
  set y₁ := zmodNnrealFinsetDef_17 v ρ₀ Y (aux_sym_352 X A₁) with hy₁
  set y₂ := zmodNnrealFinsetDef_17 v ρ₀ Y (aux_sym_352 X A₂) with hy₂
  have hz₁ : (aux_sym_201 Q' v ρ₀ Y).Y X = aux_decl_921 X y₁ := aux_eq_lem_14559 (zmodNnrealDef_32 v ρ₀ Y) X A₁ h₁
  have hz₂ : (aux_sym_201 Q' v ρ₀ Y).Y X = aux_decl_921 X y₂ := aux_eq_lem_14559 (zmodNnrealDef_32 v ρ₀ Y) X A₂ h₂
  set z := (aux_sym_201 Q' v ρ₀ Y).Y X with hz
  have hb : finsetDef_238 I y₂ = z := by
    rw [hz₂]; exact eq_of_finset_lem_78 hd hX hI₁ (of_zmod_nnreal_lem_6 v ρ₀ Y (aux_sym_352 X A₂) h₂)
  have hL : AuxNs6681 I y₁ := aux_sym_34.aux_sym_7447 (of_zmod_nnreal_lem_6 v ρ₀ Y (aux_sym_352 X A₁) h₁) hI
  have hK₁ := dist_le_lem_121 (of_finset_lem_31 (X := w.A.M.F) I).1 (of_finset_lem_31 (X := w.A.M.F) I).2 y₂
  have hK := dist_le_lem_121 (aux_lem_5172 (X := w.A.M.F) X).1 (aux_lem_5172 (X := w.A.M.F) X).2 y₁
  have e1 : aux_sym_6129 y₂ y₁ ≤ aux_sym_6129 z y₁ := by
    have : aux_sym_6129 y₂ y₁ ≤ aux_sym_6129 (finsetDef_238 I y₂) y₁ := hK₁.2.2.1 y₁ hL
    rwa [hb] at this
  have e2 : aux_sym_6129 y₁ z = aux_sym_2804 z ^ 2 := by
    have : aux_sym_6129 y₁ (aux_decl_921 X y₁) = aux_sym_2804 (aux_decl_921 X y₁) ^ 2 := hK.2.1
    rwa [← hz₁] at this
  have hn : aux_sym_2804 y₁ = aux_sym_2804 y₂ := aux_eq_lem_7095 (zmodNnrealDef_32 v ρ₀ Y) (aux_sym_352 X A₁) (aux_sym_352 X A₂) h₁ h₂
  have hs : ∀ a b : w.A.M.F, aux_sym_6129 a b = aux_sym_6129 b a := by
    intro a b; unfold aux_sym_6129; rw [dist_comm]; ring
  have d1 : dist y₁ z ^ 2 = aux_sym_2804 y₁ ^ 2 + aux_sym_2804 z ^ 2 - 2 * aux_sym_6129 y₁ z := by unfold aux_sym_6129; ring
  have d2 : dist y₁ y₂ ^ 2 = aux_sym_2804 y₁ ^ 2 + aux_sym_2804 y₂ ^ 2 - 2 * aux_sym_6129 y₁ y₂ := by unfold aux_sym_6129; ring
  rw [d1, d2, e2, ← hn]
  have := hs y₁ y₂
  have := hs z y₁
  nlinarith [e1, e2]

end aux_sym_10207.aux_sym_86.MeasureZmodNs92
