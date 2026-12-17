module

public import Proofs.Measure.MeasureZmodFilter4
public import Proofs.Measure.MeasureZmodLog14
public import Proofs.Measure.MeasureDistSqrt2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.aux_sym_86.AuxNs6057

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs829 aux_sym_10207.Filter aux_sym_10207.AuxNs207

variable {w : aux_sym_9833.AuxNs1686}

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} {Q q Q' q' : Φ × Fin (r + 1) → ℕ}
  [∀ α, NeZero (Q α)] [∀ α, NeZero (q α)] [∀ α, NeZero (Q' α)] [∀ α, NeZero (q' α)]

private theorem aux_lem_21406 {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {act : Γ → Δ → Γ}
    {ξ aux_sym_444 : AuxStruct302 w Γ} {y y' : AuxStruct302 w Δ} {δ : ℝ} (h : Le act ξ y δ)
    (hξ : ∀ A, ξ.Y A = aux_sym_444.Y A) (hy : ∀ X, y.Y X = y'.Y X) : Le act aux_sym_444 y' δ := by
  refine ⟨h.1, fun A X h_step_34477 => ?_⟩
  rw [← hξ, ← hξ, ← hy]
  exact h.2 A X h_step_34477

private theorem zmod_injective_lem_6 {σ : Type} {Q q : σ → ℕ} (d : ∀ α, ZMod (q α)) :
    Function.Injective fun a : ∀ α, ZMod (Q α) => zmodDef_292 a d := by
  intro a a' h
  funext α
  have h' := congrFun h α
  simp only [zmodDef_292] at h'
  exact add_right_cancel h'

omit [DecidableEq Φ] [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] in
private theorem zmod_bijective_lem_6 (d : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) :
    Function.Bijective fun p : (∀ α, ZMod (Q' α)) × (∀ α, ZMod (Q α)) =>
      (zmodDef_292 p.1 d.1, zmodDef_292 p.2 d.2) := by
  rw [← Finite.injective_iff_bijective]
  intro p p' h
  simp only [Prod.mk.injEq] at h
  exact Prod.ext (zmod_injective_lem_6 d.1 h.1) (zmod_injective_lem_6 d.2 h.2)

private theorem zmod_lem_27 (i : ℕ) :
    Le (fun (p : (∀ α, ZMod (Q' α)) × (∀ α, ZMod (Q α))) (d : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) =>
        (zmodDef_292 p.1 d.1, zmodDef_292 p.2 d.2))
      (nnreal_aux 1 (fun a : (∀ α, ZMod (Q' α)) × (∀ α, ZMod (Q α)) => zmodDef_88 i a.2) (aux_sym_256 : AuxStruct302 w _))
      (nnreal_aux 1 (fun d : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) => zmodDef_88 i d.2) (aux_sym_256 : AuxStruct302 w _)) 0 :=
  of_nnreal_lem_229 zmod_bijective_lem_6 1 _ _ (fun e x => zmodDef_292 x e) (fun e => zmod_injective_lem_6 e)
    (fun _ _ => rfl)

private theorem zmod_of_nnreal_lem_29 (ρ₀ : ℝ≥0) :
    Le (fun (p : (∀ α, ZMod (Q' α)) × (∀ α, ZMod (Q α))) (d : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) =>
        (zmodDef_292 p.1 d.1, zmodDef_292 p.2 d.2))
      (nnreal_aux ρ₀ (fun a : (∀ α, ZMod (Q' α)) × (∀ α, ZMod (Q α)) => a.2) (aux_sym_256 : AuxStruct302 w _))
      (nnreal_aux ρ₀ (fun d : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) => d.2) (aux_sym_256 : AuxStruct302 w _)) 0 :=
  of_nnreal_lem_229 zmod_bijective_lem_6 ρ₀ _ _ (fun e x => zmodDef_292 x e) (fun e => zmod_injective_lem_6 e)
    (fun _ _ => rfl)

private theorem zmod_eq_of_list_lem (L : List ℕ) :
    ∃ (ξ : AuxStruct302 w ((∀ α, ZMod (Q' α)) × (∀ α, ZMod (Q α))))
      (y : AuxStruct302 w ((∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)))),
      (∀ A, ξ.Y A = (L.map fun i => aux_sym_9505 w.A.toAuxStruct53 fun o => zmodDef_88 i (A o).2).foldr (· ⊞₂ ·) 0) ∧
      (∀ X, y.Y X = (L.map fun i => aux_sym_9505 w.A.toAuxStruct53 fun o => zmodDef_88 i (X o).2).foldr (· ⊞₂ ·) 0) ∧
      Le (fun (p : (∀ α, ZMod (Q' α)) × (∀ α, ZMod (Q α))) (d : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) =>
        (zmodDef_292 p.1 d.1, zmodDef_292 p.2 d.2)) ξ y 0 := by
  induction L with
  | nil =>
    refine ⟨aux_sym_256, aux_sym_256, fun _ => rfl, fun _ => rfl, zmod_bijective_lem_6, fun A X _ => ?_⟩
    show dist ((0 : w.A.M.F) ⊞₂ 0) (0 ⊞₂ 0) ≤ 0
    rw [dist_self]
  | cons i L ih =>
    obtain ⟨ξ, y, hξ, hy, hle⟩ := ih
    refine ⟨add (nnreal_aux 1 (fun a : (∀ α, ZMod (Q' α)) × (∀ α, ZMod (Q α)) => zmodDef_88 i a.2) aux_sym_256) ξ,
      add (nnreal_aux 1 (fun d : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) => zmodDef_88 i d.2) aux_sym_256) y,
      fun A => ?_, fun X => ?_, ?_⟩
    · show ((0 : w.A.M.F) ⊞₂ (1 : ℝ≥0) • _) ⊞₂ ξ.Y A = _
      rw [hξ, aux_sym_3680, one_smul]
      rfl
    · show ((0 : w.A.M.F) ⊞₂ (1 : ℝ≥0) • _) ⊞₂ y.Y X = _
      rw [hy, aux_sym_3680, one_smul]
      rfl
    · have h := aux_lem_398 (zmod_lem_27 (w := w) (Q := Q) (Q' := Q') (q := q) (q' := q') i) hle
      rwa [add_zero] at h

theorem zmod_of_nnreal_lem_24 (v : AuxNs269) (ρ₀ : ℝ≥0) :
    Le (fun (p : (∀ α, ZMod (Q' α)) × (∀ α, ZMod (Q α))) (d : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) =>
        (zmodDef_292 p.1 d.1, zmodDef_292 p.2 d.2))
      (zmodNnrealDef_32 (q' := Q') v ρ₀ (aux_sym_256 : AuxStruct302 w (∀ α, ZMod (Q α))))
      (zmodNnrealDef_32 (q' := q') v ρ₀ (aux_sym_256 : AuxStruct302 w (∀ α, ZMod (q α)))) 0 := by
  obtain ⟨ξ, y, hξ, hy, hle⟩ := zmod_eq_of_list_lem (w := w) (Q := Q) (Q' := Q') (q := q) (q' := q')
    (Finset.range r).toList
  have h := aux_lem_398 hle (zmod_of_nnreal_lem_29 (w := w) (Q := Q) (Q' := Q') (q := q) (q' := q') ρ₀)
  rw [add_zero] at h
  refine aux_lem_21406 h (fun A => ?_) (fun X => ?_)
  · show ξ.Y A ⊞₂ ((0 : w.A.M.F) ⊞₂ _) = (0 : w.A.M.F) ⊞₂ (_ ⊞₂ _)
    rw [hξ, aux_sym_3680, aux_sym_3680]
    rfl
  · show y.Y X ⊞₂ ((0 : w.A.M.F) ⊞₂ _) = (0 : w.A.M.F) ⊞₂ (_ ⊞₂ _)
    rw [hy, aux_sym_3680, aux_sym_3680]
    rfl

end aux_sym_10207.aux_sym_86.AuxNs6057
