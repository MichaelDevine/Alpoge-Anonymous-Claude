module
public import Proofs.Measure.MeasureDistLogLe14
public import Proofs.Finset.FinsetSumProd10
public import Proofs.Measure.MeasureFilterDist32
public import Proofs.Measure.MeasureFilterDistExists3
public import Proofs.Measure.MeasureFinsetCard2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs124

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.aux_sym_5838

theorem aux_sym_2252 {w : aux_sym_9833.AuxNs1686} {Pl h_step_43816 σ : Type} [Fintype Pl] [Fintype h_step_43816] [Fintype σ] [DecidableEq σ]
    (e : aux_sym_6449 Pl h_step_43816 σ) {N : σ → ℕ} [∀ α, NeZero (N α)] (P : Nat.Primes) (v : ℤ) (Z : aux_sym_1797 → Box N)
    (aux_sym_5944 : AuxNs2909 Z) :
    w.A.auxDef_6224 P (aux_sym_9505 w.A.toAuxStruct53 (zmodDef_73 e Z)) ⊞₂ w.A.auxDef_6224 P (aux_sym_9505 w.A.toAuxStruct53 (zmodDef_281 e v Z)) =
      w.A.auxDef_6224 P (aux_sym_9505 w.A.toAuxStruct53 Z) := by
  classical
  have h_step_13830 : ∀ (π : Pl) (i : Fin 2), i ≠ 0 → ¬ e.auxDef_12998 (e (Sum.inl (π, i))) := by
    rintro π i hi ⟨π', h⟩
    have h' := e.injective h
    simp only [Sum.inl.injEq, Prod.mk.injEq] at h'
    exact hi h'.2.symm
  have h_step_27217 : ∀ j : h_step_43816, ¬ e.auxDef_12998 (e (Sum.inr j)) := by
    rintro j ⟨π', h⟩
    exact Sum.inl_ne_inr (e.injective h)
  have h_step_27312 : ∀ x : Pl ⊕ h_step_43816, ¬ e.auxDef_12998 (aux_sym_8068 e x) := by
    rintro (π | j)
    · exact h_step_13830 π 1 (by decide)
    · exact h_step_27217 j
  have hY : AuxNs2909 ((e.aux_sym_4519 v) ∘ Z) := aux_sym_4249.aux_sym_1256.AuxNs2909.comp aux_sym_5944 (e.aux_lem_9120 v)
  have hT := ((aux_sym_4249.aux_sym_1256.aux_iff_lem_1763 (E := fun α o => (e.aux_sym_4519 v) (Z o) α)).1 hY).2
  have aux_sym_4786 := aux_sym_9833.aux_lem_22004 hT
    (A := fun α o => if e.auxDef_12998 α then (0 : ZMod (N α)) else (e.aux_sym_4519 v) (Z o) α)
    (B := fun α o => if e.auxDef_12998 α then (e.aux_sym_4519 v) (Z o) α else (0 : ZMod (N α)))
    (fun α o o' h => by simp only [h])
    (fun α o o' h => by simp only [h])
    (fun α => by
      by_cases hα : e.auxDef_12998 α
      · simp only [hα, if_true]
        exact aux_sym_9833.aux_lem_29309 0 (hT.1 α)
      · simp only [hα, if_false]
        exact (aux_sym_9833.aux_lem_29309 0 (hT.1 α)).symm)
  have h_step_23585 : aux_sym_4249.aux_sym_1256.Indep (zmodDef_73 e Z) (zmodDef_281 e v Z) := by
    refine aux_sym_4786.mono ?_ ?_
    · intro o o' h
      funext x
      have hx := congrFun h (aux_sym_8068 e x)
      simp only [h_step_27312 x, if_false] at hx
      show Z o (aux_sym_8068 e x) = Z o' (aux_sym_8068 e x)
      rw [← e.aux_eq_lem_869 v (Z o) _ (h_step_27312 x), ← e.aux_eq_lem_869 v (Z o') _ (h_step_27312 x)]
      exact hx
    · intro o o' h
      funext π
      have hx := congrFun h (e.up π)
      simp only [show e.auxDef_12998 (e.up π) from ⟨π, rfl⟩, if_true] at hx
      exact hx
  have h_step_16059 : aux_sym_4249.aux_sym_1256.auxDef_10189 (aux_sym_4249.aux_sym_1256.aux_sym_352 (zmodDef_73 e Z) (zmodDef_281 e v Z)) Z := by
    intro o o' h
    exact Prod.ext (show zmodDef_73 e Z o = zmodDef_73 e Z o' by unfold zmodDef_73; rw [h])
      (show zmodDef_281 e v Z o = zmodDef_281 e v Z o' by unfold zmodDef_281; rw [h])
  have h_step_10891 : aux_sym_4249.aux_sym_1256.auxDef_10189 Z (aux_sym_4249.aux_sym_1256.aux_sym_352 (zmodDef_73 e Z) (zmodDef_281 e v Z)) := by
    intro o o' h
    have h1 : zmodDef_73 e Z o = zmodDef_73 e Z o' := congrArg Prod.fst h
    have h2 : zmodDef_281 e v Z o = zmodDef_281 e v Z o' := congrArg Prod.snd h
    apply (e.aux_sym_4519 v).injective
    funext α
    obtain ⟨x, rfl⟩ := e.surjective α
    rcases x with ⟨π, i⟩ | j
    · by_cases hi : i = 0
      · subst hi
        exact congrFun h2 π
      · rw [e.aux_eq_lem_869 v (Z o) _ (h_step_13830 π i hi), e.aux_eq_lem_869 v (Z o') _ (h_step_13830 π i hi)]
        have hi1 : i = 1 := by fin_cases i <;> simp_all
        subst hi1
        exact congrFun h1 (Sum.inl π)
    · rw [e.aux_eq_lem_869 v (Z o) _ (h_step_27217 j), e.aux_eq_lem_869 v (Z o') _ (h_step_27217 j)]
      exact congrFun h1 (Sum.inr j)
  rw [aux_sym_4249.aux_sym_1256.aux_eq_lem_6944 P h_step_23585.1, aux_sym_4249.aux_sym_1256.aux_eq_lem_6944 P h_step_23585.2.1, aux_sym_4249.aux_sym_1256.aux_eq_lem_6944 P aux_sym_5944.1,
    ← (aux_sym_4249.aux_sym_1256.aux_sym_9780 (W := w.A.res P) h_step_23585).1]
  exact aux_sym_4249.aux_sym_1256.aux_eq_lem_12077 h_step_16059 h_step_10891

end aux_sym_10207.AuxNs124
