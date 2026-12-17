module

public import Proofs.Measure.MeasureZmodFilter
public import Proofs.Measure.MeasureZmodNnreal18

@[expose] public section

noncomputable section

namespace aux_sym_10207.AuxNs214

open aux_sym_4249 aux_sym_4249.aux_sym_1256

theorem zmod_le_lem_4 {ι Θ D : Type} [Fintype ι] [DecidableEq ι] [Fintype Θ] [Fintype D] [DecidableEq D]
    {q m : ℕ} [NeZero q] [NeZero m] (hm : m ≤ q) {X : ι → aux_sym_1797 → D → ZMod q} {T : aux_sym_1797 → Θ}
    (hU : AuxNs2909 (aux_sym_352 (fun o x => X x o) T)) :
    ∃ (F₀ : ι → aux_sym_1797 → D → ZMod m) (Q : ι → aux_sym_1797 → D → Fin (q / m)),
      AuxNs2909 (aux_sym_352 (aux_sym_352 (fun o x => F₀ x o) fun o x => Q x o) T) ∧
      ∀ x j, aux_sym_297 (fun o => (((X x o j).val : ℕ) : ℤ) ≠ (((F₀ x o j).val : ℕ) : ℤ) + (m : ℤ) * ((Q x o j : ℕ) : ℤ)) ≤
        (m : ℝ) / q := by
  classical
  obtain ⟨hX, hT, h_step_1663⟩ := aux_sym_3104.1 hU
  have hX' : AuxNs2909 fun o (α : ι × D) => X α.1 o α.2 :=
    aux_sym_1069.aux_lem_17925 hX (Equiv.curry ι D (ZMod q)).symm
  have h_step_17289 : Indep (fun o (α : ι × D) => X α.1 o α.2) T :=
    h_step_1663.mono (fun o o' h => by
      funext α
      exact congrFun (congrFun h α.1) α.2) (aux_sym_1069.aux_lem_22342 T)
  obtain ⟨E, aux_sym_4709, h_step_4984, hind, hb⟩ := aux_sym_9833.zmod_le_lem_13 (σ := ι × D) (q := fun _ => q)
    (X := fun α o => X α.1 o α.2) hX' hT.1 h_step_17289 (m := m) (fun _ => hm)
  let e : ((ι × D) → ZMod m × Fin (q / m)) ≃ (ι → D → ZMod m) × (ι → D → Fin (q / m)) :=
    { toFun := fun g => (fun x j => (g (x, j)).1, fun x j => (g (x, j)).2)
      invFun := fun p α => (p.1 α.1 α.2, p.2 α.1 α.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h_step_7463 : AuxNs2909 (aux_sym_352 (fun o x j => E (x, j) o) fun o x j => aux_sym_4709 (x, j) o) :=
    aux_sym_1069.aux_lem_17925 h_step_4984 e
  have h_step_13471 : Indep (aux_sym_352 (fun o x j => E (x, j) o) fun o x j => aux_sym_4709 (x, j) o) T := by
    refine hind.mono (fun o o' h => ?_) (aux_sym_1069.aux_lem_22342 T)
    have h1 : (fun α => E α o) = fun α => E α o' := congrArg (fun p => p.2.1) h
    have h2 : (fun α => aux_sym_4709 α o) = fun α => aux_sym_4709 α o' := congrArg (fun p => p.2.2) h
    simp only [aux_sym_352, Prod.mk.injEq]
    exact ⟨funext fun x => funext fun j => congrFun h1 (x, j), funext fun x => funext fun j => congrFun h2 (x, j)⟩
  refine ⟨fun x o j => E (x, j) o, fun x o j => aux_sym_4709 (x, j) o, aux_sym_3104.2 ⟨h_step_7463, hT, h_step_13471⟩, fun x j => ?_⟩
  exact hb (x, j)

end aux_sym_10207.AuxNs214
