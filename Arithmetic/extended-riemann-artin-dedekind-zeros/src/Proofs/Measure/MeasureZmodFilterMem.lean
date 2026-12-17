module
public import Proofs.Measure.MeasureZmodFilter32
public import Proofs.Measure.MeasureMatrixDet16
public import Proofs.Metric.DistNnrealFinset16
import Proofs.Metric.DistNnrealFinset19
import Proofs.Measure.MeasureFinsetCard2
import Proofs.Measure.MeasureFilterContinuousEq3

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.aux_sym_142.AuxNs1618
open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs829 aux_sym_10207.Filter aux_sym_10207.AuxNs207

variable {w : aux_sym_9833.AuxNs1686}

theorem mem_of_list_lem_31 {Γ ι : Type} (Z : aux_sym_1797 → Γ) (l : List ι) (u : ι → w.A.M.F)
    (hu : ∀ i, u i ∈ auxDef_11741 w.A Z) : (l.map u).foldr (· ⊞₂ ·) 0 ∈ auxDef_11741 w.A Z := by
  induction l with
  | nil => exact (aux_lem_16178 w.A Z).zero
  | cons i l ih => exact (aux_lem_16178 w.A Z).box _ (hu i) _ ih

theorem finset_of_list_lem {κ ι : Type} [Fintype κ] {Γ : κ → Type} {Z : ∀ k, aux_sym_1797 → Γ k} (aux_sym_5944 : AuxNs2970 Z)
    (l : List ι) (u : κ → ι → w.A.M.F) (hu : ∀ k i, u k i ∈ auxDef_11741 w.A (Z k)) :
    aux_sym_4518 Finset.univ (fun k => (l.map (u k)).foldr (· ⊞₂ ·) 0) =
      (l.map fun i => aux_sym_4518 Finset.univ fun k => u k i).foldr (· ⊞₂ ·) 0 := by
  induction l with
  | nil =>
    show (Finset.univ.toList.map fun _ : κ => (0 : w.A.M.F)).foldr (· ⊞₂ ·) 0 = 0
    induction (Finset.univ : Finset κ).toList with
    | nil => rfl
    | cons k l ih =>
      show (0 : w.A.M.F) ⊞₂ (l.map fun _ : κ => (0 : w.A.M.F)).foldr (· ⊞₂ ·) 0 = 0
      rw [ih, aux_sym_10020.aux_sym_4274]
  | cons i l ih =>
    show aux_sym_4518 Finset.univ (fun k => u k i ⊞₂ (l.map (u k)).foldr (· ⊞₂ ·) 0) =
      aux_sym_4518 Finset.univ (fun k => u k i) ⊞₂ (l.map fun i => aux_sym_4518 Finset.univ fun k => u k i).foldr (· ⊞₂ ·) 0
    rw [← ih]
    exact ((dist_finset_eq_lem_6 w.A aux_sym_5944 (fun k => hu k i)
      fun k => mem_of_list_lem_31 (Z k) l (u k) fun j => hu k j).2).symm

theorem eq_zero_of_list_lem_8 {ι : Type} (l : List ι) (f : ι → w.A.M.F) (h : ∀ c ∈ l, f c = 0) :
    (l.map f).foldr (· ⊞₂ ·) 0 = 0 := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    show f c ⊞₂ (l.map f).foldr (· ⊞₂ ·) 0 = 0
    rw [h c List.mem_cons_self, ih fun d hd => h d (List.mem_cons_of_mem _ hd), aux_sym_10020.aux_sym_4274]

theorem eq_of_list_lem_18 {ι : Type} (l : List ι) (hl : l.Nodup) (f : ι → w.A.M.F) {b : ι} (hb : b ∈ l)
    (h0 : ∀ c ∈ l, c ≠ b → f c = 0) : (l.map f).foldr (· ⊞₂ ·) 0 = f b := by
  induction l with
  | nil => exact absurd hb List.not_mem_nil
  | cons c l ih =>
    show f c ⊞₂ (l.map f).foldr (· ⊞₂ ·) 0 = f b
    obtain ⟨aux_sym_446, hl'⟩ := List.nodup_cons.1 hl
    by_cases hcb : c = b
    · subst hcb
      rw [eq_zero_of_list_lem_8 l f fun d hd => h0 d (List.mem_cons_of_mem _ hd) fun e => aux_sym_446 (e ▸ hd), aux_sym_10020.aux_sym_4274]
    · have hbl : b ∈ l := by
        rcases List.mem_cons.1 hb with e | e
        · exact absurd e.symm hcb
        · exact e
      rw [h0 c List.mem_cons_self hcb, ih hl' hbl fun d hd => h0 d (List.mem_cons_of_mem _ hd), aux_sym_7494,
        aux_sym_10020.aux_sym_4274]

theorem of_zmod_lem_51 {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} {q : Φ × Fin (r + 1) → ℕ}
    [∀ α, NeZero (q α)] (F : ∀ α : Φ × Fin (r + 1), AuxStruct302 w (ZMod (q α))) :
    aux_sym_7087 (AuxStruct302.aux_decl_151 F) (aux_sym_254 (aux_sym_86.auxDef_13167 q) (AuxNs207.aux_lem_18682 (aux_sym_86.auxDef_13167 q))
      (AuxStruct302.aux_decl_151 fun φ => AuxStruct302.aux_decl_151 fun β : Unit × Fin (r + 1) => F (φ, β.2))) 0 := by
  intro X hX
  refine (dist_eq_zero.2 ?_).le
  obtain ⟨h_step_6166, hI⟩ := (aux_iff_lem_1763 (E := fun α o => X o α)).1 hX
  have hmem : ∀ α, (F α).Y (fun o => X o α) ∈ auxDef_11741 w.A (fun o => X o α) := fun α =>
    ⟨(F α).fix _ (h_step_6166 α), (F α).mean _ (h_step_6166 α)⟩
  have h0 : ∀ α, (0 : w.A.M.F) ∈ auxDef_11741 w.A (fun o => X o α) := fun α =>
    (aux_lem_16178 w.A _).zero
  set x : ∀ α : Φ × Fin (r + 1), w.A.M.F := fun α => (F α).Y fun o => X o α with hx
  have h_step_51808 : ∀ (P : Φ × Fin (r + 1) → Prop) [DecidablePred P] α,
      (if P α then x α else 0) ∈ auxDef_11741 w.A (fun o => X o α) := by
    intro P _ α
    split_ifs
    · exact hmem α
    · exact h0 α
  have hA : aux_sym_4518 Finset.univ x = aux_sym_4518 Finset.univ fun φ : Φ =>
      aux_sym_4518 Finset.univ fun α : Φ × Fin (r + 1) => if α.1 = φ then x α else 0 := by
    have e := finset_of_list_lem hI (Finset.univ : Finset Φ).toList
      (fun α φ => if α.1 = φ then x α else 0) fun α φ => h_step_51808 (fun β => β.1 = φ) α
    refine (Eq.trans ?_ e).trans rfl
    refine aux_eq_lem_11186 fun α _ => ?_
    rw [eq_of_list_lem_18 _ (Finset.nodup_toList _) _ (Finset.mem_toList.2 (Finset.mem_univ α.1))
      fun c _ hc => if_neg fun e => hc e.symm, if_pos rfl]
  have hB : ∀ φ : Φ, (aux_sym_4518 Finset.univ fun α : Φ × Fin (r + 1) => if α.1 = φ then x α else 0) =
      aux_sym_4518 Finset.univ fun β : Unit × Fin (r + 1) => x (φ, β.2) := by
    intro φ
    have e := finset_of_list_lem hI (Finset.univ : Finset (Unit × Fin (r + 1))).toList
      (fun α β => if α = (φ, β.2) then x α else 0) fun α β => h_step_51808 (fun γ => γ = (φ, β.2)) α
    refine (Eq.trans ?_ e).trans ?_
    · refine aux_eq_lem_11186 fun α _ => ?_
      by_cases hα : α.1 = φ
      · rw [if_pos hα, eq_of_list_lem_18 _ (Finset.nodup_toList _) _
          (Finset.mem_toList.2 (Finset.mem_univ ((), α.2))) fun c _ hc => if_neg fun e => hc ?_]
        · split_ifs with h
          · rfl
          · exact (h (Prod.ext_iff.2 ⟨hα, rfl⟩)).elim
        · exact Prod.ext (Subsingleton.elim _ _) (by rw [e])
      · rw [if_neg hα, eq_zero_of_list_lem_8 _ _ fun c _ => if_neg fun e => hα (by rw [e])]
    · show ((Finset.univ : Finset (Unit × Fin (r + 1))).toList.map _).foldr (· ⊞₂ ·) 0 =
        ((Finset.univ : Finset (Unit × Fin (r + 1))).toList.map _).foldr (· ⊞₂ ·) 0
      congr 2
      funext β
      exact (eq_of_list_lem_18 _ (Finset.nodup_toList _) (fun k => if k = (φ, β.2) then x k else 0)
        (Finset.mem_toList.2 (Finset.mem_univ (φ, β.2))) fun c _ hc => if_neg hc).trans (if_pos rfl)
  show aux_sym_4518 Finset.univ x = aux_sym_4518 Finset.univ fun φ : Φ => aux_sym_4518 Finset.univ fun β : Unit × Fin (r + 1) =>
    (F (φ, β.2)).Y fun o => X o (φ, β.2)
  rw [hA]
  exact aux_eq_lem_11186 fun φ _ => hB φ

end aux_sym_10207.aux_sym_142.AuxNs1618
