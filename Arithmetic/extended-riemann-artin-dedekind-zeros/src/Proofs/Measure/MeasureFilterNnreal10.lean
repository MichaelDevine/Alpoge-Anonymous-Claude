module

public import Proofs.Measure.MeasureFilterNnreal11
public import Proofs.General.NnrealEq10

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.Filter.MeasureFilterNs16

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs829 aux_sym_10207.Filter

variable {w : aux_sym_9833.AuxNs1686}

private theorem aux_lem_16242 {Γ Δ : Type} {X : aux_sym_1797 → Γ} (hX : Loc X) (f : Γ → Δ) : Loc (f ∘ X) := by
  obtain ⟨I, hI⟩ := hX
  exact ⟨I, fun x y h => by simp only [Function.comp_apply, hI h]⟩

private theorem aux_lem_14036 {Γ Δ : Type} {X : aux_sym_1797 → Γ} (hX : Loc X) (f : Γ → Δ) :
    aux_sym_34 X (aux_sym_9505 w.A.toAuxStruct53 (f ∘ X)) := by
  intro g hg
  refine aux_sym_9660 (aux_lem_16242 hX f) g ?_
  change f ∘ X ∘ g.1.symm = f ∘ X
  exact congrArg (f ∘ ·) hg

private theorem list_sum_eq_lem_13 {n n' : w.A.M.F} (h : aux_sym_6440.aux_sym_9799 n n') (u : ℕ → w.A.M.F) (l : List ℕ)
    (hu : ∀ i ∈ l, aux_sym_6440.AuxNs5301 n n' (u i)) :
    aux_sym_6440.AuxNs5301 n n' (List.foldr (fun a b => box a b) 0 (l.map u)) ∧
      aux_sym_6129 n (List.foldr (fun a b => box a b) 0 (l.map u)) = (l.map fun i => aux_sym_6129 n (u i)).sum := by
  induction l with
  | nil => exact ⟨h.aux_lem_30355 0, by simp [aux_eq_zero_lem_235]⟩
  | cons a l ih =>
    obtain ⟨hk, hs⟩ := ih fun i hi => hu i (by simp [hi])
    have ha := hu a (by simp)
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact ⟨h.aux_lem_29127 ha hk, by rw [h.aux_eq_lem_12972 ha hk, hs]⟩

theorem aux_eq_zero_lem_558 (B : aux_sym_788) : (aux_sym_788.aux_sym_191 w.A.toAuxStruct53 B).aux_sym_181 = 0 := by
  have hIs : B.Is (Quotient.mk'' : aux_sym_1797 → Quotient B.aux_sym_353) := Setoid.ker_mk_eq B.aux_sym_353
  rw [(aux_sym_788.aux_sym_2786 (W := w.A.toAuxStruct53) B).aux_sym_181, hIs.top, neg_eq_zero]
  exact (w.A.toAuxStruct53.aux_eq_zero_lem_665 (aux_lem_15041 hIs.aux_decl_367)).1

theorem finset_sum_mem_lem_25 {Γ Φ : Type} [Fintype Γ] {m : ℕ} (v : AuxNs269) (T : Γ → Φ × Fin (m + 1) → ℤ)
    (X : aux_sym_1797 → Γ) (hX : AuxNs2909 X) (B : aux_sym_788) (hB : B.Is X) :
    aux_sym_6129 ((auxDef_66 (w := w) m v T).Y X) (aux_sym_788.aux_sym_191 w.A.toAuxStruct53 B) =
      -∑ i ∈ Finset.range m, H (fun o => auxDef_10052 v i (T (X o))) := by
  have h_step_9377 : Loc X := hX.1
  have h_step_39365 := aux_sym_788.aux_sym_2786 (W := w.A.toAuxStruct53) B
  have h_step_51685 : aux_sym_6440.AuxNs5301 (aux_sym_788.top w.A.toAuxStruct53 B) (aux_sym_788.aux_sym_191 w.A.toAuxStruct53 B)
      ((auxDef_66 (w := w) m v T).Y X) :=
    aux_sym_788.aux_lem_21342 (AuxNs2796.aux_lem_19688 hB (aux_lem_3104 v T X hX))
  rw [h_step_39365.aux_eq_lem_14407 h_step_51685, aux_sym_876]
  congr 1
  have hk : ∀ i ∈ (Finset.range m).toList, aux_sym_6440.AuxNs5301 (aux_sym_788.top w.A.toAuxStruct53 B)
      (aux_sym_788.aux_sym_191 w.A.toAuxStruct53 B) (aux_sym_9505 w.A.toAuxStruct53 fun o => auxDef_10052 v i (T (X o))) :=
    fun i _ => aux_sym_788.aux_lem_21342 (AuxNs2796.aux_lem_19688 hB (aux_lem_14036 h_step_9377 (fun x => auxDef_10052 v i (T x))))
  change aux_sym_6129 _ (aux_sym_4518 (Finset.range m) fun i => aux_sym_9505 w.A.toAuxStruct53 fun o => auxDef_10052 v i (T (X o))) = _
  unfold aux_sym_4518
  rw [(list_sum_eq_lem_13 h_step_39365 _ _ hk).2, Finset.sum_map_toList]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hB.top]
  exact aux_eq_lem_981 h_step_9377 (AuxNs2796.aux_lem_24822 X (fun x => auxDef_10052 v i (T x)))

end aux_sym_10207.Filter.MeasureFilterNs16
