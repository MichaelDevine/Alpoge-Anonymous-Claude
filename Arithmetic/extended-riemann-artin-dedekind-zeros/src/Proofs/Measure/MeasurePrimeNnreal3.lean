module
public import Proofs.Measure.MeasureZmodPrime76
public import Proofs.Measure.MeasureMatrixSubmoduleEq6

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.AuxNs829.AuxNs1876
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 AuxNs355 aux_sym_10033

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (S : aux_sym_10109 D) {r : ℕ}
  {U : Set ℝ} {lam : ℝ≥0} {ι : ℕ ↪ ℕ}

omit [W.IsDense] in
theorem of_finset_lem_334 {Ξ h_step_14826 : W.M.F} (h : aux_sym_6440.aux_sym_9799 Ξ h_step_14826) {σ : Type} (s : Finset σ) (u : σ → W.M.F)
    (hu : ∀ i ∈ s, aux_sym_6440.AuxNs5301 Ξ h_step_14826 (u i)) : aux_sym_6440.AuxNs5301 Ξ h_step_14826 (aux_sym_4518 s u) := by
  unfold aux_sym_4518
  have hl : ∀ i ∈ s.toList, aux_sym_6440.AuxNs5301 Ξ h_step_14826 (u i) := fun i hi => hu i (Finset.mem_toList.mp hi)
  generalize s.toList = l at hl ⊢
  induction l with
  | nil => exact h.aux_lem_30355 0
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons]
    exact h.aux_lem_29127 (hl a (by simp)) (ih fun i hi => hl i (by simp [hi]))

theorem aux_lem_14290 (hW : aux_sym_9833.auxDef_5356) (hUo : IsOpen U) (hUI : U ⊆ aux_decl_165 p) (h_step_6258 : AuxNs149 p (aux_sym_9676 U) lam) (v : AuxNs269) :
    aux_sym_6440.AuxNs5301 (S.finsetDef_187 (aux_sym_9676 U) lam ι 0 (r + 1)) (S.aux_sym_10777 (aux_sym_9676 U) ι (low p 0 (r + 1)))
      (zmodDef_159 S 1 (auxDef_280 r 1 (aux_sym_9676 U)) (aux_sym_225 ι r) v) := by
  obtain ⟨c, N, hN, he⟩ := aux_sym_10207.AuxNs829.MeasureMatrixNs24.nnreal_finset_le_lem S (ι := ι) (r := r) hW hUo hUI h_step_6258 v
  rw [he]
  have h_step_19063 := (S.aux_lem_12406 (ι := ι) h_step_6258 0 (r + 1)).1
  refine aux_sym_6440.AuxNs5301.symm (of_finset_lem_334 h_step_19063 _ _ fun i _ => h_step_19063.aux_sym_5039 ?_ _)
  exact S.aux_lem_19596 (ι := ι) h_step_6258 (hN i)

end aux_sym_10207.AuxNs829.AuxNs1876
