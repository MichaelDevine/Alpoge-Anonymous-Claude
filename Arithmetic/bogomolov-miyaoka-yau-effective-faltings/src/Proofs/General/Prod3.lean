import Proofs.General.AuxLemmas735

noncomputable section

open aux_sym_5167.V.aux_sym_956 aux_sym_5167.AuxNs4562

namespace aux_sym_5167.AuxNs4944

theorem prod_lem_82 {L K : Type} [Field L] [Field K] [Algebra L K] {p : ℕ} (y : Fin p → K) :
    AuxNs4408 (aux_sym_198 L ![1 / ∏ i, y i] ![y]) := fun O _ =>
  ⟨1, ![1], ![y], fun a => by fin_cases a; exact O.one_mem, by simp [aux_sym_198]⟩

theorem aux_lem_18138 {L K : Type} [Field L] [Field K] [Algebra L K] {X : AuxNs400 L K} {Δ : AuxNs4000 X}
    {n p m : ℕ} {τ : Fin p → K} {f : Fin (p + 1) → K} (h : auxDef_14018 Δ n m τ f) :
    auxDef_3994 Δ n m (wedgeD_2 L p τ) f := h

theorem aux_eq_zero_lem_1182 : aux_decl_856 (n := 0) (J := Unit) (fun _ => Set.univ) (fun _ _ => Set.univ) (fun _ _ => id)
    (fun _ _ _ => 1) (fun _ _ => 0) fun _ _ _ => 0 where
  isOpen _ _ := ⟨isOpen_univ, isOpen_univ, le_rfl⟩
  transition _ _ _ _ := ⟨trivial, rfl, differentiableAt_id⟩
  smooth _ _ := ⟨contDiffOn_const, fun _ _ => zero_le_one⟩
  agree _ _ _ _ _ := rfl
  support _ _ _ h := (h.2 trivial).elim
  compact _ := ⟨Set.univ, le_rfl, (Set.toFinite _).isCompact, fun _ h => (h.2 trivial).elim⟩
  aux_sym_6651 _ _ _ := by simp
  aux_sym_4241 _ := ⟨contDiffOn_const, fun _ => contDiffOn_const⟩
  aux_sym_5758 _ _ _ _ := by simp
  top _ _ _ _ := by simp
  below _ _ _ _ _ := Subsingleton.elim _ _

end aux_sym_5167.AuxNs4944
