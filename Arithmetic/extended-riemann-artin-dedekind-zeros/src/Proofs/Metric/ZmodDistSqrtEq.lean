module

public import Proofs.Measure.MeasureLogSqrtDefs
public import Proofs.Measure.MeasureZmodCoprime9
public import Proofs.Finset.NnrealFinsetCard19
public import Proofs.Measure.MeasureFilterDistEqZero3
public import Proofs.Metric.DistNnrealFinsetEq12
public import Proofs.Measure.MeasureFinsetCard2

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs200.AuxNs1625.AuxNs3163

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_5838

variable {w : aux_sym_9833.AuxNs1686}

namespace AuxNs4241

theorem zmod_eq_lem_139 {a b : ℕ} (h : a = b) (x : ZMod b) :
    ((Equiv.cast (congrArg ZMod h)).symm x).val = x.val := by
  subst h; rfl

end AuxNs4241

theorem nonempty_of_zmod_dist_lem {sc : AuxStruct286} {h η : ℝ} {σ : Type} [Fintype σ] [DecidableEq σ] {N : ℕ} {P : σ → aux_sym_2427}
    {q q' : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] (J : ∀ α, w.AuxNs3805 sc (q α) (aux_sym_9581 h η P α))
    (ζ' : ∀ α, α ∈ (Finset.univ : Finset σ) → ZmodDistLogStruct2 w sc (q' α) (aux_sym_9581 h η P α))
    (hζ : ∀ α (hα : α ∈ (Finset.univ : Finset σ)), aux_sym_7357.ZmodNnrealStruct (ζ' α hα))
    (Y : AuxStruct302 w (∀ k : σ × Fin N, ZMod (auxDef_9962 N Finset.univ q q' k))) {R D o d ε' : ℝ}
    (hY : ∀ Z : aux_sym_1797 → ∀ k : σ × Fin N, ZMod (auxDef_9962 N Finset.univ q q' k), AuxNs2909 Z →
      dist (Y.Y Z)
          (((AuxStruct302.box (AuxStruct302.aux_decl_151 fun k : {k : σ × Fin N // k.1 ∈ (Finset.univ : Finset σ)} => (ζ' k.1.1 k.2).toAuxStruct302)
            (AuxStruct302.aux_decl_151 fun k : {k : σ × Fin N // k.1 ∉ (Finset.univ : Finset σ)} => (J k.1.1).toAuxStruct302)).aux_sym_254
            (zmodDef_294 N Finset.univ q q') (of_zmod_lem_113 N Finset.univ q q')).Y Z) ≤ d ∧
        w.aux_sym_49 (Y.Y Z) R D o)
    (hd : d ≤ ε' * Real.sqrt (Fintype.card (σ × Fin N))) :
    Nonempty (AuxStruct23 w sc h η (fun p : σ × Fin N => P p.1) (fun p : σ × Fin N => q' p.1) D R o ε') := by
  have hbq : ∀ k : σ × Fin N, auxDef_9962 N Finset.univ q q' k = q' k.1 := fun k => if_pos (Finset.mem_univ _)
  let e : (∀ k : σ × Fin N, ZMod (auxDef_9962 N Finset.univ q q' k)) ≃ (∀ k : σ × Fin N, ZMod (q' k.1)) :=
    Equiv.piCongrRight fun k => Equiv.cast (congrArg ZMod (hbq k))
  have hu : ∀ X : aux_sym_1797 → (∀ k : σ × Fin N, ZMod (q' k.1)), AuxNs2909 X → AuxNs2909 fun o => e.symm (X o) :=
    fun X hX => aux_sym_1069.aux_lem_17925 hX e.symm
  refine ⟨⟨fun p => ζ' p.1 (Finset.mem_univ p.1), fun p => hζ p.1 (Finset.mem_univ p.1), Y.aux_sym_254 e.symm hu,
    fun X hX => (hY _ (hu X hX)).2, fun X hX => ?_⟩⟩
  set aux_sym_924 : aux_sym_1797 → ∀ k : σ × Fin N, ZMod (auxDef_9962 N Finset.univ q q' k) := fun o => e.symm (X o) with h_step_2853
  have h1 := (hY aux_sym_924 (hu X hX)).1
  set Z₂ := fun o => (zmodDef_294 N Finset.univ q q' (aux_sym_924 o)).1 with h_step_20845
  set Z₃ := fun o => (zmodDef_294 N Finset.univ q q' (aux_sym_924 o)).2 with h_step_51621
  have aux_sym_5944 : AuxNs2909 (aux_sym_352 Z₂ Z₃) := of_zmod_lem_113 N Finset.univ q q' aux_sym_924 (hu X hX)
  obtain ⟨h_step_52876, -, -⟩ := aux_sym_3104.1 aux_sym_5944
  have h_step_43166 : ∀ o (k : {k : σ × Fin N // k.1 ∈ (Finset.univ : Finset σ)}), Z₂ o k = X o k.1 := by
    intro o k
    show (((e.symm (X o)) k.1).val : ZMod (q' k.1.1)) = X o k.1
    rw [show ((e.symm (X o)) k.1).val = (X o k.1).val from
      AuxNs4241.zmod_eq_lem_139 (hbq k.1) (X o k.1), ZMod.natCast_zmod_val]
  have hempty : IsEmpty {k : σ × Fin N // k.1 ∉ (Finset.univ : Finset σ)} :=
    ⟨fun k => k.2 (Finset.mem_univ _)⟩
  have h0 : (AuxStruct302.aux_decl_151 fun k : {k : σ × Fin N // k.1 ∉ (Finset.univ : Finset σ)} => (J k.1.1).toAuxStruct302).Y Z₃ = 0 := by
    change aux_sym_4518 Finset.univ _ = 0
    exact aux_sym_4249.aux_sym_1256.aux_eq_zero_lem_1626 fun i _ => (IsEmpty.false i).elim
  obtain ⟨h_step_40667, hindep⟩ := aux_iff_lem_1763.1 h_step_52876
  obtain ⟨𝒦, h_step_11735, hmem, -⟩ := aux_mem_lem_1470 hindep (x := fun k => (ζ' k.1.1 k.2).toAuxStruct302.Y fun o => Z₂ o k)
    fun k => ⟨aux_lem_25551 w.A.prod ((ζ' k.1.1 k.2).toAuxStruct302.mean _ (h_step_40667 k)), (ζ' k.1.1 k.2).toAuxStruct302.fix _ (h_step_40667 k)⟩
  have hpi : (AuxStruct302.aux_decl_151 fun k : {k : σ × Fin N // k.1 ∈ (Finset.univ : Finset σ)} => (ζ' k.1.1 k.2).toAuxStruct302).Y Z₂ =
      (AuxStruct302.aux_decl_151 fun p : σ × Fin N => (ζ' p.1 (Finset.mem_univ p.1)).toAuxStruct302).Y X := by
    change aux_sym_4518 Finset.univ _ = aux_sym_4518 Finset.univ _
    rw [← Finset.map_univ_equiv (Equiv.subtypeUnivEquiv (fun k : σ × Fin N => Finset.mem_univ k.1)).symm,
      aux_sym_4366.eq_of_finset_lem_98 h_step_11735 _ fun k _ => hmem _]
    refine aux_eq_lem_11186 fun k _ => ?_
    simp only [h_step_43166]
    rfl
  have h_step_2030 : ((AuxStruct302.box (AuxStruct302.aux_decl_151 fun k : {k : σ × Fin N // k.1 ∈ (Finset.univ : Finset σ)} => (ζ' k.1.1 k.2).toAuxStruct302)
      (AuxStruct302.aux_decl_151 fun k : {k : σ × Fin N // k.1 ∉ (Finset.univ : Finset σ)} => (J k.1.1).toAuxStruct302)).aux_sym_254
      (zmodDef_294 N Finset.univ q q') (of_zmod_lem_113 N Finset.univ q q')).Y aux_sym_924 =
      (AuxStruct302.aux_decl_151 fun p : σ × Fin N => (ζ' p.1 (Finset.mem_univ p.1)).toAuxStruct302).Y X := by
    change (AuxStruct302.aux_decl_151 _).Y Z₂ ⊞₂ (AuxStruct302.aux_decl_151 _).Y Z₃ = _
    rw [h0, aux_sym_4274, hpi]
  rw [h_step_2030] at h1
  exact le_trans h1 hd

end aux_sym_10207.AuxNs200.AuxNs1625.AuxNs3163
