module

public import Proofs.ZMod.ZmodNnrealFinset5
public import Proofs.ZMod.ZmodNnrealEq2

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs200.AuxNs710

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.AuxNs200.AuxNs319

variable {w : AuxNs1686} {σ₁ σ₀ : Type} [Fintype σ₁] [DecidableEq σ₁] [Fintype σ₀] [DecidableEq σ₀]

theorem of_zmod_lem_163 (N : ℕ) (q : σ₁ ⊕ σ₀ → ℕ) (q' : σ₀ → ℕ) [∀ α, NeZero (q α)] [∀ i, NeZero (q' i)]
    (F₀ : ∀ k : {k : (σ₁ ⊕ σ₀) × Fin N // k.1 ∈ aux_sym_565 σ₁ σ₀}, AuxStruct302 w (ZMod (auxDef_4718 q q' k.1.1)))
    (F₁ : ∀ α, AuxStruct302 w (ZMod (q α))) :
    aux_sym_7087 (push (aux_sym_254 (zmodDef_140 N q q') (aux_lem_4075 N q q')
        ((AuxStruct302.box (AuxStruct302.aux_decl_151 F₀) (AuxStruct302.aux_decl_151 fun k : {k : (σ₁ ⊕ σ₀) × Fin N // k.1 ∉ aux_sym_565 σ₁ σ₀} => F₁ k.1.1)).aux_sym_254
          (zmodDef_294 N (aux_sym_565 σ₁ σ₀) q (auxDef_4718 q q')) (of_zmod_lem_113 N (aux_sym_565 σ₁ σ₀) q (auxDef_4718 q q')))))
      (AuxStruct302.aux_decl_151 fun k : σ₁ × Fin N => F₁ (Sum.inl k.1)) 0 := by
  intro X hX
  obtain ⟨U, hU, hUX⟩ := aux_lem_9289 (∀ k : σ₀ × Fin N, ZMod (q' k.1)) hX.1
  have h_step_36681 : AuxNs2909 (aux_sym_352 X U) := aux_sym_3104.2 ⟨hX, hU, hUX.symm⟩
  rw [aux_eq_lem_14559 _ X U h_step_36681]
  set b : aux_sym_1797 → ∀ k : (σ₁ ⊕ σ₀) × Fin N, ZMod (aux_sym_10207.auxDef_9962 N (aux_sym_565 σ₁ σ₀) q (auxDef_4718 q q') k) :=
    fun o => zmodDef_140 N q q' (aux_sym_352 X U o)
  have h_step_5851 : AuxNs2909 b := aux_lem_24513 (aux_lem_4075 N q q') _ h_step_36681
  set Z₂ := fun o => (aux_sym_10207.zmodDef_294 N (aux_sym_565 σ₁ σ₀) q (auxDef_4718 q q') (b o)).1
  set Z₃ := fun o => (aux_sym_10207.zmodDef_294 N (aux_sym_565 σ₁ σ₀) q (auxDef_4718 q q') (b o)).2
  have aux_sym_5944 : AuxNs2909 (aux_sym_352 Z₂ Z₃) := of_zmod_lem_113 N (aux_sym_565 σ₁ σ₀) q (auxDef_4718 q q') b h_step_5851
  obtain ⟨h_step_52876, h_step_52687, hI⟩ := aux_sym_3104.1 aux_sym_5944
  have h_step_43166 : ∀ o (k : σ₁ × Fin N), Z₃ o (auxDef_726 N k) = X o k := by
    intro o k
    exact zmod_eq_lem_160 (aux_eq_lem_8241 N q q' k.1 k.2) (X o k)
  have h_step_55675 : auxDef_10189 X Z₃ := by
    intro ω ω' h
    funext k
    rw [← h_step_43166 ω k, ← h_step_43166 ω' k, h]
  have hY : ((AuxStruct302.box (AuxStruct302.aux_decl_151 F₀) (AuxStruct302.aux_decl_151 fun k : {k : (σ₁ ⊕ σ₀) × Fin N // k.1 ∉ aux_sym_565 σ₁ σ₀} =>
      F₁ k.1.1))).Y (aux_sym_352 Z₂ Z₃) = (AuxStruct302.aux_decl_151 F₀).Y Z₂ ⊞₂
        (AuxStruct302.aux_decl_151 fun k : {k : (σ₁ ⊕ σ₀) × Fin N // k.1 ∉ aux_sym_565 σ₁ σ₀} => F₁ k.1.1).Y Z₃ := rfl
  change dist (aux_decl_921 X ((AuxStruct302.box (AuxStruct302.aux_decl_151 F₀) (AuxStruct302.aux_decl_151 fun k : {k : (σ₁ ⊕ σ₀) × Fin N // k.1 ∉ aux_sym_565 σ₁ σ₀} =>
      F₁ k.1.1)).Y (aux_sym_352 Z₂ Z₃))) _ ≤ 0
  rw [hY, aux_eq_lem_2134 hI h_step_55675 (aux_lem_25551 w.A.prod ((AuxStruct302.aux_decl_151 F₀).mean Z₂ h_step_52876))
    ((AuxStruct302.aux_decl_151 F₀).fix Z₂ h_step_52876) ((AuxStruct302.aux_decl_151 _).fix Z₃ h_step_52687)]
  obtain ⟨h_step_40667, hindep⟩ := aux_iff_lem_1763.1 h_step_52687
  obtain ⟨𝒦, h_step_11735, hmem, -⟩ := aux_mem_lem_1470 hindep (x := fun k => (F₁ k.1.1).Y fun o => Z₃ o k)
    fun k => ⟨aux_lem_25551 w.A.prod ((F₁ k.1.1).mean _ (h_step_40667 k)), (F₁ k.1.1).fix _ (h_step_40667 k)⟩
  have aux_sym_8919 : (AuxStruct302.aux_decl_151 fun k : {k : (σ₁ ⊕ σ₀) × Fin N // k.1 ∉ aux_sym_565 σ₁ σ₀} => F₁ k.1.1).Y Z₃ =
      (AuxStruct302.aux_decl_151 fun k : σ₁ × Fin N => F₁ (Sum.inl k.1)).Y X := by
    change aux_sym_4518 Finset.univ _ = aux_sym_4518 Finset.univ _
    rw [← Finset.map_univ_equiv (auxDef_726 (σ₀ := σ₀) N),
      aux_sym_4366.eq_of_finset_lem_98 h_step_11735 (auxDef_726 N).toEmbedding fun k _ => hmem _]
    refine aux_eq_lem_11186 fun k _ => ?_
    change (F₁ (Sum.inl k.1)).Y (fun o => Z₃ o (auxDef_726 N k)) = _
    simp only [h_step_43166]
  have hfix : aux_decl_921 X ((AuxStruct302.aux_decl_151 fun k : σ₁ × Fin N => F₁ (Sum.inl k.1)).Y X) =
      (AuxStruct302.aux_decl_151 fun k : σ₁ × Fin N => F₁ (Sum.inl k.1)).Y X :=
    AuxNs355.aux_eq_lem_16652 ((aux_lem_5172 X).1.aux_sym_571 (aux_lem_5172 X).2) ((AuxStruct302.aux_decl_151 _).fix X hX)
  rw [aux_sym_8919, hfix, dist_self]

end aux_sym_10207.AuxNs200.AuxNs710
