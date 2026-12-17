module
public import Proofs.Matrix.MatrixDetLinIndep2

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open CategoryTheory AlgebraicGeometry

private lemma of_scheme_lem_401 {R : Type} [CommRing R] {Y : Scheme} (P : Spec (.of R) ⟶ Y)
    {W U : Y.Opens} (hWU : W ≤ U) (hP : ⊤ ≤ P ⁻¹ᵁ W) (s : Γ(Y, U)) :
    AuxNs6036.aux_sym_3936 P W (Y.presheaf.map (homOfLE hWU).op s) =
      AuxNs6036.aux_sym_3936 P U s := by
  have h_step_36880 : ⊤ ≤ P ⁻¹ᵁ U := fun y hy => hWU (hP hy)
  unfold AuxNs6036.aux_sym_3936
  simp only [hP, h_step_36880, ↓reduceDIte]
  congr 1
  rw [← CommRingCat.comp_apply, Scheme.Hom.map_appLE]

private lemma of_scheme_lem_182 {Y : Scheme} [IrreducibleSpace Y] {W U : Y.Opens}
    [Nonempty W] [Nonempty U] (hWU : W ≤ U) (s : Γ(Y, U)) :
    (Y.germToFunctionField W).hom (Y.presheaf.map (homOfLE hWU).op s) =
      (Y.germToFunctionField U).hom s :=
  TopCat.Presheaf.germ_res_apply _ _ _ _ _

theorem aux_lem_1598 : auxDef_2996 := by
  intro h_step_20283 F _ A σ U t u N M hM hu hN n c f h V hV h_step_30291 hf aux_sym_1515 hsum
  choose MeasurableMeasureNs61 h_step_22528 s hs aux_sym_4750 using aux_sym_1515
  obtain ⟨z0, h_step_18726⟩ := h_step_30291
  let pt : Spec (.of ℂ) := default
  let x0 : A.toOver.left := (Additive.toMul (A.aux_sym_7692 u N M z0)).left.base pt
  have hx0 : ∀ k, x0 ∈ MeasurableMeasureNs61 k := fun k =>
    (aux_sym_4750 k z0 h_step_18726).1 (show pt ∈ (⊤ : (Spec (.of ℂ)).Opens) from trivial)
  let S : A.toOver.left.Opens :=
    ⟨⋂ k, (MeasurableMeasureNs61 k : Set A.toOver.left), isOpen_iInter_of_finite fun k => (MeasurableMeasureNs61 k).isOpen⟩
  obtain ⟨W, h_step_42474, h_step_46990, h_step_18403⟩ := exists_isAffineOpen_mem_and_subset (U := S) (Set.mem_iInter.2 hx0)
  have hWU : ∀ k, W ≤ MeasurableMeasureNs61 k := fun k x hx => Set.mem_iInter.1 (h_step_18403 hx) k
  have h_step_19053 : Nonempty W := ⟨⟨x0, h_step_46990⟩⟩
  let s' : Fin n → Γ(A.toOver.left, W) := fun k =>
    A.toOver.left.presheaf.map (homOfLE (hWU k)).op (s k)
  let V' := V ∩ {z | ⊤ ≤ (Additive.toMul (A.aux_sym_7692 u N M z)).left ⁻¹ᵁ W}
  have hcont : Continuous fun z : Fin A.dim → ℂ => N.mulVec (((M : ℂ)⁻¹) • z) :=
    Continuous.matrix_mulVec continuous_const (continuous_const_smul _)
  have h_step_5836 : IsOpen V' := hV.inter ((hu.aux_sym_4241 W 0).1.preimage hcont)
  have h_step_19906 : z0 ∈ V' := by
    refine ⟨h_step_18726, ?_⟩
    intro y _
    obtain rfl : y = pt := Subsingleton.elim (α := ↥(Spec (CommRingCat.of ℂ))) y pt
    exact h_step_46990
  refine h_step_20283 F A σ U t u N M hM hu hN W h_step_19053 h_step_42474 V' h_step_5836 ⟨z0, h_step_19906⟩ (fun z hz => hz.2) n c s'
    ?_ ?_
  · have h_step_41252 : (fun k => (A.toOver.left.germToFunctionField W).hom (s' k)) = f :=
      funext fun k => (of_scheme_lem_182 (hWU k) (s k)).trans (hs k)
    rw [h_step_41252]
    exact hf
  · intro z hz
    calc ∑ k, c k * AuxNs6036.aux_sym_3936 (Additive.toMul (A.aux_sym_7692 u N M z)).left W (s' k)
        = ∑ k, c k * h k z := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [(aux_sym_4750 k z hz.1).2]
          exact congrArg (c k * ·) (of_scheme_lem_401 _ (hWU k) hz.2 (s k))
      _ = 0 := hsum z hz.1

end aux_sym_5167.aux_sym_6953
