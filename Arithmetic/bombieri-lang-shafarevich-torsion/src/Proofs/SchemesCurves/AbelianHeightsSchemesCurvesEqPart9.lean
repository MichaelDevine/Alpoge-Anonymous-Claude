module
public import Proofs.SchemesCurves.AbelianHeightsMatrixDetStruct36

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open CategoryTheory AlgebraicGeometry

private lemma schemes_curves_eq_of_scheme_lem_900 {R : Type} [CommRing R] {Y : Scheme} (P : Spec (.of R) ⟶ Y)
    {W U : Y.Opens} (hWU : W ≤ U) (hP : ⊤ ≤ P ⁻¹ᵁ W) (s : Γ(Y, U)) :
    AbelianVariety.sectionValue P W (Y.presheaf.map (homOfLE hWU).op s) =
      AbelianVariety.sectionValue P U s := by
  have h_eq_hyp_6392 : ⊤ ≤ P ⁻¹ᵁ U := fun y hy => hWU (hP hy)
  unfold AbelianVariety.sectionValue
  simp only [hP, h_eq_hyp_6392, ↓reduceDIte]
  congr 1
  rw [← CommRingCat.comp_apply, Scheme.Hom.map_appLE]

private lemma schemes_curves_eq_of_irred_scheme_lem {Y : Scheme} [IrreducibleSpace Y] {W U : Y.Opens}
    [Nonempty W] [Nonempty U] (hWU : W ≤ U) (s : Γ(Y, U)) :
    (Y.germToFunctionField W).hom (Y.presheaf.map (homOfLE hWU).op s) =
      (Y.germToFunctionField U).hom s :=
  TopCat.Presheaf.germ_res_apply _ _ _ _ _

theorem schemes_curves_eq_lem_166 : IsSchemesCurvesEqPred80 := by
  intro h_norm_lt_hyp_26 F _ A σ U t u N M hM hu hN n c f h V hV h_nonempty_hyp_18 hf zmodDef_48 hsum
  choose ConvexMeasureNs1028 h_step_hyp_25466 s hs artin_galois_eq_lem_4258 using zmodDef_48
  obtain ⟨z0, h_step_hyp_21172⟩ := h_nonempty_hyp_18
  let pt : Spec (.of ℂ) := default
  let x0 : A.toOver.left := (Additive.toMul (A.matrixDef_676 u N M z0)).left.base pt
  have hx0 : ∀ k, x0 ∈ ConvexMeasureNs1028 k := fun k =>
    (artin_galois_eq_lem_4258 k z0 h_step_hyp_21172).1 (show pt ∈ (⊤ : (Spec (.of ℂ)).Opens) from trivial)
  let S : A.toOver.left.Opens :=
    ⟨⋂ k, (ConvexMeasureNs1028 k : Set A.toOver.left), isOpen_iInter_of_finite fun k => (ConvexMeasureNs1028 k).isOpen⟩
  obtain ⟨W, h_analytic_hyp_30, h_step_hyp_53078, h_step_hyp_20798⟩ := exists_isAffineOpen_mem_and_subset (U := S) (Set.mem_iInter.2 hx0)
  have hWU : ∀ k, W ≤ ConvexMeasureNs1028 k := fun k x hx => Set.mem_iInter.1 (h_step_hyp_20798 hx) k
  have h_nonempty_hyp_16 : Nonempty W := ⟨⟨x0, h_step_hyp_53078⟩⟩
  let s' : Fin n → Γ(A.toOver.left, W) := fun k =>
    A.toOver.left.presheaf.map (homOfLE (hWU k)).op (s k)
  let V' := V ∩ {z | ⊤ ≤ (Additive.toMul (A.matrixDef_676 u N M z)).left ⁻¹ᵁ W}
  have hcont : Continuous fun z : Fin A.dim → ℂ => N.mulVec (((M : ℂ)⁻¹) • z) :=
    Continuous.matrix_mulVec continuous_const (continuous_const_smul _)
  have h_step_hyp_6678 : IsOpen V' := hV.inter ((hu.coreArithmeticDef_1122 W 0).1.preimage hcont)
  have h_log_hyp_186 : z0 ∈ V' := by
    refine ⟨h_step_hyp_21172, ?_⟩
    intro y _
    obtain rfl : y = pt := Subsingleton.elim (α := ↥(Spec (CommRingCat.of ℂ))) y pt
    exact h_step_hyp_53078
  refine h_norm_lt_hyp_26 F A σ U t u N M hM hu hN W h_nonempty_hyp_16 h_analytic_hyp_30 V' h_step_hyp_6678 ⟨z0, h_log_hyp_186⟩ (fun z hz => hz.2) n c s'
    ?_ ?_
  · have h_step_hyp_46676 : (fun k => (A.toOver.left.germToFunctionField W).hom (s' k)) = f :=
      funext fun k => (schemes_curves_eq_of_irred_scheme_lem (hWU k) (s k)).trans (hs k)
    rw [h_step_hyp_46676]
    exact hf
  · intro z hz
    calc ∑ k, c k * AbelianVariety.sectionValue (Additive.toMul (A.matrixDef_676 u N M z)).left W (s' k)
        = ∑ k, c k * h k z := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [(artin_galois_eq_lem_4258 k z hz.1).2]
          exact congrArg (c k * ·) (schemes_curves_eq_of_scheme_lem_900 _ (hWU k) hz.2 (s k))
      _ = 0 := hsum z hz.1

end Arithmetic2.AbelianHeights
