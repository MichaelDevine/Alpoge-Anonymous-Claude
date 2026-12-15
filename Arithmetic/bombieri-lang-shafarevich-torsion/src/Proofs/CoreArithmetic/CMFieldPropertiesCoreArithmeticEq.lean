import Proofs.CoreArithmetic.CMFieldPropertiesMatrix616

noncomputable section
namespace Arithmetic2.AllDegreesForm.CMFieldProperties
open PlacedTensorLiouville PlacedTensorLiouville.Heights PlacedTensorLiouville.MatrixLinearNs1650 PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770 PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 Arithmetic2.E.ConstantFamily Arithmetic2.AllDegreesForm

private theorem core_arithmetic_eq_lem_21998 {L L' α : Type} [Lattice L] [Lattice L'] (T : L → L')
    (hsup : ∀ a b, T (a ⊔ b) = T a ⊔ T b) (hinf : ∀ a b, T (a ⊓ b) = T a ⊓ T b) (f : α → L) (x : ArtinGaloisJoinNs α) :
    (x.eval fun a => T (f a)) = T (x.eval f) := by
  induction x with
  | atom a => rfl
  | sup x y ih ih' => simp only [ArtinGaloisJoinNs.eval, ih, ih', hsup]
  | inf x y ih ih' => simp only [ArtinGaloisJoinNs.eval, ih, ih', hinf]

theorem core_arithmetic_eq_lem_25504 (h : WittSubspaceNs898) : IsPrimeZmodEqPred := by
  intro p _ _ W n ζ ξ κ l ι _ _ dep E E' σ x hc hE h_exp_le_hyp_114
  obtain ⟨g, hg⟩ := MatrixLinearNs370.ConvexMeasureNs878.convex_measure_eq_lem_6604 hE h_exp_le_hyp_114
  have h_eq_hyp_5308 : (fun α => convex_measure_eq_lem_1760 g (E α)) = E' :=
    funext fun α => funext fun ω => congrFun (congrFun hg ω) α
  have atom : ∀ a : G.CoreArithmeticModNs dep (ι → WittSubspaceNs46 p), matrixDef_172 ξ E' (coreArithmeticDef_1600 dep) σ a =
      (W.act.hom g).app Unit (matrixDef_172 ξ E (coreArithmeticDef_1600 dep) σ a) := by
    intro a
    have frame : IsFrame (Matrix.of (G.matrix_linear_exists_lem dep a.y (coreArithmeticDef_1600 dep))) := (h p dep a.y (coreArithmeticDef_1600 dep)).1
    simp only [matrixDef_172]
    rw [← h_eq_hyp_5308, ← hc.IsAbsExistsPred204.zmod_eq_lem_226 E _ _ g hE frame]
    rfl
  have word : x.eval (matrixDef_172 ξ E' (coreArithmeticDef_1600 dep) σ) =
      (W.act.hom g).app Unit (x.eval (matrixDef_172 ξ E (coreArithmeticDef_1600 dep) σ)) := by
    rw [← core_arithmetic_eq_lem_21998 _ (map_sup _) (map_inf _)]
    exact congrArg (fun f => x.eval f) (funext atom)
  rw [word]
  exact (W.prop_fld_1460 g Unit _).symm

end Arithmetic2.AllDegreesForm.CMFieldProperties
