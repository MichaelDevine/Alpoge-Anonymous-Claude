import Proofs.Matrix.MatrixZmodPrime11

noncomputable section
namespace aux_sym_5167.aux_sym_10058.aux_sym_8238
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_4249.AuxNs4096 aux_sym_4249.AuxNs4096.AuxNs5507 aux_sym_4249.AuxNs4096.aux_sym_9450 aux_sym_5167.E.aux_sym_5792 aux_sym_5167.aux_sym_10058

private theorem eval_eq_lem_116 {L L' α : Type} [Lattice L] [Lattice L'] (T : L → L')
    (hsup : ∀ a b, T (a ⊔ b) = T a ⊔ T b) (hinf : ∀ a b, T (a ⊓ b) = T a ⊓ T b) (f : α → L) (x : aux_sym_7815 α) :
    (x.eval fun a => T (f a)) = T (x.eval f) := by
  induction x with
  | atom a => rfl
  | sup x y ih ih' => simp only [aux_sym_7815.eval, ih, ih', hsup]
  | inf x y ih ih' => simp only [aux_sym_7815.eval, ih, ih', hinf]

theorem aux_lem_33078 (h : AuxNs5194) : zmodPrimeNnrealDef := by
  intro p _ _ W n ζ ξ κ l ι _ _ dep E E' σ x hc hE h_step_42058
  obtain ⟨g, hg⟩ := aux_sym_1256.AuxNs2796.aux_lem_28708 hE h_step_42058
  have h_step_30658 : (fun α => aux_decl_574 g (E α)) = E' :=
    funext fun α => funext fun ω => congrFun (congrFun hg ω) α
  have atom : ∀ a : G.AuxNs470 dep (ι → AuxNs265 p), auxDef_2123 ξ E' (auxDef_7564 dep) σ a =
      (W.act.hom g).app Unit (auxDef_2123 ξ E (auxDef_7564 dep) σ a) := by
    intro a
    have frame : AuxNs564 (Matrix.of (G.aux_sym_53 dep a.y (auxDef_7564 dep))) := (h p dep a.y (auxDef_7564 dep)).1
    simp only [auxDef_2123]
    rw [← h_step_30658, ← hc.aux_sym_5969.aux_sym_2144 E _ _ g hE frame]
    rfl
  have word : x.eval (auxDef_2123 ξ E' (auxDef_7564 dep) σ) =
      (W.act.hom g).app Unit (x.eval (auxDef_2123 ξ E (auxDef_7564 dep) σ)) := by
    rw [← eval_eq_lem_116 _ (map_sup _) (map_inf _)]
    exact congrArg (fun f => x.eval f) (funext atom)
  rw [word]
  exact (W.fld_1840 g Unit _).symm

end aux_sym_5167.aux_sym_10058.aux_sym_8238
