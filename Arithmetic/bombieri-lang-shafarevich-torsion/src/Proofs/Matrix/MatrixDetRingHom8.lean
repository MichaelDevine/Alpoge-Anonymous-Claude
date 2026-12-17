import Proofs.General.AuxDefs6
import Proofs.MvPolynomial.MvpolyMatrixDetEq23
set_option autoImplicit false

theorem aux_sym_7646.aux_lem_12984 : aux_sym_7646.AuxStruct206 → aux_sym_7646.derivationAlgHomComplexDef_5 → aux_sym_7646.auxDef_14060 → aux_sym_7646.derivationComplexDef_3 := by
  intro aux_sym_6199 fl aux_sym_6762 s N n d a b p c θ k A _ _ _ _ _ δ F g m mu f f'
  funext φ
  refine congrArg (fun M : Matrix (Fin p) (Fin p) ℂ => M.det.re) (aux_sym_7646.aux_sym_3740.aux_sym_5331 fun v => ?_)
  obtain ⟨r, Φ, aux_sym_6612, rfl, h⟩ := fl p k A δ φ v
  obtain ⟨u, w⟩ := aux_sym_6762 s N n d a b 1 k A F _ Φ f Metric.isOpen_ball fun x => (h x).1
  obtain ⟨u', w'⟩ := aux_sym_6762 s N n d a b 1 k A _ _ Φ f' Metric.isOpen_ball fun x => (h x).1
  have q := m.invariant 1 _ _ _ (fun y => g.val.map (Φ y : A →+* ℂ)) u u' (fun i j => (h (g.val i j)).1)
    (fun y _ => ⟨aux_sym_7646.aux_sym_3740.aux_decl_179 _ g, aux_sym_7646.aux_sym_3740.aux_decl_458 (Φ y : A →+* ℂ) g (((aux_sym_6199.aux_sym_6351 s N d).2 A F mu).2.1 g)⟩) 0 (Metric.mem_ball_self aux_sym_6612) fun _ => 1
  rw [aux_sym_7646.aux_sym_5344, aux_sym_7646.aux_sym_5344, w p δ v 0 _ fun x => (h x).2, w' p δ v 0 _ fun x => (h x).2, map_sum, map_sum] at q
  simp only [map_smul] at q
  exact q
