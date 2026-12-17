import Proofs.Matrix.MatrixDetFinrankIff2

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace aux_sym_6671.L
open Matrix Module

theorem aux_lem_26434 (hc : Lie.aux_sym_8163) (co : Lie.AuxNs2224) (aux_sym_10256 : F.aux_sym_3740) (aux_sym_5791 : F.aux_sym_10759) : F.AuxNs5713 := by
  intro D
  have A : ∀ U y, D.aux_sym_5787 U y → ∃ U₀ ≤ U, D.AuxNs458 U₀ y ∧ D.aux_sym_179 U₀ y = D.aux_sym_179 U y := fun U y h => by
    obtain ⟨V, h1, h2, h3⟩ : ∃ V, D.Sub V ∧ aux_sym_4713 U ⊓ D.pp y ≤ aux_sym_4713 V ∧ ∀ U', D.Sub U' → aux_sym_4713 U ⊓ D.pp y ≤ aux_sym_4713 U' → V ≤ U' :=
      ⟨sInf {U' | D.Sub U' ∧ aux_sym_4713 U ⊓ D.pp y ≤ aux_sym_4713 U'}, aux_lem_26039 fun _ => And.left, fun x a => aux_iff_lem_1676.2 fun _ b => b.2 a,
        fun U' a b => sInf_le ⟨a, b⟩⟩
    have h4 := h3 U h.2.1 inf_le_left
    have h5 : D.aux_sym_5787 V y := ⟨h.1, h1, fun x a => h2 ⟨h.2.2 x (h4 a), _, rfl⟩⟩
    refine ⟨V, h4, ⟨h5, fun U' a b => h3 U' a ((le_inf h2 inf_le_right).trans b)⟩,
      Set.Subset.antisymm (fun x a => ⟨a.1, aux_sym_2070.2 h4 a.2⟩) fun x a => ⟨a.1, ?_⟩⟩
    obtain ⟨b, aux_sym_8407, aux_sym_6691⟩ := aux_sym_271 hc co h.1 a.1
    exact (aux_sym_6691 _ (aux_lem_13239 h1) (aux_sym_10238 h5.2.2)).2 (h2 ⟨(aux_sym_6691 _ (aux_lem_13239 h.2.1) (aux_sym_10238 h.2.2)).1 a.2, aux_sym_8407⟩)
  refine fun U y => ⟨A U y, fun t => ?_⟩
  have C : ∀ U' y', D.aux_sym_5787 U' y' → D.aux_sym_179 U y ⊆ D.aux_sym_179 U' y' → U ≤ U' := fun U' y' h s => by
    have m := s ⟨t.1.1, (sub_self y).symm ▸ zero_mem _⟩
    have N := aux_lem_24833 t.1 ((aux_sym_5791 D U' y' h).1 y m).1
    have k := ((aux_sym_5791 D U y t.1).2.1 _ N fun x a => ⟨a.1, aux_eq_lem_7561.ge ⟨a.2, sub_sub_sub_cancel_right x y y' ▸
      sub_mem (s a).2 m.2⟩⟩).1
    exact t.2 U' h.2.1 ((Submodule.eq_of_le_of_finrank_le (inf_le_inf_right _ (aux_sym_2070.2 inf_le_left)) (by
      rw [finrank_eq_lem_40 t.1, finrank_eq_lem_40 N]; omega)).ge.trans (inf_le_left.trans (aux_sym_2070.2 inf_le_right)))
  have d : D.aux_sym_1508 U ≤ U := Submodule.span_le.2 fun z ⟨x, a, x', b, e⟩ => e ▸ t.1.2.1 x a x' b
  refine ⟨fun x a => ?_, d.antisymm (t.2 _ (fun x a z b => Submodule.subset_span ⟨x, d a, z, d b, rfl⟩) fun w a => ?_), C⟩
  · obtain ⟨V, h1, h2, h3⟩ := A U x ((aux_sym_5791 D U y t.1).1 x a).1
    exact h1.antisymm (C V x h2.1 fun z b => h3.ge ⟨b.1, sub_sub_sub_cancel_right z x y ▸ sub_mem b.2 a.2⟩) ▸ h2
  · obtain ⟨c, c1, c2⟩ := (aux_sym_10256 D U y t.1).2.2.1
    have v := aux_sym_10238 t.1.2.2 w a.1
    have e := aux_iff_lem_1689.1 c2 _ v
    rw [mulVec_sub, sub_eq_zero, aux_eq_lem_10312, aux_eq_lem_12914 t.1.1 a.2, neg_neg] at e
    exact (congrArg (· ∈ aux_sym_4713 (D.aux_sym_1508 U)) e).mpr
      (mem_of_submodule_lem_51 (fun x a z b => by exact aux_sym_7515 (Submodule.subset_span ⟨x, a, z, b, rfl⟩)) _ v c c1)

end aux_sym_6671.L
