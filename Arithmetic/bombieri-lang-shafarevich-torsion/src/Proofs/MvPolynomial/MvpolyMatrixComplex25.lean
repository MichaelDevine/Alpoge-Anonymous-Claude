import Proofs.MvPolynomial.MvpolyMatrixComplex29

noncomputable section
namespace aux_sym_5167.aux_sym_6953.AuxNs6656
open AuxNs2092.K AuxNs4304 Matrix Complex MvPolynomial aux_sym_5167.aux_sym_6953 AuxNs3737

theorem aux_lem_30930 : AuxNs3737 := by
  intro g M hM h₄ T
  obtain ⟨s, l, hs, heven⟩ := aux_eq_lem_12293 T hM.ne' h₄
  have h₂ : 2 ∣ M := dvd_trans (by norm_num) h₄
  let f : auxDef_3815 g M → auxDef_3815 g M := fun e =>
    ⟨s.map e.1, (aux_iff_lem_935 hM h₂ _).2 (heven _ ((aux_iff_lem_935 hM h₂ _).1 e.2))⟩
  have hinj : Function.Injective s.map := Finite.injective_iff_surjective.2 s.surjective
  have hf : Function.Bijective f :=
    Finite.injective_iff_bijective.1 fun e e' k => Subtype.ext (hinj (congrArg Subtype.val k))
  refine ⟨s, Equiv.ofBijective f hf, fun e => rfl, fun Ω W κ h_step_54887 hW h => ?_⟩
  obtain ⟨A, aux_sym_6395, hA⟩ := h.2.1
  exact ⟨A, aux_sym_6395, funext fun b => by rw [Pi.smul_apply, smul_eq_mul]; exact aux_eq_lem_13149 hs h h_step_54887 hW b,
    fun e j => sum_eq_of_matrix_complex_lem_7 hs h h_step_54887 hW hA e j,
    fun c P => aeval_sum_eq_of_mvpoly_lem h_step_54887 hW c (s.map c.1, s.map c.2) A _ (eq_of_matrix_complex_lem_152 hs h h_step_54887 hW hA c) P⟩

end aux_sym_5167.aux_sym_6953.AuxNs6656
