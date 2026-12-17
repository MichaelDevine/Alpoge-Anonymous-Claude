import Proofs.Scheme.SchemeNumberFieldMvpoly10
import Proofs.Matrix.MatrixSubmoduleLinearMapEq27

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxSynthPendingDepth 3
noncomputable section
namespace AuxNs1671.AuxNs6376
open aux_sym_6671 aux_sym_6671.aux_sym_2902 aux_sym_6671.aux_sym_2902.AuxStruct26 aux_sym_6671.L aux_sym_6671.AuxStruct54 Matrix Module
open aux_sym_9078 (aux_sym_5591 aux_sym_3628)
open aux_sym_9078.F (AuxNs39)
variable {D D' E : AuxStruct54} {σ : ℂ ≃+* ℂ} {T : AuxNs3698 D} {T' : AuxNs3698 D'} {P : AuxNs3698 E}
variable {e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n}
theorem _root_.AuxNs5269.aux_lem_15235 {aux_sym_6518 : ℕ} (lb : AuxNs5269.aux_sym_1288 aux_sym_6518) (a : AuxStruct182) (y : AuxStruct119) (S : aux_sym_10109) : AuxNs5269.ringHomComplexDef_7 aux_sym_6518 S := by
  refine fun g => AuxNs893.AuxNs873.mono (lb.good g) fun M M0 ⟨c, 𝒯, hg⟩ r 𝔲 𝒟 aux_sym_9946 B => ?_
  obtain ⟨aux_sym_10261, al⟩ := (S.C B.D).base M M0 aux_sym_9946
  obtain ⟨h_step_10285, z0, aux_sym_1305⟩ := aux_sym_168 (aux_sym_2832.iff_of_complex_lem_70.1 (aux_sym_2832.aux_mem_lem_50 M0)) al
  obtain ⟨ζ, z, f⟩ := aux_sym_168 z0 ((S.C B.E).base 3 three_pos dvd_rfl).2
  refine ⟨ζ, z, fun σ s x hx => ?_⟩
  obtain ⟨s1, s2⟩ := aux_sym_1305 σ (f σ s).1
  obtain ⟨T, -, -, c1⟩ := a.b.aux_sym_1388 g r M M0 hg.aux_sym_7594 σ s1 x.1 hx.1
  obtain ⟨e1, e2⟩ := (S.C B.D).ex M σ M0 aux_sym_9946 s2
  obtain ⟨p, u, m, c2⟩ := e1 x.2 hx.2
  replace c2 := e2 _ _ _ m c2
  have c0 := of_complex_lem_422 𝒟 (p := x) (p' := (T, p)) c1 c2
  refine ⟨⟨_, c0⟩, fun x' h => ?_⟩
  obtain ⟨h1, h2⟩ := aux_lem_17904 (x := 𝒟.θ T) (x' := (S.C B.D).θ M p) (𝒟.aux_sym_82 h.2.1.1) (aux_sym_10261.model.ne _ h.2.1.2)
    (aux_lem_29024 (aux_lem_7253 c0.2.2) h.2.2)
  obtain ⟨γ, g1, w, g2, e⟩ := (𝒟.sep T c1.2.1 _ h.2.1.1).1 h1
  obtain ⟨δ, aux_sym_8244, e'⟩ := (aux_sym_10261.sep p c2.2.1 _ h.2.1.2).1 h2
  have aux_sym_1545 : ∀ T ∈ aux_sym_2832.aux_sym_10858 g r, aux_sym_9078.aux_sym_9136 M (aux_sym_2832.aux_sym_358 T) = fun k => aux_sym_2832.co M T (none, k) := fun T h => funext fun k =>
    (((a.b.hB1 g r).1 T h).2.2.2 M (none, k)).2.symm
  have aux_sym_8248 : aux_sym_2832.aux_sym_358 w = aux_sym_2832.aux_sym_358 T := by
    rw [(((a.l.fld_1691 g r).2.2 T c1.2.1).2.2.2.2.2 𝔲 𝒟.symm).2.2.2] at g2
    obtain ⟨S, -, rfl⟩ := g2
    ext i j
    simp [aux_sym_2832.aux_sym_358, aux_sym_2832.aux_sym_161]
  obtain ⟨v, m1, aux_sym_10146⟩ := aux_lem_19665 a.G hg aux_sym_9946 s1 (τ := aux_sym_2832.aux_sym_358 x.1) (τ' := aux_sym_2832.aux_sym_358 x'.1) ⟨hx.1.2, h.2.1.1.2, by
    refine aux_lem_29024 (y := aux_sym_9078.aux_sym_9136 M (aux_sym_2832.aux_sym_358 T)) ?_ ?_
    · rw [aux_sym_1545 _ hx.1, aux_sym_1545 _ c1.2.1]; exact aux_lem_13760 _ c1.2.2
    · rw [← aux_sym_8248, aux_sym_1545 _ g2.1, aux_sym_1545 _ h.2.1.1, e]; exact aux_lem_13760 _ ((((a.b.aux_sym_9596 g r M c 𝒯 hg).mem γ).1 g1).2 w g2.1)⟩
  obtain ⟨aux_sym_9788, t1, t2⟩ := y.aux_sym_6922 g _ _ _ B.aux_sym_10830
  obtain ⟨u1, aux_sym_1112, -⟩ := t2 σ _ _ v m1 aux_sym_10146
  obtain ⟨z', aux_sym_8753, aux_sym_3185, -⟩ := ((S.C B.E).ex 3 σ three_pos dvd_rfl (f σ s).2).1 (B.aux_decl_311 x) (aux_lem_4089 hx)
  have aux_sym_8362 := ((y.m0 _ (auxDef_13783 (S.C B.D)) σ _ _ u m).2.2.1 δ (aux_sym_10111 aux_sym_9946 aux_sym_8244)).1
  rw [← e'] at aux_sym_8362
  exact aux_decl_100 y B.aux_sym_10405 (P := auxDef_13783 (S.C B.E)) (y.aux_sym_6886 g _ _ _ B.aux_sym_10830 aux_sym_9788 t1 _ _) (y.pc _ _ _ (S.C B.D)) aux_sym_1112 aux_sym_8362 aux_sym_3185
end AuxNs1671.AuxNs6376
end
