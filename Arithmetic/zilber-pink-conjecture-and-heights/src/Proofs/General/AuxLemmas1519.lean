import Proofs.MvPolynomial.MvpolyPolyMatrix162
import Proofs.Matrix.MatrixSubmoduleSubgroupSubset

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.B.AuxNs6209
open aux_sym_6671 aux_sym_6671.AuxStruct23

theorem aux_sym_1793 (n1 : aux_sym_9078.F.aux_sym_10678) (aux_sym_6544 : aux_sym_9078.F.AuxNs197) (aux_sym_7971 : aux_sym_9078.F.subgroupComplexDef_8) (aux_sym_6806 : aux_sym_9078.F.aux_sym_8323) (p2 : aux_sym_9078.F.aux_sym_3199) (lv : F.aux_sym_3085) (aux_sym_10256 : F.aux_sym_3740) (aux_sym_6849 : F.aux_sym_11004)
    (al : aux_sym_6671.auxDef_9491) (aux_sym_10622 : auxDef_4396) (aux_sym_9982 : AuxStruct23.auxDef_13616) (ho : complexContinuousNormDef_2) (aux_sym_6886 : auxDef_11677) (aux_sym_4243 : auxDef_12162) (sp : auxDef_12418) (aux_sym_10261 : aux_sym_6671.auxDef_369) : aux_sym_7322 := fun D Γ ar => by
  have s := (aux_sym_212 n1 aux_sym_6544 aux_sym_7971 aux_sym_6806 p2 lv aux_sym_10256 aux_sym_6849 al aux_sym_10622 aux_sym_9982 ho aux_sym_6886 aux_sym_4243 sp).1 aux_sym_10261 D.n D.L D.y₀ Γ D.mem ar
  obtain ⟨_, θ, _, B⟩ := aux_sym_10261 D 3 three_pos dvd_rfl
  obtain ⟨Λ, k⟩ := aux_sym_6199 n1 aux_sym_6806 p2 lv aux_sym_10622 aux_sym_9982 ho aux_sym_6886 aux_sym_4243 sp B ar
  have c : ∀ W, aux_sym_9078.F.aux_sym_223 D.X (aux_sym_3597 D Γ) W ↔ aux_sym_9078.F.aux_sym_223 D.X (aux_sym_3597 D Λ) W ∧ ∀ γ ∈ Γ, ∀ x ∈ W, aux_sym_47 γ x ∈ W := fun W => by
    rw [k.c'.cl, aux_sym_4919, of_subgroup_lem_10]
  refine ⟨⟨(c _).2 ⟨k.n.empty, nofun⟩, fun Y Z y z => (c _).2 ⟨k.n.union Y Z ((c Y).1 y).1 ((c Z).1 z).1, fun γ g x u =>
    u.imp (((c Y).1 y).2 γ g x) (((c Z).1 z).2 γ g x)⟩, fun 𝒞 n h => k.n.wf 𝒞 n fun Y u => ((c Y).1 (h Y u)).1, ?_⟩, s⟩
  have b := s.2.2.1.bddAbove
  unfold aux_sym_6671.aux_decl_20 aux_sym_6671.auxDef_14139 at b
  rw [k.e] at b
  exact b

end aux_sym_4729.B.AuxNs6209
