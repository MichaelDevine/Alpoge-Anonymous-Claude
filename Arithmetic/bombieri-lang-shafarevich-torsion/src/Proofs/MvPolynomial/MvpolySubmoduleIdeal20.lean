import Proofs.IntermediateField.IntermediateFieldMvpolyPoly5
set_option autoImplicit false

namespace aux_sym_7646.W
open MvPolynomial aux_sym_4033.aux_sym_7037

theorem aux_lem_26619 : AuxStruct3 → computableDef_20 → AuxNs263 → submoduleRingHomDef_4 → AuxNs200 → AuxNs321 → idealDef_22 := by
  rintro o - aux_sym_8186 ⟨c, cc, hc⟩ cut ge
  refine ⟨c, cc, fun σ N n d a b K _ _ I l m => ?_⟩
  have aux_sym_6630 : d ≤ c σ := ((Nat.le_add_left d N).trans l).trans (hc σ).1
  refine ⟨((aux_sym_8186 N n K I).1 d a b m).2.2 _ aux_sym_6630, fun O aux_sym_3308 ⟨g, aux_sym_10448⟩ => ⟨g, ?_⟩⟩
  have m' : AuxNs6188 n d a b (move g I) := (o.fld_939 N n a b K I g).2 d m
  obtain ⟨J, aux_sym_5952⟩ : ∃ J, J = (move g I).comap (map O.subtype) := ⟨_, rfl⟩
  have fg : (Submodule.restrictScalars O J ⊓ homogeneousSubmodule (Fin N) O (c σ)).FG :=
    Submodule.FG.of_le (homogeneousSubmodule_fg _ _ _) inf_le_right
  obtain ⟨q, G, hG⟩ := Submodule.fg_iff_exists_fin_generating_family.1 fg
  have e : ∀ f, f ∈ Submodule.span O (Set.range G) ↔ f ∈ J ∧ f.IsHomogeneous (c σ) := fun f => by rw [hG]; rfl
  have g1 := fun j => (e (G j)).1 (Submodule.subset_span ⟨j, rfl⟩)
  have u : Ideal.span {f | f ∈ J ∧ f.IsHomogeneous (c σ)} = gen G := le_antisymm
    (Ideal.span_le.2 fun f v => Submodule.span_subset_span O _ _ ((e f).2 v)) (Ideal.span_mono (Set.range_subset_iff.2 g1))
  subst aux_sym_5952
  obtain ⟨rk, on⟩ := (hc σ).2 N n d a b K O _ l m' aux_sym_10448 q G aux_sym_3308 e
  obtain ⟨sc, st⟩ := cut N n d a b K O _ aux_sym_3308 m' aux_sym_10448 q G (fun j => (g1 j).1) rk on
  refine ⟨fun f => ?_, aux_sym_10448.integral, ge N n (c σ) a b K O _ aux_sym_3308 (((aux_sym_8186 N n K _).1 d a b m').2.2 _ aux_sym_6630) aux_sym_10448 q G (fun j => (g1 j).2)
    (((aux_sym_8186 N n O _).2 aux_sym_10448).2.2 inferInstance) sc st⟩
  rw [u]
  exact (SetLike.ext_iff.1 st f).symm

end aux_sym_7646.W
