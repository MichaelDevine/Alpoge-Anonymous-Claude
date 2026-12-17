import Proofs.Derivation.DerivationMvpolyComplexEq2
set_option autoImplicit false

namespace aux_sym_4033.aux_sym_8701
open MvPolynomial
variable {ι S : Type} [Fintype ι] [NormedAddCommGroup S] [InnerProductSpace ℂ S] {X X' Y Y' : Module.End ℂ S}
theorem aux_sym_5953.aux_sym_39 {e e' a a' : ι → Module.End ℂ S} (he : ∀ i, AuxStruct17 (e i) (e' i)) (ha : ∀ i, AuxStruct17 (a i) (a' i)) (c : ∀ i, Commute (e' i) (a' i)) :
    AuxStruct17 (∑ i, e i * a i) (∑ i, e' i * a' i) := fun u v => by
  rw [LinearMap.sum_apply, LinearMap.sum_apply, sum_inner, inner_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [(c i).eq, Module.End.mul_apply, Module.End.mul_apply, he i, ha i]
theorem aux_sym_5953.add (h : AuxStruct17 X X') (h' : AuxStruct17 Y Y') : AuxStruct17 (X + Y) (X' + Y') := fun u v => by
  rw [LinearMap.add_apply, LinearMap.add_apply, inner_add_left, inner_add_right, h u v, h' u v]
theorem aux_sym_5953.aux_sym_60 (h : AuxStruct17 X X') (h' : AuxStruct17 Y Y') : AuxStruct17 (X - Y) (X' - Y') := fun u v => by
  rw [LinearMap.sub_apply, LinearMap.sub_apply, inner_sub_left, inner_sub_right, h u v, h' u v]

theorem aux_lem_4134 : AuxNs263 → mvpolySumDef_2 → auxDef_5731 := by
  intro l _ n S _ _ M F
  have l := l n S M
  obtain ⟨⟨a1, a2⟩, ⟨aux_sym_8407, aux_sym_6691, aux_sym_5404, aux_sym_9087⟩, c1, c2, aux_sym_10146, aux_sym_10046⟩ := AuxNs452.all (AuxNs452.aux_sym_1168 l F) (D := M.D F) (D' := M.D' F) (P := M.P F) (P' := M.P' F) rfl rfl rfl rfl rfl
  exact ⟨aux_sym_5953.aux_sym_60 (aux_sym_5953.aux_sym_39 (fun i => M.aux_sym_1814.adj (.inl i)) (fun i => M.aux_sym_9170 (pderiv i F)) fun i => (l.em _ _).2.2.2)
      (aux_sym_5953.aux_sym_39 (fun i => M.aux_sym_1814.adj (.inr i)) (fun i => (l.fld_1593 i).symm) fun i => (l.aux_sym_2 _ _).2.2.1), aux_sym_8407,
    aux_sym_5953.add (aux_sym_5953.aux_sym_39 (fun i => M.aux_sym_1814.adj (.inl i)) l.fld_1593 fun i => (l.aux_sym_2 _ _).2.2.2)
      (aux_sym_5953.aux_sym_39 (fun i => M.aux_sym_1814.adj (.inr i)) (fun i => (M.aux_sym_9170 (pderiv i F)).symm) fun i => (l.em _ _).2.2.1), aux_sym_6691, aux_sym_5404, aux_sym_9087, c1, c2, (add_comm _ _).trans aux_sym_10146, aux_sym_10046, a2.trans a1.symm⟩
end aux_sym_4033.aux_sym_8701
