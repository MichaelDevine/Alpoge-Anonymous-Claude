import Proofs.General.AuxDefs10
import Proofs.MvPolynomial.MvpolySubmoduleLinearMapEq11
import Proofs.Derivation.DerivationMvpolyMatrixIff

set_option autoImplicit false
open MvPolynomial IsLocalRing
namespace aux_sym_7646.D
theorem aux_lem_14777 : AuxStruct216 → submoduleIdealCardDef → auxDef_193 := by
  intro o aux_sym_6786 N n d a b K _ _ O I m s
  have h_step_13270 : aux_decl_279 I = I := by
    have e : I = aux_decl_279 (Ideal.span {g | g ∈ I ∧ g.IsHomogeneous d}) := Ideal.ext m.cut
    exact ((congrArg aux_decl_279 e).trans (o.sat N K _).2.1).trans e.symm
  obtain ⟨P, p, e, -⟩ := m.integral K (RingHom.id K)
  rw [show map (RingHom.id K) = RingHom.id (aux_sym_123 N K) from RingHom.ext map_id, Ideal.map_id] at e
  obtain ⟨P', p', e', l⟩ := s.integral _ (residue O)
  obtain rfl : P' = aux_decl_279 ((I.comap (map O.subtype)).map (map (residue O))) := Ideal.ext e'
  have hc : ∀ h ∈ (I.comap (map O.subtype)).map (map (residue O)), ∀ k, ∃ g ∈ I.comap (map O.subtype), g.IsHomogeneous k ∧ map (residue O) g = homogeneousComponent k h := fun h q k => by
    obtain ⟨g, r, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ (map_surjective _ residue_surjective)).1 q
    refine ⟨_, ?_, homogeneousComponent_isHomogeneous k g, (W.aux_sym_5247.aux_lem_15158 _ k g).symm⟩
    rw [Ideal.mem_comap, ← W.aux_sym_5247.aux_lem_15158]
    exact ((o.aux_sym_8186 N n K I).1 d a b m).2.1 _ r _
  obtain ⟨e₀, h⟩ := AuxNs76.aux_sym_9646 fun h q k => (hc h q k).elim fun g r => r.2.2 ▸ Ideal.mem_map_of_mem _ r.1
  refine ⟨((Ideal.ext e : P = aux_decl_279 I).trans h_step_13270).subst p, p'.comap _, fun i q => X_ne_zero i ((map_X _ i).symm.trans (l _ q ((isHomogeneous_X _ i).map _))), e₀, fun f k q r t => ?_⟩
  obtain ⟨c, f₀, u, v, w⟩ := (aux_sym_6786 N k K O I).2 f r t
  refine ⟨c, f₀, u, fun z => ?_, v⟩
  obtain ⟨g, g1, g2, aux_sym_8244⟩ := hc _ (h k q _ z (u.map _)) k
  exact w g g1 g2 (aux_sym_8244.trans (homogeneousComponent_eq_self (u.map _)))
end aux_sym_7646.D
