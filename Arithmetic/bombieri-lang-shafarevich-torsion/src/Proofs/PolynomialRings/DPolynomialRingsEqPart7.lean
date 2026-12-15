import Proofs.CoreArithmetic.DCoreArithmeticStruct316
import Proofs.MatrixLinear.CombinatoricsGraphNs6ContEq
import Proofs.MatrixLinear.MatrixLinearNs1368NormIff

set_option autoImplicit false
open MvPolynomial IsLocalRing
namespace ProjectiveVarieties.D
theorem polynomial_rings_eq_lem_3268 : CoreArithmeticStruct316 → IsIdealSubmoduleCardIffPred → IsPrimeExistsPred := by
  intro o mvpoly_poly_ideal_mem_lem_34 N n d a b K _ _ O I m s
  have h_step_hyp_15034 : IsAbsExistsPred10 I = I := by
    have e : I = IsAbsExistsPred10 (Ideal.span {g | g ∈ I ∧ g.IsHomogeneous d}) := Ideal.ext m.cut
    exact ((congrArg IsAbsExistsPred10 e).trans (o.sat N K _).2.1).trans e.symm
  obtain ⟨P, p, e, -⟩ := m.integral K (RingHom.id K)
  rw [show map (RingHom.id K) = RingHom.id (CombinatoricsGraphNs8 N K) from RingHom.ext map_id, Ideal.map_id] at e
  obtain ⟨P', p', e', l⟩ := s.integral _ (residue O)
  obtain rfl : P' = IsAbsExistsPred10 ((I.comap (map O.subtype)).map (map (residue O))) := Ideal.ext e'
  have hc : ∀ h ∈ (I.comap (map O.subtype)).map (map (residue O)), ∀ k, ∃ g ∈ I.comap (map O.subtype), g.IsHomogeneous k ∧ map (residue O) g = homogeneousComponent k h := fun h q k => by
    obtain ⟨g, r, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ (map_surjective _ residue_surjective)).1 q
    refine ⟨_, ?_, homogeneousComponent_isHomogeneous k g, (W.MatrixLinearNs1368.mvpoly_poly_eq_lem_1232 _ k g).symm⟩
    rw [Ideal.mem_comap, ← W.MatrixLinearNs1368.mvpoly_poly_eq_lem_1232]
    exact ((o.witt_subspace_eq_of_mvpoly_poly_lem_350 N n K I).1 d a b m).2.1 _ r _
  obtain ⟨e₀, h⟩ := CombinatoricsGraphNs6.abs_le_lem_2164 fun h q k => (hc h q k).elim fun g r => r.2.2 ▸ Ideal.mem_map_of_mem _ r.1
  refine ⟨((Ideal.ext e : P = IsAbsExistsPred10 I).trans h_step_hyp_15034).subst p, p'.comap _, fun i q => X_ne_zero i ((map_X _ i).symm.trans (l _ q ((isHomogeneous_X _ i).map _))), e₀, fun f k q r t => ?_⟩
  obtain ⟨c, f₀, u, v, w⟩ := (mvpoly_poly_ideal_mem_lem_34 N k K O I).2 f r t
  refine ⟨c, f₀, u, fun z => ?_, v⟩
  obtain ⟨g, g1, g2, coreArithmeticDef_2204⟩ := hc _ (h k q _ z (u.map _)) k
  exact w g g1 g2 (coreArithmeticDef_2204.trans (homogeneousComponent_eq_self (u.map _)))
end ProjectiveVarieties.D
