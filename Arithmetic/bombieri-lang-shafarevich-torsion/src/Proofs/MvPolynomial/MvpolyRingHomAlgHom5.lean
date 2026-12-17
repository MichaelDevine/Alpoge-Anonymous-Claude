import Proofs.General.AuxDefs4
import Proofs.Derivation.DerivationMatrixRingHom
import Proofs.IntermediateField.IntermediateFieldDerivationPoly4

set_option autoImplicit false

namespace aux_sym_7646
open MvPolynomial aux_sym_4033 aux_sym_9017 aux_sym_9017.AuxNs1946 aux_sym_7646.DerivationMatrixNs3

theorem AuxNs3859 : AuxStruct3 → AuxStruct32 → intermediateFieldMvpolyAevalDef_8 → AuxNs468 := by
  intro _ u hL E R τ κ' _ _ _ _ _ _ _ _ _ _ t y D aux_sym_9634 tb aux_sym_4243 ge gt va q κ w
  have := aux_sym_7755 aux_sym_4014 E
  obtain ⟨m, hm, c, l, r, b, ψ, bi, hb⟩ := u.aux_sym_1028 E R τ κ' t y D aux_sym_9634 tb aux_sym_4243 ge gt
  obtain ⟨s₀, hs⟩ := va r ψ bi
  obtain ⟨B, _, _, j, pj⟩ := u.pow.1 E R aux_sym_4243.fg (Fin s₀ × Fin r)
  let _ : Algebra aux_sym_4014 B := ((algebraMap E B).comp (algebraMap aux_sym_4014 E)).toAlgebra
  have : IsScalarTower aux_sym_4014 E B := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let z : Equiv.Perm (Fin s₀ × Fin r) → B := fun π => aux_sym_1028 ψ (j ∘ π) / aux_sym_1028 ψ j
  obtain ⟨P, n, n0, P0, hP⟩ := hL aux_sym_4014 B _ _ z (algebraMap E B ∘ Sum.elim b w) fun i => hs B j pj _
  obtain ⟨g, aux_sym_6713, hg⟩ := hb (Fin (c * n + κ * (n * m)) × Fin s₀)
  obtain ⟨L, _, _, ι, p'⟩ := u.pow.1 E R aux_sym_4243.fg (Fin (Fintype.card ((Fin (c * n + κ * (n * m)) × Fin s₀) × Fin r)))
  let _ : Algebra aux_sym_4014 L := ((algebraMap E L).comp (algebraMap aux_sym_4014 E)).toAlgebra
  have : IsScalarTower aux_sym_4014 E L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨ε⟩ : Nonempty ((Fin (c * n + κ * (n * m)) × Fin s₀) × Fin r ≃ Fin _) := ⟨Fintype.equivFin _⟩
  have h_step_20337 := of_alg_hom_lem_101 p' ε
  choose α β hα hα' hβ using aux_lem_221 (F := aux_sym_4014) u.pow u.aux_sym_2442 aux_sym_4243.fg ge bi pj h_step_20337
  have aux_sym_3389 : aux_sym_1028 ψ (ι ∘ ε) ≠ 0 := (u.aux_sym_2442 aux_sym_4014 E R aux_sym_4243.fg ge r ψ bi _ L _ h_step_20337).1
  have aux_sym_7014 : z 1 = 1 := div_self (u.aux_sym_2442 aux_sym_4014 E R aux_sym_4243.fg ge r ψ bi _ B _ pj).1
  refine ⟨_, n * m, L, inferInstance, inferInstance, inferInstance, inferInstance, ι, (g • aux_sym_1028 ψ (ι ∘ ε)) ^ n * ∏ ν, α ν (aeval z P),
    Nat.mul_pos n0 hm, p', mul_ne_zero (pow_ne_zero _ (smul_ne_zero aux_sym_6713 aux_sym_3389)) (Finset.prod_ne_zero_iff.2 fun ν _ =>
      (map_ne_zero_iff _ (α ν).toRingHom.injective).2 P0), fun D' aux_sym_9992 i O o => ?_⟩
  have ex : ∀ ν, ∃ π, O.valuation (α ν (z π)) = ht ((α ν : B →+* L) ∘ z) O := fun ν => by
    obtain ⟨x, hx, -, e⟩ := aux_ne_zero_lem_662 ((α ν : B →+* L) ∘ z) O
    rcases hx with rfl | ⟨π, rfl⟩
    · exact ⟨1, by rw [aux_sym_7014, map_one, e]⟩
    · exact ⟨π, e⟩
  choose π hπ using ex
  obtain ⟨v, aux_sym_6589, le⟩ := of_alg_hom_lem_100 ε (of_alg_hom_lem_100 (aux_decl_29 π) (hg L _ (of_alg_hom_lem_101 h_step_20337 (aux_decl_29 π)))) D' aux_sym_9992 O o
  have e1 : g • aux_sym_1028 ψ ((ι ∘ ε) ∘ aux_decl_29 π) = g • aux_sym_1028 ψ (ι ∘ ε) * ∏ ν, α ν (z (π ν)) := by
    rw [aux_sym_10405 α hα π, smul_mul_assoc, mul_div_cancel₀ _ aux_sym_3389]
  rw [e1, map_mul, map_prod] at le
  refine ⟨v, aux_sym_6589, ?_⟩
  rw [map_mul, map_mul, map_pow, map_pow, map_pow, map_prod]
  refine aux_decl_348 (H := ht (algebraMap E L ∘ Sum.elim b w) O) (aux_lt_lem_574 _ _) (aux_lem_31587 ?_) ?_ (fun ν => ?_) le
  · rintro _ ⟨a, rfl⟩
    exact ⟨.inl a, rfl⟩
  · refine Fin.cases ?_ (fun a => aux_le_lem_7029 (algebraMap E L ∘ Sum.elim b w) O (.inr a)) i
    rw [show aux_sym_62 w 0 = 1 from rfl, map_one, map_one]
    exact aux_le_lem_338 _ _
  · have := DerivationMatrixNs3.move (α ν : B →+* L) O (hP _ fun a => by
      show α ν (algebraMap aux_sym_4014 B a) ∈ O
      rw [(α ν).commutes]
      exact o.2 a)
    rw [show (α ν : B →+* L) ∘ algebraMap E B ∘ Sum.elim b w = algebraMap E L ∘ Sum.elim b w from _root_.funext fun a => hα' ν _] at this
    rw [hπ]
    exact this

end aux_sym_7646
