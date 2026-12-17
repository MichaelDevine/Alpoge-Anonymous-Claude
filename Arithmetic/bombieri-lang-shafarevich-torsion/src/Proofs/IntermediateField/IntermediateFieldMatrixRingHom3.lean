import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyDefs2
import Proofs.IntermediateField.IntermediateFieldIdealLocalRingMem

set_option autoImplicit false
namespace aux_sym_9017.aux_sym_7871
open IntermediateField AuxNs5267.aux_sym_2504.J

theorem aux_sym_60 (aux_sym_7649 : aux_sym_9017.auxDef_12162) (s0 : aux_sym_9017.auxDef_9379) (aux_sym_7269 : aux_sym_9017.auxDef_10264) : aux_sym_9017.auxDef_6731 := by
  classical
  intro k F L _ _ _ _ _ _ _ _ K _ _ j hG fg halg
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  obtain ⟨aux_sym_4889, n, z, D, m, g, tb, du, m0, aux_sym_6713, aux_sym_6612, r1⟩ := hG
  have hz : AuxStruct153 z D := ⟨aux_sym_4889, tb, fun a b => (congrFun (congrFun du a) b).trans Matrix.one_apply⟩
  have al := aux_lem_1026 j z tb.isAlgebraic_field halg
  obtain ⟨τ, _, y, hy⟩ := aux_exists_lem_105 _ al
  obtain ⟨D', hD, -⟩ := (aux_sym_7649 F L fg τ y hy).1
  obtain ⟨φ, aux_sym_5027, hφ⟩ := s0 k F L K j (Fin n) τ z D y D' hz hD halg
  refine (aux_sym_7269 F L fg τ y D' hD (Fin n) (j ∘ z)).2 al m m0 (φ ^ m * j g)
    (mul_ne_zero (pow_ne_zero _ aux_sym_5027) ((map_ne_zero j).2 aux_sym_6713)) fun O hO => ?_
  have key : ∀ g', GT.AuxNs315 D m g' → ∃ v : τ → L, (∀ i, v i ∈ O) ∧
      O.valuation (φ ^ m * j g') ≤ O.valuation (aux_sym_7980 D' v) ^ m := by
    intro g' r
    have ex : ∃ (a : K) (u : Fin n → K), j a ∈ O ∧ (∀ i, j (u i) ∈ O) ∧ g' = a * aux_sym_7980 D u ^ m := by
      rcases aux_sym_3341 O hO.1 (j : K →+* L) with h | h
      · refine ⟨g', z, h _, fun i => h _, ?_⟩
        unfold aux_sym_7980
        rw [du, Matrix.det_one, one_pow, mul_one]
      · obtain ⟨a, u, e⟩ := r _ h fun c => by
          show j (algebraMap k K c) ∈ O
          rw [j.commutes, IsScalarTower.algebraMap_apply k F L]
          exact hO.2 _
        exact ⟨a, fun i => u i, a.2, fun i => (u i).2, e⟩
    obtain ⟨a, u, ha, hu, rfl⟩ := ex
    obtain ⟨v, aux_sym_6589, h⟩ := hφ O hO u hu
    rw [one_mul, pow_one] at h
    refine ⟨v, aux_sym_6589, ?_⟩
    rw [map_mul j, map_pow j, mul_left_comm, ← mul_pow, map_mul, map_pow]
    exact (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 ha)).trans (pow_le_pow_left' h m)
  show aux_sym_6738 D' O m _ (max 1 (aux_sym_10583.aux_sym_9734 O (j ∘ z)))⁻¹
  rcases le_or_gt (aux_sym_10583.aux_sym_9734 O (j ∘ z)) 1 with c | c
  · obtain ⟨v, aux_sym_6589, h⟩ := key g aux_sym_6612
    exact ⟨v, aux_sym_6589, by rwa [max_eq_left c, inv_one, one_mul]⟩
  · obtain ⟨i₀, -, -⟩ := Finset.lt_sup_iff.1 c
    obtain ⟨i, -, e⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨i₀, Finset.mem_univ i₀⟩ fun i => O.valuation ((j ∘ z) i)
    have e' : aux_sym_10583.aux_sym_9734 O (j ∘ z) = O.valuation (j (z i)) := e
    obtain ⟨v, aux_sym_6589, h⟩ := key _ (r1 i)
    refine ⟨v, aux_sym_6589, ?_⟩
    rw [max_eq_right c.le, le_inv_mul_iff₀ (one_pos.trans c), e', mul_comm, ← map_mul, mul_assoc, ← map_mul]
    exact h

end aux_sym_9017.aux_sym_7871
