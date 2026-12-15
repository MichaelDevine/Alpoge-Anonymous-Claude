import Proofs.CoreArithmetic.CombinatoricsGraphPairNsCurves

open Set Arithmetic2.MilnorWood.Order Arithmetic2.MilnorWood.CoreArithmeticNs52 Arithmetic2.MilnorWood.LinearRecurrenceNs140

namespace Arithmetic2.MilnorWood.CoreArithmeticNs2162.CombinatoricsGraphPairNs

variable {k d n : ℕ}

private lemma combinatorics_graph_not_lem_68 (hW : IsCombinatoricsGraphMemPred) (hF : CoreArithmeticNs360) (Q : ArtinGaloisNs206 k (d + 2)) (u : CoreArithmeticNs3170 k (d + 2))
    (v : Fin k) : ¬Closed2 (Q.ε u) .univ v := by
  intro core_arithmetic_eq_lem_15176
  have h_step_hyp_10214 : IsCombinatoricsGraphExistsPred4 (Q.ε u) := (Q.edges u).1
  have core_arithmetic_eq_lem_7230 : ∀ w, Closed2 (Q.ε u) .univ w := by
    intro w
    obtain ⟨m, hm⟩ := h_step_hyp_10214.2 v w
    obtain ⟨n, hn, hn1⟩ := core_arithmetic_eq_lem_15176
    refine ⟨n, hn, ?_⟩
    have L := hW d (Fin k) (Q.ε u) v
    have h_step_hyp_33272 : combinatoricsGraphDef_16 (Q.ε u) v (coreArithmeticDef_36 .univ ^ n) = v := by
      rw [← (L.2.2.2.2 (coreArithmeticDef_36 .univ ^ n)).2.1, hn1, L.2.1]
    have e1 := ((L.2.2.2.2 (coreArithmeticDef_36 .univ ^ n)).1 (coreArithmeticDef_36 .univ ^ m)).2
    have e2 := ((L.2.2.2.2 (coreArithmeticDef_36 .univ ^ m)).1 (coreArithmeticDef_36 .univ ^ n)).2
    rw [h_step_hyp_33272, hn1, one_mul] at e1
    rw [hm, ← pow_mul_comm, e1] at e2
    exact (mul_eq_left.mp e2.symm)
  have h := (hF d (Fin k) (Q.ε u) .univ h_step_hyp_10214.1).2 core_arithmetic_eq_lem_7230
  have hc : 0 < cardDef_74 (Q.ε u) (Finset.univ : Finset (Fin (d + 2))) := by
    unfold cardDef_74
    have : Nonempty (Quot fun v w => combinatoricsGraphDef_16 (Q.ε u) v (coreArithmeticDef_36 (Finset.univ : Finset (Fin (d + 2)))) = w) :=
      ⟨Quot.mk _ ⟨0, Q.pos⟩⟩
    exact Nat.card_pos
  have hk := Q.genus
  simp only [Finset.card_univ, Fintype.card_fin] at h
  omega

private lemma abs_mem_lem_420 (hE : IsAbsExistsPred12) (Q : LinearRecurrenceNs108 k d n) (u : ConvexMeasureNs1206 k (d + 2) n) :
    ∃ π : Order.CoreArithmeticNs212 (d + n + 2) →* Order.CoreArithmeticNs212 (d + 2),
      (∀ S, π (coreArithmeticDef_36 S) = coreArithmeticDef_36 {i | Q.j u i ∈ S}) ∧
      ∀ v g, combinatoricsGraphDef_16 (Q.ε u.polynomial_rings_mem_of_has_deriv_deriv_lem) v (π g) = combinatoricsGraphDef_16 (Q.ε' u) v g ∧
        derivDef_8 (Q.ε u.polynomial_rings_mem_of_has_deriv_deriv_lem) v (π g) = π (derivDef_8 (Q.ε' u) v g) := by
  obtain ⟨π, _σ, h_step_hyp_63458, h_step_hyp_7364, polynomial_rings_eq_lem_148, core_arithmetic_eq_lem_15176⟩ := hE d (d + n) (Fin k) (Q.j u) (Q.ε u.polynomial_rings_mem_of_has_deriv_deriv_lem) (Q.ε' u) (Q.extend u)
  exact ⟨π, polynomial_rings_eq_lem_148, fun v g => (core_arithmetic_eq_lem_15176 v).1 g⟩

open Classical in
theorem combinatorics_graph_eq_lem_2456 : IsCoreArithmeticEqPred658 := by
  intro core_arithmetic_eq_lem_7248 core_arithmetic_eq_lem_20266 val_fld_1752 k d n Q
  refine ⟨?_, fun u => ?_⟩
  · have hQ := (val_fld_1752 k (d + 2) n (d + n + 2) Q.pos (by omega)).1
    refine continuous_induced_rng.2 ?_
    have heq : (Subtype.val ∘ Q.all) = (coreArithmeticDef_2378 (d + n + 2)) ∘ Subtype.val := by
      funext u
      exact Q.all_eq u
    rw [heq]
    exact (continuousOn_univ.mp hQ.continuousOn).comp continuous_subtype_val
  obtain ⟨π, polynomial_rings_eq_lem_148, hπ⟩ := abs_mem_lem_420 core_arithmetic_eq_lem_20266.erase Q u
  have h_step_hyp_10214 : IsCombinatoricsGraphExistsPred4 (Q.ε u.polynomial_rings_mem_of_has_deriv_deriv_lem) := (Q.edges u.polynomial_rings_mem_of_has_deriv_deriv_lem).1
  have huniv : π (coreArithmeticDef_36 .univ) = coreArithmeticDef_36 .univ := by
    rw [polynomial_rings_eq_lem_148]
    congr 1
    ext i
    simp
  have coeff_ne_zero_of_val_lem : ∀ v, ¬Closed2 (Q.ε u.polynomial_rings_mem_of_has_deriv_deriv_lem) .univ v :=
    combinatorics_graph_not_lem_68 core_arithmetic_eq_lem_7248.core_arithmetic_eq_lem_6780.sum_eq_lem_1714 core_arithmetic_eq_lem_7248.core_arithmetic_eq_lem_6780.val_fld_3850 Q.toArtinGaloisNs206 u.polynomial_rings_mem_of_has_deriv_deriv_lem
  refine ⟨fun v w => ?_, fun v => ⟨coeff_ne_zero_of_val_lem v, ?_⟩, fun a b h v hadm => ?_⟩
  · obtain ⟨m, hm⟩ := h_step_hyp_10214.2 v w
    exact ⟨m, by rw [← (hπ v _).1, map_pow, huniv, hm]⟩
  · rintro ⟨m, hm0, hm⟩
    exact coeff_ne_zero_of_val_lem v ⟨m, hm0, by rw [← huniv, ← map_pow, (hπ v _).2, hm, map_one]⟩
  · have hM := (Q.edges u.polynomial_rings_mem_of_has_deriv_deriv_lem).2.2 a b h v hadm
    refine hM.trans ?_
    rw [← (hπ v _).1, polynomial_rings_eq_lem_148]
    congr 2
    ext i
    simp [ArtinGaloisNs14.at, Q.branch u i]

end Arithmetic2.MilnorWood.CoreArithmeticNs2162.CombinatoricsGraphPairNs
