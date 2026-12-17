import Proofs.Galois.GaloisIntermediateFieldSubmodule2

noncomputable section

namespace aux_sym_5167.aux_sym_6953.aux_sym_8254

open Function

namespace AuxNs3560

variable {K : Type} [Field K]

theorem aux_sym_10156 (V : ValuationSubring K) (R : Subring K) (hR : R ≤ V.toSubring)
    {y : K} (hy : IsIntegral R y) : y ∈ V := by
  have : IsIntegrallyClosedIn V.toSubring K := inferInstanceAs (IsIntegrallyClosedIn V K)
  have h : IsIntegral V.toSubring y := by
    simpa using IsIntegral.map_of_comp_eq (Subring.inclusion hR) (RingHom.id K) (by ext; rfl) hy
  obtain ⟨z, hz⟩ := IsIntegrallyClosedIn.isIntegral_iff.mp h
  rw [← hz]
  exact z.2

theorem of_alg_hom_subring_lem_2 (k : Type) [Field k] [Algebra k K] {y : K}
    (hy : IsIntegral (Subring.closure (Set.range (algebraMap k K))) y) : IsAlgebraic k y := by
  obtain ⟨p, hp, he⟩ := hy
  have hsub : Subring.closure (Set.range (algebraMap k K)) ≤ (algebraMap k K).range :=
    Subring.closure_le.mpr fun x hx => hx
  have hl : p.map (Subring.closure (Set.range (algebraMap k K))).subtype ∈
      Polynomial.lifts (algebraMap k K) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    rw [Polynomial.coeff_map]
    exact hsub (p.coeff n).2
  obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_degree_eq_and_monic hl (hp.map _)
  refine (IsIntegral.isAlgebraic ⟨q, hqm, ?_⟩)
  rw [← Polynomial.eval_map, hq, Polynomial.eval_map]
  exact he

theorem aux_mem_lem_2403 (k : Type) [Field k] (V : ValuationSubring (AuxNs101 k))
    (hk : Set.range (algebraMap k (AuxNs101 k)) ⊆ V.toSubring) {u y : AuxNs101 k} (hu : u ∈ V)
    (hy : y ∈ aux_decl_438 u) : y ∈ V := by
  have hR : (Algebra.adjoin k {u}).toSubring ≤ V.toSubring := by
    rw [Algebra.adjoin_eq_ring_closure, Subring.closure_le]
    rintro x (hx | hx)
    · exact hk hx
    · rw [Set.mem_singleton_iff.mp hx]
      exact hu
  have hy' : IsIntegral (Algebra.adjoin k {u}) y := hy
  exact aux_sym_10156 V _ hR
    (IsIntegral.map_of_comp_eq (RingHom.id _) (RingHom.id _) (by ext; rfl) hy')

end AuxNs3560

theorem AuxNs3560 : AuxNs340 := by
  intro k _ y h1 h2
  apply AuxNs3560.of_alg_hom_subring_lem_2 k
  have hmem : y ∈ (⨅ V : {V : ValuationSubring (AuxNs101 k) //
      Set.range (algebraMap k (AuxNs101 k)) ⊆ V.toSubring}, V.1.toSubring) := by
    rw [Subring.mem_iInf]
    intro V
    rcases V.1.mem_or_inv_mem (aux_sym_353 k) with h | h
    · exact AuxNs3560.aux_mem_lem_2403 k V.1 V.2 h h1
    · exact AuxNs3560.aux_mem_lem_2403 k V.1 V.2 h h2
  rw [iInf_valuationSubring_superset] at hmem
  exact hmem

end aux_sym_5167.aux_sym_6953.aux_sym_8254
