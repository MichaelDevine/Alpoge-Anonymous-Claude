import Proofs.Polynomial.PolyLaurentMatrixEq6

noncomputable section

open Set Filter Polynomial
open scoped LaurentSeries

namespace aux_sym_5167.aux_sym_7962.AuxNs5282
open AuxNs3968

theorem AuxNs4775 : auxDef_3374 := by
  intro hL g k R _ C φ hC hk hφ hm
  choose N Q hN using fun j : AuxNs1402 g C.aux_sym_7455 => poly_aeval_eq_of_laurent_lem_2 hL hC hk hφ hm (C.ring.mul_mem hφ (aux_mem_lem_286 C j.1))
  refine ⟨(Matrix.of N).charpoly, Matrix.charpoly_monic _, fun y hy => ?_, fun ρ φ' b M hφ' hb hM => ?_⟩
  · choose q hq using poly_aeval_eq_of_matrix_lem (φ := φ) (v := fun j : AuxNs1402 g C.aux_sym_7455 => C.f j.1)
      (h := fun a : Fin k => C.f (2 * g + a)) (N := Matrix.of N) (Q := Q) fun j => by
        simpa only [laurent_alg_hom_eq_lem_17, Matrix.of_apply] using hN j
    obtain ⟨r, p, rfl⟩ := poly_aeval_eq_of_laurent_lem_2 hL hC hk hφ hm hy
    refine ⟨fun a => ∑ j, Polynomial.C (r j) * q j a + (Matrix.of N).charpoly * p a, ?_⟩
    simp only [← laurent_alg_hom_eq_lem_17, mul_add, Finset.mul_sum, mul_left_comm _ (algebraMap R R⸨X⸩ _), hq, map_add, map_sum,
      map_mul, aeval_C, add_mul, Finset.sum_add_distrib, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
  · have hC' := ((hL g R C hC).2.2.2.2 ℂ ρ).1
    rw [← Matrix.charpoly_map]
    refine ⟨(Matrix.charpoly_natDegree_eq_dim _).trans (card_lem_46 hC), poly_det_ne_of_matrix_lem hL hC' hk
      (hφ' ▸ hm.map ρ) (N := (Matrix.of N).map ρ) (Q := fun j a => (Q j a).map ρ) (fun j => ?_) hb hM⟩
    have e := congrArg (aux_decl_402 ρ) (hN j)
    simp only [map_mul, map_add, map_sum, eq_of_laurent_ring_hom_lem_6, aeval_eq_of_laurent_ring_hom_lem_2] at e
    rw [hφ']
    exact e

end aux_sym_5167.aux_sym_7962.AuxNs5282
