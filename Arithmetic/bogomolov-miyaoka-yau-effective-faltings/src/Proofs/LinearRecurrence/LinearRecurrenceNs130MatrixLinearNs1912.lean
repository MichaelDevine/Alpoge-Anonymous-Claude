import Proofs.LinearRecurrence.LinearRecurrenceNs130DetCardEq

noncomputable section

open Set Filter Polynomial
open scoped LaurentSeries

namespace Arithmetic2.MilnorWood.LinearRecurrenceNs130
open Genus

theorem MatrixLinearNs1912 : IsArtinGaloisEqPred548 := by
  intro hL g k R _ C φ hC hk hφ hm
  choose N Q hN using fun j : AbelianHeightsNs112 g C.card_le_of_prime_lem_16 => sum_exists_lem_350 hL hC hk hφ hm (C.ring.mul_mem hφ (combinatorics_graph_le_lem_320 C j.1))
  refine ⟨(Matrix.of N).charpoly, Matrix.charpoly_monic _, fun y hy => ?_, fun ρ φ' b M hφ' hb hM => ?_⟩
  · choose q hq using sum_eq_of_matrix_lem_10 (φ := φ) (v := fun j : AbelianHeightsNs112 g C.card_le_of_prime_lem_16 => C.f j.1)
      (h := fun a : Fin k => C.f (2 * g + a)) (N := Matrix.of N) (Q := Q) fun j => by
        simpa only [core_arithmetic_eq_lem_13494, Matrix.of_apply] using hN j
    obtain ⟨r, p, rfl⟩ := sum_exists_lem_350 hL hC hk hφ hm hy
    refine ⟨fun a => ∑ j, Polynomial.C (r j) * q j a + (Matrix.of N).charpoly * p a, ?_⟩
    simp only [← core_arithmetic_eq_lem_13494, mul_add, Finset.mul_sum, mul_left_comm _ (algebraMap R R⸨X⸩ _), hq, map_add, map_sum,
      map_mul, aeval_C, add_mul, Finset.sum_add_distrib, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
  · have hC' := ((hL g R C hC).2.2.2.2 ℂ ρ).1
    rw [← Matrix.charpoly_map]
    refine ⟨(Matrix.charpoly_natDegree_eq_dim _).trans (card_mem_lem_20 hC), linear_recurrence_exists_of_matrix_sum_lem hL hC' hk
      (hφ' ▸ hm.map ρ) (N := (Matrix.of N).map ρ) (Q := fun j a => (Q j a).map ρ) (fun j => ?_) hb hM⟩
    have e := congrArg (IsTensorLiouvilleEqPred8 ρ) (hN j)
    simp only [map_mul, map_add, map_sum, core_arithmetic_eq_lem_6704, mvpoly_poly_eq_lem_1858] at e
    rw [hφ']
    exact e

end Arithmetic2.MilnorWood.LinearRecurrenceNs130
