import Proofs.PolynomialRings.MatrixLinearNs116MatrixLinear2

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace Arithmetic2.MilnorWood.MatrixLinearNs116
open Hyperbolic (Space2 matrixNormSumDef)

namespace ConvexMeasureNs1866

theorem convex_measure_mem_lem_54 (n : ℕ) (O : Set (Space2 (n + 1))) (hO : IsOpen O) (coeff_ne_zero_of_val_lem : O.Nonempty) :
    ∃ᶠ L in polynomial_rings_exists_of_prime_lem n, ∃ s : ℂ, L.1 + s • L.2 ∈ O := by
  induction n with
  | zero =>
    obtain ⟨ξ, hξ⟩ := coeff_ne_zero_of_val_lem
    refine frequently_pure.2 ⟨ξ 0, ?_⟩
    convert hξ using 1
    funext j
    simp [Fin.fin_one_eq_zero j]
  | succ n ih =>
    obtain ⟨ξ, hξ⟩ := coeff_ne_zero_of_val_lem
    have hA : IsOpen {a : Space2 (n + 2) | matrix_linear_prop_lem_2 a (Fin.tail ξ) ∈ O} :=
      hO.preimage (polynomial_rings_eq_of_diff_lem _).continuous
    have hpos : volume {a : Space2 (n + 2) | matrix_linear_prop_lem_2 a (Fin.tail ξ) ∈ O} ≠ 0 :=
      (hA.measure_pos _ ⟨Pi.single 0 (ξ 0), by rwa [mem_ofPred_eq, sum_eq_lem_1644]⟩).ne'
    intro h
    simp only [polynomial_rings_exists_of_prime_lem, eventually_bind, eventually_map] at h
    obtain ⟨a, ha, h⟩ := ((frequently_ae_mem_iff.2 hpos).and_eventually h).exists
    refine ih (matrix_linear_prop_lem_2 a ⁻¹' O) (hO.preimage (diff_eq_lem_8 a).continuous) ⟨_, ha⟩ (h.mono ?_)
    rintro L hL ⟨s, hs⟩
    rw [mem_preimage, sum_eq_lem_1210] at hs
    exact hL ⟨s, hs⟩

theorem abs_eventually_lem_30 (n : ℕ) : (polynomial_rings_exists_of_prime_lem n).NeBot :=
  frequently_true_iff_neBot _ |>.1 ((convex_measure_mem_lem_54 n univ isOpen_univ univ_nonempty).mono fun _ _ => trivial)

theorem abs_eventually_lem_14 (n : ℕ) : ∀ᶠ L in polynomial_rings_exists_of_prime_lem n, L.1 (Fin.last n) = 0 ∧ L.2 (Fin.last n) = 1 := by
  induction n with
  | zero => exact eventually_pure.2 ⟨rfl, rfl⟩
  | succ n ih =>
    simp only [polynomial_rings_exists_of_prime_lem, eventually_bind, eventually_map]
    refine Eventually.of_forall fun a => ih.mono fun L hL => ?_
    simpa only [← Fin.succ_last, Fin.cons_succ] using hL

end ConvexMeasureNs1866

end Arithmetic2.MilnorWood.MatrixLinearNs116
