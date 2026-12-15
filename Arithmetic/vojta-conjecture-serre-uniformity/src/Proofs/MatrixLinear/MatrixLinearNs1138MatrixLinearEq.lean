module
public import Proofs.ArtinGalois.MatrixLinearNs1138ArtinGaloisEq

@[expose] public section

noncomputable section
namespace Arithmetic2.CompleteVarieties.MatrixLinearNs1138
open Arithmetic2.CompleteVarieties Arithmetic2.CompleteVarieties.SchemesCurvesPointsNs Arithmetic2.V Module

variable {k : Type} [Field k] {V : SchemesCurvesPointsNs k}

variable (A : V.SchemesCurvesNs8)

theorem matrix_linear_eq_of_lin_indep_lem_36 {m N : ℕ} (hm : 0 < m) (f : Fin N → V.K) (hf : LinearIndependent k f)
    (hs : ∀ a, A.AbelianHeightsNs520 m (f a)) {y : V.K} (hy : Transcendental (IsAbsExistsPred276 A) y) :
    LinearIndependent k fun p : Fin (m + 1) × Fin N => y ^ (p.1 : ℕ) * f p.2 := by
  classical
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact linearIndependent_empty_type
  rw [Fintype.linearIndependent_iff]
  intro c hc
  set s : Fin (m + 1) → V.K := fun j => ∑ a, c (j, a) • f a with h_step_hyp_21154
  have h_step_hyp_7254 : ∀ j, s j ∈ submoduleDef_2 A m := fun j =>
    Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (hs a)
  have hsum : ∑ j : Fin (m + 1), y ^ (j : ℕ) * s j = 0 := by
    rw [← hc, Fintype.sum_prod_type]
    simp only [h_step_hyp_21154, Finset.mul_sum, mul_smul_comm]
  have hs0 : ∀ j, s j = 0 := by
    by_contra h
    obtain ⟨ideal_zmod_eventually_lem, hj0⟩ := not_forall.mp h
    have linear_recurrence_eq_lem_96 : f ⟨0, hN⟩ ≠ 0 := hf.ne_zero _
    let r : Fin (m + 1) → IsAbsExistsPred276 A := fun j =>
      ⟨s j / f ⟨0, hN⟩, artin_galois_mem_lem_94 A hm (h_step_hyp_7254 j) (hs _) linear_recurrence_eq_lem_96⟩
    apply hy
    refine ⟨∑ j : Fin (m + 1), Polynomial.C (r j) * Polynomial.X ^ (j : ℕ), ?_, ?_⟩
    · intro hp
      have hc0 := congrArg (fun q => Polynomial.coeff q (ideal_zmod_eventually_lem : ℕ)) hp
      simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Fin.val_inj,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true, Polynomial.coeff_zero] at hc0
      have hc1 := congrArg (fun x : IsAbsExistsPred276 A => (x : V.K)) hc0
      simp only [r, IntermediateField.coe_zero, div_eq_zero_iff, linear_recurrence_eq_lem_96, or_false] at hc1
      exact hj0 hc1
    · simp only [map_sum, map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X,
        IntermediateField.algebraMap_apply, r]
      have log_height_le_lem_26 : ∑ j : Fin (m + 1), s j / f ⟨0, hN⟩ * y ^ (j : ℕ) =
          (∑ j : Fin (m + 1), y ^ (j : ℕ) * s j) / f ⟨0, hN⟩ := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [log_height_le_lem_26, hsum, zero_div]
  intro p
  exact Fintype.linearIndependent_iff.mp hf (fun a => c (p.1, a)) (hs0 p.1) p.2

end Arithmetic2.CompleteVarieties.MatrixLinearNs1138
