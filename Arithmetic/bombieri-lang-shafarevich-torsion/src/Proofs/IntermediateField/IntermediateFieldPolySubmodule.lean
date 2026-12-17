module
public import Proofs.IntermediateField.IntermediateFieldFinrankSubmodule4

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs416.AuxNs2915
open aux_sym_5167.AuxNs416 aux_sym_5167.AuxNs416.AuxNs4790 aux_sym_5167.V Module

variable {k : Type} [Field k] {V : AuxNs4790 k}

variable (A : V.AuxNs84)

theorem lin_indep_lem_57 {m N : ℕ} (hm : 0 < m) (f : Fin N → V.K) (hf : LinearIndependent k f)
    (hs : ∀ a, A.AuxNs6166 m (f a)) {y : V.K} (hy : Transcendental (intermediateFieldDef_55 A) y) :
    LinearIndependent k fun p : Fin (m + 1) × Fin N => y ^ (p.1 : ℕ) * f p.2 := by
  classical
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact linearIndependent_empty_type
  rw [Fintype.linearIndependent_iff]
  intro c hc
  set s : Fin (m + 1) → V.K := fun j => ∑ a, c (j, a) • f a with h_step_18713
  have h_step_6366 : ∀ j, s j ∈ aux_decl_58 A m := fun j =>
    Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (hs a)
  have hsum : ∑ j : Fin (m + 1), y ^ (j : ℕ) * s j = 0 := by
    rw [← hc, Fintype.sum_prod_type]
    simp only [h_step_18713, Finset.mul_sum, mul_smul_comm]
  have hs0 : ∀ j, s j = 0 := by
    by_contra h
    obtain ⟨aux_sym_3336, hj0⟩ := not_forall.mp h
    have aux_sym_1305 : f ⟨0, hN⟩ ≠ 0 := hf.ne_zero _
    let r : Fin (m + 1) → intermediateFieldDef_55 A := fun j =>
      ⟨s j / f ⟨0, hN⟩, aux_mem_lem_154 A hm (h_step_6366 j) (hs _) aux_sym_1305⟩
    apply hy
    refine ⟨∑ j : Fin (m + 1), Polynomial.C (r j) * Polynomial.X ^ (j : ℕ), ?_, ?_⟩
    · intro hp
      have hc0 := congrArg (fun q => Polynomial.coeff q (aux_sym_3336 : ℕ)) hp
      simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Fin.val_inj,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true, Polynomial.coeff_zero] at hc0
      have hc1 := congrArg (fun x : intermediateFieldDef_55 A => (x : V.K)) hc0
      simp only [r, IntermediateField.coe_zero, div_eq_zero_iff, aux_sym_1305, or_false] at hc1
      exact hj0 hc1
    · simp only [map_sum, map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X,
        IntermediateField.algebraMap_apply, r]
      have aux_sym_2075 : ∑ j : Fin (m + 1), s j / f ⟨0, hN⟩ * y ^ (j : ℕ) =
          (∑ j : Fin (m + 1), y ^ (j : ℕ) * s j) / f ⟨0, hN⟩ := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [aux_sym_2075, hsum, zero_div]
  intro p
  exact Fintype.linearIndependent_iff.mp hf (fun a => c (p.1, a)) (hs0 p.1) p.2

end aux_sym_5167.AuxNs416.AuxNs2915
