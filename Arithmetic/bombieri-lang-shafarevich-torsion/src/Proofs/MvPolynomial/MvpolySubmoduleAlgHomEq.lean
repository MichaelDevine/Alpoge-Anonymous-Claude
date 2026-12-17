module
public import Proofs.WittVector.WittMvpolyMatrix6

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs105.aux_sym_5681.AuxNs5276
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167.aux_sym_10678.AuxNs243

private theorem finsupp_eq_of_prime_lem_6 (p : ℕ) [Fact p.Prime] {κ : Type} {n : ℕ} (hn : 0 < n) (v : aux_sym_384 fun _ : κ => n)
    (aux_sym_6589 : v.1.2 = 0) : aux_sym_377 p (1 : κ → ℝ) (Finsupp.single v (p ^ (n - 1))) = 1 := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  rw [aux_sym_377, Finsupp.weight_single]
  simp only [aux_sym_3308, aux_sym_6589, Pi.one_apply, one_mul, zero_add, pow_one, nsmul_eq_mul]
  rw [show (p : ℝ) ^ n = p ^ (n - 1) * p by rw [← pow_succ, Nat.sub_add_cancel hn]]
  push_cast
  field_simp

theorem aux_lem_5532 : primeCoeffDef_9 := by
  intro p _ K _ _ n k ι κ r q hn hk
  classical
  let v : aux_sym_384 fun _ : κ => n := ⟨(q, 0), hn⟩
  have aux_sym_8921 := finsupp_eq_of_prime_lem_6 p hn v rfl
  refine Submodule.mem_map.2 ⟨X v ^ p ^ (n - 1), ?_, ?_⟩
  · rw [X_pow_eq_monomial]
    refine ⟨?_, ?_⟩
    · rw [submoduleDef_52, SetLike.mem_coe, mem_restrictSupport_iff]
      simp [support_monomial, aux_sym_8921]
    · rw [submoduleDef_45, SetLike.mem_coe, mem_restrictSupport_iff]
      simp only [support_monomial, one_ne_zero, ite_false, Finset.coe_singleton, Set.singleton_subset_iff,
        Set.mem_ofPred_eq, aux_sym_8921]
      exact_mod_cast hk
  · rw [AlgHom.toLinearMap_apply, map_pow, ev, aeval_X]

end aux_sym_5167.AuxNs105.aux_sym_5681.AuxNs5276
