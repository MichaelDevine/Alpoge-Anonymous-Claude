import Proofs.MvPolynomial.MvpolyRingHomAlgHomDefs2
import Proofs.IntermediateField.IntermediateFieldMvpolyRingHom12
import Proofs.MvPolynomial.MvpolyPolyFinrank11
import Proofs.Galois.GaloisIntermediateFieldFilterMem
import Proofs.Scheme.SchemeNumberFieldRingHom2

namespace AuxNs2092.K

open MvPolynomial AuxNs1944
variable {J : Type} [Fintype J] {ι : J → Type} [∀ j, Fintype (ι j)]

theorem mvpoly_ideal_eq_zero_lem_5 {σ : Type} (k : AuxStruct297) (f : MvPolynomial σ aux_sym_4014) :
    ∃ T : Finset (MvPolynomial σ aux_sym_4014), (∀ m ∈ T, ∀ d, m.coeff d ∈ k) ∧
      f ∈ Ideal.span (T : Set (MvPolynomial σ aux_sym_4014)) ∧
      ∀ x : σ → aux_sym_4014, (∀ g : AuxNs181 k, eval (fun i => g.1 (x i)) f = 0) → ∀ m ∈ T, eval x m = 0 := by
  classical
  obtain ⟨b, h1, -, h2, h3⟩ := exists_linearIndepOn_id_extension
    (linearIndepOn_empty (FixedPoints.subfield (AuxNs181 k) aux_sym_4014) id) (Set.empty_subset (f.coeffs : Set aux_sym_4014))
  lift b to Finset aux_sym_4014 using f.coeffs.finite_toSet.subset h1
  have h4 : ∀ d, ∃ c : aux_sym_4014 → FixedPoints.subfield (AuxNs181 k) aux_sym_4014, ∑ a ∈ b, c a • a = f.coeff d :=
    fun d => by
      by_cases h : f.coeff d = 0
      · exact ⟨0, by simp [h]⟩
      · obtain ⟨c, -, hc⟩ := Submodule.mem_span_finset.1 (h2 (coeff_mem_coeffs d h))
        exact ⟨c, hc⟩
  choose c hc using h4
  let F : aux_sym_4014 → MvPolynomial σ aux_sym_4014 := fun a => ∑ d ∈ f.support, monomial d (c d a : aux_sym_4014)
  have h5 : f = ∑ a ∈ b, C a * F a := by
    simp only [F, Finset.mul_sum, C_mul_monomial]
    rw [Finset.sum_comm]
    refine f.as_sum.trans (Finset.sum_congr rfl fun d _ => ?_)
    rw [← map_sum, ← hc]
    exact congrArg _ (Finset.sum_congr rfl fun a _ => mul_comm _ _)
  refine ⟨b.image F, ?_, h5 ▸ Ideal.sum_mem _ fun a ha => Ideal.mul_mem_left _ _
    (Ideal.subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem F ha))), fun x hx => ?_⟩
  · simp only [Finset.forall_mem_image, F, coeff_sum, coeff_monomial]
    refine fun a _ d => sum_mem fun d' _ => ?_
    split_ifs
    · exact AuxNs5389.aux_mem_lem_2754 k (c d' a).2
    · exact zero_mem _
  · rw [Finset.forall_mem_image]
    refine linearIndepOn_finset_iff.1 (FixedPoints.linearIndependent_smul_of_linearIndependent
      (AuxNs181 k) aux_sym_4014 h3) (fun a => eval x (F a)) (funext fun g => ?_)
    have aux_sym_10106 := congrArg g.1 (hx g⁻¹)
    rw [h5, map_zero, map_sum, map_sum] at aux_sym_10106
    rw [Finset.sum_apply]
    refine (Finset.sum_congr rfl fun a _ => ?_).trans aux_sym_10106
    have h7 : ∀ d, g.1 (c d a) = c d a := fun d => (c d a).2 g
    have h_step_21241 : ∀ y, g.1 (g⁻¹.1 y) = y := fun y => g.1.apply_symm_apply y
    simp only [F, map_mul, eval_C, map_sum, eval_monomial, Finsupp.prod, map_prod, map_pow, h7, h_step_21241]
    exact mul_comm _ _

end AuxNs2092.K
