import Mathlib
set_option autoImplicit false

noncomputable section
namespace ProjectiveVarieties.MatrixLinearNs2338
open MvPolynomial
variable {σ K L : Type} [Field K] [Field L] [Algebra K L] (p : L →ₗ[K] K)
def idealSumDef (g : MvPolynomial σ L) : MvPolynomial σ K := ∑ α ∈ g.support, monomial α (p (g.coeff α))
theorem co (g : MvPolynomial σ L) (α : σ →₀ ℕ) : (idealSumDef p g).coeff α = p (g.coeff α) := by
  classical
  simp only [idealSumDef, coeff_sum, coeff_monomial, Finset.sum_ite_eq', mem_support_iff]
  split_ifs with h
  · rfl
  · rw [not_not.1 h, map_zero]
theorem core_arithmetic_le_lem_90 (M : MvPolynomial σ K) (g : MvPolynomial σ L) : idealSumDef p (map (algebraMap K L) M * g) = M * idealSumDef p g := by
  classical
  ext α
  simp only [co, coeff_mul, map_sum, coeff_map, ← Algebra.smul_def, map_smul, smul_eq_mul]
theorem mvpoly_poly_ideal_mem_lem_34 {ι : Type} (s : Finset ι) (g : ι → MvPolynomial σ L) : idealSumDef p (∑ i ∈ s, g i) = ∑ i ∈ s, idealSumDef p (g i) := by
  ext α
  simp only [co, coeff_sum, map_sum]
variable {I : Ideal (MvPolynomial σ K)} {g : MvPolynomial σ L}
theorem convex_measure_mem_lem_12 (h : g ∈ I.map (map (algebraMap K L))) : idealSumDef p g ∈ I := by
  obtain ⟨n, c, x, rfl⟩ := Submodule.mem_span_set'.1 h
  rw [mvpoly_poly_ideal_mem_lem_34]
  refine I.sum_mem fun i _ => ?_
  obtain ⟨f, m, e⟩ := (x i).2
  rw [smul_eq_mul, mul_comm, ← e, core_arithmetic_le_lem_90]
  exact I.mul_mem_right _ m
theorem abs_le_of_sum_lem (h : ∀ p : L →ₗ[K] K, idealSumDef p g ∈ I) : g ∈ I.map (map (algebraMap K L)) := by
  classical
  let b := Module.Basis.ofVectorSpace K L
  have e : g = ∑ i ∈ g.support.biUnion fun α => (b.repr (g.coeff α)).support, C (b i) * map (algebraMap K L) (idealSumDef (b.coord i) g) := by
    ext α
    simp only [coeff_sum, coeff_C_mul, coeff_map, co, mul_comm (b _), ← Algebra.smul_def, Module.Basis.coord_apply]
    refine (b.linearCombination_repr _).symm.trans ((Finsupp.linearCombination_apply K _).trans
      (Finsupp.sum_of_support_subset (b.repr (g.coeff α)) ?_ (fun i a => a • b i) fun _ _ => zero_smul _ _))
    refine fun i m => Finset.mem_biUnion.2 ⟨α, mem_support_iff.2 fun z => ?_, m⟩
    simp [z] at m
  rw [e]
  exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ (h _))
theorem ideal_prime_eq_zero_lem {f : MvPolynomial σ K} (h : map (algebraMap K L) f ∈ I.map (map (algebraMap K L))) : f ∈ I := by
  obtain ⟨p, e⟩ := Module.Projective.exists_dual_eq_one K (one_ne_zero' L)
  refine Set.mem_of_eq_of_mem (MvPolynomial.ext _ _ fun α => ?_) (convex_measure_mem_lem_12 p h)
  rw [co, coeff_map, Algebra.algebraMap_eq_smul_one, map_smul, e, smul_eq_mul, mul_one]
theorem tensorPower (l : σ) (e : ℕ) : map (algebraMap K L) (X l ^ e) = X l ^ e := by rw [map_pow, map_X]
end ProjectiveVarieties.MatrixLinearNs2338
