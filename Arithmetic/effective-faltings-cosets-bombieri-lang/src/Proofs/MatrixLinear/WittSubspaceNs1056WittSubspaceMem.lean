module
public import Proofs.WittSubspace.WittSubspaceNs1056Prime202

@[expose] public section

noncomputable section
namespace Arithmetic2.WittSubspaceNs82.WittSubspaceNs1056
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

namespace MatrixLinearNs1596

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ} {ω : ι → ℝ}

theorem witt_subspace_mem_lem_182 {γ γ' : ℝ} (h : γ ≤ γ') {Q : CoreArithmeticNs16 K dep} (hQ : Q ∈ IsSubmoduleAbsLePred p dep K ω γ) :
    Q ∈ IsSubmoduleAbsLePred p dep K ω γ' :=
  supp_iff_lem_50.2 fun a ha => (supp_iff_lem_50.1 hQ a ha).trans h

theorem sum_prod_mem_lem_72 {σ : Type} (s : Finset σ) (f : σ → CoreArithmeticNs16 K dep) (a : σ → ℕ) (c : σ → ℝ)
    (hf : ∀ v ∈ s, f v ∈ IsSubmoduleAbsLePred p dep K ω (c v)) :
    ∏ v ∈ s, f v ^ a v ∈ IsSubmoduleAbsLePred p dep K ω (∑ v ∈ s, (a v : ℝ) * c v) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using abs_mem_lem_232 (p := p) (ω := ω) (γ := 0) (Q := (0 : CoreArithmeticNs16 K dep)) (zero_mem _) 0
  | insert v s core_arithmetic_eq_lem_15176 ih =>
    rw [Finset.prod_insert core_arithmetic_eq_lem_15176, Finset.sum_insert core_arithmetic_eq_lem_15176]
    exact witt_subspace_mem_lem_190 (abs_mem_lem_232 (hf v (Finset.mem_insert_self v s)) _)
      (ih fun w hw => hf w (Finset.mem_insert_of_mem hw))

theorem matrix_linear_ne_zero_lem_278 {n m : ℕ} (v : ConvexMeasureNs106 (primeDef_54 n (m + 1))) : val_iff_lem_160 p v = (p : ℝ) ^ v.1.2 / (p : ℝ) ^ m := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [val_iff_lem_160]
  simp only [primeDef_54]
  rw [pow_succ, pow_succ, mul_div_mul_right _ _ hp]

theorem supp_sum_mem_lem_16 {n m : ℕ} (a : CombinatoricsGraphNs4 (primeDef_54 n (m + 1))) :
    deg_ne_lem p 1 a = ∑ v ∈ a.support, (a v : ℝ) * ((p : ℝ) ^ v.1.2 / (p : ℝ) ^ m) := by
  simp only [deg_ne_lem, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul, Pi.one_apply, one_mul, matrix_linear_ne_zero_lem_278]

end MatrixLinearNs1596

open MatrixLinearNs1596 in
theorem submodule_supp_coeff_mem_lem : MatrixLinearNs1596 := by
  intro p _ K _ ι dep m ω n x Λ D' Q hΛ _ hx hQ
  classical
  rw [Q.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [ev, aeval_monomial, ← Algebra.smul_def, Finsupp.prod]
  refine Submodule.smul_mem _ _ (witt_subspace_mem_lem_182 ?_ (sum_prod_mem_lem_72 a.support
    (fun v => (x v.1.1).coeff v.1.2) a (fun v => Λ * (p : ℝ) ^ v.1.2 / (p : ℝ) ^ m)
    fun v _ => hx v.1.1 v.1.2 (Nat.lt_succ_iff.1 v.2)))
  calc ∑ v ∈ a.support, (a v : ℝ) * (Λ * (p : ℝ) ^ v.1.2 / (p : ℝ) ^ m) = Λ * deg_ne_lem p 1 a := by
        rw [supp_sum_mem_lem_16, Finset.mul_sum]
        exact Finset.sum_congr rfl fun v _ => by ring
    _ ≤ Λ * D' := mul_le_mul_of_nonneg_left (supp_iff_lem_50.1 hQ a ha) hΛ

end Arithmetic2.WittSubspaceNs82.WittSubspaceNs1056
