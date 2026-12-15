module

public import Mathlib.LinearAlgebra.Trace
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Eigenspace.Semisimple
public import Mathlib.LinearAlgebra.Semisimple
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
public import Mathlib.FieldTheory.Separable
public import Mathlib.RingTheory.Finiteness.Cardinality
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

@[expose] public section

namespace ArtinDedekindLSeries.CoreArithmeticNs70

open Complex

theorem matrix_eq_lem_2414 {ι W : Type} [Fintype ι] [DecidableEq ι]
    [AddCommGroup W] [Module ℂ W] (b : Module.Basis ι ℂ W) (f : Module.End ℂ W) (c : ι → ℂ)
    (hf : ∀ i, f (b i) = c i • b i) :
    LinearMap.toMatrix b b f = Matrix.diagonal c := by
  ext i j
  rw [LinearMap.toMatrix_apply, hf, map_smul, Module.Basis.repr_self, Matrix.diagonal_apply]
  by_cases h : i = j
  · subst h
    simp
  · simp [Finsupp.single_apply, Ne.symm h, h]

theorem det_has_sum_eq_of_norm_lem {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (A : Module.End ℂ W) (n : ℕ) (hn : 1 ≤ n) (hA : A ^ n = 1) {z : ℂ} (hz : ‖z‖ < 1) :
    ∃ w : ℂ, HasSum (fun j : ℕ => LinearMap.trace ℂ W (A ^ (j + 1)) * z ^ (j + 1) / ((j : ℂ) + 1)) w ∧
      Complex.exp w = (LinearMap.det (1 - z • A))⁻¹ := by
  classical
  have core_arithmetic_le_lem_1142 : n ≠ 0 := by omega
  have hsq : Squarefree (Polynomial.X ^ n - Polynomial.C (1 : ℂ)) :=
    (Polynomial.separable_X_pow_sub_C (1 : ℂ) (by exact_mod_cast core_arithmetic_le_lem_1142) one_ne_zero).squarefree
  have hss : A.IsSemisimple :=
    Module.End.isSemisimple_of_squarefree_aeval_eq_zero hsq (by simp [hA])
  have htop := hss.iSup_eigenspace_eq_top
  obtain ⟨t, primeSpectrumIdealPrimeDef, h_mem_hyp_2074, hli⟩ := exists_linearIndependent ℂ {v : W | ∃ μ : ℂ, A v = μ • v}
  have mvpoly_poly_submodule_exists_lem_6 : ⊤ ≤ Submodule.span ℂ (Set.range ((↑) : t → W)) := by
    rw [Subtype.range_coe, h_mem_hyp_2074, ← htop]
    exact iSup_le fun μ v core_arithmetic_eq_lem_15176 => Submodule.subset_span ⟨μ, Module.End.mem_eigenspace_iff.mp core_arithmetic_eq_lem_15176⟩
  let b : Module.Basis t ℂ W := Module.Basis.mk hli mvpoly_poly_submodule_exists_lem_6
  haveI : Finite t := Module.Finite.finite_basis b
  haveI : Fintype t := Fintype.ofFinite t
  have hex : ∀ i : t, ∃ μ : ℂ, A i = μ • (i : W) := fun i => primeSpectrumIdealPrimeDef i.2
  choose d hd using hex
  have hb : ∀ i, A (b i) = d i • b i := fun i => by
    rw [Module.Basis.mk_apply]
    exact hd i
  have deriv_coeff_nat_deg_le_lem_6 : ∀ (k : ℕ) (i : t), (A ^ k) (b i) = d i ^ k • b i := by
    intro k i
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', Module.End.mul_apply, ih, map_smul, hb, smul_smul, pow_succ]
  have hnorm : ∀ i, ‖d i‖ = 1 := fun i => by
    have h1 : d i ^ n • b i = (1 : ℂ) • b i := by
      rw [← deriv_coeff_nat_deg_le_lem_6, hA, one_smul, Module.End.one_apply]
    exact norm_eq_one_of_pow_eq_one (smul_left_injective ℂ (b.ne_zero i) h1) core_arithmetic_le_lem_1142
  have hlt : ∀ i, ‖z * d i‖ < 1 := fun i => by
    rw [norm_mul, hnorm, mul_one]
    exact hz
  have coeff_ne_zero_of_val_lem : ∀ i, 1 - z * d i ≠ 0 := fun i h => by
    have h2 : ‖z * d i‖ = 1 := by rw [← sub_eq_zero.mp h, norm_one]
    linarith [hlt i]
  have matrix_linear_mem_lem_1702 : ∀ k : ℕ, LinearMap.trace ℂ W (A ^ k) = ∑ i, d i ^ k := fun k => by
    rw [LinearMap.trace_eq_matrix_trace ℂ b,
      matrix_eq_lem_2414 b _ _ (deriv_coeff_nat_deg_le_lem_6 k), Matrix.trace_diagonal]
  have diff_det_eq_of_matrix_lem_6 : LinearMap.det (1 - z • A) = ∏ i, (1 - z * d i) := by
    rw [← LinearMap.det_toMatrix b,
      matrix_eq_lem_2414 b _ (fun i => 1 - z * d i) ?_, Matrix.det_diagonal]
    intro i
    simp [hb, sub_smul, smul_smul]
  refine ⟨∑ i, -log (1 - z * d i), ?_, ?_⟩
  · have hs := hasSum_sum (s := Finset.univ) fun i _ => hasSum_taylorSeries_neg_log' (hlt i)
    convert hs using 1
    funext j
    rw [matrix_linear_mem_lem_1702, Finset.sum_mul, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_pow, mul_comm (z ^ (j + 1))]
  · rw [diff_det_eq_of_matrix_lem_6, Complex.exp_sum, ← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Complex.exp_neg, Complex.exp_log (coeff_ne_zero_of_val_lem i)]

end ArtinDedekindLSeries.CoreArithmeticNs70
