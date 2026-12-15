module
public import Proofs.WittSubspace.WittSubspaceNs32PrimeEqPred126

@[expose] public section

namespace Arithmetic2.CurveReduction.WittSubspaceNs32

open Polynomial

variable {k K ι : Type} [Field k] [Field K] [Algebra k K]

private lemma witt_subspace_eq_of_mvpoly_poly_lem_100 (t : K) (b ρ : k) (G : k[X]) :
    aeval ((t - algebraMap k K b) / algebraMap k K ρ) G =
      aeval t (G.comp (C ρ⁻¹ * (X - C b))) := by
  rw [aeval_comp]
  simp [div_eq_inv_mul]

private lemma core_arithmetic_prop_lem_1196 {t : K} (ht : Transcendental k t) (b : k) {ρ : k}
    (hρ : ρ ≠ 0) : Transcendental k ((t - algebraMap k K b) / algebraMap k K ρ) := by
  intro h
  refine ht ?_
  have h_le_hyp_10960 : algebraMap k K ρ ≠ 0 := (_root_.map_ne_zero _).2 hρ
  have ht' : t = ρ • ((t - algebraMap k K b) / algebraMap k K ρ) + algebraMap k K b := by
    rw [Algebra.smul_def]
    field_simp
    ring
  rw [ht']
  exact (h.smul ρ).add (isAlgebraic_algebraMap b)

private lemma core_arithmetic_eq_lem_15036 (t : K) (a b : k) {ρ : k} (hρ : ρ ≠ 0) :
    (t - algebraMap k K b) / algebraMap k K ρ - algebraMap k K ((a - b) / ρ) =
      (t - algebraMap k K a) / algebraMap k K ρ := by
  have h_le_hyp_10960 : algebraMap k K ρ ≠ 0 := (_root_.map_ne_zero _).2 hρ
  rw [map_div₀, map_sub]
  field_simp
  ring

private lemma sum_mem_lem_254 {res : k → K →ₗ[k] k} {t : K}
    (hres : ∀ c, WittSubspaceStruct122 k (res c) t {c}) {a : ι → k} {s : Finset ι} (ha : Set.InjOn a s)
    {j : ι} (hj : j ∈ s) (n : ℕ) :
    ∑ i ∈ s, res (a i) ((t - algebraMap k K (a j)) ^ n)⁻¹ =
      res (a j) ((t - algebraMap k K (a j)) ^ n)⁻¹ := by
  refine Finset.sum_eq_single_of_mem j hj fun i hi hij => ?_
  have hD : ∀ c ∈ ({a i} : Set k), ((X - C (a j)) ^ n).eval c ≠ 0 := by
    rintro c rfl
    simpa [sub_eq_zero] using fun h => (hij (ha hi hj h)).elim
  simpa using (hres (a i)).reg 1 _ hD

theorem core_arithmetic_ne_zero_lem_426 : SumStruct128 := by
  intro k K _ _ _ ι res t hres a s b ρ ha hρ
  have h_le_hyp_10960 : algebraMap k K ρ ≠ 0 := (_root_.map_ne_zero _).2 hρ
  refine ⟨core_arithmetic_prop_lem_1196 (hres 0).transcendental b hρ, fun G D hD => ?_, ?_, ?_⟩
  · rw [witt_subspace_eq_of_mvpoly_poly_lem_100, witt_subspace_eq_of_mvpoly_poly_lem_100, LinearMap.smul_apply, LinearMap.sum_apply,
      Finset.sum_eq_zero fun i hi => (hres (a i)).reg _ _ ?_, smul_zero]
    rintro c rfl
    rw [eval_comp]
    simpa [div_eq_inv_mul] using hD _ ⟨i, hi, rfl⟩
  · rintro _ ⟨j, hj, rfl⟩
    have hsum := sum_mem_lem_254 hres ha hj 1
    rw [pow_one] at hsum
    rw [core_arithmetic_eq_lem_15036 _ _ _ hρ, inv_div, div_eq_mul_inv, ← Algebra.smul_def, LinearMap.smul_apply,
      map_smul, LinearMap.sum_apply, hsum, (hres _).one _ rfl, smul_eq_mul,
      smul_eq_mul, mul_one, inv_mul_cancel₀ hρ]
  · rintro _ ⟨j, hj, rfl⟩ n hn
    rw [core_arithmetic_eq_lem_15036 _ _ _ hρ, div_pow, inv_div, div_eq_mul_inv, ← map_pow, ← Algebra.smul_def,
      LinearMap.smul_apply, map_smul, LinearMap.sum_apply,
      sum_mem_lem_254 hres ha hj, (hres _).high _ rfl n hn, smul_zero, smul_zero]

end Arithmetic2.CurveReduction.WittSubspaceNs32
