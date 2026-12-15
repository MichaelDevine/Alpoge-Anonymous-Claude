module
public import Proofs.AbelianHeights.CombinatoricsGraphNs610DataMvpolyPolyNat
public import Proofs.CombinatoricsGraph.CoreArithmeticNs2430NcardLeNat

@[expose] public section

noncomputable section
namespace Corollaries.CombinatoricsGraphNs610
open Polynomial

namespace CoreArithmeticNs3862

variable {k : Type} [Field k] [CharZero k]

theorem matrix_linear_mem_of_coeff_sum_lem_2 {R : Type} [Semiring R] (f : ℕ → R) (d : ℕ) (hf : ∀ j, d < j → f j = 0) (m : ℕ) :
    (∑ j ∈ Finset.range (d + 1), monomial j (f j)).coeff m = f m := by
  rw [finsetSum_coeff]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · exact (hf m (by simpa [Nat.lt_succ_iff] using h)).symm

def coeffNatDegSumDef_22 (φ : k →ₗ[ℚ] ℚ) (p : k[X]) : ℚ[X] :=
  ∑ j ∈ Finset.range (p.natDegree + 1), monomial j (φ (p.coeff j))

theorem coeff_nat_deg_eq_lem_2 (φ : k →ₗ[ℚ] ℚ) (p : k[X]) (j : ℕ) : (coeffNatDegSumDef_22 φ p).coeff j = φ (p.coeff j) :=
  matrix_linear_mem_of_coeff_sum_lem_2 _ _ (fun j hj => by rw [coeff_eq_zero_of_natDegree_lt hj, map_zero]) j

def coeffNatDegSumDef_10 (φ : k →ₗ[ℚ] ℚ) (H : k[X][X]) : ℚ[X][X] :=
  ∑ i ∈ Finset.range (H.natDegree + 1), monomial i (coeffNatDegSumDef_22 φ (H.coeff i))

theorem coeff_eq_lem_64 (φ : k →ₗ[ℚ] ℚ) (H : k[X][X]) (i j : ℕ) :
    ((coeffNatDegSumDef_10 φ H).coeff i).coeff j = φ ((H.coeff i).coeff j) := by
  rw [coeffNatDegSumDef_10, matrix_linear_mem_of_coeff_sum_lem_2, coeff_nat_deg_eq_lem_2]
  intro i hi
  ext j
  rw [coeff_nat_deg_eq_lem_2, coeff_eq_zero_of_natDegree_lt hi]
  simp

theorem coeff_sum_mem_of_nat_deg_lem_16 {R : Type} [CommRing R] (p : R[X][X]) (x y : R) {N M : ℕ} (hN : p.natDegree < N)
    (hM : ∀ i, (p.coeff i).natDegree < M) :
    p.evalEval x y = ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range M, (p.coeff i).coeff j * x ^ j * y ^ i := by
  rw [evalEval, eval_eq_sum_range' hN]
  simp only [eval_finsetSum, eval_mul, eval_pow, eval_C]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [eval_eq_sum_range' (hM i), Finset.sum_mul]

theorem coeff_nat_deg_le_lem_60 (φ : k →ₗ[ℚ] ℚ) (H : k[X][X]) : (coeffNatDegSumDef_10 φ H).natDegree ≤ H.natDegree :=
  natDegree_le_iff_coeff_eq_zero.2 fun i hi => by
    ext j
    rw [coeff_eq_lem_64, coeff_eq_zero_of_natDegree_lt hi]
    simp

theorem coeff_nat_deg_le_lem_14 (φ : k →ₗ[ℚ] ℚ) (H : k[X][X]) (i : ℕ) :
    ((coeffNatDegSumDef_10 φ H).coeff i).natDegree ≤ (H.coeff i).natDegree :=
  natDegree_le_iff_coeff_eq_zero.2 fun j hj => by
    rw [coeff_eq_lem_64, coeff_eq_zero_of_natDegree_lt hj, map_zero]

theorem core_arithmetic_eq_of_coeff_nat_deg_lem (φ : k →ₗ[ℚ] ℚ) (H : k[X][X]) {n : ℕ} (hn : ∀ i, (H.coeff i).natDegree ≤ n)
    (a b : ℚ) : (coeffNatDegSumDef_10 φ H).evalEval a b = φ (H.evalEval (a : k) (b : k)) := by
  rw [coeff_sum_mem_of_nat_deg_lem_16 H _ _ (N := H.natDegree + 1) (M := n + 1) (Nat.lt_succ_self _)
      (fun i => Nat.lt_succ_of_le (hn i)),
    coeff_sum_mem_of_nat_deg_lem_16 (coeffNatDegSumDef_10 φ H) a b (N := H.natDegree + 1) (M := n + 1)
      (Nat.lt_succ_of_le (coeff_nat_deg_le_lem_60 φ H))
      (fun i => Nat.lt_succ_of_le ((coeff_nat_deg_le_lem_14 φ H i).trans (hn i)))]
  simp only [map_sum, coeff_eq_lem_64]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have h : (H.coeff i).coeff j * (a : k) ^ j * (b : k) ^ i = (a ^ j * b ^ i) • (H.coeff i).coeff j := by
    rw [Rat.smul_def]
    push_cast
    ring
  rw [h, map_smul, smul_eq_mul]
  ring

theorem core_arithmetic_prop_of_coeff_nat_deg_lem_2 {Q : ℚ[X][X]} {n : ℕ} (hQ : Q.natDegree ≤ n) (hc : ∀ i, (Q.coeff i).natDegree ≤ n) :
    Arithmetic2.TorusFourierNs28.CoreArithmeticNs2430.IsCoeffEqZeroPred2 Q (2 * n) := by
  intro i j hij
  by_cases hi : n < i
  · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hQ hi)]
    simp
  · exact coeff_eq_zero_of_natDegree_lt (by have := hc i; omega)

end CoreArithmeticNs3862

open CoreArithmeticNs3862 in
theorem coeff_exists_lem_20 : CoreArithmeticNs3862 := by
  intro k _ _ n P H _ hP h_mem_hyp_3346 hH h_le_hyp_12056 h_le_hyp_10888
  classical
  obtain ⟨i, hi⟩ : ∃ i, H.coeff i ≠ 0 := by
    by_contra h
    push Not at h
    exact hH (Polynomial.ext fun i => by simp [h i])
  obtain ⟨j, hj⟩ : ∃ j, (H.coeff i).coeff j ≠ 0 := by
    by_contra h
    push Not at h
    exact hi (Polynomial.ext fun j => by simp [h j])
  obtain ⟨φ, hφ⟩ : ∃ φ : k →ₗ[ℚ] ℚ, φ ((H.coeff i).coeff j) ≠ 0 := by
    by_contra h
    push Not at h
    exact hj ((Module.forall_dual_apply_eq_zero_iff ℚ _).1 h)
  set G := coeffNatDegSumDef_10 φ H with h_step_hyp_17858
  have h_ne_zero_hyp_1506 : G ≠ 0 := fun h => hφ (by rw [← coeff_eq_lem_64, ← h_step_hyp_17858, h]; simp)
  have h_supp_le_hyp_2 : G.natDegree ≤ H.natDegree := coeff_nat_deg_le_lem_60 φ H
  have h_cont_hyp_150 : ∀ i, (G.coeff i).natDegree ≤ n := fun i => (coeff_nat_deg_le_lem_14 φ H i).trans (h_le_hyp_10888 i)
  have hdvd : ¬ P ∣ G := fun h => by
    have := natDegree_le_of_dvd h h_ne_zero_hyp_1506
    omega
  have key := Arithmetic2.TorusFourierNs28.CoreArithmeticNs2430.nat_deg_eq_zero_lem_14 (2 * n) P G hP hdvd (core_arithmetic_prop_of_coeff_nat_deg_lem_2 h_mem_hyp_3346.1 h_mem_hyp_3346.2)
    (core_arithmetic_prop_of_coeff_nat_deg_lem_2 (by have := h_mem_hyp_3346.1; omega) h_cont_hyp_150)
  let f : (Fin 2 → ℤ) → ℚ × ℚ := fun z => ((z 0 : ℚ), (z 1 : ℚ))
  have hinj : Set.InjOn f {z : Fin 2 → ℤ | P.evalEval (z 0 : ℚ) (z 1 : ℚ) = 0 ∧ H.evalEval (z 0 : k) (z 1 : k) = 0} :=
    fun z _ w _ h => by
      simp only [f, Prod.mk.injEq, Int.cast_inj] at h
      funext a
      fin_cases a
      exacts [h.1, h.2]
  rw [← hinj.encard_image]
  refine (Set.encard_le_encard ?_).trans (key.trans ?_)
  · rintro _ ⟨z, ⟨matrix_linear_eq_lem_13028, hz2⟩, rfl⟩
    refine ⟨matrix_linear_eq_lem_13028, ?_⟩
    simp only [f, h_step_hyp_17858, core_arithmetic_eq_of_coeff_nat_deg_lem φ H h_le_hyp_10888, Rat.cast_intCast, hz2, map_zero]
  · norm_num
    ring_nf
    rfl

end Corollaries.CombinatoricsGraphNs610
