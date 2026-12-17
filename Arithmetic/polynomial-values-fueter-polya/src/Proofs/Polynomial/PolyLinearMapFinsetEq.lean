module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace95
public import Proofs.Polynomial.PolyMatrixDetLe11

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3895
open Polynomial

namespace AuxNs6631

variable {k : Type} [Field k] [CharZero k]

theorem coeff_sum_lem_3 {R : Type} [Semiring R] (f : ℕ → R) (d : ℕ) (hf : ∀ j, d < j → f j = 0) (m : ℕ) :
    (∑ j ∈ Finset.range (d + 1), monomial j (f j)).coeff m = f m := by
  rw [finsetSum_coeff]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · exact (hf m (by simpa [Nat.lt_succ_iff] using h)).symm

def polyLinearMapFinsetDef_4 (φ : k →ₗ[ℚ] ℚ) (p : k[X]) : ℚ[X] :=
  ∑ j ∈ Finset.range (p.natDegree + 1), monomial j (φ (p.coeff j))

theorem coeff_eq_of_poly_linear_map_lem (φ : k →ₗ[ℚ] ℚ) (p : k[X]) (j : ℕ) : (polyLinearMapFinsetDef_4 φ p).coeff j = φ (p.coeff j) :=
  coeff_sum_lem_3 _ _ (fun j hj => by rw [coeff_eq_zero_of_natDegree_lt hj, map_zero]) j

def polyLinearMapFinsetDef_2 (φ : k →ₗ[ℚ] ℚ) (H : k[X][X]) : ℚ[X][X] :=
  ∑ i ∈ Finset.range (H.natDegree + 1), monomial i (polyLinearMapFinsetDef_4 φ (H.coeff i))

theorem coeff_eq_of_poly_linear_map_lem_2 (φ : k →ₗ[ℚ] ℚ) (H : k[X][X]) (i j : ℕ) :
    ((polyLinearMapFinsetDef_2 φ H).coeff i).coeff j = φ ((H.coeff i).coeff j) := by
  rw [polyLinearMapFinsetDef_2, coeff_sum_lem_3, coeff_eq_of_poly_linear_map_lem]
  intro i hi
  ext j
  rw [coeff_eq_of_poly_linear_map_lem, coeff_eq_zero_of_natDegree_lt hi]
  simp

theorem coeff_sum_eq_of_poly_lem_24 {R : Type} [CommRing R] (p : R[X][X]) (x y : R) {N M : ℕ} (hN : p.natDegree < N)
    (hM : ∀ i, (p.coeff i).natDegree < M) :
    p.evalEval x y = ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range M, (p.coeff i).coeff j * x ^ j * y ^ i := by
  rw [evalEval, eval_eq_sum_range' hN]
  simp only [eval_finsetSum, eval_mul, eval_pow, eval_C]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [eval_eq_sum_range' (hM i), Finset.sum_mul]

theorem poly_le_of_linear_map_lem (φ : k →ₗ[ℚ] ℚ) (H : k[X][X]) : (polyLinearMapFinsetDef_2 φ H).natDegree ≤ H.natDegree :=
  natDegree_le_iff_coeff_eq_zero.2 fun i hi => by
    ext j
    rw [coeff_eq_of_poly_linear_map_lem_2, coeff_eq_zero_of_natDegree_lt hi]
    simp

theorem poly_coeff_le_of_linear_map_lem (φ : k →ₗ[ℚ] ℚ) (H : k[X][X]) (i : ℕ) :
    ((polyLinearMapFinsetDef_2 φ H).coeff i).natDegree ≤ (H.coeff i).natDegree :=
  natDegree_le_iff_coeff_eq_zero.2 fun j hj => by
    rw [coeff_eq_of_poly_linear_map_lem_2, coeff_eq_zero_of_natDegree_lt hj, map_zero]

theorem eq_of_poly_linear_map_lem (φ : k →ₗ[ℚ] ℚ) (H : k[X][X]) {n : ℕ} (hn : ∀ i, (H.coeff i).natDegree ≤ n)
    (a b : ℚ) : (polyLinearMapFinsetDef_2 φ H).evalEval a b = φ (H.evalEval (a : k) (b : k)) := by
  rw [coeff_sum_eq_of_poly_lem_24 H _ _ (N := H.natDegree + 1) (M := n + 1) (Nat.lt_succ_self _)
      (fun i => Nat.lt_succ_of_le (hn i)),
    coeff_sum_eq_of_poly_lem_24 (polyLinearMapFinsetDef_2 φ H) a b (N := H.natDegree + 1) (M := n + 1)
      (Nat.lt_succ_of_le (poly_le_of_linear_map_lem φ H))
      (fun i => Nat.lt_succ_of_le ((poly_coeff_le_of_linear_map_lem φ H i).trans (hn i)))]
  simp only [map_sum, coeff_eq_of_poly_linear_map_lem_2]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have h : (H.coeff i).coeff j * (a : k) ^ j * (b : k) ^ i = (a ^ j * b ^ i) • (H.coeff i).coeff j := by
    rw [Rat.smul_def]
    push_cast
    ring
  rw [h, map_smul, smul_eq_mul]
  ring

theorem of_poly_coeff_lem_26 {Q : ℚ[X][X]} {n : ℕ} (hQ : Q.natDegree ≤ n) (hc : ∀ i, (Q.coeff i).natDegree ≤ n) :
    aux_sym_5167.AuxNs6785.AuxStruct209.polyCoeffDef_27 Q (2 * n) := by
  intro i j hij
  by_cases hi : n < i
  · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hQ hi)]
    simp
  · exact coeff_eq_zero_of_natDegree_lt (by have := hc i; omega)

end AuxNs6631

open AuxNs6631 in
theorem aux_lem_4654 : AuxNs6631 := by
  intro k _ _ n P H _ hP h_step_43576 hH h_step_43303 h_step_38948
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
  set G := polyLinearMapFinsetDef_2 φ H with h_step_15761
  have h_step_41509 : G ≠ 0 := fun h => hφ (by rw [← coeff_eq_of_poly_linear_map_lem_2, ← h_step_15761, h]; simp)
  have h_step_53182 : G.natDegree ≤ H.natDegree := poly_le_of_linear_map_lem φ H
  have h_step_32086 : ∀ i, (G.coeff i).natDegree ≤ n := fun i => (poly_coeff_le_of_linear_map_lem φ H i).trans (h_step_38948 i)
  have hdvd : ¬ P ∣ G := fun h => by
    have := natDegree_le_of_dvd h h_step_41509
    omega
  have key := aux_sym_5167.AuxNs6785.AuxStruct209.aux_lem_15848 (2 * n) P G hP hdvd (of_poly_coeff_lem_26 h_step_43576.1 h_step_43576.2)
    (of_poly_coeff_lem_26 (by have := h_step_43576.1; omega) h_step_32086)
  let f : (Fin 2 → ℤ) → ℚ × ℚ := fun z => ((z 0 : ℚ), (z 1 : ℚ))
  have hinj : Set.InjOn f {z : Fin 2 → ℤ | P.evalEval (z 0 : ℚ) (z 1 : ℚ) = 0 ∧ H.evalEval (z 0 : k) (z 1 : k) = 0} :=
    fun z _ w _ h => by
      simp only [f, Prod.mk.injEq, Int.cast_inj] at h
      funext a
      fin_cases a
      exacts [h.1, h.2]
  rw [← hinj.encard_image]
  refine (Set.encard_le_encard ?_).trans (key.trans ?_)
  · rintro _ ⟨z, ⟨aux_sym_10234, hz2⟩, rfl⟩
    refine ⟨aux_sym_10234, ?_⟩
    simp only [f, h_step_15761, eq_of_poly_linear_map_lem φ H h_step_38948, Rat.cast_intCast, hz2, map_zero]
  · norm_num
    ring_nf
    rfl

end AuxNs3019.AuxNs3895
