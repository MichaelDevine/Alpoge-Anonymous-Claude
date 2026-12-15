import Mathlib
import Proofs.MatrixLinear.CoreArithmeticNs2568ModuleUnit

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs2568
open Matrix
open Polynomial

section h_step_hyp_28330
variable {K : Type} [Field K] (v : Val K)

theorem abs_le_lem_1148 (m : ℕ) : v.ν (m : K) ≤ 1 := by
  induction m with
  | zero => simp
  | succ k ih => push_cast; exact (v.sum_le_lem_288 _ _).trans (max_le ih (by simp))

theorem abs_ne_zero_lem_204 (m : ℤ) : v.ν (m : K) ≤ 1 := by
  cases m with
  | ofNat k => simpa using abs_le_lem_1148 v k
  | negSucc k => simp only [Int.cast_negSucc, AbsoluteValue.map_neg]; exact_mod_cast abs_le_lem_1148 v (k + 1)

theorem matrix_linear_le_lem_2362 {N : ℕ} {m : ℤ} (h0 : m ≠ 0) (h1 : m.natAbs ≤ N) : v.ν (N.factorial : K) ≤ v.ν (m : K) := by
  have d : m ∣ (N.factorial : ℤ) :=
    Int.natAbs_dvd.1 (Int.natCast_dvd_natCast.2 (Nat.dvd_factorial (Int.natAbs_pos.2 h0) h1))
  obtain ⟨k, hk⟩ := d
  have : (N.factorial : K) = (m : K) * (k : K) := by exact_mod_cast congrArg (Int.cast : ℤ → K) hk
  rw [this, map_mul]
  exact (mul_le_mul_of_nonneg_left (abs_ne_zero_lem_204 v k) (v.ν.nonneg _)).trans (mul_one _).le

variable {n : ℕ} (L : MatrixMatrixSumStruct n)

theorem det_le_lem_32 : v.ν (matrix_linear_mem_lem_2370 L K).det ≤ 1 := by
  have e : (matrix_linear_mem_lem_2370 L K).det = (((matrix_linear_mem_lem_2370 L ℤ).det : ℤ) : K) := (Int.cast_det (matrix_linear_mem_lem_2370 L ℤ)).symm
  rw [e]; exact abs_ne_zero_lem_204 v _

theorem matrix_linear_ne_zero_lem_576 {c : ℕ} {b : ℝ} (ok : ConvexMeasureSitesNs2 L v c b) : 1 ≤ b ∧ ∀ m : ℤ, m ≠ 0 → m.natAbs ≤ 2 * c → 1 ≤ b * v.ν (m : K) := by
  have h1 := ok.2
  rw [map_mul] at h1
  have a := det_le_lem_32 v L
  have f := abs_le_lem_1148 v (2 * c).factorial
  have a0 := v.ν.nonneg (matrix_linear_mem_lem_2370 L K).det
  have linear_recurrence_eq_lem_96 := v.ν.nonneg ((2 * c).factorial : K)
  have bp : 0 < b := by
    by_contra hb; push_neg at hb
    nlinarith [mul_nonneg linear_recurrence_eq_lem_96 a0]
  refine ⟨?_, fun m h0 hm => ?_⟩
  · nlinarith [mul_le_one₀ f a0 a]
  · have := matrix_linear_le_lem_2362 v h0 hm
    nlinarith [mul_le_mul_of_nonneg_right this a0, mul_le_mul_of_nonneg_left a (v.ν.nonneg (m : K))]

theorem matrix_eq_lem_2074 {r : ℝ} {x : IsPolynomialRingsEqPred490 n K} (abelianHeightsDef_526 : 0 ≤ r) (hx : ConvexMeasureSitesNs v r x) : MatrixLinearNs2280 v r (ad L K x) := fun p q => by
  simp only [ad, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
  exact sum_le_lem_10 _ abelianHeightsDef_526 fun i _ => by
    rw [map_mul]; exact (mul_le_mul (hx i) (abs_ne_zero_lem_204 v _) (v.ν.nonneg _) abelianHeightsDef_526).trans (mul_one r).le


theorem matrix_le_lem_72 {r : ℝ} {A B : CoreArithmeticNs1920 n K} (a : MatrixLinearNs2280 v r A) (b : MatrixLinearNs2280 v r B) : MatrixLinearNs2280 v r (A - B) := fun p q => by
  rw [Matrix.sub_apply, sub_eq_add_neg]
  exact (v.sum_le_lem_288 _ _).trans (max_le (a p q) (by rw [AbsoluteValue.map_neg]; exact b p q))

variable [CharZero K]

theorem matrix_linear_prop_lem_1380 {b : ℝ} (mvpoly_poly_eq_lem_1986 : 1 ≤ b) {A : CoreArithmeticNs1920 n K} (hA : MatrixLinearNs2280 v b A) {i j : ℤ}
    (hinv : 1 ≤ b * v.ν (((i - j : ℤ)) : K)) :
    MatrixLinearNs2280 v (b * b) (aeval A (C ((((i - j : ℤ) : ℚ))⁻¹) * (X - C (((j : ℤ) : ℚ))))) := by
  have matrix_linear_eq_lem_4104 : (0 : ℝ) ≤ b := by linarith
  have hp : 0 < v.ν (((i - j : ℤ)) : K) := by
    by_contra hh; push_neg at hh; nlinarith [v.ν.nonneg (((i - j : ℤ)) : K)]
  rw [map_mul, map_sub, aeval_C, aeval_C, aeval_X]
  refine MatrixLinearNs2280.mul ?_ (matrix_le_lem_72 v hA ?_) matrix_linear_eq_lem_4104 matrix_linear_eq_lem_4104
  · intro p q
    rw [algebraMap_matrix_apply]
    split_ifs
    · rw [map_inv₀, map_intCast, map_inv₀]
      calc (v.ν (((i - j : ℤ)) : K))⁻¹ = (v.ν (((i - j : ℤ)) : K))⁻¹ * 1 := (mul_one _).symm
        _ ≤ (v.ν (((i - j : ℤ)) : K))⁻¹ * (b * v.ν (((i - j : ℤ)) : K)) :=
          mul_le_mul_of_nonneg_left hinv (inv_nonneg.2 hp.le)
        _ = b := by field_simp
    · simp; exact matrix_linear_eq_lem_4104
  · intro p q
    rw [algebraMap_matrix_apply]
    split_ifs
    · rw [map_intCast]; exact (abs_ne_zero_lem_204 v j).trans mvpoly_poly_eq_lem_1986
    · simp; exact matrix_linear_eq_lem_4104

theorem card_prod_mem_lem_16 {r : ℝ} (abelianHeightsDef_526 : 0 ≤ r) (A : CoreArithmeticNs1920 n K) (s : Finset ℤ) (f : ℤ → ℚ[X])
    (h : ∀ j ∈ s, MatrixLinearNs2280 v r (aeval A (f j))) : MatrixLinearNs2280 v (r ^ s.card) (aeval A (∏ j ∈ s, f j)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (mvpoly_poly_matrix_le_lem_16 : MatrixLinearNs2280 v 1 (1 : CoreArithmeticNs1920 n K))
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, map_mul, Finset.card_insert_of_notMem ha, pow_succ']
    exact (h a (Finset.mem_insert_self _ _)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj)) abelianHeightsDef_526 (pow_nonneg abelianHeightsDef_526 _)

theorem matrix_linear_eq_lem_10940 {A : CoreArithmeticNs1920 n K} {μ : K} {y : IsPolynomialRingsEqPred490 n K} (hy : A *ᵥ y = μ • y) (p : ℚ[X]) :
    aeval A p *ᵥ y = aeval μ p • y := by
  refine Polynomial.induction_on p (fun a => ?_) (fun p q hp hq => ?_) (fun k a ih => ?_)
  · rw [aeval_C, aeval_C, Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec, one_mulVec, algebraMap_smul]
  · rw [map_add, map_add, add_mulVec, hp, hq, add_smul]
  · rw [pow_succ, ← mul_assoc, map_mul (aeval A) (C a * X ^ k) X, aeval_X, ← mulVec_mulVec, hy, mulVec_smul, ih,
      map_mul (aeval μ) (C a * X ^ k) X, aeval_X, smul_smul, mul_comm]

def sumProdDef_8 (I T : Finset ℤ) : ℚ[X] := ∑ i ∈ T, ∏ j ∈ I.erase i, (C ((((i - j : ℤ) : ℚ))⁻¹) * (X - C (((j : ℤ) : ℚ))))

theorem matrix_linear_mem_lem_292 (I T : Finset ℤ) (hT : T ⊆ I) {i : ℤ} (hi : i ∈ I) :
    aeval ((i : ℤ) : K) (sumProdDef_8 I T) = if i ∈ T then 1 else 0 := by
  classical
  simp only [sumProdDef_8, map_sum, map_prod, map_mul, map_sub, aeval_C, aeval_X, map_inv₀, map_intCast]
  split_ifs with h_mem_hyp_4128
  · rw [Finset.sum_eq_single i]
    · refine Finset.prod_eq_one fun j hj => ?_
      have hj' : j ≠ i := (Finset.mem_erase.1 hj).1
      have : ((i - j : ℤ) : K) ≠ 0 := Int.cast_ne_zero.2 (sub_ne_zero.2 (Ne.symm hj'))
      rw [← Int.cast_sub]; exact inv_mul_cancel₀ this
    · intro b _ hb
      exact Finset.prod_eq_zero (Finset.mem_erase.2 ⟨Ne.symm hb, hi⟩) (by simp)
    · intro h; exact absurd h_mem_hyp_4128 h
  · refine Finset.sum_eq_zero fun b hb => ?_
    have hb' : b ≠ i := fun e => h_mem_hyp_4128 (e ▸ hb)
    exact Finset.prod_eq_zero (Finset.mem_erase.2 ⟨Ne.symm hb', hi⟩) (by simp)

theorem matrix_linear_eq_zero_lem_666 {c : ℕ} {h : IsPolynomialRingsEqPred490 n K} (hz : MatrixLinearNs2588 L c h) {i : ℤ} (hi : i ∉ Set.Icc (-(c : ℤ)) c) {y : IsPolynomialRingsEqPred490 n K}
    (hy : y ∈ wt L h i) : y = 0 := by
  have ind := Module.End.eigenspaces_iSupIndep (ad L K h).mulVecLin
  have d := ind.disjoint_biSup (x := (i : K)) (y := (Int.cast : ℤ → K) '' Set.Icc (-(c : ℤ)) c) (by
    rintro ⟨j, hj, e⟩; exact hi (Int.cast_injective e ▸ hj))
  rw [iSup_image] at d
  have e : (⨆ j ∈ Set.Icc (-(c : ℤ)) c, Module.End.eigenspace (ad L K h).mulVecLin (j : K)) = ⊤ := hz
  rw [e, disjoint_top] at d
  have : y ∈ (⊥ : Submodule K (IsPolynomialRingsEqPred490 n K)) := d ▸ hy
  simpa using this

end h_step_hyp_28330

theorem matrix_linear_eq_lem_3164 : IsFinrankEqPred26 := by
  intro c
  refine ⟨4 * c, fun n L K _ _ v b ok h hz hb S => ?_⟩
  classical
  obtain ⟨mvpoly_poly_eq_lem_1986, hinv⟩ := matrix_linear_ne_zero_lem_576 v L ok
  have matrix_linear_eq_lem_4104 : (0 : ℝ) ≤ b := by linarith
  have hA : MatrixLinearNs2280 v b (ad L K h) := matrix_eq_lem_2074 v L matrix_linear_eq_lem_4104 hb
  refine ⟨aeval (ad L K h) (sumProdDef_8 (Finset.Icc (-(c : ℤ)) c) ((Finset.Icc (-(c : ℤ)) c).filter (· ∈ S))),
    Polynomial.aeval_mem_adjoin_singleton ℚ _, ?_, ?_⟩
  · rw [sumProdDef_8, map_sum]
    refine Finset.sum_induction _ (MatrixLinearNs2280 v (b ^ (4 * c))) (fun _ _ p q => p.add q) (fun _ _ => by simp [pow_nonneg matrix_linear_eq_lem_4104])
      fun i hi => ?_
    have h_mem_hyp_3908 : i ∈ Finset.Icc (-(c : ℤ)) c := (Finset.mem_filter.1 hi).1
    have card : ((Finset.Icc (-(c : ℤ)) c).erase i).card = 2 * c := by
      rw [Finset.card_erase_of_mem h_mem_hyp_3908, Int.card_Icc]; omega
    have := card_prod_mem_lem_16 v (mul_nonneg matrix_linear_eq_lem_4104 matrix_linear_eq_lem_4104) (ad L K h) ((Finset.Icc (-(c : ℤ)) c).erase i) _ fun j hj => by
      have hji : j ≠ i := (Finset.mem_erase.1 hj).1
      have h_le_hyp_2860 := Finset.mem_Icc.1 (Finset.mem_erase.1 hj).2
      have h_eq_hyp_1688 := Finset.mem_Icc.1 h_mem_hyp_3908
      exact matrix_linear_prop_lem_1380 v mvpoly_poly_eq_lem_1986 hA (hinv (i - j) (sub_ne_zero.2 (Ne.symm hji)) (by omega))
    rwa [card, ← sq, ← pow_mul, show 2 * (2 * c) = 4 * c by ring] at this
  · intro i y hy
    by_cases hI : i ∈ Finset.Icc (-(c : ℤ)) c
    · have hy' : ad L K h *ᵥ y = ((i : ℤ) : K) • y := by simpa using Module.End.mem_eigenspace_iff.1 hy
      rw [matrix_linear_eq_lem_10940 hy', matrix_linear_mem_lem_292 _ _ (Finset.filter_subset  _ _) hI]
      constructor
      · intro hs; rw [if_pos (Finset.mem_filter.2 ⟨hI, hs⟩), one_smul]
      · intro hs; rw [if_neg (fun m => hs (Finset.mem_filter.1 m).2), zero_smul]
    · have : y = 0 := matrix_linear_eq_zero_lem_666 L hz (by simpa using hI) hy
      subst this; simp

end PureShimura.CoreArithmeticNs2568
