import Mathlib
import Proofs.Matrix.MatrixDetFinrank24

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6929
open Matrix
open Polynomial

section h_step_25040
variable {K : Type} [Field K] (v : Val K)

theorem aux_le_lem_5052 (m : ℕ) : v.ν (m : K) ≤ 1 := by
  induction m with
  | zero => simp
  | succ k ih => push_cast; exact (v.aux_sym_2268 _ _).trans (max_le ih (by simp))

theorem aux_le_lem_6295 (m : ℤ) : v.ν (m : K) ≤ 1 := by
  cases m with
  | ofNat k => simpa using aux_le_lem_5052 v k
  | negSucc k => simp only [Int.cast_negSucc, AbsoluteValue.map_neg]; exact_mod_cast aux_le_lem_5052 v (k + 1)

theorem aux_le_lem_10235 {N : ℕ} {m : ℤ} (h0 : m ≠ 0) (h1 : m.natAbs ≤ N) : v.ν (N.factorial : K) ≤ v.ν (m : K) := by
  have d : m ∣ (N.factorial : ℤ) :=
    Int.natAbs_dvd.1 (Int.natCast_dvd_natCast.2 (Nat.dvd_factorial (Int.natAbs_pos.2 h0) h1))
  obtain ⟨k, hk⟩ := d
  have : (N.factorial : K) = (m : K) * (k : K) := by exact_mod_cast congrArg (Int.cast : ℤ → K) hk
  rw [this, map_mul]
  exact (mul_le_mul_of_nonneg_left (aux_le_lem_6295 v k) (v.ν.nonneg _)).trans (mul_one _).le

variable {n : ℕ} (L : MatrixSumStruct n)

theorem det_le_lem_17 : v.ν (aux_sym_9261 L K).det ≤ 1 := by
  have e : (aux_sym_9261 L K).det = (((aux_sym_9261 L ℤ).det : ℤ) : K) := (Int.cast_det (aux_sym_9261 L ℤ)).symm
  rw [e]; exact aux_le_lem_6295 v _

theorem aux_ne_zero_lem_808 {c : ℕ} {b : ℝ} (ok : AuxNs149 L v c b) : 1 ≤ b ∧ ∀ m : ℤ, m ≠ 0 → m.natAbs ≤ 2 * c → 1 ≤ b * v.ν (m : K) := by
  have h1 := ok.2
  rw [map_mul] at h1
  have a := det_le_lem_17 v L
  have f := aux_le_lem_5052 v (2 * c).factorial
  have a0 := v.ν.nonneg (aux_sym_9261 L K).det
  have aux_sym_1305 := v.ν.nonneg ((2 * c).factorial : K)
  have bp : 0 < b := by
    by_contra hb; push_neg at hb
    nlinarith [mul_nonneg aux_sym_1305 a0]
  refine ⟨?_, fun m h0 hm => ?_⟩
  · nlinarith [mul_le_one₀ f a0 a]
  · have := aux_le_lem_10235 v h0 hm
    nlinarith [mul_le_mul_of_nonneg_right this a0, mul_le_mul_of_nonneg_left a (v.ν.nonneg (m : K))]

theorem aux_lem_22698 {r : ℝ} {x : aux_sym_3583 n K} (aux_sym_6612 : 0 ≤ r) (hx : AuxNs34 v r x) : aux_sym_8736 v r (ad L K x) := fun p q => by
  simp only [ad, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
  exact aux_le_lem_93 _ aux_sym_6612 fun i _ => by
    rw [map_mul]; exact (mul_le_mul (hx i) (aux_le_lem_6295 v _) (v.ν.nonneg _) aux_sym_6612).trans (mul_one r).le


theorem aux_lem_8852 {r : ℝ} {A B : aux_sym_5046 n K} (a : aux_sym_8736 v r A) (b : aux_sym_8736 v r B) : aux_sym_8736 v r (A - B) := fun p q => by
  rw [Matrix.sub_apply, sub_eq_add_neg]
  exact (v.aux_sym_2268 _ _).trans (max_le (a p q) (by rw [AbsoluteValue.map_neg]; exact b p q))

variable [CharZero K]

theorem aeval_lem_45 {b : ℝ} (aux_sym_8407 : 1 ≤ b) {A : aux_sym_5046 n K} (hA : aux_sym_8736 v b A) {i j : ℤ}
    (hinv : 1 ≤ b * v.ν (((i - j : ℤ)) : K)) :
    aux_sym_8736 v (b * b) (aeval A (C ((((i - j : ℤ) : ℚ))⁻¹) * (X - C (((j : ℤ) : ℚ))))) := by
  have aux_sym_3389 : (0 : ℝ) ≤ b := by linarith
  have hp : 0 < v.ν (((i - j : ℤ)) : K) := by
    by_contra hh; push_neg at hh; nlinarith [v.ν.nonneg (((i - j : ℤ)) : K)]
  rw [map_mul, map_sub, aeval_C, aeval_C, aeval_X]
  refine aux_sym_8736.mul ?_ (aux_lem_8852 v hA ?_) aux_sym_3389 aux_sym_3389
  · intro p q
    rw [algebraMap_matrix_apply]
    split_ifs
    · rw [map_inv₀, map_intCast, map_inv₀]
      calc (v.ν (((i - j : ℤ)) : K))⁻¹ = (v.ν (((i - j : ℤ)) : K))⁻¹ * 1 := (mul_one _).symm
        _ ≤ (v.ν (((i - j : ℤ)) : K))⁻¹ * (b * v.ν (((i - j : ℤ)) : K)) :=
          mul_le_mul_of_nonneg_left hinv (inv_nonneg.2 hp.le)
        _ = b := by field_simp
    · simp; exact aux_sym_3389
  · intro p q
    rw [algebraMap_matrix_apply]
    split_ifs
    · rw [map_intCast]; exact (aux_le_lem_6295 v j).trans aux_sym_8407
    · simp; exact aux_sym_3389

theorem card_aeval_mem_of_poly_lem {r : ℝ} (aux_sym_6612 : 0 ≤ r) (A : aux_sym_5046 n K) (s : Finset ℤ) (f : ℤ → ℚ[X])
    (h : ∀ j ∈ s, aux_sym_8736 v r (aeval A (f j))) : aux_sym_8736 v (r ^ s.card) (aeval A (∏ j ∈ s, f j)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (aux_lem_25994 : aux_sym_8736 v 1 (1 : aux_sym_5046 n K))
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, map_mul, Finset.card_insert_of_notMem ha, pow_succ']
    exact (h a (Finset.mem_insert_self _ _)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj)) aux_sym_6612 (pow_nonneg aux_sym_6612 _)

theorem aeval_eq_of_poly_lem_53 {A : aux_sym_5046 n K} {μ : K} {y : aux_sym_3583 n K} (hy : A *ᵥ y = μ • y) (p : ℚ[X]) :
    aeval A p *ᵥ y = aeval μ p • y := by
  refine Polynomial.induction_on p (fun a => ?_) (fun p q hp hq => ?_) (fun k a ih => ?_)
  · rw [aeval_C, aeval_C, Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec, one_mulVec, algebraMap_smul]
  · rw [map_add, map_add, add_mulVec, hp, hq, add_smul]
  · rw [pow_succ, ← mul_assoc, map_mul (aeval A) (C a * X ^ k) X, aeval_X, ← mulVec_mulVec, hy, mulVec_smul, ih,
      map_mul (aeval μ) (C a * X ^ k) X, aeval_X, smul_smul, mul_comm]

def polyFinsetSumDef_7 (I T : Finset ℤ) : ℚ[X] := ∑ i ∈ T, ∏ j ∈ I.erase i, (C ((((i - j : ℤ) : ℚ))⁻¹) * (X - C (((j : ℤ) : ℚ))))

theorem aeval_eq_of_finset_lem_2 (I T : Finset ℤ) (hT : T ⊆ I) {i : ℤ} (hi : i ∈ I) :
    aeval ((i : ℤ) : K) (polyFinsetSumDef_7 I T) = if i ∈ T then 1 else 0 := by
  classical
  simp only [polyFinsetSumDef_7, map_sum, map_prod, map_mul, map_sub, aeval_C, aeval_X, map_inv₀, map_intCast]
  split_ifs with h_step_53039
  · rw [Finset.sum_eq_single i]
    · refine Finset.prod_eq_one fun j hj => ?_
      have hj' : j ≠ i := (Finset.mem_erase.1 hj).1
      have : ((i - j : ℤ) : K) ≠ 0 := Int.cast_ne_zero.2 (sub_ne_zero.2 (Ne.symm hj'))
      rw [← Int.cast_sub]; exact inv_mul_cancel₀ this
    · intro b _ hb
      exact Finset.prod_eq_zero (Finset.mem_erase.2 ⟨Ne.symm hb, hi⟩) (by simp)
    · intro h; exact absurd h_step_53039 h
  · refine Finset.sum_eq_zero fun b hb => ?_
    have hb' : b ≠ i := fun e => h_step_53039 (e ▸ hb)
    exact Finset.prod_eq_zero (Finset.mem_erase.2 ⟨Ne.symm hb', hi⟩) (by simp)

theorem aux_eq_zero_lem_854 {c : ℕ} {h : aux_sym_3583 n K} (hz : aux_sym_9732 L c h) {i : ℤ} (hi : i ∉ Set.Icc (-(c : ℤ)) c) {y : aux_sym_3583 n K}
    (hy : y ∈ wt L h i) : y = 0 := by
  have ind := Module.End.eigenspaces_iSupIndep (ad L K h).mulVecLin
  have d := ind.disjoint_biSup (x := (i : K)) (y := (Int.cast : ℤ → K) '' Set.Icc (-(c : ℤ)) c) (by
    rintro ⟨j, hj, e⟩; exact hi (Int.cast_injective e ▸ hj))
  rw [iSup_image] at d
  have e : (⨆ j ∈ Set.Icc (-(c : ℤ)) c, Module.End.eigenspace (ad L K h).mulVecLin (j : K)) = ⊤ := hz
  rw [e, disjoint_top] at d
  have : y ∈ (⊥ : Submodule K (aux_sym_3583 n K)) := d ▸ hy
  simpa using this

end h_step_25040

theorem aux_lem_7604 : auxDef_9884 := by
  intro c
  refine ⟨4 * c, fun n L K _ _ v b ok h hz hb S => ?_⟩
  classical
  obtain ⟨aux_sym_8407, hinv⟩ := aux_ne_zero_lem_808 v L ok
  have aux_sym_3389 : (0 : ℝ) ≤ b := by linarith
  have hA : aux_sym_8736 v b (ad L K h) := aux_lem_22698 v L aux_sym_3389 hb
  refine ⟨aeval (ad L K h) (polyFinsetSumDef_7 (Finset.Icc (-(c : ℤ)) c) ((Finset.Icc (-(c : ℤ)) c).filter (· ∈ S))),
    Polynomial.aeval_mem_adjoin_singleton ℚ _, ?_, ?_⟩
  · rw [polyFinsetSumDef_7, map_sum]
    refine Finset.sum_induction _ (aux_sym_8736 v (b ^ (4 * c))) (fun _ _ p q => p.add q) (fun _ _ => by simp [pow_nonneg aux_sym_3389])
      fun i hi => ?_
    have h_step_50391 : i ∈ Finset.Icc (-(c : ℤ)) c := (Finset.mem_filter.1 hi).1
    have card : ((Finset.Icc (-(c : ℤ)) c).erase i).card = 2 * c := by
      rw [Finset.card_erase_of_mem h_step_50391, Int.card_Icc]; omega
    have := card_aeval_mem_of_poly_lem v (mul_nonneg aux_sym_3389 aux_sym_3389) (ad L K h) ((Finset.Icc (-(c : ℤ)) c).erase i) _ fun j hj => by
      have hji : j ≠ i := (Finset.mem_erase.1 hj).1
      have h_step_10507 := Finset.mem_Icc.1 (Finset.mem_erase.1 hj).2
      have h_step_9695 := Finset.mem_Icc.1 h_step_50391
      exact aeval_lem_45 v aux_sym_8407 hA (hinv (i - j) (sub_ne_zero.2 (Ne.symm hji)) (by omega))
    rwa [card, ← sq, ← pow_mul, show 2 * (2 * c) = 4 * c by ring] at this
  · intro i y hy
    by_cases hI : i ∈ Finset.Icc (-(c : ℤ)) c
    · have hy' : ad L K h *ᵥ y = ((i : ℤ) : K) • y := by simpa using Module.End.mem_eigenspace_iff.1 hy
      rw [aeval_eq_of_poly_lem_53 hy', aeval_eq_of_finset_lem_2 _ _ (Finset.filter_subset  _ _) hI]
      constructor
      · intro hs; rw [if_pos (Finset.mem_filter.2 ⟨hI, hs⟩), one_smul]
      · intro hs; rw [if_neg (fun m => hs (Finset.mem_filter.1 m).2), zero_smul]
    · have : y = 0 := aux_eq_zero_lem_854 L hz (by simpa using hI) hy
      subst this; simp

end aux_sym_6671.aux_sym_6929
