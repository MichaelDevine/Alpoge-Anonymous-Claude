module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPoly70

@[expose] public section

namespace aux_sym_5167.AuxNs191.AuxNs380
open NumberField Polynomial

section
variable {K : Type} [Field K]

private theorem aux_lem_14782 {R S : ℝ} {x : K} (h : ringHomComplexNormDef_2 R x) (hRS : R ≤ S) :
    ringHomComplexNormDef_2 S x := ⟨h.1, fun σ => (h.2 σ).trans hRS⟩

private theorem aux_lem_21408 {R S : ℝ} {x y : K} (hR : 0 ≤ R) (h : ringHomComplexNormDef_2 R x)
    (h' : ringHomComplexNormDef_2 S y) : ringHomComplexNormDef_2 (R * S) (x * y) :=
  ⟨h.1.mul h'.1, fun σ => by
    rw [map_mul, norm_mul]; exact mul_le_mul (h.2 σ) (h'.2 σ) (norm_nonneg _) hR⟩

private theorem aux_lem_21390 {R : ℝ} {x : K} (h : ringHomComplexNormDef_2 R x) (n : ℕ) :
    ringHomComplexNormDef_2 (R ^ n) (x ^ n) :=
  ⟨h.1.pow n, fun σ => by
    rw [map_pow, norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (h.2 σ) n⟩

private theorem aux_lem_25608 (n : ℕ) : ringHomComplexNormDef_2 (n : ℝ) (n : K) :=
  ⟨by exact_mod_cast (isIntegral_algebraMap (R := ℤ) (A := K) (x := (n : ℤ))), fun σ => by simp⟩

end

private theorem det_card_of_matrix_lem_2 {K : Type} [Field K] {ι : Type} [Fintype ι] [DecidableEq ι] {c : ℝ} {A : Matrix ι ι K}
    (h : ∀ i j, ringHomComplexNormDef_2 c (A i j)) :
    ringHomComplexNormDef_2 ((Fintype.card ι).factorial * c ^ Fintype.card ι) A.det := by
  refine ⟨IsIntegral.det fun i j => (h i j).1, fun σ => ?_⟩
  rw [RingHom.map_det]
  have := Matrix.det_le (A := σ.mapMatrix A) (abv := NormedField.toAbsoluteValue ℂ) (x := c)
    (fun i j => (h i j).2 σ)
  simpa [nsmul_eq_mul] using this

private theorem eq_zero_of_poly_sum_lem_4 (hV : polySumDef_25) {F : Type} [Field F] [CharZero F] (N n : ℕ) (α : Fin n → F)
    (m : Fin n → ℕ) (P : Fin n → F[X]) (hinj : Function.Injective α) (aux_sym_8036 : ∀ i, α i ≠ 0)
    (hm : ∑ i, m i = N) (hP : ∀ i, (P i).degree < m i) (h0 : ∀ k < N, expPolySum_2 α P k = 0) :
    ∀ i, P i = 0 := by
  classical
  let S : Finset (Fin n) := Finset.univ.filter fun i => P i ≠ 0
  let e := S.equivFin.symm
  have key := hV F N S.card (fun s => α (e s)) (fun s => P (e s))
    (hinj.comp (Subtype.val_injective.comp e.injective)) (fun s => aux_sym_8036 _) ?_ ?_
  · intro i
    by_contra hi
    have := key (e.symm ⟨i, by simp [S, hi]⟩)
    simp at this
    exact hi this
  · rw [Equiv.sum_comp e (fun b : S => (P b).natDegree + 1),
      Finset.sum_coe_sort S (fun b => (P b).natDegree + 1), ← hm]
    refine (Finset.sum_le_sum fun i hi => ?_).trans
      (Finset.sum_le_sum_of_subset (Finset.subset_univ S))
    exact (natDegree_lt_iff_degree_lt (Finset.mem_filter.1 hi).2).2 (hP i)
  · intro k hk
    rw [← h0 k hk]
    unfold expPolySum_2
    rw [Equiv.sum_comp e (fun b : S => (P b).eval (k : F) * α b ^ k),
      Finset.sum_coe_sort S (fun b => (P b).eval (k : F) * α b ^ k),
      Finset.sum_filter_of_ne (p := fun b => P b ≠ 0) (fun b _ h h0 => h (by rw [h0]; simp))]

theorem aux_lem_14255 : auxDef_8250 := by
  classical
  intro hV K _ _ N M n α m b hinj aux_sym_8036 hα hm hb
  let ι := (i : Fin n) × Fin (m i)
  have hcard : Fintype.card ι = N := by simp [ι, hm]
  let e : ι ≃ Fin N := Fintype.equivFinOfCardEq hcard
  let V : Matrix ι ι K := fun k p => ((e k : ℕ) : K) ^ (p.2 : ℕ) * α p.1 ^ (e k : ℕ)
  let poly : (ι → K) → Fin n → K[X] := fun v i => ∑ j : Fin (m i), C (v ⟨i, j⟩) * X ^ (j : ℕ)
  have aux_sym_8921 : ∀ v i, (poly v i).degree < m i := fun v i => degree_sum_fin_lt _
  have aux_sym_398 : ∀ v k, expPolySum_2 α (poly v) (e k) = V.mulVec v k := by
    intro v k
    simp only [expPolySum_2, poly, Matrix.mulVec, dotProduct, V, eval_finsetSum, Finset.sum_mul]
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp; ring
  have aux_sym_8282 : ∀ v i (j : Fin (m i)), (poly v i).coeff j = v ⟨i, j⟩ := by
    intro v i j
    simp only [poly, finsetSum_coeff, coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single j (fun l _ hl => if_neg fun h => hl (Fin.ext h.symm)) (by simp)]
    simp
  have hD : V.det ≠ 0 := by
    intro h
    obtain ⟨v, aux_sym_6589, aux_sym_10642⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h
    have := eq_zero_of_poly_sum_lem_4 hV N n α m (poly v) hinj aux_sym_8036 hm (aux_sym_8921 v) (fun k hk => by
      have := aux_sym_398 v (e.symm ⟨k, hk⟩)
      rw [aux_sym_10642] at this
      simpa using this)
    exact aux_sym_6589 (funext fun p => by rw [← aux_sym_8282 v p.1 p.2, this]; simp)
  have hM : (1 : ℝ) ≤ M + 1 := le_add_of_nonneg_left (Nat.cast_nonneg M)
  have h_step_13759 : ∀ k p, ringHomComplexNormDef_2 ((N : ℝ) ^ N * (M + 1) ^ N) (V k p) := by
    intro k p
    have hk := (e k).2
    have hj : (p.2 : ℕ) ≤ N := p.2.2.le.trans (hm ▸ Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ _))
    refine aux_lem_21408 (by positivity) (aux_lem_14782 (aux_lem_21390 (aux_lem_25608 _) _) ?_)
      (aux_lem_14782 (aux_lem_21390 (hα _) _) (pow_le_pow_right₀ hM hk.le))
    exact_mod_cast (Nat.pow_le_pow_left hk.le _).trans (Nat.pow_le_pow_right (by omega) hj)
  have h_step_51704 : ∀ k, ringHomComplexNormDef_2 ((N : ℝ) ^ N * (M + 1) ^ N) ((b k : ℤ) : K) := by
    intro k
    have hk := k.2
    refine ⟨isIntegral_algebraMap (R := ℤ), fun σ => ?_⟩
    have h1 : ‖σ (b k : K)‖ ≤ M := by
      rw [map_intCast, Complex.norm_intCast]; exact_mod_cast hb k
    have h2 : (1 : ℝ) ≤ (N : ℝ) ^ N := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ N))
    have h3 : (M + 1 : ℝ) ≤ (M + 1) ^ N := le_self_pow₀ hM (by omega)
    nlinarith
  have hcast : (auxDef_9006 N M : ℝ) =
      (Fintype.card ι).factorial * ((N : ℝ) ^ N * (M + 1) ^ N) ^ Fintype.card ι := by
    rw [hcard]; unfold auxDef_9006; push_cast; ring
  refine ⟨V.det, poly (V.cramer fun k => (b (e k) : K)), hD, hcast ▸ det_card_of_matrix_lem_2 h_step_13759, aux_sym_8921 _, ?_, ?_⟩
  · intro i j
    by_cases hj : j < m i
    · rw [aux_sym_8282 _ i ⟨j, hj⟩, Matrix.cramer_apply, hcast]
      refine det_card_of_matrix_lem_2 fun k p => ?_
      rw [Matrix.updateCol_apply]
      split_ifs
      exacts [h_step_51704 _, h_step_13759 _ _]
    · rw [coeff_eq_zero_of_degree_lt ((aux_sym_8921 _ i).trans_le (by exact_mod_cast not_lt.1 hj))]
      exact ⟨isIntegral_zero, fun σ => by simp⟩
  · intro k
    have := aux_sym_398 (V.cramer fun k => (b (e k) : K)) (e.symm k)
    rw [Matrix.mulVec_cramer] at this
    simpa using this.symm

end aux_sym_5167.AuxNs191.AuxNs380
