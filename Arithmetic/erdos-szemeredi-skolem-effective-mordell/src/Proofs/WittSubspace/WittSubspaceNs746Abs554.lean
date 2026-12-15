module
public import Proofs.AbelianHeights.WittSubspaceNs746WittSubspacePred8
public import Proofs.CoreArithmetic.WittSubspaceNs746OrderArtinGaloisNe

@[expose] public section

noncomputable section
namespace Corollaries.WittSubspaceNs746
open Finset NumberField IsDedekindDomain Height Module MvPolynomial Arithmetic2.V.EffectiveForm Arithmetic2.V.MatrixLinearNs768

variable {K : Type} [Field K] {k : ℕ}

private def absDef_554 (s a : K) (t : Fin k → K) : Option (Fin k) ⊕ Option (Fin k ⊕ Fin k) → K
  | .inl o => o.elim s t
  | .inr none => a
  | .inr (some (.inl j)) => t j - 1
  | .inr (some (.inr j)) => a * t j - 1

private def cardInjDef (k : ℕ) : Fin 2 → Option (Fin k) ⊕ Option (Fin k ⊕ Fin k) := ![.inl none, .inr none]

private def mvpolyPolyDef_204 (f : MvPolynomial (Fin 2) ℤ) :
    Option (Fin k ⊕ Fin k) → MvPolynomial (Option (Fin k) ⊕ Option (Fin k ⊕ Fin k)) ℤ
  | none => rename (cardInjDef k) f
  | some (.inl j) => X (.inr (some (.inl j))) - X (.inl (some j)) + 1
  | some (.inr j) => X (.inr (some (.inr j))) - X (.inr none) * X (.inl (some j)) + 1

private def MatrixLinearNs108 (f : MvPolynomial (Fin 2) ℤ) (s a : K) : K :=
  -aeval ![s, a] (pderiv 0 f) / aeval ![s, a] (pderiv 1 f)

private def mvpolyPolyDef_476 (f : MvPolynomial (Fin 2) ℤ) (s a : K) (t : Fin k → K) :
    Option (Fin k) → Option (Fin k) ⊕ Option (Fin k ⊕ Fin k) → K
  | i, .inl o => if i = o then 1 else 0
  | i, .inr none => if i = none then MatrixLinearNs108 f s a else 0
  | i, .inr (some (.inl j)) => if i = some j then 1 else 0
  | i, .inr (some (.inr j)) => t j * (if i = none then MatrixLinearNs108 f s a else 0) + a * if i = some j then 1 else 0

private def IsFrame (I : Option (Fin k) → Option (Fin k) ⊕ Option (Fin k ⊕ Fin k)) : Prop :=
  I none = .inl none ∧ ∀ j, I (some j) = .inl (some j) ∨ I (some j) = .inr (some (.inl j)) ∨
    I (some j) = .inr (some (.inr j))

open Classical in
private def artinGaloisDef_1526 [NumberField K] (Q : Finset (HeightOneSpectrum (𝓞 K))) (a : K) (t : Fin k → K)
    (p : HeightOneSpectrum (𝓞 K)) : Option (Fin k) → Option (Fin k) ⊕ Option (Fin k ⊕ Fin k)
  | none => .inl none
  | some j =>
    if p ∈ Q ∧ 0 < nat_deg_exists_lem (p.valuation K) (t j - 1) ∧ nat_deg_exists_lem (p.valuation K) (a * t j - 1) ≤ nat_deg_exists_lem (p.valuation K) (t j - 1)
    then .inr (some (.inl j))
    else if p ∈ Q ∧ 0 < nat_deg_exists_lem (p.valuation K) (a * t j - 1) then .inr (some (.inr j)) else .inl (some j)

private theorem inj_lt_lem_2 : Function.Injective (cardInjDef k) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [cardInjDef]

private theorem mvpoly_poly_deriv_lt_lem_18 (s a : K) (t : Fin k → K) : absDef_554 s a t ∘ cardInjDef k = ![s, a] := by
  funext i
  fin_cases i <;> rfl

private theorem deriv_eq_of_mvpoly_poly_lem_4 (f : MvPolynomial (Fin 2) ℤ) (s a : K) (t : Fin k → K)
    (l : Option (Fin k) ⊕ Option (Fin k ⊕ Fin k)) :
    aeval (absDef_554 s a t) (pderiv l (rename (cardInjDef k) f)) =
      if l = .inl none then aeval ![s, a] (pderiv 0 f) else
        if l = .inr none then aeval ![s, a] (pderiv 1 f) else 0 := by
  by_cases h0 : l = .inl none
  · subst h0
    simp only [↓reduceIte]
    rw [show (Sum.inl none : Option (Fin k) ⊕ Option (Fin k ⊕ Fin k)) = cardInjDef k 0 from rfl,
      pderiv_rename inj_lt_lem_2, aeval_rename, mvpoly_poly_deriv_lt_lem_18]
  by_cases h1 : l = .inr none
  · subst h1
    simp only [reduceCtorEq, ↓reduceIte]
    rw [show (Sum.inr none : Option (Fin k) ⊕ Option (Fin k ⊕ Fin k)) = cardInjDef k 1 from rfl,
      pderiv_rename inj_lt_lem_2, aeval_rename, mvpoly_poly_deriv_lt_lem_18]
  simp only [h0, h1, ↓reduceIte]
  rw [pderiv_eq_zero_of_notMem_vars, map_zero]
  intro hl
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (vars_rename _ f hl)
  fin_cases i
  · exact h0 rfl
  · exact h1 rfl

private theorem witt_subspace_prop_of_mvpoly_poly_lem_358 {f : MvPolynomial (Fin 2) ℤ} {s a : K} {t : Fin k → K} (hf : aeval ![s, a] f = 0)
    (hf' : aeval ![s, a] (pderiv 1 f) ≠ 0) :
    Tangent2 (mvpolyPolyDef_204 f) (absDef_554 s a t) (mvpolyPolyDef_476 f s a t) := by
  refine ⟨?_, ?_, fun _ _ => rfl, ?_⟩
  · rintro (_ | _ | _)
    · simp only [mvpolyPolyDef_204]
      rw [aeval_rename, mvpoly_poly_deriv_lt_lem_18, hf]
    all_goals simp [mvpolyPolyDef_204, absDef_554]
  · let e := Equiv.optionEquivSumPUnit.{0} (Fin k ⊕ Fin k)
    let M := Matrix.of fun i j : Option (Fin k ⊕ Fin k) =>
      aeval (absDef_554 s a t) (pderiv (.inr j) (mvpolyPolyDef_204 f i))
    have hM : Matrix.reindex e e M = Matrix.fromBlocks 1 (Matrix.of fun i (_ : PUnit) => M (some i) none) 0
        (Matrix.of fun _ _ => aeval ![s, a] (pderiv 1 f)) := by
      ext (i | i) (j | j)
      · rcases i with i | i <;> rcases j with j | j <;>
          simp [e, M, mvpolyPolyDef_204, Matrix.one_apply, Pi.single_apply]
      · simp [e, M]
      · simp [e, M, mvpolyPolyDef_204, deriv_eq_of_mvpoly_poly_lem_4]
      · simp [e, M, mvpolyPolyDef_204, deriv_eq_of_mvpoly_poly_lem_4]
    change M.det ≠ 0
    rw [← Matrix.det_reindex_self e, hM, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul, Matrix.det_unique]
    exact hf'
  · rintro i (_ | j | j)
    · simp only [mvpolyPolyDef_204, deriv_eq_of_mvpoly_poly_lem_4]
      simp [Fintype.sum_sum_type, mvpolyPolyDef_476]
      split_ifs
      · rw [MatrixLinearNs108, div_mul_cancel₀ _ hf', add_neg_cancel]
      · simp
    · simp [mvpolyPolyDef_204, mvpolyPolyDef_476, Fintype.sum_sum_type, Pi.single_apply]
    · simp [mvpolyPolyDef_204, mvpolyPolyDef_476, Fintype.sum_sum_type, Pi.single_apply]
      rcases i with _ | i
      · simp [absDef_554, mul_comm]
      · by_cases h : j = i
        · subst h
          simp [absDef_554]
        · simp [h, Ne.symm h]

private theorem witt_subspace_prop_of_mvpoly_poly_lem_244 (sizes : CombinatoricsGraphNs518) {g : ℕ} {f : MvPolynomial (Fin 2) ℤ} (hf : Bounded2 g f)
    (hg : 3 * k + 2 ≤ g) (i : Option (Fin k ⊕ Fin k)) : Bounded2 g (mvpolyPolyDef_204 (k := k) f i) := by
  let V := Option (Fin k) ⊕ Option (Fin k ⊕ Fin k)
  have mono : ∀ {m n : ℕ} {P : MvPolynomial V ℤ}, m ≤ n → Bounded2 m P → Bounded2 n P :=
    fun h => (sizes V V _ _ _ 0).1 h
  have hX : ∀ l : V, Bounded2 1 (X l : MvPolynomial V ℤ) := (sizes V V 0 0 0 0).2.2.1
  have matrix_linear_le_lem_796 : ∀ m, Bounded2 m (1 : MvPolynomial V ℤ) := fun m => by
    simpa using (sizes V V m 0 0 0).2.2.2.1 1 (by simpa using Nat.one_le_two_pow)
  have hneg : ∀ {m} {P : MvPolynomial V ℤ}, Bounded2 m P → Bounded2 m (-P) := fun h => (sizes V V _ 0 _ 0).2.2.2.2.1 h
  have matrix_linear_le_lem_250 : ∀ {m} {P Q : MvPolynomial V ℤ}, Bounded2 m P → Bounded2 m Q → Bounded2 (m + 1) (P + Q) :=
    fun h h' => (sizes V V _ 0 _ _).2.2.2.2.2.1 h h'
  have hmul : ∀ {m n} {P Q : MvPolynomial V ℤ}, Bounded2 m P → Bounded2 n Q → Bounded2 (m + n) (P * Q) :=
    fun h h' => (sizes V V _ _ _ _).2.2.2.2.2.2.1 h h'
  rcases i with _ | j | j
  · exact (sizes (Fin 2) V g g f f).2.2.2.2.2.2.2.2.2.1 hf _
  · have hk : 0 < k := j.pos
    simp only [mvpolyPolyDef_204, sub_eq_add_neg]
    exact mono (by omega) (matrix_linear_le_lem_250 (matrix_linear_le_lem_250 (hX _) (hneg (hX _))) (matrix_linear_le_lem_796 2))
  · have hk : 0 < k := j.pos
    simp only [mvpolyPolyDef_204, sub_eq_add_neg]
    exact mono (by omega) (matrix_linear_le_lem_250 (matrix_linear_le_lem_250 (mono (by norm_num) (hX _)) (hneg (hmul (hX _) (hX _)))) (matrix_linear_le_lem_796 3))

private theorem det_prod_eq_of_matrix_lem_12 {R : Type} [CommRing R] (M : Matrix (Option (Fin k)) (Option (Fin k)) R)
    (h0 : ∀ i, M (some i) none = 0) (h1 : ∀ i j, i ≠ j → M (some i) (some j) = 0) :
    M.det = M none none * ∏ j, M (some j) (some j) := by
  rw [← Matrix.det_submatrix_equiv_self (finSuccEquiv k) M, Matrix.det_succ_column_zero, Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, one_mul, Matrix.submatrix_apply, finSuccEquiv_zero, finSuccEquiv_succ, h0,
    mul_zero, zero_mul, Finset.sum_const_zero, add_zero, Fin.succAbove_zero]
  rw [← Matrix.det_diagonal]
  congr 2
  ext i j
  by_cases hij : i = j
  · subst hij
    simp
  · simp [Matrix.diagonal_apply_ne _ hij, h1 i j hij]

private theorem matrix_det_mem_lem_16 (f : MvPolynomial (Fin 2) ℤ) (s a : K) (t : Fin k → K)
    {I : Option (Fin k) → Option (Fin k) ⊕ Option (Fin k ⊕ Fin k)} (hI : IsFrame I) :
    matrixDetDef_4 (absDef_554 s a t) (mvpolyPolyDef_476 f s a t) I =
      s⁻¹ * ∏ j, mvpolyPolyDef_476 f s a t (some j) (I (some j)) / absDef_554 s a t (I (some j)) := by
  obtain ⟨hI0, hI⟩ := hI
  rw [matrixDetDef_4, det_prod_eq_of_matrix_lem_12]
  · simp [hI0, mvpolyPolyDef_476, absDef_554]
  · intro i
    simp [hI0, mvpolyPolyDef_476]
  · intro i j hij
    have hij' : (some i : Option (Fin k)) ≠ some j := by simpa using hij
    rcases hI j with h | h | h <;> simp [h, mvpolyPolyDef_476, hij']

private theorem witt_subspace_ne_zero_of_mvpoly_poly_lem_4 (f : MvPolynomial (Fin 2) ℤ) {s a : K} {t : Fin k → K} (ha : a ≠ 0)
    (ht : ∀ j, t j ≠ 0 ∧ t j ≠ 1 ∧ a * t j ≠ 1) {I : Option (Fin k) → Option (Fin k) ⊕ Option (Fin k ⊕ Fin k)}
    (hI : IsFrame I) (j : Fin k) : mvpolyPolyDef_476 f s a t (some j) (I (some j)) / absDef_554 s a t (I (some j)) ≠ 0 := by
  obtain ⟨h0, h1, h2⟩ := ht j
  rcases hI.2 j with h | h | h <;> simp [h, mvpolyPolyDef_476, absDef_554, ha, h0, sub_ne_zero.2 h1, sub_ne_zero.2 h2]

private theorem ideal_log_eq_of_fin_place_lem [NumberField K] (w : FinitePlace K) {y : K} (hy : y ≠ 0) :
    Real.log (w y) = -(nat_deg_exists_lem (w.maximalIdeal.valuation K) y : ℝ) * logNorm w.maximalIdeal := by
  have core_arithmetic_eq_lem_15176 : w.maximalIdeal.valuation K y ≠ 0 := (Valuation.ne_zero_iff _).2 hy
  rw [← FinitePlace.norm_embedding_eq, FinitePlace.norm_embedding', WithZeroMulInt.toNNReal_neg_apply _ core_arithmetic_eq_lem_15176,
    NNReal.coe_zpow, Real.log_zpow, NNReal.coe_natCast, nat_deg_exists_lem, Int.cast_neg, neg_neg, logNorm, WithZero.toAdd_unzero_eq_log core_arithmetic_eq_lem_15176]

private theorem fin_place_log_eq_zero_of_inf_place_lem_4 [NumberField K] {x : K} (hx : x ≠ 0) :
    ∑ v : InfinitePlace K, v.mult * Real.log (v x) + ∑ᶠ w : FinitePlace K, Real.log (w x) = 0 := by
  have h := prod_abs_eq_one hx
  have diff_on_diff_exists_lem_8 := congrArg Real.log h
  rw [Real.log_mul (left_ne_zero_of_mul_eq_one h) (right_ne_zero_of_mul_eq_one h), Real.log_one,
    Real.log_prod fun v _ => pow_ne_zero _ (InfinitePlace.pos_iff.2 hx).ne',
    Real.log_finprod fun w => FinitePlace.pos_iff.2 hx] at diff_on_diff_exists_lem_8
  simpa [Real.log_pow] using diff_on_diff_exists_lem_8

private theorem witt_subspace_eq_of_fin_place_ideal_lem_10 [NumberField K] (w : FinitePlace K) {y : K} (hy : y ≠ 0)
    (h : w.maximalIdeal.valuation K y = 1) : w y = 1 := by
  have diff_on_diff_exists_lem_8 := ideal_log_eq_of_fin_place_lem w hy
  rw [(sum_iff_lem_56 _ hy).2 h] at diff_on_diff_exists_lem_8
  simp only [Int.cast_zero, neg_zero, zero_mul] at diff_on_diff_exists_lem_8
  exact Real.eq_one_of_pos_of_log_eq_zero (FinitePlace.pos_iff.2 hy) diff_on_diff_exists_lem_8

private theorem ideal_log_eq_of_mvpoly_poly_lem [NumberField K] (f : MvPolynomial (Fin 2) ℤ) {s a : K} {t : Fin k → K}
    (ha : a ≠ 0) (ht : ∀ j, t j ≠ 0 ∧ t j ≠ 1 ∧ a * t j ≠ 1) (Q : Finset (HeightOneSpectrum (𝓞 K)))
    (w : FinitePlace K) (hw : w.maximalIdeal ∈ Q) (j : Fin k) :
    Real.log (w (t j * (mvpolyPolyDef_476 f s a t (some j) (artinGaloisDef_1526 Q a t w.maximalIdeal (some j)) /
        absDef_554 s a t (artinGaloisDef_1526 Q a t w.maximalIdeal (some j))))) =
      (convex_measure_eq_lem_1400 (w.maximalIdeal.valuation K) (t j) (a * t j) : ℝ) * logNorm w.maximalIdeal := by
  obtain ⟨matrix_linear_exists_lem_1318, core_arithmetic_eq_lem_1284, polynomial_rings_eq_lem_2194⟩ := ht j
  have h_val_eq_hyp_8 : t j - 1 ≠ 0 := sub_ne_zero.2 core_arithmetic_eq_lem_1284
  have h_ne_zero_hyp_1360 : a * t j - 1 ≠ 0 := sub_ne_zero.2 polynomial_rings_eq_lem_2194
  have h_ne_zero_hyp_1240 : a * t j ≠ 0 := mul_ne_zero ha matrix_linear_exists_lem_1318
  simp only [artinGaloisDef_1526]
  split_ifs with h1 h2 <;> set v := w.maximalIdeal.valuation K with core_arithmetic_eq_lem_15176 <;>
    have h_step_hyp_4112 : nat_deg_exists_lem v 1 = 0 := (sum_iff_lem_56 v one_ne_zero).2 (map_one v)
  · have hz : t j * (mvpolyPolyDef_476 f s a t (some j) (.inr (some (.inl j))) /
        absDef_554 s a t (.inr (some (.inl j)))) = t j * (t j - 1)⁻¹ := by
      simp [mvpolyPolyDef_476, absDef_554]
    have h_step_hyp_30152 : nat_deg_exists_lem v (t j) = 0 := by
      have := (core_arithmetic_eq_lem_19856 v one_ne_zero h_val_eq_hyp_8 (h_step_hyp_4112 ▸ h1.2.1)).2
      rwa [add_sub_cancel, h_step_hyp_4112] at this
    rw [hz, ideal_log_eq_of_fin_place_lem w (mul_ne_zero matrix_linear_exists_lem_1318 (inv_ne_zero h_val_eq_hyp_8)),
      artin_galois_ne_zero_lem_4 v matrix_linear_exists_lem_1318 (inv_ne_zero h_val_eq_hyp_8), artin_galois_eq_lem_9850, h_step_hyp_30152]
    have hc : convex_measure_eq_lem_1400 v (t j) (a * t j) = nat_deg_exists_lem v (t j - 1) := by
      simp only [convex_measure_eq_lem_1400, max_def]; split_ifs <;> omega
    rw [hc]; push_cast; ring
  · have hz : t j * (mvpolyPolyDef_476 f s a t (some j) (.inr (some (.inr j))) /
        absDef_554 s a t (.inr (some (.inr j)))) = (a * t j) * (a * t j - 1)⁻¹ := by
      simp [mvpolyPolyDef_476, absDef_554]; ring
    have h_step_hyp_30152 : nat_deg_exists_lem v (a * t j) = 0 := by
      have := (core_arithmetic_eq_lem_19856 v one_ne_zero h_ne_zero_hyp_1360 (h_step_hyp_4112 ▸ h2.2)).2
      rwa [add_sub_cancel, h_step_hyp_4112] at this
    rw [hz, ideal_log_eq_of_fin_place_lem w (mul_ne_zero h_ne_zero_hyp_1240 (inv_ne_zero h_ne_zero_hyp_1360)),
      artin_galois_ne_zero_lem_4 v h_ne_zero_hyp_1240 (inv_ne_zero h_ne_zero_hyp_1360), artin_galois_eq_lem_9850, h_step_hyp_30152]
    have hc : convex_measure_eq_lem_1400 v (t j) (a * t j) = nat_deg_exists_lem v (a * t j - 1) := by
      have := h2.2
      simp only [hw, true_and, not_and, not_le] at h1
      simp only [convex_measure_eq_lem_1400, max_def]; split_ifs <;> omega
    rw [hc]; push_cast; ring
  · have hz : t j * (mvpolyPolyDef_476 f s a t (some j) (.inl (some j)) / absDef_554 s a t (.inl (some j))) = 1 := by
      simp [mvpolyPolyDef_476, absDef_554, matrix_linear_exists_lem_1318]
    have hc : convex_measure_eq_lem_1400 v (t j) (a * t j) = 0 := by
      simp only [hw, true_and, not_and, not_le, not_lt] at h1 h2
      simp only [convex_measure_eq_lem_1400, max_def]; split_ifs <;> omega
    rw [hz, hc, map_one, Real.log_one]; simp

open Classical in
private theorem ideal_val_exists_of_mvpoly_poly_lem [NumberField K] (f : MvPolynomial (Fin 2) ℤ) {s a : K} {t : Fin k → K}
    (hs : s ≠ 0) (ha : a ≠ 0) (ht : ∀ j, t j ≠ 0 ∧ t j ≠ 1 ∧ a * t j ≠ 1) (Q : Finset (HeightOneSpectrum (𝓞 K)))
    (w : FinitePlace K) (hw : w.maximalIdeal ∈ Q) :
    (((∑ j, convex_measure_eq_lem_1400 (w.maximalIdeal.valuation K) (t j) (a * t j)) -
      if w.maximalIdeal.valuation K s ≠ 1 ∨ ∃ j, w.maximalIdeal.valuation K (t j) ≠ 1 ∨
        convex_measure_eq_lem_1400 (w.maximalIdeal.valuation K) (t j) (a * t j) ≠ 0 then 1 else 0 : ℤ) : ℝ) * logNorm w.maximalIdeal ≤
      ∑ j, Real.log (w (t j * (mvpolyPolyDef_476 f s a t (some j) (artinGaloisDef_1526 Q a t w.maximalIdeal (some j)) /
        absDef_554 s a t (artinGaloisDef_1526 Q a t w.maximalIdeal (some j))))) -
      if ∃ i, w (absDef_554 s a t (artinGaloisDef_1526 Q a t w.maximalIdeal i)) ≠ 1 then
        Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0 := by
  rw [Finset.sum_congr rfl fun j _ => ideal_log_eq_of_mvpoly_poly_lem f ha ht Q w hw j, ← Finset.sum_mul]
  have hL : 0 ≤ logNorm w.maximalIdeal := Real.log_natCast_nonneg _
  have hind : (if ∃ i, w (absDef_554 s a t (artinGaloisDef_1526 Q a t w.maximalIdeal i)) ≠ 1 then
      Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) ≤
      ((if w.maximalIdeal.valuation K s ≠ 1 ∨ ∃ j, w.maximalIdeal.valuation K (t j) ≠ 1 ∨
        convex_measure_eq_lem_1400 (w.maximalIdeal.valuation K) (t j) (a * t j) ≠ 0 then 1 else 0 : ℤ) : ℝ) *
        logNorm w.maximalIdeal := by
    split_ifs with hex hδ
    · simp [logNorm]
    · exfalso
      refine hδ ?_
      obtain ⟨i, hi⟩ := hex
      rcases i with _ | j
      · exact Or.inl fun h => hi (witt_subspace_eq_of_fin_place_ideal_lem_10 w hs h)
      · refine Or.inr ⟨j, ?_⟩
        simp only [artinGaloisDef_1526] at hi
        split_ifs at hi with h1 h2
        · exact Or.inr (ne_of_gt (lt_of_lt_of_le h1.2.1 (le_max_of_le_right (le_max_left _ _))))
        · exact Or.inr (ne_of_gt (lt_of_lt_of_le h2.2 (le_max_of_le_right (le_max_right _ _))))
        · exact Or.inl fun h => hi (witt_subspace_eq_of_fin_place_ideal_lem_10 w (ht j).1 h)
    · simp only [Int.cast_one, one_mul]; exact hL
    · simp
  push_cast at hind ⊢
  rw [sub_mul]
  linarith

open Classical in
private theorem ideal_log_exists_of_mvpoly_poly_lem [NumberField K] (f : MvPolynomial (Fin 2) ℤ) {s a : K} {t : Fin k → K}
    (hs : s ≠ 0) (ht : ∀ j, t j ≠ 0) (Q : Finset (HeightOneSpectrum (𝓞 K))) (w : FinitePlace K)
    (hw : w.maximalIdeal ∉ Q) (hs1 : w.maximalIdeal.valuation K s = 1)
    (core_arithmetic_eq_lem_1284 : ∀ j, w.maximalIdeal.valuation K (t j) = 1) :
    ∑ j, Real.log (w (t j * (mvpolyPolyDef_476 f s a t (some j) (artinGaloisDef_1526 Q a t w.maximalIdeal (some j)) /
        absDef_554 s a t (artinGaloisDef_1526 Q a t w.maximalIdeal (some j))))) -
      (if ∃ i, w (absDef_554 s a t (artinGaloisDef_1526 Q a t w.maximalIdeal i)) ≠ 1 then
        Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) = 0 := by
  have hI : ∀ j, artinGaloisDef_1526 Q a t w.maximalIdeal (some j) = .inl (some j) := fun j => by simp [artinGaloisDef_1526, hw]
  have hex : ¬ ∃ i, w (absDef_554 s a t (artinGaloisDef_1526 Q a t w.maximalIdeal i)) ≠ 1 := by
    rintro ⟨i, hi⟩
    rcases i with _ | j
    · exact hi (witt_subspace_eq_of_fin_place_ideal_lem_10 w hs hs1)
    · rw [hI j] at hi
      exact hi (witt_subspace_eq_of_fin_place_ideal_lem_10 w (ht j) (core_arithmetic_eq_lem_1284 j))
  simp only [hex, ↓reduceIte, sub_zero]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [hI j]
  simp [mvpolyPolyDef_476, absDef_554, ht j]

private theorem witt_subspace_prop_of_prime_spectrum_lem_6 [NumberField K] (Q : Finset (HeightOneSpectrum (𝓞 K))) (a : K) (t : Fin k → K)
    (p : HeightOneSpectrum (𝓞 K)) : IsFrame (artinGaloisDef_1526 Q a t p) := by
  refine ⟨rfl, fun j => ?_⟩
  simp only [artinGaloisDef_1526]
  split_ifs <;> simp

private theorem witt_subspace_eq_lem_732 : IsFrame (k := k) Sum.inl := ⟨rfl, fun _ => .inl rfl⟩

theorem card_le_lem_194 : IsArtinGaloisEqPred1472 := by
  intro sizes G frames g k f hg hf K _ _ hK s a t core_arithmetic_eq_zero_lem_46 hf1 hs ha ht
  classical
  have hcard : Fintype.card (Option (Fin k) ⊕ Option (Fin k ⊕ Fin k)) ≤ g := by
    simp only [Fintype.card_sum, Fintype.card_option, Fintype.card_fin]
    omega
  obtain h | h := frames g (Option (Fin k)) (Option (Fin k ⊕ Fin k)) (mvpolyPolyDef_204 f) hcard
    (witt_subspace_prop_of_mvpoly_poly_lem_244 sizes hf hg) K hK (absDef_554 s a t) (mvpolyPolyDef_476 f s a t) (witt_subspace_prop_of_mvpoly_poly_lem_358 core_arithmetic_eq_zero_lem_46 hf1)
  · exact .inl h
  right
  intro Q hQ
  set x := absDef_554 s a t
  set v := mvpolyPolyDef_476 f s a t
  have htne : ∀ j, t j ≠ 0 := fun j => (ht j).1
  have mvpoly_poly_tot_deg_le_lem_206 : ∏ j, t j ≠ 0 := prod_ne_zero_iff.2 fun j _ => htne j
  set P : K := (s * ∏ j, t j)⁻¹ with h_step_hyp_50862
  have hP : P ≠ 0 := inv_ne_zero (mul_ne_zero hs mvpoly_poly_tot_deg_le_lem_206)
  set z : (Option (Fin k) → Option (Fin k) ⊕ Option (Fin k ⊕ Fin k)) → Fin k → K :=
    fun I j => t j * (v (some j) (I (some j)) / x (I (some j)))
  have h_step_hyp_5298 : ∀ I, IsFrame I → matrixDetDef_4 x v I = P * ∏ j, z I j := by
    intro I hI
    rw [matrix_det_mem_lem_16 f s a t hI, h_step_hyp_50862, prod_mul_distrib]
    field_simp
    rfl
  have hz : ∀ I, IsFrame I → ∀ j, z I j ≠ 0 := fun I hI j =>
    mul_ne_zero (htne j) (witt_subspace_ne_zero_of_mvpoly_poly_lem_4 f ha ht hI j)
  have h_step_hyp_47934 : ∀ I, IsFrame I → matrixDetDef_4 x v I ≠ 0 := fun I hI => by
    rw [h_step_hyp_5298 I hI]
    exact mul_ne_zero hP (prod_ne_zero_iff.2 fun j _ => hz I hI j)
  have key := h (fun _ => Sum.inl) (fun w => artinGaloisDef_1526 Q a t w.maximalIdeal) (fun _ => h_step_hyp_47934 _ witt_subspace_eq_lem_732)
    (fun w => h_step_hyp_47934 _ (witt_subspace_prop_of_prime_spectrum_lem_6 Q a t w.maximalIdeal))
  have hsum : ∑ l, logHeight₁ (x l) = abelian_heights_le_lem_32 s a t := by
    simp only [x, Fintype.sum_sum_type, Fintype.sum_option, absDef_554, Option.elim, abelian_heights_le_lem_32, sum_add_distrib]
    ring
  rw [hsum] at key
  refine le_trans ?_ (key.trans_eq (by ring))
  have hinf : matrixDetDef_4 x v Sum.inl = P := by
    rw [h_step_hyp_5298 _ witt_subspace_eq_lem_732]
    refine (mul_eq_left₀ hP).2 (prod_eq_one fun j _ => ?_)
    simp only [z, v, x, mvpolyPolyDef_476, absDef_554, Option.elim, ite_true]
    field_simp [htne j]
  set Y : FinitePlace K → ℝ := fun w =>
    (∑ j, Real.log (w (z (artinGaloisDef_1526 Q a t w.maximalIdeal) j))) -
      @ite ℝ (∃ i, w (x (artinGaloisDef_1526 Q a t w.maximalIdeal i)) ≠ 1) (Classical.propDecidable _)
        (Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) 0 with hY
  have hfin : ∀ w : FinitePlace K, Real.log (w (matrixDetDef_4 x v (artinGaloisDef_1526 Q a t w.maximalIdeal))) -
      @ite ℝ (∃ i, w (x (artinGaloisDef_1526 Q a t w.maximalIdeal i)) ≠ 1) (Classical.propDecidable _)
        (Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) 0 = Real.log (w P) + Y w := by
    intro w
    have hI := witt_subspace_prop_of_prime_spectrum_lem_6 Q a t w.maximalIdeal
    rw [h_step_hyp_5298 _ hI, map_mul, map_prod, Real.log_mul ((FinitePlace.pos_iff).2 hP).ne'
      (prod_ne_zero_iff.2 fun j _ => ((FinitePlace.pos_iff).2 (hz _ hI j)).ne'),
      Real.log_prod fun j _ => ((FinitePlace.pos_iff).2 (hz _ hI j)).ne', hY]
    ring
  have h_supp_subset_hyp_24 : Function.support Y ⊆ (Q.image FinitePlace.mk : Set (FinitePlace K)) := by
    intro w hw
    by_contra hn
    have h_step_hyp_52394 : w.maximalIdeal ∉ Q := fun hm => hn (by
      rw [coe_image]; exact ⟨_, hm, FinitePlace.mk_maximalIdeal w⟩)
    obtain ⟨hs1, core_arithmetic_eq_lem_1284⟩ := hQ _ h_step_hyp_52394
    exact hw ((congrArg₂ _ rfl (by split_ifs <;> rfl)).trans (ideal_log_exists_of_mvpoly_poly_lem f hs htne Q w h_step_hyp_52394 hs1 core_arithmetic_eq_lem_1284))
  have h_fin_place_log_eq_hyp_14 : (Function.support fun w : FinitePlace K => Real.log (w P)).Finite := by
    refine (FinitePlace.hasFiniteMulSupport hP).subset fun w hw => ?_
    intro h1
    exact hw (by simp only [h1, Real.log_one])
  unfold Arithmetic2.V.infPlaceFinPlaceDef_4
  beta_reduce
  rw [hinf, finsum_congr hfin, finsum_add_distrib h_fin_place_log_eq_hyp_14 ((Q.image FinitePlace.mk).finite_toSet.subset h_supp_subset_hyp_24),
    ← add_assoc, fin_place_log_eq_zero_of_inf_place_lem_4 hP, zero_add, finsum_eq_sum_of_support_subset Y h_supp_subset_hyp_24,
    sum_image fun p _ q _ h => FinitePlace.mk_eq_iff.1 h]
  refine sum_le_sum fun p hp => ?_
  have := ideal_val_exists_of_mvpoly_poly_lem f hs ha ht Q (FinitePlace.mk p) (by rwa [FinitePlace.maximalIdeal_mk])
  simp only [FinitePlace.maximalIdeal_mk] at this
  refine this.trans_eq ?_
  simp only [hY, FinitePlace.maximalIdeal_mk]
  exact congrArg₂ _ rfl (by split_ifs <;> rfl)

end Corollaries.WittSubspaceNs746
