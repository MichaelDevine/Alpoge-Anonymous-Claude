module
public import Proofs.Integration.IntegralNumberFieldPlace3
public import Proofs.Valuation.ValuationExpFinsetEq

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs4405
open Finset NumberField IsDedekindDomain Height Module MvPolynomial aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs1934

variable {K : Type} [Field K] {k : ℕ}

private def aux_sym_10585 (s a : K) (t : Fin k → K) : Option (Fin k) ⊕ Option (Fin k ⊕ Fin k) → K
  | .inl o => o.elim s t
  | .inr none => a
  | .inr (some (.inl j)) => t j - 1
  | .inr (some (.inr j)) => a * t j - 1

private def aux_sym_5338 (k : ℕ) : Fin 2 → Option (Fin k) ⊕ Option (Fin k ⊕ Fin k) := ![.inl none, .inr none]

private def mvpolyOptionDef_7 (f : MvPolynomial (Fin 2) ℤ) :
    Option (Fin k ⊕ Fin k) → MvPolynomial (Option (Fin k) ⊕ Option (Fin k ⊕ Fin k)) ℤ
  | none => rename (aux_sym_5338 k) f
  | some (.inl j) => X (.inr (some (.inl j))) - X (.inl (some j)) + 1
  | some (.inr j) => X (.inr (some (.inr j))) - X (.inr none) * X (.inl (some j)) + 1

private def AuxNs336 (f : MvPolynomial (Fin 2) ℤ) (s a : K) : K :=
  -aeval ![s, a] (pderiv 0 f) / aeval ![s, a] (pderiv 1 f)

private def aux_sym_3616 (f : MvPolynomial (Fin 2) ℤ) (s a : K) (t : Fin k → K) :
    Option (Fin k) → Option (Fin k) ⊕ Option (Fin k ⊕ Fin k) → K
  | i, .inl o => if i = o then 1 else 0
  | i, .inr none => if i = none then AuxNs336 f s a else 0
  | i, .inr (some (.inl j)) => if i = some j then 1 else 0
  | i, .inr (some (.inr j)) => t j * (if i = none then AuxNs336 f s a else 0) + a * if i = some j then 1 else 0

private def AuxNs564 (I : Option (Fin k) → Option (Fin k) ⊕ Option (Fin k ⊕ Fin k)) : Prop :=
  I none = .inl none ∧ ∀ j, I (some j) = .inl (some j) ∨ I (some j) = .inr (some (.inl j)) ∨
    I (some j) = .inr (some (.inr j))

open Classical in
private def auxDef_13346 [NumberField K] (Q : Finset (HeightOneSpectrum (𝓞 K))) (a : K) (t : Fin k → K)
    (p : HeightOneSpectrum (𝓞 K)) : Option (Fin k) → Option (Fin k) ⊕ Option (Fin k ⊕ Fin k)
  | none => .inl none
  | some j =>
    if p ∈ Q ∧ 0 < aux_sym_61 (p.valuation K) (t j - 1) ∧ aux_sym_61 (p.valuation K) (a * t j - 1) ≤ aux_sym_61 (p.valuation K) (t j - 1)
    then .inr (some (.inl j))
    else if p ∈ Q ∧ 0 < aux_sym_61 (p.valuation K) (a * t j - 1) then .inr (some (.inr j)) else .inl (some j)

private theorem aux_injective_lem_56 : Function.Injective (aux_sym_5338 k) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [aux_sym_5338]

private theorem aux_eq_lem_7143 (s a : K) (t : Fin k → K) : aux_sym_10585 s a t ∘ aux_sym_5338 k = ![s, a] := by
  funext i
  fin_cases i <;> rfl

private theorem mvpoly_aeval_eq_of_option_lem (f : MvPolynomial (Fin 2) ℤ) (s a : K) (t : Fin k → K)
    (l : Option (Fin k) ⊕ Option (Fin k ⊕ Fin k)) :
    aeval (aux_sym_10585 s a t) (pderiv l (rename (aux_sym_5338 k) f)) =
      if l = .inl none then aeval ![s, a] (pderiv 0 f) else
        if l = .inr none then aeval ![s, a] (pderiv 1 f) else 0 := by
  by_cases h0 : l = .inl none
  · subst h0
    simp only [↓reduceIte]
    rw [show (Sum.inl none : Option (Fin k) ⊕ Option (Fin k ⊕ Fin k)) = aux_sym_5338 k 0 from rfl,
      pderiv_rename aux_injective_lem_56, aeval_rename, aux_eq_lem_7143]
  by_cases h1 : l = .inr none
  · subst h1
    simp only [reduceCtorEq, ↓reduceIte]
    rw [show (Sum.inr none : Option (Fin k) ⊕ Option (Fin k ⊕ Fin k)) = aux_sym_5338 k 1 from rfl,
      pderiv_rename aux_injective_lem_56, aeval_rename, aux_eq_lem_7143]
  simp only [h0, h1, ↓reduceIte]
  rw [pderiv_eq_zero_of_notMem_vars, map_zero]
  intro hl
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (vars_rename _ f hl)
  fin_cases i
  · exact h0 rfl
  · exact h1 rfl

private theorem of_mvpoly_aeval_lem_33 {f : MvPolynomial (Fin 2) ℤ} {s a : K} {t : Fin k → K} (hf : aeval ![s, a] f = 0)
    (hf' : aeval ![s, a] (pderiv 1 f) ≠ 0) :
    AuxNs332 (mvpolyOptionDef_7 f) (aux_sym_10585 s a t) (aux_sym_3616 f s a t) := by
  refine ⟨?_, ?_, fun _ _ => rfl, ?_⟩
  · rintro (_ | _ | _)
    · simp only [mvpolyOptionDef_7]
      rw [aeval_rename, aux_eq_lem_7143, hf]
    all_goals simp [mvpolyOptionDef_7, aux_sym_10585]
  · let e := Equiv.optionEquivSumPUnit.{0} (Fin k ⊕ Fin k)
    let M := Matrix.of fun i j : Option (Fin k ⊕ Fin k) =>
      aeval (aux_sym_10585 s a t) (pderiv (.inr j) (mvpolyOptionDef_7 f i))
    have hM : Matrix.reindex e e M = Matrix.fromBlocks 1 (Matrix.of fun i (_ : PUnit) => M (some i) none) 0
        (Matrix.of fun _ _ => aeval ![s, a] (pderiv 1 f)) := by
      ext (i | i) (j | j)
      · rcases i with i | i <;> rcases j with j | j <;>
          simp [e, M, mvpolyOptionDef_7, Matrix.one_apply, Pi.single_apply]
      · simp [e, M]
      · simp [e, M, mvpolyOptionDef_7, mvpoly_aeval_eq_of_option_lem]
      · simp [e, M, mvpolyOptionDef_7, mvpoly_aeval_eq_of_option_lem]
    change M.det ≠ 0
    rw [← Matrix.det_reindex_self e, hM, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul, Matrix.det_unique]
    exact hf'
  · rintro i (_ | j | j)
    · simp only [mvpolyOptionDef_7, mvpoly_aeval_eq_of_option_lem]
      simp [Fintype.sum_sum_type, aux_sym_3616]
      split_ifs
      · rw [AuxNs336, div_mul_cancel₀ _ hf', add_neg_cancel]
      · simp
    · simp [mvpolyOptionDef_7, aux_sym_3616, Fintype.sum_sum_type, Pi.single_apply]
    · simp [mvpolyOptionDef_7, aux_sym_3616, Fintype.sum_sum_type, Pi.single_apply]
      rcases i with _ | i
      · simp [aux_sym_10585, mul_comm]
      · by_cases h : j = i
        · subst h
          simp [aux_sym_10585]
        · simp [h, Ne.symm h]

private theorem of_mvpoly_option_lem_21 (sizes : AuxNs3435) {g : ℕ} {f : MvPolynomial (Fin 2) ℤ} (hf : aux_sym_388 g f)
    (hg : 3 * k + 2 ≤ g) (i : Option (Fin k ⊕ Fin k)) : aux_sym_388 g (mvpolyOptionDef_7 (k := k) f i) := by
  let V := Option (Fin k) ⊕ Option (Fin k ⊕ Fin k)
  have mono : ∀ {m n : ℕ} {P : MvPolynomial V ℤ}, m ≤ n → aux_sym_388 m P → aux_sym_388 n P :=
    fun h => (sizes V V _ _ _ 0).1 h
  have hX : ∀ l : V, aux_sym_388 1 (X l : MvPolynomial V ℤ) := (sizes V V 0 0 0 0).2.2.1
  have aux_sym_3753 : ∀ m, aux_sym_388 m (1 : MvPolynomial V ℤ) := fun m => by
    simpa using (sizes V V m 0 0 0).2.2.2.1 1 (by simpa using Nat.one_le_two_pow)
  have hneg : ∀ {m} {P : MvPolynomial V ℤ}, aux_sym_388 m P → aux_sym_388 m (-P) := fun h => (sizes V V _ 0 _ 0).2.2.2.2.1 h
  have aux_sym_1264 : ∀ {m} {P Q : MvPolynomial V ℤ}, aux_sym_388 m P → aux_sym_388 m Q → aux_sym_388 (m + 1) (P + Q) :=
    fun h h' => (sizes V V _ 0 _ _).2.2.2.2.2.1 h h'
  have hmul : ∀ {m n} {P Q : MvPolynomial V ℤ}, aux_sym_388 m P → aux_sym_388 n Q → aux_sym_388 (m + n) (P * Q) :=
    fun h h' => (sizes V V _ _ _ _).2.2.2.2.2.2.1 h h'
  rcases i with _ | j | j
  · exact (sizes (Fin 2) V g g f f).2.2.2.2.2.2.2.2.2.1 hf _
  · have hk : 0 < k := j.pos
    simp only [mvpolyOptionDef_7, sub_eq_add_neg]
    exact mono (by omega) (aux_sym_1264 (aux_sym_1264 (hX _) (hneg (hX _))) (aux_sym_3753 2))
  · have hk : 0 < k := j.pos
    simp only [mvpolyOptionDef_7, sub_eq_add_neg]
    exact mono (by omega) (aux_sym_1264 (aux_sym_1264 (mono (by norm_num) (hX _)) (hneg (hmul (hX _) (hX _)))) (aux_sym_3753 3))

private theorem det_prod_eq_of_matrix_lem_6 {R : Type} [CommRing R] (M : Matrix (Option (Fin k)) (Option (Fin k)) R)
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

private theorem aux_lem_12252 (f : MvPolynomial (Fin 2) ℤ) (s a : K) (t : Fin k → K)
    {I : Option (Fin k) → Option (Fin k) ⊕ Option (Fin k ⊕ Fin k)} (hI : AuxNs564 I) :
    matrixDetDef_2 (aux_sym_10585 s a t) (aux_sym_3616 f s a t) I =
      s⁻¹ * ∏ j, aux_sym_3616 f s a t (some j) (I (some j)) / aux_sym_10585 s a t (I (some j)) := by
  obtain ⟨hI0, hI⟩ := hI
  rw [matrixDetDef_2, det_prod_eq_of_matrix_lem_6]
  · simp [hI0, aux_sym_3616, aux_sym_10585]
  · intro i
    simp [hI0, aux_sym_3616]
  · intro i j hij
    have hij' : (some i : Option (Fin k)) ≠ some j := by simpa using hij
    rcases hI j with h | h | h <;> simp [h, aux_sym_3616, hij']

private theorem ne_zero_of_mvpoly_option_lem (f : MvPolynomial (Fin 2) ℤ) {s a : K} {t : Fin k → K} (ha : a ≠ 0)
    (ht : ∀ j, t j ≠ 0 ∧ t j ≠ 1 ∧ a * t j ≠ 1) {I : Option (Fin k) → Option (Fin k) ⊕ Option (Fin k ⊕ Fin k)}
    (hI : AuxNs564 I) (j : Fin k) : aux_sym_3616 f s a t (some j) (I (some j)) / aux_sym_10585 s a t (I (some j)) ≠ 0 := by
  obtain ⟨h0, h1, h2⟩ := ht j
  rcases hI.2 j with h | h | h <;> simp [h, aux_sym_3616, aux_sym_10585, ha, h0, sub_ne_zero.2 h1, sub_ne_zero.2 h2]

private theorem log_eq_of_number_field_place_lem_2 [NumberField K] (w : FinitePlace K) {y : K} (hy : y ≠ 0) :
    Real.log (w y) = -(aux_sym_61 (w.maximalIdeal.valuation K) y : ℝ) * aux_sym_4393 w.maximalIdeal := by
  have aux_sym_6589 : w.maximalIdeal.valuation K y ≠ 0 := (Valuation.ne_zero_iff _).2 hy
  rw [← FinitePlace.norm_embedding_eq, FinitePlace.norm_embedding', WithZeroMulInt.toNNReal_neg_apply _ aux_sym_6589,
    NNReal.coe_zpow, Real.log_zpow, NNReal.coe_natCast, aux_sym_61, Int.cast_neg, neg_neg, aux_sym_4393, WithZero.toAdd_unzero_eq_log aux_sym_6589]

private theorem place_log_eq_zero_lem_2 [NumberField K] {x : K} (hx : x ≠ 0) :
    ∑ v : InfinitePlace K, v.mult * Real.log (v x) + ∑ᶠ w : FinitePlace K, Real.log (w x) = 0 := by
  have h := prod_abs_eq_one hx
  have aux_sym_5417 := congrArg Real.log h
  rw [Real.log_mul (left_ne_zero_of_mul_eq_one h) (right_ne_zero_of_mul_eq_one h), Real.log_one,
    Real.log_prod fun v _ => pow_ne_zero _ (InfinitePlace.pos_iff.2 hx).ne',
    Real.log_finprod fun w => FinitePlace.pos_iff.2 hx] at aux_sym_5417
  simpa [Real.log_pow] using aux_sym_5417

private theorem eq_of_number_field_place_lem_17 [NumberField K] (w : FinitePlace K) {y : K} (hy : y ≠ 0)
    (h : w.maximalIdeal.valuation K y = 1) : w y = 1 := by
  have aux_sym_5417 := log_eq_of_number_field_place_lem_2 w hy
  rw [(aux_iff_lem_1393 _ hy).2 h] at aux_sym_5417
  simp only [Int.cast_zero, neg_zero, zero_mul] at aux_sym_5417
  exact Real.eq_one_of_pos_of_log_eq_zero (FinitePlace.pos_iff.2 hy) aux_sym_5417

private theorem log_of_number_field_place_lem [NumberField K] (f : MvPolynomial (Fin 2) ℤ) {s a : K} {t : Fin k → K}
    (ha : a ≠ 0) (ht : ∀ j, t j ≠ 0 ∧ t j ≠ 1 ∧ a * t j ≠ 1) (Q : Finset (HeightOneSpectrum (𝓞 K)))
    (w : FinitePlace K) (hw : w.maximalIdeal ∈ Q) (j : Fin k) :
    Real.log (w (t j * (aux_sym_3616 f s a t (some j) (auxDef_13346 Q a t w.maximalIdeal (some j)) /
        aux_sym_10585 s a t (auxDef_13346 Q a t w.maximalIdeal (some j))))) =
      (aux_sym_2126 (w.maximalIdeal.valuation K) (t j) (a * t j) : ℝ) * aux_sym_4393 w.maximalIdeal := by
  obtain ⟨aux_sym_9449, aux_sym_799, aux_sym_3487⟩ := ht j
  have h_step_46994 : t j - 1 ≠ 0 := sub_ne_zero.2 aux_sym_799
  have h_step_37606 : a * t j - 1 ≠ 0 := sub_ne_zero.2 aux_sym_3487
  have h_step_34558 : a * t j ≠ 0 := mul_ne_zero ha aux_sym_9449
  simp only [auxDef_13346]
  split_ifs with h1 h2 <;> set v := w.maximalIdeal.valuation K with aux_sym_6589 <;>
    have h_step_3624 : aux_sym_61 v 1 = 0 := (aux_iff_lem_1393 v one_ne_zero).2 (map_one v)
  · have hz : t j * (aux_sym_3616 f s a t (some j) (.inr (some (.inl j))) /
        aux_sym_10585 s a t (.inr (some (.inl j)))) = t j * (t j - 1)⁻¹ := by
      simp [aux_sym_3616, aux_sym_10585]
    have h_step_26621 : aux_sym_61 v (t j) = 0 := by
      have := (aux_lem_25731 v one_ne_zero h_step_46994 (h_step_3624 ▸ h1.2.1)).2
      rwa [add_sub_cancel, h_step_3624] at this
    rw [hz, log_eq_of_number_field_place_lem_2 w (mul_ne_zero aux_sym_9449 (inv_ne_zero h_step_46994)),
      aux_lem_136 v aux_sym_9449 (inv_ne_zero h_step_46994), aux_eq_lem_15486, h_step_26621]
    have hc : aux_sym_2126 v (t j) (a * t j) = aux_sym_61 v (t j - 1) := by
      simp only [aux_sym_2126, max_def]; split_ifs <;> omega
    rw [hc]; push_cast; ring
  · have hz : t j * (aux_sym_3616 f s a t (some j) (.inr (some (.inr j))) /
        aux_sym_10585 s a t (.inr (some (.inr j)))) = (a * t j) * (a * t j - 1)⁻¹ := by
      simp [aux_sym_3616, aux_sym_10585]; ring
    have h_step_26621 : aux_sym_61 v (a * t j) = 0 := by
      have := (aux_lem_25731 v one_ne_zero h_step_37606 (h_step_3624 ▸ h2.2)).2
      rwa [add_sub_cancel, h_step_3624] at this
    rw [hz, log_eq_of_number_field_place_lem_2 w (mul_ne_zero h_step_34558 (inv_ne_zero h_step_37606)),
      aux_lem_136 v h_step_34558 (inv_ne_zero h_step_37606), aux_eq_lem_15486, h_step_26621]
    have hc : aux_sym_2126 v (t j) (a * t j) = aux_sym_61 v (a * t j - 1) := by
      have := h2.2
      simp only [hw, true_and, not_and, not_le] at h1
      simp only [aux_sym_2126, max_def]; split_ifs <;> omega
    rw [hc]; push_cast; ring
  · have hz : t j * (aux_sym_3616 f s a t (some j) (.inl (some j)) / aux_sym_10585 s a t (.inl (some j))) = 1 := by
      simp [aux_sym_3616, aux_sym_10585, aux_sym_9449]
    have hc : aux_sym_2126 v (t j) (a * t j) = 0 := by
      simp only [hw, true_and, not_and, not_le, not_lt] at h1 h2
      simp only [aux_sym_2126, max_def]; split_ifs <;> omega
    rw [hz, hc, map_one, Real.log_one]; simp

open Classical in
private theorem ideal_log_ne_zero_of_number_field_lem [NumberField K] (f : MvPolynomial (Fin 2) ℤ) {s a : K} {t : Fin k → K}
    (hs : s ≠ 0) (ha : a ≠ 0) (ht : ∀ j, t j ≠ 0 ∧ t j ≠ 1 ∧ a * t j ≠ 1) (Q : Finset (HeightOneSpectrum (𝓞 K)))
    (w : FinitePlace K) (hw : w.maximalIdeal ∈ Q) :
    (((∑ j, aux_sym_2126 (w.maximalIdeal.valuation K) (t j) (a * t j)) -
      if w.maximalIdeal.valuation K s ≠ 1 ∨ ∃ j, w.maximalIdeal.valuation K (t j) ≠ 1 ∨
        aux_sym_2126 (w.maximalIdeal.valuation K) (t j) (a * t j) ≠ 0 then 1 else 0 : ℤ) : ℝ) * aux_sym_4393 w.maximalIdeal ≤
      ∑ j, Real.log (w (t j * (aux_sym_3616 f s a t (some j) (auxDef_13346 Q a t w.maximalIdeal (some j)) /
        aux_sym_10585 s a t (auxDef_13346 Q a t w.maximalIdeal (some j))))) -
      if ∃ i, w (aux_sym_10585 s a t (auxDef_13346 Q a t w.maximalIdeal i)) ≠ 1 then
        Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0 := by
  rw [Finset.sum_congr rfl fun j _ => log_of_number_field_place_lem f ha ht Q w hw j, ← Finset.sum_mul]
  have hL : 0 ≤ aux_sym_4393 w.maximalIdeal := Real.log_natCast_nonneg _
  have hind : (if ∃ i, w (aux_sym_10585 s a t (auxDef_13346 Q a t w.maximalIdeal i)) ≠ 1 then
      Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) ≤
      ((if w.maximalIdeal.valuation K s ≠ 1 ∨ ∃ j, w.maximalIdeal.valuation K (t j) ≠ 1 ∨
        aux_sym_2126 (w.maximalIdeal.valuation K) (t j) (a * t j) ≠ 0 then 1 else 0 : ℤ) : ℝ) *
        aux_sym_4393 w.maximalIdeal := by
    split_ifs with hex hδ
    · simp [aux_sym_4393]
    · exfalso
      refine hδ ?_
      obtain ⟨i, hi⟩ := hex
      rcases i with _ | j
      · exact Or.inl fun h => hi (eq_of_number_field_place_lem_17 w hs h)
      · refine Or.inr ⟨j, ?_⟩
        simp only [auxDef_13346] at hi
        split_ifs at hi with h1 h2
        · exact Or.inr (ne_of_gt (lt_of_lt_of_le h1.2.1 (le_max_of_le_right (le_max_left _ _))))
        · exact Or.inr (ne_of_gt (lt_of_lt_of_le h2.2 (le_max_of_le_right (le_max_right _ _))))
        · exact Or.inl fun h => hi (eq_of_number_field_place_lem_17 w (ht j).1 h)
    · simp only [Int.cast_one, one_mul]; exact hL
    · simp
  push_cast at hind ⊢
  rw [sub_mul]
  linarith

open Classical in
private theorem ideal_log_eq_zero_of_number_field_lem_2 [NumberField K] (f : MvPolynomial (Fin 2) ℤ) {s a : K} {t : Fin k → K}
    (hs : s ≠ 0) (ht : ∀ j, t j ≠ 0) (Q : Finset (HeightOneSpectrum (𝓞 K))) (w : FinitePlace K)
    (hw : w.maximalIdeal ∉ Q) (hs1 : w.maximalIdeal.valuation K s = 1)
    (aux_sym_799 : ∀ j, w.maximalIdeal.valuation K (t j) = 1) :
    ∑ j, Real.log (w (t j * (aux_sym_3616 f s a t (some j) (auxDef_13346 Q a t w.maximalIdeal (some j)) /
        aux_sym_10585 s a t (auxDef_13346 Q a t w.maximalIdeal (some j))))) -
      (if ∃ i, w (aux_sym_10585 s a t (auxDef_13346 Q a t w.maximalIdeal i)) ≠ 1 then
        Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) = 0 := by
  have hI : ∀ j, auxDef_13346 Q a t w.maximalIdeal (some j) = .inl (some j) := fun j => by simp [auxDef_13346, hw]
  have hex : ¬ ∃ i, w (aux_sym_10585 s a t (auxDef_13346 Q a t w.maximalIdeal i)) ≠ 1 := by
    rintro ⟨i, hi⟩
    rcases i with _ | j
    · exact hi (eq_of_number_field_place_lem_17 w hs hs1)
    · rw [hI j] at hi
      exact hi (eq_of_number_field_place_lem_17 w (ht j) (aux_sym_799 j))
  simp only [hex, ↓reduceIte, sub_zero]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [hI j]
  simp [aux_sym_3616, aux_sym_10585, ht j]

private theorem of_number_field_finset_lem_6 [NumberField K] (Q : Finset (HeightOneSpectrum (𝓞 K))) (a : K) (t : Fin k → K)
    (p : HeightOneSpectrum (𝓞 K)) : AuxNs564 (auxDef_13346 Q a t p) := by
  refine ⟨rfl, fun j => ?_⟩
  simp only [auxDef_13346]
  split_ifs <;> simp

private theorem aux_lem_7097 : AuxNs564 (k := k) Sum.inl := ⟨rfl, fun _ => .inl rfl⟩

theorem aux_sym_1881 : auxDef_9602 := by
  intro sizes G frames g k f hg hf K _ _ hK s a t aux_sym_706 hf1 hs ha ht
  classical
  have hcard : Fintype.card (Option (Fin k) ⊕ Option (Fin k ⊕ Fin k)) ≤ g := by
    simp only [Fintype.card_sum, Fintype.card_option, Fintype.card_fin]
    omega
  obtain h | h := frames g (Option (Fin k)) (Option (Fin k ⊕ Fin k)) (mvpolyOptionDef_7 f) hcard
    (of_mvpoly_option_lem_21 sizes hf hg) K hK (aux_sym_10585 s a t) (aux_sym_3616 f s a t) (of_mvpoly_aeval_lem_33 aux_sym_706 hf1)
  · exact .inl h
  right
  intro Q hQ
  set x := aux_sym_10585 s a t
  set v := aux_sym_3616 f s a t
  have htne : ∀ j, t j ≠ 0 := fun j => (ht j).1
  have aux_sym_8200 : ∏ j, t j ≠ 0 := prod_ne_zero_iff.2 fun j _ => htne j
  set P : K := (s * ∏ j, t j)⁻¹ with h_step_45036
  have hP : P ≠ 0 := inv_ne_zero (mul_ne_zero hs aux_sym_8200)
  set z : (Option (Fin k) → Option (Fin k) ⊕ Option (Fin k ⊕ Fin k)) → Fin k → K :=
    fun I j => t j * (v (some j) (I (some j)) / x (I (some j)))
  have h_step_4656 : ∀ I, AuxNs564 I → matrixDetDef_2 x v I = P * ∏ j, z I j := by
    intro I hI
    rw [aux_lem_12252 f s a t hI, h_step_45036, prod_mul_distrib]
    field_simp
    rfl
  have hz : ∀ I, AuxNs564 I → ∀ j, z I j ≠ 0 := fun I hI j =>
    mul_ne_zero (htne j) (ne_zero_of_mvpoly_option_lem f ha ht hI j)
  have h_step_42397 : ∀ I, AuxNs564 I → matrixDetDef_2 x v I ≠ 0 := fun I hI => by
    rw [h_step_4656 I hI]
    exact mul_ne_zero hP (prod_ne_zero_iff.2 fun j _ => hz I hI j)
  have key := h (fun _ => Sum.inl) (fun w => auxDef_13346 Q a t w.maximalIdeal) (fun _ => h_step_42397 _ aux_lem_7097)
    (fun w => h_step_42397 _ (of_number_field_finset_lem_6 Q a t w.maximalIdeal))
  have hsum : ∑ l, logHeight₁ (x l) = aux_decl_469 s a t := by
    simp only [x, Fintype.sum_sum_type, Fintype.sum_option, aux_sym_10585, Option.elim, aux_decl_469, sum_add_distrib]
    ring
  rw [hsum] at key
  refine le_trans ?_ (key.trans_eq (by ring))
  have hinf : matrixDetDef_2 x v Sum.inl = P := by
    rw [h_step_4656 _ aux_lem_7097]
    refine (mul_eq_left₀ hP).2 (prod_eq_one fun j _ => ?_)
    simp only [z, v, x, aux_sym_3616, aux_sym_10585, Option.elim, ite_true]
    field_simp [htne j]
  set Y : FinitePlace K → ℝ := fun w =>
    (∑ j, Real.log (w (z (auxDef_13346 Q a t w.maximalIdeal) j))) -
      @ite ℝ (∃ i, w (x (auxDef_13346 Q a t w.maximalIdeal i)) ≠ 1) (Classical.propDecidable _)
        (Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) 0 with hY
  have hfin : ∀ w : FinitePlace K, Real.log (w (matrixDetDef_2 x v (auxDef_13346 Q a t w.maximalIdeal))) -
      @ite ℝ (∃ i, w (x (auxDef_13346 Q a t w.maximalIdeal i)) ≠ 1) (Classical.propDecidable _)
        (Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) 0 = Real.log (w P) + Y w := by
    intro w
    have hI := of_number_field_finset_lem_6 Q a t w.maximalIdeal
    rw [h_step_4656 _ hI, map_mul, map_prod, Real.log_mul ((FinitePlace.pos_iff).2 hP).ne'
      (prod_ne_zero_iff.2 fun j _ => ((FinitePlace.pos_iff).2 (hz _ hI j)).ne'),
      Real.log_prod fun j _ => ((FinitePlace.pos_iff).2 (hz _ hI j)).ne', hY]
    ring
  have h_step_42139 : Function.support Y ⊆ (Q.image FinitePlace.mk : Set (FinitePlace K)) := by
    intro w hw
    by_contra hn
    have h_step_46369 : w.maximalIdeal ∉ Q := fun hm => hn (by
      rw [coe_image]; exact ⟨_, hm, FinitePlace.mk_maximalIdeal w⟩)
    obtain ⟨hs1, aux_sym_799⟩ := hQ _ h_step_46369
    exact hw ((congrArg₂ _ rfl (by split_ifs <;> rfl)).trans (ideal_log_eq_zero_of_number_field_lem_2 f hs htne Q w h_step_46369 hs1 aux_sym_799))
  have h_step_30981 : (Function.support fun w : FinitePlace K => Real.log (w P)).Finite := by
    refine (FinitePlace.hasFiniteMulSupport hP).subset fun w hw => ?_
    intro h1
    exact hw (by simp only [h1, Real.log_one])
  unfold aux_sym_5167.V.aux_sym_5267
  beta_reduce
  rw [hinf, finsum_congr hfin, finsum_add_distrib h_step_30981 ((Q.image FinitePlace.mk).finite_toSet.subset h_step_42139),
    ← add_assoc, place_log_eq_zero_lem_2 hP, zero_add, finsum_eq_sum_of_support_subset Y h_step_42139,
    sum_image fun p _ q _ h => FinitePlace.mk_eq_iff.1 h]
  refine sum_le_sum fun p hp => ?_
  have := ideal_log_ne_zero_of_number_field_lem f hs ha ht Q (FinitePlace.mk p) (by rwa [FinitePlace.maximalIdeal_mk])
  simp only [FinitePlace.maximalIdeal_mk] at this
  refine this.trans_eq ?_
  simp only [hY, FinitePlace.maximalIdeal_mk]
  exact congrArg₂ _ rfl (by split_ifs <;> rfl)

end AuxNs3019.AuxNs4405
