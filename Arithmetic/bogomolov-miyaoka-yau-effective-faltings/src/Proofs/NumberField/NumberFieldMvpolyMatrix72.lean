import Proofs.NumberField.NumberFieldMvpolyFinrank77
import Proofs.NumberField.NumberFieldMvpolyRingHom10

noncomputable section
namespace aux_sym_5167.aux_sym_10058
open NumberField Module MvPolynomial Finset AuxNs1055

variable {r k : ℕ}

private def AuxNs5134 (I : Finset (Fin (r * k))) : Prop := finsetDef_252 (k := k) (auxDef_153 I) = I

private instance : DecidablePred (AuxNs5134 (r := r) (k := k)) := fun _ => decEq _ _

private theorem AuxNs5134.eq {I I' : Finset (Fin (r * k))} (hI : AuxNs5134 I) (hI' : AuxNs5134 I')
    (h : auxDef_153 I = auxDef_153 I') : I = I' :=
  hI.symm.trans ((congrArg (finsetDef_252 (k := k)) h).trans hI')

private theorem aux_le_lem_9557 {m : ℕ} (hm : m ≤ k) (I : finsetCardDef_41 m (r * k)) (i : Fin r) :
    auxDef_153 I.1 i ≤ k := by
  have h1 := Finsupp.le_degree i (auxDef_153 I.1)
  rw [card_eq_of_finset_lem_12] at h1
  have := I.2.2
  omega

private theorem card_eq_lem_41 {μ : Fin r →₀ ℕ} (hμ : ∀ i, μ i ≤ k) :
    (finsetDef_252 (k := k) μ).card = μ.degree := by
  rw [← card_eq_of_finset_lem_12, aux_eq_lem_8718 hμ]

private def matrixDef_65 {R : Type} [CommRing R] (m : ℕ) :
    Matrix (finsetCardDef_41 m (r * k)) (finsetCardDef_41 m (r * k)) R := fun I I' =>
  if AuxNs5134 I.1 then (if auxDef_153 I'.1 = auxDef_153 I.1 then 1 else 0) else if I' = I then 1 else 0

private theorem det_eq_lem_62 {R : Type} [CommRing R] (m : ℕ) :
    (matrixDef_65 (R := R) (r := r) (k := k) m).det = 1 := by
  have hz : ∀ I : finsetCardDef_41 m (r * k), ¬AuxNs5134 I.1 → ∀ I' : finsetCardDef_41 m (r * k), AuxNs5134 I'.1 →
      matrixDef_65 (R := R) m I I' = 0 := by
    intro I hI I' hI'
    unfold matrixDef_65
    rw [if_neg hI, if_neg]
    rintro rfl
    exact hI hI'
  rw [Matrix.twoBlockTriangular_det _ (fun I => AuxNs5134 I.1) hz]
  have h1 : Matrix.toSquareBlockProp (matrixDef_65 (R := R) (r := r) (k := k) m)
      (fun I => AuxNs5134 I.1) = 1 := by
    ext I I'
    rw [Matrix.toSquareBlockProp, Matrix.toBlock_apply, Matrix.one_apply]
    unfold matrixDef_65
    rw [if_pos I.2]
    by_cases h : I = I'
    · subst h
      simp
    · rw [if_neg h, if_neg]
      intro ht
      exact h (Subtype.ext (Subtype.ext (AuxNs5134.eq I.2 I'.2 ht.symm)))
  have h2 : Matrix.toSquareBlockProp (matrixDef_65 (R := R) (r := r) (k := k) m)
      (fun I => ¬AuxNs5134 I.1) = 1 := by
    ext I I'
    rw [Matrix.toSquareBlockProp, Matrix.toBlock_apply, Matrix.one_apply]
    unfold matrixDef_65
    rw [if_neg I.2]
    by_cases h : I = I'
    · subst h
      simp
    · rw [if_neg h, if_neg fun h' => h (Subtype.ext h'.symm)]
  rw [h1, h2, Matrix.det_one, Matrix.det_one, mul_one]

private def cardDef_73 (m : ℕ) (I : finsetCardDef_41 m (r * k)) : ℕ :=
  (if AuxNs5134 I.1 then m else 0) + I.1.card

private def cardDef_71 (m : ℕ) (I : finsetCardDef_41 m (r * k)) : ℕ :=
  (Fintype.equivFin (finsetCardDef_41 m (r * k)) I : ℕ) + Fintype.card (finsetCardDef_41 m (r * k)) * cardDef_73 m I

private theorem aux_lt_lem_576 {m : ℕ} {I I' : finsetCardDef_41 m (r * k)}
    (h : cardDef_73 m I < cardDef_73 m I') : cardDef_71 m I < cardDef_71 m I' := by
  have h1 := (Fintype.equivFin (finsetCardDef_41 m (r * k)) I).2
  have h2 := Nat.mul_le_mul_left (Fintype.card (finsetCardDef_41 m (r * k))) (Nat.succ_le_of_lt h)
  rw [Nat.succ_eq_add_one, mul_add, mul_one] at h2
  unfold cardDef_71
  omega

private theorem aux_le_lem_484 {m : ℕ} {I I' : finsetCardDef_41 m (r * k)}
    (h : cardDef_71 m I < cardDef_71 m I') : cardDef_73 m I ≤ cardDef_73 m I' :=
  not_lt.1 fun hc => absurd h (not_lt.2 (aux_lt_lem_576 hc).le)

private theorem aux_injective_lem_25 {m : ℕ} :
    Function.Injective (cardDef_71 (r := r) (k := k) m) := by
  have hN : ∀ I : finsetCardDef_41 m (r * k), cardDef_71 m I % Fintype.card (finsetCardDef_41 m (r * k)) =
      (Fintype.equivFin (finsetCardDef_41 m (r * k)) I : ℕ) := fun I => by
    rw [cardDef_71, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (Fintype.equivFin _ I).2]
  intro I I' h
  exact (Fintype.equivFin _).injective (Fin.ext (by rw [← hN, ← hN, h]))

private theorem card_lt_lem_15 {m : ℕ} {I : finsetCardDef_41 m (r * k)} (hI : ¬AuxNs5134 I.1) :
    cardDef_71 m I < Fintype.card (finsetCardDef_41 m (r * k)) * m := by
  have h1 := (Fintype.equivFin (finsetCardDef_41 m (r * k)) I).2
  have h2 : Fintype.card (finsetCardDef_41 m (r * k)) * (I.1.card + 1) ≤
      Fintype.card (finsetCardDef_41 m (r * k)) * m := Nat.mul_le_mul_left _ I.2.2
  rw [mul_add, mul_one] at h2
  unfold cardDef_71 cardDef_73
  rw [if_neg hI, zero_add]
  omega

private theorem card_le_lem_364 {m : ℕ} {I : finsetCardDef_41 m (r * k)} (hI : AuxNs5134 I.1) :
    Fintype.card (finsetCardDef_41 m (r * k)) * m ≤ cardDef_71 m I := by
  have h := Nat.mul_le_mul_left (Fintype.card (finsetCardDef_41 m (r * k))) (Nat.le_add_right m I.1.card)
  unfold cardDef_71 cardDef_73
  rw [if_pos hI]
  omega

private theorem card_le_lem_413 {m : ℕ} {I I' : finsetCardDef_41 m (r * k)} (hI : AuxNs5134 I.1)
    (h : cardDef_71 m I < cardDef_71 m I') : AuxNs5134 I'.1 ∧ I.1.card ≤ I'.1.card := by
  have hl := aux_le_lem_484 h
  unfold cardDef_73 at hl
  rw [if_pos hI] at hl
  by_cases hI' : AuxNs5134 I'.1
  · rw [if_pos hI'] at hl
    exact ⟨hI', by omega⟩
  · rw [if_neg hI'] at hl
    have := I'.2.2
    omega

private theorem card_le_lem_319 {m : ℕ} {I I' : finsetCardDef_41 m (r * k)} (hI : ¬AuxNs5134 I.1)
    (hI' : ¬AuxNs5134 I'.1) (h : cardDef_71 m I < cardDef_71 m I') : I.1.card ≤ I'.1.card := by
  have hl := aux_le_lem_484 h
  unfold cardDef_73 at hl
  rwa [if_neg hI, if_neg hI', zero_add, zero_add] at hl

private theorem eq_of_finset_lem_136 (J a : Finset (Fin (r * k))) (x : ℤ) :
    monomial (auxDef_153 J) (if J = a then x else 0) = if J = a then monomial (auxDef_153 a) x else 0 := by
  split_ifs with h
  · rw [h]
  · exact map_zero _

private def finsetDef_445 (I I₀ : Finset (Fin (r * k))) : Finset (Fin (r * k)) → ℤ :=
  fun J => (if J = I then 1 else 0) - (if J = I₀ then 1 else 0)

private theorem eq_zero_of_finset_lem_41 {I I₀ : Finset (Fin (r * k))} (h : auxDef_153 I₀ = auxDef_153 I) :
    AuxNs1351 (finsetDef_445 I I₀) = 0 := by
  simp only [AuxNs1351, finsetDef_445, map_sub, sum_sub_distrib, eq_of_finset_lem_136, sum_ite_eq',
    mem_univ, ite_true, h, sub_self]

private theorem of_finset_lem_271 {F : Type} [Field F] (s : Fin r → 𝓞 F)
    (I I₀ I' : Finset (Fin (r * k))) :
    auxDef_3598 s (finsetDef_445 I I₀) I' =
      auxDef_10582 (fun j : Fin (r * k) => s (finProdFinEquiv.symm j).1) I' I -
        auxDef_10582 (fun j : Fin (r * k) => s (finProdFinEquiv.symm j).1) I' I₀ := by
  simp only [auxDef_3598, finsetDef_445, Int.cast_sub, sub_mul, sum_sub_distrib]
  congr 1 <;> simp [apply_ite (Int.cast : ℤ → 𝓞 F)]

private theorem eq_of_finset_lem_150 {F : Type} [Field F] (s : Fin r → 𝓞 F)
    (I I' : Finset (Fin (r * k))) :
    auxDef_3598 s (fun J => if J = I then 1 else 0) I' =
      auxDef_10582 (fun j : Fin (r * k) => s (finProdFinEquiv.symm j).1) I' I := by
  simp [auxDef_3598, apply_ite (Int.cast : ℤ → 𝓞 F)]

private theorem eq_of_finset_lem_370 {R : Type} [CommRing R] {n : ℕ} (x : Fin n → R)
    (I : Finset (Fin n)) : auxDef_10582 x I I = 1 := by
  simp [auxDef_10582]

private theorem eq_zero_of_finset_lem_62 {R : Type} [CommRing R] {n : ℕ} (x : Fin n → R)
    {I J : Finset (Fin n)} (h : ¬I ⊆ J) : auxDef_10582 x I J = 0 := by
  simp [auxDef_10582, h]

private def mvpolyFinsetCoeffDef_4 (P : MvPolynomial (Fin r) ℤ) : Finset (Fin (r * k)) → ℤ :=
  fun J => ∑ α ∈ P.support, if J = finsetDef_252 α then P.coeff α else 0

private theorem eq_of_mvpoly_lem_40 {P : MvPolynomial (Fin r) ℤ}
    (hP : ∀ α ∈ P.support, ∀ i, α i ≤ k) :
    AuxNs1351 (mvpolyFinsetCoeffDef_4 (k := k) P) = P := by
  simp only [AuxNs1351, mvpolyFinsetCoeffDef_4, map_sum, eq_of_finset_lem_136]
  rw [sum_comm]
  simp only [sum_ite_eq', mem_univ, ite_true]
  conv_rhs => rw [← support_sum_monomial_coeff P]
  exact sum_congr rfl fun α hα => by rw [aux_eq_lem_8718 (hP α hα)]

private theorem of_mvpoly_exp_lem {P : MvPolynomial (Fin r) ℤ}
    (hP : ∀ α ∈ P.support, ∀ i, α i ≤ k) {ℓ B : ℝ} (hB : 0 ≤ B)
    (hle : ∀ μ : Fin r →₀ ℕ, |((P.coeff μ : ℤ) : ℝ)| * Real.exp (ℓ * μ.degree) ≤ B) :
    AuxNs4017 ℓ (mvpolyFinsetCoeffDef_4 (k := k) P) B := by
  intro J
  by_cases h : ∃ α ∈ P.support, J = finsetDef_252 α
  · obtain ⟨α, hα, rfl⟩ := h
    have aux_sym_1515 : mvpolyFinsetCoeffDef_4 (k := k) P (finsetDef_252 α) = P.coeff α := by
      rw [mvpolyFinsetCoeffDef_4, sum_eq_single α]
      · simp
      · intro β hβ aux_sym_8036
        rw [ite_eq_right]
        intro heq
        apply aux_sym_8036
        rw [← aux_eq_lem_8718 (k := k) (hP β hβ), ← heq, aux_eq_lem_8718 (hP α hα)]
      · intro hα'
        exact absurd hα hα'
    rw [aux_sym_1515, card_eq_lem_41 (hP α hα)]
    exact hle α
  · have aux_sym_1515 : mvpolyFinsetCoeffDef_4 (k := k) P J = 0 :=
      sum_eq_zero fun α hα => ite_eq_right fun h' => h ⟨α, hα, h'⟩
    rw [aux_sym_1515, Int.cast_zero, abs_zero, zero_mul]
    exact hB

private theorem aux_eq_lem_14359 {F : Type} [Field F] (s : Fin r → 𝓞 F)
    (P : MvPolynomial (Fin r) ℤ) : constantCoeff (aux_sym_6628 s P) = aeval s P := by
  unfold aux_sym_6628
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p n hp => rw [map_mul, map_mul, map_mul, hp]; simp

section AuxNs5246
variable {F : Type} [Field F]

private theorem sum_eq_of_finset_lem_79 {m : ℕ} (s : Fin r → 𝓞 F) (c : Finset (Fin (r * k)) → ℤ)
    {I : finsetCardDef_41 m (r * k)} (hI : AuxNs5134 I.1) :
    matrixFinsetSumDef_2 (fun j : Fin (r * k) => s (finProdFinEquiv.symm j).1) (matrixDef_65 m) I c =
      ∑ I' : finsetCardDef_41 m (r * k), if auxDef_153 I'.1 = auxDef_153 I.1 then auxDef_3598 s c I'.1 else 0 := by
  unfold matrixFinsetSumDef_2 matrixDef_65
  simp only [hI, ite_true, ite_mul, one_mul, zero_mul]
  rfl

private theorem coeff_of_finset_lem {m : ℕ} (s : Fin r → 𝓞 F) (c : Finset (Fin (r * k)) → ℤ)
    {I : finsetCardDef_41 m (r * k)} (hI : AuxNs5134 I.1) :
    matrixFinsetSumDef_2 (fun j : Fin (r * k) => s (finProdFinEquiv.symm j).1) (matrixDef_65 m) I c =
      (aux_sym_6628 s (AuxNs1351 c)).coeff (auxDef_153 I.1) := by
  rw [sum_eq_of_finset_lem_79 s c hI, sum_eq_of_finset_lem_71, coeff_sum]
  simp only [coeff_monomial]
  rw [← Fintype.sum_subtype_add_sum_subtype
    (fun I' : Finset (Fin (r * k)) => 1 ≤ I'.card ∧ I'.card < m)]
  have hz : ∑ I' : {I' : Finset (Fin (r * k)) // ¬(1 ≤ I'.card ∧ I'.card < m)},
      (if auxDef_153 I'.1 = auxDef_153 I.1 then auxDef_3598 s c I'.1 else 0) = 0 := by
    refine sum_eq_zero fun I' _ => if_neg fun h => I'.2 ?_
    have h1 := card_eq_of_finset_lem_12 (k := k) I'.1
    rw [h, card_eq_of_finset_lem_12] at h1
    rw [← h1]
    exact I.2
  rw [hz, add_zero]

private theorem of_finset_lem_352 {m : ℕ} (s : Fin r → 𝓞 F) (c : Finset (Fin (r * k)) → ℤ)
    {I : finsetCardDef_41 m (r * k)} (hI : ¬AuxNs5134 I.1) :
    matrixFinsetSumDef_2 (fun j : Fin (r * k) => s (finProdFinEquiv.symm j).1) (matrixDef_65 m) I c =
      auxDef_3598 s c I.1 := by
  unfold matrixFinsetSumDef_2 matrixDef_65
  simp only [hI, ite_false, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]
  rfl

private theorem eq_of_card_lem_36 {m : ℕ} (s : Fin r → 𝓞 F) {I I' : finsetCardDef_41 m (r * k)}
    (hI : AuxNs5134 I.1) (hI' : AuxNs5134 I'.1) (hc : I.1.card ≤ I'.1.card) :
    matrixFinsetSumDef_2 (fun j : Fin (r * k) => s (finProdFinEquiv.symm j).1) (matrixDef_65 m) I'
      (fun J => if J = I.1 then 1 else 0) = if I' = I then 1 else 0 := by
  rw [sum_eq_of_finset_lem_79 s _ hI', sum_eq_single I]
  · simp only [eq_of_finset_lem_150, eq_of_finset_lem_370]
    by_cases h : I' = I
    · rw [if_pos h, if_pos (congrArg (fun I : finsetCardDef_41 m (r * k) => auxDef_153 I.1) h).symm]
    · rw [if_neg h, if_neg]
      intro ht
      exact h (Subtype.ext (AuxNs5134.eq hI' hI ht.symm))
  · intro b _ hb
    by_cases ht : auxDef_153 b.1 = auxDef_153 I'.1
    swap
    · rw [if_neg ht]
    rw [if_pos ht, eq_of_finset_lem_150, eq_zero_of_finset_lem_62]
    intro hs
    have h1 := card_eq_of_finset_lem_12 (k := k) b.1
    rw [ht, card_eq_of_finset_lem_12] at h1
    exact hb (Subtype.ext (eq_of_subset_of_card_le hs (hc.trans h1.le)))
  · intro h
    exact absurd (mem_univ I) h

end AuxNs5246

theorem aux_sym_8128 : auxDef_10151 := by
  intro F _ _ r m k s ℓ H T hm aux_sym_1068 aux_sym_10493
  refine ⟨{
    g := matrixDef_65 m
    unit := by rw [det_eq_lem_62]; exact isUnit_one
    adapted := ?_
    rank := cardDef_71 m
    rank_inj := aux_injective_lem_25
    cut := Fintype.card (finsetCardDef_41 m (r * k)) * m
    shift := ?_
    flat := ?_ }⟩
  · intro I I' h
    unfold matrixDef_65 at h
    by_cases hI : AuxNs5134 I.1
    · rw [if_pos hI] at h
      by_cases ht : auxDef_153 I'.1 = auxDef_153 I.1
      · rw [← card_eq_of_finset_lem_12 (k := k) I'.1, ht, card_eq_of_finset_lem_12]
      · exact absurd (if_neg ht) h
    · rw [if_neg hI] at h
      by_cases he : I' = I
      · rw [he]
      · exact absurd (if_neg he) h
  · intro I
    by_cases hI : AuxNs5134 I.1
    · refine ⟨fun J => if J = I.1 then 1 else 0,
        fun h => absurd h (not_lt.2 (card_le_lem_364 hI)), ?_, ?_, ?_⟩
      · rw [eq_of_card_lem_36 s hI hI le_rfl, if_pos rfl]
      · intro I' hlt
        obtain ⟨hI', hc⟩ := card_le_lem_413 hI hlt
        rw [eq_of_card_lem_36 s hI hI' hc, if_neg]
        rintro rfl
        exact lt_irrefl _ hlt
      · intro J
        dsimp only
        by_cases aux_sym_5952 : J = I.1
        · rw [if_pos aux_sym_5952, if_pos (congrArg Finset.card aux_sym_5952)]
          simp
        · rw [if_neg aux_sym_5952, abs_zero]
          split_ifs <;> norm_num
    · have h_step_7797 : auxDef_153 (finsetDef_252 (k := k) (auxDef_153 I.1)) = auxDef_153 I.1 :=
        aux_eq_lem_8718 (aux_le_lem_9557 aux_sym_1068 I)
      have aux_sym_8036 : I.1 ≠ finsetDef_252 (auxDef_153 I.1) := fun h => hI h.symm
      have hcard : (finsetDef_252 (k := k) (auxDef_153 I.1)).card = I.1.card := by
        rw [← card_eq_of_finset_lem_12, h_step_7797, card_eq_of_finset_lem_12]
      have h_step_55373 : AuxNs5134 (finsetDef_252 (k := k) (auxDef_153 I.1)) := by
        unfold AuxNs5134
        rw [h_step_7797]
      have aux_sym_1515 : aux_sym_42 (fun j : Fin (r * k) => s (finProdFinEquiv.symm j).1)
          (finsetDef_445 I.1 (finsetDef_252 (auxDef_153 I.1))) = 0 := by
        rw [aeval_eq_of_finset_lem_4, eq_zero_of_finset_lem_41 h_step_7797, map_zero]
      refine ⟨finsetDef_445 I.1 (finsetDef_252 (auxDef_153 I.1)), fun _ => aux_sym_1515, ?_, ?_, ?_⟩
      · rw [of_finset_lem_352 s _ hI, of_finset_lem_271, eq_of_finset_lem_370,
          eq_zero_of_finset_lem_62 _ (fun hs => aux_sym_8036 (eq_of_subset_of_card_le hs hcard.le)), sub_zero]
      · intro I' hlt
        by_cases hI' : AuxNs5134 I'.1
        · rw [coeff_of_finset_lem s _ hI', eq_zero_of_finset_lem_41 h_step_7797]
          simp [aux_sym_6628]
        · have hc := card_le_lem_319 hI hI' hlt
          rw [of_finset_lem_352 s _ hI', of_finset_lem_271, eq_zero_of_finset_lem_62,
            eq_zero_of_finset_lem_62, sub_zero]
          · intro hs
            exact hI' ((eq_of_subset_of_card_le hs (hcard.le.trans hc)) ▸ h_step_55373)
          · intro hs
            have : I' = I := Subtype.ext (eq_of_subset_of_card_le hs hc)
            subst this
            exact lt_irrefl _ hlt
      · intro J
        by_cases h1 : J = I.1
        · subst h1
          rw [finsetDef_445, if_pos rfl, if_neg aux_sym_8036, if_pos rfl]
          norm_num
        · by_cases h2 : J = finsetDef_252 (auxDef_153 I.1)
          · subst h2
            rw [finsetDef_445, if_neg h1, if_pos rfl, if_pos hcard]
            norm_num
          · rw [finsetDef_445, if_neg h1, if_neg h2, sub_self, abs_zero]
            split_ifs <;> norm_num
  · intro x hx
    obtain ⟨P, hP, hle⟩ := aux_sym_10493 x hx
    have h_step_13890 : ∀ α ∈ P.support, ∀ i, α i ≤ k := fun α hα i => degreeOf_le_iff.1 (hle.1 i) α hα
    have hdiag := eq_of_mvpoly_lem_40 h_step_13890
    have hB : 0 ≤ Real.exp T * house (x : F) + Real.exp H :=
      add_nonneg (mul_nonneg (Real.exp_pos _).le (house_nonneg _)) (Real.exp_pos _).le
    refine ⟨mvpolyFinsetCoeffDef_4 P, ?_, ?_, of_mvpoly_exp_lem h_step_13890 hB hle.2⟩
    · rw [aeval_eq_of_finset_lem_4, hdiag, ← aux_eq_lem_14359, constantCoeff_eq,
        hP 0 (by rw [(Finsupp.degree_eq_zero_iff 0).2 rfl]; exact hm), coeff_zero_C]
    · intro I h_step_26491
      have hI : AuxNs5134 I.1 := by
        by_contra h
        exact absurd h_step_26491 (not_le.2 (card_lt_lem_15 h))
      rw [coeff_of_finset_lem s _ hI, hdiag, hP _ (by rw [card_eq_of_finset_lem_12]; exact I.2.2), coeff_C, if_neg]
      intro h
      have h2 := card_eq_of_finset_lem_12 (k := k) I.1
      rw [← h, (Finsupp.degree_eq_zero_iff 0).2 rfl] at h2
      have := I.2.1
      omega

theorem aux_lem_8634 : auxDef_10151 := aux_sym_8128

end aux_sym_5167.aux_sym_10058
