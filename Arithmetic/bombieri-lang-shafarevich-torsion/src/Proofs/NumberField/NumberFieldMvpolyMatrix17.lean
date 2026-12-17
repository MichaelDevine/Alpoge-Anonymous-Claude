import Proofs.NumberField.NumberFieldPlaceMvpoly17
import Proofs.NumberField.NumberFieldMvpolyRingHom3

noncomputable section
namespace aux_sym_5167.aux_sym_10058
open NumberField Module MvPolynomial Finset AuxNs1055

variable {r k : ℕ}

private def AuxNs5134 (I : Finset (Fin (r * k))) : Prop := finsetDef_252 (k := k) (auxDef_153 I) = I

private instance : DecidablePred (AuxNs5134 (r := r) (k := k)) := fun _ => decEq _ _

private theorem aux_le_lem_6071 {m : ℕ} (hm : m ≤ k) {μ : Fin r →₀ ℕ} (h : μ ∈ aux_decl_961 r m)
    (i : Fin r) : μ i ≤ k :=
  ((Finsupp.le_degree i μ).trans_lt (aux_iff_lem_274.1 h).2).le.trans hm

private theorem card_eq_lem_41 {μ : Fin r →₀ ℕ} (hμ : ∀ i, μ i ≤ k) :
    (finsetDef_252 (k := k) μ).card = μ.degree := by
  rw [← card_eq_of_finset_lem_12, aux_eq_lem_8718 hμ]

private theorem aux_lem_22922 {μ : Fin r →₀ ℕ} (hμ : ∀ i, μ i ≤ k) :
    AuxNs5134 (finsetDef_252 (k := k) μ) := by
  unfold AuxNs5134
  rw [aux_eq_lem_8718 hμ]

private def auxDef_9036 {m : ℕ} (hm : m ≤ k) :
    {I : finsetCardDef_41 m (r * k) // AuxNs5134 I.1} ≃ {μ // μ ∈ aux_decl_961 r m} where
  toFun I := ⟨auxDef_153 I.1.1, aux_mem_lem_1335 I.1⟩
  invFun μ := ⟨⟨finsetDef_252 μ.1, by
    rw [card_eq_lem_41 (aux_le_lem_6071 hm μ.2)]
    exact aux_iff_lem_274.1 μ.2⟩, aux_lem_22922 (aux_le_lem_6071 hm μ.2)⟩
  left_inv I := Subtype.ext (Subtype.ext I.2)
  right_inv μ := Subtype.ext (aux_eq_lem_8718 (aux_le_lem_6071 hm μ.2))

private def matrixDef_65 {R : Type} [CommRing R] (m : ℕ) (Φ : Fin r → MvPolynomial (Fin r) R) :
    Matrix (finsetCardDef_41 m (r * k)) (finsetCardDef_41 m (r * k)) R := fun I I' =>
  if AuxNs5134 I.1 then mvpolyCoeffAevalDef_6 Φ (auxDef_153 I.1) (auxDef_153 I'.1) else if I' = I then 1 else 0

private theorem det_of_mvpoly_lem {R : Type} [CommRing R] {m : ℕ} (hm : m ≤ k)
    {Φ G : Fin r → MvPolynomial (Fin r) R} (h : mvpolyAevalDef_61 m Φ G) :
    IsUnit (matrixDef_65 (k := k) m Φ).det := by
  have hΦ : ∀ i, constantCoeff (Φ i) = 0 := fun i => (h.1 i).1
  have hG : ∀ i, constantCoeff (G i) = 0 := fun i => (h.1 i).2
  rw [Matrix.twoBlockTriangular_det _ (fun I => AuxNs5134 I.1) (fun I hI I' hI' => by
    simp only [matrixDef_65, ite_eq_right hI]
    rw [ite_eq_right]
    rintro rfl
    exact hI hI')]
  have hoff :
      Matrix.toSquareBlockProp (matrixDef_65 (k := k) m Φ) (fun I => ¬AuxNs5134 I.1) = 1 := by
    ext I I'
    rw [Matrix.toSquareBlockProp, Matrix.toBlock_apply, Matrix.one_apply]
    unfold matrixDef_65
    rw [ite_eq_right I.2]
    by_cases h_step_41930 : I = I'
    · subst h_step_41930
      simp
    · rw [ite_eq_right h_step_41930, ite_eq_right (fun h => h_step_41930 (Subtype.ext h.symm))]
  let A : Matrix {μ // μ ∈ aux_decl_961 r m} {μ // μ ∈ aux_decl_961 r m} R := fun μ ν =>
    mvpolyCoeffAevalDef_6 Φ μ.1 ν.1
  let B : Matrix {μ // μ ∈ aux_decl_961 r m} {μ // μ ∈ aux_decl_961 r m} R := fun μ ν =>
    mvpolyCoeffAevalDef_6 G μ.1 ν.1
  have h_step_35130 : Matrix.toSquareBlockProp (matrixDef_65 (k := k) m Φ) (fun I => AuxNs5134 I.1) =
      A.submatrix (auxDef_9036 hm) (auxDef_9036 hm) := by
    ext I I'
    rw [Matrix.toSquareBlockProp, Matrix.toBlock_apply]
    unfold matrixDef_65
    rw [ite_eq_left I.2]
    rfl
  have hAB : A * B = 1 := by
    ext μ ν
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hT : constantCoeff (aeval G (monomial ν.1 (1 : R))) = 0 := by
      rw [constantCoeff_eq]
      exact aeval_of_mvpoly_lem_35 hG ν.1 0 (by
        rw [map_zero]
        exact (aux_iff_lem_274.1 ν.2).1)
    have hcoeff := (h.2 (monomial ν.1 1)).1 μ.1 (aux_iff_lem_274.1 μ.2).2
    rw [coeff_aeval_eq_of_mvpoly_lem_25 hΦ hT (aux_iff_lem_274.1 μ.2).2, coeff_monomial, ← sum_coe_sort (aux_decl_961 r m)]
      at hcoeff
    have hsum : ∑ x, A μ x * B x ν =
        ∑ x : {x // x ∈ aux_decl_961 r m},
          (aeval G (monomial ν.1 (1 : R))).coeff x.1 * mvpolyCoeffAevalDef_6 Φ μ.1 x.1 :=
      sum_congr rfl fun x _ => mul_comm _ _
    rw [hsum, hcoeff]
    simp only [Subtype.ext_iff, eq_comm]
  rw [hoff, Matrix.det_one, mul_one, h_step_35130, Matrix.det_submatrix_equiv_self]
  exact Matrix.isUnit_det_of_right_inverse hAB

private def cardDef_71 {m : ℕ} (ρ : (Fin r →₀ ℕ) → ℕ) (I : finsetCardDef_41 m (r * k)) : ℕ :=
  if AuxNs5134 I.1 then m * Fintype.card (finsetCardDef_41 m (r * k)) + ρ (auxDef_153 I.1)
  else
    (Fintype.equivFin (finsetCardDef_41 m (r * k)) I : ℕ) + Fintype.card (finsetCardDef_41 m (r * k)) * I.1.card

private theorem card_lt_lem_11 {m : ℕ} (ρ : (Fin r →₀ ℕ) → ℕ) {I : finsetCardDef_41 m (r * k)}
    (hI : ¬AuxNs5134 I.1) : cardDef_71 ρ I < m * Fintype.card (finsetCardDef_41 m (r * k)) := by
  simp only [cardDef_71, ite_eq_right hI]
  have h1 := (Fintype.equivFin (finsetCardDef_41 m (r * k)) I).2
  have h2 : Fintype.card (finsetCardDef_41 m (r * k)) * (I.1.card + 1) ≤
      Fintype.card (finsetCardDef_41 m (r * k)) * m := Nat.mul_le_mul_left _ I.2.2
  rw [mul_add, mul_one] at h2
  rw [mul_comm m]
  omega

private theorem card_le_lem_113 {m : ℕ} (ρ : (Fin r →₀ ℕ) → ℕ) {I : finsetCardDef_41 m (r * k)}
    (hI : AuxNs5134 I.1) : m * Fintype.card (finsetCardDef_41 m (r * k)) ≤ cardDef_71 ρ I := by
  simp only [cardDef_71, ite_eq_left hI]
  omega

private theorem lt_of_card_lem {m : ℕ} (ρ : (Fin r →₀ ℕ) → ℕ)
    {I I' : finsetCardDef_41 m (r * k)} (hI : ¬AuxNs5134 I.1) (hI' : ¬AuxNs5134 I'.1)
    (h : I.1.card < I'.1.card) :
    cardDef_71 ρ I < cardDef_71 ρ I' := by
  simp only [cardDef_71, ite_eq_right hI, ite_eq_right hI']
  have h1 := (Fintype.equivFin (finsetCardDef_41 m (r * k)) I).2
  have h2 := Nat.mul_le_mul_left (Fintype.card (finsetCardDef_41 m (r * k))) (Nat.succ_le_of_lt h)
  rw [Nat.succ_eq_add_one, mul_add, mul_one] at h2
  omega

private theorem card_le_lem_319 {m : ℕ} (ρ : (Fin r →₀ ℕ) → ℕ)
    {I I' : finsetCardDef_41 m (r * k)} (hI : ¬AuxNs5134 I.1) (hI' : ¬AuxNs5134 I'.1)
    (h : cardDef_71 ρ I < cardDef_71 ρ I') :
    I.1.card ≤ I'.1.card :=
  not_lt.1 fun hc => absurd h (not_lt.2 (lt_of_card_lem ρ hI' hI hc).le)

private theorem aux_injective_lem_25 {m : ℕ} {ρ : (Fin r →₀ ℕ) → ℕ}
    (hρ : Set.InjOn ρ (aux_decl_961 r m)) :
    Function.Injective (cardDef_71 (k := k) (m := m) ρ) := by
  intro I I' h
  by_cases hI : AuxNs5134 I.1 <;> by_cases hI' : AuxNs5134 I'.1
  · simp only [cardDef_71, ite_eq_left hI, ite_eq_left hI'] at h
    have := hρ (aux_mem_lem_1335 I) (aux_mem_lem_1335 I') (by omega)
    exact Subtype.ext (hI.symm.trans ((congrArg finsetDef_252 this).trans hI'))
  · have := card_lt_lem_11 ρ hI'
    have := card_le_lem_113 ρ hI
    omega
  · have := card_lt_lem_11 ρ hI
    have := card_le_lem_113 ρ hI'
    omega
  · rcases lt_trichotomy I.1.card I'.1.card with hc | hc | hc
    · exact absurd h (lt_of_card_lem ρ hI hI' hc).ne
    · simp only [cardDef_71, ite_eq_right hI, ite_eq_right hI', hc] at h
      exact (Fintype.equivFin _).injective (Fin.ext (by omega))
    · exact absurd h (lt_of_card_lem ρ hI' hI hc).ne'

private theorem eq_of_finset_lem_136 (J a : Finset (Fin (r * k))) (x : ℤ) :
    monomial (auxDef_153 J) (if J = a then x else 0) = if J = a then monomial (auxDef_153 a) x else 0 := by
  split_ifs with h
  · rw [h]
  · exact map_zero _

private def finsetDef_445 (N : ℤ) (I I₀ : Finset (Fin (r * k))) : Finset (Fin (r * k)) → ℤ :=
  fun J => (if J = I then N else 0) - (if J = I₀ then N else 0)

private theorem eq_zero_of_finset_lem_41 (N : ℤ) {I I₀ : Finset (Fin (r * k))}
    (h : auxDef_153 I₀ = auxDef_153 I) :
    AuxNs1351 (finsetDef_445 N I I₀) = 0 := by
  simp only [AuxNs1351, finsetDef_445, map_sub, sum_sub_distrib, eq_of_finset_lem_136, sum_ite_eq',
    mem_univ, ite_true, h, sub_self]

private theorem of_finset_lem_271 {F : Type} [Field F] (s : Fin r → 𝓞 F) (N : ℤ)
    (I I₀ I' : Finset (Fin (r * k))) :
    auxDef_3598 s (finsetDef_445 N I I₀) I' =
      N * auxDef_10582 (fun j : Fin (r * k) => s (finProdFinEquiv.symm j).1) I' I -
        N * auxDef_10582 (fun j : Fin (r * k) => s (finProdFinEquiv.symm j).1) I' I₀ := by
  simp only [auxDef_3598, finsetDef_445, Int.cast_sub, sub_mul, sum_sub_distrib]
  congr 1 <;> simp [apply_ite (Int.cast : ℤ → 𝓞 F)]

private theorem eq_of_finset_lem_370 {R : Type} [CommRing R] {n : ℕ} (x : Fin n → R)
    (I : Finset (Fin n)) :
    auxDef_10582 x I I = 1 := by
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

section AuxNs5246
variable {F : Type} [Field F]

private theorem coeff_of_finset_lem {m : ℕ} (s : Fin r → 𝓞 F)
    {Φ : Fin r → MvPolynomial (Fin r) (𝓞 F)} (hΦ : ∀ i, constantCoeff (Φ i) = 0)
    (c : Finset (Fin (r * k)) → ℤ)
    (hc : aux_sym_42 (fun j : Fin (r * k) => s (finProdFinEquiv.symm j).1) c = 0)
    {I : finsetCardDef_41 m (r * k)} (hI : AuxNs5134 I.1) :
    matrixFinsetSumDef_2 (fun j : Fin (r * k) => s (finProdFinEquiv.symm j).1) (matrixDef_65 m Φ) I c =
      (aeval Φ (aux_sym_6628 s (AuxNs1351 c))).coeff (auxDef_153 I.1) := by
  rw [coeff_aeval_of_mvpoly_lem s hΦ c hc (by rw [card_eq_of_finset_lem_12]; exact I.2.2)]
  unfold matrixFinsetSumDef_2 matrixDef_65
  simp only [hI, ite_true]
  rfl

private theorem of_finset_lem_352 {m : ℕ} (s : Fin r → 𝓞 F)
    (Φ : Fin r → MvPolynomial (Fin r) (𝓞 F)) (c : Finset (Fin (r * k)) → ℤ)
    {I : finsetCardDef_41 m (r * k)} (hI : ¬AuxNs5134 I.1) :
    matrixFinsetSumDef_2 (fun j : Fin (r * k) => s (finProdFinEquiv.symm j).1) (matrixDef_65 m Φ) I c =
      auxDef_3598 s c I.1 := by
  unfold matrixFinsetSumDef_2 matrixDef_65
  simp only [hI, ite_false, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]
  rfl

end AuxNs5246

theorem aux_sym_8128 : auxDef_10151 := by
  intro F _ _ r m k k' s ℓ H E hm hk' hℓ hH ⟨aux_sym_7729⟩
  obtain ⟨G, hG⟩ := aux_sym_7729.inv
  have hΦ : ∀ i, constantCoeff (aux_sym_7729.Φ i) = 0 := fun i => (hG.1 i).1
  have h_step_8519 : 0 ≤ H := (mul_nonneg hℓ (Nat.cast_nonneg m)).trans hH
  have hbound : ∀ I : finsetCardDef_41 m (r * k), ∀ i, auxDef_153 I.1 i ≤ k :=
    fun I => aux_le_lem_6071 hm (aux_mem_lem_1335 I)
  have hwt : ∀ I : finsetCardDef_41 m (r * k), ℓ * I.1.card ≤ H := fun I =>
    (mul_le_mul_of_nonneg_left (by exact_mod_cast I.2.2.le) hℓ).trans hH
  refine ⟨{
    g := matrixDef_65 m aux_sym_7729.Φ
    unit := det_of_mvpoly_lem hm hG
    adapted := ?_
    rank := cardDef_71 aux_sym_7729.rank
    rank_inj := aux_injective_lem_25 aux_sym_7729.rank_inj
    step := fun I => if AuxNs5134 I.1 then aux_sym_7729.step (auxDef_153 I.1) else 1
    aux_sym_6751 := ?_
    wt := fun I => if AuxNs5134 I.1 then aux_sym_7729.wt (auxDef_153 I.1) else ℓ * I.1.card
    aux_sym_6537 := ?_
    shift := ?_
    total := ?_ }⟩
  · intro I I' h
    unfold matrixDef_65 at h
    split_ifs at h with hI h'
    · by_contra hc
      push Not at hc
      exact h (eq_zero_of_mvpoly_lem_44 hΦ (by rw [card_eq_of_finset_lem_12, card_eq_of_finset_lem_12]; exact hc))
    · rw [h']
    · exact absurd rfl h
  · intro I
    split_ifs
    · exact aux_sym_7729.aux_sym_6751 _
    · refine ⟨one_ne_zero, ?_⟩
      have : house ((1 : 𝓞 F) : F) = 1 := by simpa using house_intCast (K := F) 1
      rw [this]
      exact Real.one_le_exp h_step_8519
  · intro I
    split_ifs
    · exact aux_sym_7729.aux_sym_6537 _ (aux_mem_lem_1335 I)
    · rw [abs_of_nonneg (mul_nonneg hℓ (Nat.cast_nonneg _))]
      exact hwt I
  · intro I N
    by_cases hI : AuxNs5134 I.1
    · obtain ⟨P, hP, aux_sym_8282, aux_sym_6647, hle⟩ := aux_sym_7729.shift (auxDef_153 I.1) (aux_mem_lem_1335 I) N
      have h_step_13890 : ∀ α ∈ P.support, ∀ i, α i ≤ k := fun α hα i =>
        (degreeOf_le_iff.1 (hle.1 i) α hα).trans hk'
      have hdiag := eq_of_mvpoly_lem_40 h_step_13890
      have aux_sym_1515 : aux_sym_42 (fun j : Fin (r * k) => s (finProdFinEquiv.symm j).1) (mvpolyFinsetCoeffDef_4 P) = 0 := by
        rw [aeval_eq_of_finset_lem_4, hdiag]
        exact RingHom.mem_ker.1 hP
      refine ⟨mvpolyFinsetCoeffDef_4 P, aux_sym_1515, ?_, ?_, ?_⟩
      · rw [coeff_of_finset_lem s hΦ _ aux_sym_1515 hI, hdiag, aux_sym_8282]
        simp only [hI, ite_true]
      · intro I' hlt
        by_cases hI' : AuxNs5134 I'.1
        · rw [coeff_of_finset_lem s hΦ _ aux_sym_1515 hI', hdiag]
          refine aux_sym_6647 _ (aux_mem_lem_1335 I') ?_
          simp only [cardDef_71, hI, hI', ite_true] at hlt
          omega
        · exact absurd hlt (not_lt.2 ((card_lt_lem_11 _ hI').le.trans (card_le_lem_113 _ hI)))
      · refine of_mvpoly_exp_lem h_step_13890 (by positivity) fun μ => ?_
        simp only [hI, ite_true]
        exact hle.2 μ
    · have h_step_7797 : auxDef_153 (finsetDef_252 (k := k) (auxDef_153 I.1)) = auxDef_153 I.1 :=
        aux_eq_lem_8718 (hbound I)
      have aux_sym_8036 : I.1 ≠ finsetDef_252 (auxDef_153 I.1) := fun h => hI h.symm
      have hcard : (finsetDef_252 (k := k) (auxDef_153 I.1)).card = I.1.card := by
        rw [← card_eq_of_finset_lem_12, h_step_7797, card_eq_of_finset_lem_12]
      have h_step_55373 : AuxNs5134 (finsetDef_252 (k := k) (auxDef_153 I.1)) := by
        unfold AuxNs5134
        rw [h_step_7797]
      have aux_sym_1515 : aux_sym_42 (fun j : Fin (r * k) => s (finProdFinEquiv.symm j).1)
          (finsetDef_445 N I.1 (finsetDef_252 (auxDef_153 I.1))) = 0 := by
        rw [aeval_eq_of_finset_lem_4, eq_zero_of_finset_lem_41 N h_step_7797, map_zero]
      refine ⟨finsetDef_445 N I.1 (finsetDef_252 (auxDef_153 I.1)), aux_sym_1515, ?_, ?_, ?_⟩
      · rw [of_finset_lem_352 s aux_sym_7729.Φ _ hI, of_finset_lem_271, eq_of_finset_lem_370,
          eq_zero_of_finset_lem_62 _ (fun hs => aux_sym_8036 (eq_of_subset_of_card_le hs hcard.le))]
        simp [hI]
      · intro I' hlt
        by_cases hI' : AuxNs5134 I'.1
        · rw [coeff_of_finset_lem s hΦ _ aux_sym_1515 hI', eq_zero_of_finset_lem_41 N h_step_7797]
          simp [aux_sym_6628]
        · have hc := card_le_lem_319 aux_sym_7729.rank hI hI' hlt
          rw [of_finset_lem_352 s aux_sym_7729.Φ _ hI', of_finset_lem_271, eq_zero_of_finset_lem_62,
            eq_zero_of_finset_lem_62, mul_zero, sub_zero]
          · intro hs
            exact hI' ((eq_of_subset_of_card_le hs (hcard.le.trans hc)) ▸ h_step_55373)
          · intro hs
            have : I' = I := Subtype.ext (eq_of_subset_of_card_le hs hc)
            subst this
            exact lt_irrefl _ hlt
      · intro J
        simp only [finsetDef_445, hI, ite_false]
        have hB : 0 ≤ |(N : ℝ)| * Real.exp (ℓ * I.1.card) := by positivity
        by_cases h1 : J = I.1
        · subst h1
          rw [ite_eq_left rfl, ite_eq_right aux_sym_8036, sub_zero]
          exact le_add_of_nonneg_right (Real.exp_pos _).le
        · by_cases h2 : J = finsetDef_252 (auxDef_153 I.1)
          · subst h2
            rw [ite_eq_right h1, ite_eq_left rfl, zero_sub, Int.cast_neg, abs_neg, hcard]
            exact le_add_of_nonneg_right (Real.exp_pos _).le
          · rw [ite_eq_right h1, ite_eq_right h2, sub_zero, Int.cast_zero, abs_zero, zero_mul]
            positivity
  · rw [← Fintype.sum_subtype_add_sum_subtype (fun I : finsetCardDef_41 m (r * k) => AuxNs5134 I.1)]
    have hoff : ∑ I : {I : finsetCardDef_41 m (r * k) // ¬AuxNs5134 I.1},
        ((m : ℝ) - I.1.1.card) *
          ((if AuxNs5134 I.1.1 then aux_sym_7729.wt (auxDef_153 I.1.1) else ℓ * I.1.1.card) -
            ℓ * I.1.1.card) = 0 :=
      sum_eq_zero fun I _ => by simp [I.2]
    rw [hoff, add_zero, ← (auxDef_9036 hm).symm.sum_comp]
    refine le_of_eq_of_le ?_ aux_sym_7729.total
    rw [← sum_coe_sort (aux_decl_961 r m)]
    refine sum_congr rfl fun μ _ => ?_
    have hμ := aux_le_lem_6071 hm μ.2
    simp [auxDef_9036, aux_lem_22922 hμ, aux_eq_lem_8718 hμ, card_eq_lem_41 hμ]

theorem aux_lem_8634 : auxDef_10151 := aux_sym_8128

end aux_sym_5167.aux_sym_10058
