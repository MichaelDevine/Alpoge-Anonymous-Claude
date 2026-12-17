module
public import Proofs.Matrix.MatrixSubalgebraComplex

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open Matrix Complex

variable {g : ℕ}

private theorem complex_sum_eq_lem_14 {ι Q : Type*} [Fintype ι] [Fintype Q] {M : ℕ} (q : ι → Q) (l : ι → ℂ)
    (hl : ∀ p, l p ∈ subalgebraComplexExpDef M) :
    ∃ L : Q → ℂ, (∀ x, L x ∈ subalgebraComplexExpDef M) ∧ ∀ F : Q → ℂ, ∑ p, l p * F (q p) = ∑ x, L x * F x := by
  classical
  refine ⟨fun x => ∑ p, if q p = x then l p else 0, fun x => Subalgebra.sum_mem _ fun p _ => ?_, fun F => ?_⟩
  · split_ifs
    exacts [hl p, Subalgebra.zero_mem _]
  · simp_rw [Finset.sum_mul, ite_mul, zero_mul]
    rw [Finset.sum_comm]
    simp

private theorem sum_lem_70 (ε n : Fin 4 → ℤ) (hε : ∀ i, ε i = 1 ∨ ε i = -1) (hn : Even (∑ i, n i)) :
    Even (∑ i, ε i * n i) := by
  have e : ∑ i, ε i * n i = ∑ i, n i - ∑ i, (1 - ε i) * n i := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h : ∀ i, Even ((1 - ε i) * n i) := fun i => by
    rcases hε i with h | h
    · simp [h]
    · exact ⟨n i, by rw [h]; ring⟩
  have h4 : Even (∑ i, (1 - ε i) * n i) := by
    rw [Fin.sum_univ_four]
    exact (((h 0).add (h 1)).add (h 2)).add (h 3)
  rw [e]
  exact hn.sub h4

private theorem sum_lem_152 {M : ℕ} {a b c d : aux_sym_10374 g M} (h : auxDef_13923 a b c d) (j : Fin g) :
    Even (∑ i, ((((![a, b, c, d] : Fin 4 → aux_sym_10374 g M) i).1 j : ℕ) : ℤ)) := by
  have := (h j).1.natCast (α := ℤ)
  simpa [Fin.sum_univ_four] using this

private theorem sum_lem_57 {M : ℕ} {a b c d : aux_sym_10374 g M} (h : auxDef_13923 a b c d) (j : Fin g) :
    Even (∑ i, ((((![a, b, c, d] : Fin 4 → aux_sym_10374 g M) i).2 j : ℕ) : ℤ)) := by
  have := (h j).2.natCast (α := ℤ)
  simpa [Fin.sum_univ_four] using this

private theorem complex_card_of_matrix_lem {M : ℕ} (s : Multiset (Fin g)) (τ : Matrix (Fin g) (Fin g) ℂ)
    (c : aux_sym_10374 g M) (ε : ℤ) (hε : ε = 1 ∨ ε = -1) (z : Fin g → ℂ) :
    matrixComplexMultisetDef_5 s τ (fun j => ((ε * ((c.1 j : ℕ) : ℤ) : ℤ) : ℝ) / M)
        (fun j => z j + ((ε * ((c.2 j : ℕ) : ℤ) : ℤ) : ℂ) / M) =
      (ε : ℂ) ^ s.card * matrixComplexMultisetDef_6 s M τ ((ε : ℂ) • z) c := by
  rcases hε with rfl | rfl
  · simp [matrixComplexMultisetDef_6]
  · have e1 : (fun j => ((-1 * ((c.1 j : ℕ) : ℤ) : ℤ) : ℝ) / M) = -fun j => ((c.1 j : ℕ) : ℝ) / M := by
      funext j
      simp only [Pi.neg_apply]
      push_cast
      ring
    have e2 : (fun j => z j + ((-1 * ((c.2 j : ℕ) : ℤ) : ℤ) : ℂ) / M) =
        -fun j => (((-1 : ℤ) : ℂ) • z) j + ((c.2 j : ℕ) : ℂ) / M := by
      funext j
      simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
      push_cast
      ring
    rw [e1, e2, card_eq_of_matrix_complex_lem_2, matrixComplexMultisetDef_6, Int.cast_neg, Int.cast_one]

private theorem complex_card_of_matrix_lem_2 {M : ℕ} (S : Fin 4 → Multiset (Fin g)) (τ : Matrix (Fin g) (Fin g) ℂ)
    (χ : Fin 4 → aux_sym_10374 g M) (ε : Fin 4 → ℤ) (hε : ∀ i, ε i = 1 ∨ ε i = -1) (z : Fin 4 → Fin g → ℂ) :
    matrixComplexMultisetDef S τ (fun i j => ((ε i * (((χ i).1 j : ℕ) : ℤ) : ℤ) : ℝ) / M)
        (fun i j => z i j + ((ε i * (((χ i).2 j : ℕ) : ℤ) : ℤ) : ℂ) / M) =
      ∏ i, (ε i : ℂ) ^ (S i).card * matrixComplexMultisetDef_6 (S i) M τ ((ε i : ℂ) • z i) (χ i) :=
  Finset.prod_congr rfl fun i _ => complex_card_of_matrix_lem (S i) τ (χ i) (ε i) (hε i) (z i)

private theorem matrix_complex_lem_15 {M : ℕ} (hM : 0 < M) (h2 : 2 ∣ M) (χ : Fin 4 → aux_sym_10374 g M)
    (ε : Fin 4 → ℤ) (hε : ∀ i, ε i = 1 ∨ ε i = -1) (hχ₁ : ∀ t, Even (∑ i, (((χ i).1 t : ℕ) : ℤ)))
    (hχ₂ : ∀ t, Even (∑ i, (((χ i).2 t : ℕ) : ℤ))) :
    ∃ (q : (Fin g → Fin 2) × (Fin g → Fin 2) → Fin 4 → aux_sym_10374 g M)
      (l : (Fin g → Fin 2) × (Fin g → Fin 2) → ℂ), (∀ p, l p ∈ subalgebraComplexExpDef M) ∧
      ∀ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 τ → ∀ z : Fin 4 → Fin g → ℂ,
        (2 : ℂ) ^ g * ∏ i, matrixComplexMultisetDef_6 0 M τ ((ε i : ℂ) • z i) (χ i) =
            ∑ p, l p * ∏ k, matrixComplexMultisetDef_6 0 M τ (fun t => ∑ r, (matrixDef_286 k r : ℂ) * z r t) (q p k) ∧
          ∀ (i i' : Fin 4) (j j' : Fin g),
            (2 : ℂ) ^ g * ∏ m, (ε m : ℂ) ^ ((Pi.single i {j} + Pi.single i' {j'} : Fin 4 → Multiset (Fin g)) m).card *
                matrixComplexMultisetDef_6 ((Pi.single i {j} + Pi.single i' {j'} : Fin 4 → Multiset (Fin g)) m) M τ
                  ((ε m : ℂ) • z m) (χ m) =
              ∑ p, l p * ∑ k, ∑ k', (matrixDef_286 i k : ℂ) * (matrixDef_286 i' k' : ℂ) *
                ∏ m, matrixComplexMultisetDef_6 ((Pi.single k {j} + Pi.single k' {j'} : Fin 4 → Multiset (Fin g)) m) M τ
                  (fun t => ∑ r, (matrixDef_286 m r : ℂ) * z r t) (q p m) := by
  obtain ⟨q, l, hl, h⟩ := matrix_complex_mem_lem_2 hM h2 (fun i t => ε i * (((χ i).1 t : ℕ) : ℤ))
    (fun i t => ε i * (((χ i).2 t : ℕ) : ℤ)) (fun t => sum_lem_70 ε _ hε (hχ₁ t))
    (fun t => sum_lem_70 ε _ hε (hχ₂ t))
  refine ⟨fun p => q p.1 p.2, fun p => l p.1 p.2, fun p => hl _ _, fun τ hτ z => ⟨?_, fun i i' j j' => ?_⟩⟩
  · have e := complex_card_of_matrix_lem_2 0 τ χ ε hε z
    simp only [Pi.zero_apply, Multiset.card_zero, pow_zero, one_mul] at e
    rw [← e, sum_eq_of_matrix_complex_lem_34 hτ, Finset.mul_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [← mul_assoc, h α β 0 τ z]
    rfl
  · rw [← complex_card_of_matrix_lem_2 _ τ χ ε hε z, complex_sum_eq_of_matrix_lem_7 hτ, Finset.mul_sum,
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun k' _ => ?_
    have e := h α β (Pi.single k {j} + Pi.single k' {j'}) τ z
    linear_combination (matrixDef_286 i k : ℂ) * (matrixDef_286 i' k' : ℂ) * e

private theorem complex_sum_lem_43 (Y : Fin 4 → Fin 4 → ℂ) :
    (∑ k, ∑ k', (matrixDef_286 0 k : ℂ) * (matrixDef_286 0 k' : ℂ) * Y k k') +
        (∑ k, ∑ k', (matrixDef_286 1 k : ℂ) * (matrixDef_286 1 k' : ℂ) * Y k k') -
        (∑ k, ∑ k', (matrixDef_286 0 k : ℂ) * (matrixDef_286 1 k' : ℂ) * Y k k') -
        (∑ k, ∑ k', (matrixDef_286 1 k : ℂ) * (matrixDef_286 0 k' : ℂ) * Y k k') =
      Y 2 2 + Y 3 3 + Y 2 3 + Y 3 2 := by
  simp [Fin.sum_univ_four, matrixDef_286]
  ring

private theorem complex_sum_eq_lem_15 (Y : Fin 4 → Fin 4 → ℂ) :
    ∑ i, ∑ i', ∑ k, ∑ k', (matrixDef_286 i k : ℂ) * (matrixDef_286 i' k' : ℂ) * Y k k' = 4 * Y 0 0 := by
  simp [Fin.sum_univ_four, matrixDef_286]
  ring


private theorem aux_eq_lem_11300 {α : Type*} (x₀ x₁ x₂ x₃ : α) :
    ![x₀, x₁, x₂, x₃] 0 = x₀ ∧ ![x₀, x₁, x₂, x₃] 1 = x₁ ∧ ![x₀, x₁, x₂, x₃] 2 = x₂ ∧ ![x₀, x₁, x₂, x₃] 3 = x₃ :=
  ⟨rfl, rfl, rfl, rfl⟩

private theorem complex_sum_lem_21 {ι : Type*} [Fintype ι] (l : ι → ℂ) (Y : ι → Fin 4 → Fin 4 → ℂ) :
    (∑ p, l p * ∑ k, ∑ k', (matrixDef_286 0 k : ℂ) * (matrixDef_286 0 k' : ℂ) * Y p k k') +
        (∑ p, l p * ∑ k, ∑ k', (matrixDef_286 1 k : ℂ) * (matrixDef_286 1 k' : ℂ) * Y p k k') -
        (∑ p, l p * ∑ k, ∑ k', (matrixDef_286 0 k : ℂ) * (matrixDef_286 1 k' : ℂ) * Y p k k') -
        (∑ p, l p * ∑ k, ∑ k', (matrixDef_286 1 k : ℂ) * (matrixDef_286 0 k' : ℂ) * Y p k k') =
      ∑ p, l p * (Y p 2 2 + Y p 3 3 + Y p 2 3 + Y p 3 2) := by
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← complex_sum_lem_43 (Y p)]
  ring

private theorem sum_eq_of_complex_lem_8 {ι : Type*} [Fintype ι] (f : Fin 4 → Fin 4 → ι → ℂ) :
    ∑ i, ∑ i', ∑ p, f i i' p = ∑ p, ∑ i, ∑ i', f i i' p :=
  (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans Finset.sum_comm

private def auxDef_5802 (e : Fin 2 × Fin 2) : Fin 4 → ℤ := ![(-1) ^ (e.1 : ℕ), (-1) ^ (e.2 : ℕ), 1, 1]

private theorem aux_sym_11012 (e : Fin 2 × Fin 2) (i : Fin 4) : auxDef_5802 e i = 1 ∨ auxDef_5802 e i = -1 := by
  fin_cases i <;> simp [auxDef_5802, neg_one_pow_eq_or]

private theorem complex_card_lem_5 (X : Multiset (Fin g) → Fin 4 → ℂ) (j k : Fin g) :
    ∑ e, ((auxDef_5802 e 0 * auxDef_5802 e 1 : ℤ) : ℂ) * ∑ i, ∑ i', ∏ m,
        ((auxDef_5802 e m : ℤ) : ℂ) ^ ((Pi.single i {j} + Pi.single i' {k} : Fin 4 → Multiset (Fin g)) m).card *
          X ((Pi.single i {j} + Pi.single i' {k} : Fin 4 → Multiset (Fin g)) m) m =
      4 * ((X {j} 0 * X {k} 1 + X {k} 0 * X {j} 1) * X 0 2 * X 0 3) := by
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_four, Fin.prod_univ_four, auxDef_5802,
    aux_eq_lem_11300, Pi.add_apply]
  simp +decide only [Pi.single_apply, add_zero, zero_add, Multiset.card_zero,
    Multiset.card_singleton, Multiset.card_add, Fin.val_zero, Fin.val_one, ↓reduceIte]
  ring

private theorem complex_card_lem_3 (X : Multiset (Fin g) → Fin 4 → ℂ) (j k : Fin g) (C : ℂ) :
    ∑ e, ((auxDef_5802 e 0 * auxDef_5802 e 1 : ℤ) : ℂ) * (C * ∑ i, ∑ i', ∏ m,
        ((auxDef_5802 e m : ℤ) : ℂ) ^ ((Pi.single i {j} + Pi.single i' {k} : Fin 4 → Multiset (Fin g)) m).card *
          X ((Pi.single i {j} + Pi.single i' {k} : Fin 4 → Multiset (Fin g)) m) m) =
      C * (4 * ((X {j} 0 * X {k} 1 + X {k} 0 * X {j} 1) * X 0 2 * X 0 3)) := by
  rw [← complex_card_lem_5, Finset.mul_sum]
  exact Finset.sum_congr rfl fun e _ => by ring

theorem matrix_complex_mem_lem_3 {M : ℕ} (hM : 0 < M) (h2 : 2 ∣ M) {a b c d : aux_sym_10374 g M}
    (h : auxDef_13923 a b c d) :
    ∃ l : aux_sym_10374 g M × aux_sym_10374 g M × aux_sym_10374 g M × aux_sym_10374 g M → ℂ,
      (∀ x, l x ∈ subalgebraComplexExpDef M) ∧ ∀ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 τ → ∀ z : Fin g → ℂ,
        (2 : ℂ) ^ g * matrixComplexMultisetDef_6 0 M τ 0 c * matrixComplexMultisetDef_6 0 M τ 0 d *
            (matrixComplexMultisetDef_6 0 M τ z a * matrixComplexMultisetDef_6 0 M τ z b) =
          ∑ x, l x * matrixComplexMultisetDef_6 0 M τ z x.1 * matrixComplexMultisetDef_6 0 M τ z x.2.1 *
            (matrixComplexMultisetDef_6 0 M τ 0 x.2.2.1 * matrixComplexMultisetDef_6 0 M τ 0 x.2.2.2) ∧
        ∀ j k : Fin g, (2 : ℂ) ^ g * matrixComplexMultisetDef_6 0 M τ 0 c * matrixComplexMultisetDef_6 0 M τ 0 d *
            (matrixComplexMultisetDef_6 {j, k} M τ z a * matrixComplexMultisetDef_6 0 M τ z b + matrixComplexMultisetDef_6 0 M τ z a * matrixComplexMultisetDef_6 {j, k} M τ z b -
              matrixComplexMultisetDef_6 {j} M τ z a * matrixComplexMultisetDef_6 {k} M τ z b - matrixComplexMultisetDef_6 {k} M τ z a * matrixComplexMultisetDef_6 {j} M τ z b) =
          ∑ x, l x * matrixComplexMultisetDef_6 0 M τ z x.1 * matrixComplexMultisetDef_6 0 M τ z x.2.1 *
            (matrixComplexMultisetDef_6 {j, k} M τ 0 x.2.2.1 * matrixComplexMultisetDef_6 0 M τ 0 x.2.2.2 +
              matrixComplexMultisetDef_6 0 M τ 0 x.2.2.1 * matrixComplexMultisetDef_6 {j, k} M τ 0 x.2.2.2 +
              matrixComplexMultisetDef_6 {j} M τ 0 x.2.2.1 * matrixComplexMultisetDef_6 {k} M τ 0 x.2.2.2 +
              matrixComplexMultisetDef_6 {k} M τ 0 x.2.2.1 * matrixComplexMultisetDef_6 {j} M τ 0 x.2.2.2) := by
  classical
  obtain ⟨q, l, hl, H⟩ := matrix_complex_lem_15 hM h2 ![a, b, c, d] (fun _ => 1) (fun _ => Or.inl rfl)
    (sum_lem_152 h) (sum_lem_57 h)
  obtain ⟨L, hL, hF⟩ := complex_sum_eq_lem_14 (fun p => (q p 0, q p 1, q p 2, q p 3)) l hl
  refine ⟨L, hL, fun τ hτ z => ?_⟩
  have hT : ∀ m : Fin 4, (fun t => ∑ r, (matrixDef_286 m r : ℂ) * (![z, z, 0, 0] : Fin 4 → Fin g → ℂ) r t) =
      (![z, z, 0, 0] : Fin 4 → Fin g → ℂ) m := fun m => by
    funext t
    fin_cases m <;> simp [matrixDef_286, Fin.sum_univ_four] <;> ring
  obtain ⟨H0, H2⟩ := H τ hτ ![z, z, 0, 0]
  simp only [hT, Int.cast_one, one_smul, one_pow, one_mul] at H0 H2
  refine ⟨?_, fun j k => ?_⟩
  · simp only [Fin.prod_univ_four, aux_eq_lem_11300] at H0
    simp only [mul_assoc]
    rw [← hF fun x => matrixComplexMultisetDef_6 0 M τ z x.1 * (matrixComplexMultisetDef_6 0 M τ z x.2.1 *
      (matrixComplexMultisetDef_6 0 M τ 0 x.2.2.1 * matrixComplexMultisetDef_6 0 M τ 0 x.2.2.2))]
    refine Eq.trans ?_ (H0.trans ?_)
    · ring
    · exact Finset.sum_congr rfl fun p _ => by ring
  · have key := congrArg₂ (· - ·) (congrArg₂ (· - ·) (congrArg₂ (· + ·) (H2 0 0 j k) (H2 1 1 j k))
      (H2 0 1 j k)) (H2 1 0 j k)
    simp only [complex_sum_lem_21] at key
    simp only [mul_assoc]
    rw [← hF fun x => matrixComplexMultisetDef_6 0 M τ z x.1 * (matrixComplexMultisetDef_6 0 M τ z x.2.1 *
      (matrixComplexMultisetDef_6 {j, k} M τ 0 x.2.2.1 * matrixComplexMultisetDef_6 0 M τ 0 x.2.2.2 +
        matrixComplexMultisetDef_6 0 M τ 0 x.2.2.1 * matrixComplexMultisetDef_6 {j, k} M τ 0 x.2.2.2 +
        matrixComplexMultisetDef_6 {j} M τ 0 x.2.2.1 * matrixComplexMultisetDef_6 {k} M τ 0 x.2.2.2 +
        matrixComplexMultisetDef_6 {k} M τ 0 x.2.2.1 * matrixComplexMultisetDef_6 {j} M τ 0 x.2.2.2))]
    refine Eq.trans ?_ (key.trans ?_)
    · simp +decide only [Fin.prod_univ_four, aux_eq_lem_11300, Pi.add_apply, Pi.single_apply,
        Multiset.insert_eq_cons, Multiset.singleton_add, ↓reduceIte, add_zero, zero_add]
      ring
    · refine Finset.sum_congr rfl fun p _ => ?_
      congr 1
      simp +decide only [Fin.prod_univ_four, aux_eq_lem_11300, Pi.add_apply, Pi.single_apply,
        Multiset.insert_eq_cons, Multiset.singleton_add, ↓reduceIte, add_zero, zero_add]
      ring

theorem matrix_complex_eq_zero_lem {M : ℕ} (hM : 0 < M) (h2 : 2 ∣ M) {a b c d : aux_sym_10374 g M}
    (h : auxDef_13923 a b c d) :
    ∃ l : aux_sym_10374 g M × aux_sym_10374 g M × aux_sym_10374 g M × aux_sym_10374 g M → ℂ,
      (∀ x, l x ∈ subalgebraComplexExpDef M) ∧ ∀ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 τ →
        ∑ x, l x * matrixComplexMultisetDef_6 0 M τ 0 x.1 * matrixComplexMultisetDef_6 0 M τ 0 x.2.1 * matrixComplexMultisetDef_6 0 M τ 0 x.2.2.1 *
          matrixComplexMultisetDef_6 0 M τ 0 x.2.2.2 = 0 ∧
        ∀ j k : Fin g, (2 : ℂ) ^ g * matrixComplexMultisetDef_6 0 M τ 0 c * matrixComplexMultisetDef_6 0 M τ 0 d *
            (matrixComplexMultisetDef_6 {j} M τ 0 a * matrixComplexMultisetDef_6 {k} M τ 0 b + matrixComplexMultisetDef_6 {k} M τ 0 a * matrixComplexMultisetDef_6 {j} M τ 0 b) =
          ∑ x, l x * matrixComplexMultisetDef_6 0 M τ 0 x.1 * matrixComplexMultisetDef_6 0 M τ 0 x.2.1 * matrixComplexMultisetDef_6 0 M τ 0 x.2.2.1 *
            matrixComplexMultisetDef_6 {j, k} M τ 0 x.2.2.2 := by
  classical
  choose q l hl H using fun e => matrix_complex_lem_15 hM h2 ![a, b, c, d] (auxDef_5802 e) (aux_sym_11012 e)
    (sum_lem_152 h) (sum_lem_57 h)
  obtain ⟨L, hL, hF⟩ := complex_sum_eq_lem_14 (fun p : (Fin 2 × Fin 2) × (Fin g → Fin 2) × (Fin g → Fin 2) =>
      (q p.1 p.2 1, q p.1 p.2 2, q p.1 p.2 3, q p.1 p.2 0))
    (fun p => ((auxDef_5802 p.1 0 * auxDef_5802 p.1 1 : ℤ) : ℂ) * l p.1 p.2)
    fun p => Subalgebra.mul_mem _ (Subalgebra.intCast_mem _ _) (hl _ _)
  refine ⟨L, hL, fun τ hτ => ?_⟩
  have hz : (fun _ : Fin g => (0 : ℂ)) = 0 := rfl
  refine ⟨?_, fun j k => ?_⟩
  · have key := Finset.sum_congr (s₁ := Finset.univ) rfl fun e _ =>
      congrArg (((auxDef_5802 e 0 * auxDef_5802 e 1 : ℤ) : ℂ) * ·) (H e τ hτ 0).1
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, smul_zero, Fin.prod_univ_four, hz,
      aux_eq_lem_11300] at key
    simp only [mul_assoc]
    rw [← hF fun x => matrixComplexMultisetDef_6 0 M τ 0 x.1 * (matrixComplexMultisetDef_6 0 M τ 0 x.2.1 *
      (matrixComplexMultisetDef_6 0 M τ 0 x.2.2.1 * matrixComplexMultisetDef_6 0 M τ 0 x.2.2.2)), Fintype.sum_prod_type]
    refine Eq.trans ?_ (key.symm.trans ?_)
    · refine Finset.sum_congr rfl fun e _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ => by ring
    · simp [Fintype.sum_prod_type, Fin.sum_univ_two, auxDef_5802]
  · have key := Finset.sum_congr (s₁ := Finset.univ) rfl fun e _ =>
      congrArg (((auxDef_5802 e 0 * auxDef_5802 e 1 : ℤ) : ℂ) * ·)
        (Finset.sum_congr (s₁ := Finset.univ) rfl fun i _ => Finset.sum_congr (s₁ := Finset.univ) rfl
          fun i' _ => (H e τ hτ 0).2 i i' j k)
    simp only [sum_eq_of_complex_lem_8 (ι := (Fin g → Fin 2) × (Fin g → Fin 2)), ← Finset.mul_sum, complex_sum_eq_lem_15, Pi.zero_apply, smul_zero, mul_zero,
      Finset.sum_const_zero, hz] at key
    rw [complex_card_lem_3 (fun s m => matrixComplexMultisetDef_6 s M τ 0 (![a, b, c, d] m))] at key
    simp only [aux_eq_lem_11300] at key
    simp only [mul_assoc]
    rw [← hF fun x => matrixComplexMultisetDef_6 0 M τ 0 x.1 * (matrixComplexMultisetDef_6 0 M τ 0 x.2.1 *
      (matrixComplexMultisetDef_6 0 M τ 0 x.2.2.1 * matrixComplexMultisetDef_6 {j, k} M τ 0 x.2.2.2)), Fintype.sum_prod_type]
    refine Eq.trans ?_ (Eq.trans (congrArg ((1 / 4 : ℂ) * ·) key) ?_)
    · ring
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      simp +decide only [Fin.prod_univ_four, Pi.add_apply, Pi.single_apply, ↓reduceIte,
        add_zero, Multiset.insert_eq_cons, Multiset.singleton_add]
      ring

end aux_sym_5167.aux_sym_6953
