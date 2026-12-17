module
public import Proofs.Weierstrass.WeierstrassPolyEval

@[expose] public section

namespace AuxNs3019

open MvPolynomial

theorem aux_sym_7852 {R : Type*} [CommRing R] (W : ℤ → R)
    (h : ∀ k l : ℤ, W (k + l) * W (k - l) =
      W (k + 1) * W (k - 1) * W l ^ 2 - W (l + 1) * W (l - 1) * W k ^ 2) :
    IsEllipticSequence W := by
  intro p q r
  simp only [IsEllipticNet.rel, add_zero]
  linear_combination W r ^ 2 * h p q - W q ^ 2 * h p r + W p ^ 2 * h q r

section Induction

variable {R : Type*} [CommRing R]

private def auxDef_14101 (W : ℤ → R) (k l : ℤ) : Prop :=
  W (k + l) * W (k - l) = W (k + 1) * W (k - 1) * W l ^ 2 - W (l + 1) * W (l - 1) * W k ^ 2

private def auxDef_10193 (W : ℤ → R) (x y : ℤ) : Prop :=
  W 2 * (W (x + y + 1) * W (x - y)) =
    W (x + 2) * W (x - 1) * (W (y + 1) * W y) - W (x + 1) * W x * (W (y + 2) * W (y - 1))

private structure AuxStruct35 (W : ℤ → R) : Prop where
  zero : W 0 = 0
  one : W 1 = 1
  neg : ∀ n, W (-n) = -W n
  even : ∀ m, W (2 * m) * W 2 =
    W (m - 1) ^ 2 * W m * W (m + 2) - W (m - 2) * W m * W (m + 1) ^ 2
  odd : ∀ m, W (2 * m + 1) = W (m + 2) * W m ^ 3 - W (m - 1) * W (m + 1) ^ 3

private lemma aux_iff_lem_1239 {W : ℤ → R} (hW : AuxStruct35 W) (k l : ℤ) :
    auxDef_14101 W k (-l) ↔ auxDef_14101 W k l := by
  unfold auxDef_14101
  rw [show k + -l = k - l by ring, show k - -l = k + l by ring, show -l + 1 = -(l - 1) by ring,
    show -l - 1 = -(l + 1) by ring, hW.neg, hW.neg, hW.neg]
  constructor <;> intro h <;> linear_combination h

private lemma aux_iff_lem_754 {W : ℤ → R} (hW : AuxStruct35 W) (k l : ℤ) :
    auxDef_14101 W l k ↔ auxDef_14101 W k l := by
  unfold auxDef_14101
  rw [show l + k = k + l by ring, show l - k = -(k - l) by ring, hW.neg]
  constructor <;> intro h <;> linear_combination -h

private lemma aux_iff_lem_1601 {W : ℤ → R} (hW : AuxStruct35 W) (x y : ℤ) :
    auxDef_10193 W y x ↔ auxDef_10193 W x y := by
  unfold auxDef_10193
  rw [show y + x + 1 = x + y + 1 by ring, show y - x = -(x - y) by ring, hW.neg]
  constructor <;> intro h <;> linear_combination -h

private lemma aux_iff_lem_2105 {W : ℤ → R} (hW : AuxStruct35 W) (x y : ℤ) :
    auxDef_10193 W x (-1 - y) ↔ auxDef_10193 W x y := by
  unfold auxDef_10193
  rw [show x + (-1 - y) + 1 = x - y by ring, show x - (-1 - y) = x + y + 1 by ring,
    show -1 - y + 1 = -y by ring, show -1 - y + 2 = -(y - 1) by ring,
    show -1 - y - 1 = -(y + 2) by ring, show -1 - y = -(y + 1) by ring,
    hW.neg, hW.neg, hW.neg, hW.neg]
  constructor <;> intro h <;> linear_combination h

private lemma aux_sym_5485 [IsDomain R] {W : ℤ → R} (hW : AuxStruct35 W) (hb : W 2 ≠ 0)
    (n : ℕ)
    (h_step_34965 : ∀ k l : ℤ, |k| + |l| < (n : ℤ) → auxDef_14101 W k l)
    (h_step_54326 : ∀ x y : ℤ, |2 * x + 1| + |2 * y + 1| < 2 * (n : ℤ) → auxDef_10193 W x y)
    (k l : ℤ) (hl : 0 ≤ l) (hlk : l ≤ k) (hn : k + l ≤ n) : auxDef_14101 W k l := by
  have hm1 : W (-1) = -1 := by rw [hW.neg, hW.one]
  rcases (show l = 0 ∨ l = 1 ∨ k = l ∨ k = l + 1 ∨ k = l + 2 ∨
      (2 ≤ l ∧ l + 3 ≤ k) by omega) with
    h | h | h | h | h | ⟨h2, h3⟩
  · subst h; unfold auxDef_14101
    ring_nf; simp only [hW.zero, hW.one, hm1, mul_one]; ring_nf
  · subst h; unfold auxDef_14101
    ring_nf; simp only [hW.zero, hW.one, mul_zero, zero_mul]; ring_nf
  · subst h; unfold auxDef_14101
    ring_nf; simp only [hW.zero, mul_zero]
  · subst h; unfold auxDef_14101
    linear_combination (norm := ring_nf) hW.odd l + W (2 * l + 1) * hW.one
  · subst h; unfold auxDef_14101
    linear_combination (norm := ring_nf) hW.even (l + 1)
  · rcases Int.even_or_odd (k + l) with ⟨j, hj⟩ | ⟨j, hj⟩
    · obtain ⟨m, n', rfl, rfl⟩ : ∃ m n' : ℤ, k = m + n' ∧ l = m - n' :=
        ⟨j, j - l, by omega, by omega⟩
      have g1 := h_step_54326 m n' (by
        rw [abs_of_nonneg (by omega), abs_of_nonneg (by omega)]; omega)
      have g2 := h_step_54326 (m - 1) (n' - 1) (by
        rw [abs_of_nonneg (by omega), abs_of_nonneg (by omega)]; omega)
      have aux_sym_8244 := h_step_54326 m (n' - 1) (by
        rw [abs_of_nonneg (by omega), abs_of_nonneg (by omega)]; omega)
      have aux_sym_10718 := h_step_54326 (m - 1) n' (by
        rw [abs_of_nonneg (by omega), abs_of_nonneg (by omega)]; omega)
      unfold auxDef_10193 at g1 g2 aux_sym_8244 aux_sym_10718
      unfold auxDef_14101
      apply mul_left_cancel₀ (pow_ne_zero 2 hb)
      linear_combination (norm := ring_nf) (W (2 * n') * W 2) * hW.even m +
        (W (m - 1) ^ 2 * W m * W (m + 2) - W (m - 2) * W m * W (m + 1) ^ 2) * hW.even n' -
        (W 2 * (W (m + n' - 1) * W (m - n'))) * g1 -
        (W (m + 2) * W (m - 1) * (W (n' + 1) * W n') -
          W (m + 1) * W m * (W (n' + 2) * W (n' - 1))) * g2 +
        (W 2 * (W (m + n') * W (m - n' - 1))) * aux_sym_8244 +
        (W (m + 2) * W (m - 1) * (W (n' - 1 + 1) * W (n' - 1)) -
          W (m + 1) * W m * (W (n' - 1 + 2) * W (n' - 1 - 1))) * aux_sym_10718
    · obtain ⟨m, n', rfl, rfl⟩ : ∃ m n' : ℤ, k = m + n' + 1 ∧ l = m - n' :=
        ⟨j, j - l, by omega, by omega⟩
      have e1 := h_step_34965 (m + 1) (n' + 1) (by
        rw [abs_of_nonneg (by omega), abs_of_nonneg (by omega)]; omega)
      have e2 := h_step_34965 m n' (by
        rw [abs_of_nonneg (by omega), abs_of_nonneg (by omega)]; omega)
      have aux_sym_7858 := h_step_34965 (m + 1) n' (by
        rw [abs_of_nonneg (by omega), abs_of_nonneg (by omega)]; omega)
      have aux_sym_755 := h_step_34965 m (n' + 1) (by
        rw [abs_of_nonneg (by omega), abs_of_nonneg (by omega)]; omega)
      unfold auxDef_14101 at e1 e2 aux_sym_7858 aux_sym_755 ⊢
      linear_combination (norm := ring_nf) W (2 * n' + 1) * hW.odd m +
        (W (m + 2) * W m ^ 3 - W (m - 1) * W (m + 1) ^ 3) * hW.odd n' -
        (W (m + n') * W (m - n')) * e1 -
        (W (m + 1 + 1) * W (m + 1 - 1) * W (n' + 1) ^ 2 -
          W (n' + 1 + 1) * W (n' + 1 - 1) * W (m + 1) ^ 2) * e2 +
        (W (m + n' + 1) * W (m - n' - 1)) * aux_sym_7858 +
        (W (m + 1 + 1) * W (m + 1 - 1) * W n' ^ 2 - W (n' + 1) * W (n' - 1) * W (m + 1) ^ 2) * aux_sym_755

private lemma aux_lem_20019 {W : ℤ → R} (hW : AuxStruct35 W) (n : ℕ)
    (h_step_34965 : ∀ k l : ℤ, |k| + |l| < (n : ℤ) → auxDef_14101 W k l)
    (x y : ℤ) (hy : 0 ≤ y) (hyx : y ≤ x) (hn : x + y < n) : auxDef_10193 W x y := by
  have hm1 : W (-1) = -1 := by rw [hW.neg, hW.one]
  rcases (show y = 0 ∨ y = 1 ∨ x = y ∨ x = y + 1 ∨ (2 ≤ y ∧ y + 2 ≤ x) by omega) with
    h | h | h | h | ⟨h2, h3⟩
  · subst h; unfold auxDef_10193
    ring_nf; simp only [hW.zero, hW.one, hm1, mul_zero, mul_one]; ring_nf
  · subst h; unfold auxDef_10193
    ring_nf; simp only [hW.zero, hW.one, mul_zero, mul_one]; ring_nf
  · subst h; unfold auxDef_10193
    ring_nf; simp only [hW.zero, mul_zero]
  · subst h; unfold auxDef_10193
    linear_combination (norm := ring_nf) hW.even (y + 1) + W 2 * W (2 * y + 2) * hW.one
  · rcases Int.even_or_odd (x + y) with ⟨j, hj⟩ | ⟨j, hj⟩
    · obtain ⟨m, n', rfl, rfl⟩ : ∃ m n' : ℤ, x = m + n' ∧ y = m - n' :=
        ⟨j, j - y, by omega, by omega⟩
      have e1 := h_step_34965 (m + 1) (n' + 1) (by
        rw [abs_of_nonneg (by omega), abs_of_nonneg (by omega)]; omega)
      have e2 := h_step_34965 m (n' - 1) (by
        rw [abs_of_nonneg (by omega), abs_of_nonneg (by omega)]; omega)
      have aux_sym_7858 := h_step_34965 m (n' + 1) (by
        rw [abs_of_nonneg (by omega), abs_of_nonneg (by omega)]; omega)
      have aux_sym_755 := h_step_34965 (m + 1) (n' - 1) (by
        rw [abs_of_nonneg (by omega), abs_of_nonneg (by omega)]; omega)
      unfold auxDef_14101 at e1 e2 aux_sym_7858 aux_sym_755
      unfold auxDef_10193
      linear_combination (norm := ring_nf) (W 2 * W (2 * n')) * hW.odd m +
        (W (m + 2) * W m ^ 3 - W (m - 1) * W (m + 1) ^ 3) * hW.even n' -
        (W (m + n' - 1) * W (m - n' + 1)) * e1 -
        (W (m + 1 + 1) * W (m + 1 - 1) * W (n' + 1) ^ 2 -
          W (n' + 1 + 1) * W (n' + 1 - 1) * W (m + 1) ^ 2) * e2 +
        (W (m + n') * W (m - n' + 2)) * aux_sym_7858 +
        (W (m + 1) * W (m - 1) * W (n' + 1) ^ 2 - W (n' + 1 + 1) * W (n' + 1 - 1) * W m ^ 2) * aux_sym_755
    · obtain ⟨m, n', rfl, rfl⟩ : ∃ m n' : ℤ, x = m + n' + 1 ∧ y = m - n' :=
        ⟨j, j - y, by omega, by omega⟩
      have e1 := h_step_34965 (m + 2) (n' + 1) (by
        rw [abs_of_nonneg (by omega), abs_of_nonneg (by omega)]; omega)
      have e2 := h_step_34965 m n' (by
        rw [abs_of_nonneg (by omega), abs_of_nonneg (by omega)]; omega)
      have aux_sym_7858 := h_step_34965 (m + 2) n' (by
        rw [abs_of_nonneg (by omega), abs_of_nonneg (by omega)]; omega)
      have aux_sym_755 := h_step_34965 m (n' + 1) (by
        rw [abs_of_nonneg (by omega), abs_of_nonneg (by omega)]; omega)
      unfold auxDef_14101 at e1 e2 aux_sym_7858 aux_sym_755
      unfold auxDef_10193
      linear_combination (norm := ring_nf) W (2 * n' + 1) * hW.even (m + 1) +
        (W (m + 1 - 1) ^ 2 * W (m + 1) * W (m + 1 + 2) -
          W (m + 1 - 2) * W (m + 1) * W (m + 1 + 1) ^ 2) * hW.odd n' -
        (W (m + n') * W (m - n')) * e1 -
        (W (m + 2 + 1) * W (m + 2 - 1) * W (n' + 1) ^ 2 -
          W (n' + 1 + 1) * W (n' + 1 - 1) * W (m + 2) ^ 2) * e2 +
        (W (m + n' + 1) * W (m - n' - 1)) * aux_sym_7858 +
        (W (m + 2 + 1) * W (m + 2 - 1) * W n' ^ 2 - W (n' + 1) * W (n' - 1) * W (m + 2) ^ 2) * aux_sym_755

private lemma aux_lem_20651 [IsDomain R] {W : ℤ → R} (hW : AuxStruct35 W) (hb : W 2 ≠ 0)
    (k l : ℤ) : auxDef_14101 W k l := by
  have key : ∀ n : ℕ, (∀ k l : ℤ, |k| + |l| < (n : ℤ) → auxDef_14101 W k l) ∧
      (∀ x y : ℤ, |2 * x + 1| + |2 * y + 1| < 2 * (n : ℤ) → auxDef_10193 W x y) := by
    intro n
    induction n with
    | zero =>
      refine ⟨fun k l h ↦ ?_, fun x y h ↦ ?_⟩
      · have := abs_nonneg k; have := abs_nonneg l; push_cast at h; omega
      · have := abs_nonneg (2 * x + 1); have := abs_nonneg (2 * y + 1); push_cast at h; omega
    | succ n ih =>
      obtain ⟨h_step_34965, h_step_54326⟩ := ih
      have hE : ∀ k l : ℤ, 0 ≤ l → l ≤ k → k + l ≤ (n : ℤ) → auxDef_14101 W k l :=
        fun k l h1 h2 h3 ↦ aux_sym_5485 hW hb n h_step_34965 h_step_54326 k l h1 h2 h3
      have hO : ∀ x y : ℤ, 0 ≤ x → 0 ≤ y → x + y < (n : ℤ) → auxDef_10193 W x y := by
        intro x y hx hy hs
        rcases le_total y x with h' | h'
        · exact aux_lem_20019 hW n h_step_34965 x y hy h' hs
        · exact (aux_iff_lem_1601 hW _ _).mpr (aux_lem_20019 hW n h_step_34965 y x hx h' (by omega))
      refine ⟨fun k l h ↦ ?_, fun x y h ↦ ?_⟩
      · have habs : auxDef_14101 W |k| |l| := by
          have := abs_nonneg k; have := abs_nonneg l
          rcases le_total |l| |k| with h' | h'
          · exact hE _ _ (abs_nonneg _) h' (by push_cast at h; omega)
          · exact (aux_iff_lem_754 hW _ _).mpr (hE _ _ (abs_nonneg _) h' (by push_cast at h; omega))
        have hneg : ∀ a b, auxDef_14101 W (-a) b ↔ auxDef_14101 W a b := fun a b ↦ by
          rw [← aux_iff_lem_754 hW, aux_iff_lem_1239 hW, aux_iff_lem_754 hW]
        rcases le_or_gt 0 k with hk | hk <;> rcases le_or_gt 0 l with hl | hl
        · rwa [abs_of_nonneg hk, abs_of_nonneg hl] at habs
        · rwa [abs_of_nonneg hk, abs_of_neg hl, aux_iff_lem_1239 hW] at habs
        · rwa [abs_of_neg hk, abs_of_nonneg hl, hneg] at habs
        · rwa [abs_of_neg hk, abs_of_neg hl, hneg, aux_iff_lem_1239 hW] at habs
      · push_cast at h
        rcases le_or_gt 0 x with hx | hx <;> rcases le_or_gt 0 y with hy | hy
        · rw [abs_of_nonneg (by omega), abs_of_nonneg (by omega)] at h
          exact hO x y hx hy (by omega)
        · rw [abs_of_nonneg (by omega), abs_of_neg (by omega)] at h
          have := (aux_iff_lem_2105 hW x (-1 - y)).mpr (hO x (-1 - y) hx (by omega) (by omega))
          rwa [show -1 - (-1 - y) = y by ring] at this
        · rw [abs_of_neg (by omega), abs_of_nonneg (by omega)] at h
          have := (aux_iff_lem_2105 hW y (-1 - x)).mpr (hO y (-1 - x) hy (by omega) (by omega))
          rw [show -1 - (-1 - x) = x by ring] at this
          exact (aux_iff_lem_1601 hW _ _).mpr this
        · rw [abs_of_neg (by omega), abs_of_neg (by omega)] at h
          have := (aux_iff_lem_2105 hW (-1 - x) (-1 - y)).mpr
            (hO (-1 - x) (-1 - y) (by omega) (by omega) (by omega))
          rw [show -1 - (-1 - y) = y by ring] at this
          have := (aux_iff_lem_2105 hW y (-1 - x)).mpr ((aux_iff_lem_1601 hW _ _).mpr this)
          rw [show -1 - (-1 - x) = x by ring] at this
          exact (aux_iff_lem_1601 hW _ _).mpr this
  exact (key ((|k| + |l|).toNat + 1)).1 k l (by
    have := abs_nonneg k; have := abs_nonneg l; push_cast; omega)

end Induction

theorem aux_sym_1949 {R : Type*} [CommRing R] (b c d : R) (k l : ℤ) :
    normEDS b c d (k + l) * normEDS b c d (k - l) =
      normEDS b c d (k + 1) * normEDS b c d (k - 1) * normEDS b c d l ^ 2 -
        normEDS b c d (l + 1) * normEDS b c d (l - 1) * normEDS b c d k ^ 2 := by
  have hU := aux_lem_20651 (W := normEDS (X 0 : MvPolynomial (Fin 3) ℤ) (X 1) (X 2))
    ⟨by simp, by simp, fun n ↦ by simp,
      fun m ↦ by rw [normEDS_two]; exact normEDS_even _ _ _ m,
      fun m ↦ normEDS_odd _ _ _ m⟩ (by rw [normEDS_two]; exact X_ne_zero 0) k l
  unfold auxDef_14101 at hU
  have := congrArg (aeval ![b, c, d]) hU
  simpa only [map_mul, map_sub, map_pow, map_normEDS, aeval_X, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] using this

theorem aux_lem_5861 {R : Type*} [CommRing R] (b c d : R) (m : ℤ) :
    normEDS b c d (m + 2) * normEDS b c d (m - 2) =
      b ^ 2 * normEDS b c d (m + 1) * normEDS b c d (m - 1) - c * normEDS b c d m ^ 2 := by
  have h := aux_sym_1949 b c d m 2
  rw [show (2 : ℤ) + 1 = 3 by norm_num, show (2 : ℤ) - 1 = 1 by norm_num, normEDS_two,
    normEDS_three, normEDS_one] at h
  linear_combination h

theorem aux_lem_2881 : auxDef_6011 :=
  fun _ _ b c d ↦ aux_sym_7852 _ (aux_sym_1949 b c d)

end AuxNs3019
