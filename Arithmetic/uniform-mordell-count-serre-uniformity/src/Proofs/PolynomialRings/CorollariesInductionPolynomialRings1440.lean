module
public import Proofs.AbelianHeights.CorollariesAbelianHeightsStruct118

@[expose] public section

namespace Corollaries

open MvPolynomial

theorem polynomial_rings_prop_lem_1440 {R : Type*} [CommRing R] (W : ℤ → R)
    (h : ∀ k l : ℤ, W (k + l) * W (k - l) =
      W (k + 1) * W (k - 1) * W l ^ 2 - W (l + 1) * W (l - 1) * W k ^ 2) :
    IsEllipticSequence W := by
  intro p q r
  simp only [IsEllipticNet.rel, add_zero]
  linear_combination W r ^ 2 * h p q - W q ^ 2 * h p r + W p ^ 2 * h q r

section Induction

variable {R : Type*} [CommRing R]

private def IsPolynomialRingsEqPred1688 (W : ℤ → R) (k l : ℤ) : Prop :=
  W (k + l) * W (k - l) = W (k + 1) * W (k - 1) * W l ^ 2 - W (l + 1) * W (l - 1) * W k ^ 2

private def IsPolynomialRingsEqPred1202 (W : ℤ → R) (x y : ℤ) : Prop :=
  W 2 * (W (x + y + 1) * W (x - y)) =
    W (x + 2) * W (x - 1) * (W (y + 1) * W y) - W (x + 1) * W x * (W (y + 2) * W (y - 1))

private structure PolynomialRingsStruct24 (W : ℤ → R) : Prop where
  zero : W 0 = 0
  one : W 1 = 1
  neg : ∀ n, W (-n) = -W n
  even : ∀ m, W (2 * m) * W 2 =
    W (m - 1) ^ 2 * W m * W (m + 2) - W (m - 2) * W m * W (m + 1) ^ 2
  odd : ∀ m, W (2 * m + 1) = W (m + 2) * W m ^ 3 - W (m - 1) * W (m + 1) ^ 3

private lemma polynomial_rings_iff_lem_314 {W : ℤ → R} (hW : PolynomialRingsStruct24 W) (k l : ℤ) :
    IsPolynomialRingsEqPred1688 W k (-l) ↔ IsPolynomialRingsEqPred1688 W k l := by
  unfold IsPolynomialRingsEqPred1688
  rw [show k + -l = k - l by ring, show k - -l = k + l by ring, show -l + 1 = -(l - 1) by ring,
    show -l - 1 = -(l + 1) by ring, hW.neg, hW.neg, hW.neg]
  constructor <;> intro h <;> linear_combination h

private lemma polynomial_rings_iff_lem_194 {W : ℤ → R} (hW : PolynomialRingsStruct24 W) (k l : ℤ) :
    IsPolynomialRingsEqPred1688 W l k ↔ IsPolynomialRingsEqPred1688 W k l := by
  unfold IsPolynomialRingsEqPred1688
  rw [show l + k = k + l by ring, show l - k = -(k - l) by ring, hW.neg]
  constructor <;> intro h <;> linear_combination -h

private lemma polynomial_rings_iff_lem_438 {W : ℤ → R} (hW : PolynomialRingsStruct24 W) (x y : ℤ) :
    IsPolynomialRingsEqPred1202 W y x ↔ IsPolynomialRingsEqPred1202 W x y := by
  unfold IsPolynomialRingsEqPred1202
  rw [show y + x + 1 = x + y + 1 by ring, show y - x = -(x - y) by ring, hW.neg]
  constructor <;> intro h <;> linear_combination -h

private lemma polynomial_rings_iff_lem_568 {W : ℤ → R} (hW : PolynomialRingsStruct24 W) (x y : ℤ) :
    IsPolynomialRingsEqPred1202 W x (-1 - y) ↔ IsPolynomialRingsEqPred1202 W x y := by
  unfold IsPolynomialRingsEqPred1202
  rw [show x + (-1 - y) + 1 = x - y by ring, show x - (-1 - y) = x + y + 1 by ring,
    show -1 - y + 1 = -y by ring, show -1 - y + 2 = -(y - 1) by ring,
    show -1 - y - 1 = -(y + 2) by ring, show -1 - y = -(y + 1) by ring,
    hW.neg, hW.neg, hW.neg, hW.neg]
  constructor <;> intro h <;> linear_combination h

private lemma polynomial_rings_prop_of_abs_lem_24 [IsDomain R] {W : ℤ → R} (hW : PolynomialRingsStruct24 W) (hb : W 2 ≠ 0)
    (n : ℕ)
    (h_step_hyp_39592 : ∀ k l : ℤ, |k| + |l| < (n : ℤ) → IsPolynomialRingsEqPred1688 W k l)
    (h_step_hyp_61396 : ∀ x y : ℤ, |2 * x + 1| + |2 * y + 1| < 2 * (n : ℤ) → IsPolynomialRingsEqPred1202 W x y)
    (k l : ℤ) (hl : 0 ≤ l) (hlk : l ≤ k) (hn : k + l ≤ n) : IsPolynomialRingsEqPred1688 W k l := by
  have hm1 : W (-1) = -1 := by rw [hW.neg, hW.one]
  rcases (show l = 0 ∨ l = 1 ∨ k = l ∨ k = l + 1 ∨ k = l + 2 ∨
      (2 ≤ l ∧ l + 3 ≤ k) by omega) with
    h | h | h | h | h | ⟨h2, h3⟩
  · subst h; unfold IsPolynomialRingsEqPred1688
    ring_nf; simp only [hW.zero, hW.one, hm1, mul_one]; ring_nf
  · subst h; unfold IsPolynomialRingsEqPred1688
    ring_nf; simp only [hW.zero, hW.one, mul_zero, zero_mul]; ring_nf
  · subst h; unfold IsPolynomialRingsEqPred1688
    ring_nf; simp only [hW.zero, mul_zero]
  · subst h; unfold IsPolynomialRingsEqPred1688
    linear_combination (norm := ring_nf) hW.odd l + W (2 * l + 1) * hW.one
  · subst h; unfold IsPolynomialRingsEqPred1688
    linear_combination (norm := ring_nf) hW.even (l + 1)
  · rcases Int.even_or_odd (k + l) with ⟨j, hj⟩ | ⟨j, hj⟩
    · obtain ⟨m, n', rfl, rfl⟩ : ∃ m n' : ℤ, k = m + n' ∧ l = m - n' :=
        ⟨j, j - l, by omega, by omega⟩
      have g1 := h_step_hyp_61396 m n' (by
        rw [abs_of_nonneg (by omega), abs_of_nonneg (by omega)]; omega)
      have g2 := h_step_hyp_61396 (m - 1) (n' - 1) (by
        rw [abs_of_nonneg (by omega), abs_of_nonneg (by omega)]; omega)
      have coreArithmeticDef_2204 := h_step_hyp_61396 m (n' - 1) (by
        rw [abs_of_nonneg (by omega), abs_of_nonneg (by omega)]; omega)
      have artin_galois_eq_lem_10278 := h_step_hyp_61396 (m - 1) n' (by
        rw [abs_of_nonneg (by omega), abs_of_nonneg (by omega)]; omega)
      unfold IsPolynomialRingsEqPred1202 at g1 g2 coreArithmeticDef_2204 artin_galois_eq_lem_10278
      unfold IsPolynomialRingsEqPred1688
      apply mul_left_cancel₀ (pow_ne_zero 2 hb)
      linear_combination (norm := ring_nf) (W (2 * n') * W 2) * hW.even m +
        (W (m - 1) ^ 2 * W m * W (m + 2) - W (m - 2) * W m * W (m + 1) ^ 2) * hW.even n' -
        (W 2 * (W (m + n' - 1) * W (m - n'))) * g1 -
        (W (m + 2) * W (m - 1) * (W (n' + 1) * W n') -
          W (m + 1) * W m * (W (n' + 2) * W (n' - 1))) * g2 +
        (W 2 * (W (m + n') * W (m - n' - 1))) * coreArithmeticDef_2204 +
        (W (m + 2) * W (m - 1) * (W (n' - 1 + 1) * W (n' - 1)) -
          W (m + 1) * W m * (W (n' - 1 + 2) * W (n' - 1 - 1))) * artin_galois_eq_lem_10278
    · obtain ⟨m, n', rfl, rfl⟩ : ∃ m n' : ℤ, k = m + n' + 1 ∧ l = m - n' :=
        ⟨j, j - l, by omega, by omega⟩
      have e1 := h_step_hyp_39592 (m + 1) (n' + 1) (by
        rw [abs_of_nonneg (by omega), abs_of_nonneg (by omega)]; omega)
      have e2 := h_step_hyp_39592 m n' (by
        rw [abs_of_nonneg (by omega), abs_of_nonneg (by omega)]; omega)
      have matrix_linear_eq_lem_9940 := h_step_hyp_39592 (m + 1) n' (by
        rw [abs_of_nonneg (by omega), abs_of_nonneg (by omega)]; omega)
      have matrix_linear_eq_lem_662 := h_step_hyp_39592 m (n' + 1) (by
        rw [abs_of_nonneg (by omega), abs_of_nonneg (by omega)]; omega)
      unfold IsPolynomialRingsEqPred1688 at e1 e2 matrix_linear_eq_lem_9940 matrix_linear_eq_lem_662 ⊢
      linear_combination (norm := ring_nf) W (2 * n' + 1) * hW.odd m +
        (W (m + 2) * W m ^ 3 - W (m - 1) * W (m + 1) ^ 3) * hW.odd n' -
        (W (m + n') * W (m - n')) * e1 -
        (W (m + 1 + 1) * W (m + 1 - 1) * W (n' + 1) ^ 2 -
          W (n' + 1 + 1) * W (n' + 1 - 1) * W (m + 1) ^ 2) * e2 +
        (W (m + n' + 1) * W (m - n' - 1)) * matrix_linear_eq_lem_9940 +
        (W (m + 1 + 1) * W (m + 1 - 1) * W n' ^ 2 - W (n' + 1) * W (n' - 1) * W (m + 1) ^ 2) * matrix_linear_eq_lem_662

private lemma polynomial_rings_prop_of_abs_lem_32 {W : ℤ → R} (hW : PolynomialRingsStruct24 W) (n : ℕ)
    (h_step_hyp_39592 : ∀ k l : ℤ, |k| + |l| < (n : ℤ) → IsPolynomialRingsEqPred1688 W k l)
    (x y : ℤ) (hy : 0 ≤ y) (hyx : y ≤ x) (hn : x + y < n) : IsPolynomialRingsEqPred1202 W x y := by
  have hm1 : W (-1) = -1 := by rw [hW.neg, hW.one]
  rcases (show y = 0 ∨ y = 1 ∨ x = y ∨ x = y + 1 ∨ (2 ≤ y ∧ y + 2 ≤ x) by omega) with
    h | h | h | h | ⟨h2, h3⟩
  · subst h; unfold IsPolynomialRingsEqPred1202
    ring_nf; simp only [hW.zero, hW.one, hm1, mul_zero, mul_one]; ring_nf
  · subst h; unfold IsPolynomialRingsEqPred1202
    ring_nf; simp only [hW.zero, hW.one, mul_zero, mul_one]; ring_nf
  · subst h; unfold IsPolynomialRingsEqPred1202
    ring_nf; simp only [hW.zero, mul_zero]
  · subst h; unfold IsPolynomialRingsEqPred1202
    linear_combination (norm := ring_nf) hW.even (y + 1) + W 2 * W (2 * y + 2) * hW.one
  · rcases Int.even_or_odd (x + y) with ⟨j, hj⟩ | ⟨j, hj⟩
    · obtain ⟨m, n', rfl, rfl⟩ : ∃ m n' : ℤ, x = m + n' ∧ y = m - n' :=
        ⟨j, j - y, by omega, by omega⟩
      have e1 := h_step_hyp_39592 (m + 1) (n' + 1) (by
        rw [abs_of_nonneg (by omega), abs_of_nonneg (by omega)]; omega)
      have e2 := h_step_hyp_39592 m (n' - 1) (by
        rw [abs_of_nonneg (by omega), abs_of_nonneg (by omega)]; omega)
      have matrix_linear_eq_lem_9940 := h_step_hyp_39592 m (n' + 1) (by
        rw [abs_of_nonneg (by omega), abs_of_nonneg (by omega)]; omega)
      have matrix_linear_eq_lem_662 := h_step_hyp_39592 (m + 1) (n' - 1) (by
        rw [abs_of_nonneg (by omega), abs_of_nonneg (by omega)]; omega)
      unfold IsPolynomialRingsEqPred1688 at e1 e2 matrix_linear_eq_lem_9940 matrix_linear_eq_lem_662
      unfold IsPolynomialRingsEqPred1202
      linear_combination (norm := ring_nf) (W 2 * W (2 * n')) * hW.odd m +
        (W (m + 2) * W m ^ 3 - W (m - 1) * W (m + 1) ^ 3) * hW.even n' -
        (W (m + n' - 1) * W (m - n' + 1)) * e1 -
        (W (m + 1 + 1) * W (m + 1 - 1) * W (n' + 1) ^ 2 -
          W (n' + 1 + 1) * W (n' + 1 - 1) * W (m + 1) ^ 2) * e2 +
        (W (m + n') * W (m - n' + 2)) * matrix_linear_eq_lem_9940 +
        (W (m + 1) * W (m - 1) * W (n' + 1) ^ 2 - W (n' + 1 + 1) * W (n' + 1 - 1) * W m ^ 2) * matrix_linear_eq_lem_662
    · obtain ⟨m, n', rfl, rfl⟩ : ∃ m n' : ℤ, x = m + n' + 1 ∧ y = m - n' :=
        ⟨j, j - y, by omega, by omega⟩
      have e1 := h_step_hyp_39592 (m + 2) (n' + 1) (by
        rw [abs_of_nonneg (by omega), abs_of_nonneg (by omega)]; omega)
      have e2 := h_step_hyp_39592 m n' (by
        rw [abs_of_nonneg (by omega), abs_of_nonneg (by omega)]; omega)
      have matrix_linear_eq_lem_9940 := h_step_hyp_39592 (m + 2) n' (by
        rw [abs_of_nonneg (by omega), abs_of_nonneg (by omega)]; omega)
      have matrix_linear_eq_lem_662 := h_step_hyp_39592 m (n' + 1) (by
        rw [abs_of_nonneg (by omega), abs_of_nonneg (by omega)]; omega)
      unfold IsPolynomialRingsEqPred1688 at e1 e2 matrix_linear_eq_lem_9940 matrix_linear_eq_lem_662
      unfold IsPolynomialRingsEqPred1202
      linear_combination (norm := ring_nf) W (2 * n' + 1) * hW.even (m + 1) +
        (W (m + 1 - 1) ^ 2 * W (m + 1) * W (m + 1 + 2) -
          W (m + 1 - 2) * W (m + 1) * W (m + 1 + 1) ^ 2) * hW.odd n' -
        (W (m + n') * W (m - n')) * e1 -
        (W (m + 2 + 1) * W (m + 2 - 1) * W (n' + 1) ^ 2 -
          W (n' + 1 + 1) * W (n' + 1 - 1) * W (m + 2) ^ 2) * e2 +
        (W (m + n' + 1) * W (m - n' - 1)) * matrix_linear_eq_lem_9940 +
        (W (m + 2 + 1) * W (m + 2 - 1) * W n' ^ 2 - W (n' + 1) * W (n' - 1) * W (m + 2) ^ 2) * matrix_linear_eq_lem_662

private lemma polynomial_rings_prop_lem_1268 [IsDomain R] {W : ℤ → R} (hW : PolynomialRingsStruct24 W) (hb : W 2 ≠ 0)
    (k l : ℤ) : IsPolynomialRingsEqPred1688 W k l := by
  have key : ∀ n : ℕ, (∀ k l : ℤ, |k| + |l| < (n : ℤ) → IsPolynomialRingsEqPred1688 W k l) ∧
      (∀ x y : ℤ, |2 * x + 1| + |2 * y + 1| < 2 * (n : ℤ) → IsPolynomialRingsEqPred1202 W x y) := by
    intro n
    induction n with
    | zero =>
      refine ⟨fun k l h ↦ ?_, fun x y h ↦ ?_⟩
      · have := abs_nonneg k; have := abs_nonneg l; push_cast at h; omega
      · have := abs_nonneg (2 * x + 1); have := abs_nonneg (2 * y + 1); push_cast at h; omega
    | succ n ih =>
      obtain ⟨h_step_hyp_39592, h_step_hyp_61396⟩ := ih
      have hE : ∀ k l : ℤ, 0 ≤ l → l ≤ k → k + l ≤ (n : ℤ) → IsPolynomialRingsEqPred1688 W k l :=
        fun k l h1 h2 h3 ↦ polynomial_rings_prop_of_abs_lem_24 hW hb n h_step_hyp_39592 h_step_hyp_61396 k l h1 h2 h3
      have hO : ∀ x y : ℤ, 0 ≤ x → 0 ≤ y → x + y < (n : ℤ) → IsPolynomialRingsEqPred1202 W x y := by
        intro x y hx hy hs
        rcases le_total y x with h' | h'
        · exact polynomial_rings_prop_of_abs_lem_32 hW n h_step_hyp_39592 x y hy h' hs
        · exact (polynomial_rings_iff_lem_438 hW _ _).mpr (polynomial_rings_prop_of_abs_lem_32 hW n h_step_hyp_39592 y x hx h' (by omega))
      refine ⟨fun k l h ↦ ?_, fun x y h ↦ ?_⟩
      · have habs : IsPolynomialRingsEqPred1688 W |k| |l| := by
          have := abs_nonneg k; have := abs_nonneg l
          rcases le_total |l| |k| with h' | h'
          · exact hE _ _ (abs_nonneg _) h' (by push_cast at h; omega)
          · exact (polynomial_rings_iff_lem_194 hW _ _).mpr (hE _ _ (abs_nonneg _) h' (by push_cast at h; omega))
        have hneg : ∀ a b, IsPolynomialRingsEqPred1688 W (-a) b ↔ IsPolynomialRingsEqPred1688 W a b := fun a b ↦ by
          rw [← polynomial_rings_iff_lem_194 hW, polynomial_rings_iff_lem_314 hW, polynomial_rings_iff_lem_194 hW]
        rcases le_or_gt 0 k with hk | hk <;> rcases le_or_gt 0 l with hl | hl
        · rwa [abs_of_nonneg hk, abs_of_nonneg hl] at habs
        · rwa [abs_of_nonneg hk, abs_of_neg hl, polynomial_rings_iff_lem_314 hW] at habs
        · rwa [abs_of_neg hk, abs_of_nonneg hl, hneg] at habs
        · rwa [abs_of_neg hk, abs_of_neg hl, hneg, polynomial_rings_iff_lem_314 hW] at habs
      · push_cast at h
        rcases le_or_gt 0 x with hx | hx <;> rcases le_or_gt 0 y with hy | hy
        · rw [abs_of_nonneg (by omega), abs_of_nonneg (by omega)] at h
          exact hO x y hx hy (by omega)
        · rw [abs_of_nonneg (by omega), abs_of_neg (by omega)] at h
          have := (polynomial_rings_iff_lem_568 hW x (-1 - y)).mpr (hO x (-1 - y) hx (by omega) (by omega))
          rwa [show -1 - (-1 - y) = y by ring] at this
        · rw [abs_of_neg (by omega), abs_of_nonneg (by omega)] at h
          have := (polynomial_rings_iff_lem_568 hW y (-1 - x)).mpr (hO y (-1 - x) hy (by omega) (by omega))
          rw [show -1 - (-1 - x) = x by ring] at this
          exact (polynomial_rings_iff_lem_438 hW _ _).mpr this
        · rw [abs_of_neg (by omega), abs_of_neg (by omega)] at h
          have := (polynomial_rings_iff_lem_568 hW (-1 - x) (-1 - y)).mpr
            (hO (-1 - x) (-1 - y) (by omega) (by omega) (by omega))
          rw [show -1 - (-1 - y) = y by ring] at this
          have := (polynomial_rings_iff_lem_568 hW y (-1 - x)).mpr ((polynomial_rings_iff_lem_438 hW _ _).mpr this)
          rw [show -1 - (-1 - x) = x by ring] at this
          exact (polynomial_rings_iff_lem_438 hW _ _).mpr this
  exact (key ((|k| + |l|).toNat + 1)).1 k l (by
    have := abs_nonneg k; have := abs_nonneg l; push_cast; omega)

end Induction

theorem polynomial_rings_eq_lem_1108 {R : Type*} [CommRing R] (b c d : R) (k l : ℤ) :
    normEDS b c d (k + l) * normEDS b c d (k - l) =
      normEDS b c d (k + 1) * normEDS b c d (k - 1) * normEDS b c d l ^ 2 -
        normEDS b c d (l + 1) * normEDS b c d (l - 1) * normEDS b c d k ^ 2 := by
  have hU := polynomial_rings_prop_lem_1268 (W := normEDS (X 0 : MvPolynomial (Fin 3) ℤ) (X 1) (X 2))
    ⟨by simp, by simp, fun n ↦ by simp,
      fun m ↦ by rw [normEDS_two]; exact normEDS_even _ _ _ m,
      fun m ↦ normEDS_odd _ _ _ m⟩ (by rw [normEDS_two]; exact X_ne_zero 0) k l
  unfold IsPolynomialRingsEqPred1688 at hU
  have := congrArg (aeval ![b, c, d]) hU
  simpa only [map_mul, map_sub, map_pow, map_normEDS, aeval_X, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] using this

theorem polynomial_rings_eq_lem_1238 {R : Type*} [CommRing R] (b c d : R) (m : ℤ) :
    normEDS b c d (m + 2) * normEDS b c d (m - 2) =
      b ^ 2 * normEDS b c d (m + 1) * normEDS b c d (m - 1) - c * normEDS b c d m ^ 2 := by
  have h := polynomial_rings_eq_lem_1108 b c d m 2
  rw [show (2 : ℤ) + 1 = 3 by norm_num, show (2 : ℤ) - 1 = 1 by norm_num, normEDS_two,
    normEDS_three, normEDS_one] at h
  linear_combination h

theorem polynomial_rings_eq_lem_592 : AbelianHeightsStruct118 :=
  fun _ _ b c d ↦ polynomial_rings_prop_lem_1440 _ (polynomial_rings_eq_lem_1108 b c d)

end Corollaries
