import Proofs.NumberField.NumberFieldPolyRingHom10

noncomputable section

namespace aux_sym_5167.AuxNs191.AuxNs80

open aux_sym_5167.AuxNs191.AuxNs380 Polynomial

private theorem eq_of_complex_lem_994 {s : ℕ} {x : Fin s → ℂ} (hx : ∀ j, x j ≠ 0)
    (v w : Fin s → ℤ) : complexProdDef_11 x (v + w) = complexProdDef_11 x v * complexProdDef_11 x w := by
  simp only [complexProdDef_11, Pi.add_apply, zpow_add₀ (hx _), Finset.prod_mul_distrib]

private theorem eq_of_complex_lem_235 {s : ℕ} (x : Fin s → ℂ) (j : Fin s) (k : ℤ) :
    complexProdDef_11 x (Pi.single j k) = x j ^ k := by
  unfold complexProdDef_11
  rw [Finset.prod_eq_single j]
  · simp
  · intro l _ hl
    simp [Pi.single_eq_of_ne hl]
  · simp

private def auxDef_1320 (D : ℕ) (t : ℤ) : ℤ := max 0 (2 * |t| - D)

private def sumDef_200 {s : ℕ} (D : ℕ) (v : Fin s → ℤ) : ℤ := ∑ j, auxDef_1320 D (v j)

private def finsetCardDef_2 {s : ℕ} (D : ℕ) (v : Fin s → ℤ) : ℤ :=
  ((Finset.univ.filter fun j => ¬(-(D : ℤ) ≤ v j ∧ v j < D)).card : ℤ)

private def auxDef_463 {s : ℕ} (D : ℕ) (v : Fin s → ℤ) : ℤ :=
  sumDef_200 D v * (s + 1) + finsetCardDef_2 D v

private theorem aux_le_lem_166 (D : ℕ) (t : ℤ) : 0 ≤ auxDef_1320 D t := le_max_left _ _

private theorem aux_le_lem_3593 {s : ℕ} (D : ℕ) (v : Fin s → ℤ) : 0 ≤ sumDef_200 D v :=
  Finset.sum_nonneg fun j _ => aux_le_lem_166 D (v j)

private theorem aux_le_lem_9025 {s : ℕ} (D : ℕ) (v : Fin s → ℤ) : finsetCardDef_2 D v ≤ s := by
  unfold finsetCardDef_2
  have := Finset.card_filter_le (Finset.univ : Finset (Fin s))
    (fun j => ¬(-(D : ℤ) ≤ v j ∧ v j < D))
  simp only [Finset.card_univ, Fintype.card_fin] at this
  exact_mod_cast this

private theorem aux_le_lem_3485 {s : ℕ} (D : ℕ) (v : Fin s → ℤ) :
    0 ≤ auxDef_463 D v := by
  unfold auxDef_463 finsetCardDef_2
  have := aux_le_lem_3593 D v
  positivity

private theorem aux_le_lem_7642 {s : ℕ} (D : ℕ) (v w : Fin s → ℤ) (j : Fin s) (a b : ℤ)
    (hle : ∀ l, auxDef_1320 D (w l) ≤ auxDef_1320 D (v l) + b - if l = j then a else 0) :
    sumDef_200 D w ≤ sumDef_200 D v + s * b - a := by
  unfold sumDef_200
  calc ∑ l, auxDef_1320 D (w l) ≤ ∑ l, (auxDef_1320 D (v l) + b - if l = j then a else 0) :=
        Finset.sum_le_sum fun l _ => hle l
    _ = _ := by
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq']
        simp

private theorem aux_lt_lem_978 {s : ℕ} (D : ℕ) (v w : Fin s → ℤ)
    (h : sumDef_200 D w + 1 ≤ sumDef_200 D v) : auxDef_463 D w < auxDef_463 D v := by
  unfold auxDef_463
  have h1 := aux_le_lem_9025 D w
  have h2 : 0 ≤ finsetCardDef_2 D v := by unfold finsetCardDef_2; positivity
  have h3 : sumDef_200 D w * (s + 1) ≤ (sumDef_200 D v - 1) * (s + 1) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  nlinarith

private theorem aux_le_lem_3564 (D : ℕ) (t : ℤ) (ht : (D : ℤ) ≤ t) :
    auxDef_1320 D (t + -(2 * D : ℤ)) ≤ auxDef_1320 D t + 0 - 0 := by
  unfold auxDef_1320
  rcases abs_cases t with h | h <;> rcases abs_cases (t + -(2 * D : ℤ)) with h' | h' <;> omega

private theorem aux_le_lem_190 (D : ℕ) (t : ℤ) (hD : 1 ≤ D) (ht : 2 * (D : ℤ) ≤ t) :
    auxDef_1320 D (t + -(2 * D : ℤ)) ≤ auxDef_1320 D t + 0 - 1 := by
  unfold auxDef_1320
  rcases abs_cases t with h | h <;> rcases abs_cases (t + -(2 * D : ℤ)) with h' | h' <;> omega

private theorem aux_le_lem_10610 (D : ℕ) (t : ℤ) (ht : t < -(D : ℤ)) :
    auxDef_1320 D (t + (2 * D : ℤ)) ≤ auxDef_1320 D t + 0 - 0 := by
  unfold auxDef_1320
  rcases abs_cases t with h | h <;> rcases abs_cases (t + (2 * D : ℤ)) with h' | h' <;> omega

private theorem aux_le_lem_6267 (D : ℕ) (t : ℤ) (hD : 1 ≤ D) (ht : t < -(2 * D : ℤ)) :
    auxDef_1320 D (t + (2 * D : ℤ)) ≤ auxDef_1320 D t + 0 - 1 := by
  unfold auxDef_1320
  rcases abs_cases t with h | h <;> rcases abs_cases (t + (2 * D : ℤ)) with h' | h' <;> omega

private theorem aux_le_lem_8637 (D D₀ : ℕ) (t f : ℤ) (ht : (D : ℤ) ≤ t) (hf : |f| ≤ D₀) :
    auxDef_1320 D (t + -(D : ℤ) + f) ≤ auxDef_1320 D t + 2 * D₀ - D := by
  unfold auxDef_1320
  rcases abs_cases f with hf' | hf' <;> rcases abs_cases t with h | h <;>
    rcases abs_cases (t + -(D : ℤ) + f) with h' | h' <;> omega

private theorem aux_le_lem_3710 (D D₀ : ℕ) (t f : ℤ) (ht : t < -(D : ℤ)) (hf : |f| ≤ D₀) :
    auxDef_1320 D (t + (D : ℤ) + f) ≤ auxDef_1320 D t + 2 * D₀ - D := by
  unfold auxDef_1320
  rcases abs_cases f with hf' | hf' <;> rcases abs_cases t with h | h <;>
    rcases abs_cases (t + (D : ℤ) + f) with h' | h' <;> omega

private theorem aux_le_lem_989 (D D₀ : ℕ) (t f : ℤ) (hf : |f| ≤ D₀) :
    auxDef_1320 D (t + f) ≤ auxDef_1320 D t + 2 * D₀ - 0 := by
  unfold auxDef_1320
  rcases abs_cases f with hf' | hf' <;> rcases abs_cases t with h | h <;>
    rcases abs_cases (t + f) with h' | h' <;> omega

private theorem aux_lt_lem_251 {s : ℕ} (D : ℕ) (hD : 1 ≤ D) (v : Fin s → ℤ)
    (j : Fin s) (hj : (D : ℤ) ≤ v j) :
    auxDef_463 D (v + Pi.single j (-(2 * D : ℤ))) < auxDef_463 D v := by
  by_cases h_step_54295 : 2 * (D : ℤ) ≤ v j
  · apply aux_lt_lem_978
    have := aux_le_lem_7642 D v (v + Pi.single j (-(2 * D : ℤ))) j 1 0 (fun l => by
      by_cases hl : l = j
      · subst hl; simpa using aux_le_lem_190 D (v l) hD h_step_54295
      · simp [hl])
    linarith
  · have hΦ := aux_le_lem_7642 D v (v + Pi.single j (-(2 * D : ℤ))) j 0 0 (fun l => by
      by_cases hl : l = j
      · subst hl; simpa using aux_le_lem_3564 D (v l) hj
      · simp [hl])
    have hout : finsetCardDef_2 D (v + Pi.single j (-(2 * D : ℤ))) < finsetCardDef_2 D v := by
      unfold finsetCardDef_2
      have hss : (Finset.univ.filter fun l =>
          ¬(-(D : ℤ) ≤ (v + Pi.single j (-(2 * D : ℤ)) : Fin s → ℤ) l ∧
          (v + Pi.single j (-(2 * D : ℤ)) : Fin s → ℤ) l < D)) ⊂
          Finset.univ.filter fun l => ¬(-(D : ℤ) ≤ v l ∧ v l < D) := by
        rw [Finset.ssubset_iff_of_subset]
        · exact ⟨j, by simp; omega, by simp; omega⟩
        · intro l hl
          by_cases hlj : l = j
          · subst hlj; simp at hl; omega
          · simpa [Pi.single_eq_of_ne hlj] using hl
      exact_mod_cast Finset.card_lt_card hss
    unfold auxDef_463
    have : sumDef_200 D (v + Pi.single j (-(2 * D : ℤ))) * (s + 1) ≤ sumDef_200 D v * (s + 1) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith

private theorem aux_lt_lem_352 {s : ℕ} (D : ℕ) (hD : 1 ≤ D) (v : Fin s → ℤ)
    (j : Fin s) (hj : v j < -(D : ℤ)) :
    auxDef_463 D (v + Pi.single j (2 * D : ℤ)) < auxDef_463 D v := by
  by_cases h_step_54295 : v j < -(2 * D : ℤ)
  · apply aux_lt_lem_978
    have := aux_le_lem_7642 D v (v + Pi.single j (2 * D : ℤ)) j 1 0 (fun l => by
      by_cases hl : l = j
      · subst hl; simpa using aux_le_lem_6267 D (v l) hD h_step_54295
      · simp [hl])
    linarith
  · have hΦ := aux_le_lem_7642 D v (v + Pi.single j (2 * D : ℤ)) j 0 0 (fun l => by
      by_cases hl : l = j
      · subst hl; simpa using aux_le_lem_10610 D (v l) hj
      · simp [hl])
    have hout : finsetCardDef_2 D (v + Pi.single j (2 * D : ℤ)) < finsetCardDef_2 D v := by
      unfold finsetCardDef_2
      have hss : (Finset.univ.filter fun l =>
          ¬(-(D : ℤ) ≤ (v + Pi.single j (2 * D : ℤ) : Fin s → ℤ) l ∧
          (v + Pi.single j (2 * D : ℤ) : Fin s → ℤ) l < D)) ⊂
          Finset.univ.filter fun l => ¬(-(D : ℤ) ≤ v l ∧ v l < D) := by
        rw [Finset.ssubset_iff_of_subset]
        · exact ⟨j, by simp; omega, by simp; omega⟩
        · intro l hl
          by_cases hlj : l = j
          · subst hlj; simp at hl; omega
          · simpa [Pi.single_eq_of_ne hlj] using hl
      exact_mod_cast Finset.card_lt_card hss
    unfold auxDef_463
    have : sumDef_200 D (v + Pi.single j (2 * D : ℤ)) * (s + 1) ≤ sumDef_200 D v * (s + 1) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith

private theorem aux_lt_lem_685 {s : ℕ} (D D₀ : ℕ) (hD : (D : ℤ) = 2 * s * D₀ + 1)
    (v f : Fin s → ℤ) (j : Fin s) (hj : (D : ℤ) ≤ v j) (hf : ∀ l, |f l| ≤ D₀) :
    auxDef_463 D (v + Pi.single j (-(D : ℤ)) + f) < auxDef_463 D v := by
  apply aux_lt_lem_978
  have := aux_le_lem_7642 D v (v + Pi.single j (-(D : ℤ)) + f) j D (2 * D₀) (fun l => by
    by_cases hl : l = j
    · subst hl; simpa using aux_le_lem_8637 D D₀ (v l) (f l) hj (hf l)
    · simpa [hl, Pi.single_eq_of_ne hl] using aux_le_lem_989 D D₀ (v l) (f l) (hf l))
  linarith

private theorem aux_lt_lem_72 {s : ℕ} (D D₀ : ℕ) (hD : (D : ℤ) = 2 * s * D₀ + 1)
    (v f : Fin s → ℤ) (j : Fin s) (hj : v j < -(D : ℤ)) (hf : ∀ l, |f l| ≤ D₀) :
    auxDef_463 D (v + Pi.single j (D : ℤ) + f) < auxDef_463 D v := by
  apply aux_lt_lem_978
  have := aux_le_lem_7642 D v (v + Pi.single j (D : ℤ) + f) j D (2 * D₀) (fun l => by
    by_cases hl : l = j
    · subst hl; simpa using aux_le_lem_3710 D D₀ (v l) (f l) hj (hf l)
    · simpa [hl, Pi.single_eq_of_ne hl] using aux_le_lem_989 D D₀ (v l) (f l) (hf l))
  linarith

private theorem aux_lem_25037 {s : ℕ} (D₀ : ℕ)
    (a : Fin s → Fin (2 * auxDef_7611 s D₀)) (f : Fin s → ℤ) (hf : ∀ l, |f l| ≤ D₀) :
    auxDef_463 (auxDef_7611 s D₀) (auxDef_7119 (auxDef_7611 s D₀) a + f) <
      (auxDef_13713 s D₀ : ℤ) := by
  have hD : ((auxDef_7611 s D₀ : ℕ) : ℤ) = 2 * s * D₀ + 1 := by simp [auxDef_7611]
  have aux_sym_2202 : ∀ l, auxDef_1320 (auxDef_7611 s D₀) ((auxDef_7119 (auxDef_7611 s D₀) a + f) l) ≤
      (auxDef_7611 s D₀ : ℤ) + 2 * D₀ := by
    intro l
    have h1 := (a l).isLt
    have h2 := hf l
    simp only [Pi.add_apply, auxDef_7119, auxDef_1320]
    rcases abs_cases (f l) with h | h <;>
      rcases abs_cases (((a l : ℕ) : ℤ) - (auxDef_7611 s D₀ : ℤ) + f l) with h' | h' <;> omega
  have hΦ : sumDef_200 (auxDef_7611 s D₀) (auxDef_7119 (auxDef_7611 s D₀) a + f) ≤
      s * ((auxDef_7611 s D₀ : ℤ) + 2 * D₀) := by
    unfold sumDef_200
    calc _ ≤ ∑ _l : Fin s, ((auxDef_7611 s D₀ : ℤ) + 2 * D₀) := Finset.sum_le_sum fun l _ => aux_sym_2202 l
      _ = _ := by simp
  have hout := aux_le_lem_9025 (auxDef_7611 s D₀) (auxDef_7119 (auxDef_7611 s D₀) a + f)
  unfold auxDef_463
  have hmul : sumDef_200 (auxDef_7611 s D₀) (auxDef_7119 (auxDef_7611 s D₀) a + f) * (s + 1) ≤
      s * ((auxDef_7611 s D₀ : ℤ) + 2 * D₀) * (s + 1) :=
    mul_le_mul_of_nonneg_right hΦ (by positivity)
  rw [hD] at hmul
  simp only [auxDef_13713]
  push_cast
  nlinarith

private def auxDef_3586 {s : ℕ} (D : ℕ) (v : Fin s → ℤ) (aux_sym_6589 : ∀ j, -(D : ℤ) ≤ v j ∧ v j < D) :
    Fin s → Fin (2 * D) :=
  fun j => ⟨(v j + D).toNat, by have := aux_sym_6589 j; omega⟩

private theorem aux_eq_lem_1760 {s : ℕ} (D : ℕ) (v : Fin s → ℤ)
    (aux_sym_6589 : ∀ j, -(D : ℤ) ≤ v j ∧ v j < D) : auxDef_7119 D (auxDef_3586 D v aux_sym_6589) = v := by
  funext j
  have := aux_sym_6589 j
  simp only [auxDef_7119, auxDef_3586]
  omega

def aux_sym_9772 {R : Type} [CommRing R] {s m : ℕ} (D : ℕ) (c : Fin m → R)
    (e : Fin m → Fin s → ℤ) : ℕ → (Fin s → ℤ) → (Fin s → Fin (2 * D)) → R[X]
  | 0, _ => 0
  | n + 1, v =>
    if aux_sym_6589 : ∀ j, -(D : ℤ) ≤ v j ∧ v j < D then Pi.single (auxDef_3586 D v aux_sym_6589) 1
    else if hu : ∃ j, (D : ℤ) ≤ v j then fun b =>
      aux_sym_9772 D c e n (v + Pi.single hu.choose (-(2 * D : ℤ))) b +
        ∑ i, C (-(e i hu.choose : R) * c i) * X *
          aux_sym_9772 D c e n (v + Pi.single hu.choose (-(D : ℤ)) + e i) b
    else if hd : ∃ j, v j < -(D : ℤ) then fun b =>
      aux_sym_9772 D c e n (v + Pi.single hd.choose (2 * D : ℤ)) b +
        ∑ i, C ((e i hd.choose : R) * c i) * X *
          aux_sym_9772 D c e n (v + Pi.single hd.choose (D : ℤ) + e i) b
    else 0

private theorem eval_sum_of_poly_lem {R : Type} [CommRing R] {m : ℕ} {β : Type} [Fintype β]
    (σ : R →+* ℂ) (u : ℂ) (P : β → R[X]) (Q : Fin m → β → R[X]) (a : Fin m → R) (y : β → ℂ) :
    ∑ b, (P b + ∑ i, C (a i) * X * Q i b).eval₂ σ u * y b =
      ∑ b, (P b).eval₂ σ u * y b + ∑ i, σ (a i) * u * ∑ b, (Q i b).eval₂ σ u * y b := by
  simp only [eval₂_add, eval₂_finsetSum, eval₂_mul, eval₂_C, eval₂_X, add_mul,
    Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun b _ => by ring

private theorem eval_sum_lt_of_ring_hom_lem {R : Type} [CommRing R] {s m : ℕ} (D D₀ : ℕ)
    (hD : (D : ℤ) = 2 * s * D₀ + 1) (σ : R →+* ℂ) (c : Fin m → R) (e : Fin m → Fin s → ℤ)
    (he : ∀ i j, |e i j| ≤ D₀) (u : ℂ) (x : Fin s → ℂ) (hx : ∀ j, x j ≠ 0)
    (hrel : ∀ j, x j ^ (D : ℤ) - x j ^ (-(D : ℤ)) =
      -u * ∑ i, (e i j : ℂ) * σ (c i) * complexProdDef_11 x (e i)) :
    ∀ (n : ℕ) (v : Fin s → ℤ), auxDef_463 D v < n →
      ∑ b, (aux_sym_9772 D c e n v b).eval₂ σ u * complexProdDef_11 x (auxDef_7119 D b) =
        complexProdDef_11 x v := by
  intro n
  induction n with
  | zero =>
    intro v aux_sym_6589
    have := aux_le_lem_3485 D v
    push_cast at aux_sym_6589
    omega
  | succ n ih =>
    intro v aux_sym_6589
    have hD1 : 1 ≤ D := by
      have h0 : (0 : ℤ) ≤ 2 * s * D₀ := by positivity
      have h1 : (1 : ℤ) ≤ D := by linarith
      exact_mod_cast h1
    have h_step_48820 : auxDef_463 D v ≤ n := by push_cast at aux_sym_6589; omega
    rw [aux_sym_9772]
    split_ifs with aux_sym_7472 hu hd
    · rw [Finset.sum_eq_single (auxDef_3586 D v aux_sym_7472)]
      · simp [aux_eq_lem_1760]
      · intro b _ hb
        simp [Pi.single_eq_of_ne hb]
      · simp
    · rw [eval_sum_of_poly_lem]
      have hj : (D : ℤ) ≤ v hu.choose := hu.choose_spec
      generalize hu.choose = j at hj ⊢
      have h_step_7688 := aux_lt_lem_251 D hD1 v j hj
      have h_step_51285 := fun i => aux_lt_lem_685 D D₀ hD v (e i) j hj (he i)
      rw [ih _ (lt_of_lt_of_le h_step_7688 h_step_48820)]
      have h_step_6366 := fun i => ih _ (lt_of_lt_of_le (h_step_51285 i) h_step_48820)
      simp only [h_step_6366]
      have hP : complexProdDef_11 x v =
          complexProdDef_11 x (v + Pi.single j (-(D : ℤ))) * x j ^ (D : ℤ) := by
        rw [← eq_of_complex_lem_235 x j, ← eq_of_complex_lem_994 hx, add_assoc, ← Pi.single_add]
        simp
      have hM : complexProdDef_11 x (v + Pi.single j (-(2 * D : ℤ))) =
          complexProdDef_11 x (v + Pi.single j (-(D : ℤ))) * x j ^ (-(D : ℤ)) := by
        rw [← eq_of_complex_lem_235 x j, ← eq_of_complex_lem_994 hx, add_assoc, ← Pi.single_add]
        congr 3
        ring
      have hr : x j ^ (D : ℤ) = x j ^ (-(D : ℤ)) +
          -u * ∑ i, (e i j : ℂ) * σ (c i) * complexProdDef_11 x (e i) := by
        rw [← hrel j]
        ring
      rw [hP, hM, hr]
      simp only [eq_of_complex_lem_994 hx, map_mul, map_neg, map_intCast, mul_add, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by ring
    · rw [eval_sum_of_poly_lem]
      have hj : v hd.choose < -(D : ℤ) := hd.choose_spec
      generalize hd.choose = j at hj ⊢
      have h_step_7688 := aux_lt_lem_352 D hD1 v j hj
      have h_step_51285 := fun i => aux_lt_lem_72 D D₀ hD v (e i) j hj (he i)
      rw [ih _ (lt_of_lt_of_le h_step_7688 h_step_48820)]
      have h_step_6366 := fun i => ih _ (lt_of_lt_of_le (h_step_51285 i) h_step_48820)
      simp only [h_step_6366]
      have hP : complexProdDef_11 x v =
          complexProdDef_11 x (v + Pi.single j (D : ℤ)) * x j ^ (-(D : ℤ)) := by
        rw [← eq_of_complex_lem_235 x j, ← eq_of_complex_lem_994 hx, add_assoc, ← Pi.single_add]
        simp
      have hM : complexProdDef_11 x (v + Pi.single j (2 * D : ℤ)) =
          complexProdDef_11 x (v + Pi.single j (D : ℤ)) * x j ^ (D : ℤ) := by
        rw [← eq_of_complex_lem_235 x j, ← eq_of_complex_lem_994 hx, add_assoc, ← Pi.single_add]
        congr 3
        ring
      have hr : x j ^ (-(D : ℤ)) = x j ^ (D : ℤ) +
          u * ∑ i, (e i j : ℂ) * σ (c i) * complexProdDef_11 x (e i) := by
        have := hrel j
        linear_combination -this
      rw [hP, hM, hr]
      simp only [eq_of_complex_lem_994 hx, map_mul, map_intCast, mul_add, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by ring
    · exfalso
      apply aux_sym_7472
      intro j
      constructor
      · by_contra h
        exact hd ⟨j, by omega⟩
      · by_contra h
        exact hu ⟨j, by omega⟩

private theorem poly_sum_le_lem_9 {R : Type} [CommRing R] {m : ℕ} (n : ℕ) (P : R[X])
    (Q : Fin m → R[X]) (a : Fin m → R) (hP : P.natDegree ≤ n) (hQ : ∀ i, (Q i).natDegree ≤ n) :
    (P + ∑ i, C (a i) * X * Q i).natDegree ≤ n + 1 := by
  refine (natDegree_add_le _ _).trans (max_le (hP.trans (Nat.le_succ n)) ?_)
  refine natDegree_sum_le_of_forall_le _ _ fun i _ => natDegree_mul_le.trans ?_
  have h1 : (C (a i) * X : R[X]).natDegree ≤ 1 :=
    natDegree_mul_le.trans (by simp [natDegree_X_le])
  have h2 := hQ i
  omega

private theorem poly_le_lem_150 {R : Type} [CommRing R] {s m : ℕ} (D : ℕ) (c : Fin m → R)
    (e : Fin m → Fin s → ℤ) :
    ∀ (n : ℕ) (v : Fin s → ℤ) (b : Fin s → Fin (2 * D)), (aux_sym_9772 D c e n v b).natDegree ≤ n := by
  intro n
  induction n with
  | zero => intro v b; simp [aux_sym_9772]
  | succ n ih =>
    intro v b
    rw [aux_sym_9772]
    split_ifs with aux_sym_7472 hu hd
    · rw [Pi.single_apply]
      split_ifs <;> simp
    · exact poly_sum_le_lem_9 n _ _ _ (ih _ _) fun i => ih _ _
    · exact poly_sum_le_lem_9 n _ _ _ (ih _ _) fun i => ih _ _
    · simp


def polyMatrixDef_10 {R : Type} [CommRing R] {s m : ℕ} (D₀ : ℕ) (c : Fin m → R)
    (e : Fin m → Fin s → ℤ) :
    Matrix (Fin s → Fin (2 * auxDef_7611 s D₀)) (Fin s → Fin (2 * auxDef_7611 s D₀)) R[X] :=
  fun a b => ∑ i, C (c i) * aux_sym_9772 (auxDef_7611 s D₀) c e (auxDef_13713 s D₀)
    (auxDef_7119 (auxDef_7611 s D₀) a + e i) b

theorem poly_le_lem_33 {R : Type} [CommRing R] {s m : ℕ} (D₀ : ℕ) (c : Fin m → R)
    (e : Fin m → Fin s → ℤ) (a b : Fin s → Fin (2 * auxDef_7611 s D₀)) :
    (polyMatrixDef_10 D₀ c e a b).natDegree ≤ auxDef_13713 s D₀ :=
  natDegree_sum_le_of_forall_le _ _ fun _ _ =>
    (natDegree_C_mul_le _ _).trans (poly_le_lem_150 _ _ _ _ _ _)

theorem eval_sum_of_ring_hom_lem {R : Type} [CommRing R] {s m : ℕ} (D₀ : ℕ) (c : Fin m → R)
    (e : Fin m → Fin s → ℤ) (he : ∀ i j, |e i j| ≤ D₀) (σ : R →+* ℂ) (u : ℂ) (x : Fin s → ℂ)
    (hx : ∀ j, x j ≠ 0)
    (hrel : ∀ j, x j ^ (auxDef_7611 s D₀ : ℤ) - x j ^ (-(auxDef_7611 s D₀ : ℤ)) =
      -u * ∑ i, (e i j : ℂ) * σ (c i) * complexProdDef_11 x (e i))
    (a : Fin s → Fin (2 * auxDef_7611 s D₀)) :
    ∑ b, (polyMatrixDef_10 D₀ c e a b).eval₂ σ u * complexProdDef_11 x (auxDef_7119 (auxDef_7611 s D₀) b) =
      complexSumDef_74 (fun i => σ (c i)) e x * complexProdDef_11 x (auxDef_7119 (auxDef_7611 s D₀) a) := by
  have hD : ((auxDef_7611 s D₀ : ℕ) : ℤ) = 2 * s * D₀ + 1 := by simp [auxDef_7611]
  simp only [polyMatrixDef_10, eval₂_finsetSum, eval₂_mul, eval₂_C, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [mul_assoc, ← Finset.mul_sum]
  have hi : ∀ i, ∑ b, (aux_sym_9772 (auxDef_7611 s D₀) c e (auxDef_13713 s D₀)
      (auxDef_7119 (auxDef_7611 s D₀) a + e i) b).eval₂ σ u *
        complexProdDef_11 x (auxDef_7119 (auxDef_7611 s D₀) b) =
      complexProdDef_11 x (auxDef_7119 (auxDef_7611 s D₀) a + e i) := fun i =>
    eval_sum_lt_of_ring_hom_lem (auxDef_7611 s D₀) D₀ hD σ c e he u x hx hrel _ _
      (aux_lem_25037 D₀ a (e i) (he i))
  simp only [hi]
  unfold complexSumDef_74
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by rw [eq_of_complex_lem_994 hx]; ring

theorem eq_of_ring_hom_lem_32 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {s m : ℕ} (D : ℕ)
    (c : Fin m → R) (e : Fin m → Fin s → ℤ) :
    ∀ (n : ℕ) (v : Fin s → ℤ) (b : Fin s → Fin (2 * D)),
      (aux_sym_9772 D c e n v b).map f = aux_sym_9772 D (fun i => f (c i)) e n v b := by
  intro n
  induction n with
  | zero => intro v b; simp [aux_sym_9772]
  | succ n ih =>
    intro v b
    rw [aux_sym_9772, aux_sym_9772]
    split_ifs with aux_sym_7472 hu hd
    · rw [Pi.single_apply, Pi.single_apply]
      split_ifs <;> simp
    · rw [Polynomial.map_add, Polynomial.map_sum, ih]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X, ih]
      simp
    · rw [Polynomial.map_add, Polynomial.map_sum, ih]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X, ih]
      simp
    · simp

theorem eq_of_ring_hom_lem_288 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {s m : ℕ} (D₀ : ℕ)
    (c : Fin m → R) (e : Fin m → Fin s → ℤ) :
    (polyMatrixDef_10 D₀ c e).map (Polynomial.map f) = polyMatrixDef_10 D₀ (fun i => f (c i)) e := by
  ext a b : 1
  simp only [Matrix.map_apply, polyMatrixDef_10, Polynomial.map_sum, Polynomial.map_mul, map_C,
    eq_of_ring_hom_lem_32]

end aux_sym_5167.AuxNs191.AuxNs80
