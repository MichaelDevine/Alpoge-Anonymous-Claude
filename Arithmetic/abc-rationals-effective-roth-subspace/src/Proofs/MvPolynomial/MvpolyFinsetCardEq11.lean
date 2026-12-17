import Proofs.NumberField.NumberFieldMvpolyPoly113
import Proofs.MvPolynomial.MvpolyFinsetSumEq3

section

noncomputable section
namespace aux_sym_4781.aux_sym_2335.AuxStruct14
open aux_sym_5167 aux_sym_5167.V aux_sym_5167.V.AuxNs5038 MvPolynomial
open aux_sym_5167.V.AuxNs5038 (aux_sym_6637 mvpolyPrimeAevalDef_13)
open Fintype (card)

namespace AuxNs6667

theorem eq_of_mvpoly_lem_105 {σ R : Type} [Fintype σ] [CommRing R] (e v v' : σ → R)
    (f : MvPolynomial σ ℤ) :
    aux_sym_6637 e (v - v') f = aux_sym_6637 e v f - aux_sym_6637 e v' f := by
  simp [aux_sym_6637, sub_mul, Finset.sum_sub_distrib]

theorem aux_eq_zero_lem_1575 {σ : Type} [Fintype σ] {M : ℕ} {e v : σ → ℚ} {f : MvPolynomial σ ℤ}
    (h : mvpolyPrimeAevalDef_13 M e v f) (h0 : aeval e f = 0) : aux_sym_6637 e v f = 0 := by
  have := Fact.mk Nat.prime_two
  have h2 := h 2 Nat.prime_two
  rw [h0, padicNorm.zero, zero_mul] at h2
  exact padicNorm.zero_of_padicNorm_eq_zero (le_antisymm h2 (padicNorm.nonneg _))

theorem aux_le_lem_7586 {c ρ : ℕ} {η L h_step_43083 A aux_sym_2105 : ℝ} (hc : 0 < c) (hρ : 0 < ρ) (hη : 4 * c * ρ * η ≤ 1)
    (h1 : 4 * c * |h_step_43083| ≤ |aux_sym_2105|) (h2 : |L - h_step_43083| ≤ 2 * ρ * |A - aux_sym_2105|) (h3 : |A - aux_sym_2105| ≤ η * |A|) :
    c * |L| ≤ |A| := by
  have hc1 : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have h_step_36804 : (1 : ℝ) ≤ ρ := by exact_mod_cast hρ
  have h_step_30987 : (1 : ℝ) ≤ c * ρ := one_le_mul_of_one_le_of_one_le hc1 h_step_36804
  have h_step_4046 := abs_nonneg A
  have h_step_52513 : η ≤ 1 / 4 := by
    by_contra h0
    have h : 1 / 4 < η := lt_of_not_ge h0
    have : (4 : ℝ) * η ≤ 4 * (c * ρ) * η := by nlinarith
    nlinarith
  have h_step_19991 : η * |A| ≤ |A| / 4 := by nlinarith
  have h_step_20400 : |aux_sym_2105| ≤ |A| + |A - aux_sym_2105| :=
    abs_le.2 ⟨by linarith [neg_abs_le A, le_abs_self (A - aux_sym_2105)], by
        linarith [le_abs_self A, neg_abs_le (A - aux_sym_2105)]⟩
  have h_step_14446 : |L| ≤ |h_step_43083| + |L - h_step_43083| :=
    abs_le.2 ⟨by linarith [neg_abs_le h_step_43083, neg_abs_le (L - h_step_43083)], by
        linarith [le_abs_self h_step_43083, le_abs_self (L - h_step_43083)]⟩
  have h_step_35130 : 4 * (c * |h_step_43083|) ≤ |A| + |A| / 4 := by linarith
  have h_step_29447 : c * |L - h_step_43083| ≤ |A| / 2 := by
    calc (c : ℝ) * |L - h_step_43083| ≤ c * (2 * ρ * (η * |A|)) := by gcongr; exact h2.trans (by gcongr)
      _ = (4 * c * ρ * η) * |A| / 2 := by ring
      _ ≤ 1 * |A| / 2 := by gcongr
      _ = |A| / 2 := by ring
  have aux_sym_10160 := mul_le_mul_of_nonneg_left h_step_14446 (by positivity : (0 : ℝ) ≤ c)
  nlinarith

end AuxNs6667

theorem aux_sym_9998 : AuxNs6667 := by
  intro c M k ρ σ Φ _ _ ξ η e hc hρ hη h_step_17637 h_step_42453
  classical
  set y : Option (Fin k) × σ → ℚ := fun l => e l.1 l.2 with hy
  set K : ℕ := 4 * c * ρ with hK
  have aux_sym_1206 : 2 * K < 8 * c * ρ + 1 := by rw [hK]; ring_nf; omega
  let idx : ℚ → Fin (8 * c * ρ + 1) := fun t =>
    ⟨min (Int.toNat (⌊(4 * c : ℚ) * t⌋ + K)) (2 * K), lt_of_le_of_lt (min_le_right _ _) aux_sym_1206⟩
  let ratio : (Option (Fin k) × σ → ℚ) → Φ → ℚ := fun w i =>
    aux_sym_6637 y w (rename (Prod.mk (none : Option (Fin k))) (ξ i)) / aeval y
        (rename (Prod.mk (none : Option (Fin k))) (ξ i))
  let eqv : (Φ → Fin (8 * c * ρ + 1)) ≃ Fin ((8 * c * ρ + 1) ^ card Φ) :=
    Fintype.equivFinOfCardEq (by simp)
  refine ⟨fun w => eqv fun i => idx (ratio w i), ?_⟩
  rintro ⟨v, v', aux_sym_8036, hcol, hsym⟩
  set d := v - v' with hd
  have hA : ∀ (j : Option (Fin k)) (f : MvPolynomial σ ℤ), aeval y (rename (Prod.mk j) f) =
      aeval (e j) f := by
    intro j f; rw [aeval_rename]; rfl
  have h_step_30822 : ∀ (j : Option (Fin k)) (f : MvPolynomial σ ℤ),
      aux_sym_6637 y d (rename (Prod.mk j) f) = aux_sym_6637 (e j) (fun l => d (j, l)) f := by
    intro j f; rw [aux_sym_2335.aux_sym_6477.aux_sym_10567 (Prod.mk_right_injective j)]; rfl
  have aux_sym_6647 : ∀ p, aeval y (mvpolyOptionDef_11 k ξ p) = 0 → aux_sym_6637 y d (mvpolyOptionDef_11 k ξ p) = 0 :=
    fun p h0 => AuxNs6667.aux_eq_zero_lem_1575 (hsym p).1 h0
  have hdiff : ∀ p, |aux_sym_6637 y d (mvpolyOptionDef_11 k ξ p)| ≤
      2 * ρ * |aeval y (mvpolyOptionDef_11 k ξ p)| := by
    intro p
    by_cases h0 : aeval y (mvpolyOptionDef_11 k ξ p) = 0
    · rw [aux_sym_6647 p h0, h0]; simp
    · obtain ⟨aux_sym_8407, aux_sym_6691⟩ := (hsym p).2 h0
      rw [hd, AuxNs6667.eq_of_mvpoly_lem_105]
      calc |aux_sym_6637 y v (mvpolyOptionDef_11 k ξ p) - aux_sym_6637 y v' (mvpolyOptionDef_11 k ξ p)|
          ≤ |aux_sym_6637 y v (mvpolyOptionDef_11 k ξ p)| + |aux_sym_6637 y v' (mvpolyOptionDef_11 k ξ p)| := abs_sub _ _
        _ ≤ 2 * ρ * |aeval y (mvpolyOptionDef_11 k ξ p)| := by linarith
  have h_step_46109 : ∀ i, 4 * c * |aux_sym_6637 y d (rename (Prod.mk (none : Option (Fin k))) (ξ i))| ≤
      |aeval y (rename (Prod.mk (none : Option (Fin k))) (ξ i))| := by
    intro i
    have hs : mvpolyOptionDef_11 k ξ (Sum.inl (none, i)) =
        rename (Prod.mk (none : Option (Fin k))) (ξ i) := rfl
    by_cases h0 : aeval y (rename (Prod.mk (none : Option (Fin k))) (ξ i)) = 0
    · rw [← hs] at h0 ⊢; rw [aux_sym_6647 _ h0, h0]; simp
    · obtain ⟨aux_sym_8407, aux_sym_6691⟩ := (hsym (Sum.inl (none, i))).2 (hs ▸ h0)
      rw [hs] at aux_sym_8407 aux_sym_6691
      set f := rename (Prod.mk (none : Option (Fin k))) (ξ i) with hf
      have hpos : 0 < |aeval y f| := abs_pos.2 h0
      have hr : ∀ w, |aux_sym_6637 y w f| ≤ ρ * |aeval y f| → |ratio w i| ≤ ρ := by
        intro w hw
        show |aux_sym_6637 y w f / aeval y f| ≤ ρ
        rw [abs_div, div_le_iff₀ hpos]; exact hw
      have hidx : idx (ratio v i) = idx (ratio v' i) := congrFun (eqv.injective hcol) i
      have h_step_18966 := aux_sym_2335.aux_sym_6477.aux_lt_lem_109 (c := 4 * c) (B := ρ)
          (K := K)
        (by positivity) (le_of_eq (by rw [hK]; push_cast; ring)) (hr v aux_sym_8407) (hr v' aux_sym_6691)
            (congrArg Fin.val hidx)
      have hLr : aux_sym_6637 y d f = aeval y f * (ratio v i - ratio v' i) := by
        rw [hd, AuxNs6667.eq_of_mvpoly_lem_105, mul_sub]
        show _ = aeval y f * (aux_sym_6637 y v f / aeval y f) - aeval y f * (aux_sym_6637 y v' f / aeval y f)
        rw [mul_div_cancel₀ _ h0, mul_div_cancel₀ _ h0]
      rw [hLr, abs_mul]
      have h4 : (0 : ℚ) < 4 * c := by positivity
      calc (4 * c : ℚ) * (|aeval y f| * |ratio v i - ratio v' i|) ≤
            4 * c * (|aeval y f| * (1 / (4 * c))) := by
            gcongr
        _ = |aeval y f| := by field_simp
  have hsize : ∀ (j : Option (Fin k)) (i : Φ), (c : ℚ) * |aux_sym_6637 (e j) (fun l => d (j, l)) (ξ i)| ≤
      |aeval (e j) (ξ i)| := by
    rintro (_ | j) i
    · have h := h_step_46109 i
      rw [h_step_30822, hA] at h
      have : (c : ℚ) * |aux_sym_6637 (e none) (fun l => d (none, l)) (ξ i)| ≤
          4 * c * |aux_sym_6637 (e none) (fun l => d (none, l)) (ξ i)| := by
        have := abs_nonneg (aux_sym_6637 (e none) (fun l => d (none, l)) (ξ i))
        nlinarith
      linarith
    · have h1 := h_step_46109 i
      have h2 := hdiff (Sum.inr (j, i))
      have hs : mvpolyOptionDef_11 k ξ (Sum.inr (j, i)) =
          rename (Prod.mk (some j)) (ξ i) - rename (Prod.mk (none : Option (Fin k))) (ξ i) := rfl
      rw [hs, aux_sym_2335.aux_sym_6477.eq_of_mvpoly_lem_97, map_sub, h_step_30822, h_step_30822, hA, hA] at h2
      rw [h_step_30822, hA] at h1
      have h3 := h_step_42453 j i
      generalize aux_sym_6637 (e (some j)) (fun l => d (some j, l)) (ξ i) = L at h2 ⊢
      generalize aux_sym_6637 (e none) (fun l => d (none, l)) (ξ i) = h_step_43083 at h1 h2
      generalize aeval (e (some j)) (ξ i) = A at h2 h3 ⊢
      generalize aeval (e none) (ξ i) = aux_sym_2105 at h1 h2 h3
      have h_step_48525 : 4 * (c : ℝ) * |(h_step_43083 : ℝ)| ≤ |(aux_sym_2105 : ℝ)| := by exact_mod_cast h1
      have h2' : |(L : ℝ) - h_step_43083| ≤ 2 * ρ * |(A : ℝ) - aux_sym_2105| := by exact_mod_cast h2
      have h_step_54981 : |(A : ℝ) - aux_sym_2105| ≤ η * |(A : ℝ)| := by exact_mod_cast h3
      have := AuxNs6667.aux_le_lem_7586 hc hρ hη h_step_48525 h2' h_step_54981
      exact_mod_cast this
  have h_step_8435 : ∀ j, (fun l => d (j, l)) = 0 := by
    intro j
    apply h_step_17637 j
    intro i
    refine ⟨hsize j i, fun q hq => ?_⟩
    have h := (hsym (Sum.inl (j, i))).1 q hq
    have hs : mvpolyOptionDef_11 k ξ (Sum.inl (j, i)) = rename (Prod.mk j) (ξ i) := rfl
    rw [hs, h_step_30822, hA] at h
    exact h
  exact aux_sym_8036 (sub_eq_zero.1 (funext fun l => congrFun (h_step_8435 l.1) l.2))

end aux_sym_4781.aux_sym_2335.AuxStruct14
