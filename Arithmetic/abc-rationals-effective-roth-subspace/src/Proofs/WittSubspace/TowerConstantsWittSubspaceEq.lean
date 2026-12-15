import Proofs.PolynomialRings.TowerConstantsMvpolyPolyAbs
import Proofs.PolynomialRings.CountingFieldsBoundsWittSubspaceEq

section

noncomputable section
namespace ExplicitBounds.CountingFieldsBounds.TowerConstants
open Arithmetic2 Arithmetic2.V Arithmetic2.V.WittSubspaceNs878 MvPolynomial
open Arithmetic2.V.WittSubspaceNs878 (mvpolyPolyDerivDef_50 IsPadicNormPrimeMvpolyLePred)
open Fintype (card)

namespace WittSubspaceNs1166

theorem witt_subspace_eq_of_mvpoly_poly_lem_154 {σ R : Type} [Fintype σ] [CommRing R] (e v v' : σ → R)
    (f : MvPolynomial σ ℤ) :
    mvpolyPolyDerivDef_50 e (v - v') f = mvpolyPolyDerivDef_50 e v f - mvpolyPolyDerivDef_50 e v' f := by
  simp [mvpolyPolyDerivDef_50, sub_mul, Finset.sum_sub_distrib]

theorem artin_galois_eq_zero_lem_698 {σ : Type} [Fintype σ] {M : ℕ} {e v : σ → ℚ} {f : MvPolynomial σ ℤ}
    (h : IsPadicNormPrimeMvpolyLePred M e v f) (h0 : aeval e f = 0) : mvpolyPolyDerivDef_50 e v f = 0 := by
  have := Fact.mk Nat.prime_two
  have h2 := h 2 Nat.prime_two
  rw [h0, padicNorm.zero, zero_mul] at h2
  exact padicNorm.zero_of_padicNorm_eq_zero (le_antisymm h2 (padicNorm.nonneg _))

theorem ncard_exists_lem_6 {c ρ : ℕ} {η L h_eq_hyp_7516 A PolynomialRingsNs498 : ℝ} (hc : 0 < c) (hρ : 0 < ρ) (hη : 4 * c * ρ * η ≤ 1)
    (h1 : 4 * c * |h_eq_hyp_7516| ≤ |PolynomialRingsNs498|) (h2 : |L - h_eq_hyp_7516| ≤ 2 * ρ * |A - PolynomialRingsNs498|) (h3 : |A - PolynomialRingsNs498| ≤ η * |A|) :
    c * |L| ≤ |A| := by
  have hc1 : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have h_le_hyp_10326 : (1 : ℝ) ≤ ρ := by exact_mod_cast hρ
  have h_norm_le_hyp_98 : (1 : ℝ) ≤ c * ρ := one_le_mul_of_one_le_of_one_le hc1 h_le_hyp_10326
  have h_abs_lt_hyp := abs_nonneg A
  have h_le_hyp_14512 : η ≤ 1 / 4 := by
    by_contra h0
    have h : 1 / 4 < η := lt_of_not_ge h0
    have : (4 : ℝ) * η ≤ 4 * (c * ρ) * η := by nlinarith
    nlinarith
  have h_step_hyp_22602 : η * |A| ≤ |A| / 4 := by nlinarith
  have h_abs_le_hyp_114 : |PolynomialRingsNs498| ≤ |A| + |A - PolynomialRingsNs498| :=
    abs_le.2 ⟨by linarith [neg_abs_le A, le_abs_self (A - PolynomialRingsNs498)], by
        linarith [le_abs_self A, neg_abs_le (A - PolynomialRingsNs498)]⟩
  have h_finrank_le_hyp_46 : |L| ≤ |h_eq_hyp_7516| + |L - h_eq_hyp_7516| :=
    abs_le.2 ⟨by linarith [neg_abs_le h_eq_hyp_7516, neg_abs_le (L - h_eq_hyp_7516)], by
        linarith [le_abs_self h_eq_hyp_7516, le_abs_self (L - h_eq_hyp_7516)]⟩
  have h_eq_hyp_6100 : 4 * (c * |h_eq_hyp_7516|) ≤ |A| + |A| / 4 := by linarith
  have h_mem_hyp_2252 : c * |L - h_eq_hyp_7516| ≤ |A| / 2 := by
    calc (c : ℝ) * |L - h_eq_hyp_7516| ≤ c * (2 * ρ * (η * |A|)) := by gcongr; exact h2.trans (by gcongr)
      _ = (4 * c * ρ * η) * |A| / 2 := by ring
      _ ≤ 1 * |A| / 2 := by gcongr
      _ = |A| / 2 := by ring
  have prop_fld_2202 := mul_le_mul_of_nonneg_left h_finrank_le_hyp_46 (by positivity : (0 : ℝ) ≤ c)
  nlinarith

end WittSubspaceNs1166

theorem witt_subspace_eq_lem_3240 : WittSubspaceNs1166 := by
  intro c M k ρ σ Φ _ _ ξ η e hc hρ hη h_step_hyp_19934 h_step_hyp_47996
  classical
  set y : Option (Fin k) × σ → ℚ := fun l => e l.1 l.2 with hy
  set K : ℕ := 4 * c * ρ with hK
  have val_fld_532 : 2 * K < 8 * c * ρ + 1 := by rw [hK]; ring_nf; omega
  let idx : ℚ → Fin (8 * c * ρ + 1) := fun t =>
    ⟨min (Int.toNat (⌊(4 * c : ℚ) * t⌋ + K)) (2 * K), lt_of_le_of_lt (min_le_right _ _) val_fld_532⟩
  let ratio : (Option (Fin k) × σ → ℚ) → Φ → ℚ := fun w i =>
    mvpolyPolyDerivDef_50 y w (rename (Prod.mk (none : Option (Fin k))) (ξ i)) / aeval y
        (rename (Prod.mk (none : Option (Fin k))) (ξ i))
  let eqv : (Φ → Fin (8 * c * ρ + 1)) ≃ Fin ((8 * c * ρ + 1) ^ card Φ) :=
    Fintype.equivFinOfCardEq (by simp)
  refine ⟨fun w => eqv fun i => idx (ratio w i), ?_⟩
  rintro ⟨v, v', coeff_ne_zero_of_val_lem, hcol, hsym⟩
  set d := v - v' with hd
  have hA : ∀ (j : Option (Fin k)) (f : MvPolynomial σ ℤ), aeval y (rename (Prod.mk j) f) =
      aeval (e j) f := by
    intro j f; rw [aeval_rename]; rfl
  have h_eq_hyp_5348 : ∀ (j : Option (Fin k)) (f : MvPolynomial σ ℤ),
      mvpolyPolyDerivDef_50 y d (rename (Prod.mk j) f) = mvpolyPolyDerivDef_50 (e j) (fun l => d (j, l)) f := by
    intro j f; rw [CountingFieldsBounds.PolynomialRingsNs1406.mvpoly_poly_eq_lem_2510 (Prod.mk_right_injective j)]; rfl
  have witt_subspace_eq_zero_lem_174 : ∀ p, aeval y (mvpolyPolyMvpolyDef_124 k ξ p) = 0 → mvpolyPolyDerivDef_50 y d (mvpolyPolyMvpolyDef_124 k ξ p) = 0 :=
    fun p h0 => WittSubspaceNs1166.artin_galois_eq_zero_lem_698 (hsym p).1 h0
  have hdiff : ∀ p, |mvpolyPolyDerivDef_50 y d (mvpolyPolyMvpolyDef_124 k ξ p)| ≤
      2 * ρ * |aeval y (mvpolyPolyMvpolyDef_124 k ξ p)| := by
    intro p
    by_cases h0 : aeval y (mvpolyPolyMvpolyDef_124 k ξ p) = 0
    · rw [witt_subspace_eq_zero_lem_174 p h0, h0]; simp
    · obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := (hsym p).2 h0
      rw [hd, WittSubspaceNs1166.witt_subspace_eq_of_mvpoly_poly_lem_154]
      calc |mvpolyPolyDerivDef_50 y v (mvpolyPolyMvpolyDef_124 k ξ p) - mvpolyPolyDerivDef_50 y v' (mvpolyPolyMvpolyDef_124 k ξ p)|
          ≤ |mvpolyPolyDerivDef_50 y v (mvpolyPolyMvpolyDef_124 k ξ p)| + |mvpolyPolyDerivDef_50 y v' (mvpolyPolyMvpolyDef_124 k ξ p)| := abs_sub _ _
        _ ≤ 2 * ρ * |aeval y (mvpolyPolyMvpolyDef_124 k ξ p)| := by linarith
  have h_step_hyp_52076 : ∀ i, 4 * c * |mvpolyPolyDerivDef_50 y d (rename (Prod.mk (none : Option (Fin k))) (ξ i))| ≤
      |aeval y (rename (Prod.mk (none : Option (Fin k))) (ξ i))| := by
    intro i
    have hs : mvpolyPolyMvpolyDef_124 k ξ (Sum.inl (none, i)) =
        rename (Prod.mk (none : Option (Fin k))) (ξ i) := rfl
    by_cases h0 : aeval y (rename (Prod.mk (none : Option (Fin k))) (ξ i)) = 0
    · rw [← hs] at h0 ⊢; rw [witt_subspace_eq_zero_lem_174 _ h0, h0]; simp
    · obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := (hsym (Sum.inl (none, i))).2 (hs ▸ h0)
      rw [hs] at mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406
      set f := rename (Prod.mk (none : Option (Fin k))) (ξ i) with hf
      have hpos : 0 < |aeval y f| := abs_pos.2 h0
      have hr : ∀ w, |mvpolyPolyDerivDef_50 y w f| ≤ ρ * |aeval y f| → |ratio w i| ≤ ρ := by
        intro w hw
        show |mvpolyPolyDerivDef_50 y w f / aeval y f| ≤ ρ
        rw [abs_div, div_le_iff₀ hpos]; exact hw
      have hidx : idx (ratio v i) = idx (ratio v' i) := congrFun (eqv.injective hcol) i
      have h_eq_hyp_3334 := CountingFieldsBounds.PolynomialRingsNs1406.abs_lt_lem_40 (c := 4 * c) (B := ρ)
          (K := K)
        (by positivity) (le_of_eq (by rw [hK]; push_cast; ring)) (hr v mvpoly_poly_eq_lem_1986) (hr v' polynomial_rings_eq_lem_4406)
            (congrArg Fin.val hidx)
      have hLr : mvpolyPolyDerivDef_50 y d f = aeval y f * (ratio v i - ratio v' i) := by
        rw [hd, WittSubspaceNs1166.witt_subspace_eq_of_mvpoly_poly_lem_154, mul_sub]
        show _ = aeval y f * (mvpolyPolyDerivDef_50 y v f / aeval y f) - aeval y f * (mvpolyPolyDerivDef_50 y v' f / aeval y f)
        rw [mul_div_cancel₀ _ h0, mul_div_cancel₀ _ h0]
      rw [hLr, abs_mul]
      have h4 : (0 : ℚ) < 4 * c := by positivity
      calc (4 * c : ℚ) * (|aeval y f| * |ratio v i - ratio v' i|) ≤
            4 * c * (|aeval y f| * (1 / (4 * c))) := by
            gcongr
        _ = |aeval y f| := by field_simp
  have hsize : ∀ (j : Option (Fin k)) (i : Φ), (c : ℚ) * |mvpolyPolyDerivDef_50 (e j) (fun l => d (j, l)) (ξ i)| ≤
      |aeval (e j) (ξ i)| := by
    rintro (_ | j) i
    · have h := h_step_hyp_52076 i
      rw [h_eq_hyp_5348, hA] at h
      have : (c : ℚ) * |mvpolyPolyDerivDef_50 (e none) (fun l => d (none, l)) (ξ i)| ≤
          4 * c * |mvpolyPolyDerivDef_50 (e none) (fun l => d (none, l)) (ξ i)| := by
        have := abs_nonneg (mvpolyPolyDerivDef_50 (e none) (fun l => d (none, l)) (ξ i))
        nlinarith
      linarith
    · have h1 := h_step_hyp_52076 i
      have h2 := hdiff (Sum.inr (j, i))
      have hs : mvpolyPolyMvpolyDef_124 k ξ (Sum.inr (j, i)) =
          rename (Prod.mk (some j)) (ξ i) - rename (Prod.mk (none : Option (Fin k))) (ξ i) := rfl
      rw [hs, CountingFieldsBounds.PolynomialRingsNs1406.witt_subspace_eq_of_mvpoly_poly_lem_148, map_sub, h_eq_hyp_5348, h_eq_hyp_5348, hA, hA] at h2
      rw [h_eq_hyp_5348, hA] at h1
      have h3 := h_step_hyp_47996 j i
      generalize mvpolyPolyDerivDef_50 (e (some j)) (fun l => d (some j, l)) (ξ i) = L at h2 ⊢
      generalize mvpolyPolyDerivDef_50 (e none) (fun l => d (none, l)) (ξ i) = h_eq_hyp_7516 at h1 h2
      generalize aeval (e (some j)) (ξ i) = A at h2 h3 ⊢
      generalize aeval (e none) (ξ i) = PolynomialRingsNs498 at h1 h2 h3
      have h_eq_hyp_8490 : 4 * (c : ℝ) * |(h_eq_hyp_7516 : ℝ)| ≤ |(PolynomialRingsNs498 : ℝ)| := by exact_mod_cast h1
      have h2' : |(L : ℝ) - h_eq_hyp_7516| ≤ 2 * ρ * |(A : ℝ) - PolynomialRingsNs498| := by exact_mod_cast h2
      have h_eq_hyp_9622 : |(A : ℝ) - PolynomialRingsNs498| ≤ η * |(A : ℝ)| := by exact_mod_cast h3
      have := WittSubspaceNs1166.ncard_exists_lem_6 hc hρ hη h_eq_hyp_8490 h2' h_eq_hyp_9622
      exact_mod_cast this
  have h_step_hyp_9594 : ∀ j, (fun l => d (j, l)) = 0 := by
    intro j
    apply h_step_hyp_19934 j
    intro i
    refine ⟨hsize j i, fun q hq => ?_⟩
    have h := (hsym (Sum.inl (j, i))).1 q hq
    have hs : mvpolyPolyMvpolyDef_124 k ξ (Sum.inl (j, i)) = rename (Prod.mk j) (ξ i) := rfl
    rw [hs, h_eq_hyp_5348, hA] at h
    exact h
  exact coeff_ne_zero_of_val_lem (sub_eq_zero.1 (funext fun l => congrFun (h_step_hyp_9594 l.1) l.2))

end ExplicitBounds.CountingFieldsBounds.TowerConstants
