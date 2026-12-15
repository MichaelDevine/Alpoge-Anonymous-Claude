import Proofs.LinearRecurrence.MatrixLinearNs188Coeff2

section

noncomputable section
namespace ExplicitBounds.CountingFieldsBounds
open Arithmetic2 Arithmetic2.V Arithmetic2.V.WittSubspaceNs878
namespace MatrixLinearNs188
open Arithmetic2.V.WittSubspaceNs878.MatrixLinearNs188
namespace CombinatoricsGraphNs22

open Finset

theorem core_arithmetic_le_lem_5300 {F : Type} [Field F] {w : AbsoluteValue F ℝ} {B n : ℕ} {θ η : ℝ}
    (hT : MatrixLinearNs188.ArtinGaloisNs2378 w B θ)
    (hn : 0 < n) (hnB : n ≤ B) (h2B : 2 ≤ B) (δ : ℕ → F) (hδ : δ 0 ≠ 0)
        (hsum : ∑ i ∈ range n, δ i = 0)
    (hη : η ≤ 1) (core_arithmetic_exists_lem_630 : ∀ j < n, w (δ (j + 1) - δ j) ≤ η * w (δ j)) : θ ^ (n + 3) ≤ η := by
  have hθ := hT.pos
  have h_le_hyp_10488 := hT.le_one
  have hw0 : 0 < w (δ 0) := w.pos hδ
  have h_lt_hyp_1032 : 0 ≤ η := by
    have h0 : 0 * w (δ 0) ≤ η * w (δ 0) := by rw [zero_mul]; exact (w.nonneg _).trans (core_arithmetic_exists_lem_630 0 hn)
    exact le_of_mul_le_mul_right h0 hw0
  have h_finrank_le_hyp_142 : ∀ i, i ≤ n → θ ^ i * w (δ i) ≤ w (δ 0) := by
    intro i
    induction i with
    | zero => intro _; simp
    | succ i ih =>
      intro hi
      have hj : i < n := hi
      have h_step_hyp_47216 : w (δ (i + 1) - δ i) ≤ w (δ i) :=
        (core_arithmetic_exists_lem_630 i hj).trans (by nlinarith [w.nonneg (δ i)])
      have matrix_linear_le_lem_796 : θ * w (δ (i + 1)) ≤ w (δ i) := by
        have h := hT.sum (Fin 2) univ ![δ i, δ (i + 1) - δ i] (w (δ i)) (by simpa using h2B)
            (w.nonneg _) (by
          intro k _
          fin_cases k
          · simp
          · simpa using h_step_hyp_47216)
        simpa [Fin.sum_univ_two] using h
      calc θ ^ (i + 1) * w (δ (i + 1)) = θ ^ i * (θ * w (δ (i + 1))) := by ring
        _ ≤ θ ^ i * w (δ i) := by gcongr
        _ ≤ w (δ 0) := ih (Nat.le_of_succ_le hi)
  have hX : 0 ≤ η * w (δ 0) / θ ^ n := div_nonneg (mul_nonneg h_lt_hyp_1032 (w.nonneg _)) (by positivity)
  have hdiff : ∀ i, i ≤ n → θ * w (δ i - δ 0) ≤ η * w (δ 0) / θ ^ n := by
    intro i hi
    rw [← Finset.sum_range_sub δ i]
    refine hT.sum ℕ (range i) (fun j => δ (j + 1) - δ j) _ (by simpa using hi.trans hnB) hX ?_
    intro j hj
    have hjn : j < n := (mem_range.mp hj).trans_le hi
    have hg := h_finrank_le_hyp_142 j hjn.le
    calc w (δ (j + 1) - δ j) ≤ η * w (δ j) := core_arithmetic_exists_lem_630 j hjn
      _ ≤ η * (w (δ 0) / θ ^ j) := by
          apply mul_le_mul_of_nonneg_left _ h_lt_hyp_1032
          rw [le_div_iff₀ (by positivity), mul_comm]
          exact hg
      _ = η * w (δ 0) / θ ^ j := by ring
      _ ≤ η * w (δ 0) / θ ^ n :=
          div_le_div_of_nonneg_left (mul_nonneg h_lt_hyp_1032 (w.nonneg _)) (by positivity)
            (pow_le_pow_of_le_one hθ.le h_le_hyp_10488 hjn.le)
  have h_le_hyp_7034 : ∑ i ∈ range n, (δ i - δ 0) = -((n : F) * δ 0) := by
    rw [Finset.sum_sub_distrib, hsum, Finset.sum_const, card_range, nsmul_eq_mul]
    ring
  have h3 := hT.sum ℕ (range n) (fun i => δ i - δ 0) (η * w (δ 0) / θ ^ n / θ) (by simpa using hnB)
    (div_nonneg hX hθ.le) (fun i hi => by
      have := hdiff i (mem_range.mp hi).le
      rw [le_div_iff₀ hθ, mul_comm]
      exact this)
  rw [h_le_hyp_7034, w.map_neg, map_mul] at h3
  have log_height_abs_le_lem := hT.nat n hn hnB
  have h4 : θ ^ 2 * w (δ 0) ≤ η * w (δ 0) / θ ^ n / θ := by
    calc θ ^ 2 * w (δ 0) = θ * (θ * w (δ 0)) := by ring
      _ ≤ θ * (w (n : F) * w (δ 0)) := by gcongr
      _ ≤ _ := h3
  rw [div_div, le_div_iff₀ (by positivity)] at h4
  have h5 : θ ^ (n + 3) * w (δ 0) ≤ η * w (δ 0) := by
    calc θ ^ (n + 3) * w (δ 0) = θ ^ 2 * w (δ 0) * (θ ^ n * θ) := by ring
      _ ≤ _ := h4
  exact le_of_mul_le_mul_right h5 hw0

end ExplicitBounds.CountingFieldsBounds.MatrixLinearNs188.CombinatoricsGraphNs22

namespace ExplicitBounds.CountingFieldsBounds
open Arithmetic2 Arithmetic2.V Arithmetic2.V.WittSubspaceNs878
namespace MatrixLinearNs188
open Arithmetic2.V.WittSubspaceNs878.MatrixLinearNs188

theorem mvpolyPolyNormDef : MatrixLinearNs188.CombinatoricsGraphNs22 := by
  intro F _ w B d θ z s hT hB hz hs
  have hθ := hT.pos
  have h_le_hyp_10488 := hT.le_one
  by_cases hinj : Function.Injective s
  · obtain ⟨a, ha⟩ : ∃ a, s a ≠ a := by
      by_contra h
      push Not at h
      exact hs (funext h)
    have hn : 0 < d.factorial := Nat.factorial_pos d
    have hper : s^[d.factorial] a = a := by
      let σ : Equiv.Perm (Fin d) := Equiv.ofBijective s (Finite.injective_iff_bijective.mp hinj)
      have h1 : σ ^ d.factorial = 1 := by
        have h0 := pow_card_eq_one' (x := σ)
        rwa [Nat.card_perm, Nat.card_eq_fintype_card, Fintype.card_fin] at h0
      have h2 : (σ ^ d.factorial) a = a := by rw [h1]; rfl
      have h3 : (⇑σ) = s := rfl
      rwa [Equiv.Perm.coe_pow, h3] at h2
    let δ : ℕ → F := fun i => z (s^[i + 1] a) - z (s^[i] a)
    have hδ : ∀ i, δ i ≠ 0 := by
      intro i
      refine sub_ne_zero.mpr fun h => ha ((hinj.iterate i) ?_)
      rw [← Function.iterate_succ_apply]
      exact hz h
    have hsum : ∑ i ∈ Finset.range d.factorial, δ i = 0 :=
      (Finset.sum_range_sub (fun i => z (s^[i] a)) d.factorial).trans (by simp [hper])
    let r : ℕ → ℝ := fun j => w ((δ j)⁻¹ * (δ (j + 1) - δ j))
    have coeff_ne_zero_of_val_lem : (Finset.range d.factorial).Nonempty := Finset.nonempty_range_iff.mpr hn.ne'
    obtain ⟨j, -, h_step_hyp_54116⟩ := Finset.exists_mem_eq_sup' coeff_ne_zero_of_val_lem r
    have h_eq_hyp_322 : θ ^ (d.factorial + 3) ≤ r j := by
      rw [← h_step_hyp_54116]
      by_cases h1 : (Finset.range d.factorial).sup' coeff_ne_zero_of_val_lem r ≤ 1
      · refine CombinatoricsGraphNs22.core_arithmetic_le_lem_5300 hT hn (by omega) (by omega) δ (hδ 0) hsum h1 ?_
        intro i hi
        have hri : r i ≤ (Finset.range d.factorial).sup' coeff_ne_zero_of_val_lem r :=
            Finset.le_sup' r (Finset.mem_range.mpr hi)
        calc w (δ (i + 1) - δ i) = w (δ i) * r i := by
              simp only [r]
              rw [map_mul, map_inv₀, ← mul_assoc, mul_inv_cancel₀ (w.pos (hδ i)).ne', one_mul]
          _ ≤ w (δ i) * (Finset.range d.factorial).sup' coeff_ne_zero_of_val_lem r :=
              mul_le_mul_of_nonneg_left hri (w.nonneg _)
          _ = (Finset.range d.factorial).sup' coeff_ne_zero_of_val_lem r * w (δ i) := mul_comm _ _
      · push Not at h1
        exact (pow_le_one₀ hθ.le h_le_hyp_10488).trans h1.le
    refine ⟨s^[j + 1] a, s^[j] a, ?_⟩
    rw [← Function.iterate_succ_apply' s (j + 1), ← Function.iterate_succ_apply' s j]
    exact h_eq_hyp_322
  · simp only [Function.Injective, not_forall] at hinj
    obtain ⟨a, b, hab, coeff_ne_zero_of_val_lem⟩ := hinj
    refine ⟨a, b, ?_⟩
    have hd : z a - z b ≠ 0 := sub_ne_zero.mpr fun h => coeff_ne_zero_of_val_lem (hz h)
    rw [hab, sub_self, zero_sub, mul_neg, inv_mul_cancel₀ hd, w.map_neg, w.map_one]
    exact pow_le_one₀ hθ.le h_le_hyp_10488

end ExplicitBounds.CountingFieldsBounds.MatrixLinearNs188
