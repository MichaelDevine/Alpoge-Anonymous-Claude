module
public import Proofs.AbelianHeights.SumProductLogEqZero
public import Proofs.AbelianHeights.AbelianHeightsNs542ArtinGaloisEq

@[expose] public section

noncomputable section
namespace Corollaries.SumProduct.AbelianHeightsNs448
open Finset NumberField IsDedekindDomain AbelianHeightsNs542
open scoped Classical

variable {K : Type} [Field K] [NumberField K] (q : HeightOneSpectrum (𝓞 K))

def absPrimeSpectrumDef (q : HeightOneSpectrum (𝓞 K)) (k : ℤ) (x : K) : Set K := {y | y - x ∈ AbelianHeightsNs542.abelianHeightsDef_676 q k}

def matrix_det_eq_lem_112 (Δ : ℕ) : ℤ := ((Δ : ℤ) + 2) / 3

def lift (Δ : ℕ) : ℤ := Δ - matrix_det_eq_lem_112 Δ + 1

def artinGaloisDef_40 (q : HeightOneSpectrum (𝓞 K)) (m : K → ℤ) (Δ : ℕ) (c : K) : ℤ :=
  m c + matrix_det_eq_lem_112 Δ * ((nat_deg_exists_lem q c - m c) / matrix_det_eq_lem_112 Δ)

theorem abelian_heights_le_lem_388 {Δ : ℕ} (hΔ : 1 ≤ Δ) : 0 < matrix_det_eq_lem_112 Δ := by
  unfold matrix_det_eq_lem_112; omega

theorem abelian_heights_le_lem_86 (m : K → ℤ) {Δ : ℕ} (hΔ : 1 ≤ Δ) (c : K) : artinGaloisDef_40 q m Δ c ≤ nat_deg_exists_lem q c := by
  have h := abelian_heights_le_lem_388 hΔ
  unfold artinGaloisDef_40
  have := Int.mul_ediv_add_emod (nat_deg_exists_lem q c - m c) (matrix_det_eq_lem_112 Δ)
  have := Int.emod_nonneg (nat_deg_exists_lem q c - m c) h.ne'
  linarith

theorem abelian_heights_lt_lem_40 (m : K → ℤ) {Δ : ℕ} (hΔ : 1 ≤ Δ) (c : K) : nat_deg_exists_lem q c < artinGaloisDef_40 q m Δ c + matrix_det_eq_lem_112 Δ := by
  have h := abelian_heights_le_lem_388 hΔ
  unfold artinGaloisDef_40
  have := Int.mul_ediv_add_emod (nat_deg_exists_lem q c - m c) (matrix_det_eq_lem_112 Δ)
  have := Int.emod_lt_of_pos (nat_deg_exists_lem q c - m c) h
  linarith

theorem abelian_heights_le_lem_106 (m : K → ℤ) {Δ : ℕ} (hΔ : 1 ≤ Δ) {c₀ c₁ : K} (h₀ : c₀ ≠ 0)
    (h : c₁ - c₀ ∈ abelianHeightsDef_676 q (lift Δ + artinGaloisDef_40 q m Δ c₀)) :
    c₀ = c₁ ∨ (Δ : ℤ) ≤ 3 * nat_deg_exists_lem q (c₁ / c₀ - 1) := by
  by_cases he : c₁ = c₀
  · exact Or.inl he.symm
  right
  rcases h with h | h
  · exact absurd (sub_eq_zero.1 h) he
  have := abelian_heights_le_lem_1146 q h₀ he h
  have := abelian_heights_lt_lem_40 q m hΔ c₀
  unfold lift matrix_det_eq_lem_112 at *
  omega

theorem abelian_heights_mem_lem_90 {t t₀ u₀ c : K} {n g e : ℤ} (ht : t ≠ 0) (hn : nat_deg_exists_lem q t = n) (hg : 1 ≤ g)
    (hc : c ≠ 0) (he : e ≤ nat_deg_exists_lem q c) (ht₀ : t₀ - t ∈ abelianHeightsDef_676 q (n + g))
    (h_ne_zero_hyp_810 : u₀ - t * c ∈ abelianHeightsDef_676 q (n + g + e)) : c - u₀ / t₀ ∈ abelianHeightsDef_676 q (g + e) := by
  have h_ne_zero_hyp_750 : t₀ ≠ 0 := by
    intro h0
    rw [h0, zero_sub] at ht₀
    rcases ht₀ with h | h
    · exact ht (neg_eq_zero.1 h)
    · rw [artin_galois_eq_lem_102] at h; omega
  have h_step_hyp_26588 : nat_deg_exists_lem q t₀ = n := by
    by_cases hd : t₀ - t = 0
    · rw [sub_eq_zero.1 hd, hn]
    rcases ht₀ with h | h
    · exact absurd h hd
    have h1 : t₀ = (t₀ - t) + t := by ring
    have hle := witt_subspace_le_of_prime_spectrum_lem_2 q hd ht (by rw [← h1]; exact h_ne_zero_hyp_750)
    rw [← h1] at hle
    have h2 : t = t₀ + -(t₀ - t) := by ring
    have h_sum_hyp_116 := witt_subspace_le_of_prime_spectrum_lem_2 q h_ne_zero_hyp_750 (neg_ne_zero.2 hd) (by rw [← h2]; exact ht)
    rw [← h2, artin_galois_eq_lem_102] at h_sum_hyp_116
    omega
  have hnum : c * t₀ - u₀ ∈ abelianHeightsDef_676 q (n + g + e) := by
    have h1 : c * t₀ - u₀ = (t₀ - t) * c - (u₀ - t * c) := by ring
    rw [h1]
    refine (abelianHeightsDef_676 q (n + g + e)).sub_mem ?_ h_ne_zero_hyp_810
    exact abs_ne_zero_lem_180 q (by omega) (abelian_heights_mem_lem_56 q ht₀ hc)
  have h2 : c - u₀ / t₀ = (c * t₀ - u₀) * t₀⁻¹ := by field_simp
  rw [h2]
  have := abelian_heights_mem_lem_56 q hnum (inv_ne_zero h_ne_zero_hyp_750)
  rw [artin_galois_eq_lem_9850, h_step_hyp_26588] at this
  exact abs_ne_zero_lem_180 q (by omega) this

end Corollaries.SumProduct.AbelianHeightsNs448
