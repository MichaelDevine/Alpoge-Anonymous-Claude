module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace88
public import Proofs.NumberField.NumberFieldValuationFinsetEqZero

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs6261.NumberFieldFinsetNs7
open Finset NumberField IsDedekindDomain AuxNs6555
open scoped Classical

variable {K : Type} [Field K] [NumberField K] (q : HeightOneSpectrum (𝓞 K))

def auxDef_1106 (q : HeightOneSpectrum (𝓞 K)) (k : ℤ) (x : K) : Set K := {y | y - x ∈ AuxNs6555.auxDef_11150 q k}

def aux_sym_4326 (Δ : ℕ) : ℤ := ((Δ : ℤ) + 2) / 3

def lift (Δ : ℕ) : ℤ := Δ - aux_sym_4326 Δ + 1

def aux_sym_217 (q : HeightOneSpectrum (𝓞 K)) (m : K → ℤ) (Δ : ℕ) (c : K) : ℤ :=
  m c + aux_sym_4326 Δ * ((aux_sym_61 q c - m c) / aux_sym_4326 Δ)

theorem aux_lt_lem_392 {Δ : ℕ} (hΔ : 1 ≤ Δ) : 0 < aux_sym_4326 Δ := by
  unfold aux_sym_4326; omega

theorem aux_le_lem_656 (m : K → ℤ) {Δ : ℕ} (hΔ : 1 ≤ Δ) (c : K) : aux_sym_217 q m Δ c ≤ aux_sym_61 q c := by
  have h := aux_lt_lem_392 hΔ
  unfold aux_sym_217
  have := Int.mul_ediv_add_emod (aux_sym_61 q c - m c) (aux_sym_4326 Δ)
  have := Int.emod_nonneg (aux_sym_61 q c - m c) h.ne'
  linarith

theorem aux_lt_lem_303 (m : K → ℤ) {Δ : ℕ} (hΔ : 1 ≤ Δ) (c : K) : aux_sym_61 q c < aux_sym_217 q m Δ c + aux_sym_4326 Δ := by
  have h := aux_lt_lem_392 hΔ
  unfold aux_sym_217
  have := Int.mul_ediv_add_emod (aux_sym_61 q c - m c) (aux_sym_4326 Δ)
  have := Int.emod_lt_of_pos (aux_sym_61 q c - m c) h
  linarith

theorem aux_le_lem_905 (m : K → ℤ) {Δ : ℕ} (hΔ : 1 ≤ Δ) {c₀ c₁ : K} (h₀ : c₀ ≠ 0)
    (h : c₁ - c₀ ∈ auxDef_11150 q (lift Δ + aux_sym_217 q m Δ c₀)) :
    c₀ = c₁ ∨ (Δ : ℤ) ≤ 3 * aux_sym_61 q (c₁ / c₀ - 1) := by
  by_cases he : c₁ = c₀
  · exact Or.inl he.symm
  right
  rcases h with h | h
  · exact absurd (sub_eq_zero.1 h) he
  have := aux_le_lem_10338 q h₀ he h
  have := aux_lt_lem_303 q m hΔ c₀
  unfold lift aux_sym_4326 at *
  omega

theorem aux_mem_lem_1794 {t t₀ u₀ c : K} {n g e : ℤ} (ht : t ≠ 0) (hn : aux_sym_61 q t = n) (hg : 1 ≤ g)
    (hc : c ≠ 0) (he : e ≤ aux_sym_61 q c) (ht₀ : t₀ - t ∈ auxDef_11150 q (n + g))
    (h_step_22970 : u₀ - t * c ∈ auxDef_11150 q (n + g + e)) : c - u₀ / t₀ ∈ auxDef_11150 q (g + e) := by
  have h_step_21500 : t₀ ≠ 0 := by
    intro h0
    rw [h0, zero_sub] at ht₀
    rcases ht₀ with h | h
    · exact ht (neg_eq_zero.1 h)
    · rw [aux_sym_285] at h; omega
  have h_step_23523 : aux_sym_61 q t₀ = n := by
    by_cases hd : t₀ - t = 0
    · rw [sub_eq_zero.1 hd, hn]
    rcases ht₀ with h | h
    · exact absurd h hd
    have h1 : t₀ = (t₀ - t) + t := by ring
    have hle := aux_le_lem_2421 q hd ht (by rw [← h1]; exact h_step_21500)
    rw [← h1] at hle
    have h2 : t = t₀ + -(t₀ - t) := by ring
    have h_step_22545 := aux_le_lem_2421 q h_step_21500 (neg_ne_zero.2 hd) (by rw [← h2]; exact ht)
    rw [← h2, aux_sym_285] at h_step_22545
    omega
  have hnum : c * t₀ - u₀ ∈ auxDef_11150 q (n + g + e) := by
    have h1 : c * t₀ - u₀ = (t₀ - t) * c - (u₀ - t * c) := by ring
    rw [h1]
    refine (auxDef_11150 q (n + g + e)).sub_mem ?_ h_step_22970
    exact aux_le_lem_5796 q (by omega) (aux_mem_lem_1067 q ht₀ hc)
  have h2 : c - u₀ / t₀ = (c * t₀ - u₀) * t₀⁻¹ := by field_simp
  rw [h2]
  have := aux_mem_lem_1067 q hnum (inv_ne_zero h_step_21500)
  rw [aux_eq_lem_15486, h_step_23523] at this
  exact aux_le_lem_5796 q (by omega) this

end AuxNs3019.AuxNs6261.NumberFieldFinsetNs7
