module
public import Proofs.AbelianHeights.SumProductFieldCoreArithmeticNs1810

@[expose] public section

noncomputable section
namespace Corollaries.SumProduct.AbelianHeightsNs542
open NumberField IsDedekindDomain

variable {K : Type} [Field K] [NumberField K] (q : HeightOneSpectrum (𝓞 K))

theorem artin_galois_eq_zero_lem_4 : nat_deg_exists_lem q (0 : K) = 0 := by
  simp [nat_deg_exists_lem]

theorem artin_galois_eq_lem_102 (x : K) : nat_deg_exists_lem q (-x) = nat_deg_exists_lem q x := by
  simp [nat_deg_exists_lem, Valuation.map_neg]

theorem abelian_heights_ne_zero_lem_254 (x y : K) : nat_deg_exists_lem q (x - y) = nat_deg_exists_lem q (y - x) := by
  rw [← neg_sub, artin_galois_eq_lem_102]

theorem artin_galois_ne_zero_lem_4 {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) : nat_deg_exists_lem q (x * y) = nat_deg_exists_lem q x + nat_deg_exists_lem q y := by
  have hx' : q.valuation K x ≠ 0 := by simpa using hx
  have hy' : q.valuation K y ≠ 0 := by simpa using hy
  simp only [nat_deg_exists_lem, map_mul, WithZero.log_mul hx' hy']
  ring

theorem artin_galois_eq_lem_9850 (x : K) : nat_deg_exists_lem q x⁻¹ = -nat_deg_exists_lem q x := by
  simp [nat_deg_exists_lem, map_inv₀, WithZero.log_inv]

theorem sum_prod_ne_zero_lem_10 {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) : nat_deg_exists_lem q (x / y) = nat_deg_exists_lem q x - nat_deg_exists_lem q y := by
  rw [div_eq_mul_inv, artin_galois_ne_zero_lem_4 q hx (inv_ne_zero hy), artin_galois_eq_lem_9850]
  ring

theorem witt_subspace_le_of_prime_spectrum_lem_2 {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x + y ≠ 0) :
    min (nat_deg_exists_lem q x) (nat_deg_exists_lem q y) ≤ nat_deg_exists_lem q (x + y) := by
  have hx' : q.valuation K x ≠ 0 := by simpa using hx
  have hy' : q.valuation K y ≠ 0 := by simpa using hy
  have hxy' : q.valuation K (x + y) ≠ 0 := by simpa using hxy
  have h := Valuation.map_add (q.valuation K) x y
  simp only [nat_deg_exists_lem]
  rcases le_total (q.valuation K x) (q.valuation K y) with hle | hle
  · rw [max_eq_right hle] at h
    have := (WithZero.log_le_log hxy' hy').2 h
    exact (min_le_right _ _).trans (by omega)
  · rw [max_eq_left hle] at h
    have := (WithZero.log_le_log hxy' hx').2 h
    exact (min_le_left _ _).trans (by omega)

def abelianHeightsDef_676 (n : ℤ) : AddSubgroup K where
  carrier := {x | x = 0 ∨ n ≤ nat_deg_exists_lem q x}
  zero_mem' := Or.inl rfl
  add_mem' := by
    intro x y hx hy
    by_cases hxy : x + y = 0
    · exact Or.inl hxy
    right
    rcases hx with hx | hx
    · subst hx
      rcases hy with hy | hy
      · simp [hy] at hxy
      · simpa using hy
    rcases hy with hy | hy
    · subst hy
      simpa using hx
    by_cases hx0 : x = 0
    · subst hx0
      simpa using hy
    by_cases hy0 : y = 0
    · subst hy0
      simpa using hx
    exact (le_min hx hy).trans (witt_subspace_le_of_prime_spectrum_lem_2 q hx0 hy0 hxy)
  neg_mem' := by
    intro x hx
    rcases hx with hx | hx
    · exact Or.inl (by simp [hx])
    · exact Or.inr (by rw [artin_galois_eq_lem_102]; exact hx)

theorem abelian_heights_iff_lem_64 {n : ℤ} {x : K} : x ∈ abelianHeightsDef_676 q n ↔ x = 0 ∨ n ≤ nat_deg_exists_lem q x := Iff.rfl

theorem abs_ne_zero_lem_180 {n n' : ℤ} (h : n ≤ n') : abelianHeightsDef_676 q n' ≤ abelianHeightsDef_676 q n := by
  intro x hx
  rcases hx with hx | hx
  · exact Or.inl hx
  · exact Or.inr (h.trans hx)

theorem abelian_heights_mem_lem_56 {n : ℤ} {x c : K} (hx : x ∈ abelianHeightsDef_676 q n) (hc : c ≠ 0) :
    x * c ∈ abelianHeightsDef_676 q (n + nat_deg_exists_lem q c) := by
  rcases hx with hx | hx
  · exact Or.inl (by simp [hx])
  by_cases hx0 : x = 0
  · exact Or.inl (by simp [hx0])
  · exact Or.inr (by rw [artin_galois_ne_zero_lem_4 q hx0 hc]; omega)

theorem abs_mem_of_prime_spectrum_lem {P : Finset (HeightOneSpectrum (𝓞 K))} (n : HeightOneSpectrum (𝓞 K) → ℤ) (x : K)
    (hq : q ∈ P) : combinatoricsGraphDef_30 P n x q = {y | y - x ∈ abelianHeightsDef_676 q (n q)} := by
  ext y
  simp [combinatoricsGraphDef_30, hq, abelian_heights_iff_lem_64, sub_eq_zero]

theorem abelian_heights_iff_of_prime_spectrum_lem_16 {P : Finset (HeightOneSpectrum (𝓞 K))} (n : HeightOneSpectrum (𝓞 K) → ℤ) (x y : K)
    (hq : q ∈ P) : combinatoricsGraphDef_30 P n x q = combinatoricsGraphDef_30 P n y q ↔ x - y ∈ abelianHeightsDef_676 q (n q) := by
  rw [abs_mem_of_prime_spectrum_lem q n x hq, abs_mem_of_prime_spectrum_lem q n y hq]
  constructor
  · intro h
    have hx : x ∈ {z : K | z - x ∈ abelianHeightsDef_676 q (n q)} := by simp
    rw [h] at hx
    exact hx
  · intro h
    ext z
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro hz
      have := (abelianHeightsDef_676 q (n q)).add_mem hz h
      simpa [sub_add_sub_cancel] using this
    · intro hz
      have := (abelianHeightsDef_676 q (n q)).sub_mem hz h
      simpa [sub_sub_sub_cancel_left] using this

theorem abelian_heights_le_lem_1146 {c₀ c₁ : K} {k : ℤ} (h₀ : c₀ ≠ 0) (h₁₀ : c₁ ≠ c₀)
    (hk : k ≤ nat_deg_exists_lem q (c₁ - c₀)) : k - nat_deg_exists_lem q c₀ ≤ nat_deg_exists_lem q (c₁ / c₀ - 1) := by
  have hsub : c₁ - c₀ ≠ 0 := sub_ne_zero.2 h₁₀
  have : c₁ / c₀ - 1 = (c₁ - c₀) / c₀ := by field_simp
  rw [this, sum_prod_ne_zero_lem_10 q hsub h₀]
  omega

end Corollaries.SumProduct.AbelianHeightsNs542
