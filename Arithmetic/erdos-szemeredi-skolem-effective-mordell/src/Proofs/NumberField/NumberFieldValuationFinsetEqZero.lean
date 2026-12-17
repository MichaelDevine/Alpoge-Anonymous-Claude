module
public import Proofs.NumberField.NumberFieldPlaceFinrankDefs2

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs6261.AuxNs6555
open NumberField IsDedekindDomain

variable {K : Type} [Field K] [NumberField K] (q : HeightOneSpectrum (𝓞 K))

theorem aux_sym_210 : aux_sym_61 q (0 : K) = 0 := by
  simp [aux_sym_61]

theorem aux_sym_285 (x : K) : aux_sym_61 q (-x) = aux_sym_61 q x := by
  simp [aux_sym_61, Valuation.map_neg]

theorem aux_eq_lem_10675 (x y : K) : aux_sym_61 q (x - y) = aux_sym_61 q (y - x) := by
  rw [← neg_sub, aux_sym_285]

theorem aux_lem_136 {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) : aux_sym_61 q (x * y) = aux_sym_61 q x + aux_sym_61 q y := by
  have hx' : q.valuation K x ≠ 0 := by simpa using hx
  have hy' : q.valuation K y ≠ 0 := by simpa using hy
  simp only [aux_sym_61, map_mul, WithZero.log_mul hx' hy']
  ring

theorem aux_eq_lem_15486 (x : K) : aux_sym_61 q x⁻¹ = -aux_sym_61 q x := by
  simp [aux_sym_61, map_inv₀, WithZero.log_inv]

theorem aux_eq_lem_10546 {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) : aux_sym_61 q (x / y) = aux_sym_61 q x - aux_sym_61 q y := by
  rw [div_eq_mul_inv, aux_lem_136 q hx (inv_ne_zero hy), aux_eq_lem_15486]
  ring

theorem aux_le_lem_2421 {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x + y ≠ 0) :
    min (aux_sym_61 q x) (aux_sym_61 q y) ≤ aux_sym_61 q (x + y) := by
  have hx' : q.valuation K x ≠ 0 := by simpa using hx
  have hy' : q.valuation K y ≠ 0 := by simpa using hy
  have hxy' : q.valuation K (x + y) ≠ 0 := by simpa using hxy
  have h := Valuation.map_add (q.valuation K) x y
  simp only [aux_sym_61]
  rcases le_total (q.valuation K x) (q.valuation K y) with hle | hle
  · rw [max_eq_right hle] at h
    have := (WithZero.log_le_log hxy' hy').2 h
    exact (min_le_right _ _).trans (by omega)
  · rw [max_eq_left hle] at h
    have := (WithZero.log_le_log hxy' hx').2 h
    exact (min_le_left _ _).trans (by omega)

def auxDef_11150 (n : ℤ) : AddSubgroup K where
  carrier := {x | x = 0 ∨ n ≤ aux_sym_61 q x}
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
    exact (le_min hx hy).trans (aux_le_lem_2421 q hx0 hy0 hxy)
  neg_mem' := by
    intro x hx
    rcases hx with hx | hx
    · exact Or.inl (by simp [hx])
    · exact Or.inr (by rw [aux_sym_285]; exact hx)

theorem aux_iff_lem_766 {n : ℤ} {x : K} : x ∈ auxDef_11150 q n ↔ x = 0 ∨ n ≤ aux_sym_61 q x := Iff.rfl

theorem aux_le_lem_5796 {n n' : ℤ} (h : n ≤ n') : auxDef_11150 q n' ≤ auxDef_11150 q n := by
  intro x hx
  rcases hx with hx | hx
  · exact Or.inl hx
  · exact Or.inr (h.trans hx)

theorem aux_mem_lem_1067 {n : ℤ} {x c : K} (hx : x ∈ auxDef_11150 q n) (hc : c ≠ 0) :
    x * c ∈ auxDef_11150 q (n + aux_sym_61 q c) := by
  rcases hx with hx | hx
  · exact Or.inl (by simp [hx])
  by_cases hx0 : x = 0
  · exact Or.inl (by simp [hx0])
  · exact Or.inr (by rw [aux_lem_136 q hx0 hc]; omega)

theorem eq_of_finset_lem_441 {P : Finset (HeightOneSpectrum (𝓞 K))} (n : HeightOneSpectrum (𝓞 K) → ℤ) (x : K)
    (hq : q ∈ P) : aux_sym_269 P n x q = {y | y - x ∈ auxDef_11150 q (n q)} := by
  ext y
  simp [aux_sym_269, hq, aux_iff_lem_766, sub_eq_zero]

theorem iff_of_finset_lem_59 {P : Finset (HeightOneSpectrum (𝓞 K))} (n : HeightOneSpectrum (𝓞 K) → ℤ) (x y : K)
    (hq : q ∈ P) : aux_sym_269 P n x q = aux_sym_269 P n y q ↔ x - y ∈ auxDef_11150 q (n q) := by
  rw [eq_of_finset_lem_441 q n x hq, eq_of_finset_lem_441 q n y hq]
  constructor
  · intro h
    have hx : x ∈ {z : K | z - x ∈ auxDef_11150 q (n q)} := by simp
    rw [h] at hx
    exact hx
  · intro h
    ext z
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro hz
      have := (auxDef_11150 q (n q)).add_mem hz h
      simpa [sub_add_sub_cancel] using this
    · intro hz
      have := (auxDef_11150 q (n q)).sub_mem hz h
      simpa [sub_sub_sub_cancel_left] using this

theorem aux_le_lem_10338 {c₀ c₁ : K} {k : ℤ} (h₀ : c₀ ≠ 0) (h₁₀ : c₁ ≠ c₀)
    (hk : k ≤ aux_sym_61 q (c₁ - c₀)) : k - aux_sym_61 q c₀ ≤ aux_sym_61 q (c₁ / c₀ - 1) := by
  have hsub : c₁ - c₀ ≠ 0 := sub_ne_zero.2 h₁₀
  have : c₁ / c₀ - 1 = (c₁ - c₀) / c₀ := by field_simp
  rw [this, aux_eq_lem_10546 q hsub h₀]
  omega

end AuxNs3019.AuxNs6261.AuxNs6555
