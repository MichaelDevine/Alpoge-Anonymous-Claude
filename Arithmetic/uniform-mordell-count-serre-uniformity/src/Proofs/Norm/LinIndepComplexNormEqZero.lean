module
public import Proofs.Weierstrass.WeierstrassIntermediateFieldNumberField11

@[expose] public section

namespace AuxNs3019.AuxNs6114.AuxNs2389

open Complex

namespace AuxNs5985

lemma eq_zero_of_complex_lem_4 (Λ : PeriodPair) {a b : ℤ} (h : (a : ℂ) * Λ.ω₁ + b * Λ.ω₂ = 0) :
    a = 0 ∧ b = 0 := by
  have := LinearIndependent.pair_iff.mp Λ.indep (a : ℝ) (b : ℝ) (by simpa [Complex.real_smul] using h)
  exact_mod_cast this

lemma lin_indep_lem_45 (Λ : PeriodPair) {p : ℕ} (hp : p ≠ 0) {h_step_20693 ν₁ α β : ℤ}
    (aux_sym_6395 : h_step_20693 * β - ν₁ * α = 1) :
    LinearIndependent ℝ ![(h_step_20693 * Λ.ω₁ + ν₁ * Λ.ω₂) / p, α * Λ.ω₁ + β * Λ.ω₂] := by
  rw [LinearIndependent.pair_iff]
  intro s t hst
  have h_step_40546 : (p : ℝ) ≠ 0 := by exact_mod_cast hp
  have h_step_16623 : (h_step_20693 : ℝ) * β - ν₁ * α = 1 := by exact_mod_cast aux_sym_6395
  obtain ⟨h₁, h₂⟩ := LinearIndependent.pair_iff.mp Λ.indep (s / p * h_step_20693 + t * α)
    (s / p * ν₁ + t * β) (by
      simp only [Complex.real_smul] at hst ⊢
      push_cast
      linear_combination hst)
  have hs : s / p = 0 := by linear_combination β * h₁ - α * h₂ - s / p * h_step_16623
  refine ⟨by simpa [h_step_40546] using hs, ?_⟩
  linear_combination h_step_20693 * h₂ - ν₁ * h₁ - t * h_step_16623

lemma iff_of_complex_lem_73 (Λ : PeriodPair) {p : ℕ} (hp : 0 < p) {h_step_20693 ν₁ α β : ℤ}
    (aux_sym_6395 : h_step_20693 * β - ν₁ * α = 1) {u : ℂ} (hu : (p : ℂ) * u = h_step_20693 * Λ.ω₁ + ν₁ * Λ.ω₂) (w : ℂ) :
    (∃ m n : ℤ, m * u + n * (α * Λ.ω₁ + β * Λ.ω₂) = w) ↔
      ∃ k < p, w - k * u ∈ Λ.lattice := by
  constructor
  · rintro ⟨m, n, rfl⟩
    have h₀ : 0 ≤ m % p := Int.emod_nonneg m (by omega)
    have h₁ : m % p < p := Int.emod_lt_of_pos m (by omega)
    have hm : m = m % p + p * (m / p) := by rw [Int.emod_def]; ring
    generalize m % p = r at h₀ h₁ hm
    generalize m / p = q at hm
    refine ⟨r.toNat, by omega, PeriodPair.mem_lattice.mpr ⟨q * h_step_20693 + n * α, q * ν₁ + n * β, ?_⟩⟩
    have hr : ((r.toNat : ℕ) : ℂ) = r := by exact_mod_cast Int.toNat_of_nonneg h₀
    have h_step_34844 : (m : ℂ) = r + p * q := by exact_mod_cast hm
    rw [hr]
    push_cast
    linear_combination (-(q : ℂ)) * hu - u * h_step_34844
  · rintro ⟨k, -, hmem⟩
    obtain ⟨a, b, hab⟩ := PeriodPair.mem_lattice.mp hmem
    have h_step_33330 : (h_step_20693 : ℂ) * β - ν₁ * α = 1 := by exact_mod_cast aux_sym_6395
    refine ⟨k + p * (a * β - b * α), b * h_step_20693 - a * ν₁, ?_⟩
    push_cast
    linear_combination (a * β - b * α : ℂ) * hu + (h_step_20693 * β - ν₁ * α : ℂ) * hab +
      (w - k * u) * h_step_33330

lemma eq_of_complex_lem_377 (Λ : PeriodPair) {p : ℕ} {h_step_20693 ν₁ α β : ℤ}
    (aux_sym_6395 : h_step_20693 * β - ν₁ * α = 1) {u : ℂ} (hu : (p : ℂ) * u = h_step_20693 * Λ.ω₁ + ν₁ * Λ.ω₂)
    {k k' : ℕ} (hk : k < p) (hk' : k' < p) (hmem : ((k : ℂ) - k') * u ∈ Λ.lattice) : k = k' := by
  obtain ⟨a, b, hab⟩ := PeriodPair.mem_lattice.mp hmem
  obtain ⟨ha, hb⟩ := eq_zero_of_complex_lem_4 Λ (a := p * a - ((k : ℤ) - k') * h_step_20693)
    (b := p * b - ((k : ℤ) - k') * ν₁) (by
      push_cast
      linear_combination (p : ℂ) * hab + ((k : ℂ) - k') * hu)
  have hdvd : (p : ℤ) ∣ (k : ℤ) - k' :=
    ⟨a * β - b * α, by linear_combination (-β) * ha + α * hb - ((k : ℤ) - k') * aux_sym_6395⟩
  have habs : |(k : ℤ) - k'| < p := by rw [abs_lt]; constructor <;> omega
  have := Int.eq_zero_of_abs_lt_dvd hdvd habs
  omega

lemma complex_eq_lem_487 (τ : ℂ) {h_step_20693 ν₁ α β : ℤ} (aux_sym_6395 : h_step_20693 * β - ν₁ * α = 1)
    (hD : (h_step_20693 : ℂ) + ν₁ * τ ≠ 0) :
    (((α : ℂ) + β * τ) / (h_step_20693 + ν₁ * τ)).im = τ.im / normSq ((h_step_20693 : ℂ) + ν₁ * τ) := by
  have hN : normSq ((h_step_20693 : ℂ) + ν₁ * τ) ≠ 0 := normSq_eq_zero.not.mpr hD
  have h_step_16623 : (h_step_20693 : ℝ) * β - ν₁ * α = 1 := by exact_mod_cast aux_sym_6395
  rw [div_im]
  simp only [add_re, add_im, mul_re, mul_im, intCast_re, intCast_im, zero_mul, sub_zero,
    add_zero, zero_add]
  field_simp
  linear_combination τ.im * h_step_16623

end AuxNs5985

open AuxNs5985 in
theorem aux_lem_27707 : AuxNs5985 := by
  intro Λ p h_step_20693 ν₁ α β hp aux_sym_6395
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  set u : ℂ := (h_step_20693 * Λ.ω₁ + ν₁ * Λ.ω₂) / p with h_step_24134
  have hu : (p : ℂ) * u = h_step_20693 * Λ.ω₁ + ν₁ * Λ.ω₂ := by rw [h_step_24134]; field_simp
  refine ⟨⟨u, α * Λ.ω₁ + β * Λ.ω₂, lin_indep_lem_45 Λ hp.ne_zero aux_sym_6395⟩, rfl, rfl,
    fun w => ?_, fun k hk k' hk' h => eq_of_complex_lem_377 Λ aux_sym_6395 hu hk hk' h, ?_⟩
  · rw [PeriodPair.mem_lattice]
    exact iff_of_complex_lem_73 Λ hp.pos aux_sym_6395 hu w
  · have hω₁ : Λ.ω₁ ≠ 0 := by simpa using Λ.indep.ne_zero 0
    set τ := Λ.ω₂ / Λ.ω₁ with hτ
    have hD : (h_step_20693 : ℂ) + ν₁ * τ ≠ 0 := by
      intro h0
      have h' : (h_step_20693 : ℂ) * Λ.ω₁ + ν₁ * Λ.ω₂ = 0 := by
        rw [hτ] at h0
        field_simp at h0
        linear_combination h0
      obtain ⟨h₀, h₁⟩ := eq_zero_of_complex_lem_4 Λ h'
      simp [h₀, h₁] at aux_sym_6395
    have h_step_28292 : (α * Λ.ω₁ + β * Λ.ω₂) / u = (p : ℝ) * (((α : ℂ) + β * τ) / (h_step_20693 + ν₁ * τ)) := by
      rw [h_step_24134, hτ]
      rw [hτ] at hD
      push_cast
      field_simp
    have hN : 0 < normSq ((h_step_20693 : ℂ) + ν₁ * τ) := normSq_pos.mpr hD
    change |((α * Λ.ω₁ + β * Λ.ω₂) / u).im| * ‖(h_step_20693 : ℂ) + ν₁ * τ‖ ^ 2 = p * |τ.im|
    rw [h_step_28292, im_ofReal_mul, complex_eq_lem_487 τ aux_sym_6395 hD, Complex.sq_norm, abs_mul, abs_div,
      abs_of_pos hN, Nat.abs_cast]
    field_simp

end AuxNs3019.AuxNs6114.AuxNs2389
