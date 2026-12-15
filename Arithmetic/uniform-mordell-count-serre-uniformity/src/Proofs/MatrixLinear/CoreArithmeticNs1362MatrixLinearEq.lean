module
public import Proofs.ArtinGalois.CoreArithmeticNs1362AbelianHeightsNs574

@[expose] public section

namespace Corollaries.CoreArithmeticNs3564.CoreArithmeticNs1362

open Complex

namespace MatrixLinearNs2542

lemma matrix_linear_eq_zero_lem_26 (Λ : PeriodPair) {a b : ℤ} (h : (a : ℂ) * Λ.ω₁ + b * Λ.ω₂ = 0) :
    a = 0 ∧ b = 0 := by
  have := LinearIndependent.pair_iff.mp Λ.indep (a : ℝ) (b : ℝ) (by simpa [Complex.real_smul] using h)
  exact_mod_cast this

lemma lin_indep_prop_lem_70 (Λ : PeriodPair) {p : ℕ} (hp : p ≠ 0) {h_step_hyp_23374 ν₁ α β : ℤ}
    (diff_det_eq_of_matrix_lem_6 : h_step_hyp_23374 * β - ν₁ * α = 1) :
    LinearIndependent ℝ ![(h_step_hyp_23374 * Λ.ω₁ + ν₁ * Λ.ω₂) / p, α * Λ.ω₁ + β * Λ.ω₂] := by
  rw [LinearIndependent.pair_iff]
  intro s t hst
  have h_eq_hyp_7056 : (p : ℝ) ≠ 0 := by exact_mod_cast hp
  have h_det_hyp_34 : (h_step_hyp_23374 : ℝ) * β - ν₁ * α = 1 := by exact_mod_cast diff_det_eq_of_matrix_lem_6
  obtain ⟨h₁, h₂⟩ := LinearIndependent.pair_iff.mp Λ.indep (s / p * h_step_hyp_23374 + t * α)
    (s / p * ν₁ + t * β) (by
      simp only [Complex.real_smul] at hst ⊢
      push_cast
      linear_combination hst)
  have hs : s / p = 0 := by linear_combination β * h₁ - α * h₂ - s / p * h_det_hyp_34
  refine ⟨by simpa [h_eq_hyp_7056] using hs, ?_⟩
  linear_combination h_step_hyp_23374 * h₂ - ν₁ * h₁ - t * h_det_hyp_34

lemma matrix_linear_iff_lem_782 (Λ : PeriodPair) {p : ℕ} (hp : 0 < p) {h_step_hyp_23374 ν₁ α β : ℤ}
    (diff_det_eq_of_matrix_lem_6 : h_step_hyp_23374 * β - ν₁ * α = 1) {u : ℂ} (hu : (p : ℂ) * u = h_step_hyp_23374 * Λ.ω₁ + ν₁ * Λ.ω₂) (w : ℂ) :
    (∃ m n : ℤ, m * u + n * (α * Λ.ω₁ + β * Λ.ω₂) = w) ↔
      ∃ k < p, w - k * u ∈ Λ.lattice := by
  constructor
  · rintro ⟨m, n, rfl⟩
    have h₀ : 0 ≤ m % p := Int.emod_nonneg m (by omega)
    have h₁ : m % p < p := Int.emod_lt_of_pos m (by omega)
    have hm : m = m % p + p * (m / p) := by rw [Int.emod_def]; ring
    generalize m % p = r at h₀ h₁ hm
    generalize m / p = q at hm
    refine ⟨r.toNat, by omega, PeriodPair.mem_lattice.mpr ⟨q * h_step_hyp_23374 + n * α, q * ν₁ + n * β, ?_⟩⟩
    have hr : ((r.toNat : ℕ) : ℂ) = r := by exact_mod_cast Int.toNat_of_nonneg h₀
    have h_lt_hyp_1426 : (m : ℂ) = r + p * q := by exact_mod_cast hm
    rw [hr]
    push_cast
    linear_combination (-(q : ℂ)) * hu - u * h_lt_hyp_1426
  · rintro ⟨k, -, hmem⟩
    obtain ⟨a, b, hab⟩ := PeriodPair.mem_lattice.mp hmem
    have h_det_eq_hyp_12 : (h_step_hyp_23374 : ℂ) * β - ν₁ * α = 1 := by exact_mod_cast diff_det_eq_of_matrix_lem_6
    refine ⟨k + p * (a * β - b * α), b * h_step_hyp_23374 - a * ν₁, ?_⟩
    push_cast
    linear_combination (a * β - b * α : ℂ) * hu + (h_step_hyp_23374 * β - ν₁ * α : ℂ) * hab +
      (w - k * u) * h_det_eq_hyp_12

lemma matrix_linear_eq_lem_4960 (Λ : PeriodPair) {p : ℕ} {h_step_hyp_23374 ν₁ α β : ℤ}
    (diff_det_eq_of_matrix_lem_6 : h_step_hyp_23374 * β - ν₁ * α = 1) {u : ℂ} (hu : (p : ℂ) * u = h_step_hyp_23374 * Λ.ω₁ + ν₁ * Λ.ω₂)
    {k k' : ℕ} (hk : k < p) (hk' : k' < p) (hmem : ((k : ℂ) - k') * u ∈ Λ.lattice) : k = k' := by
  obtain ⟨a, b, hab⟩ := PeriodPair.mem_lattice.mp hmem
  obtain ⟨ha, hb⟩ := matrix_linear_eq_zero_lem_26 Λ (a := p * a - ((k : ℤ) - k') * h_step_hyp_23374)
    (b := p * b - ((k : ℤ) - k') * ν₁) (by
      push_cast
      linear_combination (p : ℂ) * hab + ((k : ℂ) - k') * hu)
  have hdvd : (p : ℤ) ∣ (k : ℤ) - k' :=
    ⟨a * β - b * α, by linear_combination (-β) * ha + α * hb - ((k : ℤ) - k') * diff_det_eq_of_matrix_lem_6⟩
  have habs : |(k : ℤ) - k'| < p := by rw [abs_lt]; constructor <;> omega
  have := Int.eq_zero_of_abs_lt_dvd hdvd habs
  omega

lemma matrix_linear_eq_lem_9124 (τ : ℂ) {h_step_hyp_23374 ν₁ α β : ℤ} (diff_det_eq_of_matrix_lem_6 : h_step_hyp_23374 * β - ν₁ * α = 1)
    (hD : (h_step_hyp_23374 : ℂ) + ν₁ * τ ≠ 0) :
    (((α : ℂ) + β * τ) / (h_step_hyp_23374 + ν₁ * τ)).im = τ.im / normSq ((h_step_hyp_23374 : ℂ) + ν₁ * τ) := by
  have hN : normSq ((h_step_hyp_23374 : ℂ) + ν₁ * τ) ≠ 0 := normSq_eq_zero.not.mpr hD
  have h_det_hyp_34 : (h_step_hyp_23374 : ℝ) * β - ν₁ * α = 1 := by exact_mod_cast diff_det_eq_of_matrix_lem_6
  rw [div_im]
  simp only [add_re, add_im, mul_re, mul_im, intCast_re, intCast_im, zero_mul, sub_zero,
    add_zero, zero_add]
  field_simp
  linear_combination τ.im * h_det_hyp_34

end MatrixLinearNs2542

open MatrixLinearNs2542 in
theorem matrix_linear_ne_zero_lem_714 : MatrixLinearNs2542 := by
  intro Λ p h_step_hyp_23374 ν₁ α β hp diff_det_eq_of_matrix_lem_6
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  set u : ℂ := (h_step_hyp_23374 * Λ.ω₁ + ν₁ * Λ.ω₂) / p with h_step_hyp_27284
  have hu : (p : ℂ) * u = h_step_hyp_23374 * Λ.ω₁ + ν₁ * Λ.ω₂ := by rw [h_step_hyp_27284]; field_simp
  refine ⟨⟨u, α * Λ.ω₁ + β * Λ.ω₂, lin_indep_prop_lem_70 Λ hp.ne_zero diff_det_eq_of_matrix_lem_6⟩, rfl, rfl,
    fun w => ?_, fun k hk k' hk' h => matrix_linear_eq_lem_4960 Λ diff_det_eq_of_matrix_lem_6 hu hk hk' h, ?_⟩
  · rw [PeriodPair.mem_lattice]
    exact matrix_linear_iff_lem_782 Λ hp.pos diff_det_eq_of_matrix_lem_6 hu w
  · have hω₁ : Λ.ω₁ ≠ 0 := by simpa using Λ.indep.ne_zero 0
    set τ := Λ.ω₂ / Λ.ω₁ with hτ
    have hD : (h_step_hyp_23374 : ℂ) + ν₁ * τ ≠ 0 := by
      intro h0
      have h' : (h_step_hyp_23374 : ℂ) * Λ.ω₁ + ν₁ * Λ.ω₂ = 0 := by
        rw [hτ] at h0
        field_simp at h0
        linear_combination h0
      obtain ⟨h₀, h₁⟩ := matrix_linear_eq_zero_lem_26 Λ h'
      simp [h₀, h₁] at diff_det_eq_of_matrix_lem_6
    have h_eq_hyp_4880 : (α * Λ.ω₁ + β * Λ.ω₂) / u = (p : ℝ) * (((α : ℂ) + β * τ) / (h_step_hyp_23374 + ν₁ * τ)) := by
      rw [h_step_hyp_27284, hτ]
      rw [hτ] at hD
      push_cast
      field_simp
    have hN : 0 < normSq ((h_step_hyp_23374 : ℂ) + ν₁ * τ) := normSq_pos.mpr hD
    change |((α * Λ.ω₁ + β * Λ.ω₂) / u).im| * ‖(h_step_hyp_23374 : ℂ) + ν₁ * τ‖ ^ 2 = p * |τ.im|
    rw [h_eq_hyp_4880, im_ofReal_mul, matrix_linear_eq_lem_9124 τ diff_det_eq_of_matrix_lem_6 hD, Complex.sq_norm, abs_mul, abs_div,
      abs_of_pos hN, Nat.abs_cast]
    field_simp

end Corollaries.CoreArithmeticNs3564.CoreArithmeticNs1362
