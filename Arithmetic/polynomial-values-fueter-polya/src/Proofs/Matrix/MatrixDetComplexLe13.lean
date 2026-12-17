module

public import Proofs.Complex.ComplexFinsetIUnion
public import Mathlib.NumberTheory.ModularForms.SlashActions

@[expose] public section

open UpperHalfPlane

open scoped MatrixGroups

noncomputable section

namespace aux_sym_3002

private lemma aux_le_lem_4717 (p q r s : ℤ) (hm : 0 < p * s - q * r) :
    ∃ α β γ' δ a b d : ℤ, α * δ - β * γ' = 1 ∧ 0 < a ∧ 0 < d ∧ 0 ≤ b ∧ b < d ∧
      a * d = p * s - q * r ∧ α * a = p ∧ γ' * a = r ∧ α * b + β * d = q ∧
      γ' * b + δ * d = s := by
  set g : ℤ := (Int.gcd p r : ℤ) with h_step_45057
  have hg : 0 < g := by
    rw [h_step_45057, Nat.cast_pos, Int.gcd_pos_iff]
    by_contra h
    push Not at h
    rw [h.1, h.2] at hm
    simp at hm
  obtain ⟨p', hp⟩ : g ∣ p := Int.gcd_dvd_left p r
  obtain ⟨r', hr⟩ : g ∣ r := Int.gcd_dvd_right p r
  set u := Int.gcdA p r
  set v := Int.gcdB p r
  have h_step_20222 : g = p * u + r * v := Int.gcd_eq_gcd_ab p r
  have h1 : p' * u + r' * v = 1 := by
    refine mul_left_cancel₀ hg.ne' ?_
    linear_combination (-1 : ℤ) * h_step_20222 - u * hp - v * hr
  obtain ⟨d, hd⟩ : ∃ d : ℤ, d = p' * s - r' * q := ⟨_, rfl⟩
  have hgd : g * d = p * s - q * r := by linear_combination g * hd - s * hp + q * hr
  have h_step_21006 : 0 < d := by
    by_contra h
    push Not at h
    nlinarith
  obtain ⟨b₀, hb₀⟩ : ∃ b₀ : ℤ, b₀ = u * q + v * s := ⟨_, rfl⟩
  have aux_sym_2075 : d * (b₀ / d) + b₀ % d = b₀ := Int.mul_ediv_add_emod b₀ d
  refine ⟨p', p' * (b₀ / d) - v, r', r' * (b₀ / d) + u, g, b₀ % d, d, ?_, hg, h_step_21006,
    Int.emod_nonneg _ h_step_21006.ne', Int.emod_lt_of_pos _ h_step_21006, hgd, ?_, ?_, ?_, ?_⟩
  · linear_combination h1
  · linear_combination (-1 : ℤ) * hp
  · linear_combination (-1 : ℤ) * hr
  · linear_combination p' * aux_sym_2075 + p' * hb₀ - v * hd + q * h1
  · linear_combination r' * aux_sym_2075 + r' * hb₀ + u * hd + s * h1

theorem det_complex_eq_of_matrix_lem_6 (A : Matrix (Fin 2) (Fin 2) ℤ) (hA : 0 < A.det) :
    ∃ γ : SL(2, ℤ), ∃ x ∈ aux_sym_6642 A.det.toNat, ∀ τ : ℍ,
      ((γ • aux_sym_5569 x τ : ℍ) : ℂ) = (A 0 0 * τ + A 0 1) / (A 1 0 * τ + A 1 1) := by
  obtain ⟨α, β, γ', δ, a, b, d, aux_sym_6395, ha, hd, hb, aux_sym_7917, aux_sym_5150, hαa, h_step_40705, h_step_12611, h_step_19181⟩ :=
    aux_le_lem_4717 (A 0 0) (A 0 1) (A 1 0) (A 1 1) (by rw [← Matrix.det_fin_two]; exact hA)
  have h_step_15243 : A.det = a * d := by rw [Matrix.det_fin_two]; linarith
  obtain ⟨γ, hγ⟩ : ∃ γ : SL(2, ℤ), (γ : Matrix (Fin 2) (Fin 2) ℤ) = !![α, β; γ', δ] :=
    ⟨⟨_, by rw [Matrix.det_fin_two_of]; exact aux_sym_6395⟩, rfl⟩
  refine ⟨γ,
    (a.toNat, b.toNat, d.toNat), ?_, fun τ ↦ ?_⟩
  · refine Finset.mem_biUnion.2 ⟨(a.toNat, d.toNat), Nat.mem_divisorsAntidiagonal.2 ⟨?_, ?_⟩,
      Finset.mem_image.2 ⟨b.toNat, Finset.mem_range.2 (by omega), rfl⟩⟩
    · rw [h_step_15243, Int.toNat_mul ha.le hd.le]
    · omega
  have hcast : ∀ n : ℤ, 0 ≤ n → ((n.toNat : ℕ) : ℂ) = (n : ℂ) := fun n hn ↦ by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hn]
  have h_step_21744 : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have aux_sym_6739 : 0 < (((a.toNat : ℂ) * τ + b.toNat) / d.toNat).im := by
    rw [hcast a ha.le, hcast b hb, hcast d hd.le]
    have : (((a : ℂ) * τ + b) / d).im = a * τ.im / d := by
      simp [Complex.div_intCast_im]
    rw [this]
    have : (0 : ℝ) < a := by exact_mod_cast ha
    have : (0 : ℝ) < d := by exact_mod_cast hd
    have := τ.im_pos
    positivity
  have hx : (aux_sym_5569 (a.toNat, b.toNat, d.toNat) τ : ℂ) = ((a : ℂ) * τ + b) / d := by
    rw [aux_sym_5569, ofComplex_apply_of_im_pos aux_sym_6739]
    change ((a.toNat : ℂ) * τ + b.toNat) / d.toNat = _
    rw [hcast a ha.le, hcast b hb, hcast d hd.le]
  rw [coe_specialLinearGroup_apply, hx]
  simp only [hγ, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one,
    algebraMap_int_eq, eq_intCast, Complex.ofReal_intCast]
  have hnum : (α : ℂ) * (((a : ℂ) * τ + b) / d) + β = ((A 0 0 : ℂ) * τ + A 0 1) / d := by
    rw [← hαa, ← h_step_12611]
    push_cast
    field_simp
    ring
  have hden : (γ' : ℂ) * (((a : ℂ) * τ + b) / d) + δ = ((A 1 0 : ℂ) * τ + A 1 1) / d := by
    rw [← h_step_40705, ← h_step_19181]
    push_cast
    field_simp
    ring
  rw [hnum, hden, div_div_div_cancel_right₀ h_step_21744]

end aux_sym_3002
