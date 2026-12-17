module
public import Proofs.NumberField.NumberFieldMatrixAlgHom2

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups

private lemma aux_eq_lem_3098 (τ : ℍ) : (aux_sym_2315 τ).ω₁ = 1 := rfl

private lemma aux_eq_lem_9903 (τ : ℍ) : (aux_sym_2315 τ).ω₂ = τ := rfl

private lemma mem_of_complex_lem_120 {L : PeriodPair} {α : ℂ} (h₁ : α * L.ω₁ ∈ L.lattice)
    (h₂ : α * L.ω₂ ∈ L.lattice) {ω : ℂ} (hω : ω ∈ L.lattice) : α * ω ∈ L.lattice := by
  obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hω
  have e : α * (m * L.ω₁ + n * L.ω₂) = m • (α * L.ω₁) + n • (α * L.ω₂) := by
    simp only [zsmul_eq_mul]; ring
  rw [e]
  exact add_mem (Submodule.smul_mem _ m h₁) (Submodule.smul_mem _ n h₂)

private lemma eq_of_complex_lem_383 {L : PeriodPair} {α β : ℂ} (hαβ : α * β = 1)
    (hα : ∀ ω ∈ L.lattice, α * ω ∈ L.lattice) (hβ : ∀ ω ∈ L.lattice, β * ω ∈ L.lattice)
    (n : ℕ) : L.G n = (α ^ n)⁻¹ * L.G n := by
  let e : L.lattice ≃ L.lattice :=
    { toFun := fun l => ⟨α * l, hα l l.2⟩
      invFun := fun l => ⟨β * l, hβ l l.2⟩
      left_inv := fun l => Subtype.ext (by
        change β * (α * l) = l
        rw [← mul_assoc, mul_comm β, hαβ, one_mul])
      right_inv := fun l => Subtype.ext (by
        change α * (β * l) = l
        rw [← mul_assoc, hαβ, one_mul]) }
  calc L.G n = ∑' l : L.lattice, (((e l : L.lattice) : ℂ) ^ n)⁻¹ :=
        (e.tsum_eq fun l : L.lattice => ((l : ℂ) ^ n)⁻¹).symm
    _ = ∑' l : L.lattice, (α ^ n)⁻¹ * ((l : ℂ) ^ n)⁻¹ := by
        refine tsum_congr fun l => ?_
        change ((α * l) ^ n)⁻¹ = _
        rw [mul_pow, mul_inv]
    _ = (α ^ n)⁻¹ * L.G n := tsum_mul_left

private noncomputable def sqrtDef_25 : ℍ :=
  ⟨⟨-1 / 2, Real.sqrt 3 / 2⟩, by
    change 0 < Real.sqrt 3 / 2
    positivity⟩

private lemma complex_sqrt_eq_lem_2 : (sqrtDef_25 : ℂ) = ⟨-1 / 2, Real.sqrt 3 / 2⟩ := rfl

private lemma complex_eq_lem_442 : (sqrtDef_25 : ℂ) ^ 2 = -1 - sqrtDef_25 := by
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  apply Complex.ext
  · simp [complex_sqrt_eq_lem_2, pow_two]
    linear_combination (-1 / 4 : ℝ) * h3
  · simp [complex_sqrt_eq_lem_2, pow_two]
    ring

private lemma complex_mem_lem_28 :
    ∀ ω ∈ (aux_sym_2315 sqrtDef_25).lattice,
      (sqrtDef_25 : ℂ) * ω ∈ (aux_sym_2315 sqrtDef_25).lattice := fun _ hω =>
  mem_of_complex_lem_120
    (PeriodPair.mem_lattice.2 ⟨0, 1, by simp [aux_eq_lem_3098, aux_eq_lem_9903]⟩)
    (PeriodPair.mem_lattice.2 ⟨-1, -1, by
      rw [aux_eq_lem_3098, aux_eq_lem_9903]; push_cast
      linear_combination (-1 : ℂ) * complex_eq_lem_442⟩) hω

private lemma aux_eq_zero_lem_1236 : (aux_sym_2315 sqrtDef_25).G 4 = 0 := by
  set ρ : ℂ := (sqrtDef_25 : ℂ) with h_step_44124
  have hρ : ρ ^ 2 = -1 - ρ := complex_eq_lem_442
  have hβ : ∀ ω ∈ (aux_sym_2315 sqrtDef_25).lattice,
      (-1 - ρ) * ω ∈ (aux_sym_2315 sqrtDef_25).lattice := fun _ hω =>
    mem_of_complex_lem_120
      (PeriodPair.mem_lattice.2 ⟨-1, -1, by rw [aux_eq_lem_3098, aux_eq_lem_9903]; push_cast; ring⟩)
      (PeriodPair.mem_lattice.2 ⟨1, 0, by
        rw [aux_eq_lem_3098, aux_eq_lem_9903]; push_cast
        linear_combination hρ⟩) hω
  have h := eq_of_complex_lem_383 (α := ρ) (by linear_combination (-1 : ℂ) * hρ)
    complex_mem_lem_28 hβ 4
  rw [eq_inv_mul_iff_mul_eq₀ (pow_ne_zero _ sqrtDef_25.ne_zero)] at h
  have h1 : ρ - 1 ≠ 0 := by
    intro h0
    have aux_sym_6739 := congrArg Complex.im h0
    simp [h_step_44124, complex_sqrt_eq_lem_2] at aux_sym_6739
  have h2 : (ρ - 1) * (aux_sym_2315 sqrtDef_25).G 4 = 0 := by
    linear_combination h - (ρ ^ 2 - ρ) * (aux_sym_2315 sqrtDef_25).G 4 * hρ
  exact (mul_eq_zero.1 h2).resolve_left h1

private lemma complex_mem_lem_30 :
    ∀ ω ∈ (aux_sym_2315 UpperHalfPlane.I).lattice,
      Complex.I * ω ∈ (aux_sym_2315 UpperHalfPlane.I).lattice := fun _ hω =>
  mem_of_complex_lem_120
    (PeriodPair.mem_lattice.2 ⟨0, 1, by simp [aux_eq_lem_3098, aux_eq_lem_9903]⟩)
    (PeriodPair.mem_lattice.2 ⟨-1, 0, by simp [aux_eq_lem_3098, aux_eq_lem_9903]⟩) hω

private lemma aux_eq_zero_lem_532 : (aux_sym_2315 UpperHalfPlane.I).G 6 = 0 := by
  have hβ : ∀ ω ∈ (aux_sym_2315 UpperHalfPlane.I).lattice,
      (-Complex.I) * ω ∈ (aux_sym_2315 UpperHalfPlane.I).lattice := fun _ hω =>
    mem_of_complex_lem_120
      (PeriodPair.mem_lattice.2 ⟨0, -1, by simp [aux_eq_lem_3098, aux_eq_lem_9903]⟩)
      (PeriodPair.mem_lattice.2 ⟨1, 0, by simp [aux_eq_lem_3098, aux_eq_lem_9903]⟩) hω
  have h := eq_of_complex_lem_383 (α := Complex.I) (by simp) complex_mem_lem_30 hβ 6
  rw [eq_inv_mul_iff_mul_eq₀ (pow_ne_zero _ Complex.I_ne_zero)] at h
  linear_combination (-1 / 2 : ℂ) * h + (1 / 2 : ℂ) * (aux_sym_2315 UpperHalfPlane.I).G 6 *
    (Complex.I ^ 4 - Complex.I ^ 2 + 1) * Complex.I_sq

private lemma complex_ne_zero_lem_9 (g : SL(2, ℤ)) (τ : ℍ) : (g 1 0 : ℂ) * τ + g 1 1 ≠ 0 := by
  have aux_sym_6395 : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    rw [← Matrix.det_fin_two]; exact g.det_coe
  intro h0
  have aux_sym_6739 := congrArg Complex.im h0
  have aux_sym_8919 := congrArg Complex.re h0
  simp [τ.im_ne_zero] at aux_sym_6739 aux_sym_8919
  simp [aux_sym_6739] at aux_sym_8919
  rw [aux_sym_6739, aux_sym_8919] at aux_sym_6395
  simp at aux_sym_6395

private lemma complex_eq_lem_249 (g : SL(2, ℤ)) (τ : ℍ) :
    ((g • τ : ℍ) : ℂ) = ((g 0 0 : ℂ) * τ + g 0 1) / ((g 1 0 : ℂ) * τ + g 1 1) := by
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]
  simp

private lemma complex_iff_lem_29 (g : SL(2, ℤ)) (τ : ℍ) (x : ℂ) :
    x ∈ (aux_sym_2315 (g • τ)).lattice ↔
      ((g 1 0 : ℂ) * τ + g 1 1) * x ∈ (aux_sym_2315 τ).lattice := by
  have aux_sym_6395 : (g 0 0 : ℂ) * g 1 1 - g 0 1 * g 1 0 = 1 := by
    have h : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
      rw [← Matrix.det_fin_two]; exact g.det_coe
    exact_mod_cast h
  have hμ := complex_ne_zero_lem_9 g τ
  have h_step_41797 := complex_eq_lem_249 g τ
  simp only [PeriodPair.mem_lattice, aux_eq_lem_3098, aux_eq_lem_9903, h_step_41797]
  constructor
  · rintro ⟨m, n, rfl⟩
    refine ⟨m * g 1 1 + n * g 0 1, m * g 1 0 + n * g 0 0, ?_⟩
    push_cast
    field_simp
    ring
  · rintro ⟨m, n, h⟩
    refine ⟨m * g 0 0 - n * g 0 1, n * g 1 1 - m * g 1 0, ?_⟩
    have hx : x = (m * 1 + n * (τ : ℂ)) / ((g 1 0 : ℂ) * τ + g 1 1) := by
      rw [h]; field_simp
    rw [hx]
    push_cast
    field_simp
    linear_combination (m + n * (τ : ℂ)) * aux_sym_6395

private lemma aux_ne_lem_146 (g : SL(2, ℤ)) : g • sqrtDef_25 ≠ UpperHalfPlane.I := by
  intro hg
  have aux_sym_6395 : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    rw [← Matrix.det_fin_two]; exact g.det_coe
  have h := congrArg (fun z : ℍ => (z : ℂ)) hg
  simp only [complex_eq_lem_249, UpperHalfPlane.coe_I] at h
  rw [div_eq_iff (complex_ne_zero_lem_9 g sqrtDef_25)] at h
  have aux_sym_8919 := congrArg Complex.re h
  have aux_sym_6739 := congrArg Complex.im h
  simp [complex_sqrt_eq_lem_2] at aux_sym_8919 aux_sym_6739
  have hirr := (irrational_iff_ne_rational _).1 (by simpa using Nat.prime_three.irrational_sqrt)
  have hc : g 1 0 = 0 := by
    by_contra hc
    apply hirr (g 0 0 - 2 * g 0 1) (g 1 0) hc
    field_simp
    push_cast
    linarith
  have ha : g 0 0 = 0 := by
    by_contra ha
    apply hirr (2 * g 1 1 - g 1 0) (g 0 0) ha
    field_simp
    push_cast
    linarith
  rw [ha, hc] at aux_sym_6395
  simp at aux_sym_6395

private lemma aux_eq_zero_lem_256 (aux_sym_5952 : auxDef_3268) : aux_sym_10519 sqrtDef_25 = 0 := by
  rw [← aux_sym_5952, aux_sym_4549, complexDef_157, PeriodPair.g₂, aux_eq_zero_lem_1236]
  simp

private lemma aux_eq_lem_5386 (hF : complexDef_569) (aux_sym_5952 : auxDef_3268) : aux_sym_10519 UpperHalfPlane.I = 1728 := by
  have h_step_48336 : complexDef_214 UpperHalfPlane.I = 0 := by
    rw [complexDef_214, PeriodPair.g₃, aux_eq_zero_lem_532]
    simp
  by_cases hc₄ : complexDef_157 UpperHalfPlane.I = 0
  · exfalso
    have h0 : aux_sym_10519 sqrtDef_25 = aux_sym_10519 UpperHalfPlane.I := by
      rw [aux_eq_zero_lem_256 aux_sym_5952, ← aux_sym_5952, aux_sym_4549, hc₄]
      simp
    obtain ⟨g, hg⟩ := (hF.2 sqrtDef_25 UpperHalfPlane.I).1 h0
    exact aux_ne_lem_146 g hg
  · rw [← aux_sym_5952, aux_sym_4549, complexDef_55, h_step_48336]
    field_simp
    ring

theorem complex_ne_lem_9 (hF : complexDef_569) (aux_sym_5952 : auxDef_3268) (τ : ℍ)
    (hj : aux_sym_10519 τ = 0 ∨ aux_sym_10519 τ = 1728) :
    ∃ α : ℂ, (∀ ω ∈ (aux_sym_2315 τ).lattice, α * ω ∈ (aux_sym_2315 τ).lattice) ∧ ∀ n : ℤ, α ≠ n := by
  obtain ⟨τ₀, α, h_step_13602, hα, h_step_26521⟩ : ∃ τ₀ : ℍ, ∃ α : ℂ, aux_sym_10519 τ₀ = aux_sym_10519 τ ∧
      (∀ ω ∈ (aux_sym_2315 τ₀).lattice, α * ω ∈ (aux_sym_2315 τ₀).lattice) ∧ ∀ n : ℤ, α ≠ n := by
    rcases hj with h | h
    · refine ⟨sqrtDef_25, sqrtDef_25, by rw [aux_eq_zero_lem_256 aux_sym_5952, h],
        complex_mem_lem_28, fun n hn => ?_⟩
      have aux_sym_6739 := congrArg Complex.im hn
      simp [complex_sqrt_eq_lem_2] at aux_sym_6739
    · refine ⟨UpperHalfPlane.I, Complex.I, by rw [aux_eq_lem_5386 hF aux_sym_5952, h], complex_mem_lem_30, fun n hn => ?_⟩
      simpa using congrArg Complex.im hn
  obtain ⟨g, rfl⟩ := (hF.2 τ₀ τ).1 h_step_13602
  refine ⟨α, fun ω hω => ?_, h_step_26521⟩
  rw [complex_iff_lem_29] at hω ⊢
  rw [mul_left_comm]
  exact hα _ hω

end AuxNs3019
