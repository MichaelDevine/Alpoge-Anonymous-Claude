module
public import Proofs.AbelianHeights.CorollariesConvexMeasure76
public import Proofs.AbelianHeights.CorollariesAbelianHeightsNe

@[expose] public section

namespace Corollaries

open WeierstrassCurve WeierstrassCurve.Affine

private theorem abelian_heights_iff_lem_38 {L₁ L₂ : PeriodPair} {β : ℂ} :
    β ∈ convexMeasureDef_76 L₁ L₂ ↔ ∀ ω ∈ L₁.lattice, β * ω ∈ L₂.lattice :=
  Iff.rfl

private theorem abelian_heights_mem_lem_4 {L : PeriodPair} {β β' : ℂ} (hβ : β ∈ convexMeasureDef_76 L L)
    (hβ' : β' ∈ convexMeasureDef_76 L L) : β * β' ∈ convexMeasureDef_76 L L := fun ω hω => by
  simpa [mul_assoc] using hβ _ (hβ' ω hω)

private theorem matrix_linear_ne_zero_lem_248 (L : PeriodPair) : L.ω₁ ≠ 0 := by
  simpa using L.indep.ne_zero 0

private theorem abelian_heights_eq_zero_lem_132 {L : PeriodPair} {β : ℂ} (hβ : β.im = 0) {a k : ℤ}
    (h : β * L.ω₁ = a * L.ω₁ + k * L.ω₂) : k = 0 ∧ β = a := by
  have h_step_hyp_50636 : β = (β.re : ℂ) := Complex.ext (by simp) (by simp [hβ])
  have h0 : (β.re - a) • L.ω₁ + (-(k : ℝ)) • L.ω₂ = 0 := by
    rw [h_step_hyp_50636] at h
    simp only [Complex.real_smul]
    push_cast
    linear_combination h
  obtain ⟨h1, h2⟩ := LinearIndependent.pair_iff.mp L.indep _ _ h0
  refine ⟨by exact_mod_cast neg_eq_zero.mp h2, ?_⟩
  rw [h_step_hyp_50636, show β.re = a by linarith]
  simp

private def abelianHeightsDef_742 (L : PeriodPair) : AddSubgroup ℤ where
  carrier := {k | ∃ β ∈ convexMeasureDef_76 L L, ∃ a : ℤ, β * L.ω₁ = a * L.ω₁ + k * L.ω₂}
  add_mem' := by
    rintro k k' ⟨β, hβ, a, h⟩ ⟨β', hβ', a', h'⟩
    exact ⟨β + β', add_mem hβ hβ', a + a', by push_cast; linear_combination h + h'⟩
  zero_mem' := ⟨0, zero_mem _, 0, by simp⟩
  neg_mem' := by
    rintro k ⟨β, hβ, a, h⟩
    exact ⟨-β, neg_mem hβ, -a, by push_cast; linear_combination -h⟩

theorem abelian_heights_eq_lem_2660 {L : PeriodPair} (h : ∃ γ ∈ convexMeasureDef_76 L L, ∀ m : ℤ, γ ≠ m) :
    ∃ (ω : ℂ) (t n : ℤ), ω ∈ convexMeasureDef_76 L L ∧ ω ^ 2 = t * ω - n ∧ t ^ 2 < 4 * n ∧
      ∀ γ ∈ convexMeasureDef_76 L L, ∃ a b : ℤ, γ = a + b * ω := by
  obtain ⟨γ, hγ, h_step_hyp_26646⟩ := h
  obtain ⟨d, hd⟩ := Int.subgroup_cyclic (abelianHeightsDef_742 L)
  obtain ⟨ω, hω, a₀, ha₀⟩ : d ∈ abelianHeightsDef_742 L := hd ▸ AddSubgroup.mem_closure_singleton_self d
  have hrep : ∀ β ∈ convexMeasureDef_76 L L, ∃ a b : ℤ, β = a + b * ω := by
    intro β hβ
    obtain ⟨a, k, hak⟩ := PeriodPair.mem_lattice.mp (hβ _ L.ω₁_mem_lattice)
    have hk : k ∈ abelianHeightsDef_742 L := ⟨β, hβ, a, hak.symm⟩
    rw [hd, AddSubgroup.mem_closure_singleton] at hk
    obtain ⟨n, rfl⟩ := hk
    refine ⟨a - n * a₀, n, ?_⟩
    have h1 : (β - n * ω) * L.ω₁ = ((a - n * a₀ : ℤ) : ℂ) * L.ω₁ := by
      simp only [zsmul_eq_mul] at hak
      push_cast at hak ⊢
      linear_combination (-1 : ℂ) * hak - (n : ℂ) * ha₀
    linear_combination mul_right_cancel₀ (matrix_linear_ne_zero_lem_248 L) h1
  have core_arithmetic_eq_of_has_deriv_lem : ω.im ≠ 0 := by
    intro h0
    obtain ⟨-, h_step_hyp_20938⟩ := abelian_heights_eq_zero_lem_132 h0 ha₀
    obtain ⟨a, b, rfl⟩ := hrep γ hγ
    exact h_step_hyp_26646 (a + b * a₀) (by rw [h_step_hyp_20938]; push_cast; ring)
  obtain ⟨a, b, hab⟩ := hrep (ω * ω) (abelian_heights_mem_lem_4 hω hω)
  refine ⟨ω, b, -a, hω, by push_cast; linear_combination hab, ?_, hrep⟩
  have core_arithmetic_eq_of_has_deriv_lem_2 := congrArg Complex.re hab
  have h_cont_hyp_250 := congrArg Complex.im hab
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.intCast_re,
    Complex.intCast_im] at core_arithmetic_eq_of_has_deriv_lem_2 h_cont_hyp_250
  have hb : (b : ℝ) = 2 * ω.re := by
    apply mul_left_cancel₀ core_arithmetic_eq_of_has_deriv_lem
    linarith
  have hpos : 0 < ω.im ^ 2 := by positivity
  have : ((b : ℤ) : ℝ) ^ 2 < 4 * ((-a : ℤ) : ℝ) := by
    push_cast
    nlinarith
  exact_mod_cast this

theorem abelian_heights_ne_lem_22 {F : Type} [Field F] {W : WeierstrassCurve F} {σ : F →+* ℂ}
    {L : PeriodPair} (hL : IsAbelianHeightsEqPred336 (W.map σ) L) (h : ¬ IsAbelianHeightsExistsPred54 W σ) :
    ∃ γ ∈ convexMeasureDef_76 L L, ∀ m : ℤ, γ ≠ m := by
  simp only [IsAbelianHeightsExistsPred54, not_forall, not_exists] at h
  obtain ⟨L', hL', γ, hγ, coeff_ne_zero_of_val_lem⟩ := h
  have he : L'.lattice = L.lattice :=
    abelian_heights_eq_lem_48 (hL'.1.trans hL.1.symm) (hL'.2.trans hL.2.symm)
  refine ⟨γ, abelian_heights_iff_lem_38.mpr fun ω hω => ?_, coeff_ne_zero_of_val_lem⟩
  rw [← he] at hω ⊢
  exact hγ ω hω

end Corollaries
