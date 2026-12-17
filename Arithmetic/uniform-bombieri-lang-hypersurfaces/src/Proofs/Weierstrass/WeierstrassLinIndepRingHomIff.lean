module
public import Proofs.Weierstrass.WeierstrassMatrixZmod3
public import Proofs.Weierstrass.WeierstrassComplexNhdsNe

@[expose] public section

namespace AuxNs3019

open WeierstrassCurve WeierstrassCurve.Affine

private theorem iff_of_complex_lem_24 {L₁ L₂ : PeriodPair} {β : ℂ} :
    β ∈ aux_decl_480 L₁ L₂ ↔ ∀ ω ∈ L₁.lattice, β * ω ∈ L₂.lattice :=
  Iff.rfl

private theorem mem_of_complex_lem_9 {L : PeriodPair} {β β' : ℂ} (hβ : β ∈ aux_decl_480 L L)
    (hβ' : β' ∈ aux_decl_480 L L) : β * β' ∈ aux_decl_480 L L := fun ω hω => by
  simpa [mul_assoc] using hβ _ (hβ' ω hω)

private theorem aux_ne_zero_lem_281 (L : PeriodPair) : L.ω₁ ≠ 0 := by
  simpa using L.indep.ne_zero 0

private theorem eq_zero_of_complex_lem_90 {L : PeriodPair} {β : ℂ} (hβ : β.im = 0) {a k : ℤ}
    (h : β * L.ω₁ = a * L.ω₁ + k * L.ω₂) : k = 0 ∧ β = a := by
  have h_step_44835 : β = (β.re : ℂ) := Complex.ext (by simp) (by simp [hβ])
  have h0 : (β.re - a) • L.ω₁ + (-(k : ℝ)) • L.ω₂ = 0 := by
    rw [h_step_44835] at h
    simp only [Complex.real_smul]
    push_cast
    linear_combination h
  obtain ⟨h1, h2⟩ := LinearIndependent.pair_iff.mp L.indep _ _ h0
  refine ⟨by exact_mod_cast neg_eq_zero.mp h2, ?_⟩
  rw [h_step_44835, show β.re = a by linarith]
  simp

private def auxDef_12384 (L : PeriodPair) : AddSubgroup ℤ where
  carrier := {k | ∃ β ∈ aux_decl_480 L L, ∃ a : ℤ, β * L.ω₁ = a * L.ω₁ + k * L.ω₂}
  add_mem' := by
    rintro k k' ⟨β, hβ, a, h⟩ ⟨β', hβ', a', h'⟩
    exact ⟨β + β', add_mem hβ hβ', a + a', by push_cast; linear_combination h + h'⟩
  zero_mem' := ⟨0, zero_mem _, 0, by simp⟩
  neg_mem' := by
    rintro k ⟨β, hβ, a, h⟩
    exact ⟨-β, neg_mem hβ, -a, by push_cast; linear_combination -h⟩

theorem complex_lt_lem_23 {L : PeriodPair} (h : ∃ γ ∈ aux_decl_480 L L, ∀ m : ℤ, γ ≠ m) :
    ∃ (ω : ℂ) (t n : ℤ), ω ∈ aux_decl_480 L L ∧ ω ^ 2 = t * ω - n ∧ t ^ 2 < 4 * n ∧
      ∀ γ ∈ aux_decl_480 L L, ∃ a b : ℤ, γ = a + b * ω := by
  obtain ⟨γ, hγ, h_step_23577⟩ := h
  obtain ⟨d, hd⟩ := Int.subgroup_cyclic (auxDef_12384 L)
  obtain ⟨ω, hω, a₀, ha₀⟩ : d ∈ auxDef_12384 L := hd ▸ AddSubgroup.mem_closure_singleton_self d
  have hrep : ∀ β ∈ aux_decl_480 L L, ∃ a b : ℤ, β = a + b * ω := by
    intro β hβ
    obtain ⟨a, k, hak⟩ := PeriodPair.mem_lattice.mp (hβ _ L.ω₁_mem_lattice)
    have hk : k ∈ auxDef_12384 L := ⟨β, hβ, a, hak.symm⟩
    rw [hd, AddSubgroup.mem_closure_singleton] at hk
    obtain ⟨n, rfl⟩ := hk
    refine ⟨a - n * a₀, n, ?_⟩
    have h1 : (β - n * ω) * L.ω₁ = ((a - n * a₀ : ℤ) : ℂ) * L.ω₁ := by
      simp only [zsmul_eq_mul] at hak
      push_cast at hak ⊢
      linear_combination (-1 : ℂ) * hak - (n : ℂ) * ha₀
    linear_combination mul_right_cancel₀ (aux_ne_zero_lem_281 L) h1
  have aux_sym_6739 : ω.im ≠ 0 := by
    intro h0
    obtain ⟨-, h_step_18523⟩ := eq_zero_of_complex_lem_90 h0 ha₀
    obtain ⟨a, b, rfl⟩ := hrep γ hγ
    exact h_step_23577 (a + b * a₀) (by rw [h_step_18523]; push_cast; ring)
  obtain ⟨a, b, hab⟩ := hrep (ω * ω) (mem_of_complex_lem_9 hω hω)
  refine ⟨ω, b, -a, hω, by push_cast; linear_combination hab, ?_, hrep⟩
  have aux_sym_8919 := congrArg Complex.re hab
  have h_step_48710 := congrArg Complex.im hab
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.intCast_re,
    Complex.intCast_im] at aux_sym_8919 h_step_48710
  have hb : (b : ℝ) = 2 * ω.re := by
    apply mul_left_cancel₀ aux_sym_6739
    linarith
  have hpos : 0 < ω.im ^ 2 := by positivity
  have : ((b : ℤ) : ℝ) ^ 2 < 4 * ((-a : ℤ) : ℝ) := by
    push_cast
    nlinarith
  exact_mod_cast this

theorem ne_of_weierstrass_ring_hom_lem {F : Type} [Field F] {W : WeierstrassCurve F} {σ : F →+* ℂ}
    {L : PeriodPair} (hL : weierstrassComplexDef_10 (W.map σ) L) (h : ¬ weierstrassRingHomComplexDef_4 W σ) :
    ∃ γ ∈ aux_decl_480 L L, ∀ m : ℤ, γ ≠ m := by
  simp only [weierstrassRingHomComplexDef_4, not_forall, not_exists] at h
  obtain ⟨L', hL', γ, hγ, aux_sym_8036⟩ := h
  have he : L'.lattice = L.lattice :=
    aux_eq_lem_399 (hL'.1.trans hL.1.symm) (hL'.2.trans hL.2.symm)
  refine ⟨γ, iff_of_complex_lem_24.mpr fun ω hω => ?_, aux_sym_8036⟩
  rw [← he] at hω ⊢
  exact hγ ω hω

end AuxNs3019
