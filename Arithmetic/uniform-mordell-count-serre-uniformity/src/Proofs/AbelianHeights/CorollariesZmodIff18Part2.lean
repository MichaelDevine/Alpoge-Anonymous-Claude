module
public import Proofs.AbelianHeights.CorollariesPrimeCoeffLe
public import Proofs.AbelianHeights.CorollariesAbelianHeights200
public import Proofs.ComplexAnalytic.CorollariesComplexAnalyticEq

@[expose] public section

namespace Corollaries

open AbcStatement Filter Topology Complex
open scoped Classical

theorem zmod_iff_lem_18 (L : PeriodPair) {p : ℕ} (hp : 0 < p) (m n : ℤ) :
    ((m : ℂ) * L.ω₁ + n * L.ω₂) / p ∈ L.lattice ↔ (p : ℤ) ∣ m ∧ (p : ℤ) ∣ n := by
  have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  constructor
  · intro h
    obtain ⟨M, N, hMN⟩ := PeriodPair.mem_lattice.1 h
    have h0 : ((M * p - m : ℤ) : ℝ) • L.ω₁ + ((N * p - n : ℤ) : ℝ) • L.ω₂ = 0 := by
      simp only [Complex.real_smul]
      push_cast
      rw [eq_div_iff hp'] at hMN
      linear_combination hMN
    have := LinearIndependent.pair_iff.1 L.indep _ _ h0
    have h1 : M * p - m = 0 := by exact_mod_cast this.1
    have h2 : N * p - n = 0 := by exact_mod_cast this.2
    exact ⟨⟨M, by linarith⟩, ⟨N, by linarith⟩⟩
  · rintro ⟨⟨m', rfl⟩, ⟨n', rfl⟩⟩
    refine PeriodPair.mem_lattice.2 ⟨m', n', ?_⟩
    push_cast
    field_simp

private lemma abelian_heights_iff_of_zmod_lem_4 {p : ℕ} [NeZero p] (x y : ZMod p) :
    (p : ℤ) ∣ ((x.val : ℤ) - y.val) ↔ x = y := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  simp [ZMod.natCast_zmod_val, sub_eq_zero]

private lemma abelian_heights_iff_of_zmod_lem {p : ℕ} [NeZero p] (x y : ZMod p) :
    (p : ℤ) ∣ ((x.val : ℤ) + y.val) ↔ x = -y := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  simp [ZMod.natCast_zmod_val, add_eq_zero_iff_eq_neg]

theorem abelian_heights_prop_of_prime_zmod_lem_18 {p : ℕ} [Fact p.Prime] (L : PeriodPair) {a : Fin 2 → ZMod p}
    (ha : a ≠ 0) : matrixZmodZmodDef_12 L p a ∉ L.lattice := by
  intro h
  have hp := (Fact.out : p.Prime).pos
  have h' : (((a 0).val : ℤ) * L.ω₁ + ((a 1).val : ℤ) * L.ω₂) / p ∈ L.lattice := by
    simpa [matrixZmodZmodDef_12] using h
  obtain ⟨h0, h1⟩ := (zmod_iff_lem_18 L hp _ _).1 h'
  apply ha
  funext i
  fin_cases i
  · simpa using (abelian_heights_iff_of_zmod_lem_4 (a 0) 0).1 (by simpa using h0)
  · simpa using (abelian_heights_iff_of_zmod_lem_4 (a 1) 0).1 (by simpa using h1)

theorem abelian_heights_eq_of_prime_zmod_lem_30 {p : ℕ} [Fact p.Prime] (L : PeriodPair)
    {a b : Fin 2 → ZMod p} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : L.weierstrassP (matrixZmodZmodDef_12 L p a) = L.weierstrassP (matrixZmodZmodDef_12 L p b)) :
    a = b ∨ a = -b := by
  have hp := (Fact.out : p.Prime).pos
  rcases (deriv_eq_lem_500 L).2 _ (abelian_heights_prop_of_prime_zmod_lem_18 L ha) _ (abelian_heights_prop_of_prime_zmod_lem_18 L hb) h
    with h' | h'
  · have e : matrixZmodZmodDef_12 L p a - matrixZmodZmodDef_12 L p b =
        ((((a 0).val : ℤ) - (b 0).val : ℤ) * L.ω₁ + (((a 1).val : ℤ) - (b 1).val : ℤ) * L.ω₂) /
          p := by
      simp only [matrixZmodZmodDef_12]; push_cast; ring
    rw [e, zmod_iff_lem_18 L hp] at h'
    left
    funext i
    fin_cases i
    · exact (abelian_heights_iff_of_zmod_lem_4 _ _).1 h'.1
    · exact (abelian_heights_iff_of_zmod_lem_4 _ _).1 h'.2
  · have e : matrixZmodZmodDef_12 L p a + matrixZmodZmodDef_12 L p b =
        ((((a 0).val : ℤ) + (b 0).val : ℤ) * L.ω₁ + (((a 1).val : ℤ) + (b 1).val : ℤ) * L.ω₂) /
          p := by
      simp only [matrixZmodZmodDef_12]; push_cast; ring
    rw [e, zmod_iff_lem_18 L hp] at h'
    right
    funext i
    fin_cases i
    · exact (abelian_heights_iff_of_zmod_lem _ _).1 h'.1
    · exact (abelian_heights_iff_of_zmod_lem _ _).1 h'.2

private lemma abelian_heights_eq_lem_930 {τ : ℂ} (hτ : 0 < τ.im) :
    ∃ L : PeriodPair, L.ω₁ = τ ∧ L.ω₂ = 1 := by
  refine ⟨⟨τ, 1, LinearIndependent.pair_iff.2 fun s t hst ↦ ?_⟩, rfl, rfl⟩
  simp only [Complex.real_smul, mul_one] at hst
  have core_arithmetic_eq_of_has_deriv_lem := congrArg Complex.im hst
  have core_arithmetic_eq_of_has_deriv_lem_2 := congrArg Complex.re hst
  simp at core_arithmetic_eq_of_has_deriv_lem core_arithmetic_eq_of_has_deriv_lem_2
  rcases core_arithmetic_eq_of_has_deriv_lem with hs | hs
  · subst hs; simp at core_arithmetic_eq_of_has_deriv_lem_2; exact ⟨rfl, core_arithmetic_eq_of_has_deriv_lem_2⟩
  · linarith

private lemma cont_prop_of_prime_lem (h_step_hyp_9514 : IsContEventuallyPred4) {p : ℕ} [Fact p.Prime]
    {τ μ : ℂ → ℂ} (SchemesCurvesNs922 : ℂ → PeriodPair) (hτ : ContinuousAt τ 0) (hμ : ContinuousAt μ 0)
    (core_arithmetic_eq_of_has_deriv_lem : 0 < (τ 0).im) (hμ0 : μ 0 ≠ 0)
    (hL : ∀ᶠ t in 𝓝 (0 : ℂ), (SchemesCurvesNs922 t).ω₁ = 2 * Real.pi / μ t * τ t ∧ (SchemesCurvesNs922 t).ω₂ = 2 * Real.pi / μ t)
    {a : Fin 2 → ZMod p} (ha : a ≠ 0) :
    ContinuousAt (fun t ↦ (SchemesCurvesNs922 t).weierstrassP (matrixZmodZmodDef_12 (SchemesCurvesNs922 t) p a)) 0 := by
  have hp := (Fact.out : p.Prime).pos
  have hN : ∀ w : ℂ, ∃ N : PeriodPair, 0 < w.im → N.ω₁ = w ∧ N.ω₂ = 1 := by
    intro w
    by_cases hw : 0 < w.im
    · obtain ⟨N, h1, h2⟩ := abelian_heights_eq_lem_930 hw
      exact ⟨N, fun _ ↦ ⟨h1, h2⟩⟩
    · obtain ⟨N, -, -⟩ := abelian_heights_eq_lem_930 (τ := Complex.I) (by simp)
      exact ⟨N, fun h ↦ absurd h hw⟩
  choose N hN using hN
  set b₀ : ℤ := ((a 0).val : ℤ)
  set b₁ : ℤ := ((a 1).val : ℤ)
  have val_fld_4070 : ∀ᶠ w in 𝓝 (τ 0), (N w).ω₁ = w ∧ (N w).ω₂ = 1 :=
    (Complex.continuous_im.continuousAt.eventually (lt_mem_nhds core_arithmetic_eq_of_has_deriv_lem)).mono fun w hw ↦ hN w hw
  have hnot : ((b₀ : ℂ) * τ 0 + b₁) / p ∉ (N (τ 0)).lattice := by
    have := abelian_heights_prop_of_prime_zmod_lem_18 (N (τ 0)) ha
    rw [matrixZmodZmodDef_12, (hN _ core_arithmetic_eq_of_has_deriv_lem).1, (hN _ core_arithmetic_eq_of_has_deriv_lem).2, mul_one] at this
    simpa [b₀, b₁] using this
  have hc := h_step_hyp_9514 b₀ b₁ p (τ 0) N core_arithmetic_eq_of_has_deriv_lem hp val_fld_4070 hnot
  have hcomp : ContinuousAt (fun t ↦ (N (τ t)).weierstrassP ((b₀ * τ t + b₁) / p)) 0 :=
    ContinuousAt.comp (g := fun w ↦ (N w).weierstrassP ((b₀ * w + b₁) / p)) hc hτ
  have hfac : ContinuousAt (fun t ↦ (μ t / (2 * Real.pi)) ^ 2) 0 :=
    (hμ.div_const _).pow 2
  refine (hfac.mul hcomp).congr ?_
  have h_eventually_hyp_144 : ∀ᶠ t in 𝓝 (0 : ℂ), 0 < (τ t).im :=
    (Complex.continuous_im.continuousAt.comp hτ).eventually (lt_mem_nhds core_arithmetic_eq_of_has_deriv_lem)
  filter_upwards [hL, h_eventually_hyp_144, hμ.eventually_ne hμ0] with t hl ht hμt
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := by
    have := Real.pi_pos.ne'
    exact mul_ne_zero two_ne_zero (by exact_mod_cast this)
  have h_ne_zero_hyp_144 : (2 * Real.pi / μ t : ℂ) ≠ 0 := div_ne_zero hpi hμt
  have hrel : ∀ w, w ∈ (SchemesCurvesNs922 t).lattice ↔ ∃ v ∈ (N (τ t)).lattice, w = 2 * Real.pi / μ t * v := by
    intro w
    simp only [PeriodPair.mem_lattice, hl.1, hl.2, (hN _ ht).1, (hN _ ht).2]
    constructor
    · rintro ⟨m, n, rfl⟩
      exact ⟨m * τ t + n * 1, ⟨m, n, rfl⟩, by ring⟩
    · rintro ⟨v, ⟨m, n, rfl⟩, rfl⟩
      exact ⟨m, n, by ring⟩
  have hd : matrixZmodZmodDef_12 (SchemesCurvesNs922 t) p a = 2 * Real.pi / μ t * ((b₀ * τ t + b₁) / p) := by
    simp only [matrixZmodZmodDef_12, hl.1, hl.2, b₀, b₁]
    push_cast
    ring
  show (μ t / (2 * Real.pi)) ^ 2 * _ = _
  rw [hd, abelian_heights_eq_lem_3106 (N (τ t)) (SchemesCurvesNs922 t) _ h_ne_zero_hyp_144 hrel]
  congr 1
  field_simp

theorem abelian_heights_prop_of_cont_prime_lem (h_step_hyp_9514 : IsContEventuallyPred4) {p : ℕ} [Fact p.Prime]
    {τ μ g : ℂ → ℂ} (SchemesCurvesNs922 : ℂ → PeriodPair) (hτ : ContinuousAt τ 0) (hμ : ContinuousAt μ 0)
    (core_arithmetic_eq_of_has_deriv_lem : 0 < (τ 0).im) (hμ0 : μ 0 ≠ 0)
    (hL : ∀ᶠ t in 𝓝 (0 : ℂ), (SchemesCurvesNs922 t).ω₁ = 2 * Real.pi / μ t * τ t ∧ (SchemesCurvesNs922 t).ω₂ = 2 * Real.pi / μ t)
    (hg : ContinuousAt g 0) {a₀ : Fin 2 → ZMod p} (ha₀ : a₀ ≠ 0)
    (h0 : g 0 = (SchemesCurvesNs922 0).weierstrassP (matrixZmodZmodDef_12 (SchemesCurvesNs922 0) p a₀)) :
    ∀ᶠ t in 𝓝 (0 : ℂ), ∀ a : Fin 2 → ZMod p, a ≠ 0 →
      g t = (SchemesCurvesNs922 t).weierstrassP (matrixZmodZmodDef_12 (SchemesCurvesNs922 t) p a) → a = a₀ ∨ a = -a₀ := by
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ a : Fin 2 → ZMod p, ∀ᶠ t in 𝓝 (0 : ℂ), a ≠ 0 →
      g t = (SchemesCurvesNs922 t).weierstrassP (matrixZmodZmodDef_12 (SchemesCurvesNs922 t) p a) → a = a₀ ∨ a = -a₀ := by
    intro a
    by_cases h_step_hyp_58940 : a = 0 ∨ a = a₀ ∨ a = -a₀
    · refine Eventually.of_forall fun t ha _ ↦ ?_
      rcases h_step_hyp_58940 with h | h | h
      · exact absurd h ha
      · exact Or.inl h
      · exact Or.inr h
    · push_neg at h_step_hyp_58940
      obtain ⟨ha, polynomial_rings_lt_lem_106, matrix_linear_eq_lem_2406⟩ := h_step_hyp_58940
      have hc : ContinuousAt (fun t ↦ g t - (SchemesCurvesNs922 t).weierstrassP (matrixZmodZmodDef_12 (SchemesCurvesNs922 t) p a)) 0 :=
        hg.sub (cont_prop_of_prime_lem h_step_hyp_9514 SchemesCurvesNs922 hτ hμ core_arithmetic_eq_of_has_deriv_lem hμ0 hL ha)
      have coeff_ne_zero_of_val_lem : g 0 - (SchemesCurvesNs922 0).weierstrassP (matrixZmodZmodDef_12 (SchemesCurvesNs922 0) p a) ≠ 0 := by
        rw [h0, sub_ne_zero]
        intro h
        rcases abelian_heights_eq_of_prime_zmod_lem_30 (SchemesCurvesNs922 0) ha ha₀ h.symm with h' | h'
        · exact polynomial_rings_lt_lem_106 h'
        · exact matrix_linear_eq_lem_2406 h'
      filter_upwards [hc.eventually_ne coeff_ne_zero_of_val_lem] with t ht _ hgt
      exact absurd (sub_eq_zero.2 hgt) ht
  filter_upwards [Filter.eventually_all.2 matrix_linear_eq_of_mvpoly_poly_lem_12] with t ht a ha hga
  exact ht a ha hga

end Corollaries
