module
public import Proofs.Weierstrass.WeierstrassPolyPowerSeries2
public import Proofs.Weierstrass.WeierstrassComplex4
public import Proofs.Weierstrass.WeierstrassComplexAnalytic2

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 Filter Topology Complex
open scoped Classical

theorem complex_iff_lem_14 (L : PeriodPair) {p : ℕ} (hp : 0 < p) (m n : ℤ) :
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

private lemma iff_of_zmod_lem_4 {p : ℕ} [NeZero p] (x y : ZMod p) :
    (p : ℤ) ∣ ((x.val : ℤ) - y.val) ↔ x = y := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  simp [ZMod.natCast_zmod_val, sub_eq_zero]

private lemma iff_of_zmod_lem_2 {p : ℕ} [NeZero p] (x y : ZMod p) :
    (p : ℤ) ∣ ((x.val : ℤ) + y.val) ↔ x = -y := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  simp [ZMod.natCast_zmod_val, add_eq_zero_iff_eq_neg]

theorem aux_sym_8157 {p : ℕ} [Fact p.Prime] (L : PeriodPair) {a : Fin 2 → ZMod p}
    (ha : a ≠ 0) : aux_sym_8280 L p a ∉ L.lattice := by
  intro h
  have hp := (Fact.out : p.Prime).pos
  have h' : (((a 0).val : ℤ) * L.ω₁ + ((a 1).val : ℤ) * L.ω₂) / p ∈ L.lattice := by
    simpa [aux_sym_8280] using h
  obtain ⟨h0, h1⟩ := (complex_iff_lem_14 L hp _ _).1 h'
  apply ha
  funext i
  fin_cases i
  · simpa using (iff_of_zmod_lem_4 (a 0) 0).1 (by simpa using h0)
  · simpa using (iff_of_zmod_lem_4 (a 1) 0).1 (by simpa using h1)

theorem aux_sym_10944 {p : ℕ} [Fact p.Prime] (L : PeriodPair)
    {a b : Fin 2 → ZMod p} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : L.weierstrassP (aux_sym_8280 L p a) = L.weierstrassP (aux_sym_8280 L p b)) :
    a = b ∨ a = -b := by
  have hp := (Fact.out : p.Prime).pos
  rcases (aux_sym_6140 L).2 _ (aux_sym_8157 L ha) _ (aux_sym_8157 L hb) h
    with h' | h'
  · have e : aux_sym_8280 L p a - aux_sym_8280 L p b =
        ((((a 0).val : ℤ) - (b 0).val : ℤ) * L.ω₁ + (((a 1).val : ℤ) - (b 1).val : ℤ) * L.ω₂) /
          p := by
      simp only [aux_sym_8280]; push_cast; ring
    rw [e, complex_iff_lem_14 L hp] at h'
    left
    funext i
    fin_cases i
    · exact (iff_of_zmod_lem_4 _ _).1 h'.1
    · exact (iff_of_zmod_lem_4 _ _).1 h'.2
  · have e : aux_sym_8280 L p a + aux_sym_8280 L p b =
        ((((a 0).val : ℤ) + (b 0).val : ℤ) * L.ω₁ + (((a 1).val : ℤ) + (b 1).val : ℤ) * L.ω₂) /
          p := by
      simp only [aux_sym_8280]; push_cast; ring
    rw [e, complex_iff_lem_14 L hp] at h'
    right
    funext i
    fin_cases i
    · exact (iff_of_zmod_lem_2 _ _).1 h'.1
    · exact (iff_of_zmod_lem_2 _ _).1 h'.2

private lemma eq_of_complex_lem_300 {τ : ℂ} (hτ : 0 < τ.im) :
    ∃ L : PeriodPair, L.ω₁ = τ ∧ L.ω₂ = 1 := by
  refine ⟨⟨τ, 1, LinearIndependent.pair_iff.2 fun s t hst ↦ ?_⟩, rfl, rfl⟩
  simp only [Complex.real_smul, mul_one] at hst
  have aux_sym_6739 := congrArg Complex.im hst
  have aux_sym_8919 := congrArg Complex.re hst
  simp at aux_sym_6739 aux_sym_8919
  rcases aux_sym_6739 with hs | hs
  · subst hs; simp at aux_sym_8919; exact ⟨rfl, aux_sym_8919⟩
  · linarith

private lemma weierstrass_continuous_of_zmod_lem (h_step_8360 : weierstrassComplexEventuallyDef) {p : ℕ} [Fact p.Prime]
    {τ μ : ℂ → ℂ} (aux_sym_10258 : ℂ → PeriodPair) (hτ : ContinuousAt τ 0) (hμ : ContinuousAt μ 0)
    (aux_sym_6739 : 0 < (τ 0).im) (hμ0 : μ 0 ≠ 0)
    (hL : ∀ᶠ t in 𝓝 (0 : ℂ), (aux_sym_10258 t).ω₁ = 2 * Real.pi / μ t * τ t ∧ (aux_sym_10258 t).ω₂ = 2 * Real.pi / μ t)
    {a : Fin 2 → ZMod p} (ha : a ≠ 0) :
    ContinuousAt (fun t ↦ (aux_sym_10258 t).weierstrassP (aux_sym_8280 (aux_sym_10258 t) p a)) 0 := by
  have hp := (Fact.out : p.Prime).pos
  have hN : ∀ w : ℂ, ∃ N : PeriodPair, 0 < w.im → N.ω₁ = w ∧ N.ω₂ = 1 := by
    intro w
    by_cases hw : 0 < w.im
    · obtain ⟨N, h1, h2⟩ := eq_of_complex_lem_300 hw
      exact ⟨N, fun _ ↦ ⟨h1, h2⟩⟩
    · obtain ⟨N, -, -⟩ := eq_of_complex_lem_300 (τ := Complex.I) (by simp)
      exact ⟨N, fun h ↦ absurd h hw⟩
  choose N hN using hN
  set b₀ : ℤ := ((a 0).val : ℤ)
  set b₁ : ℤ := ((a 1).val : ℤ)
  have aux_sym_6804 : ∀ᶠ w in 𝓝 (τ 0), (N w).ω₁ = w ∧ (N w).ω₂ = 1 :=
    (Complex.continuous_im.continuousAt.eventually (lt_mem_nhds aux_sym_6739)).mono fun w hw ↦ hN w hw
  have hnot : ((b₀ : ℂ) * τ 0 + b₁) / p ∉ (N (τ 0)).lattice := by
    have := aux_sym_8157 (N (τ 0)) ha
    rw [aux_sym_8280, (hN _ aux_sym_6739).1, (hN _ aux_sym_6739).2, mul_one] at this
    simpa [b₀, b₁] using this
  have hc := h_step_8360 b₀ b₁ p (τ 0) N aux_sym_6739 hp aux_sym_6804 hnot
  have hcomp : ContinuousAt (fun t ↦ (N (τ t)).weierstrassP ((b₀ * τ t + b₁) / p)) 0 :=
    ContinuousAt.comp (g := fun w ↦ (N w).weierstrassP ((b₀ * w + b₁) / p)) hc hτ
  have hfac : ContinuousAt (fun t ↦ (μ t / (2 * Real.pi)) ^ 2) 0 :=
    (hμ.div_const _).pow 2
  refine (hfac.mul hcomp).congr ?_
  have h_step_35438 : ∀ᶠ t in 𝓝 (0 : ℂ), 0 < (τ t).im :=
    (Complex.continuous_im.continuousAt.comp hτ).eventually (lt_mem_nhds aux_sym_6739)
  filter_upwards [hL, h_step_35438, hμ.eventually_ne hμ0] with t hl ht hμt
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := by
    have := Real.pi_pos.ne'
    exact mul_ne_zero two_ne_zero (by exact_mod_cast this)
  have h_step_4310 : (2 * Real.pi / μ t : ℂ) ≠ 0 := div_ne_zero hpi hμt
  have hrel : ∀ w, w ∈ (aux_sym_10258 t).lattice ↔ ∃ v ∈ (N (τ t)).lattice, w = 2 * Real.pi / μ t * v := by
    intro w
    simp only [PeriodPair.mem_lattice, hl.1, hl.2, (hN _ ht).1, (hN _ ht).2]
    constructor
    · rintro ⟨m, n, rfl⟩
      exact ⟨m * τ t + n * 1, ⟨m, n, rfl⟩, by ring⟩
    · rintro ⟨v, ⟨m, n, rfl⟩, rfl⟩
      exact ⟨m, n, by ring⟩
  have hd : aux_sym_8280 (aux_sym_10258 t) p a = 2 * Real.pi / μ t * ((b₀ * τ t + b₁) / p) := by
    simp only [aux_sym_8280, hl.1, hl.2, b₀, b₁]
    push_cast
    ring
  show (μ t / (2 * Real.pi)) ^ 2 * _ = _
  rw [hd, weierstrass_eq_of_complex_lem_31 (N (τ t)) (aux_sym_10258 t) _ h_step_4310 hrel]
  congr 1
  field_simp

theorem weierstrass_zmod_ne_zero_of_prime_lem_2 (h_step_8360 : weierstrassComplexEventuallyDef) {p : ℕ} [Fact p.Prime]
    {τ μ g : ℂ → ℂ} (aux_sym_10258 : ℂ → PeriodPair) (hτ : ContinuousAt τ 0) (hμ : ContinuousAt μ 0)
    (aux_sym_6739 : 0 < (τ 0).im) (hμ0 : μ 0 ≠ 0)
    (hL : ∀ᶠ t in 𝓝 (0 : ℂ), (aux_sym_10258 t).ω₁ = 2 * Real.pi / μ t * τ t ∧ (aux_sym_10258 t).ω₂ = 2 * Real.pi / μ t)
    (hg : ContinuousAt g 0) {a₀ : Fin 2 → ZMod p} (ha₀ : a₀ ≠ 0)
    (h0 : g 0 = (aux_sym_10258 0).weierstrassP (aux_sym_8280 (aux_sym_10258 0) p a₀)) :
    ∀ᶠ t in 𝓝 (0 : ℂ), ∀ a : Fin 2 → ZMod p, a ≠ 0 →
      g t = (aux_sym_10258 t).weierstrassP (aux_sym_8280 (aux_sym_10258 t) p a) → a = a₀ ∨ a = -a₀ := by
  have aux_sym_398 : ∀ a : Fin 2 → ZMod p, ∀ᶠ t in 𝓝 (0 : ℂ), a ≠ 0 →
      g t = (aux_sym_10258 t).weierstrassP (aux_sym_8280 (aux_sym_10258 t) p a) → a = a₀ ∨ a = -a₀ := by
    intro a
    by_cases h_step_52168 : a = 0 ∨ a = a₀ ∨ a = -a₀
    · refine Eventually.of_forall fun t ha _ ↦ ?_
      rcases h_step_52168 with h | h | h
      · exact absurd h ha
      · exact Or.inl h
      · exact Or.inr h
    · push_neg at h_step_52168
      obtain ⟨ha, aux_sym_4153, aux_sym_2090⟩ := h_step_52168
      have hc : ContinuousAt (fun t ↦ g t - (aux_sym_10258 t).weierstrassP (aux_sym_8280 (aux_sym_10258 t) p a)) 0 :=
        hg.sub (weierstrass_continuous_of_zmod_lem h_step_8360 aux_sym_10258 hτ hμ aux_sym_6739 hμ0 hL ha)
      have aux_sym_8036 : g 0 - (aux_sym_10258 0).weierstrassP (aux_sym_8280 (aux_sym_10258 0) p a) ≠ 0 := by
        rw [h0, sub_ne_zero]
        intro h
        rcases aux_sym_10944 (aux_sym_10258 0) ha ha₀ h.symm with h' | h'
        · exact aux_sym_4153 h'
        · exact aux_sym_2090 h'
      filter_upwards [hc.eventually_ne aux_sym_8036] with t ht _ hgt
      exact absurd (sub_eq_zero.2 hgt) ht
  filter_upwards [Filter.eventually_all.2 aux_sym_398] with t ht a ha hga
  exact ht a ha hga

end AuxNs3019
