module
public import Proofs.AbelianHeights.CorollariesPrimeCoeffLe
public import Proofs.AbelianHeights.CorollariesAbelianHeightsEqPart69
public import Proofs.AbelianHeights.CorollariesAbelianHeightsLtPart7
public import Mathlib.NumberTheory.ModularForms.LevelOne.GradedRing

@[expose] public section

namespace Corollaries

open AbcStatement PowerSeries WeierstrassCurve Filter Topology Complex

def IsAbelianHeightsLtPred22 (p i : ℕ) : ℤ := if i < p then 1 else p

def IsAbelianHeightsLtPred26 (p i : ℕ) : ℤ := if i < p then i else 0

def IsPrimeZmodLtPred (p i : ℕ) : ℤ := if i < p then p else 1

def primeZmodDef_30 {p : ℕ} [Fact p.Prime] (a : Fin 2 → ZMod p) : ℕ :=
  if a 0 = 0 then p else (a 1 / a 0).val

private noncomputable def abelianHeightsDef_146 (τ : UpperHalfPlane) (μ : ℂ) (hμ : μ ≠ 0) : PeriodPair where
  ω₁ := 2 * (Real.pi : ℂ) / μ * τ
  ω₂ := 2 * (Real.pi : ℂ) / μ
  indep := by
    refine LinearIndependent.pair_iff.mpr fun s t hst ↦ ?_
    have hc : 2 * (Real.pi : ℂ) / μ ≠ 0 := by
      have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      exact div_ne_zero (mul_ne_zero two_ne_zero this) hμ
    have h0 : (s : ℂ) * τ + t = 0 := by
      have : 2 * (Real.pi : ℂ) / μ * ((s : ℂ) * τ + t) = 0 := by
        rw [← hst]; simp only [Complex.real_smul]; ring
      exact (mul_eq_zero.mp this).resolve_left hc
    have core_arithmetic_eq_of_has_deriv_lem := congrArg Complex.im h0
    have core_arithmetic_eq_of_has_deriv_lem_2 := congrArg Complex.re h0
    simp at core_arithmetic_eq_of_has_deriv_lem core_arithmetic_eq_of_has_deriv_lem_2
    have hs : s = 0 := by
      rcases core_arithmetic_eq_of_has_deriv_lem with h | h
      · exact h
      · exact absurd h τ.im_pos.ne'
    subst hs
    simp at core_arithmetic_eq_of_has_deriv_lem_2
    exact ⟨rfl, core_arithmetic_eq_of_has_deriv_lem_2⟩

theorem abelian_heights_eq_lem_2078 {τ μ : ℂ} (hτ : 0 < τ.im) (hμ : μ ≠ 0) :
    ∃ L : PeriodPair, L.ω₁ = 2 * Real.pi / μ * τ ∧ L.ω₂ = 2 * Real.pi / μ :=
  ⟨abelianHeightsDef_146 ⟨τ, hτ⟩ μ hμ, rfl, rfl⟩

private lemma discr_eq_lem_44 {W : WeierstrassCurve ℂ} {τ : UpperHalfPlane} {μ : ℂ}
    (hM : IsAbelianHeightsNeZeroPred52 W.c₄ W.c₆ τ μ) : W.Δ = μ ^ 12 * ModularForm.discriminant τ := by
  have h := W.c_relation
  rw [hM.2.1, hM.2.2] at h
  rw [ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq]
  linear_combination h / 1728

private lemma abelian_heights_prop_lem_102 (hML : IsAbelianHeightsNeZeroPred12) {W : WeierstrassCurve ℂ}
    (hb : W.b₂ = 0) {τ τ' : UpperHalfPlane} {μ μ' : ℂ} (hM : IsAbelianHeightsNeZeroPred52 W.c₄ W.c₆ τ μ)
    (hμ' : μ' ≠ 0) (L L' : PeriodPair) (hL₁ : L.ω₁ = 2 * (Real.pi : ℂ) / μ * τ)
    (hL₂ : L.ω₂ = 2 * (Real.pi : ℂ) / μ) (h_step_hyp_46668 : L'.ω₁ = 2 * (Real.pi : ℂ) / μ' * τ')
    (h_step_hyp_17830 : L'.ω₂ = 2 * (Real.pi : ℂ) / μ') {p : ℕ} (P : W.toAffine.Point) (X : ℕ → ℂ)
    (hX : ∀ k ∈ Finset.Ico 1 p, (k • P).xRep 0 = X k)
    (hg : L'.g₂ = L.g₂ + 60 * ∑ k ∈ Finset.Ico 1 p, (X k ^ 2 - L.g₂ / 12))
    (hr : abelianHeightsDef_502 W p P =
      μ ^ 12 * ModularForm.discriminant τ / (μ' ^ 12 * ModularForm.discriminant τ')) :
    abelianHeightsDef_226 W p P = polynomialRingsDef_838 τ' := by
  have hμ := hM.1
  have hg₂ : L.g₂ = W.c₄ / 12 := by
    rw [(hML τ μ L hμ hL₁ hL₂).1, hM.2.1]
  have h_le_hyp_14190 : L'.g₂ = μ' ^ 4 * ModularForm.E₄ τ' / 12 := (hML τ' μ' L' hμ' h_step_hyp_46668 h_step_hyp_17830).1
  have h_ne_zero_hyp_388 : W.b₄ = -W.c₄ / 24 := by
    have : W.c₄ = W.b₂ ^ 2 - 24 * W.b₄ := rfl
    rw [this, hb]; ring
  have hsum : ∑ k ∈ Finset.Ico 1 p, (6 * (k • P).xRep 0 ^ 2 + W.b₂ * (k • P).xRep 0 + W.b₄) =
      6 * ∑ k ∈ Finset.Ico 1 p, (X k ^ 2 - L.g₂ / 12) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [hX k hk, hb, h_ne_zero_hyp_388, hg₂]; ring
  have hc : W.c₄ + 120 * ∑ k ∈ Finset.Ico 1 p,
      (6 * (k • P).xRep 0 ^ 2 + W.b₂ * (k • P).xRep 0 + W.b₄) =
      μ' ^ 4 * ModularForm.E₄ τ' := by
    rw [hsum]
    have h_le_hyp_4054 : 60 * ∑ k ∈ Finset.Ico 1 p, (X k ^ 2 - L.g₂ / 12) =
        μ' ^ 4 * ModularForm.E₄ τ' / 12 - W.c₄ / 12 := by
      rw [← h_le_hyp_14190, hg, hg₂]; ring
    linear_combination 12 * h_le_hyp_4054
  have hd := ModularForm.discriminant_ne_zero τ
  have hd' := ModularForm.discriminant_ne_zero τ'
  have h_le_hyp_5180 := ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq τ'
  have hτ' : UpperHalfPlane.ofComplex (τ' : ℂ) = τ' := UpperHalfPlane.ofComplex_apply τ'
  unfold abelianHeightsDef_226
  rw [hc, hr, discr_eq_lem_44 hM, polynomialRingsDef_838, hτ']
  have hE : ModularForm.E₄ τ' ^ 3 - ModularForm.E₆ τ' ^ 2 ≠ 0 := by
    intro h; apply hd'; rw [h_le_hyp_5180, h]; simp
  rw [h_le_hyp_5180]
  field_simp

private lemma zmod_mem_lem_48 {p : ℕ} {x : ℤ} (h : (x : ZMod p) = 0) : (p : ℤ) ∣ x :=
  (ZMod.intCast_zmod_eq_zero_iff_dvd x p).mp h

private lemma abelian_heights_mem_of_zmod_lem {L : PeriodPair} {p : ℕ} [NeZero p]
    (a : Fin 2 → ZMod p) (k : ℕ) :
    (k : ℂ) * matrixZmodZmodDef_12 L p a - matrixZmodZmodDef_12 L p (k • a) ∈ L.lattice := by
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne p
  obtain ⟨c₀, hc₀⟩ := zmod_mem_lem_48 (p := p)
    (x := (k * (a 0).val : ℤ) - ((k • a) 0).val) (by push_cast; simp)
  obtain ⟨c₁, hc₁⟩ := zmod_mem_lem_48 (p := p)
    (x := (k * (a 1).val : ℤ) - ((k • a) 1).val) (by push_cast; simp)
  refine PeriodPair.mem_lattice.mpr ⟨c₀, c₁, ?_⟩
  have e₀ : ((k : ℂ) * (a 0).val - ((k • a) 0).val) = p * c₀ := by exact_mod_cast hc₀
  have e₁ : ((k : ℂ) * (a 1).val - ((k • a) 1).val) = p * c₁ := by exact_mod_cast hc₁
  simp only [matrixZmodZmodDef_12]
  field_simp
  linear_combination (-L.ω₁) * e₀ - L.ω₂ * e₁

private lemma abelian_heights_prop_of_prime_zmod_lem_18 {L : PeriodPair} {p : ℕ} [NeZero p] {a : Fin 2 → ZMod p}
    (ha : a ≠ 0) : matrixZmodZmodDef_12 L p a ∉ L.lattice := by
  intro h
  obtain ⟨m, n, hmn⟩ := PeriodPair.mem_lattice.mp h
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne p
  simp only [matrixZmodZmodDef_12] at hmn
  have key : (((a 0).val : ℝ) - p * m) • L.ω₁ + (((a 1).val : ℝ) - p * n) • L.ω₂ = 0 := by
    simp only [Complex.real_smul]
    push_cast
    field_simp at hmn
    linear_combination -hmn
  obtain ⟨h₀, h₁⟩ := LinearIndependent.pair_iff.mp L.indep _ _ key
  have core_arithmetic_eq_lem_15176 : ∀ (x : ZMod p) (m : ℤ), (x.val : ℝ) - p * m = 0 → x = 0 := by
    intro x m hx
    have hz : (x.val : ℤ) = p * m := by exact_mod_cast sub_eq_zero.mp hx
    have hdvd : p ∣ x.val := Int.natCast_dvd_natCast.mp ⟨_, hz⟩
    exact (ZMod.val_eq_zero _).mp (Nat.eq_zero_of_dvd_of_lt hdvd (ZMod.val_lt _))
  refine ha (funext fun i ↦ ?_)
  fin_cases i
  · simpa using core_arithmetic_eq_lem_15176 _ _ h₀
  · simpa using core_arithmetic_eq_lem_15176 _ _ h₁

private lemma abelian_heights_mem_of_prime_zmod_lem_4 {L L' : PeriodPair} {p : ℕ} [Fact p.Prime]
    {a : Fin 2 → ZMod p} (h0 : a 0 = 0) (ha : a ≠ 0) (h₁ : L'.ω₁ = L.ω₁) (h₂ : L'.ω₂ = L.ω₂ / p)
    (w : ℂ) : w ∈ L'.lattice ↔ ∃ k : ℤ, w - k * matrixZmodZmodDef_12 L p a ∈ L.lattice := by
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have h1 : a 1 ≠ 0 := by
    intro h1; apply ha; funext i; fin_cases i <;> simp [h0, h1]
  obtain ⟨c, hc⟩ := zmod_mem_lem_48 (p := p)
    (x := (((a 1)⁻¹).val * (a 1).val : ℤ) - 1) (by push_cast; simp [inv_mul_cancel₀ h1])
  have mvpoly_poly_eq_lem_1066 : (((a 1)⁻¹).val : ℂ) * (a 1).val - 1 = p * c := by exact_mod_cast hc
  have hz : matrixZmodZmodDef_12 L p a = (a 1).val * L.ω₂ / p := by
    simp [matrixZmodZmodDef_12, h0]
  rw [hz]
  constructor
  · intro hw
    obtain ⟨A, B, rfl⟩ := PeriodPair.mem_lattice.mp hw
    refine ⟨B * ((a 1)⁻¹).val, PeriodPair.mem_lattice.mpr ⟨A, -B * c, ?_⟩⟩
    rw [h₁, h₂]
    simp only [Int.cast_mul, Int.cast_neg, Int.cast_natCast]
    linear_combination (norm := skip) (B * L.ω₂ / p) * mvpoly_poly_eq_lem_1066
    field_simp
    ring
  · rintro ⟨k, hk⟩
    obtain ⟨C, D, hCD⟩ := PeriodPair.mem_lattice.mp hk
    refine PeriodPair.mem_lattice.mpr ⟨C, k * (a 1).val + D * p, ?_⟩
    rw [h₁, h₂]
    simp only [Int.cast_mul, Int.cast_add, Int.cast_natCast]
    linear_combination (norm := skip) hCD
    field_simp
    ring

private lemma abelian_heights_mem_of_prime_zmod_lem_6 {L L' : PeriodPair} {p : ℕ} [Fact p.Prime]
    {a : Fin 2 → ZMod p} (h0 : a 0 ≠ 0)
    (h₁ : L'.ω₁ = (L.ω₁ + (a 1 / a 0).val * L.ω₂) / p) (h₂ : L'.ω₂ = L.ω₂)
    (w : ℂ) : w ∈ L'.lattice ↔ ∃ k : ℤ, w - k * matrixZmodZmodDef_12 L p a ∈ L.lattice := by
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  obtain ⟨c₁, hc₁⟩ := zmod_mem_lem_48 (p := p)
    (x := (((a 0)⁻¹).val * (a 0).val : ℤ) - 1) (by push_cast; simp [inv_mul_cancel₀ h0])
  obtain ⟨c₂, hc₂⟩ := zmod_mem_lem_48 (p := p)
    (x := ((a 1 / a 0).val * (a 0).val : ℤ) - (a 1).val) (by push_cast; simp [div_mul_cancel₀ _ h0])
  obtain ⟨c₃, hc₃⟩ := zmod_mem_lem_48 (p := p)
    (x := ((a 1 / a 0).val : ℤ) - (a 1).val * ((a 0)⁻¹).val) (by push_cast; simp [div_eq_mul_inv])
  have e₁ : (((a 0)⁻¹).val : ℂ) * (a 0).val - 1 = p * c₁ := by exact_mod_cast hc₁
  have e₂ : (((a 1 / a 0).val : ℂ)) * (a 0).val - (a 1).val = p * c₂ := by exact_mod_cast hc₂
  have e₃ : (((a 1 / a 0).val : ℂ)) - (a 1).val * ((a 0)⁻¹).val = p * c₃ := by exact_mod_cast hc₃
  simp only [matrixZmodZmodDef_12]
  constructor
  · intro hw
    obtain ⟨A, B, rfl⟩ := PeriodPair.mem_lattice.mp hw
    refine ⟨A * ((a 0)⁻¹).val, PeriodPair.mem_lattice.mpr ⟨-A * c₁, A * c₃ + B, ?_⟩⟩
    rw [h₁, h₂]
    simp only [Int.cast_mul, Int.cast_neg, Int.cast_add, Int.cast_natCast]
    linear_combination (norm := skip) (A * L.ω₁ / p) * e₁ - (A * L.ω₂ / p) * e₃
    field_simp
    ring
  · rintro ⟨k, hk⟩
    obtain ⟨C, D, hCD⟩ := PeriodPair.mem_lattice.mp hk
    refine PeriodPair.mem_lattice.mpr
      ⟨k * (a 0).val + C * p, -k * c₂ - C * (a 1 / a 0).val + D, ?_⟩
    rw [h₁, h₂]
    simp only [Int.cast_mul, Int.cast_neg, Int.cast_add, Int.cast_sub, Int.cast_natCast]
    linear_combination (norm := skip) hCD + (k * L.ω₂ / p) * e₂
    field_simp
    ring

theorem abelian_heights_prop_of_prime_zmod_lem_10 (hML : IsAbelianHeightsNeZeroPred12) (h_le_hyp_10214 : IsPrimeProdZmodNeZeroPred)
    (W : WeierstrassCurve ℂ) (p : ℕ) [Fact p.Prime] (h5 : 5 ≤ p)
    (hb : W.b₂ = 0) {τ μ : ℂ} (hτ : 0 < τ.im)
    (hM : IsAbelianHeightsNeZeroPred52 W.c₄ W.c₆ (UpperHalfPlane.ofComplex τ) μ) (L : PeriodPair)
    (hL₁ : L.ω₁ = 2 * Real.pi / μ * τ) (hL₂ : L.ω₂ = 2 * Real.pi / μ) (a : Fin 2 → ZMod p)
    (ha : a ≠ 0) (P : W.toAffine.Point)
    (hx : ∀ k ∈ Finset.Ico 1 p,
      (k • P).xRep 0 = L.weierstrassP (matrixZmodZmodDef_12 L p (k • a)) - W.b₂ / 12) :
    polynomialRingsDef_838 (polynomialRingsDef_410 (IsAbelianHeightsLtPred22 p (primeZmodDef_30 a)) (IsAbelianHeightsLtPred26 p (primeZmodDef_30 a)) 0
      (IsPrimeZmodLtPred p (primeZmodDef_30 a)) τ) = abelianHeightsDef_226 W p P := by
  have hp := (Fact.out : p.Prime)
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have h_cont_hyp_180 : (UpperHalfPlane.ofComplex τ : ℂ) = τ := by
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos hτ]
  have h_step_hyp_52496 : L.ω₁ = 2 * (Real.pi : ℂ) / μ * (UpperHalfPlane.ofComplex τ) := by rw [h_cont_hyp_180]; exact hL₁
  have hμ := hM.1
  have hz : matrixZmodZmodDef_12 L p a ∉ L.lattice := abelian_heights_prop_of_prime_zmod_lem_18 ha
  have hpz : (p : ℂ) * matrixZmodZmodDef_12 L p a ∈ L.lattice := by
    refine PeriodPair.mem_lattice.mpr ⟨(a 0).val, (a 1).val, ?_⟩
    simp only [matrixZmodZmodDef_12, Int.cast_natCast]
    field_simp
  have hX : ∀ k ∈ Finset.Ico 1 p,
      (k • P).xRep 0 = L.weierstrassP (k * matrixZmodZmodDef_12 L p a) := by
    intro k hk
    rw [hx k hk, hb, zero_div, sub_zero]
    have h := L.weierstrassP_add_coe (matrixZmodZmodDef_12 L p (k • a))
      ⟨_, abelian_heights_mem_of_zmod_lem (L := L) a k⟩
    simp only at h
    rw [← h]
    congr 1
    ring
  have hr : abelianHeightsDef_502 W p P = discrZmodZmodDef (UpperHalfPlane.ofComplex τ) a := by
    rw [← h_le_hyp_10214 W p (UpperHalfPlane.ofComplex τ) μ L a
      (fun k ↦ L.weierstrassP (matrixZmodZmodDef_12 L p (k • a)) - W.b₂ / 12) (by omega) hM h_step_hyp_52496 hL₂ ha
      (fun k _ ↦ rfl)]
    unfold abelianHeightsDef_502
    congr 2
    exact Finset.prod_congr rfl fun k hk ↦ by rw [hx k hk]
  by_cases h0 : a 0 = 0
  · have hi : primeZmodDef_30 a = p := by simp [primeZmodDef_30, h0]
    rw [hi]
    simp only [IsAbelianHeightsLtPred22, IsAbelianHeightsLtPred26,   IsPrimeZmodLtPred, lt_irrefl, ite_false]
    have hw : polynomialRingsDef_410 p 0 0 1 τ = p * τ := by simp [polynomialRingsDef_410]
    have h_ne_zero_hyp_1316 : 0 < (polynomialRingsDef_410 p 0 0 1 τ).im := by
      rw [hw]; simpa using mul_pos (by exact_mod_cast hp.pos : (0 : ℝ) < p) hτ
    have hτ' : (UpperHalfPlane.ofComplex (polynomialRingsDef_410 p 0 0 1 τ) : ℂ) = p * τ := by
      rw [UpperHalfPlane.ofComplex_apply_of_im_pos h_ne_zero_hyp_1316]; exact hw
    have hμ' : (p : ℂ) * μ ≠ 0 := mul_ne_zero hp0 hμ
    set τ' := UpperHalfPlane.ofComplex (polynomialRingsDef_410 p 0 0 1 τ)
    set L' := abelianHeightsDef_146 τ' (p * μ)   hμ'
    have h₁ : L'.ω₁ = L.ω₁ := by
      simp only [L', abelianHeightsDef_146, hτ', hL₁]; field_simp
    have h₂ : L'.ω₂ = L.ω₂ / p := by
      simp only [L', abelianHeightsDef_146, hL₂]; field_simp
    have hg := sum_mem_of_prime_lem_22 L L' p hp   _ hz hpz (abelian_heights_mem_of_prime_zmod_lem_4 h0 ha h₁ h₂)
    have mvpoly_poly_supp_mem_lem_114 : IsPrimePrimeLtPred2 p • UpperHalfPlane.ofComplex τ = τ' := by
      apply UpperHalfPlane.ext
      rw [UpperHalfPlane.coe_pos_real_smul, hτ', h_cont_hyp_180]
      simp [IsPrimePrimeLtPred2, Complex.real_smul]
    have key := abelian_heights_prop_lem_102            hML hb (τ' := τ') hM hμ' L L' h_step_hyp_52496 hL₂ rfl rfl P
      (fun k ↦ L.weierstrassP (k * matrixZmodZmodDef_12 L p a)) hX hg (by
        rw [hr]
        simp only [discrZmodZmodDef, h0, ite_true, mvpoly_poly_supp_mem_lem_114]
        have hd := ModularForm.discriminant_ne_zero τ'
        field_simp)
    rw [key, hτ', hw]
  · have hbl : (a 1 / a 0).val < p := ZMod.val_lt _
    have hi : primeZmodDef_30 a = (a 1 / a 0).val := by simp [primeZmodDef_30, h0]
    rw [hi]
    simp only [IsAbelianHeightsLtPred22, IsAbelianHeightsLtPred26, IsPrimeZmodLtPred, hbl, ite_true]
    have hw : polynomialRingsDef_410 1 ((a 1 / a 0).val : ℕ) 0 p τ = (τ + (a 1 / a 0).val) / p := by
      simp [polynomialRingsDef_410]
    have h_ne_zero_hyp_1316 : 0 < (polynomialRingsDef_410 1 ((a 1 / a 0).val : ℕ) 0 p τ).im := by
      rw [hw, Complex.div_natCast_im, Complex.add_im, Complex.natCast_im, add_zero]
      exact div_pos hτ (by exact_mod_cast hp.pos)
    have hτ' : (UpperHalfPlane.ofComplex (polynomialRingsDef_410 1 ((a 1 / a 0).val : ℕ) 0 p τ) : ℂ) =
        (τ + (a 1 / a 0).val) / p := by
      rw [UpperHalfPlane.ofComplex_apply_of_im_pos h_ne_zero_hyp_1316]; exact hw
    set τ' := UpperHalfPlane.ofComplex (polynomialRingsDef_410 1 ((a 1 / a 0).val : ℕ) 0 p τ)
    set L' := abelianHeightsDef_146 τ' μ hμ
    have h₁ : L'.ω₁ = (L.ω₁ + (a 1 / a 0).val * L.ω₂) / p := by
      simp only [L', abelianHeightsDef_146, hτ', hL₁, hL₂]; field_simp
    have h₂ : L'.ω₂ = L.ω₂ := by simp only [L', abelianHeightsDef_146, hL₂]
    have hg := sum_mem_of_prime_lem_22 L L' p hp _ hz hpz (abelian_heights_mem_of_prime_zmod_lem_6 h0 h₁ h₂)
    have mvpoly_poly_supp_mem_lem_114 : IsPrimeZmodPrimeLtPred p • (((a 1 / a 0).val : ℝ) +ᵥ UpperHalfPlane.ofComplex τ) = τ' := by
      apply UpperHalfPlane.ext
      rw [UpperHalfPlane.coe_pos_real_smul, UpperHalfPlane.coe_vadd, hτ', h_cont_hyp_180]
      simp only [IsPrimeZmodPrimeLtPred, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast]
      field_simp
      ring
    have key := abelian_heights_prop_lem_102 hML hb (τ' := τ') hM hμ L L' h_step_hyp_52496 hL₂ rfl rfl P
      (fun k ↦ L.weierstrassP (k * matrixZmodZmodDef_12 L p a)) hX hg (by
        rw [hr]
        simp only [discrZmodZmodDef, h0, ite_false, mvpoly_poly_supp_mem_lem_114]
        have hd := ModularForm.discriminant_ne_zero τ'
        field_simp)
    rw [key, hτ', hw]

end Corollaries
