module
public import Proofs.AbelianHeights.CorollariesPrimeSpectrum64

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module WeierstrassCurve Matrix
open scoped MatrixGroups

private def matrixDetDef_78 {R : Type} [CommRing R] (x y : Fin 2 → R) : R := x 0 * y 1 - x 1 * y 0

private lemma det_eq_of_matrix_lem_6 {R : Type} [CommRing R] (t : R) (G : Matrix (Fin 2) (Fin 2) R)
    (x y : Fin 2 → R) :
    matrixDetDef_78 (![x 0, t * x 1] ᵥ* G) (![y 0, t * y 1] ᵥ* G) = G.det * t * matrixDetDef_78 x y := by
  simp [matrixDetDef_78, Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.det_fin_two]
  ring

private lemma abelian_heights_eq_lem_2268 {R : Type} [CommRing R] (l s c : R) (u b : Fin 2 → R) :
    matrixDetDef_78 (l • u) (s • b + c • u) = l * s * matrixDetDef_78 u b := by
  simp [matrixDetDef_78]
  ring

private lemma abelian_heights_exists_of_prime_lem_4 (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) :
    ∃ n s k, IsPrimeZmodDvdPred p n s k := by
  have h2 : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with h | h
    · omega
    · exact h
  have h_eq_hyp_9622 : p % 3 ≠ 0 := by
    intro h
    rcases hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h) with h' | h' <;> omega
  have h_dvd_hyp_98 : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by omega
  obtain ⟨s, k, hsk⟩ : ∃ s k : ℕ, p % 3 = 2 ∧ s = 1 ∧ k = 2 ∨ p % 3 = 1 ∧ s = 17 ∧ k = 10 := by
    rcases (by omega : p % 3 = 1 ∨ p % 3 = 2) with h | h
    · exact ⟨17, 10, Or.inr ⟨h, rfl, rfl⟩⟩
    · exact ⟨1, 2, Or.inl ⟨h, rfl, rfl⟩⟩
  unfold IsPrimeZmodDvdPred
  rcases h_dvd_hyp_98 with h | h | h | h
  · exact ⟨7, s, k, by simp, by omega, hsk⟩
  · exact ⟨13, s, k, by simp, by omega, hsk⟩
  · exact ⟨19, s, k, by simp, by omega, hsk⟩
  · exact ⟨1, s, k, by simp, by omega, hsk⟩

private lemma combinatorics_graph_prop_of_prime_zmod_lem_4 {F : Type} [Field F] (p : ℕ) [Fact p.Prime]
    (ι : AlgebraicClosure F →+* ℂ) (ζ : AlgebraicClosure F)
    (hζ : ι ζ = ZMod.stdAddChar (1 : ZMod p)) : IsPrimitiveRoot ζ p := by
  refine IsPrimitiveRoot.of_map_of_injective (f := ι) ?_ ι.injective
  rw [hζ]
  have deriv_coeff_nat_deg_le_lem_6 : ∀ l : ℕ, (ZMod.stdAddChar (1 : ZMod p)) ^ l = ZMod.stdAddChar (l : ZMod p) := by
    intro l
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one]
  refine ⟨?_, fun l hl => ?_⟩
  · rw [deriv_coeff_nat_deg_le_lem_6, ZMod.natCast_self, AddChar.map_zero_eq_one]
  · rw [deriv_coeff_nat_deg_le_lem_6, ← AddChar.map_zero_eq_one (ZMod.stdAddChar (N := p))] at hl
    exact (ZMod.natCast_eq_zero_iff l p).1 (ZMod.injective_stdAddChar hl)

private lemma combinatorics_graph_nonempty_lem_2 (F : Type) [Field F] [NumberField F] :
    Nonempty (AlgebraicClosure F →+* ℂ) := by
  have : Algebra.IsAlgebraic ℚ (AlgebraicClosure F) := Algebra.IsAlgebraic.trans ℚ F _
  exact ⟨(IsAlgClosed.lift (R := ℚ) (S := AlgebraicClosure F) (M := ℂ)).toRingHom⟩

private lemma abelian_heights_eq_of_zmod_lem_32 {p : ℕ} [Fact p.Prime] {M : Type} [AddCommGroup M]
    (φ : (Fin 2 → ZMod p) →+ M) (r : ZMod p) (z : Fin 2 → ZMod p) :
    φ (r • z) = r.val • φ z := by
  rw [← map_nsmul]
  congr 1
  rw [← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val]

private lemma zmod_eq_zero_lem_50 {p : ℕ} (z : Fin 2 → ZMod p) : p • z = 0 := by
  funext i
  simp [nsmul_eq_mul]

private lemma abelian_heights_lt_of_prime_spectrum_val_lem_2 {F : Type} [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F)) (x : F)
    (hx : x ≠ 0) (h : w.valuation F x < 1) : 0 < valPrimeSpectrumDef_6 w x := by
  have h0 : w.valuation F x ≠ 0 := by simpa using hx
  have : WithZero.log (w.valuation F x) < WithZero.log (1 : WithZero (Multiplicative ℤ)) :=
    (WithZero.log_lt_log h0 one_ne_zero).2 h
  simp only [WithZero.log_one] at this
  unfold valPrimeSpectrumDef_6
  omega

theorem prime_eq_lem_60 : IsAbelianHeightsEqPred1070 := by
  classical
  intro h_step_hyp_25980 h_step_hyp_19554 hTS h_le_hyp_7008 h_le_hyp_9524 F _ _ W p _ w e hΔ h_le_hyp_12504 hwp he h_step_hyp_59630 S hS
  have hp : p.Prime := Fact.out
  obtain ⟨n, s₀, k, hType⟩ := abelian_heights_exists_of_prime_lem_4 p hp (by omega)
  obtain ⟨κ, hκ⟩ := hTS n hType.1
  obtain ⟨ρ, hρ⟩ := h_le_hyp_7008 p (by omega)
  obtain ⟨ι⟩ := combinatorics_graph_nonempty_lem_2 F
  have hc : ι (algebraMap F _ W.c₄) ^ 3 ≠ ι (algebraMap F _ W.c₆) ^ 2 := by
    intro h
    have hinj := (ι.comp (algebraMap F (AlgebraicClosure F))).injective
    have h1728 : (1728 : F) * W.Δ = 0 := by
      apply hinj
      simp only [RingHom.comp_apply, map_zero]
      rw [W.c_relation, map_sub, map_sub, map_pow, map_pow, map_pow, map_pow, h, sub_self]
    exact hΔ ((mul_eq_zero.1 h1728).resolve_left (by norm_num))
  obtain ⟨τ, μ, -, absDef_164, -⟩ := h_le_hyp_9524 _ _ hc
  obtain ⟨e', f, ζ, matrix_linear_eq_zero_lem_1192, -, hζ, hact⟩ := h_step_hyp_19554 F W p n s₀ k κ ρ ι τ μ hΔ h_le_hyp_12504 hType hκ hρ absDef_164
  have hprim : IsPrimitiveRoot ζ p := combinatorics_graph_prop_of_prime_zmod_lem_4 p ι ζ hζ
  obtain ⟨v, D, u', h_ne_zero_hyp_1314, hu', h_eq_hyp_4880, hD, h_step_hyp_10712⟩ := h_step_hyp_25980 F W p w e' hΔ (by omega) hwp matrix_linear_eq_zero_lem_1192 h_step_hyp_59630
  obtain ⟨σ, h_eq_hyp_4036, t, g, htS, h_zmod_eq_hyp_50⟩ : ∃ σ ∈ D, ∃ (t : ZMod p) (g : SL(2, ZMod p)), t ∉ S ∧
      ∀ a, schemesCurvesDef_452 W σ (e' a) = e' (![a 0, t * a 1] ᵥ* g.1) := by
    by_contra hcon
    push Not at hcon
    have hsub : {y | ∃ σ ∈ D, σ ζ = y} ⊆
        ((S.image fun t : ZMod p => ζ ^ t.val : Finset (AlgebraicClosure F)) :
          Set (AlgebraicClosure F)) := by
      rintro y ⟨σ, hσ, rfl⟩
      obtain ⟨t, g, h1, h2, -⟩ := hact σ
      rw [Finset.coe_image]
      refine ⟨t, ?_, h1.symm⟩
      by_contra htS
      obtain ⟨a, ha⟩ := hcon σ hσ t g htS
      exact ha (h2 a)
    have h1 := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    rw [Set.ncard_coe_finset] at h1
    have h2 : (S.image fun t : ZMod p => ζ ^ t.val).card ≤ S.card := Finset.card_image_le
    have h3 := h_step_hyp_10712 ζ hprim
    have h4 : finrank ℚ F * {y | ∃ σ ∈ D, σ ζ = y}.ncard ≤ finrank ℚ F * S.card :=
      Nat.mul_le_mul_left _ (h1.trans h2)
    omega
  obtain ⟨s, hs, hsa⟩ := hD σ h_eq_hyp_4036
  have abelianHeightsDef_556 : ∀ a, ∃ c : ZMod p, ![a 0, t * a 1] ᵥ* g.1 = s • a + c • u' := by
    intro a
    obtain ⟨c, hc⟩ := hsa a
    exact ⟨c, matrix_linear_eq_zero_lem_1192.1 ((h_zmod_eq_hyp_50 a).symm.trans hc)⟩
  obtain ⟨matrix_linear_eq_lem_2250, hcu⟩ := abelianHeightsDef_556 u'
  have hlu : ![u' 0, t * u' 1] ᵥ* g.1 = (s + matrix_linear_eq_lem_2250) • u' := by rw [hcu, add_smul]
  obtain ⟨b, hb⟩ : ∃ b : Fin 2 → ZMod p, matrixDetDef_78 u' b ≠ 0 := by
    by_cases h1 : u' 1 = 0
    · have h0 : u' 0 ≠ 0 := by
        intro h0
        apply hu'
        funext i
        fin_cases i <;> simp [h0, h1]
      exact ⟨![0, 1], by simpa [matrixDetDef_78] using h0⟩
    · exact ⟨![1, 0], by simpa [matrixDetDef_78] using h1⟩
  obtain ⟨IsCoreArithmeticLtPred24, hcb⟩ := abelianHeightsDef_556 b
  have diff_det_eq_of_matrix_lem_6 := det_eq_of_matrix_lem_6 t g.1 u' b
  rw [hlu, hcb, abelian_heights_eq_lem_2268, Matrix.SpecialLinearGroup.det_coe, one_mul] at diff_det_eq_of_matrix_lem_6
  have hls : (s + matrix_linear_eq_lem_2250) * s = t := mul_right_cancel₀ hb diff_det_eq_of_matrix_lem_6
  have det_eq_lem_132 : s * s = 1 := by rcases hs with rfl | rfl <;> ring
  have hlt : s + matrix_linear_eq_lem_2250 = t * s := by rw [← hls, mul_assoc, det_eq_lem_132, mul_one]
  have h_exists_hyp_262 : ∀ x, p • e' x = 0 := fun x => by rw [← map_nsmul, zmod_eq_zero_lem_50, map_zero]
  obtain ⟨u, hu⟩ := he.2 _ (h_exists_hyp_262 u')
  refine ⟨σ, u, t, s, ?_, htS, hs, ?_, ?_, ?_⟩
  · rintro rfl
    apply hu'
    apply matrix_linear_eq_zero_lem_1192.1
    rw [← hu, map_zero, map_zero]
  · rw [hu, h_zmod_eq_hyp_50, hlu, hlt, abelian_heights_eq_of_zmod_lem_32, abelian_heights_eq_of_zmod_lem_32 e, hu]
  · intro a
    have core_arithmetic_prop_lem_2528 : p • e a = 0 := by rw [← map_nsmul, zmod_eq_zero_lem_50, map_zero]
    obtain ⟨x, hx⟩ := matrix_linear_eq_zero_lem_1192.2 _ core_arithmetic_prop_lem_2528
    obtain ⟨c, hc⟩ := hsa x
    refine ⟨c, ?_⟩
    rw [← hx, hc]
    simp only [map_add, abelian_heights_eq_of_zmod_lem_32, hx, hu]
  · intro x y hx hy
    rw [hu]
    set r := abelianHeightsDef_502 (W.baseChange (AlgebraicClosure F)) p (e' u')
    obtain ⟨hna, -, zmodDef_48, -, -⟩ := h_ne_zero_hyp_1314
    have hN : (1 : ℝ) < (Ideal.absNorm w.asIdeal : ℝ) := by
      have h0 : Ideal.absNorm w.asIdeal ≠ 0 := Ideal.absNorm_eq_zero_iff.not.mpr w.ne_bot
      have h1 : Ideal.absNorm w.asIdeal ≠ 1 :=
        Ideal.absNorm_eq_one_iff.not.mpr w.isPrime.ne_top
      exact_mod_cast (by omega : 1 < Ideal.absNorm w.asIdeal)
    have h_step_hyp_8900 : ∀ z : F, w.valuation F z < 1 → v (algebraMap F _ z) < 1 := by
      intro z hz
      by_cases h_step_hyp_21172 : z = 0
      · simp [h_step_hyp_21172]
      rw [zmodDef_48 z h_step_hyp_21172]
      exact zpow_lt_one_of_neg₀ hN (by linarith [abelian_heights_lt_of_prime_spectrum_val_lem_2 w z h_step_hyp_21172 hz])
    have hpos : 0 < valPrimeSpectrumDef_6 w (p : F) :=
      abelian_heights_lt_of_prime_spectrum_val_lem_2 w _ (Nat.cast_ne_zero.mpr hp.ne_zero) hwp
    have h_step_hyp_26070 : valPrimeSpectrumDef_6 w (jInv W) < 0 := by
      by_contra hj
      push Not at hj
      have : (0 : ℤ) < (p : ℤ) ^ 2 - 1 := by
        have : (20 : ℤ) ≤ p := by exact_mod_cast h_le_hyp_12504
        nlinarith
      nlinarith
    have hj0 : jInv W ≠ 0 := by
      intro h
      rw [h] at h_step_hyp_26070
      simp [valPrimeSpectrumDef_6] at h_step_hyp_26070
    have h_eq_zero_hyp_56 : 1 < v (algebraMap F _ (jInv W)) := by
      rw [zmodDef_48 _ hj0]
      exact one_lt_zpow₀ hN (by linarith)
    have h_step_hyp_868 : 1 < v r := by
      have : v (algebraMap F _ (jInv W)) ≤ v (algebraMap F _ (jInv W)) ^ (p - 1) :=
        le_self_pow₀ h_eq_zero_hyp_56.le (by omega)
      linarith
    intro heq
    have norm_le_lem_480 : r ^ 2 = algebraMap F _ x * r + -algebraMap F _ y := by linear_combination heq
    have hle := hna (algebraMap F _ x * r) (-algebraMap F _ y)
    rw [← norm_le_lem_480, map_pow, map_mul, v.map_neg] at hle
    have hx' := h_step_hyp_8900 x hx
    have hy' := h_step_hyp_8900 y hy
    have h0 : 0 ≤ v (algebraMap F _ x) := v.nonneg _
    rcases le_max_iff.1 hle with h | h
    · nlinarith
    · nlinarith

end Corollaries
