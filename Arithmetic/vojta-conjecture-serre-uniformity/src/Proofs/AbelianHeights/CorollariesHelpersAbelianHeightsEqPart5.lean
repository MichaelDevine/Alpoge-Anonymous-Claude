module
public import Proofs.AbelianHeights.CorollariesTorsionPrimeSpectrumAbs
public import Proofs.AbelianHeights.CorollariesAbelianHeights192Part2
public import Proofs.AbelianHeights.CorollariesMatrixNeZeroPart3
public import Proofs.AbelianHeights.CorollariesHelpersAbelianHeightsEqPart4
import Mathlib.NumberTheory.RamificationInertia.Valuation

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

section Helpers

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]

private lemma abelian_heights_eq_of_prime_spectrum_lem_6 {w : HeightOneSpectrum (𝓞 L)} {v : HeightOneSpectrum (𝓞 F)}
    (hwv : IsPrimeSpectrumIdealPrimeSpectrumEqPred w v) (x : F) :
    valPrimeSpectrumDef_6 w (algebraMap F L x) = primeSpectrumIdealPrimeSpectrumDef (F := F) w * valPrimeSpectrumDef_6 v x := by
  have : w.asIdeal.LiesOver v.asIdeal := ⟨hwv.symm⟩
  have h := HeightOneSpectrum.valuation_liesOver L v w x
  rw [Ideal.ramificationIdx'_eq_ramificationIdx v.asIdeal w.asIdeal v.ne_bot] at h
  unfold valPrimeSpectrumDef_6 primeSpectrumIdealPrimeSpectrumDef
  rw [← h, WithZero.log_pow]
  rw [nsmul_eq_mul]
  ring

omit [NumberField F] [NumberField L] in
private lemma abelian_heights_prop_lem_212 {W : WeierstrassCurve F} (σ : L ≃ₐ[F] L) (Q : (W.baseChange L).toAffine.Point) :
    (WeierstrassCurve.Affine.Point.map (W' := W) (σ : L →ₐ[F] L) Q).xRep 0 = σ (Q.xRep 0) := by
  rcases Q with _ | ⟨x, y, h⟩
  · simp [WeierstrassCurve.Affine.Point.map, WeierstrassCurve.Affine.Point.xRep]
  · simp [WeierstrassCurve.Affine.Point.map_some]

omit [NumberField F] [NumberField L] in
private lemma abelian_heights_eq_of_zmod_lem_46 {W : WeierstrassCurve F} {p : ℕ}
    (e : (Fin 2 → ZMod p) →+ (W.baseChange L).toAffine.Point) {σ : L ≃ₐ[F] L}
    (hσ : AbelianHeightsOrderNs e σ 1) (a : Fin 2 → ZMod p) :
    σ (zmodDef_116 e 0 a) = zmodDef_116 e 0 a := by
  have hx : σ ((e a).xRep 0) = (e a).xRep 0 := by
    rw [← abelian_heights_prop_lem_212 σ, hσ a, Matrix.one_mulVec]
  simp only [zmodDef_116, map_div₀, map_mul, map_add, AlgEquiv.commutes, map_ofNat, hx]

end Helpers

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  [FiniteDimensional F L] [IsGalois F L]

theorem abelian_heights_prop_of_prime_lem_24
    (h_mem_hyp_660 : IsPrimeZmodEqPred4) (h_le_hyp_7008 : IsPrimeZmodExistsPred2) (h_eq_hyp_5290 : IsPrimeZmodNeZeroPred2) (val_fld_4384 : IsPrimeZmodEqPred12)
    (h_step_hyp_20798 : IsPrimeZmodExistsPred22) (h_step_hyp_22306 : IsMvpolyPolySumExistsPred4) (h_step_hyp_9506 : IsMatrixPrimeCardExistsPred) (h_mem_hyp_3164 : IsAbelianHeightsIffPred10)
    (h_mem_hyp_1868 : IsAnalyticOrderEqZeroPred) (matrix_eq_zero_lem_168 : IsAbelianHeightsEqPred250) (h_step_hyp_34676 : IsPrimeZmodExistsPred10) (h_subset_hyp_124 : MvpolyPolyCoeffStruct14)
    (h_step_hyp_9322 : PolyIdealHasSumStruct2) (h_lt_hyp_898 : PolyIdealHasSumStruct) (h_le_hyp_5894 : MvpolyPolyIdealStruct30)
    {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) {p : ℕ} [Fact p.Prime] (hp : 37 ≤ p) {ι : L →+* ℂ} {ζ : L}
    (hζ : IsPrimitiveRoot ζ p) (P : IsMvpolyPolyInfPlaceExistsPred4 F L W p ι ζ) {w : HeightOneSpectrum (𝓞 L)}
    {v : HeightOneSpectrum (𝓞 F)} (hwv : IsPrimeSpectrumIdealPrimeSpectrumEqPred w v) (h_le_hyp_9886 : valPrimeSpectrumDef_6 v (6 * p : F) = 0)
    (core_arithmetic_eq_lem_15176 : 0 < -valPrimeSpectrumDef_6 v (jInv W) ∧ -valPrimeSpectrumDef_6 v (jInv W) < p) :
    ∃ y : L, y ≠ 0 ∧ (∀ σ : L ≃ₐ[F] L, AbelianHeightsOrderNs P.e σ 1 → σ y = y) ∧
      ∃ m : ℤ, ¬ (p : ℤ) ∣ m ∧ (p : ℤ) * valPrimeSpectrumDef_6 w y = primeSpectrumIdealPrimeSpectrumDef (F := F) w * m := by
  have hpp : (p : ℕ).Prime := Fact.out
  have hN : 0 < primeSpectrumIdealPrimeSpectrumDef (F := F) w := w.asIdeal.ramificationIdx_pos (𝓞 F)
  have h_step_hyp_29518 : valPrimeSpectrumDef_6 w (algebraMap F L (jInv W)) = primeSpectrumIdealPrimeSpectrumDef (F := F) w * valPrimeSpectrumDef_6 v (jInv W) :=
    abelian_heights_eq_of_prime_spectrum_lem_6 hwv _
  have h_step_hyp_34672 : valPrimeSpectrumDef_6 w (algebraMap F L (jInv W)) < 0 := by
    rw [h_step_hyp_29518]
    exact mul_neg_of_pos_of_neg (by exact_mod_cast hN) (by omega)
  obtain ⟨a, b, ha, hb, hab⟩ := abelian_heights_prop_of_galois_lem h_mem_hyp_660 h_le_hyp_7008 h_eq_hyp_5290 val_fld_4384 h_step_hyp_20798 h_step_hyp_22306 h_step_hyp_9506 h_mem_hyp_3164
    h_mem_hyp_1868 matrix_eq_zero_lem_168 h_step_hyp_34676 h_subset_hyp_124 h_step_hyp_9322 h_lt_hyp_898 h_le_hyp_5894 hΔ hp hζ P hwv h_le_hyp_9886 core_arithmetic_eq_lem_15176
  refine ⟨zmodDef_116 P.e 0 a - zmodDef_116 P.e 0 b, ?_, ?_,
    (p - 1) * valPrimeSpectrumDef_6 v (jInv W), ?_, ?_⟩
  ·
    intro h0
    rw [h0] at hab
    have h_deriv_hyp_28 : valPrimeSpectrumDef_6 w (0 : L) = 0 := by simp [valPrimeSpectrumDef_6]
    rw [h_deriv_hyp_28, mul_zero] at hab
    have hp1 : (0 : ℤ) < p - 1 := by
      have : (2 : ℤ) ≤ p := by exact_mod_cast hpp.two_le
      omega
    nlinarith
  · intro σ hσ
    rw [map_sub, abelian_heights_eq_of_zmod_lem_46 P.e hσ, abelian_heights_eq_of_zmod_lem_46 P.e hσ]
  ·
    have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hpp
    have h2 : (2 : ℤ) ≤ p := by exact_mod_cast hpp.two_le
    rintro hd
    rcases hpz.dvd_or_dvd hd with ⟨t, ht⟩ | ⟨t, ht⟩
    · have h1 : 0 < t := by nlinarith
      have h3 : t < 1 := by nlinarith
      omega
    · have h1 : t < 0 := by nlinarith
      have h3 : -1 < t := by nlinarith
      omega
  · rw [hab, h_step_hyp_29518]
    ring

end Corollaries
