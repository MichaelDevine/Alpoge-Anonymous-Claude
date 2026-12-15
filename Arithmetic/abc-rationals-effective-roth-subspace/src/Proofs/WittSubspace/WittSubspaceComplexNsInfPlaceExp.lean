import Proofs.PolynomialRings.WittSubspaceComplexNsLogNorm
import Proofs.MatrixLinear.WittSubspaceNs70FieldArtinGaloisFramesPart2
import Proofs.CoreArithmetic.Arithmetic2CardLePred122
import Proofs.PolynomialRings.Arithmetic2PolynomialRings1122Part2
import Proofs.WittSubspace.Arithmetic2ArtinGaloisPart2
import Proofs.MatrixLinear.MatrixLinearNs1650SubmodulePrimeAbs
import Proofs.ConvexMeasure.ConvexMeasureNs1770Abs456
import Proofs.WittSubspace.WittSubspaceNs1048MvpolyPoly646
import Proofs.MatrixLinear.WittSubspaceNs1048ArtinGaloisNe
import Proofs.PolynomialRings.PolynomialRingsNs1436SubmoduleIff
import Proofs.AbelianHeights.AbcStatementNaturalRadicalPart2
import Proofs.PolynomialRings.PlacedTensorLiouvilleCoprimeExistsPred4
import Mathlib.Algebra.AffineMonoid.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
import Mathlib.RingTheory.ClassGroup.Basic
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal

section

noncomputable section

namespace ExplicitBounds.WittSubspaceComplexNs

open NumberField Module
open NumberField.InfinitePlace NumberField.mixedEmbedding

theorem inf_place_exp_le_of_ideal_norm_lem_2 {F : Type} [Field F] [NumberField F]
    (I : Ideal (𝓞 F)) (hI : I ≠ ⊥) (t : InfinitePlace F → ℝ) (ht : ∀ w, 0 < t w)
    (hN : (Ideal.absNorm I : ℝ) ≤ ∏ w, t w ^ w.mult) :
    ∃ u ∈ I, u ≠ 0 ∧ ∀ w : InfinitePlace F, w (u : F) ≤ Real.exp (Arithmetic2.WittSubspaceNs70.discrLogAbsDef_6 F) * t w := by
  set D : ℝ := |(discr F : ℝ)| with h_step_hyp_33764
  set E : ℝ := Real.exp (Arithmetic2.WittSubspaceNs70.discrLogAbsDef_6 F) with h_step_hyp_57566
  have hD : 1 ≤ D := by
    rw [h_step_hyp_33764, ← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have hE : E = Real.exp 1 * D :=
      by rw [h_step_hyp_57566, Arithmetic2.WittSubspaceNs70.discrLogAbsDef_6, Real.exp_add, Real.exp_log (by linarith)]
  have val_fld_4070 : (0 : ℝ) < Ideal.absNorm I := by
    exact_mod_cast Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.1 hI)
  have hd : finrank ℚ F ≠ 0 := finrank_pos.ne'
  have key : (Ideal.absNorm I : ℝ) * (2⁻¹ ^ nrComplexPlaces F * √D) * 2 ^ finrank ℚ F <
      (2 ^ nrRealPlaces F * Real.pi ^ nrComplexPlaces F) * ∏ w, (E * t w) ^ w.mult := by
    have h_le_hyp_15132 : 2⁻¹ ^ nrComplexPlaces F * √D ≤ D ^ finrank ℚ F :=
      calc 2⁻¹ ^ nrComplexPlaces F * √D ≤ 1 * D := by
            gcongr
            · exact pow_le_one₀ (by norm_num) (by norm_num)
            · exact Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
        _ ≤ D ^ finrank ℚ F := by rw [one_mul]; exact le_self_pow₀ hD hd
    calc (Ideal.absNorm I : ℝ) * (2⁻¹ ^ nrComplexPlaces F * √D) * 2 ^ finrank ℚ F
        ≤ Ideal.absNorm I * D ^ finrank ℚ F * 2 ^ finrank ℚ F := by gcongr
      _ < Ideal.absNorm I * D ^ finrank ℚ F * Real.exp 1 ^ finrank ℚ F :=
          mul_lt_mul_of_pos_left (pow_lt_pow_left₀ (by linarith [Real.exp_one_gt_d9])
            (by norm_num) hd) (by positivity)
      _ = Ideal.absNorm I * E ^ finrank ℚ F := by rw [hE, mul_pow]; ring
      _ ≤ (∏ w, t w ^ w.mult) * E ^ finrank ℚ F := by gcongr
      _ = ∏ w, (E * t w) ^ w.mult := by
          simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, sum_mult_eq,
            mul_comm]
      _ ≤ _ := le_mul_of_one_le_left
          (Finset.prod_nonneg fun w _ ↦ pow_nonneg (mul_pos (Real.exp_pos _) (ht w)).le _)
          (one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two)
            (one_le_pow₀ (one_le_two.trans Real.two_le_pi)))
  let J := FractionalIdeal.mk0 F ⟨I, mem_nonZeroDivisors_of_ne_zero hI⟩
  let f : InfinitePlace F → NNReal := fun w ↦ ⟨E * t w, (mul_pos (Real.exp_pos _) (ht w)).le⟩
  obtain ⟨a, ha, ha0, hlt⟩ := exists_ne_zero_mem_ideal_lt F J (f := f) <| by
    rw [convexBodyLT_volume, minkowskiBound, volume_fundamentalDomain_fractionalIdealLatticeBasis,
      volume_fundamentalDomain_latticeBasis, mixedEmbedding.finrank]
    simp only [J, FractionalIdeal.coe_mk0, FractionalIdeal.coeIdeal_absNorm, Rat.cast_natCast,
      ENNReal.ofReal_natCast]
    suffices h : (Ideal.absNorm I : NNReal) * (2⁻¹ ^ nrComplexPlaces F * NNReal.sqrt ‖discr F‖₊) *
        2 ^ finrank ℚ F < convexBodyLTFactor F * ∏ w, f w ^ w.mult by
      simpa [ENNReal.coe_inv_two, ENNReal.inv_pow] using ENNReal.coe_lt_coe.2 h
    have hf (w : InfinitePlace F) : (f w : ℝ) = E * t w := rfl
    rw [← NNReal.coe_lt_coe]
    simpa [hf, D, Int.norm_eq_abs] using key
  simp only [J, FractionalIdeal.coe_mk0] at ha
  obtain ⟨u, hu, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).1 ha
  exact ⟨u, hu, by rintro rfl; simp at ha0, fun w ↦ (hlt w).le⟩

end ExplicitBounds.WittSubspaceComplexNs
