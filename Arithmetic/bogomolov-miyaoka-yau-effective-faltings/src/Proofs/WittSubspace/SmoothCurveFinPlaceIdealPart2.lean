import Proofs.CoreArithmetic.ArtinGaloisNs490WittSubspaceNs1000
import Proofs.WittSubspace.MilnorWoodArtinGaloisNs2320
import Proofs.WittSubspace.MilnorWoodSmoothForm
import Proofs.WittSubspace.MatrixLinearNs1664WittSubspaceLe
import Proofs.AbelianHeights.SmoothCurveHeightWith
import Proofs.CoreArithmetic.SmoothCurveMvpolyPolyDeg

noncomputable section
namespace Arithmetic2.SmoothCurve
open MilnorWood MilnorWood.Field MilnorWood.ArtinGaloisNs490 Genus Genus.PolynomialRingsNs50 Module NumberField IsDedekindDomain
open scoped LaurentSeries

variable {F : Type} [Field F] [NumberField F]

theorem fin_place_ideal_norm_mem_of_prime_spectrum_lem_2 (S : Finset (FinitePlace F)) : primeSum (S : Set (FinitePlace F)) =
    ∑ l ∈ S.map FinitePlace.equivHeightOneSpectrum.toEmbedding, Real.log (Ideal.absNorm l.asIdeal) := by
  rw [primeSum, finsum_mem_coe_finset, Finset.sum_map]
  rfl

theorem CoreArithmeticNs3310.matrix_linear_iff_lem_998 (T : CoreArithmeticNs3310) (C : SmoothCurve F) (S : Finset (FinitePlace F)) :
    C.IsPolyPrimeSpectrumIdealMemPred (S.map FinitePlace.equivHeightOneSpectrum.toEmbedding) ↔
      ∀ w ∉ S, IsFinrankSurjAbsIffPred C.field C.genus w.1 := by
  refine (FinitePlace.equivHeightOneSpectrum.forall_congr fun w => imp_congr ?_ ?_).symm
  · exact not_congr (Finset.mem_map' FinitePlace.equivHeightOneSpectrum.toEmbedding).symm
  exact (T.core_arithmetic_eq_lem_24006 F C w _ fun a => by simpa using T.abelianHeightsDef_132 F w.maximalIdeal a).symm

theorem CoreArithmeticNs3310.abs_le_of_sum_lem (T : CoreArithmeticNs3310) (back : ArtinGaloisNs386.FinPlaceStruct16) {g : ℕ} (pos : 0 < g) {A : Subalgebra F F⸨X⸩}
    (h : IsPointedCurve g A) : ∃ (C : SmoothCurve F) (x : C.CoreArithmeticNs62) (j : C.field →ₐ[F] F⸨X⸩), C.genus = g ∧
      IsArtinGaloisIffPred116 x j ∧ regularOff j = A ∧ ∀ w : FinitePlace F, GoodReduction g A w.1 → IsFinrankSurjAbsIffPred C.field g w.1 := by
  obtain ⟨K, _, _, j, gen, ⟨t, ht⟩, rfl, red⟩ := back F g A pos h
  obtain ⟨C, ⟨e⟩⟩ := T.matrix_linear_eq_lem_1638 F K (((T.core_arithmetic_eq_lem_18182 F K).1 g).1 gen).1
  obtain ⟨up, h_step_hyp_45744, off⟩ := T.transport F _ K e g
  obtain ⟨x, hx⟩ := (T.core_arithmetic_eq_lem_9964 F C).2.1 (j.comp (e : _ →ₐ[F] K)) ⟨e.symm t, by simpa using ht⟩
  refine ⟨C, x, _, ?_, hx, off j, fun w hw => h_step_hyp_45744 _ (red w hw)⟩
  exact (((T.core_arithmetic_eq_lem_18182 F _).1 _).1 (T.IsCombinatoricsGraphIffPred16 F C).2.2.1).2.symm.trans (((T.core_arithmetic_eq_lem_18182 F _).1 g).1 (up gen)).2

theorem witt_subspace_prop_lem_478 (T : CoreArithmeticNs3310) (back : ArtinGaloisNs386.FinPlaceStruct16) {g r : ℕ} {a b B : ℝ} (pos : 0 < g)
    (h : HeightWith g r a b B) : FinPlaceDiscrFinrankStruct g r a b B := by
  intro F E _ _ _ _ _ hr A S polynomial_rings_mem_of_has_deriv_deriv_lem good m hm
  obtain ⟨C, x, j, rfl, hx, rfl, red⟩ := T.abs_le_of_sum_lem back pos polynomial_rings_mem_of_has_deriv_deriv_lem
  exact fin_place_ideal_norm_mem_of_prime_spectrum_lem_2 S ▸ h F E C x j _ hr rfl hx ((T.matrix_linear_iff_lem_998 C S).2 fun w hw => red w (good w hw)) m hm

theorem witt_subspace_prop_lem_892 (T : CoreArithmeticNs3310) (core_arithmetic_le_lem_5394 : SchemeSetting) {g r : ℕ} {a b B : ℝ} (pos : 0 < g) (h0 : 0 ≤ a)
    (h : FinPlaceDiscrFinrankStruct g r a b B) : HeightWith g r a b (B + a * (r * small g)) := by
  classical
  rintro F E _ _ _ _ _ C x j S hr rfl hx good m hm η θ h₁ h₂ h₃
  obtain ⟨S, rfl⟩ := FinitePlace.equivHeightOneSpectrum.finsetCongr.surjective S
  obtain ⟨polynomial_rings_mem_of_has_deriv_deriv_lem, reduce⟩ := core_arithmetic_le_lem_5394 F _ _ j pos (T.IsCombinatoricsGraphIffPred16 F C).2.2.1 hx.1
  have hpos : 0 < small C.genus := by unfold small; positivity
  have hT : {w : FinitePlace F | w (small C.genus) ≠ 1}.Finite :=
    FinitePlace.hasFiniteMulSupport (K := F) (Nat.cast_ne_zero.mpr hpos.ne')
  refine (h F E hr _ (S ∪ hT.toFinset) polynomial_rings_mem_of_has_deriv_deriv_lem (fun w hw => ?_) m hm η θ h₁ h₂ h₃).trans
    (mul_le_mul_of_nonneg_left ?_ (by positivity))
  · rw [Finset.mem_union, not_or, Set.Finite.mem_toFinset] at hw
    exact reduce w (not_not.mp hw.2) ((T.matrix_linear_iff_lem_998 C S).1 good w hw.1)
  have hu := finsum_mem_union_inter (f := fun w : FinitePlace F => Real.log (Ideal.absNorm w.maximalIdeal.asIdeal))
    S.finite_toSet hT
  have hi : 0 ≤ primeSum (S ∩ {w : FinitePlace F | w (small C.genus) ≠ 1}) :=
    finsum_nonneg fun _ => finsum_nonneg fun _ => Real.log_natCast_nonneg _
  have hb := MatrixLinearNs1664.WittSubspaceNs990.fin_place_finrank_ne_of_abs_lem (small C.genus) hpos hT
  have hl : (finrank ℚ F : ℝ) * Real.log (small C.genus) ≤ r * small C.genus :=
    mul_le_mul (Nat.cast_le.mpr hr) (Real.log_le_self (Nat.cast_nonneg _)) (Real.log_natCast_nonneg _)
      (Nat.cast_nonneg _)
  rw [Equiv.finsetCongr_apply, ← fin_place_ideal_norm_mem_of_prime_spectrum_lem_2, Finset.coe_union, Set.Finite.coe_toFinset]
  unfold primeSum at hi hb ⊢
  nlinarith

theorem core_arithmetic_prop_lem_1570 (T : CoreArithmeticNs3310) (back : ArtinGaloisNs386.FinPlaceStruct16) (h : WittSubspaceNs1000 ∧ ArtinGaloisNs3210) : MatrixLinearNs1664 :=
  ⟨fun n pos a ha b B hB => h.1 n pos a ha b B
      (witt_subspace_prop_lem_478 T back (by have := Nat.gcd_le_left 4 pos; omega) hB),
    fun g r two hr b hb a B hB => h.2 g r two hr b hb a B (witt_subspace_prop_lem_478 T back (by omega) hB)⟩

theorem witt_subspace_eq_lem_566 (T : CoreArithmeticNs3310) (back : ArtinGaloisNs386.FinPlaceStruct16) (good : IsCoreArithmeticIffPred34) (h : MilnorWood.ArtinGaloisNs2320) : ArtinGaloisNs2320 := by
  intro F _ _ g pos
  obtain ⟨A, -, -, polynomial_rings_mem_of_has_deriv_deriv_lem, -⟩ := h F g pos
  obtain ⟨C, x, j, rfl, -, -, red⟩ := T.abs_le_of_sum_lem back pos polynomial_rings_mem_of_has_deriv_deriv_lem
  exact ⟨C, _, rfl, ⟨x⟩, (T.matrix_linear_iff_lem_998 C (good F _ A pos polynomial_rings_mem_of_has_deriv_deriv_lem).toFinset).2 fun w hw => red w (by simpa using hw)⟩

end Arithmetic2.SmoothCurve
