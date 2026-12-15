import Proofs.CombinatoricsGraph.MatrixLinearNs110ProdMem338
import Proofs.CoreArithmetic.MatrixLinearNs110MvpolyPolyEq
import Proofs.CombinatoricsGraph.MatrixLinearNs110MvpolyPolyCoeff
import Proofs.ArtinGalois.MatrixLinearNs110PolynomialRingsIff
import Proofs.WittSubspace.MatrixLinearNs110CoreArithmeticLePart2
import Proofs.WittSubspace.MatrixLinearNs110CoreArithmeticLe
import Proofs.CombinatoricsGraph.MatrixLinearNs110CombinatoricsGraphLe
import Proofs.CoreArithmetic.MatrixLinearNs110CoreArithmeticEq
import Proofs.PolynomialRings.MatrixLinearNs110InjProdExists
import Proofs.CombinatoricsGraph.MatrixLinearNs110InjProdExists
import Proofs.PolynomialRings.MatrixLinearNs110PolynomialRingsEqPart2
import Proofs.PolynomialRings.MatrixLinearNs110CoeffNatDeg
import Proofs.CoreArithmetic.MatrixLinearNs110CoreArithmeticLe
import Proofs.CoreArithmetic.MatrixLinearNs110DerivProdMem
import Proofs.ArtinGalois.MatrixLinearNs110IdealNormIdeal
import Proofs.WittSubspace.MatrixLinearNs110WittSubspaceIff
import Proofs.PolynomialRings.MatrixLinearNs110PolynomialRingsIff
import Proofs.WittSubspace.MatrixLinearNs110SumLeFin
import Proofs.ArtinGalois.MatrixLinearNs110LePrimeSpectrum
import Proofs.CoreArithmetic.CurvesWittSubspaceLe
import Proofs.PolynomialRings.CurvesMvpolyPolyCard
import Proofs.CoreArithmetic.AbelianHeightsCoreArithmeticEqPart58
import Proofs.WittSubspace.PolynomialRingsNs966WittSubspaceNs38

noncomputable section

namespace Arithmetic2.MilnorWood.PolynomialRingsNs966

open NumberField Height Module Polynomial Arithmetic2.V.EffectiveForm
open MatrixLinearNs110

namespace ArtinGaloisNs2344

theorem polynomial_rings_lt_lem_234 {G : ℕ → ℕ} (hG : V.EffectiveForm.CoreArithmeticNs3170 G) (b : ℕ) : b < G b :=
  lt_of_lt_of_le (lt_of_lt_of_le (Nat.lt_add_of_pos_right two_pos)
    (Nat.le_self_pow (by omega) _)) (hG.2 b)

theorem mono_eq_lem {G : ℕ → ℕ} (hG : V.EffectiveForm.CoreArithmeticNs3170 G) (b : ℕ) : Monotone fun n => G^[n] b := by
  refine monotone_nat_of_le_succ fun n => ?_
  rw [Function.iterate_succ_apply']
  exact (polynomial_rings_lt_lem_234 hG _).le

theorem abelian_heights_le_lem_48 {g d : ℕ} (hd : d ≤ g) : 2 * g * d ^ d ≤ (g + 2) ^ (g + 2) := by
  have h1 : d ^ d ≤ (g + 2) ^ g :=
    le_trans (Nat.pow_le_pow_left (by omega) d) (Nat.pow_le_pow_right (by omega) hd)
  have h2 : 2 * g ≤ (g + 2) ^ 2 := by nlinarith
  calc 2 * g * d ^ d ≤ (g + 2) ^ 2 * (g + 2) ^ g := Nat.mul_le_mul h2 h1
    _ = (g + 2) ^ (g + 2) := by ring

theorem abelian_heights_le_lem_6 {G G' : ℕ → ℕ} (hL : V.EffectiveForm.Lift G G') {g d : ℕ} (hd : d ≤ g) {ε : ℝ}
    (prop_fld_734 : ε ≤ 1) :
    (1 + ε) * g * Real.log ((d : ℝ) ^ d) + |((G (G g) : ℕ) : ℝ)| ≤ G' g := by
  have hG := hL.1
  have diff_on_diff_exists_lem_8 : Real.log ((d : ℝ) ^ d) ≤ (d : ℝ) ^ d := Real.log_le_self (by positivity)
  have hn : 2 * g * d ^ d ≤ G (G g) :=
    le_trans (abelian_heights_le_lem_48 hd) (le_trans (hG.2 g) (polynomial_rings_lt_lem_234 hG _).le)
  have hn' : ((2 * g * d ^ d : ℕ) : ℝ) ≤ (G (G g) : ℝ) := by exact_mod_cast hn
  push_cast at hn'
  have h2 : 2 * G (G g) ≤ G (G (G g)) := by
    have := hG.2 (G (G g))
    have h3 : 2 * G (G g) ≤ (G (G g) + 2) ^ (G (G g) + 2) := by
      calc 2 * G (G g) ≤ (G (G g) + 2) ^ 2 := by nlinarith
        _ ≤ (G (G g) + 2) ^ (G (G g) + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have h_step_hyp_53004 : G^[3] g ≤ G^[99] g := mono_eq_lem hG g (by norm_num)
  have h4 : G (G (G g)) ≤ G' g := le_trans h_step_hyp_53004 (hL.2 g)
  have h_eq_hyp_1048 : ((2 * G (G g) : ℕ) : ℝ) ≤ (G' g : ℝ) := by exact_mod_cast le_trans h2 h4
  push_cast at h_eq_hyp_1048
  rw [abs_of_nonneg (by positivity)]
  have e1 : (1 + ε) * g * Real.log ((d : ℝ) ^ d) ≤ 2 * g * (d : ℝ) ^ d := by
    have h_ne_zero_hyp_608 : 0 ≤ Real.log ((d : ℝ) ^ d) := by
      rcases Nat.eq_zero_or_pos d with rfl | core_arithmetic_exists_lem_828
      · simp
      · exact Real.log_nonneg (one_le_pow₀ (by exact_mod_cast core_arithmetic_exists_lem_828))
    have hg0 : (0 : ℝ) ≤ g := by positivity
    calc (1 + ε) * g * Real.log ((d : ℝ) ^ d) ≤ 2 * g * Real.log ((d : ℝ) ^ d) := by
          apply mul_le_mul_of_nonneg_right _ h_ne_zero_hyp_608
          nlinarith
      _ ≤ 2 * g * (d : ℝ) ^ d := mul_le_mul_of_nonneg_left diff_on_diff_exists_lem_8 (by positivity)
  linarith

theorem discr_log_le_of_fin_place_lem {F : Type} [Field F] [NumberField F] (S : Set (FinitePlace F)) :
    0 ≤ primeSum S + Real.log |(NumberField.discr F : ℝ)| := by
  have h1 : 0 ≤ primeSum S :=
    finsum_nonneg fun w => finsum_nonneg fun _ => Real.log_natCast_nonneg _
  have h2 : (1 : ℝ) ≤ |(NumberField.discr F : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero F)
  linarith [Real.log_nonneg h2]

end ArtinGaloisNs2344

theorem ArtinGaloisNs2344 : IsWittSubspaceEqPred440 := by
  intro G G' hL hP g d hd
  have hG := hL.1
  have h_eq_hyp_3384 := artin_galois_eq_lem_5076
  have h_step_hyp_49114 := PolynomialRingsNs438 (AbelianHeights.matrix_linear_eq_lem_8902 AbelianHeights.artin_galois_eq_lem_4306
    AbelianHeights.ideal_ne_lem_4 AbelianHeights.core_arithmetic_eq_lem_2038 AbelianHeights.core_arithmetic_eq_lem_21090) h_eq_hyp_3384
  have h_step_hyp_58940 := witt_subspace_eq_lem_2218 CoreArithmeticNs1772 h_eq_hyp_3384
  have h_step_hyp_28364 := ArtinGaloisNs126
  have schemes_curves_eq_lem_3492 := WittSubspaceNs592
  have hgg : g ≤ G g := (ArtinGaloisNs2344.polynomial_rings_lt_lem_234 hG g).le
  have IsPolyCoeffNatDegLePred6 : g * d ^ d ≤ G g := by
    have := ArtinGaloisNs2344.abelian_heights_le_lem_48 hd
    have := hG.2 g
    nlinarith [Nat.zero_le (g * d ^ d)]
  set ε' : ℝ := 1 / ((G g : ℕ) + 1 : ℝ) with hε'
  have hε'0 : 0 < ε' := by positivity
  have h_step_hyp_8350 : ε' ≤ 1 := by
    rw [hε', div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg (G g) : (0 : ℝ) ≤ _)]
  have h_step_hyp_15482 : ε' ≤ 1 / ((g : ℝ) + 1) := by
    rw [hε']
    apply one_div_le_one_div_of_le (by positivity)
    exact_mod_cast Nat.add_le_add_right hgg 1
  have hB' : ∀ (L : Type) [Field L] [NumberField L], finrank ℚ L ≤ g * d ^ d →
      ∀ y : Fin d → L, Function.Injective y →
        diffHeight y ≤ (1 + ε') * (primeSum (IsFinPlaceAbsExistsPred y) + Real.log |(NumberField.discr L : ℝ)|) +
          ((G (G g) : ℕ) : ℝ) := by
    intro L _ _ hL y hy
    exact hP (G g) d (le_trans hd hgg) L (le_trans hL IsPolyCoeffNatDegLePred6) y hy
  intro F E _ _ _ _ _ hF f α hinj hf
  classical
  have mvpoly_poly_tot_deg_le_lem_206 : (∏ i, (X - C (α i))).Monic := monic_prod_of_monic _ _ fun i _ => monic_X_sub_C _
  have hne' : f ≠ 0 := by
    rintro rfl
    rw [Polynomial.map_zero] at hf
    exact mvpoly_poly_tot_deg_le_lem_206.ne_zero hf.symm
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : f.rootSet E = Set.range α := by
    ext x
    rw [mem_rootSet_of_ne hne', aeval_def, eval₂_eq_eval_map, hf, eval_prod,
      Finset.prod_eq_zero_iff]
    simp [sub_eq_zero, eq_comm]
  set K : IntermediateField F E := IntermediateField.adjoin F (f.rootSet E) with hK
  have hmem : ∀ i, α i ∈ K := fun i => IntermediateField.subset_adjoin F _ (witt_subspace_prop_of_mvpoly_poly_lem_138 ▸ ⟨i, rfl⟩)
  let β : Fin d → K := fun i => ⟨α i, hmem i⟩
  have h_inj_hyp_278 : Function.Injective β := fun i j h => hinj (congrArg Subtype.val h)
  have : NumberField K := NumberField.of_intermediateField K
  have : IsSplittingField F K f := IntermediateField.adjoin_rootSet_isSplittingField
    (by rw [hf]; exact Splits.prod fun i _ => Splits.X_sub_C _)
  have h_step_hyp_34780 : f.map (algebraMap F K) = ∏ i, (X - C (β i)) := by
    apply map_injective (algebraMap K E) (algebraMap K E).injective
    rw [map_map, ← IsScalarTower.algebraMap_eq, hf, Polynomial.map_prod]
    simp [β]
  have : IsGalois F K := IsGalois.of_separable_splitting_field (p := f)
    ((separable_map (algebraMap F K)).1 (by rw [h_step_hyp_34780]; exact separable_prod_X_sub_C_iff.2 h_inj_hyp_278))
  have htop : IntermediateField.adjoin F (Set.range β) = ⊤ := by
    apply IntermediateField.lift_injective
    rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, ← Set.range_comp]
    change IntermediateField.adjoin F (Set.range α) = K
    rw [← witt_subspace_prop_of_mvpoly_poly_lem_138]
  have h_eq_hyp_1326 := MatrixLinearNs110.ArtinGaloisNs1322.artin_galois_prop_of_galois_discr_lem h_eq_hyp_3384 h_step_hyp_49114 h_step_hyp_58940 h_step_hyp_28364 hε'0 hB' hF f β h_inj_hyp_278
    h_step_hyp_34780 htop
  have hh : diffHeight α = finrank K E * diffHeight β := by
    unfold diffHeight
    rw [← schemes_curves_eq_lem_3492 K E (Fin d × Fin d)]
    congr 1
  have : FiniteDimensional K E := Module.Finite.of_restrictScalars_finite ℚ K E
  have hm : (0 : ℝ) < finrank K E := by exact_mod_cast Module.finrank_pos
  rw [hh, ← Module.finrank_mul_finrank F K E, Nat.cast_mul, mul_comm (finrank F K : ℝ),
    mul_div_mul_left _ _ hm.ne']
  have hc := ArtinGaloisNs2344.abelian_heights_le_lem_6 hL hd h_step_hyp_8350
  have hs := ArtinGaloisNs2344.discr_log_le_of_fin_place_lem (F := F) {w : FinitePlace F | ¬ ArtinGaloisNs3078 f w}
  have hx := mul_le_mul_of_nonneg_right h_step_hyp_15482 hs
  nlinarith

end Arithmetic2.MilnorWood.PolynomialRingsNs966
