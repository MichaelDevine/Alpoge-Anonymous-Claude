module
public import Proofs.ArtinGalois.GeneratedCotangentSpecialise
public import Proofs.PolynomialRings.GeneratedCotangentSumEq622
public import Proofs.PolynomialRings.EffectiveFormMvpolyPolyCard
public import Proofs.PolynomialRings.EffectiveFormPolynomialRingsMvpoly
public import Proofs.CombinatoricsGraph.GeneratedCotangentCoeffNatDegPart2
public import Proofs.CoreArithmetic.GeneratedCotangentCoreArithmeticLePart2
public import Proofs.PolynomialRings.GeneratedCotangentPolynomialRingsEq
public import Proofs.ArtinGalois.GeneratedCotangentPolynomialRingsEq
public import Proofs.PolynomialRings.GeneratedCotangentOneVariablePolyEqMvpoly
public import Proofs.CoreArithmetic.GeneratedCotangentCoreArithmeticEq
public import Proofs.PolynomialRings.GeneratedCotangentPolynomialRingsEqPart5
public import Proofs.MatrixLinear.GeneratedCotangentMatrixDetNe
public import Proofs.CoreArithmetic.GeneratedCotangentCoreArithmeticLe
public import Proofs.ArtinGalois.GeneratedCotangentArtinGaloisMvpolyPart3
import Proofs.PolynomialRings.IsHomogeneousArtinGaloisEq
import Proofs.CombinatoricsGraph.EffectiveFormNormMvpolyPolySupp
import Proofs.ArtinGalois.GeneratedCotangentArtinGaloisEq
import Proofs.CoreArithmetic.PolynomialRingsNs10CoreArithmeticEq
public import Proofs.AbelianHeights.LogCotangentPolynomialRingsIff
public import Proofs.MatrixLinear.LogCotangentMatrixLinear1216
public import Proofs.ArtinGalois.LogCotangentArtinGaloisEqPart7
public import Proofs.AbelianHeights.LogCotangentAbelianHeightsLePart2
public import Proofs.ArtinGalois.LogCotangentArtinGaloisMvpoly

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open NumberField Height Module MvPolynomial GeneratedCotangent

section Helpers

private theorem polynomial_rings_le_lem_530 (w : ℕ → ℕ) (j m : ℕ) : m ≤ (EffectiveForm.coreArithmeticDef_2284 w)^[j] m :=
  Function.id_le_iterate_of_id_le (fun m => le_max_left m _) j m

end Helpers

theorem artin_galois_eq_lem_3190 : LogCotangent.IsArtinGaloisEqPred536 := by
  classical
  intro G G' matrix_eq_zero_lem_168 h_eq_hyp_746 h_lt_hyp_2162 h_step_hyp_39358 g k _ _ θ r h_step_hyp_20042 _ ρ hhom ω mvpoly_poly_submodule_exists_lem_6 hω hD F _ _ _ z h_step_hyp_61674 hint hns
  have h_step_hyp_3686 := hD.mvpolyPolyDef_616
  have h_step_hyp_55074 : Arithmetic2.V.EffectiveForm.CoreArithmeticNs3170 G := matrix_eq_zero_lem_168.1
  have hL : Arithmetic2.V.EffectiveForm.PolynomialRingsNs10.CoreArithmeticNs134 G := h_eq_hyp_746 G fun _ => le_rfl
  have h_step_hyp_58122 := hL.norm
  have h_step_hyp_34730 := hL.schemes_curves_prop_of_mvpoly_poly_lem
  have hdisc : (1 : ℝ) ≤ 1 + Real.log |(discr F : ℝ)| := by linarith [discr_abs_le_lem_22 F]
  obtain ⟨o, h_step_hyp_7720, ho⟩ := hint
  set c : F := (z o)⁻¹ with hc
  have hc0 : c ≠ 0 := inv_ne_zero ho
  set z' : Fin (r + 1) → F := c • z with hz'
  have h_step_hyp_1782 : z' o = 1 := by simp [hz', hc, ho]
  have h_step_hyp_52662 : logHeight z = logHeight z' := (logHeight_smul_eq_logHeight z hc0).symm
  have hbc : ω.IsPrimeSpectrumIdealNormIdealExistsPred14 z = ω.IsPrimeSpectrumIdealNormIdealExistsPred14 z' := (ω.artin_galois_eq_lem_3098 z hc0).symm
  have h_step_hyp_37726 : ∀ i, aeval z' (ρ i) = 0 := by
    intro i
    obtain ⟨e, he⟩ := hhom i
    have h := he.artin_galois_eq_of_mvpoly_poly_lem c z
    rw [h_step_hyp_61674 i, mul_zero] at h
    rw [← h]
    congr 1
  have h_le_hyp_13498 : ¬ ω.WittSubspaceNs904 fun l => algebraMap F (AlgebraicClosure F) (z' l) := by
    intro hs
    apply hns
    have hc' : algebraMap F (AlgebraicClosure F) c ≠ 0 := (map_ne_zero _).mpr hc0
    rw [← ω.polynomial_rings_iff_of_mvpoly_poly_lem_76 _ hc']
    convert hs using 1
    funext l
    simp [hz']
  obtain ⟨ρ₀, P, h_step_hyp_20242, hB₀, h_step_hyp_46268, h_step_hyp_39516, hP⟩ := mvpoly_poly_exists_lem_162 h_step_hyp_3686 F z' o h_step_hyp_1782
  set x : Option (Fin (r + 1)) → F := fun i => i.elim (algebraMap k F θ) z'
  set T₀ : Finset (Option (Fin (r + 1))) :=
    (Finset.univ.erase o).map ⟨some, Option.some_injective _⟩ with hT₀
  have h_step_hyp_47254 : none ∉ T₀ := by simp [hT₀]
  have h_step_hyp_19784 : some o ∉ T₀ := by simp [hT₀]
  have h_card_le_hyp_210 : T₀.card ≤ r := by simp [hT₀, Finset.card_erase_of_mem]
  obtain ⟨j, T, mvpoly_poly_fld_6, hj, h_step_hyp_8348, hxs, hbs, h_le_hyp_10892, hex⟩ :=
    EffectiveForm.polynomial_rings_eq_of_mvpoly_poly_lem_264 h_step_hyp_20242 (fun i _ => hB₀ i) (EffectiveForm.coreArithmeticDef_1224 G)
  set m := (EffectiveForm.coreArithmeticDef_2284 (EffectiveForm.coreArithmeticDef_1224 G))^[j] (EffectiveForm.polynomialRingsDef_1238 g)
  have h_step_hyp_53530 : r + 1 ≤ g := h_step_hyp_3686.artin_galois_le_lem_3206
  have abs_eq_lem_1044 : EffectiveForm.polynomialRingsDef_1238 g ≤ m := polynomial_rings_le_lem_530 _ _ _
  have hg2 : g + 2 ≤ m := le_trans (by unfold EffectiveForm.polynomialRingsDef_1238; nlinarith) abs_eq_lem_1044
  have hgm : g ≤ m := by omega
  have hcard : Fintype.card (Option (Fin (r + 1))) ≤ m := by simp; omega
  obtain ⟨hN1, hN2⟩ := core_arithmetic_le_lem_3046 matrix_eq_zero_lem_168 g (finrank ℚ F) j (by omega)
  have h_ideal_mem_hyp_60 : ∀ i, i ∉ T₀ → i ∉ T := fun i hi h => hi (h_step_hyp_8348 h)
  have h_not_hyp_54 : ¬ Arithmetic2.V.EffectiveForm.Exceptional (G (EffectiveForm.coreArithmeticDef_938 G m)) fun t : T => x t :=
    fun h => hex (h.mono (by unfold EffectiveForm.coreArithmeticDef_1224; omega))
  have h_exists_hyp_24 :
      ¬ Arithmetic2.V.EffectiveForm.Exceptional (G (max (EffectiveForm.IsCoreArithmeticLePred352 m) (G (EffectiveForm.IsCoreArithmeticLePred352 m)))) fun t : T => x t :=
    fun h => hex (h.mono (by unfold EffectiveForm.coreArithmeticDef_1224; omega))
  rw [h_step_hyp_52662, hbc]
  have h_le_hyp_350 : 0 ≤ (G' g : ℝ) * ω.IsPrimeSpectrumIdealNormIdealExistsPred14 z' :=
    mul_nonneg (Nat.cast_nonneg _) (ω.abelian_heights_le_of_mvpoly_poly_lem_22 z')
  rcases T.eq_empty_or_nonempty with hT | hT
  ·
    subst hT
    have hiso := EffectiveForm.log_height_finrank_le_of_mvpoly_poly_lem_20 h_step_hyp_34730 hxs
      (fun i => hbs i (Finset.notMem_empty i)) hcard
    have hsub : logHeight z' ≤ logHeight x := logHeight_comp_le some x
    have log_height_abs_le_lem : Fintype.card (Option (Fin (r + 1))) * G m * finrank ℚ F ≤
        Arithmetic2.V.EffectiveForm.wittSubspaceDef_390 G' g (finrank ℚ F) := by
      refine le_trans ?_ hN2
      simp only [Fintype.card_option, Fintype.card_fin]
      gcongr
      omega
    calc logHeight z' ≤ logHeight x := hsub
      _ ≤ (Fintype.card (Option (Fin (r + 1))) * G m : ℕ) * (finrank ℚ F : ℝ) := hiso
      _ ≤ (Arithmetic2.V.EffectiveForm.wittSubspaceDef_390 G' g (finrank ℚ F) : ℝ) := by exact_mod_cast log_height_abs_le_lem
      _ ≤ _ := le_mul_of_one_le_right (Nat.cast_nonneg _) hdisc
      _ ≤ _ := le_add_of_nonneg_left h_le_hyp_350
  obtain ⟨w, hw0, h_mem_hyp_3222, hw⟩ := polynomial_rings_eq_zero_of_mvpoly_poly_lem_142 T mvpoly_poly_fld_6 x hxs
  have h_step_hyp_10294 : w none = algebraMap F (MvPowerSeries T F) (x none) := by
    have h := core_arithmetic_eq_of_poly_deriv_lem (P.map (algebraMap ℤ F)) (w none) ?_ ?_
    · rwa [hw0] at h
    · have h0 := hw none (h_ideal_mem_hyp_60 none h_step_hyp_47254)
      rw [h_le_hyp_10892 none h_step_hyp_47254, h_step_hyp_39516, ← Polynomial.aeval_algHom_apply, aeval_X] at h0
      rw [Polynomial.aeval_map_algebraMap]
      exact h0
    · have key : (P.map (algebraMap ℤ F)).derivative.eval (algebraMap k F θ) =
          algebraMap k F ((P.map (Int.castRingHom k)).derivative.eval θ) := by
        rw [Polynomial.derivative_map, Polynomial.derivative_map, Polynomial.eval_map,
          Polynomial.eval_map, Polynomial.hom_eval₂]
        congr 1
        exact RingHom.ext_int _ _
      rw [hw0]
      exact key ▸ (map_ne_zero _).mpr hP
  have hwo : w (some o) = 1 := by
    have h0 := hw (some o) (h_ideal_mem_hyp_60 _ h_step_hyp_19784)
    rw [h_le_hyp_10892 _ h_step_hyp_19784, h_step_hyp_46268, map_sub, aeval_X, map_one, sub_eq_zero] at h0
    exact h0
  obtain ⟨hspec, h_eq_hyp_3024, hind⟩ := polynomial_rings_eq_of_mvpoly_poly_lem_328 T mvpoly_poly_fld_6 x w hw0 h_mem_hyp_3222 hw
  have h_step_hyp_17696 : algebraMap _ (FractionRing (MvPowerSeries T F)) (w none) =
      algebraMap k (FractionRing (MvPowerSeries T F)) θ := by
    rw [h_step_hyp_10294]
    change algebraMap _ _ (algebraMap F _ (algebraMap k F θ)) = _
    rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
  have : CharZero (FractionRing (MvPowerSeries T F)) :=
    charZero_of_injective_algebraMap (algebraMap F (FractionRing (MvPowerSeries T F))).injective
  have hnew : ∀ h : MvPolynomial (Option (Fin (r + 1))) ℤ,
      Arithmetic2.V.EffectiveForm.Bounded2 (EffectiveForm.IsCoreArithmeticLePred352 m) h →
      aeval (fun i => algebraMap _ (FractionRing (MvPowerSeries T F)) (w i)) h ≠ 0 →
      aeval x h ≠ 0 := by
    intro h hh coeff_ne_zero_of_val_lem
    refine EffectiveForm.polynomial_rings_prop_of_mvpoly_poly_lem_446 h_step_hyp_58122 h_step_hyp_34730 h_lt_hyp_2162 hxs
      (fun i hi => (hbs i hi).mono (EffectiveForm.core_arithmetic_le_lem_474 m)) (hcard.trans (EffectiveForm.core_arithmetic_le_lem_474 m)) _
      hspec ?_ ?_ h_exists_hyp_24 h hh ?_
    · convert h_eq_hyp_3024 <;> exact Subsingleton.elim _ _
    · convert hind; exact Subsingleton.elim _ _
    · convert coeff_ne_zero_of_val_lem <;> exact Subsingleton.elim _ _
  have hgen : ∀ i, algebraMap _ (FractionRing (MvPowerSeries T F)) (w i) ∈
      IntermediateField.adjoin k
        (Set.range fun l => algebraMap _ (FractionRing (MvPowerSeries T F)) (w (some l))) := by
    rintro (_ | l)
    · rw [h_step_hyp_17696]
      exact IntermediateField.algebraMap_mem _ _
    · exact IntermediateField.subset_adjoin _ _ ⟨l, rfl⟩
  obtain ⟨Z, e, ν, h_mem_hyp_336, h_step_hyp_41830, h_mvpoly_poly_eq_hyp_4⟩ :=
    artin_galois_prop_of_mvpoly_poly_lem_352 (k := k) T mvpoly_poly_fld_6 x hxs w hw0 h_mem_hyp_3222 hw some o hwo hgen
  have h_step_hyp_4080 : ∀ i, aeval Z.ξ (ρ i) = 0 := by
    intro i
    obtain ⟨q, hq, h_norm_lt_hyp_88⟩ := hD.2.2.2.2.2.2.1 i
    have hx0 : aeval x q = 0 := by
      rw [polynomial_rings_eq_of_mvpoly_poly_lem_426 θ q x rfl, h_norm_lt_hyp_88]
      exact h_step_hyp_37726 i
    have h_prod_ne_zero_hyp_6 : aeval (fun i => algebraMap _ (FractionRing (MvPowerSeries T F)) (w i)) q = 0 := by
      by_contra coeff_ne_zero_of_val_lem
      exact hnew q (hq.mono (hgm.trans (EffectiveForm.core_arithmetic_le_lem_474 m))) coeff_ne_zero_of_val_lem hx0
    apply (map_eq_zero_iff e (RingHom.injective e.toRingHom)).mp
    calc e (aeval Z.ξ (ρ i))
        = aeval (fun l => algebraMap _ (FractionRing (MvPowerSeries T F)) (w (some l)))
            (specialise θ q) := by
          rw [comp_aeval_apply, h_norm_lt_hyp_88]
          exact congrArg (fun y => aeval y (ρ i)) (funext h_step_hyp_41830)
      _ = 0 := by
          refine (polynomial_rings_eq_of_mvpoly_poly_lem_426 θ q
            (fun i => algebraMap _ (FractionRing (MvPowerSeries T F)) (w i)) h_step_hyp_17696).symm.trans ?_
          convert h_prod_ne_zero_hyp_6 <;> exact Subsingleton.elim _ _
  have IsConvexMeasureExistsPred82 : ω.IsAbelianHeightsEqZeroPred8 Z.o Z.ξ := ⟨by rw [h_mem_hyp_336]; exact h_step_hyp_7720, Z.one, h_step_hyp_4080⟩
  have h_mem_hyp_2074 := ω.submodule_eq_lem_70 mvpoly_poly_submodule_exists_lem_6 Z IsConvexMeasureExistsPred82
  obtain ⟨I₀, hI₀⟩ := matrix_det_ne_zero_of_lin_indep_lem_8 _ h_mem_hyp_2074
  by_cases halg : ∀ l, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range fun I =>
      Z.mvpolyPolyMvpolyDef (fun a i => Z.sum_eq_lem_32 ω.mvpolyPolyDef_616 a (Z.D i)) I / Z.mvpolyPolyMvpolyDef (fun a i => Z.sum_eq_lem_32 ω.mvpolyPolyDef_616 a (Z.D i)) I₀))
      (Z.ξ l)
  · have h1 := LogCotangent.artin_galois_prop_of_mvpoly_poly_lem_224 h_step_hyp_55074 hL h_step_hyp_39358 ω hD z' o h_step_hyp_1782 h_step_hyp_7720 T mvpoly_poly_fld_6 x hxs m
      hbs hcard hgm some none (fun _ => rfl) rfl Option.eq_none_or_eq_some w hw0 h_mem_hyp_3222 hw h_step_hyp_10294 Z e ν
      h_mem_hyp_336 h_step_hyp_41830 h_mvpoly_poly_eq_hyp_4 h_step_hyp_4080 I₀ hI₀ hnew halg h_not_hyp_54
    have h_step_hyp_49996 : (polynomialRingsDef_450 G m : ℝ) ≤ G' g := by exact_mod_cast abelian_heights_le_lem_192 matrix_eq_zero_lem_168 g j (by omega)
    refine h1.trans (add_le_add (mul_le_mul_of_nonneg_right h_step_hyp_49996 (ω.abelian_heights_le_of_mvpoly_poly_lem_22 z'))
      (mul_le_mul_of_nonneg_right ?_ (by linarith)))
    exact_mod_cast hN1
  · exact absurd (PolynomialRingsNs1216.artin_galois_prop_of_mvpoly_poly_lem_318 sum_eq_lem_622 ω hω h_step_hyp_3686 z' o h_step_hyp_1782 h_step_hyp_7720 T mvpoly_poly_fld_6 x
      hxs m hbs hcard hgm some none (fun _ => rfl) rfl Option.eq_none_or_eq_some w hw0 h_mem_hyp_3222 hw h_step_hyp_10294
      Z e ν h_mem_hyp_336 h_step_hyp_41830 h_mvpoly_poly_eq_hyp_4 h_step_hyp_4080 I₀ hI₀ hnew halg) h_le_hyp_13498

end Corollaries.LogCotangent
