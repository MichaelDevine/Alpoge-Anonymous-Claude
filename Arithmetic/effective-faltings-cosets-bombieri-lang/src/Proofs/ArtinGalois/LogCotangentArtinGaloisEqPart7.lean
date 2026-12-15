module
public import Proofs.PolynomialRings.LogCotangentMvpolyPoly616
public import Proofs.AbelianHeights.LogCotangentAbelianHeightsLePart2
public import Proofs.WittSubspace.PolynomialRingsNs1850FinPlaceEqPart2
public import Proofs.CoreArithmetic.PolynomialRingsNs1850CoreArithmeticLePart2
public import Proofs.ArtinGalois.GeneratedCotangentSpecialise
public import Proofs.ArtinGalois.GeneratedCotangentPolynomialRingsNs116
public import Proofs.CoreArithmetic.GeneratedCotangentCoreArithmeticLePart2
public import Proofs.PolynomialRings.PolynomialRingsNs1850MvpolyPolyMatrixPart2
public import Proofs.PolynomialRings.PolynomialRingsNs1850PolynomialRings826
public import Proofs.MatrixLinear.PolynomialRingsNs1850MatrixLinearEq
public import Proofs.ArtinGalois.PolynomialRingsNs1850PolynomialRingsLe
public import Proofs.WittSubspace.PolynomialRingsNs1850Card66
public import Proofs.PolynomialRings.PolynomialRingsNs1850PolynomialRingsEq
public import Proofs.CoreArithmetic.PolynomialRingsNs1850CoreArithmeticLe
public import Proofs.CombinatoricsGraph.PolynomialRingsNs496CombinatoricsGraphProd
import Proofs.ArtinGalois.GeneratedCotangentArtinGaloisEq

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open NumberField Height Module MvPolynomial GeneratedCotangent

private theorem artin_galois_eq_of_mvpoly_poly_lem_100 {R S σ τ : Type} [CommSemiring R]
    [CommSemiring S] [Algebra R S] (u : σ → MvPowerSeries τ S) (p : MvPolynomial σ R) :
    MvPowerSeries.constantCoeff (aeval u p) =
      aeval (fun l => MvPowerSeries.constantCoeff (u l)) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [MvPowerSeries.algebraMap_apply]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

theorem artin_galois_prop_of_mvpoly_poly_lem_224 {G : ℕ → ℕ} (h_step_hyp_55074 : Arithmetic2.V.EffectiveForm.CoreArithmeticNs3170 G)
    (h_eq_hyp_746 : Arithmetic2.V.EffectiveForm.PolynomialRingsNs10.CoreArithmeticNs134 G) (h_step_hyp_39358 : Arithmetic2.V.EffectiveForm.IsMvpolyPolyInfPlaceNeZeroPred4 G (Arithmetic2.V.EffectiveForm.wittSubspaceDef_390 G))
    {g : ℕ} {k : Type} [Field k] [NumberField k] {θ : k} {r : ℕ} {h_step_hyp_20042 : Type} [Fintype h_step_hyp_20042]
    {ρ : h_step_hyp_20042 → MvPolynomial (Fin (r + 1)) k}
    (ω : PolynomialRingsNs1216 ρ) (hD : LogCotangent.PolynomialRingsNs1504 g θ ρ ω)
    {F : Type} [Field F] [NumberField F] [Algebra k F] (z : Fin (r + 1) → F) (o : Fin (r + 1))
    (h_coeff_ne_hyp : z o = 1) (ho : ω.Λ o = ∅) {ι : Type} [Fintype ι] (T : Finset ι)
    (mvpoly_poly_fld_6 : ι → MvPolynomial ι ℤ) (x : ι → F) (hx : Arithmetic2.V.EffectiveForm.IsMvpolyPolyPropPred238 T mvpoly_poly_fld_6 x) (m : ℕ)
    (hm : ∀ i ∉ T, Arithmetic2.V.EffectiveForm.Bounded2 m (mvpoly_poly_fld_6 i)) (hcard : Fintype.card ι ≤ m) (hgm : g ≤ m)
    (wittSubspaceDef_1026 : Fin (r + 1) → ι) (h_step_hyp_11416 : ι) (hxc : ∀ l, x (wittSubspaceDef_1026 l) = z l) (h_step_hyp_17298 : x h_step_hyp_11416 = algebraMap k F θ)
    (hcov : ∀ i, i = h_step_hyp_11416 ∨ ∃ l, i = wittSubspaceDef_1026 l)
    (w : ι → MvPowerSeries T F) (hw0 : ∀ l, MvPowerSeries.constantCoeff (w l) = x l)
    (h_mem_hyp_3222 : ∀ t : T, w t = algebraMap F (MvPowerSeries T F) (x t) + MvPowerSeries.X t)
    (hw : ∀ i ∉ T, aeval w (mvpoly_poly_fld_6 i) = 0) (h_step_hyp_10294 : w h_step_hyp_11416 = algebraMap F (MvPowerSeries T F) (x h_step_hyp_11416))
    (Z : PolynomialRingsNs116 k r) (e : Z.K →ₐ[k] FractionRing (MvPowerSeries T F)) (ν : Fin Z.n ≃ T)
    (h_mem_hyp_336 : Z.o = o) (h_step_hyp_41830 : ∀ l, e (Z.ξ l) = algebraMap _ _ (w (wittSubspaceDef_1026 l)))
    (h_mvpoly_poly_eq_hyp_4 : ∀ (s : Fin Z.n) (y : Z.K) (Y : MvPowerSeries T F), e y = algebraMap _ _ Y →
      e (Z.D s y) = algebraMap _ _ (MvPowerSeries.pderiv (ν s) Y))
    (h_step_hyp_4080 : ∀ i, aeval Z.ξ (ρ i) = 0) (I₀ : Fin Z.n → Fin ω.g)
    (hI₀ : Z.mvpolyPolyMvpolyDef (fun a i => Z.sum_eq_lem_32 ω.mvpolyPolyDef_616 a (Z.D i)) I₀ ≠ 0)
    (hnew : ∀ h : MvPolynomial ι ℤ, Arithmetic2.V.EffectiveForm.Bounded2 (EffectiveForm.IsCoreArithmeticLePred352 m) h →
      aeval (fun i => algebraMap _ (FractionRing (MvPowerSeries T F)) (w i)) h ≠ 0 →
        aeval x h ≠ 0)
    (halg : (∀ l, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range fun I =>
      Z.mvpolyPolyMvpolyDef (fun a i => Z.sum_eq_lem_32 ω.mvpolyPolyDef_616 a (Z.D i)) I /
        Z.mvpolyPolyMvpolyDef (fun a i => Z.sum_eq_lem_32 ω.mvpolyPolyDef_616 a (Z.D i)) I₀)) (Z.ξ l)))
    (artin_galois_exists_of_submodule_matrix_lem : ¬ Arithmetic2.V.EffectiveForm.Exceptional (G (EffectiveForm.coreArithmeticDef_938 G m)) fun t : T => x t) :
    logHeight z ≤ polynomialRingsDef_450 G m * ω.IsPrimeSpectrumIdealNormIdealExistsPred14 z +
      EffectiveForm.coreArithmeticDef_1032 G (Arithmetic2.V.EffectiveForm.wittSubspaceDef_390 G) m (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) := by
  classical
  have hz : ∀ i, aeval z (ρ i) = 0 := fun i => by
    have witt_subspace_eq_zero_lem_174 : aeval (fun l => w (wittSubspaceDef_1026 l)) (ρ i) = 0 := by
      apply IsFractionRing.injective (MvPowerSeries T F) (FractionRing (MvPowerSeries T F))
      rw [← GeneratedCotangent.PolynomialRingsNs1850.polynomial_rings_eq_of_mvpoly_poly_lem_308 Z e (fun l => w (wittSubspaceDef_1026 l)) h_step_hyp_41830,
        h_step_hyp_4080, map_zero, map_zero]
    have h := congrArg MvPowerSeries.constantCoeff witt_subspace_eq_zero_lem_174
    rw [artin_galois_eq_of_mvpoly_poly_lem_100, map_zero] at h
    simpa only [hw0, hxc] using h
  have hr : r + 1 ≤ m := hD.mvpolyPolyDef_616.artin_galois_le_lem_3206.trans hgm
  have h_le_hyp_10964 : ω.g ≤ m := hD.mvpolyPolyDef_616.artin_galois_exists_lem_86.trans hgm
  have hm1 : 1 ≤ m := by omega
  have hn : Z.n ≤ m := by
    have h_card_eq_hyp_44 := Fintype.card_congr ν
    simp only [Fintype.card_fin, Fintype.card_coe] at h_card_eq_hyp_44
    have := Finset.card_le_univ T
    omega
  obtain ⟨abelianHeightsDef_396, N, -, hN, h_le_hyp_1530, hDN⟩ :=
    GeneratedCotangent.PolynomialRingsNs1850.mvpoly_poly_exists_lem_266 T mvpoly_poly_fld_6 x hx m hm hcard w h_mem_hyp_3222 hw
  obtain ⟨P, hP, hPe, hPx⟩ := GeneratedCotangent.PolynomialRingsNs1850.matrix_linear_prop_of_mvpoly_poly_lem_46 ω.mvpolyPolyDef_616 hD.mvpolyPolyDef_616 z o T x m hcard hgm wittSubspaceDef_1026 h_step_hyp_11416
    hxc h_step_hyp_17298 w hw0 h_step_hyp_10294 Z e ν h_mem_hyp_336 h_step_hyp_41830 h_mvpoly_poly_eq_hyp_4 abelianHeightsDef_396 N hN hDN
  set Φ := GeneratedCotangent.PolynomialRingsNs1850.mvpolyPolyDef_1394 ω.mvpolyPolyDef_616 z o (GeneratedCotangent.PolynomialRingsNs1850.polynomialRingsDef_826 w) wittSubspaceDef_1026 ν with hΦ
  have h_ne_zero_hyp_88 : aeval w abelianHeightsDef_396 ≠ 0 := fun h => h_le_hyp_1530 (by
    rw [← GeneratedCotangent.PolynomialRingsNs1850.polynomial_rings_eq_of_mvpoly_poly_lem_352 x w hw0, h, map_zero])
  have h_eq_hyp_998 : algebraMap _ (FractionRing (MvPowerSeries T F)) (aeval w (P I₀)) ≠ 0 := by
    rw [← hPe I₀]
    refine mul_ne_zero ((map_ne_zero_iff e (RingHom.injective e.toRingHom)).2 hI₀)
      (pow_ne_zero _ ?_)
    exact (map_ne_zero_iff _ (IsFractionRing.injective (MvPowerSeries T F) _)).2 h_ne_zero_hyp_88
  have hP₀ : aeval x (P I₀) ≠ 0 :=
    hnew (P I₀) (hP I₀) (by rwa [← MvPolynomial.aeval_algebraMap_apply] at h_eq_hyp_998)
  have h_step_hyp_60184 : Φ I₀ ≠ 0 := fun h => hP₀ (by rw [hPx I₀, h, mul_zero])
  have hfP : logHeight (fun I => aeval x (P I)) = logHeight Φ := by
    have : (fun I => aeval x (P I)) = aeval x abelianHeightsDef_396 ^ Z.n • Φ := by
      funext I
      rw [hPx I, Pi.smul_apply, smul_eq_mul]
    rw [this, logHeight_smul_eq_logHeight _ (pow_ne_zero _ h_le_hyp_1530)]
  have h_step_hyp_22222 : Fintype.card (Fin Z.n → Fin ω.g) ≤ EffectiveForm.IsCoreArithmeticLePred352 m := by
    simpa [Fintype.card_fun] using GeneratedCotangent.PolynomialRingsNs1850.core_arithmetic_le_lem_4822 h_le_hyp_10964 hn
  have h_step_hyp_46074 := fun l => GeneratedCotangent.PolynomialRingsNs1850.artin_galois_prop_of_mvpoly_poly_lem_148 h_step_hyp_55074 h_eq_hyp_746 ω.mvpolyPolyDef_616 z T mvpoly_poly_fld_6 x hx m hm
    hcard wittSubspaceDef_1026 hxc w hw0 h_mem_hyp_3222 hw Z e h_step_hyp_41830 I₀ h_step_hyp_22222 abelianHeightsDef_396 h_le_hyp_1530 P hP hPe hI₀ hP₀ halg artin_galois_exists_of_submodule_matrix_lem l
  obtain ⟨μ, hμ0, h_step_hyp_38966, h_step_hyp_47262⟩ := hD.mvpolyPolyDef_616.poly_nat_deg_ne_zero_of_mvpoly_lem
  have hθ : logHeight₁ (algebraMap k F θ) ≤ 2 * ((m : ℝ) + 1) * finrank ℚ F := by
    have h_log_height_hyp_14 : logHeight₁ (algebraMap k F θ) ≤ 2 * (g + 1) * finrank ℚ F := by
      refine GeneratedCotangent.PolynomialRingsNs1850.log_height_finrank_le_of_mvpoly_poly_lem_6 μ hμ0 h_step_hyp_38966 _ ?_
      have := MvPolynomial.aeval_algebraMap_apply F (fun _ : Unit => θ) μ
      simp only [Function.comp_def] at this
      rw [this, h_step_hyp_47262, map_zero]
    have h_le_hyp_4164 : (g : ℝ) + 1 ≤ (m : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hgm 1
    have hd : (0 : ℝ) ≤ finrank ℚ F := by positivity
    nlinarith
  have hframe := Corollaries.LogCotangent.PolynomialRingsNs1850.witt_subspace_prop_of_mvpoly_poly_lem_136 h_step_hyp_39358 ω hD z o h_coeff_ne_hyp ho hz T mvpoly_poly_fld_6 x hx m hm hcard
    hgm wittSubspaceDef_1026 h_step_hyp_11416 hxc h_step_hyp_17298 hcov (GeneratedCotangent.PolynomialRingsNs1850.polynomialRingsDef_826 w)
    (GeneratedCotangent.PolynomialRingsNs1850.polynomial_rings_eq_lem_7024 x w h_mem_hyp_3222)
    (fun s i hi => GeneratedCotangent.PolynomialRingsNs1850.deriv_sum_eq_zero_of_mvpoly_poly_lem_8 mvpoly_poly_fld_6 x w hw0 hw s i hi)
    (GeneratedCotangent.PolynomialRingsNs1850.polynomial_rings_prop_of_mvpoly_poly_lem_414 z o h_coeff_ne_hyp x wittSubspaceDef_1026 hxc w hw0 Z e h_step_hyp_41830 h_step_hyp_4080) ν I₀ h_step_hyp_60184 artin_galois_exists_of_submodule_matrix_lem
  have hdisc : (1 : ℝ) ≤ 1 + Real.log |(discr F : ℝ)| := by linarith [discr_abs_le_lem_22 F]
  have hsum :
      ∑ l, logHeight₁ (z l) ≤ m * (EffectiveForm.coreArithmeticDef_2228 G m + 1) * (logHeight Φ + 2 * finrank ℚ F) := by
    calc ∑ l, logHeight₁ (z l)
        ≤ ∑ _l : Fin (r + 1), ((EffectiveForm.coreArithmeticDef_2228 G m + 1) * (logHeight Φ + 2 * finrank ℚ F) : ℝ) :=
          Finset.sum_le_sum fun l _ => by rw [← hfP]; exact h_step_hyp_46074 l
      _ = (r + 1) * ((EffectiveForm.coreArithmeticDef_2228 G m + 1) * (logHeight Φ + 2 * finrank ℚ F)) := by simp
      _ ≤ _ := by
          rw [← mul_assoc]
          have hr' : ((r + 1 : ℕ) : ℝ) ≤ m := by exact_mod_cast hr
          have : (0 : ℝ) ≤ (EffectiveForm.coreArithmeticDef_2228 G m + 1) * (logHeight Φ + 2 * finrank ℚ F) := by
            positivity
          push_cast at hr'
          nlinarith
  simpa only [EffectiveForm.coreArithmeticDef_1032, polynomialRingsDef_450] using Corollaries.LogCotangent.PolynomialRingsNs1850.core_arithmetic_le_lem_2340
    (R := EffectiveForm.coreArithmeticDef_2228 G m) (C := Arithmetic2.V.EffectiveForm.wittSubspaceDef_390 G (EffectiveForm.coreArithmeticDef_938 G m) (finrank ℚ F)) (d := finrank ℚ F)
    hm1 hdisc (logHeight_nonneg _) (ω.abelian_heights_le_of_mvpoly_poly_lem_22 z)
    (Arithmetic2.V.PolynomialRingsNs496.log_height_sum_le_lem_16 z) hsum hθ
    (by simpa only [EffectiveForm.coreArithmeticDef_938, Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat,
      Nat.cast_one] using hframe)

end Corollaries.LogCotangent
