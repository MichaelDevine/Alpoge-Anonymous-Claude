module
public import Proofs.ArtinGalois.PolynomialRingsNs1850ArtinGaloisLt
public import Proofs.PolynomialRings.PolynomialRingsNs1850PolynomialRingsMvpoly
public import Proofs.AbelianHeights.PolynomialRingsNs1850LogHeightEq
public import Proofs.PolynomialRings.PolynomialRingsNs1850PolynomialRingsEqPart2
public import Proofs.PolynomialRings.PolynomialRingsNs1850MvpolyPolyMatrix
public import Proofs.PolynomialRings.PolynomialRingsNs1850PolynomialRingsEqPart3
public import Proofs.ArtinGalois.GeneratedCotangentPolynomialRingsNs116
import Proofs.CoreArithmetic.PolynomialRingsNs10CoreArithmeticEq

@[expose] public section

noncomputable section
namespace Corollaries.GeneratedCotangent.PolynomialRingsNs1850
open NumberField Height Module MvPolynomial Arithmetic2.V.EffectiveForm

private theorem polynomial_rings_le_lem_804 {G : ℕ → ℕ} (h_step_hyp_55074 : CoreArithmeticNs3170 G) (b : ℕ) : b ≤ G b :=
  ((Nat.le_add_right b 2).trans (Nat.le_self_pow (by omega) _)).trans (h_step_hyp_55074.2 b)

private theorem artin_galois_le_lem_2928 {G : ℕ → ℕ} (h_step_hyp_55074 : CoreArithmeticNs3170 G) (m : ℕ) : G m ≤ EffectiveForm.coreArithmeticDef_2228 G m := by
  have h : m ≤ EffectiveForm.IsCoreArithmeticLePred352 m :=
    (Nat.le_add_right m 2).trans (Nat.le_self_pow (by positivity) _)
  exact h_step_hyp_55074.1 (h.trans ((polynomial_rings_le_lem_804 h_step_hyp_55074 _).trans (polynomial_rings_le_lem_804 h_step_hyp_55074 _)))

private theorem artin_galois_eq_of_mvpoly_poly_lem_164 {ι F : Type} [Field F] {T : Finset ι} (x : ι → F)
    (w : ι → MvPowerSeries T F) (hw0 : ∀ l, MvPowerSeries.constantCoeff (w l) = x l)
    (p : MvPolynomial ι ℤ) :
    MvPowerSeries.constantCoeff (aeval w p) = aeval x p := by
  induction p using MvPolynomial.induction_on with
  | C n => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp, hw0]

private theorem artin_galois_eq_of_mvpoly_poly_lem_288 {ι R K : Type} [CommRing R] [Algebra ℤ R] [CommRing K]
    [Algebra R K] (w : ι → R) (p : MvPolynomial ι ℤ) :
    aeval (fun i => algebraMap R K (w i)) p = algebraMap R K (aeval w p) := by
  induction p using MvPolynomial.induction_on with
  | C n => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

theorem artin_galois_prop_of_mvpoly_poly_lem_148 {G : ℕ → ℕ} (h_step_hyp_55074 : CoreArithmeticNs3170 G) (h_eq_hyp_746 : PolynomialRingsNs10.CoreArithmeticNs134 G) {k : Type}
    [Field k] [NumberField k] {r : ℕ} {h_step_hyp_20042 : Type} {ρ : h_step_hyp_20042 → MvPolynomial (Fin (r + 1)) k}
    (ω : ArtinGaloisHelpersNs4 ρ) {F : Type} [Field F] [NumberField F] [Algebra k F] (z : Fin (r + 1) → F)
    {ι : Type} [Fintype ι] (T : Finset ι) (mvpoly_poly_fld_6 : ι → MvPolynomial ι ℤ) (x : ι → F)
    (hx : IsMvpolyPolyPropPred238 T mvpoly_poly_fld_6 x) (m : ℕ) (hm : ∀ i ∉ T, Bounded2 m (mvpoly_poly_fld_6 i)) (hcard : Fintype.card ι ≤ m)
    (wittSubspaceDef_1026 : Fin (r + 1) → ι) (hxc : ∀ l, x (wittSubspaceDef_1026 l) = z l) (w : ι → MvPowerSeries T F)
    (hw0 : ∀ l, MvPowerSeries.constantCoeff (w l) = x l)
    (h_mem_hyp_3222 : ∀ t : T, w t = algebraMap F (MvPowerSeries T F) (x t) + MvPowerSeries.X t)
    (hw : ∀ i ∉ T, aeval w (mvpoly_poly_fld_6 i) = 0) (Z : PolynomialRingsNs116 k r)
    (e : Z.K →ₐ[k] FractionRing (MvPowerSeries T F))
    (h_step_hyp_41830 : ∀ l, e (Z.ξ l) = algebraMap _ _ (w (wittSubspaceDef_1026 l))) (I₀ : Fin Z.n → Fin ω.g)
    (h_step_hyp_22222 : Fintype.card (Fin Z.n → Fin ω.g) ≤ EffectiveForm.IsCoreArithmeticLePred352 m) (abelianHeightsDef_396 : MvPolynomial ι ℤ)
    (h_discr_eq_hyp_4 : aeval x abelianHeightsDef_396 ≠ 0) (P : (Fin Z.n → Fin ω.g) → MvPolynomial ι ℤ)
    (hP : ∀ I, Bounded2 (EffectiveForm.IsCoreArithmeticLePred352 m) (P I))
    (hPe : ∀ I, e (Z.mvpolyPolyMvpolyDef (fun a i => Z.sum_eq_lem_32 ω a (Z.D i)) I) *
      algebraMap _ (FractionRing (MvPowerSeries T F)) (aeval w abelianHeightsDef_396) ^ Z.n =
        algebraMap _ _ (aeval w (P I)))
    (hI₀ : Z.mvpolyPolyMvpolyDef (fun a i => Z.sum_eq_lem_32 ω a (Z.D i)) I₀ ≠ 0) (hP₀ : aeval x (P I₀) ≠ 0)
    (halg : ∀ l, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range fun I =>
      Z.mvpolyPolyMvpolyDef (fun a i => Z.sum_eq_lem_32 ω a (Z.D i)) I / Z.mvpolyPolyMvpolyDef (fun a i => Z.sum_eq_lem_32 ω a (Z.D i)) I₀))
        (Z.ξ l))
    (artin_galois_exists_of_submodule_matrix_lem : ¬ Exceptional (G (EffectiveForm.coreArithmeticDef_938 G m)) fun t : T => x t) (l : Fin (r + 1)) :
    logHeight₁ (z l) ≤
      (EffectiveForm.coreArithmeticDef_2228 G m + 1) * (logHeight (fun I => aeval x (P I)) + 2 * finrank ℚ F) := by
  classical
  have : CharZero (FractionRing (MvPowerSeries T F)) :=
    charZero_of_injective_algebraMap (R := F) (RingHom.injective _)
  have h_step_hyp_56674 := h_eq_hyp_746.nat_deg_ne_zero_of_coeff_lem
  have h_step_hyp_33998 := h_eq_hyp_746.dependent
  have h_step_hyp_58122 := h_eq_hyp_746.norm
  have h_step_hyp_35400 := h_eq_hyp_746.schemes_curves_prop_of_mvpoly_poly_lem
  set M := Z.mvpolyPolyMvpolyDef (fun a i => Z.sum_eq_lem_32 ω a (Z.D i)) with hM
  set W : ι → FractionRing (MvPowerSeries T F) := fun i => algebraMap _ _ (w i) with h_eq_hyp_5796
  have hWp := fun p : MvPolynomial ι ℤ =>
    artin_galois_eq_of_mvpoly_poly_lem_288 (K := FractionRing (MvPowerSeries T F)) w p
  have hinj := IsFractionRing.injective (MvPowerSeries T F) (FractionRing (MvPowerSeries T F))
  have hD : algebraMap _ (FractionRing (MvPowerSeries T F)) (aeval w abelianHeightsDef_396) ≠ 0 := by
    refine (map_ne_zero_iff _ hinj).2 fun h => h_discr_eq_hyp_4 ?_
    rw [← artin_galois_eq_of_mvpoly_poly_lem_164 x w hw0, h, map_zero]
  have he : Function.Injective e := e.toRingHom.injective
  set a : (Fin Z.n → Fin ω.g) → FractionRing (MvPowerSeries T F) := fun I =>
    algebraMap _ _ (aeval w (P I)) / algebraMap _ _ (aeval w (P I₀)) with h_step_hyp_44200
  have h_step_hyp_12866 : algebraMap _ (FractionRing (MvPowerSeries T F)) (aeval w (P I₀)) ≠ 0 := by
    rw [← hPe I₀]
    exact mul_ne_zero ((map_ne_zero_iff _ he).2 hI₀) (pow_ne_zero _ hD)
  have haM : ∀ I, a I = e (M I / M I₀) := fun I => by
    simp only [h_step_hyp_44200, ← hPe, map_div₀]
    exact mul_div_mul_right _ _ (pow_ne_zero _ hD)
  have ha : ∀ I, QuotOfSize (EffectiveForm.IsCoreArithmeticLePred352 m) W (a I) := fun I =>
    ⟨P I, P I₀, hP I, hP I₀, fun h => h_step_hyp_12866 ((hWp _).symm.trans h),
      ((congrArg (· * a I) (hWp (P I₀))).trans (mul_div_cancel₀ _ h_step_hyp_12866)).trans (hWp (P I)).symm⟩
  let E : ArtinGaloisNs758 :=
    { K := FractionRing (MvPowerSeries T F), τ := T, y := fun t => W t,
      indep := by
        convert polynomial_rings_eq_lem_240 (T := T) (F := F) (fun t => x t) using 1
        all_goals first
          | exact Subsingleton.elim _ _
          | (funext t; simp only [h_eq_hyp_5796, h_mem_hyp_3222]) }
  have h_eq_hyp_5290 : ∀ l, AlgOfSize (G m) E.y (W l) :=
    h_step_hyp_35400 m ι (FractionRing (MvPowerSeries T F)) T mvpoly_poly_fld_6 W hcard hm (by
      convert polynomial_rings_eq_of_mvpoly_poly_lem_290 T mvpoly_poly_fld_6 x hx w hw0 hw using 1
      exact Subsingleton.elim _ _)
  have h_step_hyp_47550 : IsAlgebraic (IntermediateField.adjoin ℚ (Set.range a)) (W (wittSubspaceDef_1026 l)) := by
    let φ := e.toRingHom.toRatAlgHom
    have mvpoly_poly_coeff_eq_lem_106 : (IntermediateField.adjoin ℚ (Set.range fun I => M I / M I₀)).map φ =
        IntermediateField.adjoin ℚ (Set.range a) := by
      rw [IntermediateField.adjoin_map, ← Set.range_comp]
      congr 2
      funext I
      exact (haM I).symm
    have h := (halg l).ringHom_of_comp_eq
      ((IntermediateField.adjoin ℚ (Set.range fun I => M I / M I₀)).equivMap φ) e
      (AlgEquiv.injective _) (RingHom.ext fun _ => rfl)
    rw [mvpoly_poly_coeff_eq_lem_106, h_step_hyp_41830 l] at h
    exact h
  have hτ : Fintype.card E.τ ≤ m :=
    (Fintype.card_le_of_injective (Subtype.val : T → ι) Subtype.val_injective).trans hcard
  obtain ⟨L, A, hL, hA, hlead, hrel⟩ :=
    artin_galois_exists_of_card_lem_6 h_step_hyp_55074 h_step_hyp_56674 h_step_hyp_33998 E W m hτ h_eq_hyp_5290 h_step_hyp_22222 a ha (W (wittSubspaceDef_1026 l)) (h_eq_hyp_5290 (wittSubspaceDef_1026 l)) h_step_hyp_47550
  have hspec := polynomial_rings_eq_of_mvpoly_poly_lem_1028 w x hw0 P (P I₀) hP₀
  have h_step_hyp_27392 : aeval (fun I => aeval x (P I) / aeval x (P I₀)) (A (Fin.last L)) ≠ 0 :=
    polynomial_rings_prop_of_mvpoly_poly_lem_494 h_step_hyp_55074 h_step_hyp_58122 E W Subtype.val rfl a m
      (fun j => AlgOfSize.mono (artin_galois_le_lem_2928 h_step_hyp_55074 m) (h_eq_hyp_5290 j))
      (fun j => artin_galois_prop_lem_60 h_step_hyp_55074 h_step_hyp_56674 E W m h_eq_hyp_5290 a ha j)
      (A (Fin.last L)) (hA _) hlead x _ hspec artin_galois_exists_of_submodule_matrix_lem
  have h_sum_hyp_196 : ∑ j, aeval (fun I => aeval x (P I) / aeval x (P I₀)) (A j) * z l ^ (j : ℕ) = 0 := by
    let R : MvPolynomial (ι ⊕ (Fin Z.n → Fin ω.g)) ℤ :=
      ∑ j, rename Sum.inr (A j) * X (Sum.inl (wittSubspaceDef_1026 l)) ^ (j : ℕ)
    have h2 := hspec R (by
      simp only [R, map_sum, map_mul, map_pow, aeval_rename, aeval_X, Sum.elim_inl,
        Sum.elim_comp_inr]
      exact hrel)
    simp only [R, map_sum, map_mul, map_pow, aeval_rename, aeval_X, Sum.elim_inl,
      Sum.elim_comp_inr] at h2
    rw [← hxc]
    exact h2
  have witt_subspace_prop_of_mvpoly_poly_lem_138 := log_height_finrank_le_of_mvpoly_poly_lem_16 A hA (fun I => aeval x (P I)) I₀ hP₀ (z l) h_step_hyp_27392 h_sum_hyp_196
  have hh := logHeight_nonneg (fun I => aeval x (P I))
  have hd : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  have diff_on_diff_exists_lem_8 : Real.log ((L : ℝ) + 1) ≤ EffectiveForm.coreArithmeticDef_2228 G m := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < L + 1 by positivity)
    have hL' : (L : ℝ) ≤ EffectiveForm.coreArithmeticDef_2228 G m := by exact_mod_cast hL
    linarith
  have h_log_eq_hyp_6 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have hS : (0 : ℝ) ≤ EffectiveForm.coreArithmeticDef_2228 G m := Nat.cast_nonneg _
  have h1 : (finrank ℚ F : ℝ) * Real.log (L + 1) ≤ finrank ℚ F * EffectiveForm.coreArithmeticDef_2228 G m :=
    mul_le_mul_of_nonneg_left diff_on_diff_exists_lem_8 hd
  have h2 : (EffectiveForm.coreArithmeticDef_2228 G m : ℝ) * finrank ℚ F * Real.log 2 ≤ EffectiveForm.coreArithmeticDef_2228 G m * finrank ℚ F :=
    mul_le_of_le_one_right (mul_nonneg hS hd) h_log_eq_hyp_6
  nlinarith

end Corollaries.GeneratedCotangent.PolynomialRingsNs1850
