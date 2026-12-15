import Proofs.ArtinGalois.MilnorWoodInjStruct
import Proofs.WittSubspace.MilnorWoodFinPlaceIdeal
import Proofs.CoreArithmetic.MilnorWoodCoreArithmeticNs2570
import Proofs.WittSubspace.SmoothCurveFinPlaceIdealPart2
import Proofs.AbelianHeights.SmoothCurvePolyPrimeSpectrum
import Proofs.CoreArithmetic.SmoothCurveCoreArithmeticStruct160

noncomputable section
namespace Arithmetic2.SmoothCurve
open MilnorWood MilnorWood.Field MilnorWood.ArtinGaloisNs490 Module NumberField IsDedekindDomain Polynomial
open scoped LaurentSeries

variable {F : Type} [Field F] [NumberField F] (T : CoreArithmeticNs3310) (U : CoreArithmeticStruct306) {g n r : ℕ} {ε a b B : ℝ}

abbrev IsDisjointAbsPrimeEventuallyPred (S : Finset (FinitePlace F)) : Finset (HeightOneSpectrum (𝓞 F)) :=
  S.map FinitePlace.equivHeightOneSpectrum.toEmbedding

theorem padic_norm_padic_val_log_exists_lem (S : Finset (HeightOneSpectrum (𝓞 F))) : ∃ S', IsDisjointAbsPrimeEventuallyPred S' = S :=
  FinitePlace.equivHeightOneSpectrum.finsetCongr.surjective S

theorem combinatorics_graph_eq_lem_4364 (S : Finset (FinitePlace F)) : bound (IsDisjointAbsPrimeEventuallyPred S) (1 + ε) (1 + ε) B =
    (1 + ε) * (primeSum (S : Set (FinitePlace F)) + Real.log |(NumberField.discr F : ℝ)|) + B := by
  rw [bound, ← fin_place_ideal_norm_mem_of_prime_spectrum_lem_2, mul_add (1 + ε)]

include T

theorem val_iff_of_fin_place_lem_6 {p : ValuationSubring F → Prop} {q : FinitePlace F → Prop} (S : Finset (FinitePlace F))
    (h : ∀ (w : FinitePlace F) O, (∀ c, c ∈ O ↔ w c ≤ 1) → (p O ↔ q w)) :
    (∀ l ∉ IsDisjointAbsPrimeEventuallyPred S, p (l.valuation F).valuationSubring) ↔ ∀ w ∉ S, q w := by
  refine (FinitePlace.equivHeightOneSpectrum.forall_congr fun w => imp_congr ?_ ?_).symm
  · exact not_congr (Finset.mem_map' FinitePlace.equivHeightOneSpectrum.toEmbedding).symm
  exact (h w _ fun c => by simpa using T.abelianHeightsDef_132 F w.maximalIdeal c).symm

include U

theorem schemes_curves_prop_of_fin_place_lem {C : SmoothCurve F} {x : C.CoreArithmeticNs62} {j : C.field →ₐ[F] F⸨X⸩} (hx : IsArtinGaloisIffPred116 x j) (pos : 0 < C.genus)
    {S : Finset (FinitePlace F)} (good : C.IsPolyPrimeSpectrumIdealMemPred (IsDisjointAbsPrimeEventuallyPred S)) :
    IsPointedCurve C.genus (regularOff j) ∧ ∀ w ∉ S, GoodReduction C.genus (regularOff j) w.1 :=
  ⟨(U.core_arithmetic_eq_lem_8334 F ⟨C, x, ∅, by simp, by simp⟩ j hx).1,
    (val_iff_of_fin_place_lem_6 T S fun w O hO => (U.schemesCurvesDef_848 F C x w O hO).2 j pos hx).1 good⟩

theorem schemes_curves_eq_lem_1318 (pos : 0 < g) (h : PointHeightAt g r ε B) : FinrankStruct28 g r ε B := by
  rintro F _ _ C x j S hr rfl hx good
  obtain ⟨S, rfl⟩ := padic_norm_padic_val_log_exists_lem S
  exact combinatorics_graph_eq_lem_4364 S ▸ h F hr _ S (schemes_curves_prop_of_fin_place_lem T U hx pos good).1 (schemes_curves_prop_of_fin_place_lem T U hx pos good).2

theorem schemes_curves_eq_lem_834 (pos : 0 < g) (h : FinPlaceDiscrFinrankStruct g r a b B) : HeightWith g r a b B := by
  rintro F E _ _ _ _ _ C x j S hr rfl hx good m hm
  obtain ⟨S, rfl⟩ := padic_norm_padic_val_log_exists_lem S
  exact fin_place_ideal_norm_mem_of_prime_spectrum_lem_2 S ▸ h F E hr _ S (schemes_curves_prop_of_fin_place_lem T U hx pos good).1 (schemes_curves_prop_of_fin_place_lem T U hx pos good).2 m hm

omit U in
theorem lin_indep_matrix_det_exists_lem {C : SmoothCurve F} {x : C.CoreArithmeticNs62} {j : C.field →ₐ[F] F⸨X⸩} (hx : IsArtinGaloisIffPred116 x j) (c : regularOff j) :
    ∃ f, j f = c.1 := by
  obtain ⟨V, -, hV⟩ := (T.core_arithmetic_eq_lem_9964 F C).2.2 x
  obtain ⟨f, -, hf⟩ := (hV j hx).le c.2
  exact ⟨f, hf⟩

theorem mvpolyPolyIdealDef_2 {P : Pair F} {j : P.C.field →ₐ[F] F⸨X⸩} (hx : IsArtinGaloisIffPred116 P.x j) {I : Ideal (regularOff j)}
    (hI : P.IsIdealIffPred j I) : I ≠ ⊥ ∧ I.IsRadical ∧ finrank F (regularOff j ⧸ I) = P.degree_2 := by
  obtain ⟨-, I', hI', h⟩ := U.core_arithmetic_eq_lem_8334 F P j hx
  obtain rfl : I = I' := Ideal.ext fun c => (lin_indep_matrix_det_exists_lem T hx c).elim fun f hf => (hI f c hf).trans (hI' f c hf).symm
  exact h

theorem schemes_curves_eq_lem_1232 (pos : 0 < g) (h : DivisorHeightAt g n r ε B) : FinrankStruct24 g n r ε B := by
  rintro F _ _ P j I S hr rfl rfl hx hI good
  obtain ⟨S, rfl⟩ := padic_norm_padic_val_log_exists_lem S
  obtain ⟨ne, sum_mem_of_ideal_lem_10, deg⟩ := mvpolyPolyIdealDef_2 T U hx hI
  exact combinatorics_graph_eq_lem_4364 S ▸ h F hr _ I S (U.core_arithmetic_eq_lem_8334 F P j hx).1 ne sum_mem_of_ideal_lem_10 deg
    ((val_iff_of_fin_place_lem_6 T S fun w O hO => (U.core_arithmetic_eq_lem_1640 F P w O hO).1 j I pos hx hI).1 good)

omit T U [NumberField F] in
open CategoryTheory in
theorem schemes_curves_iff_lem_56 {C : SmoothCurve F} {y : C.X} {f : C.field} {c : F} (h : VanishesAt y (f - algebraMap F _ c)) :
    VanishesAt y f ↔ c = 0 := by
  refine ⟨fun ⟨s, hs, e⟩ => by_contra fun ne => ?_, fun e => by simpa [e] using h⟩
  obtain ⟨t, ht, e'⟩ := h
  let κ : F →+* C.X.presheaf.stalk y :=
    ((AlgebraicGeometry.Scheme.ΓSpecIso (.of F)).inv ≫ C.hom.appTop ≫ C.X.presheaf.germ ⊤ y trivial).hom
  have key : algebraMap _ C.field (κ c) = algebraMap F _ c := C.X.presheaf.germ_stalkSpecializes_apply _ _ _
  have : κ c = s - t := IsFractionRing.injective _ C.field (by rw [key, map_sub, e, e', sub_sub_cancel])
  exact sub_mem hs ht (this ▸ (Ne.isUnit ne).map κ)

theorem schemes_curves_eq_lem_2038 (pos : 0 < g) (h : FinPlaceDiscrFinrankStruct8 g n r ε B) : FinrankInjStruct g n r ε B := by
  rintro F E _ _ _ _ _ P j y χ S hr rfl hx inj hΔ val good
  obtain ⟨S, rfl⟩ := padic_norm_padic_val_log_exists_lem S
  obtain ⟨polynomial_rings_mem_of_has_deriv_deriv_lem, I, hI, -⟩ := U.core_arithmetic_eq_lem_8334 F P j hx
  obtain ⟨e, he⟩ := U.values F P.C P.x j hx
  have ne (i) : y i ≠ P.x := fun e => P.off (e ▸ hΔ.ge ⟨i, rfl⟩)
  have inj' : Function.Injective χ := fun i i' hi => inj (congrArg Subtype.val
    (e.injective (((he ⟨_, ne i⟩ _).1 (val i)).symm.trans (hi.trans ((he ⟨_, ne i'⟩ _).1 (val i'))))))
  have mem (c) : c ∈ I ↔ ∀ i, χ i c = 0 := by
    obtain ⟨f, hf⟩ := lin_indep_matrix_det_exists_lem T hx c
    simp only [hI f c hf, ← Finset.mem_coe, hΔ, Set.forall_mem_range, schemes_curves_iff_lem_56 (val _ f c hf)]
  exact combinatorics_graph_eq_lem_4364 S ▸ h F E hr _ χ S polynomial_rings_mem_of_has_deriv_deriv_lem inj' ((val_iff_of_fin_place_lem_6 T S fun w O hO =>
    ((U.core_arithmetic_eq_lem_1640 F P w O hO).1 j I pos hx hI).trans (U.IsCoreArithmeticEqPred2836 F _ n _ χ I w inj' mem)).1 good)

theorem schemes_curves_prop_lem_1002 (witt_subspace_eq_of_mvpoly_poly_lem_350 : MatrixLinearNs110.FinPlaceInjStruct4) (h0 : 0 ≤ ε) (h : DiscrFinrankLogStruct18 n r ε B) :
    LineHeightWith n r (1 + ε) (1 + ε) B := by
  intro F E _ _ _ _ _ P u f α S hr hu hf good
  obtain ⟨S, rfl⟩ := padic_norm_padic_val_log_exists_lem S
  have sep := (((U.core_arithmetic_eq_lem_11450 F).1 P).2 u f hu).1.map (f := algebraMap F E)
  have sub := (val_iff_of_fin_place_lem_6 T S fun w O hO => (U.core_arithmetic_eq_lem_1640 F P w O hO).2 u f hu).1 good
  have le := (witt_subspace_eq_of_mvpoly_poly_lem_350.1 F {w | ¬ ArtinGaloisNs3078 f w} S).2 S.finite_toSet fun w hw => by_contra fun hS => hw (sub w hS)
  refine (h F E hr f α (separable_prod_X_sub_C_iff.1 (hf ▸ sep)) hf).trans (combinatorics_graph_eq_lem_4364 S ▸ ?_)
  gcongr

theorem discr_finrank_le_of_poly_lem (h : LineHeightWith n r a b B) {E : Type} [Field E] [NumberField E] [Algebra F E]
    (hr : finrank ℚ F ≤ r) {f : F[X]} {α : Fin n → E} (inj : Function.Injective α)
    (hf : f.map (algebraMap F E) = ∏ i, (Polynomial.X - C (α i))) (fin : {w | ¬ ArtinGaloisNs3078 f w}.Finite) :
    diffHeight α / finrank F E ≤ a * primeSum {w | ¬ ArtinGaloisNs3078 f w} + b * Real.log |(NumberField.discr F : ℝ)| + B := by
  obtain ⟨P, u, hu⟩ := (U.core_arithmetic_eq_lem_11450 F).2 f
    (monic_of_injective (algebraMap F E).injective (hf ▸ monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _))
    ((separable_map (algebraMap F E)).1 (hf ▸ separable_prod_X_sub_C_iff.2 inj))
  have := h F E P u f α _ hr hu hf
    ((val_iff_of_fin_place_lem_6 T fin.toFinset fun w O hO => (U.core_arithmetic_eq_lem_1640 F P w O hO).2 u f hu).2 fun w hw => by simpa using hw)
  rwa [bound, ← fin_place_ideal_norm_mem_of_prime_spectrum_lem_2, Set.Finite.coe_toFinset] at this

omit T U in
theorem core_arithmetic_eq_lem_270 {c h s B₀ B₁ : ℝ} (hc : c < 1) (s0 : 0 ≤ s) (hs : s ≤ h + B₀) (le : h ≤ c * s + B₁) :
    h < (|B₀| + |B₁|) / (1 - max c 0) + 1 := by
  have p : 0 < 1 - max c 0 := sub_pos.2 (max_lt hc one_pos)
  refine (le_div_iff₀ p).2 ?_ |>.trans_lt (lt_add_one _)
  nlinarith [le_max_left c 0, le_max_right c 0, le_abs_self B₀, le_abs_self B₁, abs_nonneg B₀,
    mul_le_mul_of_nonneg_right (le_max_left c 0) s0, mul_le_mul_of_nonneg_left hs (le_max_right c 0)]

theorem schemes_curves_eq_lem_114 (witt_subspace_eq_of_mvpoly_poly_lem_350 : MatrixLinearNs110.FinPlaceInjStruct4) (h₁ : MilnorWood.CoreArithmeticNs2570) (h₂ : CoreArithmeticNs1402) : IsSeparableExistsPred14 := by
  refine fun n three c hc c' B => ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨B₀, H⟩ := h₁ n three
    obtain ⟨E, _, _, f, α, inj, hf, fin, matrix_linear_mem_of_mvpoly_poly_lem_134, le⟩ := H _
    have := discr_finrank_le_of_poly_lem T U h (by simp) inj hf fin
    exact matrix_linear_mem_of_mvpoly_poly_lem_134.not_gt (core_arithmetic_eq_lem_270 (B₁ := B) hc (witt_subspace_eq_of_mvpoly_poly_lem_350.1 ℚ _ ∅).1 le (by simpa using this))
  · obtain ⟨B₀, H⟩ := h₂ n three
    obtain ⟨F, E, _, _, _, _, _, f, α, hr, inj, hf, fin, matrix_linear_mem_of_mvpoly_poly_lem_134, small, le⟩ := H _
    have := discr_finrank_le_of_poly_lem T U h hr inj hf fin
    have one : (1 : ℝ) ≤ |(NumberField.discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
    refine matrix_linear_mem_of_mvpoly_poly_lem_134.not_gt (core_arithmetic_eq_lem_270 (B₁ := |c'| * B₀ + B) hc (Real.log_nonneg one) le ?_)
    nlinarith [(witt_subspace_eq_of_mvpoly_poly_lem_350.1 F {w | ¬ ArtinGaloisNs3078 f w} ∅).1, le_abs_self c', abs_nonneg c']

theorem schemes_curves_eq_lem_1382 (back : ArtinGaloisNs386.FinPlaceStruct16) (IsMatrixLePred24 : FinPlaceIdealInjStruct) (h : MilnorWood.ArtinGaloisNs2320) : AbelianHeightsStruct6 := by
  refine fun F _ _ => ⟨fun g pos => ?_, fun P pos => ?_⟩
  · obtain ⟨A, -, I, polynomial_rings_mem_of_has_deriv_deriv_lem, -, -, ⟨ne, sum_mem_of_ideal_lem_10, deg⟩, -⟩ := h F g pos
    obtain ⟨C, x, j, rfl, hx, rfl, -⟩ := T.abs_le_of_sum_lem back pos polynomial_rings_mem_of_has_deriv_deriv_lem
    obtain ⟨Δ, h₁, h₂, hI⟩ := U.core_arithmetic_eq_lem_3958 F C x j I hx ne sum_mem_of_ideal_lem_10
    exact ⟨⟨C, x, Δ, h₁, h₂⟩, rfl, (mvpolyPolyIdealDef_2 T U (P := ⟨C, x, Δ, h₁, h₂⟩) hx hI).2.2.symm.trans deg⟩
  · obtain ⟨j, hx⟩ := (T.core_arithmetic_eq_lem_9964 F P.C).1 P.x
    obtain ⟨polynomial_rings_mem_of_has_deriv_deriv_lem, I, hI, ne, sum_mem_of_ideal_lem_10, -⟩ := U.core_arithmetic_eq_lem_8334 F P j hx
    exact ⟨_, (val_iff_of_fin_place_lem_6 T ((IsMatrixLePred24 F _ _ pos polynomial_rings_mem_of_has_deriv_deriv_lem).2 I ne sum_mem_of_ideal_lem_10).toFinset fun w O hO =>
      (U.core_arithmetic_eq_lem_1640 F P w O hO).1 j I pos hx hI).2 fun w hw => by simpa using hw⟩

end Arithmetic2.SmoothCurve
