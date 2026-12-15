module
public import Proofs.AbelianHeights.DataWittPoly
import Proofs.ArtinGalois.ArtinGaloisValuesNs2ValuesArtinGalois838

noncomputable section

namespace Arithmetic2.AbelianHeights

open MvPolynomial SharpForm ArtinGaloisValuesNs2

section Class

variable {𝒞 : Cone} {d₀ : ℕ} {L L' : Type} [Field L] [NumberField L] [Field L'] [NumberField L']
  [Algebra L L']

theorem artin_galois_mem_of_mvpoly_poly_lem_56 {G : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ} (hG : G ∈ 𝒞.mvpolyPolyDef_816) : G ∈ 𝒞.I := by
  have h := Classical.choose_spec (IsNoetherian.noetherian 𝒞.I)
  rw [← h]
  exact Submodule.subset_span hG

omit [NumberField L] [NumberField L'] in
theorem artin_galois_eq_lem_5766 (Dc : CoreArithmeticNs3828 𝒞 L L') (t : 𝒞.θ → L) (y : 𝒞.η → L') :
    Dc.core_arithmetic_nonempty_lem t y = fun v =>
      algebraMap L L' Dc.s ^ Sum.elim (fun _ => 1) 𝒞.wt v * 𝒞.abelianHeightsDef_86 t y v := by
  funext v
  rcases v with a | j <;> simp [CoreArithmeticNs3828.core_arithmetic_nonempty_lem, Cone.wittPolyDef, Cone.abelianHeightsDef_86]

omit [NumberField L] [NumberField L'] in
theorem artin_galois_eq_lem_10160 (D IsMvpolyPolyExistsPred176 : CoreArithmeticNs3828 𝒞 L L') (t : 𝒞.θ → L) (y : 𝒞.η → L') (hs : D.s ≠ 0)
    (v : 𝒞.θ ⊕ 𝒞.η) :
    IsMvpolyPolyExistsPred176.core_arithmetic_nonempty_lem t y v = algebraMap L L' (IsMvpolyPolyExistsPred176.s / D.s) ^ 𝒞.mvpolyPolyIdealDef v * D.core_arithmetic_nonempty_lem t y v := by
  have hs' : algebraMap L L' D.s ≠ 0 := (map_ne_zero _).mpr hs
  rcases v with a | j <;> simp [CoreArithmeticNs3828.core_arithmetic_nonempty_lem, Cone.wittPolyDef, Cone.mvpolyPolyIdealDef, div_pow] <;>
    field_simp

theorem poly_deriv_ne_zero_lem_18 {K : Type} [Field K] [NumberField K] (θ : K) :
    Polynomial.aeval θ (Polynomial.derivative (minpoly ℚ θ)) ≠ 0 := by
  have hint : IsIntegral ℚ θ := Algebra.IsIntegral.isIntegral θ
  exact (minpoly.irreducible hint).separable.aeval_derivative_ne_zero (minpoly.aeval ℚ θ)

variable (ζ : SharpForm 𝒞 d₀ (Module.finrank ℚ L') → ℤ) (c : Bool) (Dc : CoreArithmeticNs3828 𝒞 L L')
  {t : 𝒞.θ → L} {y : 𝒞.η → L'}

theorem artin_galois_eq_lem_8788 (hd : Dc.ArtinGaloisNs138 d₀ _ c t y ζ) :
    polyDef_78 ζ Dc.val_fld_3814 (polyDef_12 c) = algebraMap L L' Dc.mvpolyPolyDef_720 :=
  artin_galois_eq_lem_4684 ζ _ _ _ _ _ (fun k => by
    rw [artin_galois_eq_lem_3582, artin_galois_eq_lem_6100 ζ (c := c) (l := wittSubspaceDef_216 c k)
      (by simp [absDef_458, wittSubspaceDef_216])]) hd.2.2.2.1

theorem artin_galois_eq_lem_4800 (hd : Dc.ArtinGaloisNs138 d₀ _ c t y ζ) (v : 𝒞.θ ⊕ 𝒞.η) :
    polyDef_78 ζ Dc.val_fld_3814 (mvpolyPolyDef_974 c v) = Dc.core_arithmetic_nonempty_lem t y v := by
  rcases v with a | j
  · exact artin_galois_eq_lem_4444 ζ c _ _ _ _ _ _ (artin_galois_eq_lem_8788 ζ c Dc hd) (fun k => by
      rw [artin_galois_eq_lem_3582, artin_galois_eq_lem_6100 ζ (c := c) (l := wittSubspaceDef_644 c a k)
        (by simp [absDef_458, wittSubspaceDef_644])]) (hd.2.2.2.2.1 a)
  · exact artin_galois_eq_lem_4684 ζ _ _ _ _ _ (fun k => by
      rw [artin_galois_eq_lem_3582, artin_galois_eq_lem_6100 ζ (c := c) (l := wittSubspaceDef_802 c j k)
        (by simp [absDef_458, wittSubspaceDef_802])]) (hd.2.2.2.2.2.1 j)

theorem artin_galois_eq_lem_2216 (hd : Dc.ArtinGaloisNs138 d₀ _ c t y ζ) :
    polyDef_78 ζ Dc.val_fld_3814 (polyDef_16 c) = Dc.G :=
  artin_galois_eq_lem_4684 ζ _ _ _ _ _ (fun k => by
    rw [artin_galois_eq_lem_3582, artin_galois_eq_lem_6100 ζ (c := c) (l := wittSubspaceDef_796 c k)
      (by simp [absDef_458, wittSubspaceDef_796])]) hd.2.2.2.2.2.2.1

theorem artin_galois_eq_lem_7260 (hd : Dc.ArtinGaloisNs138 d₀ _ c t y ζ) (f : 𝒞.Φ) :
    polyDef_78 ζ Dc.val_fld_3814 (polyDef_36 c f) = Dc.A f :=
  artin_galois_eq_lem_4684 ζ _ _ _ _ _ (fun k => by
    rw [artin_galois_eq_lem_3582, artin_galois_eq_lem_6100 ζ (c := c) (l := wittSubspaceDef_792 c f k)
      (by simp [absDef_458, wittSubspaceDef_792])]) (hd.2.2.2.2.2.2.2 f)

theorem artin_galois_eq_zero_of_poly_finrank_lem (θ : L')
    (artin_galois_exists_of_submodule_matrix_lem : minpoly ℚ θ = polySumDef_2 _ (ζ (den c)) (fun k => ζ (wittSubspaceDef_634 c k)))
    (h : Polynomial (mvpolyPolyDef_678 𝒞 d₀ (Module.finrank ℚ L'))) (hh : polyDef_78 ζ θ h = 0)
    (k : Fin (Module.finrank ℚ L')) : wittDef_30 ζ (polyDef_26 c h k) = 0 := by
  rw [polyDef_26, artin_galois_eq_lem_6022 _ (witt_subspace_prop_lem_532 c), witt_subspace_prop_lem_226 ζ c θ artin_galois_exists_of_submodule_matrix_lem]
  exact artin_galois_eq_zero_lem_116 _ _ hh _

theorem finrank_eq_of_poly_lem (θ : L') (hθ : IntermediateField.adjoin ℚ {θ} = ⊤)
    (artin_galois_exists_of_submodule_matrix_lem : minpoly ℚ θ = polySumDef_2 _ (ζ (den c)) (fun k => ζ (wittSubspaceDef_634 c k)))
    (h : Polynomial (mvpolyPolyDef_678 𝒞 d₀ (Module.finrank ℚ L'))) :
    wittDef_30 ζ (detDef_34 (polySumDef c) (Module.finrank ℚ L') h) =
      Algebra.norm ℚ (polyDef_78 ζ θ h) := by
  rw [witt_subspace_eq_lem_2398 _ (witt_subspace_prop_lem_532 c), witt_subspace_prop_lem_226 ζ c θ artin_galois_exists_of_submodule_matrix_lem, finrank_eq_lem_278 hθ]
  rfl

theorem poly_deriv_eq_lem_80 (hd : Dc.ArtinGaloisNs138 d₀ _ c t y ζ) :
    polyDef_78 ζ Dc.val_fld_3814 ((Polynomial.derivative (polySumDef_8 c)).comp (polyDef_12 c)) =
      algebraMap L L' (Polynomial.aeval Dc.mvpolyPolyDef_720 (Polynomial.derivative (minpoly ℚ Dc.mvpolyPolyDef_720))) := by
  rw [poly_eq_lem_334, artin_galois_eq_lem_8788 ζ c Dc hd, ← Polynomial.derivative_map,
    artin_galois_eq_lem_5426 ζ c Dc.mvpolyPolyDef_720 hd.2.2.1, Polynomial.aeval_algebraMap_apply]

theorem artin_galois_eq_zero_of_finrank_lem_2 (g : ℕ) (core_arithmetic_eq_lem_15176 : Dc.IsSumNeZeroPred2 g t y) (hd : Dc.ArtinGaloisNs138 d₀ _ c t y ζ)
    (hI : ∀ G ∈ 𝒞.I, aeval (𝒞.abelianHeightsDef_86 t y) G = 0)
    (i : wittSubspaceDef_6 𝒞 (Module.finrank ℚ L')) :
    wittDef_30 ζ (absAbsSumDef g c i) = 0 := by
  have matrix_linear_exists_lem_288 := artin_galois_eq_lem_4800 ζ c Dc hd
  rcases i with k | ⟨G, k⟩ | k
  · refine artin_galois_eq_zero_of_poly_finrank_lem ζ c Dc.val_fld_3814 hd.2.1 _ ?_ k
    rw [poly_eq_lem_334, artin_galois_eq_lem_8788 ζ c Dc hd, artin_galois_eq_lem_5426 ζ c Dc.mvpolyPolyDef_720 hd.2.2.1,
      Polynomial.aeval_algebraMap_apply, minpoly.aeval, map_zero]
  · refine artin_galois_eq_zero_of_poly_finrank_lem ζ c Dc.val_fld_3814 hd.2.1 _ ?_ k
    rw [artin_galois_eq_of_mvpoly_poly_lem_74]
    simp only [matrix_linear_exists_lem_288]
    rw [artin_galois_eq_lem_5766]
    exact artin_galois_eq_zero_of_mvpoly_poly_lem_76 _ _ _ 𝒞.I 𝒞.IsMatrixLinearIffPred80 hI G.1 (artin_galois_mem_of_mvpoly_poly_lem_56 G.2)
  · refine artin_galois_eq_zero_of_poly_finrank_lem ζ c Dc.val_fld_3814 hd.2.1 _ ?_ k
    simp only [map_sub, map_sum, map_mul, map_pow, artin_galois_eq_of_mvpoly_poly_lem_74, matrix_linear_exists_lem_288,
      artin_galois_eq_lem_2216 ζ c Dc hd, artin_galois_eq_lem_7260 ζ c Dc hd]
    rw [core_arithmetic_eq_lem_15176.2.2.2.2, sub_self]

theorem artin_galois_eq_lem_6426 (g a : ℕ) (core_arithmetic_eq_lem_15176 : Dc.IsSumNeZeroPred2 g t y) (hd : Dc.ArtinGaloisNs138 d₀ _ c t y ζ) :
    wittDef_30 ζ (polyDerivDef_6 g a c) = Dc.polyDerivDef g a := by
  rw [polyDerivDef_6, finrank_eq_of_poly_lem ζ c Dc.val_fld_3814 core_arithmetic_eq_lem_15176.1 hd.2.1, CoreArithmeticNs3828.polyDerivDef, map_pow,
    map_pow, map_mul, poly_deriv_eq_lem_80 ζ c Dc hd, artin_galois_eq_lem_2216 ζ c Dc hd]

theorem poly_finrank_deriv_ne_zero_lem (g : ℕ) (core_arithmetic_eq_lem_15176 : Dc.IsSumNeZeroPred2 g t y) (hd : Dc.ArtinGaloisNs138 d₀ _ c t y ζ) :
    wittDef_30 ζ (detDef_34 (polySumDef c) (Module.finrank ℚ L')
      (Polynomial.derivative (polySumDef c))) ≠ 0 ∧
    wittDef_30 ζ (detDef_34 (polySumDef c) (Module.finrank ℚ L')
      ((Polynomial.derivative (polySumDef_8 c)).comp (polyDef_12 c))) ≠ 0 ∧
    wittDef_30 ζ (detDef_34 (polySumDef c) (Module.finrank ℚ L') (polyDef_16 c)) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    rw [finrank_eq_of_poly_lem ζ c Dc.val_fld_3814 core_arithmetic_eq_lem_15176.1 hd.2.1, Ne, Algebra.norm_eq_zero_iff]
  · rw [poly_eq_lem_274, ← Polynomial.derivative_map, witt_subspace_prop_lem_226 ζ c Dc.val_fld_3814 hd.2.1]
    exact poly_deriv_ne_zero_lem_18 _
  · rw [poly_deriv_eq_lem_80 ζ c Dc hd]
    exact (map_ne_zero _).mpr (poly_deriv_ne_zero_lem_18 _)
  · rw [artin_galois_eq_lem_2216 ζ c Dc hd]
    exact core_arithmetic_eq_lem_15176.2.2.2.1

end Class

section Final

variable {𝒞 : Cone} {d₀ : ℕ} {L L' : Type} [Field L] [NumberField L] [Field L'] [NumberField L']
  [Algebra L L'] (ζ : SharpForm 𝒞 d₀ (Module.finrank ℚ L') → ℤ) (D IsMvpolyPolyExistsPred176 : CoreArithmeticNs3828 𝒞 L L')
  {t : 𝒞.θ → L} {y : 𝒞.η → L'}

omit [NumberField L] [Algebra L L'] in
theorem artin_galois_eq_lem_8100 (hx : IsAbelianHeightsLtPred6 d₀ _ D IsMvpolyPolyExistsPred176 ζ) :
    polyDef_78 ζ D.val_fld_3814 polyDef_6 = IsMvpolyPolyExistsPred176.val_fld_3814 :=
  artin_galois_eq_lem_4684 ζ _ _ _ _ _ (fun k => by
    rw [artin_galois_eq_lem_3582, artin_galois_eq_lem_10440 ζ (l := wittSubspaceDef_54 k)
      (by simp [absDef_244, wittSubspaceDef_54])])
    hx.2.1

omit [NumberField L] [Algebra L L'] in
theorem artin_galois_eq_lem_5418 (hx : IsAbelianHeightsLtPred6 d₀ _ D IsMvpolyPolyExistsPred176 ζ) :
    polyDef_78 ζ IsMvpolyPolyExistsPred176.val_fld_3814 polyDef_124 = D.val_fld_3814 :=
  artin_galois_eq_lem_4684 ζ _ _ _ _ _ (fun k => by
    rw [artin_galois_eq_lem_3582, artin_galois_eq_lem_10440 ζ (l := wittSubspaceDef_724 k)
      (by simp [absDef_244, wittSubspaceDef_724])]) hx.2.2.1

theorem artin_galois_eq_lem_2122 (hd : D.ArtinGaloisNs138 d₀ _ true t y ζ)
    (hx : IsAbelianHeightsLtPred6 d₀ _ D IsMvpolyPolyExistsPred176 ζ) :
    polyDef_78 ζ D.val_fld_3814 polyDef_56 = algebraMap L L' (IsMvpolyPolyExistsPred176.s / D.s) :=
  artin_galois_eq_lem_4444 ζ true _ _ _ _ _ _ (artin_galois_eq_lem_8788 ζ true D hd) (fun k => by
    rw [artin_galois_eq_lem_3582, artin_galois_eq_lem_10440 ζ (l := wittSubspaceDef_814 k)
      (by simp [absDef_244, wittSubspaceDef_814])])
    hx.2.2.2

theorem artin_galois_eq_lem_3536 (g : ℕ) (core_arithmetic_eq_lem_15176 : D.IsSumNeZeroPred2 g t y) (hd : D.ArtinGaloisNs138 d₀ _ true t y ζ)
    (hx : IsAbelianHeightsLtPred6 d₀ _ D IsMvpolyPolyExistsPred176 ζ) :
    wittDef_30 ζ wittSubspaceDef_412 = Algebra.norm ℚ (algebraMap L L' (IsMvpolyPolyExistsPred176.s / D.s)) := by
  rw [wittSubspaceDef_412, finrank_eq_of_poly_lem ζ true D.val_fld_3814 core_arithmetic_eq_lem_15176.1 hd.2.1,
    artin_galois_eq_lem_2122 ζ D IsMvpolyPolyExistsPred176 hd hx]

theorem artin_galois_eq_zero_of_finrank_lem_4 (g : ℕ) (core_arithmetic_eq_lem_15176 : D.IsSumNeZeroPred2 g t y) (hd : D.ArtinGaloisNs138 d₀ _ true t y ζ)
    (h_step_hyp_20084 : IsMvpolyPolyExistsPred176.ArtinGaloisNs138 d₀ _ false t y ζ) (hx : IsAbelianHeightsLtPred6 d₀ _ D IsMvpolyPolyExistsPred176 ζ)
    (i : wittSubspaceDef_218 𝒞 (Module.finrank ℚ L')) : wittDef_30 ζ (polyAbsDef_2 i) = 0 := by
  rcases i with k | k | ⟨v, k⟩
  · refine artin_galois_eq_zero_of_poly_finrank_lem ζ true D.val_fld_3814 hd.2.1 _ ?_ k
    rw [poly_eq_lem_334, artin_galois_eq_lem_8100 ζ D IsMvpolyPolyExistsPred176 hx, witt_subspace_prop_lem_226 ζ false IsMvpolyPolyExistsPred176.val_fld_3814 h_step_hyp_20084.2.1,
      minpoly.aeval]
  · refine artin_galois_eq_zero_of_poly_finrank_lem ζ true D.val_fld_3814 hd.2.1 _ ?_ k
    rw [map_sub, poly_eq_lem_334, artin_galois_eq_lem_8100 ζ D IsMvpolyPolyExistsPred176 hx, poly_eq_lem_146, ← poly_eq_lem_274,
      artin_galois_eq_lem_5418 ζ D IsMvpolyPolyExistsPred176 hx, sub_self]
  · refine artin_galois_eq_zero_of_poly_finrank_lem ζ true D.val_fld_3814 hd.2.1 _ ?_ k
    rw [map_sub, map_mul, map_pow, poly_eq_lem_334, artin_galois_eq_lem_8100 ζ D IsMvpolyPolyExistsPred176 hx,
      ← poly_eq_lem_274, artin_galois_eq_lem_4800 ζ false IsMvpolyPolyExistsPred176 h_step_hyp_20084, artin_galois_eq_lem_2122 ζ D IsMvpolyPolyExistsPred176 hd hx,
      artin_galois_eq_lem_4800 ζ true D hd, artin_galois_eq_lem_10160 D IsMvpolyPolyExistsPred176 t y core_arithmetic_eq_lem_15176.2.2.1, sub_self]

end Final

public theorem artin_galois_ne_zero_lem_484 : IsFinrankEqPred2 := by
  intro 𝒞 g e d a a' K a₀ α L L' _ _ _ _ _ t y D IsMvpolyPolyExistsPred176 S ζ h_step_hyp_58940 hD h_mem_hyp_3828 hd h_step_hyp_20084 hx h_step_hyp_14294
  have h₁ : ζ (den true) ≠ 0 := hd.1.ne'
  have h₂ : ζ (den false) ≠ 0 := h_step_hyp_20084.1.ne'
  have h₃ : ζ wittSubspaceDef_268 ≠ 0 := hx.1.ne'
  have h_step_hyp_50840 : ∀ E, wittDef_30 ζ E = 0 → eval ζ (wittSubspaceDef_208 E) = 0 := fun E hE => by
    obtain ⟨u, -, he⟩ := artin_galois_ne_zero_lem_530 ζ h₁ h₂ h₃ E
    have : ((eval ζ (wittSubspaceDef_208 E) : ℤ) : ℚ) = 0 := by rw [he]; exact mul_eq_zero_of_right _ hE
    exact_mod_cast this
  have h_ne_zero_hyp_1354 : ∀ E, wittDef_30 ζ E ≠ 0 → eval ζ (wittSubspaceDef_208 E) ≠ 0 := fun E hE h0 => by
    obtain ⟨u, hu, he⟩ := artin_galois_ne_zero_lem_530 ζ h₁ h₂ h₃ E
    rw [h0, Int.cast_zero] at he
    exact mul_ne_zero hu hE he.symm
  refine ⟨fun i => ?_, ?_⟩
  · rcases i with ⟨c, i⟩ | i | i
    · cases c
      · exact h_step_hyp_50840 _ (artin_galois_eq_zero_of_finrank_lem_2 ζ false IsMvpolyPolyExistsPred176 g h_mem_hyp_3828 h_step_hyp_20084 h_step_hyp_58940.2.2.1 i)
      · exact h_step_hyp_50840 _ (artin_galois_eq_zero_of_finrank_lem_2 ζ true D g hD hd h_step_hyp_58940.2.2.1 i)
    · exact h_step_hyp_50840 _ (artin_galois_eq_zero_of_finrank_lem_4 ζ D IsMvpolyPolyExistsPred176 g hD hd h_step_hyp_20084 hx i)
    · obtain ⟨hB, -, hX, -, hA, h_step_hyp_22856, -, -⟩ := h_step_hyp_14294
      fin_cases i
      · have hnum : wittDef_30 ζ (wittSubspaceDef_272 g e a a') = (ζ (den true) : ℚ) ^ a' *
            D.polyDerivDef g a * Algebra.norm ℚ (algebraMap L L' (IsMvpolyPolyExistsPred176.s / D.s)) ^
              (-(mvpolyPolyDef_838 (𝒞 := 𝒞) g e a)).toNat := by
          simp only [wittSubspaceDef_272, map_mul, map_pow, artin_galois_eq_lem_3582, artin_galois_eq_lem_3706,
            artin_galois_eq_lem_6426 ζ true D g a hD hd, artin_galois_eq_lem_3536 ζ D IsMvpolyPolyExistsPred176 g hD hd hx]
        have hden : wittDef_30 ζ (wittSubspaceDef_70 g e a a') = (ζ (den false) : ℚ) ^ a' *
            IsMvpolyPolyExistsPred176.polyDerivDef g a * Algebra.norm ℚ (algebraMap L L' (IsMvpolyPolyExistsPred176.s / D.s)) ^
              (mvpolyPolyDef_838 (𝒞 := 𝒞) g e a).toNat := by
          simp only [wittSubspaceDef_70, map_mul, map_pow, artin_galois_eq_lem_3582, artin_galois_eq_lem_3706,
            artin_galois_eq_lem_6426 ζ false IsMvpolyPolyExistsPred176 g a h_mem_hyp_3828 h_step_hyp_20084, artin_galois_eq_lem_3536 ζ D IsMvpolyPolyExistsPred176 g hD hd hx]
        have h_ne_zero_hyp_1164 : wittDef_30 ζ (wittSubspaceDef_70 g e a a') ≠ 0 := by
          rw [hden]
          refine mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by exact_mod_cast h₂)) ?_)
            (pow_ne_zero _ ?_)
          · rw [CoreArithmeticNs3828.polyDerivDef]
            exact pow_ne_zero _ (by
              rw [Ne, Algebra.norm_eq_zero_iff]
              exact mul_ne_zero ((map_ne_zero _).mpr (poly_deriv_ne_zero_lem_18 _))
                h_mem_hyp_3828.2.2.2.1)
          · rw [Ne, Algebra.norm_eq_zero_iff, map_eq_zero]
            exact div_ne_zero h_mem_hyp_3828.2.2.1 hD.2.2.1
        have h_eq_hyp_4880 : (ζ (norm_iff_lem 0) : ℚ) / ζ (norm_iff_lem 1) =
            wittDef_30 ζ (wittSubspaceDef_272 g e a a') / wittDef_30 ζ (wittSubspaceDef_70 g e a a') := by
          rw [hX, hnum, hden, abelianHeightsDef_436]
        have hB' : (ζ (norm_iff_lem 1) : ℚ) ≠ 0 := by exact_mod_cast hB.ne'
        rw [div_eq_div_iff hB' h_ne_zero_hyp_1164] at h_eq_hyp_4880
        have key : ∀ A B k x z : ℚ, A * x = z * B → A * (k * x) - B * (k * z) = 0 :=
          fun A B k x z h => by linear_combination k * h
        have : ((eval ζ (absAbsDef_4 g e a a' 0) : ℤ) : ℚ) = 0 := by
          simp only [absAbsDef_4, map_sub, map_mul, eval_X, Int.cast_sub, Int.cast_mul]
          rw [artin_galois_eq_lem_3996 ζ h₁ h₂ h₃, artin_galois_eq_lem_3996 ζ h₁ h₂ h₃,
            max_comm (suppMvpolyPolyDef_2 (absDef_458 true) (wittSubspaceDef_272 g e a a')),
            max_comm (suppMvpolyPolyDef_2 (absDef_458 false) (wittSubspaceDef_272 g e a a')),
            max_comm (suppMvpolyPolyDef_2 absDef_244 (wittSubspaceDef_272 g e a a'))]
          exact key _ _ _ _ _ h_eq_hyp_4880
        exact_mod_cast this
      · change eval ζ (absAbsDef_4 g e a a' 1) = 0
        simp only [absAbsDef_4, map_sub, map_mul, eval_X, hA, sub_self]
      · change eval ζ (absAbsDef_4 g e a a' 2) = 0
        simp only [absAbsDef_4, map_sub, map_add, map_mul, eval_X, map_one, h_step_hyp_22856, sub_self]
  · have hT := poly_finrank_deriv_ne_zero_lem ζ true D g hD hd
    have hF := poly_finrank_deriv_ne_zero_lem ζ false IsMvpolyPolyExistsPred176 g h_mem_hyp_3828 h_step_hyp_20084
    have h_step_hyp_5936 : wittDef_30 ζ (detDef_34 (polySumDef true) (Module.finrank ℚ L')
        (mvpolyPolyDef_974 true (Sum.inl a₀))) ≠ 0 := by
      rw [finrank_eq_of_poly_lem ζ true D.val_fld_3814 hD.1 hd.2.1, Ne, Algebra.norm_eq_zero_iff,
        artin_galois_eq_lem_4800 ζ true D hd]
      exact (map_ne_zero _).mpr (mul_ne_zero hD.2.2.1 h_step_hyp_58940.2.2.2.2.1)
    have hΔ : wittDef_30 ζ (detDef_34 (polySumDef true) (Module.finrank ℚ L')
        (aeval (mvpolyPolyDef_974 true) (𝒞.Δ α))) ≠ 0 := by
      rw [finrank_eq_of_poly_lem ζ true D.val_fld_3814 hD.1 hd.2.1, Ne, Algebra.norm_eq_zero_iff,
        artin_galois_eq_of_mvpoly_poly_lem_74]
      simp only [artin_galois_eq_lem_4800 ζ true D hd]
      rw [artin_galois_eq_lem_5766]
      obtain ⟨m, hm⟩ := 𝒞.weighted_homog_exists_fld α
      rw [witt_subspace_eq_of_mvpoly_poly_lem_358 _ _ _ _ hm]
      exact mul_ne_zero (pow_ne_zero _ ((map_ne_zero _).mpr hD.2.2.1)) h_step_hyp_58940.2.2.2.1
    have hR : wittDef_30 ζ wittSubspaceDef_412 ≠ 0 := by
      rw [artin_galois_eq_lem_3536 ζ D IsMvpolyPolyExistsPred176 g hD hd hx, Ne, Algebra.norm_eq_zero_iff, map_eq_zero]
      exact div_ne_zero h_mem_hyp_3828.2.2.1 hD.2.2.1
    simp only [polyDerivProdDef, map_mul, Fintype.prod_bool, eval_X]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h₁ h₂) h₃)
      (mul_ne_zero
        (mul_ne_zero (mul_ne_zero (h_ne_zero_hyp_1354 _ hT.1) (h_ne_zero_hyp_1354 _ hT.2.1)) (h_ne_zero_hyp_1354 _ hT.2.2))
        (mul_ne_zero (mul_ne_zero (h_ne_zero_hyp_1354 _ hF.1) (h_ne_zero_hyp_1354 _ hF.2.1)) (h_ne_zero_hyp_1354 _ hF.2.2))))
      (h_ne_zero_hyp_1354 _ h_step_hyp_5936)) (h_ne_zero_hyp_1354 _ hΔ)) (h_ne_zero_hyp_1354 _ hR)

end Arithmetic2.AbelianHeights
