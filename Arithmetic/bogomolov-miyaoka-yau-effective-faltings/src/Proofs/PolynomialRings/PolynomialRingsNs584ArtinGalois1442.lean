import Proofs.CoreArithmetic.PolynomialRingsNs482ArtinGaloisNs440

noncomputable section

open NumberField MvPolynomial Matrix
open scoped LaurentSeries

namespace Arithmetic2.MilnorWood.PolynomialRingsNs482.PolynomialRingsNs584
open Genus Genus.PolynomialRingsNs50

private def artinGaloisDef_1442 {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R') : R⸨X⸩ →+* R'⸨X⸩ where
  toFun y := y.map φ
  map_one' := HahnSeries.map_one φ.toMonoidWithZeroHom
  map_mul' _ _ := HahnSeries.map_mul φ.toNonUnitalRingHom
  map_zero' := by ext; simp
  map_add' y z := by ext; simp

private theorem polynomial_rings_eq_lem_1558 {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R') (y : R⸨X⸩) :
    artinGaloisDef_1442 φ y = y.map φ := rfl

private theorem artin_galois_eq_lem_60 {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R') (a : R) :
    (algebraMap R R⸨X⸩ a).map φ = algebraMap R' R'⸨X⸩ (φ a) := by
  rw [matrix_linear_le_lem_1900, matrix_linear_le_lem_1900]
  ext n
  simp [HahnSeries.coeff_single]
  split_ifs <;> simp

private theorem matrix_eq_lem_1152 {R : Type} [CommRing R] (y : R⸨X⸩) : y.map (RingHom.id R) = y := by
  ext; simp

private theorem polynomial_rings_eq_of_matrix_lem_2 {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R') (M : Matrix (Fin 3) (Fin 3) R)
    (X₀ : Fin 3 → R⸨X⸩) (i : Fin 3) :
    (((M.map (algebraMap R R⸨X⸩)) *ᵥ X₀) i).map φ =
      (((M.map φ).map (algebraMap R' R'⸨X⸩)) *ᵥ fun j => (X₀ j).map φ) i := by
  rw [← polynomial_rings_eq_lem_1558]
  simp only [mulVec, dotProduct, map_sum, map_mul, Matrix.map_apply, polynomial_rings_eq_lem_1558, artin_galois_eq_lem_60]

theorem polynomial_rings_eq_lem_5742 (val_fld_926 : PolynomialRingsNs634) {δ : ℕ} {R R' : Type} [CommRing R] [CommRing R'] {G : PolynomialRingsNs232 R}
    {X : Fin 3 → R⸨X⸩} (h : IsCoeffExistsPred28 δ G X) (φ : R →+* R') :
    IsCoeffExistsPred28 δ (map φ G) (fun i => (X i).map φ) := by
  obtain ⟨hG, polynomial_rings_eq_of_mvpoly_poly_lem_560, hc, h0, h1, ρ, hb⟩ := h
  refine ⟨hG.map φ, ?_, ?_, ?_, ?_, ?_⟩
  · intro L _ σ x hx hd
    apply polynomial_rings_eq_of_mvpoly_poly_lem_560 L (σ.comp φ) x
    · rwa [eval₂_map] at hx
    · intro i
      have := hd i
      rwa [pderiv_map, eval₂_map] at this
  · rw [coeff_map, hc, map_one]
  · ext n
    simp [h0, HahnSeries.coeff_single]
  · ext n
    simp [h1, HahnSeries.coeff_one]
  · refine ⟨ρ.map φ, ?_⟩
    have := ((val_fld_926 δ R G hG).2 _ X ρ hb).2.1 R' φ
    convert this using 2
    funext i
    fin_cases i <;> simp

private theorem mvpoly_poly_eq_of_matrix_lem_30 {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R') (M : Matrix (Fin 3) (Fin 3) R)
    (c : R) (G : PolynomialRingsNs232 R) :
    map φ (C c * aeval (M.map C *ᵥ MvPolynomial.X) G) =
      C (φ c) * aeval ((M.map φ).map C *ᵥ MvPolynomial.X) (map φ G) := by
  rw [map_mul, map_C]
  congr 1
  rw [← bind₁, map_bind₁]
  change bind₁ _ _ = bind₁ _ _
  congr 2
  funext i
  simp [mulVec, dotProduct, map_sum]

private theorem polynomial_rings_mem_of_matrix_lem_8 {E : Type} [CommRing E] (A : Subalgebra E E⸨X⸩) (N : Matrix (Fin 3) (Fin 3) E)
    (v : Fin 3 → E⸨X⸩) (c : E⸨X⸩) (h : ∀ j, c * v j ∈ A) (i : Fin 3) :
    c * ((N.map (algebraMap E E⸨X⸩)) *ᵥ v) i ∈ A := by
  simp only [mulVec, dotProduct, Matrix.map_apply, Finset.mul_sum]
  exact A.sum_mem fun j _ => by rw [mul_left_comm]; exact A.mul_mem (A.algebraMap_mem _) (h j)

theorem polynomial_rings_prop_of_sum_lem_12 (val_fld_926 : PolynomialRingsNs634) (position : IsIdealLinIndepSubmoduleExistsPred) {δ : ℕ} {F : Type} [Field F]
    [CharZero F] (G : PolynomialRingsNs232 F) (x : Fin 3 → F) (hG : G.IsHomogeneous δ) (polynomial_rings_eq_of_mvpoly_poly_lem_560 : IsSmoothForm G) (hx : eval x G = 0)
    (hx0 : x ≠ 0) :
    ∃ (G₀ : PolynomialRingsNs232 F) (X₀ X : Fin 3 → F⸨X⸩) (ρ : F⸨X⸩) (l : Fin 3 → F), IsCoeffExistsPred28 δ G₀ X₀ ∧ IsDerivCoeffEqZeroPred G x X ρ ∧
      ∑ i, l i * x i = 0 ∧ ∑ i, l i • X i ≠ 0 ∧
      ∀ (E : Type) [Field E] (φ : F →+* E), lin_indep_eq_lem (fun i => (X i).map φ) = lin_indep_eq_lem (fun i => (X₀ i).map φ) ∧
        ∀ c : E⸨X⸩, (∀ i, c * (X₀ i).map φ ∈ lin_indep_eq_lem (fun i => (X₀ i).map φ)) →
          ∀ i, c * (X i).map φ ∈ lin_indep_eq_lem (fun i => (X₀ i).map φ) := by
  have hunit : ∃ i, IsUnit (x i) := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hx0
    exact ⟨i, isUnit_iff_ne_zero.2 hi⟩
  have h_le_hyp_9768 : IsUnit (((δ + 2).factorial : ℕ) : F) :=
    isUnit_iff_ne_zero.2 (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _))
  obtain ⟨M, c, X₀, h_step_hyp_480, hpos⟩ := position δ F G x hG polynomial_rings_eq_of_mvpoly_poly_lem_560 hx hunit h_le_hyp_9768
  have hG₀ := hpos.1
  obtain ⟨ρ₀, hb₀⟩ := hpos.2.2.2.2.2
  obtain ⟨-, ρ, hb⟩ := ((val_fld_926 δ F _ hG₀).2 _ X₀ ρ₀ hb₀).2.2.2.1 M c G rfl
  rw [h_step_hyp_480] at hb
  refine ⟨_, X₀, _, ρ, fun i => (M⁻¹ : GL (Fin 3) F).1 0 i, hpos, hb, ?_, ?_, ?_⟩
  · rw [← h_step_hyp_480]
    change ((M⁻¹ : GL (Fin 3) F).1 *ᵥ (M.1 *ᵥ ![0, 1, 0])) 0 = 0
    rw [mulVec_mulVec, Units.inv_mul, one_mulVec]
    simp
  · simp_rw [polynomial_rings_eq_lem_646]
    change (((M⁻¹ : GL (Fin 3) F).1.map (algebraMap F F⸨X⸩)) *ᵥ (M.1.map (algebraMap F F⸨X⸩) *ᵥ X₀)) 0 ≠ 0
    rw [mulVec_mulVec, ← Matrix.map_mul, Units.inv_mul, Matrix.map_one _ (map_zero _) (map_one _), one_mulVec,
      hpos.2.2.2.1]
    exact HahnSeries.single_ne_zero one_ne_zero
  · intro E _ φ
    have hX : (fun i => ((M.1.map (algebraMap F F⸨X⸩) *ᵥ X₀) i).map φ) =
        ((M.1.map φ).map (algebraMap E E⸨X⸩)) *ᵥ fun j => (X₀ j).map φ := funext (polynomial_rings_eq_of_matrix_lem_2 φ M.1 X₀)
    rw [hX]
    have h_eq_hyp_5304 := polynomial_rings_eq_lem_5742 val_fld_926 hpos φ
    obtain ⟨h_mem_hyp_380, h_eq_hyp_6258⟩ := h_eq_hyp_5304.2.2.2.2.2
    rw [mvpoly_poly_eq_of_matrix_lem_30] at h_eq_hyp_6258 h_eq_hyp_5304
    have hM : (Matrix.GeneralLinearGroup.map φ M).1 = M.1.map φ := rfl
    have hc : ((Units.map (φ : F →* E) c : Eˣ) : E) = φ c := rfl
    have sumDef_264 : C (φ c) * aeval ((M.1.map φ).map C *ᵥ MvPolynomial.X) (map φ G) =
        C ((Units.map (φ : F →* E) c : Eˣ) : E) *
          aeval ((Matrix.GeneralLinearGroup.map φ M).1.map C *ᵥ MvPolynomial.X) (map φ G) := by
      rw [hM, hc]
    have hreg := (((val_fld_926 δ E _ h_eq_hyp_5304.1).2 _ _ h_mem_hyp_380 h_eq_hyp_6258).2.2.2.1 (Matrix.GeneralLinearGroup.map φ M)
      (Units.map (φ : F →* E) c) (map φ G) sumDef_264).1
    rw [hM] at hreg
    refine ⟨hreg, ?_⟩
    intro c' hc' i
    rw [polynomial_rings_eq_of_matrix_lem_2 φ M.1 X₀ i]
    exact polynomial_rings_mem_of_matrix_lem_8 (lin_indep_eq_lem fun j => (X₀ j).map φ) (M.1.map φ) (fun j => (X₀ j).map φ) c' hc' i

theorem polynomial_rings_eq_lem_2698 (val_fld_926 : PolynomialRingsNs634) (val_fld_38 : PlaneModel) (val_fld_716 : IsWittSubspaceExistsPred34)
    {δ : ℕ} {O : Type} [CommRing O] [IsDomain O] [IsLocalRing O] {G₀ : PolynomialRingsNs232 O} {X₀ : Fin 3 → O⸨X⸩}
    (h : IsCoeffExistsPred28 δ G₀ X₀) :
    ∃ D : CoreArithmeticNs2430 O (genus δ), D.CoreArithmeticModelNs ∧ D.CoreArithmeticNs946 (fun _ : Unit => 1) ∧
      ∀ (R' : Type) [CommRing R'] [IsDomain R'] (φ : O →+* R'), (D.map φ).ring = lin_indep_eq_lem fun i => (X₀ i).map φ := by
  obtain ⟨D, hD, h_eq_hyp_6194⟩ := val_fld_38 δ O G₀ X₀ h
  refine ⟨D, hD, ?_, h_eq_hyp_6194⟩
  intro L _ _ ρ
  rw [h_eq_hyp_6194 L ρ]
  simp only [map_one, ne_eq, one_ne_zero, not_false_eq_true, exists_const, true_iff]
  exact (val_fld_716 δ L _ _ (polynomial_rings_eq_lem_5742 val_fld_926 h ρ)).1 ‹_›

theorem polynomial_rings_prop_lem_120 (cells : ConvexMeasureNs20) (val_fld_926 : PolynomialRingsNs634) (val_fld_38 : PlaneModel)
    (val_fld_716 : IsWittSubspaceExistsPred34) (val_fld_1270 : MatrixLinearNs148) {δ : ℕ} (hδ : 3 ≤ δ) {F : Type} [Field F] [CharZero F]
    {G₀ : PolynomialRingsNs232 F} {X₀ : Fin 3 → F⸨X⸩} (h : IsCoeffExistsPred28 δ G₀ X₀) : IsPointedCurve (genus δ) (lin_indep_eq_lem X₀) := by
  obtain ⟨D, hD, hdisc, h_eq_hyp_6194⟩ := polynomial_rings_eq_lem_2698 val_fld_926 val_fld_38 val_fld_716 h
  have coreArithmeticDef_2274 : D.map (RingHom.id F) = D := by
    cases D
    simp only [CoreArithmeticNs2430.map, matrix_eq_lem_1152]
  have h_le_hyp_5952 : D.ring = lin_indep_eq_lem X₀ := by
    have := h_eq_hyp_6194 F (RingHom.id F)
    simpa only [coreArithmeticDef_2274, matrix_eq_lem_1152] using this
  have hg : 0 < genus δ := by
    unfold genus
    exact Nat.choose_pos (by omega)
  have h_step_hyp_47216 : IsUnit (small (genus δ) : F) := by
    unfold small
    exact isUnit_iff_ne_zero.2 (Nat.cast_ne_zero.2 (Nat.factorial_pos _).ne')
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 := val_fld_1270 F (genus δ) D hg h_step_hyp_47216 hD hdisc
  rw [h_le_hyp_5952] at polynomial_rings_eq_of_mvpoly_poly_lem_560
  obtain ⟨h_step_hyp_30152, val_fld_2332, -⟩ := (cells.core_arithmetic_eq_lem_24118.val_fld_5536 F (genus δ) (lin_indep_eq_lem X₀)).2 D hD h_le_hyp_5952
  exact ⟨polynomial_rings_eq_of_mvpoly_poly_lem_560, h_step_hyp_30152, val_fld_2332⟩

end Arithmetic2.MilnorWood.PolynomialRingsNs482.PolynomialRingsNs584
