import Proofs.CoreArithmetic.DCoreArithmeticStruct316
import Proofs.ArtinGalois.ArtinGaloisNs188MatrixEq1402
import Proofs.PolynomialRings.PolynomialRingsNs226MvpolyPolyExists
import Proofs.MatrixLinear.MatrixLinearNs648Ext
set_option autoImplicit false

namespace ProjectiveVarieties.D
open MvPolynomial ProjectiveVarieties.B

theorem ArtinGaloisNs2546.computable_abs_exists_lem {A Q Z : Type} [CommRing A] [CommRing Q] [CommRing Z] (α : A →+* Q) (β : A →+* Z) (hk : ∀ g, α g = 0 → β g = 0) :
    ∃ (B : Subring Q) (s : B →+* Z), ∀ g, ∃ h : α g ∈ B, s ⟨_, h⟩ = β g :=
  ⟨α.range, α.rangeRestrict.liftOfSurjective α.rangeRestrict_surjective ⟨β, fun g m => hk g (congrArg Subtype.val m)⟩, fun g => ⟨⟨g, rfl⟩,
    α.rangeRestrict.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv α.rangeRestrict_surjective) _ g⟩⟩

theorem ArtinGaloisNs2546.core_arithmetic_eq_lem_236 {E ι : Type} [Field E] [CharZero E] {y : ι → E} (top : IntermediateField.adjoin ℚ (Set.range y) = ⊤) {T : Set E}
    (artinGaloisDef_540 : T.Finite) : ∃ u : MvPolynomial ι ℚ, aeval y u ≠ 0 ∧ ∀ (K : Type) [Field K] [CharZero K] (y' : ι → K), ConvexMeasureNs1308 y y' → aeval y' u ≠ 0 →
      ∃ (A : Subring E) (φ : A →+* K), T ⊆ A ∧ ∀ P : MvPolynomial ι ℚ, ∃ h : aeval y P ∈ A, φ ⟨_, h⟩ = aeval y' P := by
  have := artinGaloisDef_540.fintype
  obtain ⟨u, a, u0, ha⟩ := ArtinGaloisNs188.den top (Subtype.val : T → E)
  refine ⟨u, u0, fun K _ _ y' s n => ?_⟩
  obtain ⟨Y, IsPolynomialRingsExistsPred146, rfl⟩ : ∃ Y : Option ι → E, aeval y u * Y none = 1 ∧ Y ∘ some = y :=
    ⟨fun o => o.elim (aeval y u)⁻¹ y, mul_inv_cancel₀ u0, rfl⟩
  obtain ⟨Y', MatrixLinearNs1718, rfl⟩ : ∃ Y : Option ι → K, aeval y' u * Y none = 1 ∧ Y ∘ some = y' :=
    ⟨fun o => o.elim (aeval y' u)⁻¹ y', mul_inv_cancel₀ n, rfl⟩
  obtain ⟨A, φ, h⟩ := ArtinGaloisNs2546.computable_abs_exists_lem (aeval Y : _ →ₐ[ℚ] E).toRingHom (aeval Y' : _ →ₐ[ℚ] K).toRingHom (ArtinGaloisNs188.core_arithmetic_eq_lem_236 u s IsPolynomialRingsExistsPred146 MatrixLinearNs1718)
  refine ⟨A, φ, fun z m => ?_, fun P => ?_⟩
  · have : aeval Y (rename some (a ⟨z, m⟩) * X none) ∈ A := (h _).1
    rwa [map_mul, aeval_rename, aeval_X, ← ha, mul_assoc, IsPolynomialRingsExistsPred146, mul_one] at this
  · rw [← aeval_rename, ← aeval_rename]
    exact h _

theorem ArtinGaloisNs2546.mvpoly_poly_ideal_mem_lem_2 {E ι κ : Type} [Field E] [CharZero E] [Finite κ] {y : ι → E} (top : IntermediateField.adjoin ℚ (Set.range y) = ⊤)
    (z : κ → AlgebraicClosure E) : ∃ u : MvPolynomial ι ℚ, aeval y u ≠ 0 ∧ ∀ (K L : Type) [Field K] [CharZero K] [Field L] [IsAlgClosed L]
      (f : K →+* L) (y' : ι → K), ConvexMeasureNs1308 y y' → aeval y' u ≠ 0 → ∃ (A : Subring (AlgebraicClosure E)) (ψ : A →+* L), (∀ i, z i ∈ A) ∧
        ∀ P : MvPolynomial ι ℚ, ∃ h : algebraMap E (AlgebraicClosure E) (aeval y P) ∈ A, ψ ⟨_, h⟩ = f (aeval y' P) := by
  obtain ⟨T, artinGaloisDef_540, hT⟩ := MatrixLinearNs648.spec z
  obtain ⟨u, u0, h⟩ := ArtinGaloisNs2546.core_arithmetic_eq_lem_236 top artinGaloisDef_540
  refine ⟨u, u0, fun K L _ _ _ _ f y' s n => ?_⟩
  obtain ⟨A, φ, a, b⟩ := h K y' s n
  obtain ⟨w, hw⟩ := hT A A.subtype A.subtype_injective (fun t m => ⟨⟨t, a m⟩, rfl⟩) L (f.comp φ)
  obtain ⟨B, ψ, c⟩ := ArtinGaloisNs2546.computable_abs_exists_lem (eval₂Hom ((algebraMap E (AlgebraicClosure E)).comp A.subtype) z) (eval₂Hom (f.comp φ) w) hw
  refine ⟨B, ψ, fun i => ?_, fun P => ?_⟩
  · have := (c (X i)).1
    rwa [eval₂Hom_X'] at this
  · obtain ⟨m, e⟩ := b P
    have := c (C ⟨_, m⟩)
    rw [eval₂Hom_C, eval₂Hom_C] at this
    exact this.imp fun _ t => t.trans (congrArg f e)

theorem ArtinGaloisNs2546.val_mem_lem {K L ι : Type} [Field K] [CharZero K] [Field L] [CharZero L] (f : K →+* L) (v : ι → K) :
    (aeval fun a => f (v a) : MvPolynomial ι ℚ →ₐ[ℚ] L).toRingHom = f.comp (aeval v : MvPolynomial ι ℚ →ₐ[ℚ] K).toRingHom :=
  ringHom_ext' (Subsingleton.elim _ _) fun a => by simp

theorem artin_galois_eq_lem_2604 : CoreArithmeticStruct100 → IsMvpolyPolyExistsPred198 := by
  intro o N n d E J ι _ _ _ _ y G top hom p τ u₀ w R' _ _ x hw convexMeasureDef_464 tr polynomial_rings_prop_lem_664
  obtain ⟨t, χ, t1, t2, matrix_linear_le_lem_2088⟩ := o.ideal_det_eq_lem_2 n p _ R' _ tr polynomial_rings_prop_lem_664
  obtain ⟨T, artinGaloisDef_540, hT⟩ := o.val_fld_30 N n d _ R' J _ x t _ (fun j => ((hom j).map _).map _) convexMeasureDef_464 t1 matrix_linear_le_lem_2088
  obtain ⟨β, hβ⟩ := ne_zero_iff.1 t2
  have := artinGaloisDef_540.to_subtype
  obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := (IsUnit.mk0 _ hβ).exists_right_inv
  obtain ⟨u, u0, h⟩ := ArtinGaloisNs2546.mvpoly_poly_ideal_mem_lem_2 (κ := Fin p ⊕ Option T) top (Sum.elim (fun a => algebraMap E _ (τ a)) fun a => a.elim v Subtype.val)
  refine ⟨u, χ, u0, fun F _ _ y' hy' n0 ⟨_, R, _, _, x₁, g1, matrixLinearDef_936, g2, _⟩ => ?_⟩
  rw [map_mul] at n0
  obtain ⟨A, ψ, matrix_linear_ne_zero_lem_350, hP⟩ := h F (AlgebraicClosure F) (algebraMap F _) y' hy' (left_ne_zero_of_mul n0)
  obtain ⟨μ, ν, e1, e2, matrix_linear_eq_lem_9940, matrix_linear_eq_lem_662⟩ := PolynomialRingsNs226.mvpoly_poly_exists_lem_262 (algebraMap E (AlgebraicClosure E)) (algebraMap F (AlgebraicClosure F)) ψ hw
    (right_ne_zero_of_mul n0) (fun a => matrix_linear_ne_zero_lem_350 (.inl a)) hP
  obtain ⟨⟨R₂, _, _, j, matrix_det_prod_eq_lem_42⟩, up⟩ := (o.val_fld_4734 N d F R J _ x₁ (fun j => (hom j).map _) g1).2.2.2 _ (algebraMap F (AlgebraicClosure F))
  have coreArithmeticDef_2204 := (up R₂ j g2 matrix_det_prod_eq_lem_42).1
  have matrix_linear_eq_lem_8308 : complexAnalyticDef_134 ψ (complexAnalyticDef_134 μ G) = complexAnalyticDef_134 (algebraMap F (AlgebraicClosure F)) (convex_measure_eq_lem_120 G y') := _root_.funext fun i =>
    (map_map μ ψ _).trans ((congrArg (map · (G i)) e2).trans (map_map _ _ _).symm)
  have core_arithmetic_eq_lem_18972 : map A.subtype (map ν χ) = _ := (map_map ν A.subtype χ).trans (congrArg (map · χ) matrix_linear_eq_lem_9940)
  obtain ⟨t', mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := hT A (complexAnalyticDef_134 μ G) (map ν χ) _ R₂ ψ _ (fun z m => matrix_linear_ne_zero_lem_350 (.inr (some ⟨z, m⟩))) (_root_.funext fun i =>
    (map_map μ A.subtype _).trans ((congrArg (map · (G i)) e1).trans (map_map _ _ _).symm)) core_arithmetic_eq_lem_18972 (matrix_linear_eq_lem_8308.symm ▸ coreArithmeticDef_2204)
  have polynomial_rings_eq_lem_3516 : map ψ (map ν χ) ≠ 0 := ne_zero_iff.2 ⟨β, by
    rw [← core_arithmetic_eq_lem_18972, coeff_map] at core_arithmetic_eq_lem_15176
    rw [coeff_map]
    exact left_ne_zero_of_mul_eq_one ((map_mul ψ _ ⟨v, matrix_linear_ne_zero_lem_350 (.inr none)⟩).symm.trans ((congrArg ψ (Subtype.ext core_arithmetic_eq_lem_15176)).trans (map_one ψ)))⟩
  rw [map_map, matrix_linear_eq_lem_662.trans (ArtinGaloisNs2546.val_mem_lem _ _), ← map_map] at polynomial_rings_eq_lem_4406 polynomial_rings_eq_lem_3516
  have artin_galois_prop_of_ideal_lem_22 : BirationalCase.IsFunctionField (IsAbsExistsPred10 (gen (complexAnalyticDef_134 (algebraMap F (AlgebraicClosure F)) (convex_measure_eq_lem_120 G y')))) (j ∘ x₁) := ⟨coreArithmeticDef_2204.1.2, coreArithmeticDef_2204.2⟩
  rw [((o.gen N F _ (convex_measure_eq_lem_120 G y')).2.2.2 _ _).1, (o.field N F _ _).2.1] at artin_galois_prop_of_ideal_lem_22
  exact ⟨fun z => polynomial_rings_eq_lem_3516 ((congrArg _ z).trans (map_zero _)), R₂, inferInstance, inferInstance, _, t', artin_galois_prop_of_ideal_lem_22, matrix_det_prod_eq_lem_42.2.2.trans matrixLinearDef_936, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩

end ProjectiveVarieties.D
