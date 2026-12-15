import Proofs.PolynomialRings.AbelianSettingPolynomialRingsIff
import Proofs.ArtinGalois.AbelianSettingPolynomialRingsEq
import Proofs.MatrixLinear.AbelianSettingPolynomialRingsEqPart2
import Proofs.MatrixLinear.AbelianSettingPolynomialRingsEq

namespace AbelianSetting

open CategoryTheory AlgebraicGeometry MonObj NumberField Module MvPolynomial Corollaries.LogCotangent

namespace MatrixLinearNs2172

variable {K : Ground} {A : AbelianVariety K} {r n : ℕ} {c : A.WittSubspaceNs1084 (r + 1)}
  {ρ : Fin n → MvPolynomial (Fin (r + 1)) K} {ω : PolynomialRingsNs1216 ρ} {G : ω.PolynomialRingsNs1508}
  {f : Additive (A.CoreArithmeticNs62 (algebraMap K Algebraic2)) ≃+ G.CoreArithmeticNs62 Algebraic2}

theorem artin_galois_eq_lem_10544 (hρ : Homogeneous2 ρ) (hΛ : ∀ b, ω.Λ b = ∅) {MvpolyPolyStruct378 : Type} [Field MvpolyPolyStruct378] [Algebra K MvpolyPolyStruct378]
    {o : Fin (r + 1)} {ξ : Fin (r + 1) → MvpolyPolyStruct378} (h_step_hyp_59752 : ξ o = 1) (h_step_hyp_7446 : ∀ i, aeval ξ (ρ i) = 0)
    (hadj : IntermediateField.adjoin K (Set.range ξ) = ⊤)
    (h_mem_hyp_992 : ∀ (q : MvPolynomial (Fin (r + 1)) K) (m : ℕ), q.IsHomogeneous m →
      (aeval ξ q = 0 ↔ ∀ y : Fin (r + 1) → Algebraic2, MatrixLinearNs134 ρ y → aeval y q = 0)) :
    ω.IsMvpolyPolyEqZeroPred o ξ := by
  refine ⟨⟨hΛ o, h_step_hyp_59752, h_step_hyp_7446⟩, hadj, fun L _ _ P q m hq h0 => ?_⟩
  obtain ⟨o', x, hx, hPx⟩ := PolynomialRingsNs1216.CoreArithmeticNs62.polynomial_rings_exists_lem_808 hρ P
  have hxq : aeval x q = 0 := by
    refine polynomial_rings_eq_zero_of_mvpoly_poly_lem_194 (E := Algebraic2) (Set.range ρ ∪ {X o' - 1}) x ?_ q fun y hy => ?_
    · rintro _ (⟨i, rfl⟩ | h)
      · exact hx.2.2 i
      · rw [Set.mem_singleton_iff.1 h, map_sub, aeval_X, hx.2.1, map_one, sub_self]
    · have hyo : y o' = 1 := by
        have := hy (X o' - 1) (.inr rfl)
        rwa [map_sub, aeval_X, map_one, sub_eq_zero] at this
      refine (h_mem_hyp_992 q m hq).1 h0 y ⟨fun h => ?_, fun i => hy _ (.inl ⟨i, rfl⟩)⟩
      simp [h] at hyo
  obtain ⟨u, -, hu⟩ := hPx.artin_galois_ne_zero_lem_280 (PolynomialRingsNs1216.CoreArithmeticNs62.polynomial_rings_ne_zero_lem_292 P)
  rw [hu, polynomial_rings_eq_of_mvpoly_poly_lem_662 hq, hxq, mul_zero]

end MatrixLinearNs2172

open SchemesCurvesNs818 MatrixLinearNs2172 in
theorem witt_subspace_eq_lem_3346 : MatrixLinearNs2172 := by
  intro val_fld_2044 presentation core_arithmetic_eq_lem_16682 artin_galois_exists_lem_614 core_arithmetic_eq_lem_20108 K _ A r c s e hs coeff_ne_zero_of_val_lem h_step_hyp_26672 ε hε
  obtain ⟨n, ρ, ω, G, f, hρ, span, closed, hΛ, hf⟩ := polynomial_rings_prop_of_mvpoly_poly_lem_454 val_fld_2044 presentation c
  have hirr := polynomial_rings_prop_lem_1138 core_arithmetic_eq_lem_16682 hρ hΛ hf
  obtain ⟨MvpolyPolyStruct378, _, _, o, ξ, h_step_hyp_59752, h_step_hyp_7446, hadj, hξ⟩ := mvpoly_poly_eq_zero_lem_108 (E := Algebraic2) hρ hirr
  have h_mem_hyp_992 : ∀ (q : MvPolynomial (Fin (r + 1)) K) (m : ℕ), q.IsHomogeneous m →
      (aeval ξ q = 0 ↔ ∀ y : Fin (r + 1) → Algebraic2, MatrixLinearNs134 ρ y → aeval y q = 0) :=
    fun q m hq => artin_galois_eq_zero_of_mvpoly_poly_lem_80 hρ hirr h_step_hyp_59752 hξ hq
  have hgen := artin_galois_eq_lem_10544 (ω := ω) hρ hΛ h_step_hyp_59752 h_step_hyp_7446 hadj h_mem_hyp_992
  have matrix_linear_eq_lem_10524 := polynomial_rings_iff_lem_156 hρ hΛ hf
  have h_ne_zero_hyp_1376 : aeval ξ s ≠ 0 := by
    obtain ⟨P, y, hy, hsy⟩ := coeff_ne_zero_of_val_lem
    exact fun h => hsy ((h_mem_hyp_992 s e hs).1 h y ((matrix_linear_eq_lem_10524 y).1 ⟨P, hy⟩))
  have h_step_hyp_15110 : ω.CombinatoricsGraphNs10 ξ s := fun b _ hb => matrix_linear_prop_of_mvpoly_poly_lem_4 hρ (hξ b hb) hs fun g m hg hgs j => by
    obtain ⟨t, ht⟩ := h_step_hyp_26672 g m hg (fun P y hy hsy => hgs y ((matrix_linear_eq_lem_10524 y).1 ⟨P, hy⟩) hsy) j
    exact ⟨t, fun y hy h_step_hyp_59288 => by obtain ⟨P, hP⟩ := (matrix_linear_eq_lem_10524 y).2 hy; exact ht P y hP h_step_hyp_59288⟩
  have h_eq_hyp_1240 := artin_galois_exists_lem_614 K r (Fin n) ρ hρ ω G span closed MvpolyPolyStruct378 o ξ hgen hΛ Unit (fun _ => s) (fun _ => ⟨e, hs⟩)
    ⟨(), h_ne_zero_hyp_1376⟩
  obtain ⟨q, m, A₀, B₀, hq, h_eq_hyp_4006, h⟩ := core_arithmetic_eq_lem_20108 K r (Fin n) ρ hρ ω G span closed MvpolyPolyStruct378 o ξ hgen s e hs h_step_hyp_15110 h_eq_hyp_1240 ε hε
  obtain ⟨Z, IsConvexMeasureExistsPred82, h_step_hyp_58618⟩ := (core_arithmetic_eq_lem_16682 K A r c).1 q m hq
  refine ⟨Z, B₀, IsConvexMeasureExistsPred82, fun h_step_hyp_21332 => h_eq_hyp_4006 ((h_mem_hyp_992 q m hq).2 fun y hy => ?_), fun F _ h_le_hyp_5402 P z hz => ?_⟩
  · obtain ⟨P, hP⟩ := (matrix_linear_eq_lem_10524 y).2 hy
    exact (h_step_hyp_58618 P y hP).1 (h_step_hyp_21332 ▸ Set.subset_univ _)
  letI : Algebra K F := (IntermediateField.inclusion h_le_hyp_5402).toRingHom.toAlgebra
  haveI : IsScalarTower K F Algebraic2 := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsAlgClosure F Algebraic2 := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := ℚ) F⟩
  rcases h F Algebraic2 z (f (.ofMul P)) ((hf P _).2 hz) with ⟨H, hH, hb⟩ | hz'
  · refine .inl ⟨matrixLinearDef_40 f H, ?_, fun b hb' => ?_⟩
    · exact Infinite.of_injective (β := H) (fun h => ⟨(f.symm h.1).toMul, by simp [schemes_curves_iff_of_ideal_scheme_lem_32, h.2]⟩)
        fun h h' e => Subtype.ext (f.symm.injective (by simpa using congrArg (fun x => Additive.ofMul x.1) e))
    · have hPb := hb _ ((schemes_curves_iff_of_ideal_scheme_lem_32 f H b).1 hb')
      rw [← map_add, ← ofMul_mul] at hPb
      exact (h_step_hyp_58618 _ _ ((hf _ _).1 (PolynomialRingsNs1216.CoreArithmeticNs62.polynomial_rings_ne_zero_lem_292 _))).2 (hPb ())
  · rw [schemes_curves_eq_zero_lem_146 hΛ, mul_zero, add_zero] at hz'
    exact .inr hz'

end AbelianSetting
