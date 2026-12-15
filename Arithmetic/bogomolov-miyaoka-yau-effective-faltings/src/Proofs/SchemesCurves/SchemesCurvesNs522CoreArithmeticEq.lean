import Proofs.SchemesCurves.SchemesCurvesNs522Mul

noncomputable section
namespace Arithmetic2.CoreArithmeticNs50.SchemesCurvesNs522
open CategoryTheory AlgebraicGeometry Module IntermediateField KaehlerDifferential
open SmoothCurve SmoothCurve.AbelianHeightsStateNs SmoothCurve.SchemesCurvesNs12
open SchemesCurvesNs772

namespace SchemesCurvesNs242

theorem core_arithmetic_eq_of_log_prime_lem {X : Scheme.{0}} [IsIntegral X] {K : Type} [Field K] {C : SmoothCurve K} (i : C.X ⟶ X) (x : C.CoreArithmeticNs62)
    {O : ValuationSubring C.field} (hO : O.toSubring = localRing x.polynomial_rings_prop_lem_22) {n' : ℕ} {s : Fin n' → X.functionField}
    {a : Fin n' → K} {A A₀ : Fin n' → C.field} (ha : IsImage (x.1 ≫ i) s a) (h₀ : IsImage (schemeDef_124 C.X ≫ i) s A₀)
    (c : C.field) (hc : ∀ j, A₀ j = c * A j) : IsPrimeExistsPred196 O A a := by
  obtain ⟨a0, u, hu⟩ := ha
  have ex : ∀ j, ∃ α : C.field, Value2 (schemeDef_124 C.X ≫ i) (u * s j) α ∧ Value2 x.1 α (a j) := fun j => by
    have e : sum_eq_lem_44 (x.1 ≫ i) = i x.polynomial_rings_prop_lem_22 := Scheme.Hom.comp_apply _ _ _
    have m : u * s j ∈ localRing (i x.polynomial_rings_prop_lem_22) := e ▸ convex_measure_mem_lem_12 (q := x.1 ≫ i) (hu j)
    obtain ⟨α, h1, -, -, h2⟩ := (core_arithmetic_eq_lem_13762.val_fld_3546 C.X X i).2 x.polynomial_rings_prop_lem_22 _ m
    exact ⟨α, h1, (h2 K x.1 _ rfl).1 (hu j)⟩
  choose α hα core_arithmetic_eq_lem_15176 using ex
  obtain ⟨j₀, hj⟩ := Function.ne_iff.1 a0
  have n : α j₀ ≠ 0 := ((mvpoly_poly_iff_lem (core_arithmetic_eq_lem_15176 j₀)).1 hj).1
  obtain ⟨l, hl⟩ := (core_arithmetic_eq_lem_13762.val_fld_2616 X C.field n' _ s).2 A₀ α h₀ ⟨Function.ne_iff.2 ⟨j₀, n⟩, u, hα⟩
  refine ⟨a0, l.1 * c, fun j => ?_⟩
  have e : l.1 * c * A j = α j := by rw [hl, mul_assoc, ← hc, Pi.smul_apply, Units.smul_def, smul_eq_mul]
  rw [e]
  exact ((core_arithmetic_eq_lem_13762.polynomial_rings_le_lem_78 K C _ O hO).1 _).1 (((core_arithmetic_eq_lem_13762.val_fld_1456 K C).2.2 x _ _).1 (core_arithmetic_eq_lem_15176 j))

theorem fourCycleEndpoints {K L : Type} [Field K] [Field L] [Algebra K L] {Φ : CoreArithmeticStruct470} {d : Derivation K L L} (S : SchemesCurvesNs40 Φ d) :
    (∃ A₀ c, IsImage S.q Φ.s A₀ ∧ ∀ i, A₀ i = c * S.A i) ∧ ∃ B₀ c, IsImage S.q Φ.r B₀ ∧ ∀ j, B₀ j = c * S.B j := by
  obtain ⟨f, hf, e, he, norm_sum_le_lem_4⟩ := S.smooth
  obtain ⟨u, hs, hr⟩ := Φ.presentation (sum_eq_lem_44 S.q)
  obtain ⟨α, hα, i₀, hi⟩ := matrixDef_10 hs
  obtain ⟨β, hβ, j₀, hj⟩ := matrixDef_10 hr
  obtain ⟨f', hf'⟩ := ex hf
  obtain ⟨e', matrix_linear_eq_zero_lem_1192⟩ := ex norm_sum_le_lem_4.2.1
  have det_eq_lem_344 := ((SchemesCurvesNs314 core_arithmetic_eq_lem_13762 Φ.toAbelianHeightsNs544).2.2 _).2.2 S.off
  obtain ⟨g', hg'⟩ := ex det_eq_lem_344.2.1
  have e0 := (mvpoly_poly_iff_lem matrix_linear_eq_zero_lem_1192).2 norm_sum_le_lem_4
  have matrixLinearDef_936 := (mvpoly_poly_iff_lem hg').2 det_eq_lem_344
  have key : ∀ i j, S.A i * ((e' * g') ^ Φ.k * β j) = d f' ^ Φ.k * α i * S.B j := fun i j => by
    refine S.cross u f _ f' _ _ i j he hf' (hα i) ?_
    convert mul (pow (mul matrix_linear_eq_zero_lem_1192 hg') Φ.k) (hβ j) using 1
    have := det_eq_lem_344.1
    simp only [AbelianHeightsNs544.log_eq_lem_2, mul_pow, div_pow]
    field_simp
  obtain ⟨i₁, hi₁⟩ := Function.ne_iff.1 S.val_fld_2588
  replace hi₁ : S.A i₁ ≠ 0 := hi₁
  have n : d f' ^ Φ.k * α i₁ * S.B j₀ ≠ 0 :=
    key i₁ j₀ ▸ mul_ne_zero hi₁ (mul_ne_zero (pow_ne_zero _ (mul_ne_zero e0 matrixLinearDef_936)) hj)
  have n1 := left_ne_zero_of_mul (left_ne_zero_of_mul n)
  have polynomial_rings_not_lem_24 := right_ne_zero_of_mul n
  refine ⟨⟨α, (e' * g') ^ Φ.k * β j₀ / (d f' ^ Φ.k * S.B j₀), ⟨Function.ne_iff.2 ⟨i₀, hi⟩, u, hα⟩, fun i => ?_⟩,
    β, d f' ^ Φ.k * α i₁ / (S.A i₁ * (e' * g') ^ Φ.k), ⟨Function.ne_iff.2 ⟨j₀, hj⟩, _, hβ⟩, fun j => ?_⟩
  · rw [div_mul_eq_mul_div, eq_div_iff (mul_ne_zero n1 polynomial_rings_not_lem_24)]
    linear_combination (key i j₀).symm
  · rw [div_mul_eq_mul_div, eq_div_iff (mul_ne_zero hi₁ (pow_ne_zero _ (mul_ne_zero e0 matrixLinearDef_936)))]
    linear_combination key i₁ j

end SchemesCurvesNs242
open SchemesCurvesNs242

theorem schemes_curves_eq_lem_2922 (_h : SchemesCurvesStruct20) : IsSchemesCurvesEqPred2 := by
  intro Φ K _ _ φ x d S O a b hq hO ha hb
  obtain ⟨⟨A₀, c, h1, h2⟩, B₀, c', h3, h4⟩ := fourCycleEndpoints S
  rw [hq] at h1 h3
  exact ⟨core_arithmetic_eq_of_log_prime_lem φ.i x hO ha h1 c h2, core_arithmetic_eq_of_log_prime_lem φ.i x hO hb h3 c' h4⟩

end Arithmetic2.CoreArithmeticNs50.SchemesCurvesNs522
