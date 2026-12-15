import Proofs.SchemesCurves.SchemesCurvesNs522CoreArithmeticEqPart2
import Proofs.SchemesCurves.SchemesCurvesNs522PolynomialRingsIff

noncomputable section
namespace Arithmetic2.CoreArithmeticNs50.SchemesCurvesNs522
open CategoryTheory AlgebraicGeometry Module IntermediateField Filter KaehlerDifferential
open SmoothCurve SmoothCurve.AbelianHeightsStateNs SmoothCurve.SchemesCurvesNs12

namespace SchemesCurvesNs824
open SchemesCurvesNs528

theorem matrixDef_10 {Φ : CoreArithmeticStruct470} {y : Φ.X} (h : Φ.IsSchemesCurvesExistsPred2 y) (h' : y ∉ Set.range Φ.z) : ∃ u f g : Φ.K,
    D (Base Φ.π) Φ.K f = g • Φ.θ ∧ f ∈ localRing y ∧ IsFrame y Φ.s u ∧ IsFrame y Φ.r (u * g ^ Φ.k) := by
  obtain ⟨f, m, e, s, val_exists_lem_42⟩ := h
  obtain ⟨u, u1, core_arithmetic_eq_lem_20322, j, wittMvpolyPolyDef_84⟩ := Φ.presentation y
  have core_arithmetic_eq_lem_4108 := ((SchemesCurvesNs314 core_arithmetic_eq_lem_13762 Φ.toAbelianHeightsNs544).2.2 _).2.2 h'
  have un := schemes_curves_eq_lem_1120 val_exists_lem_42 core_arithmetic_eq_lem_4108
  have up : IsUnitAt y ((e * Φ.f y) ^ Φ.k) :=
    ⟨pow_ne_zero _ un.1, pow_mem un.2.1 _, inv_pow (e * Φ.f y) Φ.k ▸ pow_mem un.2.2 _⟩
  have eq : ∀ j, u * (e * Φ.c y) ^ Φ.k * Φ.r j = (e * Φ.f y) ^ Φ.k * (u * Φ.log_eq_lem_2 y ^ Φ.k * Φ.r j) := fun j => by
    have := core_arithmetic_eq_lem_4108.1
    simp only [AbelianHeightsNs544.log_eq_lem_2, mul_pow, div_pow]
    field_simp
  exact ⟨u, f, _, s, m, u1, fun j => eq j ▸ mul_mem up.2.1 (core_arithmetic_eq_lem_20322 j), j, eq j ▸ schemes_curves_eq_lem_1120 up wittMvpolyPolyDef_84⟩

end SchemesCurvesNs824

open SchemesCurvesNs528 in
theorem schemes_curves_eq_lem_2134 (_ : SchemesCurvesStruct74) : PolynomialRingsNs70 := by
  intro K Ω _ _ _ _ Φ δ S L d μ core_arithmetic_eq_lem_15176 hd
  obtain ⟨tensor_liouville_eq_lem, fa⟩ := schemes_curves_eq_lem_482 core_arithmetic_eq_lem_13762 L Ω (algebraMap L Ω)
  obtain ⟨q, hq⟩ := fa _ S.q fun w v => ⟨⟨w, core_arithmetic_eq_lem_15176 v⟩, rfl⟩
  obtain ⟨un, polynomial_rings_eq_lem_1228⟩ := (core_arithmetic_eq_lem_13762.val_fld_1774 _ _ q).2.2 Ω (algebraMap L Ω)
  rw [hq] at un polynomial_rings_eq_lem_1228
  have up : ∀ {f z}, Value2 q f z → Value2 S.q f z := fun v => (polynomial_rings_eq_lem_1228 _ _).2 ⟨_, v, rfl⟩
  obtain ⟨u, f, g, s, m, ⟨a1, i, a2⟩, mvpoly_poly_eq_lem_1986, j, polynomial_rings_eq_lem_4406⟩ := SchemesCurvesNs824.matrixDef_10 (un ▸ S.smooth) (un ▸ S.off)
  choose a ha using fun i => ex (a1 i)
  choose b hb using fun i => ex (mvpoly_poly_eq_lem_1986 i)
  obtain ⟨x, hx⟩ := ex m
  have a0 : (a i : Ω) ≠ 0 := by simpa using (mvpoly_poly_iff_lem (ha i)).2 a2
  have matrix_linear_eq_lem_4104 : (b j : Ω) ≠ 0 := by simpa using (mvpoly_poly_iff_lem (hb j)).2 polynomial_rings_eq_lem_4406
  have cr := fun i j => S.cross u f g _ _ _ i j s (up hx) (up (ha i)) (up (hb j))
  have eA : ∀ i, S.A i = μ ^ Φ.k * (S.B j / b j) * ((d x ^ Φ.k * a i : L) : Ω) := fun i => by
    have := cr i j
    rw [hd, mul_pow] at this
    push_cast
    field_simp
    linear_combination this
  obtain ⟨i', hi⟩ := Function.ne_iff.1 S.val_fld_2588
  rw [eA] at hi
  obtain ⟨⟨m0, n0⟩, x0⟩ := (mul_ne_zero_iff.1 hi).imp_left mul_ne_zero_iff.1
  have eB : ∀ j', S.B j' = S.B j / b j * b j' := fun j' => by
    have := cr i j'
    rw [eA, hd, mul_pow] at this
    push_cast at this x0
    refine mul_left_cancel₀ (mul_ne_zero (mul_ne_zero m0 (left_ne_zero_of_mul x0)) a0) ?_
    linear_combination -this
  refine ⟨⟨q, S.p, fun i => d x ^ Φ.k * a i, b, (cancel_epi (spec (algebraMap L Ω))).1 ?_, un ▸ S.smooth, un ▸ S.off,
    fun z => x0 (congrArg Subtype.val (congrFun z i')), fun z => matrix_linear_eq_lem_4104 (congrArg Subtype.val (congrFun z j)), ?_⟩, _, n0,
    eA, eB⟩
  · rw [← Category.assoc, hq, S.base, ← Category.assoc _ (spec _), ← Spec.map_comp]
    rfl
  · intro u f g f' a' b' i₁ j₁ s v1 v2 v3
    have := S.cross u f g _ _ _ i₁ j₁ s (up v1) (up v2) (up v3)
    rw [eA, eB j₁, hd, mul_pow] at this
    refine Subtype.ext (mul_left_cancel₀ (mul_ne_zero m0 n0) ?_)
    push_cast at this ⊢
    linear_combination this

end Arithmetic2.CoreArithmeticNs50.SchemesCurvesNs522
