import Proofs.SchemesCurves.SchemesCurvesNs522CoreArithmeticEqPart2

noncomputable section
namespace Arithmetic2.CoreArithmeticNs50.SchemesCurvesNs522
open CategoryTheory AlgebraicGeometry Module IntermediateField Filter KaehlerDifferential IsLocalRing
open SmoothCurve SmoothCurve.AbelianHeightsStateNs SmoothCurve.SchemesCurvesNs12

namespace SchemesCurvesNs916
variable {X : Scheme.{0}} [IsIntegral X] {L : Type} [Field L] {q : Spec (.of L) ⟶ X} {f g : X.functionField} {a b : L}
  {x y : X} {U : ValuationSubring L}

theorem matrix_linear_eq_of_mvpoly_poly_lem_8 (h : Value2 q f a) (h' : Value2 q f b) : a = b := by
  obtain ⟨φ, e, -⟩ := (core_arithmetic_eq_lem_13762.val_fld_1774 X L q).1
  obtain ⟨_, rfl⟩ := (e _ _).1 h
  obtain ⟨_, rfl⟩ := (e _ _).1 h'
  rfl

theorem ex (h : f ∈ localRing (sum_eq_lem_44 q)) : ∃ a, Value2 q f a := by
  obtain ⟨s, rfl⟩ := h
  exact ⟨_, s, rfl, rfl⟩

theorem mul (h : Value2 q f a) (h' : Value2 q g b) : Value2 q (f * g) (a * b) := by
  obtain ⟨s, rfl, rfl⟩ := h
  obtain ⟨t, rfl, rfl⟩ := h'
  exact ⟨s * t, map_mul _ _ _, map_mul _ _ _⟩

theorem pow (h : Value2 q f a) (n : ℕ) : Value2 q (f ^ n) (a ^ n) := by
  obtain ⟨s, rfl, rfl⟩ := h
  exact ⟨s ^ n, map_pow _ _ _, map_pow _ _ _⟩

theorem mvpoly_poly_eq_lem : Value2 q 1 1 := ⟨1, map_one _, map_one _⟩

theorem mvpoly_poly_iff_lem (h : Value2 q f a) : a ≠ 0 ↔ IsUnitAt (sum_eq_lem_44 q) f := by
  obtain ⟨φ, e, u⟩ := (core_arithmetic_eq_lem_13762.val_fld_1774 X L q).1
  obtain ⟨_, rfl⟩ := (e _ _).1 h
  exact u _

theorem core_arithmetic_eq_lem_90 (h : Value2 q f a) (h0 : a ≠ 0) : Value2 q f⁻¹ a⁻¹ := by
  have u := (mvpoly_poly_iff_lem h).1 h0
  obtain ⟨b, hb⟩ := ex u.2.2
  have := mul h hb
  rw [mul_inv_cancel₀ u.1] at this
  rwa [← eq_inv_of_mul_eq_one_right (matrix_linear_eq_of_mvpoly_poly_lem_8 this mvpoly_poly_eq_lem)]

theorem le (h : x ⤳ y) : localRing y ≤ localRing x := (core_arithmetic_eq_lem_13762.val_fld_3774 X).2.1 y x h

theorem val_mem_lem_76 (h : x ⤳ y) (u : IsUnitAt y f) : IsUnitAt x f := ⟨u.1, le h u.2.1, le h u.2.2⟩

theorem schemes_curves_eq_lem_16 (h : IsUnitAt y f) (h' : IsUnitAt y g) : IsUnitAt y (f * g) :=
  ⟨mul_ne_zero h.1 h'.1, mul_mem h.2.1 h'.2.1, by rw [mul_inv]; exact mul_mem h.2.2 h'.2.2⟩

theorem val_ne_zero_lem_50 (h : IsUnitAt y f) : IsUnitAt y f⁻¹ := ⟨inv_ne_zero h.1, h.2.2, by rw [inv_inv]; exact h.2.1⟩

theorem schemes_curves_ne_zero_lem_2 {c : X → X.functionField} (h : IsCoreArithmeticNeZeroPred26 c) (s : x ⤳ y) : IsUnitAt x (c y / c x) :=
  (Filter.Eventually.filter_mono s (h y)).self_of_nhds

theorem val_ne_zero_lem_28 {c : X → X.functionField} (h : IsCoreArithmeticNeZeroPred26 c) (y : X) : c y ≠ 0 :=
  fun e => (h y).self_of_nhds.1 (by simp [e])

theorem tensor_liouville_eq_zero_lem_2 (h : a ≠ 0) (m : a ∈ U) (m' : a⁻¹ ∈ U) : U.valuation a = 1 := by
  have := (U.valuation_le_one_iff _).2 m'
  rw [map_inv₀, inv_le_one₀ (zero_lt_iff.2 (by simpa using h))] at this
  exact le_antisymm ((U.valuation_le_one_iff _).2 m) this

theorem coeff_mem_of_mvpoly_poly_lem (h : ∃ z ∈ U, Value2 q f z) (v : Value2 q f a) : a ∈ U := by
  obtain ⟨z, m, e⟩ := h
  exact matrix_linear_eq_of_mvpoly_poly_lem_8 e v ▸ m

theorem val_eq_lem_210 (n : MatrixLinearExpansionNs q U y) (u : IsUnitAt y f) (v : Value2 q f a) : U.valuation a = 1 :=
  have h := (mvpoly_poly_iff_lem v).2 (val_mem_lem_76 n.1 u)
  tensor_liouville_eq_zero_lem_2 h (coeff_mem_of_mvpoly_poly_lem (n.2 _ u.2.1) v) (coeff_mem_of_mvpoly_poly_lem (n.2 _ u.2.2) (core_arithmetic_eq_lem_90 v h))

theorem hom (O : X.Opens) (g : genericPoint X ∈ O) (h : sum_eq_lem_44 q ∈ O) :
    ∃ ρ : Γ(X, O) →+* L, ∀ s, Value2 q (X.presheaf.germ O _ g s) (ρ s) := by
  obtain ⟨ρ, e⟩ := ((core_arithmetic_eq_lem_13762.val_fld_4532 X O L).1 q).1 h
  exact ⟨ρ, fun s => ((core_arithmetic_eq_lem_13762.val_fld_1774 X L q).2.1 O g s _ h).2 (((e s).1 _).2 rfl)⟩

theorem witt_subspace_eq_of_mvpoly_poly_lem_350 : IsSchemesCurvesIffPred2 := SchemesCurvesNs314 core_arithmetic_eq_lem_13762

variable {K : Type} [Field K] [Algebra K L] {Φ : CoreArithmeticStruct470} {d : Derivation K L L} (S : SchemesCurvesNs40 Φ d)

theorem polynomial_rings_prop_lem_22 (h : WittSubspaceNs42 U) : ∃ y, MatrixLinearExpansionNs S.q U y :=
  core_arithmetic_eq_lem_13762.val_fld_6462 Φ.X (Φ.π ≫ Φ.b) L S.q U fun n => by
    have := h ((n : ℚ)⁻¹)
    rwa [Rat.cast_inv_nat] at this

theorem schemes_curves_exists_lem : ∃ f ∈ localRing (sum_eq_lem_44 S.q), ∃ e, Φ.WittSubspaceWeightsNs (Φ.log_eq_lem_2 (sum_eq_lem_44 S.q)) f e ∧ IsUnitAt (sum_eq_lem_44 S.q) e := by
  obtain ⟨f, m, e, s, u⟩ := S.smooth
  have v := ((witt_subspace_eq_of_mvpoly_poly_lem_350 Φ.toAbelianHeightsNs544).2.2 _).2.2 S.off
  refine ⟨f, m, e * Φ.f (sum_eq_lem_44 S.q), s.trans ?_, schemes_curves_eq_lem_16 u v⟩
  rw [AbelianHeightsNs544.log_eq_lem_2, mul_assoc, mul_div_cancel₀ _ v.1]

variable {S} {γ : Φ.X → L} {y : Φ.X}

theorem size (g : S.IsIdealPrimeSchemeEqPred γ) (n : MatrixLinearExpansionNs S.q U y) : S.PolynomialRingsNs10 U (γ y) := by
  obtain ⟨T, m, s⟩ := (g y n.1).2.2.2
  exact s U fun f h => n.2 f (m f h)

theorem MatrixLinearNs108 (g : S.IsIdealPrimeSchemeEqPred γ) (n : sum_eq_lem_44 S.q ⤳ y) {f e : Φ.K} (s : Φ.WittSubspaceWeightsNs (Φ.log_eq_lem_2 y) f e) (h : Value2 S.q f a)
    (h' : Value2 S.q e b) (U : ValuationSubring L) : U.valuation (d a) = U.valuation b * U.valuation (γ y) := by
  have := congrArg U.valuation ((g y n).2.2.1 f e a b s h h')
  rwa [map_pow, map_pow, pow_left_inj₀ zero_le zero_le Φ.pos.ne', map_mul] at this

end SchemesCurvesNs916
end Arithmetic2.CoreArithmeticNs50.SchemesCurvesNs522
