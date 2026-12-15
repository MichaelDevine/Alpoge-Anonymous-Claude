import Statements.ShafarevichVarieties
import Proofs.CoreArithmetic.CoreArithmeticNs2868CoreArithmeticEq

namespace PolynomialRingsNs1964

theorem definitions_rfl_bridge :
    @ShafarevichVarieties.SmoothHypersurfaces.subst = @_root_.SmoothHypersurfaces.subst ∧
    @ShafarevichVarieties.SmoothHypersurfaces.EffectiveCase.cond = @_root_.SmoothHypersurfaces.EffectiveCase.cond_2 ∧
    @ShafarevichVarieties.BirationalTypes.Regular = @_root_.GT.Regular2 ∧
    @ShafarevichVarieties.BirationalTypes.GeneralType = @_root_.GT.GeneralType ∧
    @ShafarevichVarieties.ProjectiveVarieties.IsSaturated = @_root_.ProjectiveVarieties.IsSaturated ∧
    @ShafarevichVarieties.ProjectiveVarieties.tangent = @_root_.ProjectiveVarieties.tangent_2 ∧
    @ShafarevichVarieties.ProjectiveVarieties.move = @_root_.ProjectiveVarieties.move ∧
    @ShafarevichVarieties.ProjectiveVarieties.BirationalCase.IsFunctionField = @_root_.ProjectiveVarieties.BirationalCase.IsFunctionField ∧
    @ShafarevichVarieties.ProjectiveVarieties.BirationalCase.Birational = @_root_.ProjectiveVarieties.BirationalCase.Birational ∧
    @ShafarevichVarieties.ProjectiveVarieties.FieldCase.Smooth = @_root_.ProjectiveVarieties.FieldCase.Smooth2 ∧
    @ShafarevichVarieties.ProjectiveVarieties.FieldCase.GoodOutside = @_root_.ProjectiveVarieties.FieldCase.GoodOutside ∧
    @ShafarevichVarieties.ProjectiveVarieties.GeneralTypeCase.Local = @_root_.ProjectiveVarieties.GeneralTypeCase.Local2 ∧
    @ShafarevichVarieties.ProjectiveVarieties.GeneralTypeCase.SameModel = @_root_.ProjectiveVarieties.GeneralTypeCase.SameModel ∧
    @ShafarevichVarieties.ProjectiveVarieties.GeneralTypeCase.Generate = @_root_.ProjectiveVarieties.GeneralTypeCase.Generate ∧
    @ShafarevichVarieties.ProjectiveVarieties.GeneralTypeCase.Isomorphic = @_root_.ProjectiveVarieties.GeneralTypeCase.Isomorphic :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem polynomial_rings_iff_of_mvpoly_poly_lem_10 {N : ℕ} {A : Type} [CommRing A] (n : ℕ) (I : Ideal (MvPolynomial (Fin N) A)) :
    ShafarevichVarieties.ProjectiveVarieties.SmoothCase.IsSmooth n I ↔ _root_.ProjectiveVarieties.SmoothCase.IsSmooth n I :=
  ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩

theorem polynomial_rings_iff_of_mvpoly_poly_lem_98 {N : ℕ} {K : Type} [Field K] (n d : ℕ) (I : Ideal (MvPolynomial (Fin N) K)) :
    ShafarevichVarieties.ProjectiveVarieties.FieldCase.IsGeneral n d I ↔ _root_.ProjectiveVarieties.FieldCase.IsGeneral n d I :=
  and_congr (polynomial_rings_iff_of_mvpoly_poly_lem_10 n I) Iff.rfl

theorem polynomial_rings_iff_of_mvpoly_poly_lem_20 {N : ℕ} {K : Type} [Field K] (n d : ℕ) (I : Ideal (MvPolynomial (Fin N) K)) :
    ShafarevichVarieties.ProjectiveVarieties.GeneralTypeCase.IsCanonicallyPolarised n d I ↔ _root_.ProjectiveVarieties.GeneralTypeCase.IsCanonicallyPolarised n d I :=
  and_congr (polynomial_rings_iff_of_mvpoly_poly_lem_10 n I) Iff.rfl

theorem polynomial_rings_iff_of_mvpoly_poly_lem_94 {N : ℕ} {K : Type} [Field K] (d : ℕ) (I : Ideal (MvPolynomial (Fin N) K)) :
    ShafarevichVarieties.ProjectiveVarieties.GeneralTypeCase.IsMinimalSurface d I ↔ _root_.ProjectiveVarieties.GeneralTypeCase.IsMinimalSurface d I :=
  and_congr (polynomial_rings_iff_of_mvpoly_poly_lem_98 2 d I) Iff.rfl

theorem polynomial_rings_iff_of_mvpoly_poly_lem_66 {N : ℕ} {K : Type} [Field K] (n d : ℕ) (I : Ideal (MvPolynomial (Fin N) K)) :
    ShafarevichVarieties.ProjectiveVarieties.GeneralTypeCase.IsRigid n d I ↔ _root_.ProjectiveVarieties.GeneralTypeCase.IsRigid n d I :=
  or_congr (polynomial_rings_iff_of_mvpoly_poly_lem_20 n d I) (and_congr Iff.rfl (polynomial_rings_iff_of_mvpoly_poly_lem_94 d I))

theorem polynomial_rings_iff_lem_558 : ShafarevichVarieties.ProjectiveVarieties.GeneralCase.General ↔ _root_.ProjectiveVarieties.GeneralCase.General := by
  constructor
  · rintro ⟨G, hG, h⟩
    refine ⟨G, hG, fun N n d K _ _ S κ hκ => ?_⟩
    obtain ⟨h1, ⟨T, hT, h2⟩, T', hT', h3⟩ := h N n d K S κ hκ
    exact ⟨fun I hI => h1 I ((polynomial_rings_iff_of_mvpoly_poly_lem_98 n d I).2 hI), ⟨T, hT, fun I hI => h2 I ((polynomial_rings_iff_of_mvpoly_poly_lem_98 n d I).2 hI)⟩,
      T', hT', fun I hI => h3 I ((polynomial_rings_iff_of_mvpoly_poly_lem_66 n d I).2 hI)⟩
  · rintro ⟨G, hG, h⟩
    refine ⟨G, hG, fun N n d K _ _ S κ hκ => ?_⟩
    obtain ⟨h1, ⟨T, hT, h2⟩, T', hT', h3⟩ := h N n d K S κ hκ
    exact ⟨fun I hI => h1 I ((polynomial_rings_iff_of_mvpoly_poly_lem_98 n d I).1 hI), ⟨T, hT, fun I hI => h2 I ((polynomial_rings_iff_of_mvpoly_poly_lem_98 n d I).1 hI)⟩,
      T', hT', fun I hI => h3 I ((polynomial_rings_iff_of_mvpoly_poly_lem_66 n d I).1 hI)⟩

theorem iff : ShafarevichVarieties.Varieties ↔ (type_of% @CoreArithmeticNs2868.core_arithmetic_eq_lem_18420) :=
  polynomial_rings_iff_lem_558

theorem conjecture_proved_entry : ShafarevichVarieties.Varieties :=
  iff.2 CoreArithmeticNs2868.core_arithmetic_eq_lem_18420

end PolynomialRingsNs1964
