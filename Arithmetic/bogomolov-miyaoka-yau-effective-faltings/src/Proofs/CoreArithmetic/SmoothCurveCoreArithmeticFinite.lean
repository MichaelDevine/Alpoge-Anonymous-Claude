import Proofs.CoreArithmetic.SmoothCurveCoreArithmeticStruct160

noncomputable section

namespace Arithmetic2.SmoothCurve

open MilnorWood

namespace CoreArithmeticNs802

theorem core_arithmetic_finite_lem_2 {R S : Type} [CommRing R] [CommRing S] [Algebra R S] [Subsingleton S] :
    Module.Finite R S ∧ Algebra.FormallyUnramified R S :=
  ⟨⟨⟨∅, Subsingleton.elim _ _⟩⟩, ⟨Module.subsingleton S _⟩⟩

abbrev mvpoly_poly_eq_lem_28 {F : Type} [Field F] (C : SmoothCurve F) (x : C.CoreArithmeticNs62) : Pair F :=
  ⟨C, x, ∅, by simp, by simp⟩

theorem matrix_linear_iff_lem_998 {F : Type} [Field F] (C : SmoothCurve F) (x : C.CoreArithmeticNs62) (O : ValuationSubring F) :
    (mvpoly_poly_eq_lem_28 C x).IsMvpolyPolyPropPred52 O ↔ C.IsClosedSchemeExistsPred2 {x.polynomial_rings_prop_lem_22} O := by
  simp [Pair.IsMvpolyPolyPropPred52]

end CoreArithmeticNs802

open CoreArithmeticNs802 in
theorem CoreArithmeticNs802 : IsCoreArithmeticEqPred2444 := by
  intro b mvpolyPolyDerivDef_50 h_step_hyp_28656 core_arithmetic_eq_lem_1640 F _ _ C x w O hO
  have first : C.IsSchemesCurvesExistsPred4 O ↔ C.IsClosedSchemeExistsPred2 {x.polynomial_rings_prop_lem_22} O := by
    constructor
    · intro h
      obtain ⟨V, κ, L, _, _, _, ρ, φ, hk⟩ := (b.val_fld_2180 F C w O hO).1 h
      obtain ⟨j, hj⟩ := (b.val_fld_3682 F C).1 x
      have hg := (b.words' F C).2.2.1
      obtain ⟨μ, Φ, -, -, hn⟩ :=
        mvpolyPolyDerivDef_50 F C.field C.genus w O j hO hg hj.1 V φ ⟨κ, L, _, _, _, ρ, hk⟩
      obtain ⟨f, -, -, -, hf⟩ := hn (2 * C.genus + 1) (by omega)
      have hw : IsSchemesCurvesPropPred118 C.genus w.1 O j (IsFinPlaceAbsSchemeExistsPred ((mvpoly_poly_eq_lem_28 C x).Δ : Set C.X)) := by
        have : Subsingleton (convex_measure_eq_lem_122 O f.1 ⧸ (⊤ : Ideal (convex_measure_eq_lem_122 O f.1))) :=
          Ideal.Quotient.subsingleton_iff.2 rfl
        refine ⟨V, f, hf (by omega), ⊤, fun _ => ?_, core_arithmetic_finite_lem_2.1, core_arithmetic_finite_lem_2.2⟩
        simp [IsFinPlaceAbsSchemeExistsPred]
      exact (matrix_linear_iff_lem_998 C x O).1 (h_step_hyp_28656 F (mvpoly_poly_eq_lem_28 C x) w O j hO hj hw)
    · rintro ⟨𝒳, Z, t, i, z, hs, hp, hpb, -, -, -⟩
      exact ⟨𝒳, t, i, hs, hp, hpb⟩
  refine ⟨first, fun j hg hj => ?_⟩
  have hI : (mvpoly_poly_eq_lem_28 C x).IsIdealIffPred j ⊤ := by
    intro f a _
    simp
  rw [first, ← matrix_linear_iff_lem_998, (core_arithmetic_eq_lem_1640 F (mvpoly_poly_eq_lem_28 C x) w O hO).1 j ⊤ hg hj hI]
  constructor
  · rintro ⟨ι, μ, O', B, h1, h2, h3, h4, h5, -, -⟩
    exact ⟨ι, μ, O', B, h1, h2, h3, h4, h5⟩
  · rintro ⟨ι, μ, O', B, h1, h2, h3, h4, h5⟩
    have : Subsingleton (B ⧸ (⊤ : Ideal (regularOff j)).comap B.val) :=
      Ideal.Quotient.subsingleton_iff.2 (Ideal.comap_top)
    exact ⟨ι, μ, O', B, h1, h2, h3, h4, h5, core_arithmetic_finite_lem_2.1, core_arithmetic_finite_lem_2.2⟩

end Arithmetic2.SmoothCurve
