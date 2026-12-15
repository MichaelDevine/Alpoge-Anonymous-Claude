import Proofs.CoreArithmetic.HyperbolicCoreArithmeticEqPart3

noncomputable section

open CategoryTheory AlgebraicGeometry Arithmetic2.V.SchemeSetting

namespace Arithmetic2.Hyperbolic

namespace SchemesCurvesNs306

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem SchemeStruct56 {Y : ArtinGaloisNs80 k K} {X : Scheme.{0}} {f : X ⟶ Spec (CommRingCat.of k)}
    (h : ArtinGaloisNs766 Y f) :
    LocallyOfFiniteType f ∧ QuasiCompact f ∧ IsReduced X ∧ Nonempty X := by
  obtain ⟨ι, η, hι, hcov, -⟩ := h
  have : ∀ b, IsOpenImmersion (ι b) := fun b => (hι b).1
  let 𝒰 : X.OpenCover := Scheme.Cover.mkOfCovers (Fin (Y.M + 1))
    (fun b => Spec (CommRingCat.of (Y.artin_galois_eq_lem_7100 b))) ι hcov
  have : Finite 𝒰.I₀ := inferInstanceAs (Finite (Fin (Y.M + 1)))
  have : ∀ b, IsReduced (𝒰.X b) := fun b =>
    inferInstanceAs (IsReduced (Spec (CommRingCat.of (Y.artin_galois_eq_lem_7100 b))))
  have : ∀ b, CompactSpace (𝒰.X b) := fun b =>
    inferInstanceAs (CompactSpace (Spec (CommRingCat.of (Y.artin_galois_eq_lem_7100 b))))
  refine ⟨?_, ?_, ?_, ?_⟩
  · have : IsZariskiLocalAtSource @LocallyOfFiniteType.{0} :=
      HasRingHomProperty.instIsZariskiLocalAtSource (P := @LocallyOfFiniteType.{0})
        (Q := RingHom.FiniteType)
    refine IsZariskiLocalAtSource.of_openCover 𝒰 fun b => ?_
    change LocallyOfFiniteType (ι b ≫ f)
    rw [(hι b).2.1, HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    exact RingHom.finiteType_algebraMap.mpr
      (Algebra.FiniteType.adjoin_of_finite (Set.finite_range _))
  · have := 𝒰.compactSpace
    infer_instance
  · exact IsReduced.of_openCover _ 𝒰
  · exact ⟨(ι 0).base (Classical.arbitrary _)⟩

theorem schemes_curves_prop_of_scheme_lem_852 {Y : ArtinGaloisNs80 k K} {X X' : Scheme.{0}} {f : X ⟶ Spec (CommRingCat.of k)}
    (g : X' ⟶ X) [IsIso g] (h : ArtinGaloisNs766 Y f) : ArtinGaloisNs766 Y (g ≫ f) := by
  obtain ⟨ι, η, hι, hcov, hiff⟩ := h
  have : ∀ b, IsOpenImmersion (ι b) := fun b => (hι b).1
  have hgi : ∀ y, (inv g).base (g.base y) = y := fun y => by
    simpa using Scheme.hom_inv_apply (asIso g) y
  have hinj : Function.Injective (inv g).base := fun a a' e => by
    simpa [← Scheme.Hom.comp_apply] using congrArg g.base e
  refine ⟨fun b => ι b ≫ inv g, η ≫ inv g, fun b => ⟨by dsimp only; infer_instance, ?_, ?_⟩,
    fun x => ?_, fun b c q => ?_⟩
  · simp [(hι b).2.1]
  · rw [← Category.assoc, (hι b).2.2]
  · obtain ⟨b, q, hq⟩ := hcov (g.base x)
    exact ⟨b, q, by simp only [Scheme.Hom.comp_base, TopCat.comp_app, hq, hgi]⟩
  · rw [← hiff b c q]
    simp only [Scheme.Hom.comp_base, TopCat.comp_app]
    exact ⟨fun ⟨q', e⟩ => ⟨q', hinj e⟩, fun ⟨q', e⟩ => ⟨q', by rw [e]; rfl⟩⟩

end SchemesCurvesNs306

theorem schemes_curves_prop_lem_200
    (resolution : ∃ R : SchemesCurvesNs936.SchemeStruct64.{0}, SchemesCurvesNs936.SchemeStruct48 R) :
    IsCoreArithmeticEqPred2228 := by
  intro hS hB k K _ _ _ _ ⟨Y₀⟩
  obtain ⟨R, hR⟩ := resolution
  obtain ⟨X, f, h_mem_hyp_3916⟩ := hS k K Y₀
  obtain ⟨h₁, h₂, h₃, h₄⟩ := SchemesCurvesNs306.SchemeStruct56 h_mem_hyp_3916
  obtain ⟨polynomial_rings_eq_of_mvpoly_poly_lem_560, -, hiso, -, -, -⟩ := hR k X f
  obtain ⟨p, hp⟩ := (f.dense_smoothLocus_of_perfectField).nonempty
  have htop : Nonempty (R k X f).top :=
    ⟨(Scheme.Opens.ι _).base ((inv ((R k X f).schemesCurvesDef_12 ∣_ f.smoothLocus)).base ⟨p, hp⟩)⟩
  have key : ∀ i, i ≤ (R k X f).length →
      ∃ Y : ArtinGaloisNs80 k K, ArtinGaloisNs766 Y ((R k X f).schemesCurvesDef_52 i ≫ f) := by
    intro i
    induction i with
    | zero =>
      intro _
      have hd : (R k X f).ideal_prime_eq_zero_lem (Nat.zero_le 0) = 𝟙 _ := by
        rw [SchemesCurvesNs936.SchemesCurvesNs174.ideal_prime_eq_zero_lem, show (homOfLE (Nat.zero_le 0)).op = 𝟙 (Opposite.op 0) from
          Subsingleton.elim _ _, CategoryTheory.Functor.map_id]
      have : IsIso ((R k X f).schemesCurvesDef_52 0) := by
        rw [SchemesCurvesNs936.SchemesCurvesNs174.schemesCurvesDef_52, hd]
        infer_instance
      exact ⟨Y₀, SchemesCurvesNs306.schemes_curves_prop_of_scheme_lem_852 _ h_mem_hyp_3916⟩
    | succ i ih =>
      intro hi
      obtain ⟨h_matrix_hyp_28, h_le_hyp_6506⟩ := ih (Nat.le_of_succ_le hi)
      have coeff_ne_zero_of_val_lem : Nonempty ((R k X f).IsAbsEqPred4 (i + 1)) := ⟨((R k X f).ideal_prime_eq_zero_lem hi).base htop.some⟩
      obtain ⟨Y', hY'⟩ := hB k K h_matrix_hyp_28 _ _ _ ((R k X f).schemesCurvesDef_78 i) ((R k X f).center i) h_le_hyp_6506
        ((R k X f).prop_fld_1030 i hi) coeff_ne_zero_of_val_lem
      refine ⟨Y', ?_⟩
      rw [← (R k X f).schemes_curves_eq_lem_1100 (Nat.le_succ i), Category.assoc]
      exact hY'
  obtain ⟨Y, hY⟩ := key _ le_rfl
  refine ⟨Y, fun b => ?_⟩
  obtain ⟨ι, _, hι, _, _⟩ := hY
  have := (hι b).1
  have : Smooth ((R k X f).schemesCurvesDef_52 (R k X f).length ≫ f) := polynomial_rings_eq_of_mvpoly_poly_lem_560
  have hs : Smooth (ι b ≫ (R k X f).schemesCurvesDef_52 (R k X f).length ≫ f) := inferInstance
  rw [(hι b).2.1, HasRingHomProperty.Spec_iff (P := @Smooth)] at hs
  exact RingHom.smooth_algebraMap.mp hs

end Arithmetic2.Hyperbolic
