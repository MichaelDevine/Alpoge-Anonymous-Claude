import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SuppSchemeEq
import Reductions.SchemesCurves.SchemesCurvesNs936IdealIdealSchemePart4
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs294
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart31
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesIffPart3
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurves532
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart8
import Reductions.SchemesCurves.SchemesCurvesNs936MvpolyPolyIdeal
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesSchemePart26
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart76
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesIdealPart6
import Reductions.SchemesCurves.SchemesCurvesNs936CoordArtinGalois50Part2
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeEq76
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart3
import Reductions.SchemesCurves.SchemesCurvesNs936SuppSubsetIdeal
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart58
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesLePart6
import Reductions.SchemesCurves.SchemesCurvesNs936Scheme52
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart32
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs674
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace SchemesCurvesNs936

private theorem schemes_curves_eq_of_scheme_lem_574 {X : Scheme.{u}} {A B : (X.Opens)ᵒᵖ} (f g : A ⟶ B) :
    X.presheaf.map f = X.presheaf.map g := by
  have h : f = g := Quiver.Hom.unop_inj (Subsingleton.elim f.unop g.unop)
  rw [h]

private theorem schemes_curves_eq_of_scheme_lem_686 {X : Scheme.{u}} {R : CommRingCat.{u}}
    {A B C D : (X.Opens)ᵒᵖ} (f : R ⟶ X.presheaf.obj A)
    (g : A ⟶ B) (g' : B ⟶ D) (e : A ⟶ C) (e' : C ⟶ D) :
    (f ≫ X.presheaf.map g) ≫ X.presheaf.map g' = f ≫ X.presheaf.map e ≫ X.presheaf.map e' := by
  rw [Category.assoc, ← Functor.map_comp, ← Functor.map_comp, schemes_curves_eq_of_scheme_lem_574 (g ≫ g') (e ≫ e')]

private theorem schemes_curves_le_of_ideal_scheme_lem_24 {Y : Scheme.{u}} {A B C D : Y.IdealSheafData}
    (h1 : A ≤ B) (h2 : C ≤ D) : A * C ≤ B * D := by
  refine Scheme.IdealSheafData.le_def.mpr fun U => ?_
  rw [Scheme.IdealSheafData.ideal_mul, Scheme.IdealSheafData.ideal_mul]
  exact Ideal.mul_mono (Scheme.IdealSheafData.le_def.mp h1 U)
    (Scheme.IdealSheafData.le_def.mp h2 U)

private theorem schemes_curves_le_of_ideal_scheme_lem_124 {Y : Scheme.{u}} (A B : Y.IdealSheafData) :
    A * B ≤ A := by
  refine Scheme.IdealSheafData.le_def.mpr fun U => ?_
  rw [Scheme.IdealSheafData.ideal_mul]
  exact Ideal.mul_le.mpr fun r hr s _ => Ideal.mul_mem_right _ _ hr

private theorem schemes_curves_le_of_ideal_scheme_lem_190 {Y : Scheme.{u}} (A : Y.IdealSheafData) {i j : ℕ}
    (h : j ≤ i) : A ^ i ≤ A ^ j := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  calc A ^ (j + d) = A ^ j * A ^ d := by rw [pow_add]
    _ ≤ A ^ j := schemes_curves_le_of_ideal_scheme_lem_124                  _ _

private theorem bij_prop_of_scheme_lem_8 {Y : Scheme.{u}} (V : Y.Opens)
    (e : (⊤ : V.toScheme.Opens) ≤ V.ι ⁻¹ᵁ V) :
    Function.Bijective (V.ι.appLE V ⊤ e).hom := by
  have h : V.ι.appLE V ⊤ e = V.topIso.inv := by
    simp
    exact schemes_curves_eq_of_scheme_lem_574 _ _
  rw [h]
  exact ConcreteCategory.bijective_of_isIso _

private theorem schemes_curves_eq_of_ideal_scheme_lem_1030 {Y : Scheme.{u}} {A B : Y.IdealSheafData}
    (V : Y.affineOpens) (h : A.comap (V : Y.Opens).ι = B.comap (V : Y.Opens).ι) :
    A.ideal V = B.ideal V := by
  have : IsAffine (V : Y.Opens).toScheme := V.2
  have e : (⊤ : (V : Y.Opens).toScheme.Opens) ≤ (V : Y.Opens).ι ⁻¹ᵁ (V : Y.Opens) := by simp
  have h1 := A.schemes_curves_eq_of_ideal_lem_278 (V : Y.Opens).ι V ⟨⊤, isAffineOpen_top _⟩ e
  have h2 := B.schemes_curves_eq_of_ideal_lem_278 (V : Y.Opens).ι V ⟨⊤, isAffineOpen_top _⟩ e
  rw [h, h2] at h1
  have hbij := bij_prop_of_scheme_lem_8 (V : Y.Opens) e
  have hbot : Ideal.comap ((V : Y.Opens).ι.appLE (V : Y.Opens) ⊤ e).hom
      (⊥ : Ideal Γ((V : Y.Opens).toScheme, ⊤)) = ⊥ :=
    (RingHom.injective_iff_ker_eq_bot _).mp hbij.1
  have h3 := congrArg (Ideal.comap ((V : Y.Opens).ι.appLE (V : Y.Opens) ⊤ e).hom) h1
  rw [Ideal.comap_map_of_surjective _ hbij.2, Ideal.comap_map_of_surjective _ hbij.2, hbot,
    sup_bot_eq, sup_bot_eq] at h3
  exact h3.symm

private theorem schemes_curves_le_of_scheme_lem_122 {X : Scheme.{u}} (x : ↥X) (W : X.Opens)
    (hx : x ∈ W) : ∃ V : X.affineOpens, x ∈ V.1 ∧ V.1 ≤ W := by
  obtain ⟨U, hU, hxU, hUW⟩ := AlgebraicGeometry.exists_isAffineOpen_mem_and_subset hx
  exact ⟨⟨U, hU⟩, hxU, hUW⟩

private theorem schemes_curves_mem_of_ideal_scheme_lem_50 {Y : Scheme.{u}} (U : Y.affineOpens)
    (f : Γ(Y, U.1)) (J : Ideal Γ(Y, U.1)) (x : Γ(Y, U.1))
    (hx : (Y.presheaf.map (homOfLE (Y.basicOpen_le f)).op).hom x ∈
      J.map (Y.presheaf.map (homOfLE (Y.basicOpen_le f)).op).hom) :
    ∃ n : ℕ, f ^ n * x ∈ J := by
  have := U.2.isLocalization_basicOpen f
  have halg : (algebraMap Γ(Y, U.1) Γ(Y, Y.basicOpen f)) =
      (Y.presheaf.map (homOfLE (Y.basicOpen_le f)).op).hom := rfl
  rw [← halg] at hx
  obtain ⟨⟨⟨y, hy⟩, ⟨m, hm⟩⟩, hxy⟩ :=
    (IsLocalization.mem_map_algebraMap_iff (Submonoid.powers f) Γ(Y, Y.basicOpen f)).mp hx
  simp only at hxy
  rw [← map_mul] at hxy
  obtain ⟨⟨c, hc⟩, hcc⟩ :=
    (IsLocalization.eq_iff_exists (Submonoid.powers f) Γ(Y, Y.basicOpen f)).mp hxy
  obtain ⟨a, rfl⟩ := hm
  obtain ⟨b, rfl⟩ := hc
  refine ⟨b + a, ?_⟩
  simp only at hcc
  have h2 : f ^ (b + a) * x = f ^ b * y := by rw [← hcc]; ring
  rw [h2]
  exact J.mul_mem_left _ hy

theorem schemes_curves_le_of_ideal_scheme_lem_164 {Y : Scheme.{u}} {A B : Y.IdealSheafData}
    (h : ∀ y : ↥Y, ∃ U : Y.affineOpens, y ∈ U.1 ∧ A.ideal U ≤ B.ideal U) :
    A ≤ B := by
  refine Scheme.IdealSheafData.le_def.mpr fun U => ?_
  refine of_affine_open_cover (P := fun W : Y.affineOpens => A.ideal W ≤ B.ideal W)
    (fun y : ↥Y => (h y).choose) ?_ U ?_ ?_ ?_
  · rw [eq_top_iff]
    intro y _
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨y, (h y).choose_spec.1⟩
  · intro W f hW
    rw [← A.map_ideal_basicOpen W f, ← B.map_ideal_basicOpen W f]
    exact Ideal.map_mono hW
  · intro W s h_mem_hyp_2074 hs x hxA
    refine Submodule.mem_of_span_eq_top_of_smul_pow_mem (B.ideal W) (s : Set Γ(Y, W.1)) h_mem_hyp_2074 x ?_
    rintro ⟨f, hf⟩
    have hmem : (Y.presheaf.map (homOfLE (Y.basicOpen_le f)).op).hom x ∈
        (B.ideal W).map (Y.presheaf.map (homOfLE (Y.basicOpen_le f)).op).hom := by
      rw [B.map_ideal_basicOpen W f]
      refine hs ⟨f, Finset.mem_coe.mp hf⟩ ?_
      rw [← A.map_ideal_basicOpen W f]
      exact Ideal.mem_map_of_mem _ hxA
    obtain ⟨n, hn⟩ := schemes_curves_mem_of_ideal_scheme_lem_50 W f (B.ideal W) x hmem
    exact ⟨n, by simpa [smul_eq_mul] using hn⟩
  · intro y
    exact (h y).choose_spec.2

theorem schemes_curves_le_of_ideal_scheme_lem_86 (k : Type u) [Field k] [CharZero k] {Y : Scheme.{u}}
    (q : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth q]
    (F J : Y.IdealSheafData) (n : ℕ) :
    idealIdealSchemeDef_22 k q (F ^ (n + 1) * J) ≤ F ^ n * idealIdealSchemeDef_22 k q J := by
  refine le_trans (schemes_curves_le_of_ideal_scheme_lem_2 k q (F ^ (n + 1)) J) (sup_le ?_ ?_)
  · exact schemes_curves_le_of_ideal_scheme_lem_24 (schemes_curves_le_of_ideal_scheme_lem_190 F (Nat.le_succ n)) le_rfl
  · calc J * idealIdealSchemeDef_22 k q (F ^ (n + 1))
        ≤ J * (F ^ n * idealIdealSchemeDef_22 k q F) :=
          schemes_curves_le_of_ideal_scheme_lem_24 le_rfl (schemes_curves_le_of_ideal_scheme_lem_94 k q F n)
      _ = F ^ n * (J * idealIdealSchemeDef_22 k q F) := mul_left_comm _ _ _
      _ ≤ F ^ n * idealIdealSchemeDef_22 k q J :=
          schemes_curves_le_of_ideal_scheme_lem_24 le_rfl
            (le_trans (schemes_curves_le_of_ideal_scheme_lem_124 J (idealIdealSchemeDef_22 k q F))
              (schemes_curves_le_of_ideal_scheme_lem_186 k q J))

theorem schemes_curves_le_of_ideal_scheme_lem_144 (k : Type u) [Field k] [CharZero k] {Y : Scheme.{u}}
    (q : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth q]
    (F J : Y.IdealSheafData) (m j : ℕ) (hj : j ≤ m) :
    idealAbsDef_28 k q j (F ^ m * J) ≤ F ^ (m - j) * idealAbsDef_28 k q j J := by
  revert hj
  induction j with
  | zero =>
    intro _
    rw [schemes_curves_eq_of_ideal_scheme_lem_36, schemes_curves_eq_of_ideal_scheme_lem_36, Nat.sub_zero]
  | succ j ih =>
    intro hj
    have hj' : j ≤ m := Nat.le_of_succ_le hj
    have h1 : m - j = (m - (j + 1)) + 1 := by omega
    rw [schemes_curves_eq_of_ideal_scheme_lem_434, schemes_curves_eq_of_ideal_scheme_lem_434]
    refine le_trans (mono_prop_of_scheme_lem k q (ih hj')) ?_
    rw [h1]
    exact schemes_curves_le_of_ideal_scheme_lem_86 k q F (idealAbsDef_28 k q j J) (m - (j + 1))

private theorem schemes_curves_eq_of_ideal_scheme_lem_494 (k : Type u) [CommRing k] [IsNoetherianRing k]
    {X : Scheme.{u}} (q q' : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType q]
    [LocallyOfFiniteType q'] (hq : q = q') (r : ℕ) (I : X.IdealSheafData) :
    idealAbsDef_28 k q r I = idealAbsDef_28 k q' r I := by
  subst hq
  rfl

theorem schemes_curves_prop_of_ideal_scheme_lem_562 (k : Type u) [Field k] [CharZero k]
    {X X₁ : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (π : X₁ ⟶ X) [AlgebraicGeometry.Smooth (π ≫ p)] (W : X.Opens)
    [IsIso (AlgebraicGeometry.morphismRestrict π W)] (x : ↥X₁) (hx : x ∈ π ⁻¹ᵁ W)
    (j : ℕ) (I : X.IdealSheafData) :
    ∃ V : X₁.affineOpens, x ∈ V.1 ∧ V.1 ≤ π ⁻¹ᵁ W ∧
      ((idealAbsDef_28 k p j I).comap π).ideal V =
        (idealAbsDef_28 k (π ≫ p) j (I.comap π)).ideal V := by
  obtain ⟨V, hxV, hVW⟩ := schemes_curves_le_of_scheme_lem_122 x (π ⁻¹ᵁ W) hx
  refine ⟨V, hxV, hVW, ?_⟩
  have hfac : (V : X₁.Opens).ι ≫ π
      = X₁.homOfLE hVW ≫ (AlgebraicGeometry.morphismRestrict π W ≫ W.ι) := by
    rw [morphismRestrict_ι, ← Category.assoc, Scheme.homOfLE_ι]
  have : IsOpenImmersion ((V : X₁.Opens).ι ≫ π) := by rw [hfac]; infer_instance
  have : AlgebraicGeometry.Smooth ((V : X₁.Opens).ι ≫ π) := inferInstance
  have hcomp : ∀ A : X.IdealSheafData,
      A.comap ((V : X₁.Opens).ι ≫ π) = (A.comap π).comap (V : X₁.Opens).ι := by
    intro A
    simp [Scheme.IdealSheafData.comap_comp]
  have h_eq_hyp_7968 : ((V : X₁.Opens).ι ≫ π) ≫ p = (V : X₁.Opens).ι ≫ (π ≫ p) := Category.assoc _ _ _
  have h1 := schemes_curves_eq_of_ideal_scheme_lem_64 k p ((V : X₁.Opens).ι ≫ π) j I
  have h2 := schemes_curves_eq_of_ideal_scheme_lem_64 k (π ≫ p) (V : X₁.Opens).ι j (I.comap π)
  rw [hcomp I] at h1
  rw [schemes_curves_eq_of_ideal_scheme_lem_494 k (((V : X₁.Opens).ι ≫ π) ≫ p)
      ((V : X₁.Opens).ι ≫ (π ≫ p)) h_eq_hyp_7968 j ((I.comap π).comap (V : X₁.Opens).ι)] at h1
  have key : ((idealAbsDef_28 k p j I).comap π).comap (V : X₁.Opens).ι
      = (idealAbsDef_28 k (π ≫ p) j (I.comap π)).comap (V : X₁.Opens).ι := by
    rw [← hcomp (idealAbsDef_28 k p j I), ← h1]
    exact h2
  exact schemes_curves_eq_of_ideal_scheme_lem_1030 V key

theorem schemes_curves_prop_of_ideal_scheme_lem_556 (k : Type u) [Field k] [CharZero k]
    {X X₁ : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (π : X₁ ⟶ X) [IsLocallyNoetherian X₁] (Z : X.IdealSheafData) (E : List X.IdealSheafData)
    (IsConvexMeasureExistsPred82 : SchemesCurvesBaseNs2 p Z E) (hπ : SchemesCurvesNs742 π Z) (I : X.IdealSheafData) (m : ℕ)
    (hI : I ≤ Z ^ m) (j : ℕ) (hj : j ≤ m) :
    haveI : AlgebraicGeometry.Smooth (π ≫ p) := schemes_curves_prop_lem_546 IsConvexMeasureExistsPred82 hπ
    (idealAbsDef_28 k p j I).comap π ≤
      idealIdealSchemeDef_24 π Z ^ (m - j) *
        idealAbsDef_28 k (π ≫ p) j (idealIdealDef_22 π Z I m hπ hI) := by
  have : AlgebraicGeometry.Smooth (π ≫ p) := schemes_curves_prop_lem_546 IsConvexMeasureExistsPred82 hπ
  refine schemes_curves_le_of_ideal_scheme_lem_164 ?_
  intro x
  by_cases hxs : π.base x ∈ Z.support
  · obtain ⟨U, hxU, n, c, a, S, -, -, -, hZU⟩ := IsConvexMeasureExistsPred82.convex_measure_exists_lem_112 hxs
    obtain ⟨U₀, h_mem_hyp_3344, h_step_hyp_20546⟩ := schemes_curves_le_of_scheme_lem_122 (π.base x) U hxU
    have hle : (U₀ : X.Opens) ≤ U := h_step_hyp_20546
    set c₀ := c.core_arithmetic_prop_of_inj_lem hle with hc₀
    have h_step_hyp_49356 : idealSchemeIdealDef_4 Z (U₀ : X.Opens) = c₀.mvpolyPolyIdealDef_54 S := by
      rw [hc₀]
      exact schemes_curves_eq_of_ideal_lem_314 hle c Z S hZU
    have hx' : x ∈ π ⁻¹ᵁ (U₀ : X.Opens) := h_mem_hyp_3344
    obtain ⟨s, hs, hxB⟩ := schemes_curves_exists_of_ideal_scheme_lem_2 π c₀ S hπ h_step_hyp_49356 x hx'
    set MatrixLinearNs2072 := idealSchemeDef_106 π c₀ S hπ h_step_hyp_49356 s hs with hBc
    obtain ⟨V, hxV, h_step_hyp_34688⟩ := schemes_curves_le_of_scheme_lem_122 x MatrixLinearNs2072.domain hxB
    refine ⟨V, hxV, ?_⟩
    have h_le_hyp_2492 : (V : X₁.Opens) ≤ MatrixLinearNs2072.domain := h_step_hyp_34688
    have hVU : (V : X₁.Opens) ≤ π ⁻¹ᵁ (U₀ : X.Opens) := le_trans h_le_hyp_2492 MatrixLinearNs2072.prop_fld_1928
    set coreArithmeticDef_800 := MatrixLinearNs2072.artin_galois_eq_lem_7100.core_arithmetic_prop_of_inj_lem h_le_hyp_2492 with h_mem_hyp_452
    have h_step_hyp_46776 : ∀ i : Fin n,
        coreArithmeticDef_800.artinGaloisDef_50 i = (X₁.presheaf.map (homOfLE h_le_hyp_2492).op).hom (MatrixLinearNs2072.artin_galois_eq_lem_7100.artinGaloisDef_50 i) := by
      intro i
      rw [h_mem_hyp_452]
      exact SchemesCurvesNs632.schemes_curves_eq_of_scheme_lem_524 MatrixLinearNs2072.artin_galois_eq_lem_7100 h_le_hyp_2492 i
    have hE : (idealIdealSchemeDef_24 π Z).ideal V = Ideal.span {coreArithmeticDef_800.artinGaloisDef_50 s} := by
      have h1 : idealSchemeIdealDef_4 (idealIdealSchemeDef_24 π Z) (V : X₁.Opens) = coreArithmeticDef_800.mvpolyPolyIdealDef_54 {s} := by
        rw [h_mem_hyp_452]
        exact schemes_curves_eq_of_ideal_lem_314 h_le_hyp_2492 MatrixLinearNs2072.artin_galois_eq_lem_7100 (idealIdealSchemeDef_24 π Z) {s}
          (MatrixLinearNs2072.schemes_curves_dvd_of_ideal_scheme_lem_2 Z hs h_step_hyp_49356)
      have h2 := SchemesCurvesNs632.ideal_eq_lem_158 coreArithmeticDef_800 V.2 (idealIdealSchemeDef_24 π Z) {s} h1
      simpa using h2
    have h_step_hyp_47428 : ∀ (t : ℕ) (C : X₁.IdealSheafData),
        (idealIdealSchemeDef_24 π Z ^ t * C).ideal V = Ideal.span {coreArithmeticDef_800.artinGaloisDef_50 s ^ t} * C.ideal V := by
      intro t C
      rw [Scheme.IdealSheafData.ideal_mul, Scheme.IdealSheafData.ideal_pow]
      show (idealIdealSchemeDef_24 π Z).ideal V ^ t * C.ideal V
        = Ideal.span {coreArithmeticDef_800.artinGaloisDef_50 s ^ t} * C.ideal V
      rw [hE, Ideal.span_singleton_pow]
    let polynomial_rings_prop_of_matrix_det_lem_4 : Algebra (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, (U₀ : X.Opens)) := c₀.algebra
    let h_step_hyp_62960 : Algebra (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X₁, (V : X₁.Opens)) := coreArithmeticDef_800.algebra
    let h_step_hyp_27776 : Algebra k Γ(X, (U₀ : X.Opens)) := schemesCurvesDef_540 k p (U₀ : X.Opens)
    let matrix_linear_eventually_lem_148 : Algebra k Γ(X₁, (V : X₁.Opens)) := schemesCurvesDef_540 k (π ≫ p) (V : X₁.Opens)
    have h_eq_hyp_7396 := c₀.mvpoly_poly_prop_lem
    have h_eq_hyp_1050 := coreArithmeticDef_800.mvpoly_poly_prop_lem
    have h_eq_hyp_7574 := c₀.mvpoly_poly_prop_lem_322 U₀.2
    have h_eq_hyp_2190 := coreArithmeticDef_800.mvpoly_poly_prop_lem_322 V.2
    let h_step_hyp_19386 : Γ(X, (U₀ : X.Opens)) →ₐ[k] Γ(X₁, (V : X₁.Opens)) :=
      { (π.appLE (U₀ : X.Opens) (V : X₁.Opens) hVU).hom with
        commutes' := fun a => schemes_curves_eq_of_scheme_lem_148 k p π _ _ hVU a }
    have hφ : ∀ y : Γ(X, (U₀ : X.Opens)), h_step_hyp_19386 y
        = (X₁.presheaf.map (homOfLE h_le_hyp_2492).op).hom
            ((π.appLE (U₀ : X.Opens) MatrixLinearNs2072.domain MatrixLinearNs2072.prop_fld_1928).hom y) := by
      intro y
      show (π.appLE (U₀ : X.Opens) (V : X₁.Opens) hVU).hom y = _
      rw [← CommRingCat.comp_apply, Scheme.Hom.appLE_map]
    have mvpoly_poly_coeff_eq_lem_106 : ∀ J : Ideal Γ(X, (U₀ : X.Opens)),
        Ideal.map h_step_hyp_19386 J
          = Ideal.map (π.appLE (U₀ : X.Opens) (V : X₁.Opens) hVU).hom J := fun J => rfl
    have h_step_hyp_57304 : ∀ i : ULift.{u} (Fin n),
        @SchemesCurvesNs228.artinGaloisDef_50 k _ (ULift.{u} (Fin n)) Γ(X, (U₀ : X.Opens)) _ polynomial_rings_prop_of_matrix_det_lem_4 i
          = c₀.artinGaloisDef_50 i.down := by
      rintro ⟨i⟩
      exact c₀.schemes_curves_eq_lem_2532 i
    have h_step_hyp_63036 : ∀ i : ULift.{u} (Fin n),
        @SchemesCurvesNs228.artinGaloisDef_50 k _ (ULift.{u} (Fin n)) Γ(X₁, (V : X₁.Opens)) _ h_step_hyp_62960 i
          = coreArithmeticDef_800.artinGaloisDef_50 i.down := by
      rintro ⟨i⟩
      exact coreArithmeticDef_800.schemes_curves_eq_lem_2532 i
    have h_step_hyp_24444 :
        @SchemesCurvesNs228.artinGaloisDef_50 k _ (ULift.{u} (Fin n)) Γ(X₁, (V : X₁.Opens)) _ h_step_hyp_62960
          (ULift.up s) = coreArithmeticDef_800.artinGaloisDef_50 s := coreArithmeticDef_800.schemes_curves_eq_lem_2532 s
    have core_arithmetic_prop_lem_2620 : ∀ i ∈ IsSchemesCurvesIffPred4 n S, i ≠ (ULift.up s : ULift.{u} (Fin n)) →
        h_step_hyp_19386 (@SchemesCurvesNs228.artinGaloisDef_50 k _ (ULift.{u} (Fin n)) Γ(X, (U₀ : X.Opens)) _ polynomial_rings_prop_of_matrix_det_lem_4 i)
          = @SchemesCurvesNs228.artinGaloisDef_50 k _ (ULift.{u} (Fin n)) Γ(X₁, (V : X₁.Opens)) _ h_step_hyp_62960 i *
            @SchemesCurvesNs228.artinGaloisDef_50 k _ (ULift.{u} (Fin n)) Γ(X₁, (V : X₁.Opens)) _ h_step_hyp_62960
              (ULift.up s) := by
      intro i hi his
      have h_ne_hyp_456 : i.down ≠ s := fun hh => his (ULift.ext i (ULift.up s) hh)
      have hmem : i.down ∈ S := schemes_curves_mem_lem_158 hi
      rw [h_step_hyp_57304 i, h_step_hyp_63036 i, h_step_hyp_24444]
      rw [hφ, MatrixLinearNs2072.schemes_curves_eq_lem_856 i.down hmem h_ne_hyp_456, map_mul, h_step_hyp_46776, h_step_hyp_46776]
    have mvpoly_poly_supp_mem_lem_114 : h_step_hyp_19386 (@SchemesCurvesNs228.artinGaloisDef_50 k _ (ULift.{u} (Fin n)) Γ(X, (U₀ : X.Opens)) _ polynomial_rings_prop_of_matrix_det_lem_4
          (ULift.up s))
        = @SchemesCurvesNs228.artinGaloisDef_50 k _ (ULift.{u} (Fin n)) Γ(X₁, (V : X₁.Opens)) _ h_step_hyp_62960
            (ULift.up s) := by
      rw [h_step_hyp_57304 (ULift.up s), h_step_hyp_24444]
      rw [hφ, MatrixLinearNs2072.schemes_curves_eq_lem_3006, h_step_hyp_46776]
    have hout : ∀ i ∉ IsSchemesCurvesIffPred4 n S,
        h_step_hyp_19386 (@SchemesCurvesNs228.artinGaloisDef_50 k _ (ULift.{u} (Fin n)) Γ(X, (U₀ : X.Opens)) _ polynomial_rings_prop_of_matrix_det_lem_4 i)
          = @SchemesCurvesNs228.artinGaloisDef_50 k _ (ULift.{u} (Fin n)) Γ(X₁, (V : X₁.Opens)) _ h_step_hyp_62960 i := by
      intro i hi
      have coreArithmeticDef_2274 : i.down ∉ S := fun hh => hi ((schemes_curves_iff_lem_28 S i).mpr hh)
      rw [h_step_hyp_57304 i, h_step_hyp_63036 i]
      rw [hφ, MatrixLinearNs2072.schemes_curves_eq_lem_2686 i.down coreArithmeticDef_2274, h_step_hyp_46776]
    have h_sum_hyp_338 : (ULift.up s : ULift.{u} (Fin n)) ∈ IsSchemesCurvesIffPred4 n S := schemes_curves_mem_lem_342 hs
    have hnzd : @SchemesCurvesNs228.artinGaloisDef_50 k _ (ULift.{u} (Fin n)) Γ(X₁, (V : X₁.Opens)) _ h_step_hyp_62960
        (ULift.up s) ∈ nonZeroDivisors Γ(X₁, (V : X₁.Opens)) := by
      rw [h_step_hyp_24444]
      exact schemes_curves_mem_of_scheme_lem_6 V.2 coreArithmeticDef_800 s
    have matrix_eq_zero_lem_168 : Ideal.map h_step_hyp_19386 (I.ideal U₀) ≤
        Ideal.span {(@SchemesCurvesNs228.artinGaloisDef_50 k _ (ULift.{u} (Fin n)) Γ(X₁, (V : X₁.Opens)) _ h_step_hyp_62960
          (ULift.up s)) ^ m} * (idealIdealDef_22 π Z I m hπ hI).ideal V := by
      have h1 : Ideal.map (π.appLE (U₀ : X.Opens) (V : X₁.Opens) hVU).hom (I.ideal U₀)
          ≤ (I.comap π).ideal V :=
        I.schemes_curves_le_of_ideal_lem_146 π U₀ V hVU
      rw [← schemes_curves_eq_of_ideal_lem_138 π Z I m hπ hI,
        h_step_hyp_47428 m (idealIdealDef_22 π Z I m hπ hI)] at h1
      rw [h_step_hyp_24444, mvpoly_poly_coeff_eq_lem_106]
      exact h1
    have h_eq_hyp_6194 := SchemesCurvesNs228.schemes_curves_prop_of_ideal_lem_28 k (ULift.{u} (Fin n))
      Γ(X, (U₀ : X.Opens)) Γ(X₁, (V : X₁.Opens)) h_step_hyp_19386 (IsSchemesCurvesIffPred4 n S) (ULift.up s)
      core_arithmetic_prop_lem_2620 mvpoly_poly_supp_mem_lem_114 hout h_sum_hyp_338 hnzd (I.ideal U₀) ((idealIdealDef_22 π Z I m hπ hI).ideal V) m matrix_eq_zero_lem_168 j hj
    rw [h_step_hyp_24444] at h_eq_hyp_6194
    rw [(idealAbsDef_28 k p j I).schemes_curves_eq_of_ideal_lem_278 π U₀ V hVU,
      schemes_curves_eq_of_ideal_scheme_lem_632,
      h_step_hyp_47428 (m - j) (idealAbsDef_28 k (π ≫ p) j (idealIdealDef_22 π Z I m hπ hI)),
      schemes_curves_eq_of_ideal_scheme_lem_632, ← mvpoly_poly_coeff_eq_lem_106]
    exact h_eq_hyp_6194
  · have : IsIso (AlgebraicGeometry.morphismRestrict π Z.support.compl) :=
      schemes_curves_eq_lem_2566 X X₁ π Z hπ
    have hx : x ∈ π ⁻¹ᵁ Z.support.compl := by exact hxs
    obtain ⟨V, hxV, hVW, heq⟩ :=
      schemes_curves_prop_of_ideal_scheme_lem_562 k p π Z.support.compl x hx j I
    refine ⟨V, hxV, ?_⟩
    rw [heq]
    have h2 := schemes_curves_le_of_ideal_scheme_lem_144 k (π ≫ p) (idealIdealSchemeDef_24 π Z)
      (idealIdealDef_22 π Z I m hπ hI) m j hj
    rw [schemes_curves_eq_of_ideal_lem_138 π Z I m hπ hI] at h2
    exact Scheme.IdealSheafData.le_def.mp h2 V

theorem schemes_curves_le_of_ideal_scheme_lem_170 (k : Type u) [Field k] [CharZero k]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (Z I : X.IdealSheafData) (E : List X.IdealSheafData) (IsConvexMeasureExistsPred82 : SchemesCurvesBaseNs2 p Z E) (m : ℕ)
    (hI : I ≤ Z ^ m) (j : ℕ) :
    idealAbsDef_28 k p j I ≤ Z ^ (m - j) :=
  schemes_curves_le_of_ideal_supp_lem_8 p Z (idealAbsDef_28 k p j I) E IsConvexMeasureExistsPred82 (m - j)
    (Set.Subset.trans (supp_subset_of_ideal_scheme_lem_20 Z I m hI)
      (schemes_curves_subset_of_ideal_scheme_lem_4 k p I j m))

end SchemesCurvesNs936
