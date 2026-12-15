import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesMemPart17
import Reductions.SchemesCurves.SchemesCurvesNs936IdealScheme
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSuppSchemePart5
import Reductions.SchemesCurves.SchemesCurvesNs936IdealScheme84
import Reductions.SchemesCurves.SchemesCurvesNs936IdealIdealSchemePart4
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs294
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart31
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurves532
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart57
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart8
import Reductions.SchemesCurves.SchemesCurvesNs936MvpolyPolyIdeal
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesSchemePart26
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart76
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeEq76
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart3
import Reductions.SchemesCurves.SchemesCurvesNs936PullbackSchemesCurvesEq
import Reductions.SchemesCurves.SchemesCurvesNs936DetEq138
import Reductions.SchemesCurves.SchemesCurvesNs936IdealEq484
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart62
import Reductions.SchemesCurves.SchemesCurvesNs936SuppSubsetIdeal
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesIffPart4
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesLePart6
import Reductions.SchemesCurves.SchemesCurvesNs936IdealEqSchemePart7
import Reductions.SchemesCurves.SchemesCurvesNs936IdealPrimeAbs
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesLePart12
import Reductions.SchemesCurves.IdealSheafDataSchemesCurvesEq
import Reductions.SchemesCurves.SchemesCurvesNs936CenterSchemesCurvesNs646
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs350
import Reductions.SchemesCurves.SchemesCurvesNs936GeometrySchemesCurvesEq
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs674
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace SchemesCurvesNs936

section IsWittPropPred

variable (k : Type u) [Field k] {P₁ : Scheme.{u}} (q : P₁ ⟶ Spec (CommRingCat.of k))
  [LocallyOfFiniteType q]

def IsIdealDisjointIdealIffPred (A₁ : P₁.IdealSheafData) (m : ℕ) (H₁ : P₁.IdealSheafData) (x : P₁) : Prop :=
  ∃ U : P₁.Opens, IsAffineOpen U ∧ x ∈ U ∧
    ((Disjoint (IsIdealAbsIdealIffPred2 A₁ m) (U : Set ↥P₁) ∧ idealSchemeIdealDef_4 H₁ U = ⊤) ∨
      (∃ (n : ℕ) (c : SchemesCurvesNs632 q U n) (j : Fin n),
        idealSchemeIdealDef_4 H₁ U = c.mvpolyPolyIdealDef_54 {j} ∧ IsIdealSchemePropPred16 k q A₁ m c j))

theorem schemes_curves_prop_of_ideal_lem_172 (A₁ : P₁.IdealSheafData) (m : ℕ)
    (H₁ : P₁.IdealSheafData) :
    SchemesCurvesNs646 k q A₁ m H₁ ↔ ∀ x : P₁, IsIdealDisjointIdealIffPred k q A₁ m H₁ x :=
  Iff.rfl

end IsWittPropPred

section Transport

private theorem schemes_curves_eq_of_ideal_scheme_lem_422 {Y : Scheme.{u}} {A B : Y.IdealSheafData}
    (h : ∀ V : Y.affineOpens, A.ideal V = B.ideal V) : A = B :=
  Scheme.IdealSheafData.ext (funext h)

private theorem schemes_curves_le_of_ideal_scheme_lem_184 {X : Scheme.{u}} (I J : X.IdealSheafData) :
    I * J ≤ J := by
  rw [schemes_curves_le_of_ideal_scheme_lem_28]
  intro x
  rw [schemes_curves_eq_of_ideal_lem_438]
  exact Ideal.mul_le.2 fun r _ s hs => Ideal.mul_mem_left _ _ hs

private theorem schemes_curves_le_of_ideal_scheme_lem_8 {X : Scheme.{u}} (I J : X.IdealSheafData) :
    I * J ≤ I := by
  rw [schemes_curves_le_of_ideal_scheme_lem_28]
  intro x
  rw [schemes_curves_eq_of_ideal_lem_438]
  exact Ideal.mul_le.2 fun r hr s _ => Ideal.mul_mem_right _ _ hr

private theorem schemes_curves_le_of_ideal_scheme_lem_54 {X : Scheme.{u}} {I J : X.IdealSheafData}
    {U V : X.Opens} (hVU : V ≤ U) (h : idealSchemeIdealDef_4 I U ≤ idealSchemeIdealDef_4 J U) :
    idealSchemeIdealDef_4 I V ≤ idealSchemeIdealDef_4 J V := by
  have hI : ∀ K : X.IdealSheafData,
      idealSchemeIdealDef_4 K V = (idealSchemeIdealDef_4 K U).comap (X.homOfLE hVU) := by
    intro K
    rw [schemes_curves_eq_of_ideal_scheme_lem_962, schemes_curves_eq_of_ideal_scheme_lem_962, ← Scheme.IdealSheafData.comap_comp,
      Scheme.homOfLE_ι]
  rw [hI I, hI J]
  exact Scheme.IdealSheafData.comap_mono _ h

private theorem schemes_curves_eq_of_ideal_scheme_lem_756 {Y : Scheme.{u}} (F T : Y.IdealSheafData)
    (hqc : QuasiCompact (schemeIdealSchemeDef_6 F T)) (hF : F = ⊤) :
    matrixLinearDef_12 F T = T := by
  have := hqc
  refine schemes_curves_eq_of_ideal_scheme_lem_422 (fun V => ?_)
  refine schemes_curves_eq_of_ideal_scheme_lem_894 F T V 1 ?_ isUnit_one
  rw [hF]
  simp

private theorem schemes_curves_eq_of_ideal_scheme_lem_314 {P P₁ : Scheme.{u}} (π : P₁ ⟶ P)
    (Z H : P.IdealSheafData) [QuasiCompact (schemeIdealSchemeDef_16 π Z H)] (V : P.Opens)
    (h_step_hyp_29724 : Z.comap ((π ⁻¹ᵁ V).ι ≫ π) = ⊤) :
    idealSchemeIdealDef_4 (idealIdealSchemeDef_4 π Z H) (π ⁻¹ᵁ V) = idealSchemeIdealDef_4 (H.comap π) (π ⁻¹ᵁ V) := by
  have hqc : QuasiCompact (schemeIdealSchemeDef_6 (Z.comap ((π ⁻¹ᵁ V).ι ≫ π))
      (H.comap ((π ⁻¹ᵁ V).ι ≫ π))) := by
    rw [← schemes_curves_eq_of_ideal_scheme_lem_998]
    exact schemes_curves_prop_of_ideal_scheme_lem_248 π Z H (π ⁻¹ᵁ V)
  have h_exists_hyp_278 : idealIdealSchemeDef_4 ((π ⁻¹ᵁ V).ι ≫ π) Z H = H.comap ((π ⁻¹ᵁ V).ι ≫ π) := by
    rw [schemes_curves_eq_of_ideal_scheme_lem_40]
    exact schemes_curves_eq_of_ideal_scheme_lem_756 _ _ hqc h_step_hyp_29724
  rw [schemes_curves_eq_of_ideal_scheme_lem_514 π Z H (π ⁻¹ᵁ V), h_exists_hyp_278, schemes_curves_eq_of_ideal_scheme_lem_962,
    Scheme.IdealSheafData.comap_comp]

private noncomputable def schemeDef_10 {P P₁ : Scheme.{u}} {k : Type u} [Field k]
    {p : P ⟶ Spec (CommRingCat.of k)} (π : P₁ ⟶ P) {V : P.Opens} {n : ℕ}
    (c : SchemesCurvesNs632 p V n) [IsIso (π ∣_ V)] : SchemesCurvesNs632 (π ≫ p) (π ⁻¹ᵁ V) n where
  map := (π ∣_ V) ≫ c.map
  val_fld_5964 := by
    rw [Category.assoc, c.val_fld_5964, ← Category.assoc, morphismRestrict_ι, Category.assoc]
  val_fld_5402 := by
    have := c.val_fld_5402
    infer_instance

private theorem schemes_curves_dvd_of_scheme_lem_14 {P P₁ : Scheme.{u}} {k : Type u} [Field k]
    {p : P ⟶ Spec (CommRingCat.of k)} (π : P₁ ⟶ P) {V : P.Opens} {n : ℕ}
    (c : SchemesCurvesNs632 p V n) [IsIso (π ∣_ V)] (T : Finset (Fin n)) :
    (schemeDef_10 π c).mvpolyPolyIdealDef_54 T = (c.mvpolyPolyIdealDef_54 T).comap (π ∣_ V) := by
  rw [SchemesCurvesNs632.schemes_curves_eq_of_scheme_lem_210, SchemesCurvesNs632.schemes_curves_eq_of_scheme_lem_210]
  show (idealDef_246 k n T).comap ((π ∣_ V) ≫ c.map) = _
  rw [Scheme.IdealSheafData.comap_comp]

private theorem schemes_curves_exists_of_ideal_scheme_lem_18 {k : Type u} [Field k]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    [AlgebraicGeometry.Smooth p] (A : X.IdealSheafData) (μ : ℕ) (H : X.IdealSheafData)
    (hH : SchemesCurvesNs646 k p A μ H) (x : X) :
    ∃ (U : X.Opens) (_ : x ∈ U) (n : ℕ) (c : SchemesCurvesNs632 p U n),
      idealSchemeIdealDef_4 H U = ⊤ ∨ ∃ j, idealSchemeIdealDef_4 H U = c.mvpolyPolyIdealDef_54 {j} := by
  obtain ⟨U, hU, hxU, h_mem_hyp_3830⟩ := hH x
  rcases h_mem_hyp_3830 with ⟨-, htop⟩ | ⟨n, c, j, h_le_hyp_1604, -⟩
  · obtain ⟨V, h_ne_hyp_412, hxV, hVU, h_step_hyp_28078, ⟨coreArithmeticDef_800⟩⟩ := schemes_curves_exists_of_scheme_lem_24 p x U hxU
    exact ⟨V, hxV, h_ne_hyp_412, coreArithmeticDef_800, Or.inl (schemes_curves_eq_of_ideal_scheme_lem_806 H hVU htop)⟩
  · exact ⟨U, hxU, n, c, Or.inr ⟨j, h_le_hyp_1604⟩⟩

private theorem schemes_curves_prop_of_ideal_scheme_lem_374 {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p] [AlgebraicGeometry.Smooth p]
    (A : X.IdealSheafData) (μ : ℕ) (H : X.IdealSheafData)
    (hH : SchemesCurvesNs646 k p A μ H) :
    SchemesCurvesNs108 p [H] := by
  rw [schemes_curves_prop_of_ideal_scheme_lem_582]
  constructor
  · intro D hD
    simp only [List.mem_singleton] at hD
    subst hD
    exact schemes_curves_prop_of_ideal_lem_132 D
      (fun x => schemes_curves_exists_of_ideal_scheme_lem_18 p A μ D hH x)
  · intro x
    refine schemes_curves_prop_of_ideal_scheme_lem_246 ?_
    obtain ⟨U, hxU, n, c, h_mem_hyp_3830⟩ := schemes_curves_exists_of_ideal_scheme_lem_18 p A μ H hH x
    rcases h_mem_hyp_3830 with htop | ⟨j, hj⟩
    · refine ⟨U, hxU, n, c, (fun _ => none), ?_, ?_, ?_⟩
      · intro i _ i' _ t h1 _
        simp at h1
      · intro i hi _
        have matrix_linear_eq_zero_lem_1390 : i = 0 := Nat.lt_one_iff.mp hi
        subst matrix_linear_eq_zero_lem_1390
        simpa using htop
      · intro i _ t h
        simp at h
    · refine ⟨U, hxU, n, c, (fun i => match i with | 0 => some j | _ => none), ?_, ?_, ?_⟩
      · intro i hi i' hi' t _ _
        have e1 : i = 0 := Nat.lt_one_iff.mp hi
        have e2 : i' = 0 := Nat.lt_one_iff.mp hi'
        omega
      · intro i hi h
        have matrix_linear_eq_zero_lem_1390 : i = 0 := Nat.lt_one_iff.mp hi
        subst matrix_linear_eq_zero_lem_1390
        exact absurd (show (some j : Option (Fin n)) = none from h) (by simp)
      · intro i hi t h
        have matrix_linear_eq_zero_lem_1390 : i = 0 := Nat.lt_one_iff.mp hi
        subst matrix_linear_eq_zero_lem_1390
        have h_step_hyp_17044 : j = t := Option.some.inj (show (some j : Option (Fin n)) = some t from h)
        subst h_step_hyp_17044
        simpa using hj

theorem schemes_curves_prop_of_ideal_scheme_lem_310 (k : Type u) [Field k] [CharZero k] {P P₁ : Scheme.{u}}
    (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    (π : P₁ ⟶ P) [IsLocallyNoetherian P₁] [AlgebraicGeometry.Smooth (π ≫ p)]
    [LocallyOfFiniteType (π ≫ p)] (Z : P.IdealSheafData) (E : List P.IdealSheafData)
    (IsConvexMeasureExistsPred82 : SchemesCurvesBaseNs2 p Z E) (hπ : SchemesCurvesNs742 π Z) (A : P.IdealSheafData) (A₁ : P₁.IdealSheafData)
    (μ : ℕ) (hμ : 1 ≤ μ) (hA : A ≤ Z ^ μ)
    (matrix_linear_mem_lem_1702 : idealIdealSchemeDef_24 π Z ^ μ * A₁ = A.comap π) :
    (idealIdealDef_2 k p A μ).comap π ≤
      idealIdealSchemeDef_24 π Z * idealIdealDef_2 k (π ≫ p) A₁ μ := by
  have hA1 : idealIdealDef_22 π Z A μ hπ hA = A₁ :=
    (schemes_curves_eq_of_ideal_lem_38 π Z A μ hπ hA A₁ matrix_linear_mem_lem_1702).symm
  have h : (idealAbsDef_28 k p (μ - 1) A).comap π ≤
      idealIdealSchemeDef_24 π Z ^ (μ - (μ - 1)) *
        idealAbsDef_28 k (π ≫ p) (μ - 1) (idealIdealDef_22 π Z A μ hπ hA) :=
    schemes_curves_prop_of_ideal_scheme_lem_556 k p π Z E IsConvexMeasureExistsPred82 hπ A μ hA (μ - 1)
      (Nat.sub_le μ 1)
  rw [hA1] at h
  have hμ1 : μ - (μ - 1) = 1 := by omega
  rw [hμ1, pow_one] at h
  rw [schemes_curves_eq_of_ideal_lem_392, schemes_curves_eq_of_ideal_lem_392]
  exact h

theorem schemes_curves_prop_of_ideal_scheme_lem_302 (k : Type u) [Field k] [CharZero k]
    {P P₁ : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    [LocallyOfFiniteType p] (π : P₁ ⟶ P) [IsLocallyNoetherian P₁]
    [AlgebraicGeometry.Smooth (π ≫ p)] [LocallyOfFiniteType (π ≫ p)] (Z : P.IdealSheafData)
    (E : List P.IdealSheafData) (IsConvexMeasureExistsPred82 : SchemesCurvesBaseNs2 p Z E) (hπ : SchemesCurvesNs742 π Z)
    (A : P.IdealSheafData) (A₁ : P₁.IdealSheafData) (μ : ℕ) (hμ : 1 ≤ μ) (hA : A ≤ Z ^ μ)
    (matrix_linear_mem_lem_1702 : idealIdealSchemeDef_24 π Z ^ μ * A₁ = A.comap π) (y : P₁) (hy : y ∈ IsIdealAbsIdealIffPred2 A₁ μ) :
    π.base y ∈ IsIdealAbsIdealIffPred2 A μ := by
  by_contra hcon
  have hsucc : μ - 1 + 1 = μ := by omega
  have hz : idealIdealDef_62 A (π.base y) ≤ ((μ - 1 : ℕ) : ℕ∞) := by
    rw [schemes_curves_iff_of_ideal_scheme_lem_26, hsucc]
    exact hcon
  have hA' : A ≤ Z ^ (μ - 1) := by
    refine le_trans hA ?_
    have deriv_coeff_nat_deg_le_lem_6 : Z ^ μ = Z ^ (μ - 1) * Z := by
      rw [← pow_succ]
      congr 1
      omega
    rw [deriv_coeff_nat_deg_le_lem_6]
    exact schemes_curves_le_of_ideal_scheme_lem_8 _ _
  have h_step_hyp_8266 : idealIdealSchemeDef_24 π Z * A₁ = idealIdealDef_22 π Z A (μ - 1) hπ hA' := by
    refine schemes_curves_eq_of_ideal_lem_38 π Z A (μ - 1) hπ hA' _ ?_
    calc idealIdealSchemeDef_24 π Z ^ (μ - 1) * (idealIdealSchemeDef_24 π Z * A₁)
        = idealIdealSchemeDef_24 π Z ^ (μ - 1 + 1) * A₁ := by rw [pow_succ, mul_assoc]
      _ = A.comap π := by rw [hsucc]; exact matrix_linear_mem_lem_1702
  have h1 := schemes_curves_le_of_ideal_scheme_lem_192 k p π Z E IsConvexMeasureExistsPred82 hπ A (μ - 1) hA' (π.base y) hz y rfl
  rw [← h_step_hyp_8266] at h1
  have hle : idealIdealSchemeDef_24 π Z * A₁ ≤ A₁ := schemes_curves_le_of_ideal_scheme_lem_184 _ _
  have h2 : idealIdealDef_62 A₁ y ≤ ((μ - 1 : ℕ) : ℕ∞) := le_trans (schemes_curves_le_of_ideal_lem_88 hle y) h1
  rw [schemes_curves_iff_of_ideal_scheme_lem_26, hsucc] at h2
  exact h2 hy

theorem schemes_curves_le_of_ideal_supp_lem_6 (k : Type u) [Field k] [CharZero k]
    {P : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    [LocallyOfFiniteType p] (Z : P.IdealSheafData) (E : List P.IdealSheafData)
    (IsConvexMeasureExistsPred82 : SchemesCurvesBaseNs2 p Z E) (A : P.IdealSheafData) (μ : ℕ) (hμ : 1 ≤ μ)
    (hsupp : (Z.support : Set ↥P) ⊆ IsIdealAbsIdealIffPred2 A μ) (H : P.IdealSheafData)
    (hH : SchemesCurvesNs646 k p A μ H) :
    H ≤ Z := by
  have h1 : (Z.support : Set ↥P) ⊆ (H.support : Set ↥P) :=
    hsupp.trans (hH.supp_subset_of_ideal_lem hμ)
  have h2 : (Z.support : Set ↥P) ⊆ IsIdealAbsIdealIffPred2 H 1 := by
    intro x hx
    rw [supp_iff_of_ideal_lem_2]
    exact h1 hx
  have h3 := schemes_curves_le_of_ideal_supp_lem_8 p Z H E IsConvexMeasureExistsPred82 1 h2
  rwa [pow_one] at h3

theorem schemes_curves_prop_of_ideal_scheme_lem_40 (k : Type u) [Field k] [CharZero k]
    {P P₁ : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    [LocallyOfFiniteType p] (π : P₁ ⟶ P) [IsLocallyNoetherian P₁]
    [AlgebraicGeometry.Smooth (π ≫ p)] [LocallyOfFiniteType (π ≫ p)] (Z : P.IdealSheafData)
    (E : List P.IdealSheafData) (IsConvexMeasureExistsPred82 : SchemesCurvesBaseNs2 p Z E) (hπ : SchemesCurvesNs742 π Z)
    (A : P.IdealSheafData) (A₁ : P₁.IdealSheafData) (μ : ℕ) (hμ : 1 ≤ μ) (hA : A ≤ Z ^ μ)
    (matrix_linear_mem_lem_1702 : idealIdealSchemeDef_24 π Z ^ μ * A₁ = A.comap π) (H : P.IdealSheafData)
    [QuasiCompact (schemeIdealSchemeDef_16 π Z H)] {U' : P.Opens} (hU' : IsAffineOpen U')
    {m : ℕ} (c : SchemesCurvesNs632 p U' m) (S : Finset (Fin m)) (j₀ : Fin m) (prop_fld_236 : j₀ ∈ S)
    (hZU : idealSchemeIdealDef_4 Z U' = c.mvpolyPolyIdealDef_54 S)
    (h_le_hyp_1604 : idealSchemeIdealDef_4 H U' = c.mvpolyPolyIdealDef_54 {j₀})
    (h_step_hyp_46074 : c.artinGaloisDef_50 j₀ ∈ (idealIdealDef_2 k p A μ).ideal ⟨U', hU'⟩)
    (x₁ : P₁) (hx₁ : x₁ ∈ π ⁻¹ᵁ U') :
    IsIdealDisjointIdealIffPred k (π ≫ p) A₁ μ (idealIdealSchemeDef_4 π Z H) x₁ := by
  classical
  obtain ⟨s, hs, h_step_hyp_50280⟩ := schemes_curves_exists_of_ideal_scheme_lem_2 π c S hπ hZU x₁ hx₁
  set B := idealSchemeDef_106 π c S hπ hZU s hs with h_step_hyp_21066
  obtain ⟨V, _, hxV, h_step_hyp_26468, h_step_hyp_28078, -⟩ :=
    schemes_curves_exists_of_scheme_lem_24 (π ≫ p) x₁ B.domain h_step_hyp_50280
  have hE : idealSchemeIdealDef_4 (idealIdealSchemeDef_24 π Z) B.domain = B.artin_galois_eq_lem_7100.mvpolyPolyIdealDef_54 {s} :=
    B.schemes_curves_dvd_of_ideal_scheme_lem_2 Z hs hZU
  have h_step_hyp_53988 : SchemesCurvesNs714 (B.artin_galois_eq_lem_7100.mvpolyPolyIdealDef_54 {s}) := by
    refine schemes_curves_prop_of_ideal_lem_92 (p := B.domain.ι ≫ (π ≫ p)) _ (fun x => ?_)
    exact ⟨⊤, trivial, m, B.artin_galois_eq_lem_7100.schemeDef_70 ⊤,
      Or.inr ⟨s, B.artin_galois_eq_lem_7100.schemes_curves_eq_of_scheme_lem_1118 ⊤ {s}⟩⟩
  have key : idealSchemeIdealDef_4 (H.comap π) B.domain ≤
      B.artin_galois_eq_lem_7100.mvpolyPolyIdealDef_54 {s} * idealSchemeIdealDef_4 (idealIdealDef_2 k (π ≫ p) A₁ μ) B.domain := by
    have h1 : idealSchemeIdealDef_4 (H.comap π) B.domain
        ≤ idealSchemeIdealDef_4 ((idealIdealDef_2 k p A μ).comap π) B.domain := by
      rw [B.schemes_curves_eq_of_ideal_lem_316 H, B.schemes_curves_eq_of_ideal_lem_316 (idealIdealDef_2 k p A μ)]
      refine Scheme.IdealSheafData.comap_mono _ ?_
      rw [h_le_hyp_1604]
      exact (schemes_curves_iff_of_ideal_lem_8 k p hU' c j₀
        (idealIdealDef_2 k p A μ)).2 h_step_hyp_46074
    have h2 : idealSchemeIdealDef_4 ((idealIdealDef_2 k p A μ).comap π) B.domain ≤
        idealSchemeIdealDef_4 (idealIdealSchemeDef_24 π Z * idealIdealDef_2 k (π ≫ p) A₁ μ) B.domain :=
      Scheme.IdealSheafData.comap_mono _
        (schemes_curves_prop_of_ideal_scheme_lem_310 k p π Z E IsConvexMeasureExistsPred82 hπ A A₁ μ hμ hA matrix_linear_mem_lem_1702)
    have hmul : idealSchemeIdealDef_4 (idealIdealSchemeDef_24 π Z * idealIdealDef_2 k (π ≫ p) A₁ μ) B.domain =
        idealSchemeIdealDef_4 (idealIdealSchemeDef_24 π Z) B.domain *
          idealSchemeIdealDef_4 (idealIdealDef_2 k (π ≫ p) A₁ μ) B.domain :=
      Scheme.IdealSheafData.schemes_curves_eq_of_ideal_lem_502 _ _ _
    rw [hmul, hE] at h2
    exact h1.trans h2
  by_cases hj : j₀ = s
  · have h_step_hyp_16268 : idealSchemeIdealDef_4 H U' = c.mvpolyPolyIdealDef_54 {s} := by rw [h_le_hyp_1604, hj]
    have hcomap : idealSchemeIdealDef_4 (H.comap π) B.domain = B.artin_galois_eq_lem_7100.mvpolyPolyIdealDef_54 {s} :=
      B.schemes_curves_eq_of_ideal_lem_510 H h_step_hyp_16268
    have hST : idealSchemeIdealDef_4 (idealIdealSchemeDef_4 π Z H) B.domain        = ⊤ :=
      B.schemes_curves_eq_of_ideal_lem_218 Z H hs hZU h_step_hyp_16268
    have htop : idealSchemeIdealDef_4 (idealIdealDef_2 k (π ≫ p) A₁ μ)       B.domain = ⊤ := by
      refine top_le_iff.1 (h_step_hyp_53988.schemes_curves_le_of_ideal_lem_114 ?_)
      rw [Scheme.IdealSheafData.mul_top]
      exact le_trans (le_of_eq hcomap.symm) key
    have hdisj : Disjoint (IsIdealAbsIdealIffPred2 A₁ μ) ((V : Set ↥P₁)) := by
      rw [Set.disjoint_left]
      intro x hxc hxV
      have hx1 : x ∈ (idealIdealDef_2 k (π ≫ p) A₁ μ).support  :=
        supp_mem_of_ideal_lem_2 k (π ≫ p)                              A₁ hμ hxc
      exact supp_prop_of_ideal_scheme_lem_2 _ B.domain                         htop x (h_step_hyp_26468 hxV) hx1
    exact ⟨V, h_step_hyp_28078, hxV, Or.inl ⟨hdisj, schemes_curves_eq_of_ideal_scheme_lem_806     _ h_step_hyp_26468 hST⟩⟩
  · have hcomap : idealSchemeIdealDef_4 (H.comap π) B.domain =
        B.artin_galois_eq_lem_7100.mvpolyPolyIdealDef_54 {j₀} * B.artin_galois_eq_lem_7100.mvpolyPolyIdealDef_54 {s} :=
      B.schemes_curves_eq_of_ideal_lem_356 H j₀ prop_fld_236 hj h_le_hyp_1604
    have hST : idealSchemeIdealDef_4 (idealIdealSchemeDef_4 π Z H) B.domain = B.artin_galois_eq_lem_7100.mvpolyPolyIdealDef_54 {j₀} :=
      B.schemes_curves_eq_of_ideal_lem_92 Z H hs hZU j₀ prop_fld_236 hj h_le_hyp_1604
    have matrix_eq_lem_588 : B.artin_galois_eq_lem_7100.mvpolyPolyIdealDef_54 {j₀} ≤
        idealSchemeIdealDef_4 (idealIdealDef_2 k (π ≫ p) A₁ μ) B.domain := by
      refine h_step_hyp_53988.schemes_curves_le_of_ideal_lem_114 ?_
      rw [mul_comm (B.artin_galois_eq_lem_7100.mvpolyPolyIdealDef_54 {s}) (B.artin_galois_eq_lem_7100.mvpolyPolyIdealDef_54 {j₀})]
      exact le_trans (le_of_eq hcomap.symm) key
    have h_step_hyp_21596 : idealSchemeIdealDef_4 (idealIdealSchemeDef_4 π Z H) V =
        (B.artin_galois_eq_lem_7100.core_arithmetic_prop_of_inj_lem h_step_hyp_26468).mvpolyPolyIdealDef_54 {j₀} :=
      schemes_curves_eq_of_ideal_lem_314 h_step_hyp_26468 B.artin_galois_eq_lem_7100 (idealIdealSchemeDef_4 π Z H) {j₀} hST
    refine ⟨V, h_step_hyp_28078, hxV, Or.inr ⟨m, B.artin_galois_eq_lem_7100.core_arithmetic_prop_of_inj_lem h_step_hyp_26468, j₀, h_step_hyp_21596, ?_⟩⟩
    show (B.artin_galois_eq_lem_7100.core_arithmetic_prop_of_inj_lem h_step_hyp_26468).mvpolyPolyIdealDef_54 {j₀} ≤
      idealSchemeIdealDef_4 (idealIdealDef_2 k (π ≫ p) A₁ μ) V
    have h4 : idealSchemeIdealDef_4 (idealIdealSchemeDef_4 π Z H) B.domain ≤
        idealSchemeIdealDef_4 (idealIdealDef_2 k (π ≫ p) A₁ μ) B.domain := by
      rw [hST]; exact matrix_eq_lem_588
    have h5 := schemes_curves_le_of_ideal_scheme_lem_54 h_step_hyp_26468 h4
    rw [← h_step_hyp_21596]
    exact h5

theorem schemes_curves_prop_of_ideal_supp_lem_60 (k : Type u) [Field k] [CharZero k]
    {P P₁ : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    [LocallyOfFiniteType p] (π : P₁ ⟶ P) [IsLocallyNoetherian P₁]
    [AlgebraicGeometry.Smooth (π ≫ p)] [LocallyOfFiniteType (π ≫ p)] (Z : P.IdealSheafData)
    (E : List P.IdealSheafData) (IsConvexMeasureExistsPred82 : SchemesCurvesBaseNs2 p Z E) (hπ : SchemesCurvesNs742 π Z)
    (A : P.IdealSheafData) (A₁ : P₁.IdealSheafData) (μ : ℕ) (hμ : 1 ≤ μ)
    (hsupp : (Z.support : Set ↥P) ⊆ IsIdealAbsIdealIffPred2 A μ) (hA : A ≤ Z ^ μ)
    (matrix_linear_mem_lem_1702 : idealIdealSchemeDef_24 π Z ^ μ * A₁ = A.comap π) (H : P.IdealSheafData)
    [QuasiCompact (schemeIdealSchemeDef_16 π Z H)]
    (hH : SchemesCurvesNs646 k p A μ H) (x₁ : P₁) (hx₁ : π.base x₁ ∈ Z.support) :
    IsIdealDisjointIdealIffPred k (π ≫ p) A₁ μ (idealIdealSchemeDef_4 π Z H) x₁ := by
  classical
  have h_mem_hyp_1534 : π.base x₁ ∈ IsIdealAbsIdealIffPred2 A μ := hsupp hx₁
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 : AlgebraicGeometry.Smooth (Z.subschemeι ≫ p) :=
    schemes_curves_prop_of_ideal_lem_78 Z E IsConvexMeasureExistsPred82
  have h_step_hyp_59212 : SchemesCurvesBaseNs2 p Z ([] : List P.IdealSheafData) := schemes_curves_prop_of_ideal_scheme_lem_178 p Z
  have h_mem_hyp_2262 : H ≤ Z := schemes_curves_le_of_ideal_supp_lem_6 k p Z E IsConvexMeasureExistsPred82 A μ hμ hsupp H hH
  have h_step_hyp_59650 : SchemesCurvesNs108 p (H :: ([] : List P.IdealSheafData)) :=
    schemes_curves_prop_of_ideal_scheme_lem_374 p A μ H hH
  obtain ⟨U, hU, h_mem_hyp_1992, m, c, convexMeasureDef_462, S, m', c', ideal_zmod_eventually_lem, IsCombinatoricsGraphLtPred34, hZU, h_le_hyp_1604, val_fld_5684, _, h_step_hyp_11432, hj0⟩ :=
    schemes_curves_exists_of_ideal_supp_lem p Z H [] h_step_hyp_59650 h_step_hyp_59212 h_mem_hyp_2262 (π.base x₁) hx₁
  have h_mem_hyp_2586 : ∀ i ∈ S, c.artinGaloisDef_50 i ∈ (hU.primeIdealOf ⟨π.base x₁, h_mem_hyp_1992⟩).asIdeal := by
    intro i hi
    have h1 : Z.ideal ⟨U, hU⟩ = Ideal.span (c.artinGaloisDef_50 '' (S : Set (Fin m))) :=
      c.ideal_eq_lem_158 hU Z S hZU
    have h2 : c.artinGaloisDef_50 i ∈ Z.ideal ⟨U, hU⟩ := by
      rw [h1]
      exact Ideal.subset_span ⟨i, hi, rfl⟩
    exact ideal_le_of_supp_lem Z hU h_mem_hyp_1992 hx₁ h2
  obtain ⟨a, hcoeff, j, h_mem_hyp_3684, haj, -⟩ :=
    schemes_curves_prop_of_ideal_supp_lem_18 p hU h_mem_hyp_1992 c convexMeasureDef_462 S c' ideal_zmod_eventually_lem IsCombinatoricsGraphLtPred34 Z H [] hx₁ val_fld_5684 hZU h_le_hyp_1604 h_step_hyp_11432
      hj0 h_mem_hyp_2262
  obtain ⟨V, hV, hVU, hzV, coreArithmeticDef_800, h_ne_zero_hyp_144, hcj, h_val_hyp_190⟩ :=
    schemes_curves_exists_of_ideal_scheme_lem_14 p hU c h_mem_hyp_1992 S a j h_mem_hyp_3684 h_mem_hyp_2586 haj
  have h_step_hyp_16490 : idealSchemeIdealDef_4 Z V = coreArithmeticDef_800.mvpolyPolyIdealDef_54 S := by
    refine schemes_curves_eq_of_ideal_scheme_lem_210 hV coreArithmeticDef_800 Z S ?_
    have h1 : Z.ideal ⟨U, hU⟩ = Ideal.span (c.artinGaloisDef_50 '' (S : Set (Fin m))) :=
      c.ideal_eq_lem_158 hU Z S hZU
    have h2 := ideal_eq_of_scheme_lem_54 Z hU hV hVU (c.artinGaloisDef_50 '' (S : Set (Fin m))) h1
    rw [h2, Set.image_image]
    rw [← ideal_sum_mem_lem
      (fun i => (P.presheaf.map (homOfLE hVU).op).hom (c.artinGaloisDef_50 i)) S
      (fun i => (P.presheaf.map (homOfLE hVU).op).hom (a i)) j h_mem_hyp_3684 h_val_hyp_190]
    congr 1
    refine Set.image_congr ?_
    intro i hi
    by_cases hij : i = j
    · subst hij
      rw [Function.update_self, hcj, map_sum]
      exact Finset.sum_congr rfl (fun t _ => (map_mul _ _ _).symm)
    · rw [Function.update_of_ne hij, h_ne_zero_hyp_144 i hij]
  have val_fld_5230 : idealSchemeIdealDef_4 H V = coreArithmeticDef_800.mvpolyPolyIdealDef_54 {j} := by
    refine schemes_curves_eq_of_ideal_scheme_lem_210 hV coreArithmeticDef_800 H {j} ?_
    have h1 : H.ideal ⟨U, hU⟩ =
        Ideal.span (c'.artinGaloisDef_50 '' ((({ideal_zmod_eventually_lem} : Finset (Fin m')) : Set (Fin m')))) :=
      c'.ideal_eq_lem_158 hU H {ideal_zmod_eventually_lem} h_le_hyp_1604
    have h2 := ideal_eq_of_scheme_lem_54 H hU hV hVU _ h1
    have matrix_linear_le_lem_796 : (P.presheaf.map (homOfLE hVU).op).hom (c'.artinGaloisDef_50 ideal_zmod_eventually_lem) = coreArithmeticDef_800.artinGaloisDef_50 j := by
      rw [hcoeff, hcj]
    rw [h2]
    simp only [Finset.coe_singleton, Set.image_singleton, matrix_linear_le_lem_796]
  obtain ⟨W, hW, h_le_hyp_14420, h_mem_hyp_3830⟩ := hH (π.base x₁)
  have h_le_hyp_9104 : idealSchemeIdealDef_4 H W ≤ idealSchemeIdealDef_4 (idealIdealDef_2 k p A μ) W := by
    rcases h_mem_hyp_3830 with ⟨hdisj, -⟩ | ⟨h_norm_hyp_138, coreArithmeticDef_1054, injDef_42, h_le_hyp_8184, h_step_hyp_55910⟩
    · exact absurd h_le_hyp_14420 (Set.disjoint_left.mp hdisj h_mem_hyp_1534)
    · rw [h_le_hyp_8184]
      exact h_step_hyp_55910
  obtain ⟨V', _, h_mem_hyp_334, h_step_hyp_21966, h_step_hyp_21732, -⟩ :=
    schemes_curves_exists_of_scheme_lem_24 p (π.base x₁) (V ⊓ W) ⟨hzV, h_le_hyp_14420⟩
  have h_le_hyp_8312 : V' ≤ V := fun y hy => (h_step_hyp_21966 hy).1
  have h_le_hyp_5196 : V' ≤ W := fun y hy => (h_step_hyp_21966 hy).2
  have h_step_hyp_23030 : idealSchemeIdealDef_4 Z V' = (coreArithmeticDef_800.core_arithmetic_prop_of_inj_lem h_le_hyp_8312).mvpolyPolyIdealDef_54 S :=
    schemes_curves_eq_of_ideal_lem_314 h_le_hyp_8312 coreArithmeticDef_800 Z S h_step_hyp_16490
  have h_step_hyp_55474 : idealSchemeIdealDef_4 H V' = (coreArithmeticDef_800.core_arithmetic_prop_of_inj_lem h_le_hyp_8312).mvpolyPolyIdealDef_54 {j} :=
    schemes_curves_eq_of_ideal_lem_314 h_le_hyp_8312 coreArithmeticDef_800 H {j} val_fld_5230
  have h_mem_hyp_4062 : (coreArithmeticDef_800.core_arithmetic_prop_of_inj_lem h_le_hyp_8312).artinGaloisDef_50 j ∈ (idealIdealDef_2 k p A μ).ideal ⟨V', h_step_hyp_21732⟩ := by
    refine (schemes_curves_iff_of_ideal_lem_8 k p h_step_hyp_21732 (coreArithmeticDef_800.core_arithmetic_prop_of_inj_lem h_le_hyp_8312) j
      (idealIdealDef_2 k p A μ)).1 ?_
    rw [← h_step_hyp_55474]
    exact schemes_curves_le_of_ideal_scheme_lem_54 h_le_hyp_5196 h_le_hyp_9104
  exact schemes_curves_prop_of_ideal_scheme_lem_40 k p π Z E IsConvexMeasureExistsPred82 hπ A A₁ μ hμ hA matrix_linear_mem_lem_1702 H
    h_step_hyp_21732 (coreArithmeticDef_800.core_arithmetic_prop_of_inj_lem h_le_hyp_8312) S j h_mem_hyp_3684 h_step_hyp_23030 h_step_hyp_55474 h_mem_hyp_4062 x₁ h_mem_hyp_334

theorem schemes_curves_prop_of_ideal_scheme_lem_458 (k : Type u) [Field k] [CharZero k]
    {P P₁ : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    [LocallyOfFiniteType p] (π : P₁ ⟶ P) [IsLocallyNoetherian P₁]
    [AlgebraicGeometry.Smooth (π ≫ p)] [LocallyOfFiniteType (π ≫ p)] (Z : P.IdealSheafData)
    (E : List P.IdealSheafData) (IsConvexMeasureExistsPred82 : SchemesCurvesBaseNs2 p Z E) (hπ : SchemesCurvesNs742 π Z)
    (A : P.IdealSheafData) (A₁ : P₁.IdealSheafData) (μ : ℕ) (hμ : 1 ≤ μ) (hA : A ≤ Z ^ μ)
    (matrix_linear_mem_lem_1702 : idealIdealSchemeDef_24 π Z ^ μ * A₁ = A.comap π) (H : P.IdealSheafData)
    [QuasiCompact (schemeIdealSchemeDef_16 π Z H)]
    (hH : SchemesCurvesNs646 k p A μ H) (x₁ : P₁) (hx₁ : π.base x₁ ∉ Z.support) :
    IsIdealDisjointIdealIffPred k (π ≫ p) A₁ μ (idealIdealSchemeDef_4 π Z H) x₁ := by
  classical
  obtain ⟨U, hU, hxU, h_mem_hyp_3830⟩ := hH (π.base x₁)
  have hxc : π.base x₁ ∈ Z.support.compl := hx₁
  obtain ⟨V, _, hxV, h_step_hyp_33630, h_step_hyp_28078, -⟩ :=
    schemes_curves_exists_of_scheme_lem_24 p (π.base x₁) (U ⊓ Z.support.compl) ⟨hxU, hxc⟩
  have hVU : V ≤ U := fun y hy => (h_step_hyp_33630 hy).1
  have h_mem_hyp_622 : x₁ ∈ π ⁻¹ᵁ V := hxV
  have h_step_hyp_29408 : ∀ K : P.IdealSheafData,
      idealSchemeIdealDef_4 (K.comap π) (π ⁻¹ᵁ V) = (idealSchemeIdealDef_4 K V).comap (π ∣_ V) := by
    intro K
    rw [schemes_curves_eq_of_ideal_scheme_lem_962, schemes_curves_eq_of_ideal_scheme_lem_962, ← Scheme.IdealSheafData.comap_comp,
      ← Scheme.IdealSheafData.comap_comp, morphismRestrict_ι]
  have h_step_hyp_29724 : Z.comap ((π ⁻¹ᵁ V).ι ≫ π) = ⊤ := by
    rw [Scheme.IdealSheafData.comap_comp]
    refine schemes_curves_eq_of_ideal_supp_lem_40 _ (Z.comap π) (fun y => ?_)
    show (y.1 : ↥P₁) ∉ (Z.comap π).support
    have hy : π.base y.1 ∈ V := y.2
    rw [Scheme.IdealSheafData.support_comap]
    exact (h_step_hyp_33630 hy).2
  have hST : idealSchemeIdealDef_4 (idealIdealSchemeDef_4 π Z H) (π ⁻¹ᵁ V) =
      idealSchemeIdealDef_4 (H.comap π) (π ⁻¹ᵁ V) :=
    schemes_curves_eq_of_ideal_scheme_lem_314 π Z H V h_step_hyp_29724
  rcases h_mem_hyp_3830 with ⟨hdisj, h_step_hyp_55760⟩ | ⟨n, c, j₀, h_le_hyp_1604, matrix_eq_lem_588⟩
  · obtain ⟨V₁, _, h_step_hyp_21726, h_step_hyp_29428, h_step_hyp_1278, -⟩ :=
      schemes_curves_exists_of_scheme_lem_24 (π ≫ p) x₁ (π ⁻¹ᵁ V) h_mem_hyp_622
    refine ⟨V₁, h_step_hyp_1278, h_step_hyp_21726, Or.inl ⟨?_, ?_⟩⟩
    · rw [Set.disjoint_left]
      intro y hy hyV
      have h1 : π.base y ∈ IsIdealAbsIdealIffPred2 A μ :=
        schemes_curves_prop_of_ideal_scheme_lem_302 k p π Z E IsConvexMeasureExistsPred82 hπ A A₁ μ hμ hA matrix_linear_mem_lem_1702 y hy
      have h2 : π.base y ∈ V := h_step_hyp_29428 hyV
      exact (Set.disjoint_left.mp hdisj h1) (hVU h2)
    · have h3 : idealSchemeIdealDef_4 (H.comap π) (π ⁻¹ᵁ V) = ⊤ :=
        schemes_curves_eq_of_ideal_scheme_lem_556 π V H (schemes_curves_eq_of_ideal_scheme_lem_806 H hVU h_step_hyp_55760)
      have h4 : idealSchemeIdealDef_4 (idealIdealSchemeDef_4 π Z H) (π ⁻¹ᵁ V) = ⊤ := by rw [hST, h3]
      exact schemes_curves_eq_of_ideal_scheme_lem_806 _ h_step_hyp_29428 h4
  · have val_fld_5230 : idealSchemeIdealDef_4 H V = (c.core_arithmetic_prop_of_inj_lem hVU).mvpolyPolyIdealDef_54 {j₀} :=
      schemes_curves_eq_of_ideal_lem_314 hVU c H {j₀} h_le_hyp_1604
    have h_step_hyp_16490 : Z.comap V.ι = ⊤ := by
      refine schemes_curves_eq_of_ideal_supp_lem_40 V.ι Z (fun y => ?_)
      show (y.1 : ↥P) ∉ Z.support
      exact (h_step_hyp_33630 y.2).2
    have h_step_hyp_39756 : IsIso (π ∣_ V) := by
      have hb := hπ.core_arithmetic_prop_of_inj_lem V
      rw [h_step_hyp_16490] at hb
      exact hb.schemes_curves_prop_of_ideal_scheme_lem_276
    have h_step_hyp_21596 : idealSchemeIdealDef_4 (idealIdealSchemeDef_4 π Z H) (π ⁻¹ᵁ V) =
        (schemeDef_10 π (c.core_arithmetic_prop_of_inj_lem hVU)).mvpolyPolyIdealDef_54 {j₀} := by
      rw [hST, h_step_hyp_29408 H, val_fld_5230, schemes_curves_dvd_of_scheme_lem_14]
    have h_le_hyp_9866 : (schemeDef_10 π (c.core_arithmetic_prop_of_inj_lem hVU)).mvpolyPolyIdealDef_54 {j₀} ≤
        idealSchemeIdealDef_4 (idealIdealDef_2 k (π ≫ p) A₁ μ) (π ⁻¹ᵁ V) := by
      have h1 : idealSchemeIdealDef_4 H V ≤ idealSchemeIdealDef_4 (idealIdealDef_2 k p A μ) V := by
        refine schemes_curves_le_of_ideal_scheme_lem_54 hVU ?_
        rw [h_le_hyp_1604]
        exact matrix_eq_lem_588
      have h2 : (schemeDef_10 π (c.core_arithmetic_prop_of_inj_lem hVU)).mvpolyPolyIdealDef_54 {j₀} ≤
          idealSchemeIdealDef_4 ((idealIdealDef_2 k p A μ).comap π) (π ⁻¹ᵁ V) := by
        rw [schemes_curves_dvd_of_scheme_lem_14, h_step_hyp_29408 (idealIdealDef_2 k p A μ), ← val_fld_5230]
        exact Scheme.IdealSheafData.comap_mono _ h1
      refine h2.trans ?_
      refine Scheme.IdealSheafData.comap_mono _ ?_
      refine le_trans (schemes_curves_prop_of_ideal_scheme_lem_310 k p π Z E IsConvexMeasureExistsPred82 hπ A A₁ μ hμ hA matrix_linear_mem_lem_1702) ?_
      exact schemes_curves_le_of_ideal_scheme_lem_184 _ _
    obtain ⟨V₁, _, h_step_hyp_21726, h_step_hyp_29428, h_step_hyp_1278, -⟩ :=
      schemes_curves_exists_of_scheme_lem_24 (π ≫ p) x₁ (π ⁻¹ᵁ V) h_mem_hyp_622
    have h_step_hyp_20394 : idealSchemeIdealDef_4 (idealIdealSchemeDef_4 π Z H) V₁ =
        ((schemeDef_10 π (c.core_arithmetic_prop_of_inj_lem hVU)).core_arithmetic_prop_of_inj_lem h_step_hyp_29428).mvpolyPolyIdealDef_54 {j₀} :=
      schemes_curves_eq_of_ideal_lem_314 h_step_hyp_29428 (schemeDef_10 π (c.core_arithmetic_prop_of_inj_lem hVU))
        (idealIdealSchemeDef_4 π Z H) {j₀} h_step_hyp_21596
    refine ⟨V₁, h_step_hyp_1278, h_step_hyp_21726,
      Or.inr ⟨n, (schemeDef_10 π (c.core_arithmetic_prop_of_inj_lem hVU)).core_arithmetic_prop_of_inj_lem h_step_hyp_29428, j₀, h_step_hyp_20394, ?_⟩⟩
    show ((schemeDef_10 π (c.core_arithmetic_prop_of_inj_lem hVU)).core_arithmetic_prop_of_inj_lem h_step_hyp_29428).mvpolyPolyIdealDef_54 {j₀} ≤
      idealSchemeIdealDef_4 (idealIdealDef_2 k (π ≫ p) A₁ μ) V₁
    have h4 : idealSchemeIdealDef_4 (idealIdealSchemeDef_4 π Z H) (π ⁻¹ᵁ V) ≤
        idealSchemeIdealDef_4 (idealIdealDef_2 k (π ≫ p) A₁ μ) (π ⁻¹ᵁ V) := by
      rw [h_step_hyp_21596]
      exact h_le_hyp_9866
    have h5 := schemes_curves_le_of_ideal_scheme_lem_54 h_step_hyp_29428 h4
    rw [← h_step_hyp_20394]
    exact h5

theorem schemes_curves_prop_of_ideal_supp_lem_46 (k : Type u) [Field k]
    [CharZero k] {P P₁ : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p] (π : P₁ ⟶ P) [IsLocallyNoetherian P₁]
    [LocallyOfFiniteType (π ≫ p)] (Z : P.IdealSheafData) (E : List P.IdealSheafData)
    (IsConvexMeasureExistsPred82 : SchemesCurvesBaseNs2 p Z E) (hπ : SchemesCurvesNs742 π Z) (A : P.IdealSheafData)
    (A₁ : P₁.IdealSheafData) (μ : ℕ) (hμ : 1 ≤ μ)
    (hsupp : (Z.support : Set ↥P) ⊆ IsIdealAbsIdealIffPred2 A μ)
    (matrix_linear_mem_lem_1702 : idealIdealSchemeDef_24 π Z ^ μ * A₁ = A.comap π) (H : P.IdealSheafData)
    [QuasiCompact (schemeIdealSchemeDef_16 π Z H)]
    (hH : SchemesCurvesNs646 k p A μ H) :
    SchemesCurvesNs646 k (π ≫ p) A₁ μ (idealIdealSchemeDef_4 π Z H) := by
  have : AlgebraicGeometry.Smooth (π ≫ p) := schemes_curves_prop_lem_546 IsConvexMeasureExistsPred82 hπ
  have hA : A ≤ Z ^ μ := schemes_curves_le_of_ideal_supp_lem_8 p Z A E IsConvexMeasureExistsPred82 μ hsupp
  intro x₁
  by_cases hx : π.base x₁ ∈ Z.support
  · exact schemes_curves_prop_of_ideal_supp_lem_60 k p π Z E IsConvexMeasureExistsPred82 hπ A A₁ μ hμ hsupp hA
      matrix_linear_mem_lem_1702 H hH x₁ hx
  · exact schemes_curves_prop_of_ideal_scheme_lem_458 k p π Z E IsConvexMeasureExistsPred82 hπ A A₁ μ hμ hA
      matrix_linear_mem_lem_1702 H hH x₁ hx

theorem schemes_curves_prop_of_ideal_scheme_lem_224 (k : Type u) [Field k] [CharZero k]
    {P P₁ : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    [LocallyOfFiniteType p] (π : P₁ ⟶ P) [IsLocallyNoetherian P₁] [LocallyOfFiniteType (π ≫ p)]
    (Z : P.IdealSheafData) (E : List P.IdealSheafData) (IsConvexMeasureExistsPred82 : SchemesCurvesBaseNs2 p Z E)
    (hπ : SchemesCurvesNs742 π Z) (A : P.IdealSheafData) (A₁ : P₁.IdealSheafData) (μ : ℕ) (hμ : 1 ≤ μ)
    (h_step_hyp_42294 : ∀ x : P, idealIdealDef_62 A x ≤ (μ : ℕ∞))
    (hsupp : (Z.support : Set ↥P) ⊆ IsIdealAbsIdealIffPred2 A μ)
    (matrix_linear_mem_lem_1702 : idealIdealSchemeDef_24 π Z ^ μ * A₁ = A.comap π) (H : P.IdealSheafData) :
    SchemesCurvesNs646 k p A μ H →
      SchemesCurvesNs646 k (π ≫ p) A₁ μ (idealIdealSchemeDef_4 π Z H) := by
  intro hH
  exact schemes_curves_prop_of_ideal_supp_lem_46 k p π Z E IsConvexMeasureExistsPred82 hπ A A₁ μ hμ
    hsupp matrix_linear_mem_lem_1702 H hH

end Transport

end SchemesCurvesNs936
