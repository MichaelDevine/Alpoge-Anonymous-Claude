import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs810
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart2
import Reductions.SchemesCurves.SchemesCurvesNs936MvpolyPolyIdeal
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart3
import Reductions.SchemesCurves.SchemesCurvesNs936IdealPrimeAbs
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesLePart12
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart32
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart42
import Reductions.SchemesCurves.SchemesCurvesNs936CenterSchemesCurvesNs646
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs350
import Reductions.SchemesCurves.SchemesCurvesNs936GeometrySchemesCurvesEq
import Reductions.SchemesCurves.SchemesCurvesNs936IdealIdealIff
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeClosedScheme
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesSchemePart24
import Reductions.SchemesCurves.SchemesCurvesNs936Scheme112
import Reductions.SchemesCurves.SchemesCurvesNs936SplittingIdealIdeal52
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart10
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesSchemePart27
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart53
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeStruct34
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeEq106
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart60
import Reductions.SchemesCurves.SchemesCurvesNs936IdealScheme66
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesPred78
import Reductions.SchemesCurves.SchemesCurvesNs936IdealEqSchemePart3
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesLePart7
import Reductions.SchemesCurves.SchemesCurvesNs936AppendIdealIdealLe
import Reductions.SchemesCurves.SchemesCurvesNs936SuppEqIdealPart2
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs356
import Reductions.SchemesCurves.SchemesCurvesNs936DataSchemesCurvesNs506
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesIdealPart11
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs430
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSuppScheme
import Reductions.SchemesCurves.SchemesCurvesNs936CoreArithmeticEq
import Reductions.SchemesCurves.SchemesCurvesNs936IdealAbs8
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs674
import Reductions.SchemesCurves.SchemesCurvesNs936Abs482
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart85
import Reductions.SchemesCurves.SchemesCurvesNs936IdealIffPrime
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemesCurvesNs936

theorem schemes_curves_eq_of_ideal_scheme_lem_538 (k : Type u) [Field k] {P Y : Scheme.{u}}
    (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    [AlgebraicGeometry.LocallyOfFiniteType p]
    (g : Y ⟶ P) [AlgebraicGeometry.Smooth g]
    [AlgebraicGeometry.LocallyOfFiniteType (g ≫ p)]
    (A : P.IdealSheafData) (μ : ℕ) :
    idealIdealDef_2 k (g ≫ p) (A.comap g) μ = (idealIdealDef_2 k p A μ).comap g := by
  unfold idealIdealDef_2
  exact schemes_curves_eq_of_ideal_scheme_lem_64 k p g (μ - 1) A

private theorem schemes_curves_eq_of_ideal_scheme_lem_350 {P Y : Scheme.{u}} (g : Y ⟶ P) (J : P.IdealSheafData)
    (U : P.Opens) (V : Y.Opens) (hVU : V ≤ (TopologicalSpace.Opens.map g.base).obj U) :
    idealSchemeIdealDef_4 (J.comap g) V =
      (idealSchemeIdealDef_4 J U).comap (Y.homOfLE hVU ≫ morphismRestrict g U) := by
  have key : V.ι ≫ g = (Y.homOfLE hVU ≫ morphismRestrict g U) ≫ U.ι := by
    rw [Category.assoc, AlgebraicGeometry.morphismRestrict_ι, ← Category.assoc,
      AlgebraicGeometry.Scheme.homOfLE_ι]
  unfold SchemesCurvesNs936.idealSchemeIdealDef_4
  rw [← AlgebraicGeometry.Scheme.IdealSheafData.comap_comp,
    ← AlgebraicGeometry.Scheme.IdealSheafData.comap_comp, key]

private theorem schemes_curves_eq_of_scheme_lem_520 {k : Type u} [Field k] {P Y : Scheme.{u}}
    {p : P ⟶ Spec (CommRingCat.of k)} (g : Y ⟶ P) [AlgebraicGeometry.Etale g]
    {U : P.Opens} {V : Y.Opens} (hVU : V ≤ (TopologicalSpace.Opens.map g.base).obj U) {n : ℕ}
    (c : SchemesCurvesNs632 p U n) (j : Fin n) :
    ((SchemesCurvesNs632.schemeDef_228 g c).core_arithmetic_prop_of_inj_lem hVU).mvpolyPolyIdealDef_54 {j} =
      (c.mvpolyPolyIdealDef_54 {j}).comap (Y.homOfLE hVU ≫ morphismRestrict g U) := by
  unfold SchemesCurvesNs936.SchemesCurvesNs632.mvpolyPolyIdealDef_54
  simp [SchemesCurvesNs632.matrix_linear_eq_of_submodule_matrix_lem, SchemesCurvesNs632.schemes_curves_eq_of_scheme_lem_368]

theorem SchemesCurvesNs646.schemes_curves_prop_of_ideal_scheme_lem_58 (k : Type u) [Field k] [CharZero k]
    {P Y : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    [AlgebraicGeometry.LocallyOfFiniteType p]
    (g : Y ⟶ P) [AlgebraicGeometry.Etale g]
    [AlgebraicGeometry.LocallyOfFiniteType (g ≫ p)]
    (A H : P.IdealSheafData) (μ : ℕ)
    (h : SchemesCurvesNs646 k p A μ H) :
    SchemesCurvesNs646 k (g ≫ p) (A.comap g) μ (H.comap g) := by
  rw [disjoint_exists_of_ideal_lem] at h ⊢
  intro y
  obtain ⟨U, h_step_hyp_37136, hyU, h_mem_hyp_3830⟩ := h (g.base y)
  have h_mem_hyp_4376 : y ∈ (TopologicalSpace.Opens.map g.base).obj U := hyU
  obtain ⟨V, h_step_hyp_28078, hyV, hVU⟩ := exists_isAffineOpen_mem_and_subset h_mem_hyp_4376
  refine ⟨V, h_step_hyp_28078, hyV, ?_⟩
  rcases h_mem_hyp_3830 with ⟨hdisj, htop⟩ | ⟨n, c, j, h_step_hyp_46074, matrix_eq_lem_588⟩
  · refine Or.inl ⟨?_, ?_⟩
    · rw [schemes_curves_eq_of_ideal_scheme_lem_246 k p g A μ, Set.disjoint_left]
      intro a ha h_subset_hyp_164
      have ha' : g.base a ∈ IsIdealAbsIdealIffPred2 A μ := ha
      exact Set.disjoint_left.mp hdisj ha' (hVU h_subset_hyp_164)
    · rw [schemes_curves_eq_of_ideal_scheme_lem_350 g H U V hVU, htop, Scheme.IdealSheafData.comap_top]
  · refine Or.inr ⟨n, (SchemesCurvesNs632.schemeDef_228 g c).core_arithmetic_prop_of_inj_lem hVU, j, ?_, ?_⟩
    · rw [schemes_curves_eq_of_ideal_scheme_lem_350 g H U V hVU, h_step_hyp_46074, schemes_curves_eq_of_scheme_lem_520 g hVU c j]
    · refine (schemes_curves_iff_of_ideal_lem_26 _ _ _ _ _ j).mpr ?_
      rw [schemes_curves_eq_of_ideal_scheme_lem_538 k p g A μ,
        schemes_curves_eq_of_ideal_scheme_lem_350 g (idealIdealDef_2 k p A μ) U V hVU,
        schemes_curves_eq_of_scheme_lem_520 g hVU c j]
      exact Scheme.IdealSheafData.comap_mono _ ((schemes_curves_iff_of_ideal_lem_26 _ _ _ _ c j).mp matrix_eq_lem_588)

namespace SchemesCurvesNs384

def IdealSchemeStruct6 : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (P : Scheme.{u}) (p : P ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.LocallyOfFiniteType p]
    (A : P.IdealSheafData) (μ : ℕ), 1 ≤ μ → IdealStruct26 A μ →
      SchemesCurvesNs822 k p (idealIdealSchemeDef_16 k p A μ) (IsSchemesCurvesLePred40 μ)

def IdealSchemeStruct52 : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (P : Scheme.{u}) (p : P ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.LocallyOfFiniteType p]
    (Y : Scheme.{u}) (g : Y ⟶ P) [AlgebraicGeometry.Smooth g]
    [AlgebraicGeometry.LocallyOfFiniteType (g ≫ p)]
    (A : P.IdealSheafData) (μ : ℕ), 1 ≤ μ →
      ∀ H : P.IdealSheafData, SchemesCurvesNs646 k p A μ H →
        SchemesCurvesNs646 k (g ≫ p) (A.comap g) μ (H.comap g)

theorem schemes_curves_le_lem_408 (h_step_hyp_23036 : SchemesCurvesNs356.{u}) (S : SchemesCurvesNs932.{u}) (hV : S.CoreArithmeticModelNs)
    (s : SchemesCurvesDataNs S.schemesCurvesDef_52 S.ideal S.mult S.boundary) :
    ∀ i ≤ s.length, AlgebraicGeometry.IsLocallyNoetherian (s.obj i) := by
  intro i hi
  have h_step_hyp_18930 : AlgebraicGeometry.IsNoetherian (s.schemesCurvesDef_138.IsAbsEqPred4 i) :=
    SchemesCurvesNs590.schemes_curves_prop_lem_112 ideal_scheme_eq_lem_54 hV s.schemesCurvesDef_138 i
      (s.schemes_curves_le_of_ideal_scheme_lem_50 hi)
  show AlgebraicGeometry.IsLocallyNoetherian (s.schemesCurvesDef_138.IsAbsEqPred4 i)
  infer_instance

theorem ideal_prop_lem_78 (h_eq_hyp_2502 : SchemesCurvesNs356.{u}) (S : SchemesCurvesNs932.{u}) (hV : S.CoreArithmeticModelNs)
    (s : SchemesCurvesDataNs S.schemesCurvesDef_52 S.ideal S.mult S.boundary)
    (hft : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.schemesCurvesDef_52)) :
    (SchemesCurvesNs504.idealDef_54 S s hft ([] : List (s.obj s.length).IdealSheafData) 0).CoreArithmeticModelNs := by
  refine SchemesCurvesNs246.schemes_curves_prop_of_ideal_lem_18 h_eq_hyp_2502 S hV s hft [] 0 ?_
  have h_step_hyp_24042 : (S.artinGaloisDef_40 s.schemesCurvesDef_138 s.length).CoreArithmeticModelNs :=
    SchemesCurvesNs932.CoreArithmeticModelNs.artinGaloisDef_40 ideal_scheme_eq_lem_54 hV s.schemesCurvesDef_138 s.length
      (s.schemes_curves_le_of_ideal_scheme_lem_50 (le_refl s.length))
  have h := h_step_hyp_24042.val_fld_1686
  rw [SchemesCurvesNs932.schemes_curves_eq_lem_1128, SchemesCurvesNs932.schemes_curves_eq_lem_776,
    SchemesCurvesNs590.schemes_curves_eq_lem_2644, SchemesCurvesDataNs.schemes_curves_eq_lem_2364] at h
  exact h

theorem supp_mem_lem_14 (S : SchemesCurvesNs932.{u})
    (s : SchemesCurvesDataNs S.schemesCurvesDef_52 S.ideal S.mult S.boundary) :
    ∀ D ∈ (s.boundary s.length).take 0,
      IsIdealAbsIdealIffPred2 (s.ideal s.length) S.mult ∩ (D.support : Set ↥(s.obj s.length)) = ∅ := by
  intro D hD
  simp at hD

private theorem schemes_curves_lt_lem_136 {α : Type*} :
    ∀ (L : List α) (n : ℕ) (D : α), D ∈ L.take n →
      ∃ i, ∃ hi : i < L.length, i < n ∧ L.get ⟨i, hi⟩ = D := by
  intro L
  induction L with
  | nil =>
    intro n D hD
    simp at hD
  | cons a t ih =>
    intro n D hD
    cases n with
    | zero => simp at hD
    | succ m =>
      have hD' : D ∈ a :: t.take m := hD
      rcases List.mem_cons.mp hD' with rfl | h_step_hyp_27502
      · exact ⟨0, by simp, Nat.succ_pos m, rfl⟩
      · obtain ⟨i, hi, core_arithmetic_prop_lem_2620, h_eq_hyp_5016⟩ := ih m D h_step_hyp_27502
        exact ⟨i + 1, Nat.succ_lt_succ hi, Nat.succ_lt_succ core_arithmetic_prop_lem_2620, h_eq_hyp_5016⟩

theorem supp_mem_lem_22 (S : SchemesCurvesNs932.{u})
    (s : SchemesCurvesDataNs S.schemesCurvesDef_52 S.ideal S.mult S.boundary) (n : ℕ)
    (h : SchemesCurvesNs246.IsSchemesCurvesPropPred78 S s n) :
    ∀ D ∈ (s.boundary s.length).take n,
      IsIdealAbsIdealIffPred2 (s.ideal s.length) S.mult ∩ (D.support : Set ↥(s.obj s.length)) = ∅ := by
  intro D hD
  obtain ⟨i, hi, core_arithmetic_prop_lem_2620, h_eq_hyp_5016⟩ := schemes_curves_lt_lem_136 (s.boundary s.length) n D hD
  have key := h i core_arithmetic_prop_lem_2620 hi
  rw [h_eq_hyp_5016] at key
  exact key

theorem ideal_lt_lem_14 (S : SchemesCurvesNs932.{u})
    (s : SchemesCurvesDataNs S.schemesCurvesDef_52 S.ideal S.mult S.boundary) (j : ℕ)
    (hj : j < S.boundary.length) :
    j < (([] : List (s.obj s.length).IdealSheafData) ++ (s.boundary s.length).drop 0).length := by
  have h1 : s.idealAbsDef_24 S.boundary s.length = s.boundary s.length :=
    SchemesCurvesDataNs.schemes_curves_eq_lem_1266 s s.length le_rfl
  have h2 : s.idealAbsDef_24 S.boundary s.length
      = S.boundary.map (s.toSchemesCurvesNs430.convex_measure_le_lem_14 s.length) ++
        s.idealAbsDef_24 ([] : List S.scheme.IdealSheafData) s.length :=
    SchemesCurvesNs430.ideal_eq_of_scheme_lem_108 s.toSchemesCurvesNs430 S.boundary s.length
  have h5 : S.boundary.length ≤ (s.boundary s.length).length := by
    rw [← h1, h2]
    simp only [List.length_append, List.length_map]
    omega
  simp only [List.nil_append, List.drop_zero]
  omega

theorem schemes_curves_le_of_scheme_lem_44 (S : SchemesCurvesNs932.{u}) {X' : Scheme.{u}} (q : X' ⟶ S.scheme)
    [AlgebraicGeometry.Smooth q] (hV : S.CoreArithmeticModelNs)
    (hO : ∀ x : ↥S.scheme, idealIdealDef_62 S.ideal x ≤ (S.mult : ℕ∞)) :
    ∀ x : ↥(SchemesCurvesNs182.schemeDef_170 S q).scheme,
      idealIdealDef_62 (SchemesCurvesNs182.schemeDef_170 S q).ideal x ≤ (((SchemesCurvesNs182.schemeDef_170 S q).mult : ℕ) : ℕ∞) := by
  have : CharZero S.base := hV.charZero
  have : AlgebraicGeometry.Smooth S.schemesCurvesDef_52 := hV.smooth
  intro x
  have h : idealIdealDef_62 (S.ideal.comap q) x = idealIdealDef_62 S.ideal (q x) :=
    schemes_curves_eq_of_ideal_scheme_lem_772 S.base S.schemesCurvesDef_52 q S.ideal x
  exact le_trans (le_of_eq h) (hO (q x))

abbrev schemesCurvesDef_800 (hinv : IdealSchemeStruct56.{u}) (T : SchemesCurvesNs932.{u})
    (A : ℕ → SchemesCurvesNs54.{u}) (S : SchemesCurvesNs932.{u}) (n : ℕ) :
    SchemesCurvesDataNs S.schemesCurvesDef_52 S.ideal S.mult S.boundary :=
  SchemesCurvesNs346.idealAbsDef_2 hinv T (fun S' _ i => A i S') S n

theorem schemes_curves_prop_lem_518 (h_eq_hyp_2502 : SchemesCurvesNs356.{u}) (hinv : IdealSchemeStruct56.{u})
    (P : ℕ → Prop) (hmono : ∀ a b : ℕ, a ≤ b → P b → P a) (A : ℕ → SchemesCurvesNs54.{u})
    (B : SchemesCurvesNs54.{u}) (hspec : ∀ j : ℕ, SchemesCurvesNs880 P j (A j) B)
    (T : SchemesCurvesNs932.{u}) (h_step_hyp_50318 : P T.dim) (S : SchemesCurvesNs932.{u}) (hV : S.CoreArithmeticModelNs)
    (hO : ∀ x : ↥S.scheme, idealIdealDef_62 S.ideal x ≤ (S.mult : ℕ∞)) (h_step_hyp_34806 : S.dim ≤ T.dim)
    (H : S.scheme.IdealSheafData) (hH : SchemesCurvesNs108 S.schemesCurvesDef_52 [H])
    (j : ℕ) (hj : j ≤ S.boundary.length) :
    SchemesCurvesNs246.SchemesCurvesNs510 S H (schemesCurvesDef_800 hinv T A S j) j := by
  revert hj
  induction j with
  | zero =>
      intro _
      show SchemesCurvesNs246.SchemesCurvesNs510 S H (schemesCurvesDef_800 hinv T A S 0) 0
      have h0 : schemesCurvesDef_800 hinv T A S 0
          = idealSchemeDef_94 S.schemesCurvesDef_52 S.ideal S.mult S.boundary :=
        SchemesCurvesNs504.schemes_curves_eq_lem_340 hinv T (fun S' _ i => A i S') S
      have h1 : (schemesCurvesDef_800 hinv T A S 0).toSchemesCurvesNs430 = SchemesCurvesNs430.empty S.scheme :=
        Eq.trans
          (congrArg
            (fun s : SchemesCurvesDataNs S.schemesCurvesDef_52 S.ideal S.mult S.boundary => s.toSchemesCurvesNs430) h0)
          (schemes_curves_eq_of_ideal_scheme_lem_1054 S.schemesCurvesDef_52 S.ideal S.mult S.boundary)
      have hlen : (schemesCurvesDef_800 hinv T A S 0).length = 0 :=
        Eq.trans (congrArg (fun d : SchemesCurvesNs430 S.scheme => d.length) h1)
          (SchemesCurvesNs430.scheme_eq_zero_lem S.scheme)
      refine And.intro ?_ (And.intro ?_ ?_)
      · intro i hi
        exact absurd hi (Nat.not_lt_zero i)
      · intro i hi
        exact absurd hi (by omega)
      · exact SchemesCurvesNs246.schemes_curves_prop_of_ideal_lem_168 S (schemesCurvesDef_800 hinv T A S 0) H hH
  | succ n ih =>
      intro hj
      show SchemesCurvesNs246.SchemesCurvesNs510 S H (schemesCurvesDef_800 hinv T A S (n + 1)) (n + 1)
      have hjn : n < S.boundary.length := Nat.lt_of_succ_le hj
      have key : SchemesCurvesNs246.SchemesCurvesNs510 S H
          (SchemesCurvesNs346.idealDef_188 hinv T (fun S' _ i => A i S') S
            (schemesCurvesDef_800 hinv T A S n) [] 0 n) (n + 1) :=
        SchemesCurvesNs246.schemes_curves_prop_of_ideal_lem_302 h_eq_hyp_2502 hinv P hmono A B hspec T h_step_hyp_50318 S hV hO
          h_step_hyp_34806 H hH (schemesCurvesDef_800 hinv T A S n) n hjn (ih (Nat.le_of_succ_le hj))
      have core_arithmetic_exists_lem_630 : schemesCurvesDef_800 hinv T A S (n + 1)
          = SchemesCurvesNs346.idealDef_188 hinv T (fun S' _ i => A i S') S
              (schemesCurvesDef_800 hinv T A S n) [] 0 n :=
        SchemesCurvesNs504.schemes_curves_eq_lem_2236 hinv T (fun S' _ i => A i S') S n
      rw [core_arithmetic_exists_lem_630]
      exact key

private theorem schemes_curves_prop_of_scheme_lem_98 {X' X : Scheme.{u}} (g : X' ⟶ X)
    (t : SchemesCurvesNs174 X') (s : SchemesCurvesNs174 X) (ht : t.length = 0) (hs : s.length = 0) :
    SchemesCurvesNs138 g t s :=
  SchemesCurvesNs506.schemes_curves_eq_lem_1760
    { comp := fun i hi =>
        eqToHom (congrArg t.IsAbsEqPred4 (by omega : i = 0)) ≫ t.isoZero.hom ≫ g ≫ s.isoZero.inv ≫
          eqToHom (congrArg s.IsAbsEqPred4 (by omega : (0 : ℕ) = i))
      comp_zero := by simp
      pullback := fun i hi => absurd hi (by omega)
      length_eq := by rw [ht, hs]
      center_eq := fun i hi => absurd hi (by omega) }

private theorem schemes_curves_eq_zero_lem_130 (hinv : IdealSchemeStruct56.{u}) (T : SchemesCurvesNs932.{u})
    (A : ℕ → SchemesCurvesNs54.{u}) (S : SchemesCurvesNs932.{u}) :
    (schemesCurvesDef_800 hinv T A S 0).schemesCurvesDef_138.toSchemesCurvesNs174.length = 0 := by
  have h0 : schemesCurvesDef_800 hinv T A S 0 = idealSchemeDef_94 S.schemesCurvesDef_52 S.ideal S.mult S.boundary :=
    SchemesCurvesNs504.schemes_curves_eq_lem_340 hinv T (fun S' _ i => A i S') S
  have h1 : (schemesCurvesDef_800 hinv T A S 0).toSchemesCurvesNs430 = SchemesCurvesNs430.empty S.scheme :=
    Eq.trans
      (congrArg
        (fun s : SchemesCurvesDataNs S.schemesCurvesDef_52 S.ideal S.mult S.boundary => s.toSchemesCurvesNs430) h0)
      (schemes_curves_eq_of_ideal_scheme_lem_1054 S.schemesCurvesDef_52 S.ideal S.mult S.boundary)
  have hlen : (schemesCurvesDef_800 hinv T A S 0).length = 0 :=
    Eq.trans (congrArg (fun d : SchemesCurvesNs430 S.scheme => d.length) h1)
      (SchemesCurvesNs430.scheme_eq_zero_lem S.scheme)
  exact hlen

private theorem schemes_curves_le_of_ideal_lem_8 (h_eq_hyp_2502 : SchemesCurvesNs356.{u}) (S : SchemesCurvesNs932.{u})
    (hV : S.CoreArithmeticModelNs) (s : SchemesCurvesDataNs S.schemesCurvesDef_52 S.ideal S.mult S.boundary)
    (hft : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.schemesCurvesDef_52))
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ) :
    (SchemesCurvesNs504.idealDef_54 S s hft extra keep).dim ≤ S.dim := by
  have h : schemeSchemeDef_8 (s.schemesCurvesDef_138.IsAbsEqPred4 s.length) ≤ S.dim :=
    h_eq_hyp_2502.val_fld_4482 S hV s.schemesCurvesDef_138 s.length
      (s.schemes_curves_le_of_ideal_scheme_lem_50 (le_refl s.length))
  show schemeSchemeDef_8 (SchemesCurvesNs504.idealDef_54 S s hft extra keep).scheme ≤ S.dim
  rw [SchemesCurvesNs504.schemes_curves_eq_of_ideal_lem_100]
  exact h

private theorem schemes_curves_eq_of_scheme_lem_98 (S : SchemesCurvesNs932.{u}) {X' : Scheme.{u}}
    (g : X' ⟶ S.scheme) : (SchemesCurvesNs182.schemeDef_170 S g).boundary.length = S.boundary.length := by
  show (List.map (fun D : S.scheme.IdealSheafData => D.comap g) S.boundary).length
      = S.boundary.length
  simp

private theorem schemes_curves_eq_of_ideal_scheme_lem_930 (U : SchemesCurvesNs932.{u}) {Y : Scheme.{u}}
    (qq : Y ⟶ Spec (CommRingCat.of U.base)) (h : Y ⟶ U.scheme)
    (L : List U.scheme.IdealSheafData) (hL : U.boundary = L) :
    (U.schemeDef_36 Y qq h).boundary = L.map (fun CoreArithmeticNs1746 => CoreArithmeticNs1746.comap h) := by
  subst hL
  rfl

private theorem schemes_curves_prop_of_ideal_lem_308 (U : SchemesCurvesNs932.{u}) (hU : U.CoreArithmeticModelNs)
    (L : List U.scheme.IdealSheafData) (hL : U.boundary = L) : (U.idealDef_138 L).CoreArithmeticModelNs := by
  subst hL
  exact hU

private theorem schemes_curves_eq_zero_of_ideal_scheme_lem {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (m : ℕ) (E : List X.IdealSheafData)
    (b : SchemesCurvesNs174 X) (h : (SchemesCurvesNs430.schemesCurvesDef_538 b).SchemesCurvesNs808 p I m E) (hb : b.length = 0) :
    ((SchemesCurvesNs430.schemesCurvesDef_538 b).idealSchemeDef_92 p I m E h).length = 0 := hb

private theorem schemes_curves_le_lem_218 (T : SchemesCurvesNs932.{u}) (h : T.IsSchemesCurvesIffPred20) :
    ∀ x : ↥T.scheme, idealIdealDef_62 T.ideal x ≤ (T.mult : ℕ∞) := h

private theorem schemes_curves_prop_of_ideal_lem_142 (S : SchemesCurvesNs932.{u})
    (s : SchemesCurvesDataNs S.schemesCurvesDef_52 S.ideal S.mult S.boundary)
    (hft : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.schemesCurvesDef_52))
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ)
    (E : (s.obj s.length).IdealSheafData)
    (inst : AlgebraicGeometry.LocallyOfFiniteType
      (SchemesCurvesNs504.idealDef_54 S s hft extra keep).schemesCurvesDef_52)
    (h : @SchemesCurvesNs646 S.base S.instField (s.obj s.length)
      (s.proj s.length ≫ S.schemesCurvesDef_52) hft (SchemesCurvesNs182.idealDef_224 S s hft) (IsSchemesCurvesLePred40 S.mult) E) :
    @SchemesCurvesNs646 (SchemesCurvesNs504.idealDef_54 S s hft extra keep).base
      (SchemesCurvesNs504.idealDef_54 S s hft extra keep).instField
      (SchemesCurvesNs504.idealDef_54 S s hft extra keep).scheme
      (SchemesCurvesNs504.idealDef_54 S s hft extra keep).schemesCurvesDef_52 inst
      (SchemesCurvesNs504.idealDef_54 S s hft extra keep).ideal
      (SchemesCurvesNs504.idealDef_54 S s hft extra keep).mult E := h

private theorem schemes_curves_prop_of_ideal_lem_118 (h_eq_hyp_2502 : SchemesCurvesNs356.{u})
    (S : SchemesCurvesNs932.{u})
    (hV : S.CoreArithmeticModelNs) (hO : ∀ x : ↥S.scheme, idealIdealDef_62 S.ideal x ≤ (S.mult : ℕ∞))
    (CoreArithmeticNs1650 : S.scheme.IdealSheafData)
    (hH : ∀ [AlgebraicGeometry.LocallyOfFiniteType S.schemesCurvesDef_52],
      SchemesCurvesNs646 S.base S.schemesCurvesDef_52 S.ideal S.mult CoreArithmeticNs1650)
    (s : SchemesCurvesDataNs S.schemesCurvesDef_52 S.ideal S.mult S.boundary)
    (hft : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.schemesCurvesDef_52)) :
    @SchemesCurvesNs646 S.base S.instField (s.obj s.length)
      (s.proj s.length ≫ S.schemesCurvesDef_52) hft (SchemesCurvesNs182.idealDef_224 S s hft) (IsSchemesCurvesLePred40 S.mult)
      (SchemesCurvesNs346.idealIdealDef_58 s CoreArithmeticNs1650) := by
  have := hV.charZero
  have := hV.smooth
  have := hV.val_fld_6262
  have := SchemesCurvesNs246.schemes_curves_prop_lem_1256 h_eq_hyp_2502 S hV s s.length (le_refl s.length)
  have := hft
  have h1 : SchemesCurvesNs646 S.base (s.proj s.length ≫ S.schemesCurvesDef_52) (s.ideal s.length)
      S.mult (SchemesCurvesNs346.idealAbsDef_30 s CoreArithmeticNs1650 s.length) :=
    schemes_curves_prop_of_ideal_lem_138 h_eq_hyp_2502 S hV hO CoreArithmeticNs1650 hH s s.length (le_refl s.length)
  rw [SchemesCurvesNs182.schemes_curves_eq_lem_3034, SchemesCurvesNs346.schemes_curves_eq_of_ideal_lem_104]
  exact SchemesCurvesNs246.schemes_curves_prop_of_ideal_scheme_lem_130 h_eq_hyp_2502 S.base
    (s.proj s.length ≫ S.schemesCurvesDef_52) (s.ideal s.length) S.mult hV.one_le_mult
    (fun x => SchemesCurvesNs182.schemes_curves_le_lem_168 h_eq_hyp_2502 S hV hO s x)
    (SchemesCurvesNs346.idealAbsDef_30 s CoreArithmeticNs1650 s.length) h1

private theorem schemes_curves_prop_of_scheme_lem_512 (h_step_hyp_14174 : IdealSchemeStruct52.{u})
    (h_eq_hyp_2502 : SchemesCurvesNs356.{u}) (S : SchemesCurvesNs932.{u}) (hV : S.CoreArithmeticModelNs)
    {X' : Scheme.{u}} (g : X' ⟶ S.scheme) [AlgebraicGeometry.Smooth g]
    (s : SchemesCurvesDataNs S.schemesCurvesDef_52 S.ideal S.mult S.boundary)
    (t : SchemesCurvesDataNs (SchemesCurvesNs182.schemeDef_170 S g).schemesCurvesDef_52 (SchemesCurvesNs182.schemeDef_170 S g).ideal
      (SchemesCurvesNs182.schemeDef_170 S g).mult (SchemesCurvesNs182.schemeDef_170 S g).boundary)
    (D : SchemesCurvesNs506 g t.schemesCurvesDef_138.toSchemesCurvesNs174 s.schemesCurvesDef_138.toSchemesCurvesNs174)
    (h_finite_hyp_148 : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.schemesCurvesDef_52))
    (h_finite_hyp_58 : AlgebraicGeometry.LocallyOfFiniteType
      (t.proj t.length ≫ (SchemesCurvesNs182.schemeDef_170 S g).schemesCurvesDef_52))
    (CoreArithmeticNs1650 : (s.obj s.length).IdealSheafData)
    (h : @SchemesCurvesNs646 S.base S.instField (s.obj s.length)
      (s.proj s.length ≫ S.schemesCurvesDef_52) h_finite_hyp_148 (SchemesCurvesNs182.idealDef_224 S s h_finite_hyp_148) (IsSchemesCurvesLePred40 S.mult) CoreArithmeticNs1650)
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ)
    (hVc : (SchemesCurvesNs504.idealDef_54 S s h_finite_hyp_148 extra keep).CoreArithmeticModelNs) :
    @SchemesCurvesNs646 (SchemesCurvesNs182.schemeDef_170 S g).base (SchemesCurvesNs182.schemeDef_170 S g).instField
      (t.obj t.length) (t.proj t.length ≫ (SchemesCurvesNs182.schemeDef_170 S g).schemesCurvesDef_52) h_finite_hyp_58
      (SchemesCurvesNs182.idealDef_224 (SchemesCurvesNs182.schemeDef_170 S g) t h_finite_hyp_58)
      (IsSchemesCurvesLePred40 (SchemesCurvesNs182.schemeDef_170 S g).mult) (CoreArithmeticNs1650.comap D.schemesCurvesDef_12) := by
  have := hV.charZero
  have := SchemesCurvesNs246.schemes_curves_prop_lem_1256 h_eq_hyp_2502 S hV s s.length (le_refl s.length)
  have := h_finite_hyp_148
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 : AlgebraicGeometry.Smooth (SchemesCurvesNs182.schemesCurvesDef_702 S g s t D) :=
    SchemesCurvesNs182.schemes_curves_prop_lem_1110 S g s t D
  have h_step_hyp_55004 : AlgebraicGeometry.LocallyOfFiniteType
      (SchemesCurvesNs182.schemesCurvesDef_702 S g s t D ≫ (s.proj s.length ≫ S.schemesCurvesDef_52)) := by
    rw [SchemesCurvesNs182.schemes_curves_eq_lem_3310 S g s t D]
    exact h_finite_hyp_58
  have key := h_step_hyp_14174 S.base (s.obj s.length) (s.proj s.length ≫ S.schemesCurvesDef_52) (t.obj t.length)
    (SchemesCurvesNs182.schemesCurvesDef_702 S g s t D) (SchemesCurvesNs182.idealDef_224 S s h_finite_hyp_148) (IsSchemesCurvesLePred40 S.mult)
    (abs_le_lem_1602 S.mult) CoreArithmeticNs1650 h
  exact @schemes_curves_prop_of_ideal_scheme_lem_226 S.base S.instField (t.obj t.length)
    (SchemesCurvesNs182.schemesCurvesDef_702 S g s t D ≫ (s.proj s.length ≫ S.schemesCurvesDef_52))
    (t.proj t.length ≫ (SchemesCurvesNs182.schemeDef_170 S g).schemesCurvesDef_52) h_step_hyp_55004 h_finite_hyp_58
    ((SchemesCurvesNs182.idealDef_224 S s h_finite_hyp_148).comap (SchemesCurvesNs182.schemesCurvesDef_702 S g s t D))
    (SchemesCurvesNs182.idealDef_224 (SchemesCurvesNs182.schemeDef_170 S g) t h_finite_hyp_58)
    (CoreArithmeticNs1650.comap (SchemesCurvesNs182.schemesCurvesDef_702 S g s t D)) (CoreArithmeticNs1650.comap (SchemesCurvesNs182.schemesCurvesDef_702 S g s t D))
    (IsSchemesCurvesLePred40 S.mult)
    (SchemesCurvesNs182.schemes_curves_eq_lem_3310 S g s t D)
    (SchemesCurvesNs182.schemes_curves_eq_of_ideal_lem_124 S g s t D h_finite_hyp_148 h_finite_hyp_58 extra keep hVc) rfl key

private theorem schemes_curves_prop_of_scheme_lem_246 (core_arithmetic_prop_lem_2620 : SchemesCurvesNs934.SchemesCurvesNs278.{u})
    (S : SchemesCurvesNs932.{u}) {X' : Scheme.{u}} (g : X' ⟶ S.scheme) [AlgebraicGeometry.Smooth g]
    [AlgebraicGeometry.Flat g] (hV' : (SchemesCurvesNs182.schemeDef_170 S g).CoreArithmeticModelNs)
    (s : SchemesCurvesDataNs S.schemesCurvesDef_52 S.ideal S.mult S.boundary)
    (t : SchemesCurvesDataNs (SchemesCurvesNs182.schemeDef_170 S g).schemesCurvesDef_52 (SchemesCurvesNs182.schemeDef_170 S g).ideal
      (SchemesCurvesNs182.schemeDef_170 S g).mult (SchemesCurvesNs182.schemeDef_170 S g).boundary)
    (D : SchemesCurvesNs506 g t.schemesCurvesDef_138.toSchemesCurvesNs174 s.schemesCurvesDef_138.toSchemesCurvesNs174)
    (h_supp_mem_hyp_60 : ∀ i ≤ s.length, AlgebraicGeometry.IsLocallyNoetherian (s.obj i))
    (h_step_hyp_47464 : ∀ i ≤ t.length, AlgebraicGeometry.IsLocallyNoetherian (t.obj i))
    (h_finite_hyp_148 : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.schemesCurvesDef_52))
    (h_finite_hyp_58 : AlgebraicGeometry.LocallyOfFiniteType
      (t.proj t.length ≫ (SchemesCurvesNs182.schemeDef_170 S g).schemesCurvesDef_52))
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ)
    (hVc : (SchemesCurvesNs504.idealDef_54 S s h_finite_hyp_148 extra keep).CoreArithmeticModelNs) :
    (SchemesCurvesNs504.idealDef_54 (SchemesCurvesNs182.schemeDef_170 S g) t h_finite_hyp_58
      (SchemesCurvesNs182.idealIdealDef_30 S g s t D extra) keep).CoreArithmeticModelNs := by
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 : AlgebraicGeometry.Smooth (SchemesCurvesNs182.schemesCurvesDef_702 S g s t D) :=
    SchemesCurvesNs182.schemes_curves_prop_lem_1110 S g s t D
  have h_step_hyp_24042 : ((SchemesCurvesNs182.schemeDef_170 S g).artinGaloisDef_40 t.schemesCurvesDef_138 t.length).CoreArithmeticModelNs :=
    SchemesCurvesNs932.CoreArithmeticModelNs.artinGaloisDef_40 ideal_scheme_eq_lem_54 hV' t.schemesCurvesDef_138 t.length
      (t.schemes_curves_le_of_ideal_scheme_lem_50 (le_refl t.length))
  have h_eq_hyp_3622 := h_step_hyp_24042.quasiCompact
  rw [SchemesCurvesNs932.schemes_curves_eq_lem_1128, SchemesCurvesNs590.schemes_curves_eq_lem_2644,
    SchemesCurvesDataNs.schemes_curves_eq_lem_2364] at h_eq_hyp_3622
  have h_step_hyp_2340 : AlgebraicGeometry.QuasiCompact
      (SchemesCurvesNs182.schemesCurvesDef_702 S g s t D ≫ (s.proj s.length ≫ S.schemesCurvesDef_52)) := by
    rw [SchemesCurvesNs182.schemes_curves_eq_lem_3310 S g s t D]
    exact h_eq_hyp_3622
  have hpb := @SchemesCurvesNs934.SchemesCurvesNs278.scheme_fld_14 core_arithmetic_prop_lem_2620
    (SchemesCurvesNs504.idealDef_54 S s h_finite_hyp_148 extra keep) hVc (t.obj t.length)
    (SchemesCurvesNs182.schemesCurvesDef_702 S g s t D ≫ (SchemesCurvesNs504.idealDef_54 S s h_finite_hyp_148 extra keep).schemesCurvesDef_52)
    (SchemesCurvesNs182.schemesCurvesDef_702 S g s t D) polynomial_rings_eq_of_mvpoly_poly_lem_560 h_step_hyp_2340 rfl
  have h_step_hyp_43170 : ((SchemesCurvesNs504.idealDef_54 S s h_finite_hyp_148 extra keep).schemeDef_36 (t.obj t.length)
      (SchemesCurvesNs182.schemesCurvesDef_702 S g s t D ≫ (SchemesCurvesNs504.idealDef_54 S s h_finite_hyp_148 extra keep).schemesCurvesDef_52)
      (SchemesCurvesNs182.schemesCurvesDef_702 S g s t D)).boundary
      = (extra ++ (s.boundary s.length).drop keep).map
          (fun CoreArithmeticNs1746 => CoreArithmeticNs1746.comap (SchemesCurvesNs182.schemesCurvesDef_702 S g s t D)) :=
    schemes_curves_eq_of_ideal_scheme_lem_930 (SchemesCurvesNs504.idealDef_54 S s h_finite_hyp_148 extra keep)
      (SchemesCurvesNs182.schemesCurvesDef_702 S g s t D ≫ (SchemesCurvesNs504.idealDef_54 S s h_finite_hyp_148 extra keep).schemesCurvesDef_52)
      (SchemesCurvesNs182.schemesCurvesDef_702 S g s t D) _
      (SchemesCurvesNs504.schemes_curves_eq_of_ideal_lem_4 S s h_finite_hyp_148 extra keep)
  have h_step_hyp_20280 : (extra ++ (s.boundary s.length).drop keep).map
        (fun CoreArithmeticNs1746 => CoreArithmeticNs1746.comap (SchemesCurvesNs182.schemesCurvesDef_702 S g s t D))
      = SchemesCurvesNs182.idealIdealDef_30 S g s t D extra ++ (t.boundary t.length).drop keep := by
    rw [List.map_append, List.map_drop, SchemesCurvesNs182.schemes_curves_eq_lem_2624 S g s t D h_supp_mem_hyp_60 h_step_hyp_47464]
  rw [← SchemesCurvesNs182.schemes_curves_prop_of_ideal_lem_356 S g s t D h_finite_hyp_148 h_finite_hyp_58 extra keep hVc]
  exact schemes_curves_prop_of_ideal_lem_308 _ hpb _ (h_step_hyp_43170.trans h_step_hyp_20280)

private theorem schemes_curves_prop_lem_306 (h_eq_hyp_2502 : SchemesCurvesNs356.{u})
    (core_arithmetic_prop_lem_2620 : SchemesCurvesNs934.SchemesCurvesNs278.{u}) (h_le_hyp_88 : IdealSchemeStruct6.{u})
    (hinv : IdealSchemeStruct56.{u}) (P : ℕ → Prop) (hmono : ∀ a b : ℕ, a ≤ b → P b → P a)
    (A : ℕ → SchemesCurvesNs54.{u}) (B : SchemesCurvesNs54.{u})
    (hspec : ∀ j : ℕ, SchemesCurvesNs880 P j (A j) B)
    (T : SchemesCurvesNs932.{u}) (h_step_hyp_50318 : P T.dim) (S : SchemesCurvesNs932.{u}) (hV : S.CoreArithmeticModelNs)
    (hO : ∀ x : ↥S.scheme, idealIdealDef_62 S.ideal x ≤ (S.mult : ℕ∞)) (h_step_hyp_34806 : S.dim ≤ T.dim)
    (s : SchemesCurvesDataNs S.schemesCurvesDef_52 S.ideal S.mult S.boundary)
    (hft : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.schemesCurvesDef_52))
    (keep : ℕ) (CoreArithmeticNs3744 E2 : (s.obj s.length).IdealSheafData)
    (hV1 : (SchemesCurvesNs504.idealDef_54 S s hft [CoreArithmeticNs3744] keep).CoreArithmeticModelNs)
    (hV2 : (SchemesCurvesNs504.idealDef_54 S s hft [E2] keep).CoreArithmeticModelNs)
    (hR1 : @SchemesCurvesNs646 S.base S.instField (s.obj s.length)
      (s.proj s.length ≫ S.schemesCurvesDef_52) hft (SchemesCurvesNs182.idealDef_224 S s hft) (IsSchemesCurvesLePred40 S.mult) CoreArithmeticNs3744)
    (h_le_hyp_668 : @SchemesCurvesNs646 S.base S.instField (s.obj s.length)
      (s.proj s.length ≫ S.schemesCurvesDef_52) hft (SchemesCurvesNs182.idealDef_224 S s hft) (IsSchemesCurvesLePred40 S.mult) E2)
    (hsep : ∀ CoreArithmeticNs1746 ∈ (s.boundary s.length).take keep,
      IsIdealAbsIdealIffPred2 (s.ideal s.length) S.mult ∩ (CoreArithmeticNs1746.support : Set ↥(s.obj s.length)) = ∅) :
    (SchemesCurvesNs346.idealDef_188 hinv T (fun S' _ i => A i S') S s [CoreArithmeticNs3744] keep
        0).schemesCurvesDef_138.toSchemesCurvesNs174.SchemesCurvesNs26
      (SchemesCurvesNs346.idealDef_188 hinv T (fun S' _ i => A i S') S s [E2] keep
        0).schemesCurvesDef_138.toSchemesCurvesNs174 := by
  classical
  have h_le_hyp_11756 : (SchemesCurvesNs504.idealDef_54 S s hft [CoreArithmeticNs3744] keep).dim ≤ T.dim :=
    le_trans (schemes_curves_le_of_ideal_lem_8 h_eq_hyp_2502 S hV s hft [CoreArithmeticNs3744] keep) h_step_hyp_34806
  have h_le_hyp_4380 : (SchemesCurvesNs504.idealDef_54 S s hft [E2] keep).dim ≤ T.dim :=
    le_trans (schemes_curves_le_of_ideal_lem_8 h_eq_hyp_2502 S hV s hft [E2] keep) h_step_hyp_34806
  have hj1 : 0 < ([CoreArithmeticNs3744] ++ (s.boundary s.length).drop keep).length := by simp
  have hj2 : 0 < ([E2] ++ (s.boundary s.length).drop keep).length := by simp
  obtain ⟨h_step_hyp_51912, hc1, -⟩ := SchemesCurvesNs182.schemes_curves_prop_lem_126 h_eq_hyp_2502 hinv T P A B 0 (hspec 0)
    (fun S' _ i => A i S') (fun _ _ _ => rfl) S hV hV.one_le_mult hO s [CoreArithmeticNs3744] keep hft h_le_hyp_11756
    (hmono _ _ h_le_hyp_11756 h_step_hyp_50318) hV1 hj1 hsep
  obtain ⟨h_step_hyp_25480, norm_le_lem_26, -⟩ := SchemesCurvesNs182.schemes_curves_prop_lem_126 h_eq_hyp_2502 hinv T P A B 0 (hspec 0)
    (fun S' _ i => A i S') (fun _ _ _ => rfl) S hV hV.one_le_mult hO s [E2] keep hft h_le_hyp_4380
    (hmono _ _ h_le_hyp_4380 h_step_hyp_50318) hV2 hj2 hsep
  rw [hc1, norm_le_lem_26]
  by_cases coeff_ne_zero_of_val_lem : (IsIdealAbsIdealIffPred2 (s.ideal s.length) S.mult).Nonempty
  · have := hV.charZero
    have := SchemesCurvesNs246.schemes_curves_prop_lem_1256 h_eq_hyp_2502 S hV s s.length (le_refl s.length)
    have := hft
    have hmax : IdealStruct26 (s.ideal s.length) S.mult :=
      SchemesCurvesNs182.schemes_curves_prop_lem_948 h_eq_hyp_2502 S hV hO s coeff_ne_zero_of_val_lem
    have h_step_hyp_46494 : (SchemesCurvesNs504.idealDef_54 S s hft [CoreArithmeticNs3744] keep).boundary
        = CoreArithmeticNs3744 :: (s.boundary s.length).drop keep :=
      SchemesCurvesNs504.schemes_curves_eq_of_ideal_lem_4 S s hft [CoreArithmeticNs3744] keep
    have hA1 : ∀ [inst : AlgebraicGeometry.LocallyOfFiniteType
        (SchemesCurvesNs504.idealDef_54 S s hft [CoreArithmeticNs3744] keep).schemesCurvesDef_52],
        SchemesCurvesNs646 (SchemesCurvesNs504.idealDef_54 S s hft [CoreArithmeticNs3744] keep).base
          (SchemesCurvesNs504.idealDef_54 S s hft [CoreArithmeticNs3744] keep).schemesCurvesDef_52
          (SchemesCurvesNs504.idealDef_54 S s hft [CoreArithmeticNs3744] keep).ideal
          (SchemesCurvesNs504.idealDef_54 S s hft [CoreArithmeticNs3744] keep).mult CoreArithmeticNs3744 := by
      intro inst
      exact schemes_curves_prop_of_ideal_lem_142 S s hft [CoreArithmeticNs3744] keep CoreArithmeticNs3744 inst hR1
    have hA2 : ∀ [inst : AlgebraicGeometry.LocallyOfFiniteType
        (SchemesCurvesNs504.idealDef_54 S s hft [CoreArithmeticNs3744] keep).schemesCurvesDef_52],
        SchemesCurvesNs646 (SchemesCurvesNs504.idealDef_54 S s hft [CoreArithmeticNs3744] keep).base
          (SchemesCurvesNs504.idealDef_54 S s hft [CoreArithmeticNs3744] keep).schemesCurvesDef_52
          (SchemesCurvesNs504.idealDef_54 S s hft [CoreArithmeticNs3744] keep).ideal
          (SchemesCurvesNs504.idealDef_54 S s hft [CoreArithmeticNs3744] keep).mult E2 := by
      intro inst
      exact schemes_curves_prop_of_ideal_lem_142 S s hft [CoreArithmeticNs3744] keep E2 inst h_le_hyp_668
    have h_step_hyp_47776 : ∀ [inst : AlgebraicGeometry.LocallyOfFiniteType
        (SchemesCurvesNs504.idealDef_54 S s hft [CoreArithmeticNs3744] keep).schemesCurvesDef_52],
        SchemesCurvesNs822 (SchemesCurvesNs504.idealDef_54 S s hft [CoreArithmeticNs3744] keep).base
          (SchemesCurvesNs504.idealDef_54 S s hft [CoreArithmeticNs3744] keep).schemesCurvesDef_52
          (SchemesCurvesNs504.idealDef_54 S s hft [CoreArithmeticNs3744] keep).ideal
          (SchemesCurvesNs504.idealDef_54 S s hft [CoreArithmeticNs3744] keep).mult := by
      intro inst
      rw [SchemesCurvesNs504.schemes_curves_eq_of_ideal_lem_106, SchemesCurvesNs182.schemes_curves_eq_of_ideal_lem_396, SchemesCurvesNs182.schemes_curves_eq_lem_3034]
      exact h_le_hyp_88 S.base (s.obj s.length) (s.proj s.length ≫ S.schemesCurvesDef_52) (s.ideal s.length)
        S.mult hV.one_le_mult hmax
    have h_zmod_eq_hyp_14 := SchemesCurvesNs970.schemes_curves_prop_lem_1042 core_arithmetic_prop_lem_2620 P hmono (A 0) B (hspec 0)
      (SchemesCurvesNs504.idealDef_54 S s hft [CoreArithmeticNs3744] keep) hV1 (hmono _ _ h_le_hyp_11756 h_step_hyp_50318)
      (schemes_curves_le_lem_218 _
        (SchemesCurvesNs182.schemes_curves_prop_of_ideal_lem_58 h_eq_hyp_2502 S hV hV.one_le_mult hO s hft [CoreArithmeticNs3744] keep hV1))
      (fun _ => SchemesCurvesNs182.schemes_curves_prop_of_ideal_lem_244 h_eq_hyp_2502 S hV hV.one_le_mult hO s hft [CoreArithmeticNs3744] keep hV1)
      h_step_hyp_47776 ((s.boundary s.length).drop keep) CoreArithmeticNs3744 E2 h_step_hyp_46494 hV2 hA1 hA2
    refine SchemesCurvesDataNs.schemes_curves_prop_of_scheme_lem_142 s _ _ hinv ?_
    exact SchemesCurvesNs174.SchemesCurvesNs26.trans
      (SchemesCurvesNs430.schemes_curves_prop_of_scheme_lem_860
        (A 0 (SchemesCurvesNs504.idealDef_54 S s hft [CoreArithmeticNs3744] keep)).toSchemesCurvesNs174)
      (SchemesCurvesNs174.SchemesCurvesNs26.trans h_zmod_eq_hyp_14
        (SchemesCurvesNs174.SchemesCurvesNs26.symm
          (SchemesCurvesNs430.schemes_curves_prop_of_scheme_lem_860
            (A 0 (SchemesCurvesNs504.idealDef_54 S s hft [E2] keep)).toSchemesCurvesNs174)))
  · have hempty : IsIdealAbsIdealIffPred2 (s.ideal s.length) S.mult = ∅ :=
      Set.not_nonempty_iff_eq_empty.mp coeff_ne_zero_of_val_lem
    have val_fld_1682 : (A 0 (SchemesCurvesNs504.idealDef_54 S s hft [CoreArithmeticNs3744] keep)).length = 0 :=
      SchemesCurvesNs182.schemes_curves_prop_of_ideal_lem_274 h_eq_hyp_2502 P 0 (A 0) B (hspec 0) S hV hV.one_le_mult hO s hft
        [CoreArithmeticNs3744] keep (hmono _ _ h_le_hyp_11756 h_step_hyp_50318) hV1 hj1 hempty
    have polynomial_rings_mem_of_mvpoly_poly_lem_170 : (A 0 (SchemesCurvesNs504.idealDef_54 S s hft [E2] keep)).length = 0 :=
      SchemesCurvesNs182.schemes_curves_prop_of_ideal_lem_274 h_eq_hyp_2502 P 0 (A 0) B (hspec 0) S hV hV.one_le_mult hO s hft
        [E2] keep (hmono _ _ h_le_hyp_4380 h_step_hyp_50318) hV2 hj2 hempty
    have e1 := SchemesCurvesDataNs.schemes_curves_prop_of_ideal_scheme_lem_500 s _ hinv
      (schemes_curves_eq_zero_of_ideal_scheme_lem (s.proj s.length ≫ S.schemesCurvesDef_52) (s.ideal s.length) S.mult
        (s.boundary s.length) (A 0 (SchemesCurvesNs504.idealDef_54 S s hft [CoreArithmeticNs3744] keep)).toSchemesCurvesNs174
        h_step_hyp_51912 val_fld_1682)
    have e2 := SchemesCurvesDataNs.schemes_curves_prop_of_ideal_scheme_lem_500 s _ hinv
      (schemes_curves_eq_zero_of_ideal_scheme_lem (s.proj s.length ≫ S.schemesCurvesDef_52) (s.ideal s.length) S.mult
        (s.boundary s.length) (A 0 (SchemesCurvesNs504.idealDef_54 S s hft [E2] keep)).toSchemesCurvesNs174
        h_step_hyp_25480 polynomial_rings_mem_of_mvpoly_poly_lem_170)
    exact SchemesCurvesNs174.SchemesCurvesNs26.trans e1 (SchemesCurvesNs174.SchemesCurvesNs26.symm e2)

theorem schemes_curves_prop_of_ideal_lem_294 (h_eq_hyp_2502 : SchemesCurvesNs356.{u}) (core_arithmetic_prop_lem_2620 : SchemesCurvesNs934.SchemesCurvesNs278.{u})
    (h_le_hyp_88 : IdealSchemeStruct6.{u}) (h_step_hyp_14174 : IdealSchemeStruct52.{u})
    (hinv : IdealSchemeStruct56.{u}) (P : ℕ → Prop) (hmono : ∀ a b : ℕ, a ≤ b → P b → P a)
    (A : ℕ → SchemesCurvesNs54.{u}) (B : SchemesCurvesNs54.{u})
    (hspec : ∀ j : ℕ, SchemesCurvesNs880 P j (A j) B)
    (T : SchemesCurvesNs932.{u}) (h_step_hyp_50318 : P T.dim)
    (S : SchemesCurvesNs932.{u}) (hV : S.CoreArithmeticModelNs)
    (hO : ∀ x : ↥S.scheme, idealIdealDef_62 S.ideal x ≤ (S.mult : ℕ∞)) (h_step_hyp_34806 : S.dim ≤ T.dim)
    (H : S.scheme.IdealSheafData)
    (hH : ∀ [AlgebraicGeometry.LocallyOfFiniteType S.schemesCurvesDef_52],
      SchemesCurvesNs646 S.base S.schemesCurvesDef_52 S.ideal S.mult H)
    (h_step_hyp_41032 : SchemesCurvesNs108 S.schemesCurvesDef_52 [H])
    {X' : Scheme.{u}} (q : X' ⟶ S.scheme) [AlgebraicGeometry.Smooth q]
    [AlgebraicGeometry.Flat q] [AlgebraicGeometry.Surjective q]
    (hV' : (SchemesCurvesNs182.schemeDef_170 S q).CoreArithmeticModelNs) (h_le_hyp_68 : (SchemesCurvesNs182.schemeDef_170 S q).dim ≤ T.dim)
    (H' : (SchemesCurvesNs182.schemeDef_170 S q).scheme.IdealSheafData)
    (h_lt_hyp_1960 : ∀ [AlgebraicGeometry.LocallyOfFiniteType (SchemesCurvesNs182.schemeDef_170 S q).schemesCurvesDef_52],
      SchemesCurvesNs646 (SchemesCurvesNs182.schemeDef_170 S q).base (SchemesCurvesNs182.schemeDef_170 S q).schemesCurvesDef_52
        (SchemesCurvesNs182.schemeDef_170 S q).ideal (SchemesCurvesNs182.schemeDef_170 S q).mult H')
    (h_step_hyp_61448 : SchemesCurvesNs108 (SchemesCurvesNs182.schemeDef_170 S q).schemesCurvesDef_52 [H']) :
    SchemesCurvesNs138 q
      (SchemesCurvesNs346.idealDef_50 hinv T (fun S' _ i => A i S') (SchemesCurvesNs182.schemeDef_170 S q)
        H').schemesCurvesDef_138.toSchemesCurvesNs174
      (SchemesCurvesNs346.idealDef_50 hinv T (fun S' _ i => A i S') S H).schemesCurvesDef_138.toSchemesCurvesNs174 := by
  classical
  have h_eq_hyp_4800 := schemes_curves_le_of_scheme_lem_44 S q hV hO
  have h_eq_hyp_2302 : (SchemesCurvesNs182.schemeDef_170 S q).boundary.length = S.boundary.length :=
    schemes_curves_eq_of_scheme_lem_98 S q
  have key : ∀ n : ℕ, n ≤ S.boundary.length →
      SchemesCurvesNs138 q
        (schemesCurvesDef_800 hinv T A (SchemesCurvesNs182.schemeDef_170 S q) n).schemesCurvesDef_138.toSchemesCurvesNs174
        (schemesCurvesDef_800 hinv T A S n).schemesCurvesDef_138.toSchemesCurvesNs174 := by
    intro n
    induction n with
    | zero =>
        intro _
        exact schemes_curves_prop_of_scheme_lem_98 q _ _
          (schemes_curves_eq_zero_lem_130 hinv T A (SchemesCurvesNs182.schemeDef_170 S q))
          (schemes_curves_eq_zero_lem_130 hinv T A S)
    | succ m ih =>
        intro hm
        have hm' : m < S.boundary.length := lt_of_lt_of_le (Nat.lt_succ_self m) hm
        have D := (ih (le_of_lt hm')).schemeDef_22
        have h_finite_hyp_148 := SchemesCurvesNs246.schemes_curves_finite_lem_52 h_eq_hyp_2502 S hV
          (schemesCurvesDef_800 hinv T A S m) (schemesCurvesDef_800 hinv T A S m).length le_rfl
        have h_finite_hyp_58 := SchemesCurvesNs246.schemes_curves_finite_lem_52 h_eq_hyp_2502
          (SchemesCurvesNs182.schemeDef_170 S q) hV' (schemesCurvesDef_800 hinv T A (SchemesCurvesNs182.schemeDef_170 S q) m)
          (schemesCurvesDef_800 hinv T A (SchemesCurvesNs182.schemeDef_170 S q) m).length le_rfl
        have hdim : (SchemesCurvesNs504.idealDef_54 S (schemesCurvesDef_800 hinv T A S m) h_finite_hyp_148
            ([] : List ((schemesCurvesDef_800 hinv T A S m).obj
              (schemesCurvesDef_800 hinv T A S m).length).IdealSheafData) 0).dim ≤ T.dim :=
          le_trans (schemes_curves_le_of_ideal_lem_8 h_eq_hyp_2502 S hV (schemesCurvesDef_800 hinv T A S m) h_finite_hyp_148 [] 0) h_step_hyp_34806
        have h_step_hyp_56018 : (SchemesCurvesNs504.idealDef_54 (SchemesCurvesNs182.schemeDef_170 S q)
            (schemesCurvesDef_800 hinv T A (SchemesCurvesNs182.schemeDef_170 S q) m) h_finite_hyp_58
            ([] : List ((schemesCurvesDef_800 hinv T A (SchemesCurvesNs182.schemeDef_170 S q) m).obj
              (schemesCurvesDef_800 hinv T A (SchemesCurvesNs182.schemeDef_170 S q) m).length).IdealSheafData)
            0).dim ≤ T.dim :=
          le_trans (schemes_curves_le_of_ideal_lem_8 h_eq_hyp_2502 (SchemesCurvesNs182.schemeDef_170 S q) hV'
            (schemesCurvesDef_800 hinv T A (SchemesCurvesNs182.schemeDef_170 S q) m) h_finite_hyp_58 [] 0) h_le_hyp_68
        have hres := SchemesCurvesNs182.schemes_curves_prop_of_ideal_surj_lem_6 S q (schemesCurvesDef_800 hinv T A S m)
          (schemesCurvesDef_800 hinv T A (SchemesCurvesNs182.schemeDef_170 S q) m) D h_eq_hyp_2502 hinv T P A B m (hspec m)
          (fun S' _ i => A i S') (fun _ _ _ => rfl) [] 0 h_finite_hyp_148 h_finite_hyp_58 hV hV.one_le_mult hO
          (schemes_curves_le_lem_408 h_eq_hyp_2502 S hV (schemesCurvesDef_800 hinv T A S m)) hV' h_eq_hyp_4800
          (schemes_curves_le_lem_408 h_eq_hyp_2502 (SchemesCurvesNs182.schemeDef_170 S q) hV'
            (schemesCurvesDef_800 hinv T A (SchemesCurvesNs182.schemeDef_170 S q) m))
          hdim (hmono _ _ hdim h_step_hyp_50318)
          (ideal_prop_lem_78 h_eq_hyp_2502 S hV (schemesCurvesDef_800 hinv T A S m) h_finite_hyp_148)
          (ideal_lt_lem_14 S (schemesCurvesDef_800 hinv T A S m) m hm')
          (supp_mem_lem_14 S (schemesCurvesDef_800 hinv T A S m))
          h_step_hyp_56018 (hmono _ _ h_step_hyp_56018 h_step_hyp_50318)
          (ideal_prop_lem_78 h_eq_hyp_2502 (SchemesCurvesNs182.schemeDef_170 S q) hV'
            (schemesCurvesDef_800 hinv T A (SchemesCurvesNs182.schemeDef_170 S q) m) h_finite_hyp_58)
          (ideal_lt_lem_14 (SchemesCurvesNs182.schemeDef_170 S q)
            (schemesCurvesDef_800 hinv T A (SchemesCurvesNs182.schemeDef_170 S q) m) m (by rw [h_eq_hyp_2302]; exact hm'))
          (supp_mem_lem_14 (SchemesCurvesNs182.schemeDef_170 S q)
            (schemesCurvesDef_800 hinv T A (SchemesCurvesNs182.schemeDef_170 S q) m))
        have e1 : schemesCurvesDef_800 hinv T A S (m + 1)
            = SchemesCurvesNs346.idealDef_188 hinv T (fun S' _ i => A i S') S
              (schemesCurvesDef_800 hinv T A S m) [] 0 m :=
          SchemesCurvesNs504.schemes_curves_eq_lem_2236 hinv T (fun S' _ i => A i S') S m
        have e2 : schemesCurvesDef_800 hinv T A (SchemesCurvesNs182.schemeDef_170 S q) (m + 1)
            = SchemesCurvesNs346.idealDef_188 hinv T (fun S' _ i => A i S') (SchemesCurvesNs182.schemeDef_170 S q)
              (schemesCurvesDef_800 hinv T A (SchemesCurvesNs182.schemeDef_170 S q) m) [] 0 m :=
          SchemesCurvesNs504.schemes_curves_eq_lem_2236 hinv T (fun S' _ i => A i S') (SchemesCurvesNs182.schemeDef_170 S q) m
        rw [e1, e2]
        exact hres.elim fun D' => D'.schemes_curves_eq_lem_1760
  have h_eq_hyp_8730 := SchemesCurvesNs246.schemes_curves_finite_lem_52 h_eq_hyp_2502 S hV
    (schemesCurvesDef_800 hinv T A S S.boundary.length)
    (schemesCurvesDef_800 hinv T A S S.boundary.length).length le_rfl
  have h_finite_hyp_114 := SchemesCurvesNs246.schemes_curves_finite_lem_52 h_eq_hyp_2502 (SchemesCurvesNs182.schemeDef_170 S q) hV'
    (schemesCurvesDef_800 hinv T A (SchemesCurvesNs182.schemeDef_170 S q) S.boundary.length)
    (schemesCurvesDef_800 hinv T A (SchemesCurvesNs182.schemeDef_170 S q) S.boundary.length).length le_rfl
  have hTS := schemes_curves_prop_lem_518 h_eq_hyp_2502 hinv P hmono A B hspec T h_step_hyp_50318 S hV hO
    h_step_hyp_34806 H h_step_hyp_41032 S.boundary.length le_rfl
  have h_eq_hyp_5054 := schemes_curves_prop_lem_518 h_eq_hyp_2502 hinv P hmono A B hspec T h_step_hyp_50318
    (SchemesCurvesNs182.schemeDef_170 S q) hV' h_eq_hyp_4800 h_le_hyp_68 H' h_step_hyp_61448 (SchemesCurvesNs182.schemeDef_170 S q).boundary.length le_rfl
  rw [h_eq_hyp_2302] at h_eq_hyp_5054
  have h_eq_hyp_7498 := schemes_curves_prop_of_ideal_lem_108 h_eq_hyp_2502 S hV hO H
    (@hH hV.val_fld_6262) (schemesCurvesDef_800 hinv T A S S.boundary.length) hTS.2.2
    (schemesCurvesDef_800 hinv T A S S.boundary.length).length le_rfl
  rw [← SchemesCurvesNs346.schemes_curves_eq_of_ideal_lem_104] at h_eq_hyp_7498
  have h_eq_hyp_2814 := SchemesCurvesNs246.schemes_curves_prop_of_ideal_lem_18 h_eq_hyp_2502 S hV
    (schemesCurvesDef_800 hinv T A S S.boundary.length) h_eq_hyp_8730
    [SchemesCurvesNs346.idealIdealDef_58 (schemesCurvesDef_800 hinv T A S S.boundary.length) H]
    S.boundary.length h_eq_hyp_7498
  have h_eq_hyp_2584 := schemes_curves_prop_of_ideal_lem_108 h_eq_hyp_2502 (SchemesCurvesNs182.schemeDef_170 S q) hV' h_eq_hyp_4800 H'
    (@h_lt_hyp_1960 hV'.val_fld_6262)
    (schemesCurvesDef_800 hinv T A (SchemesCurvesNs182.schemeDef_170 S q) S.boundary.length) h_eq_hyp_5054.2.2
    (schemesCurvesDef_800 hinv T A (SchemesCurvesNs182.schemeDef_170 S q) S.boundary.length).length le_rfl
  rw [← SchemesCurvesNs346.schemes_curves_eq_of_ideal_lem_104, h_eq_hyp_2302] at h_eq_hyp_2584
  have h_eq_hyp_5632 := SchemesCurvesNs246.schemes_curves_prop_of_ideal_lem_18 h_eq_hyp_2502 (SchemesCurvesNs182.schemeDef_170 S q) hV'
    (schemesCurvesDef_800 hinv T A (SchemesCurvesNs182.schemeDef_170 S q) S.boundary.length) h_finite_hyp_114
    [SchemesCurvesNs346.idealIdealDef_58
      (schemesCurvesDef_800 hinv T A (SchemesCurvesNs182.schemeDef_170 S q) S.boundary.length) H']
    S.boundary.length h_eq_hyp_2584
  rw [SchemesCurvesNs504.schemes_curves_eq_of_ideal_lem_112, SchemesCurvesNs504.schemes_curves_eq_of_ideal_lem_112, h_eq_hyp_2302]
  have D := (key S.boundary.length le_rfl).schemeDef_22
  have h_step_hyp_61558 : (SchemesCurvesNs504.idealDef_54 S (schemesCurvesDef_800 hinv T A S S.boundary.length) h_eq_hyp_8730
      [SchemesCurvesNs346.idealIdealDef_58 (schemesCurvesDef_800 hinv T A S S.boundary.length) H]
      S.boundary.length).dim ≤ T.dim :=
    le_trans (schemes_curves_le_of_ideal_lem_8 h_eq_hyp_2502 S hV (schemesCurvesDef_800 hinv T A S S.boundary.length) h_eq_hyp_8730
      [SchemesCurvesNs346.idealIdealDef_58 (schemesCurvesDef_800 hinv T A S S.boundary.length) H]
      S.boundary.length) h_step_hyp_34806
  have h_eq_hyp_200 := schemes_curves_prop_of_scheme_lem_246 core_arithmetic_prop_lem_2620 S q hV'
    (schemesCurvesDef_800 hinv T A S S.boundary.length)
    (schemesCurvesDef_800 hinv T A (SchemesCurvesNs182.schemeDef_170 S q) S.boundary.length) D
    (schemes_curves_le_lem_408 h_eq_hyp_2502 S hV (schemesCurvesDef_800 hinv T A S S.boundary.length))
    (schemes_curves_le_lem_408 h_eq_hyp_2502 (SchemesCurvesNs182.schemeDef_170 S q) hV'
      (schemesCurvesDef_800 hinv T A (SchemesCurvesNs182.schemeDef_170 S q) S.boundary.length))
    h_eq_hyp_8730 h_finite_hyp_114
    [SchemesCurvesNs346.idealIdealDef_58 (schemesCurvesDef_800 hinv T A S S.boundary.length) H]
    S.boundary.length h_eq_hyp_2814
  have h_step_hyp_21784 : (SchemesCurvesNs504.idealDef_54 (SchemesCurvesNs182.schemeDef_170 S q)
      (schemesCurvesDef_800 hinv T A (SchemesCurvesNs182.schemeDef_170 S q) S.boundary.length) h_finite_hyp_114
      (SchemesCurvesNs182.idealIdealDef_30 S q (schemesCurvesDef_800 hinv T A S S.boundary.length)
        (schemesCurvesDef_800 hinv T A (SchemesCurvesNs182.schemeDef_170 S q) S.boundary.length) D
        [SchemesCurvesNs346.idealIdealDef_58 (schemesCurvesDef_800 hinv T A S S.boundary.length) H])
      S.boundary.length).dim ≤ T.dim :=
    le_trans (schemes_curves_le_of_ideal_lem_8 h_eq_hyp_2502 (SchemesCurvesNs182.schemeDef_170 S q) hV'
      (schemesCurvesDef_800 hinv T A (SchemesCurvesNs182.schemeDef_170 S q) S.boundary.length) h_finite_hyp_114 _
      S.boundary.length) h_le_hyp_68
  have h_card_le_hyp_212 := SchemesCurvesNs182.schemes_curves_prop_of_ideal_surj_lem_6 S q
      (schemesCurvesDef_800 hinv T A S S.boundary.length)
      (schemesCurvesDef_800 hinv T A (SchemesCurvesNs182.schemeDef_170 S q) S.boundary.length) D h_eq_hyp_2502 hinv T P A B 0
      (hspec 0) (fun S' _ i => A i S') (fun _ _ _ => rfl)
      [SchemesCurvesNs346.idealIdealDef_58 (schemesCurvesDef_800 hinv T A S S.boundary.length) H]
      S.boundary.length
      h_eq_hyp_8730 h_finite_hyp_114 hV hV.one_le_mult hO
      (schemes_curves_le_lem_408 h_eq_hyp_2502 S hV (schemesCurvesDef_800 hinv T A S S.boundary.length)) hV' h_eq_hyp_4800
      (schemes_curves_le_lem_408 h_eq_hyp_2502 (SchemesCurvesNs182.schemeDef_170 S q) hV'
        (schemesCurvesDef_800 hinv T A (SchemesCurvesNs182.schemeDef_170 S q) S.boundary.length))
      h_step_hyp_61558 (hmono _ _ h_step_hyp_61558 h_step_hyp_50318) h_eq_hyp_2814 (by simp)
      (supp_mem_lem_22 S (schemesCurvesDef_800 hinv T A S S.boundary.length) S.boundary.length hTS.1)
      h_step_hyp_21784 (hmono _ _ h_step_hyp_21784 h_step_hyp_50318) h_eq_hyp_200 (by simp)
      (supp_mem_lem_22 (SchemesCurvesNs182.schemeDef_170 S q)
        (schemesCurvesDef_800 hinv T A (SchemesCurvesNs182.schemeDef_170 S q) S.boundary.length) S.boundary.length
        h_eq_hyp_5054.1)
  have h_eq_hyp_7508 := schemes_curves_prop_of_ideal_lem_118 h_eq_hyp_2502 S hV hO H hH
    (schemesCurvesDef_800 hinv T A S S.boundary.length) h_eq_hyp_8730
  have h_eq_hyp_242 := schemes_curves_prop_of_ideal_lem_118 h_eq_hyp_2502 (SchemesCurvesNs182.schemeDef_170 S q) hV' h_eq_hyp_4800 H' h_lt_hyp_1960
    (schemesCurvesDef_800 hinv T A (SchemesCurvesNs182.schemeDef_170 S q) S.boundary.length) h_finite_hyp_114
  have h_eq_hyp_2540 := schemes_curves_prop_of_scheme_lem_512 h_step_hyp_14174 h_eq_hyp_2502 S hV q
    (schemesCurvesDef_800 hinv T A S S.boundary.length)
    (schemesCurvesDef_800 hinv T A (SchemesCurvesNs182.schemeDef_170 S q) S.boundary.length) D h_eq_hyp_8730 h_finite_hyp_114
    (SchemesCurvesNs346.idealIdealDef_58 (schemesCurvesDef_800 hinv T A S S.boundary.length) H) h_eq_hyp_7508
    [SchemesCurvesNs346.idealIdealDef_58 (schemesCurvesDef_800 hinv T A S S.boundary.length) H]
    S.boundary.length h_eq_hyp_2814
  have he := schemes_curves_prop_lem_306 h_eq_hyp_2502 core_arithmetic_prop_lem_2620 h_le_hyp_88 hinv P hmono A B hspec T h_step_hyp_50318
    (SchemesCurvesNs182.schemeDef_170 S q) hV' h_eq_hyp_4800 h_le_hyp_68
    (schemesCurvesDef_800 hinv T A (SchemesCurvesNs182.schemeDef_170 S q) S.boundary.length) h_finite_hyp_114 S.boundary.length
    ((SchemesCurvesNs346.idealIdealDef_58 (schemesCurvesDef_800 hinv T A S S.boundary.length) H).comap D.schemesCurvesDef_12)
    (SchemesCurvesNs346.idealIdealDef_58
      (schemesCurvesDef_800 hinv T A (SchemesCurvesNs182.schemeDef_170 S q) S.boundary.length) H')
    h_eq_hyp_200 h_eq_hyp_5632 h_eq_hyp_2540 h_eq_hyp_242
    (supp_mem_lem_22 (SchemesCurvesNs182.schemeDef_170 S q)
      (schemesCurvesDef_800 hinv T A (SchemesCurvesNs182.schemeDef_170 S q) S.boundary.length) S.boundary.length h_eq_hyp_5054.1)
  exact h_card_le_hyp_212.elim fun D' => SchemesCurvesNs138.schemes_curves_prop_of_scheme_lem_502 D'.schemes_curves_eq_lem_1760 he

end SchemesCurvesNs384

end SchemesCurvesNs936

end
