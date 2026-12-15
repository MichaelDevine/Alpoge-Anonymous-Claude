import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSuppSchemePart5
import Reductions.SchemesCurves.SchemesCurvesNs936IdealScheme84
import Reductions.SchemesCurves.SchemesCurvesNs936IdealIdealSchemePart4
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs294
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart31
import Reductions.SchemesCurves.SchemesCurvesNs936MvpolyPolyIdeal
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesSchemePart26
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart76
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart3
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemesCurvesNs936

private theorem schemes_curves_eq_of_scheme_lem_92 {X : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {U : X.Opens} {m : ℕ} (c : SchemesCurvesNs632 p U m)
    (V : U.toScheme.Opens) :
    (V.ι ≫ c.map) ≫ schemesCurvesDef_378 k m = V.ι ≫ (U.ι ≫ p) := by
  rw [Category.assoc, c.val_fld_5964]

private theorem schemes_curves_prop_of_scheme_lem_630 {X : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {U : X.Opens} {m : ℕ} (c : SchemesCurvesNs632 p U m)
    (V : U.toScheme.Opens) :
    AlgebraicGeometry.Etale (V.ι ≫ c.map) := by
  have : AlgebraicGeometry.Etale c.map := c.val_fld_5402
  infer_instance

def SchemesCurvesNs632.schemeDef_70 {X : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {U : X.Opens} {m : ℕ} (c : SchemesCurvesNs632 p U m)
    (V : U.toScheme.Opens) : SchemesCurvesNs632 (U.ι ≫ p) V m where
  map := V.ι ≫ c.map
  val_fld_5964 := schemes_curves_eq_of_scheme_lem_92 c V
  val_fld_5402 := schemes_curves_prop_of_scheme_lem_630 c V

@[simp]
theorem SchemesCurvesNs632.schemes_curves_eq_of_scheme_lem_672 {X : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {U : X.Opens} {m : ℕ} (c : SchemesCurvesNs632 p U m)
    (V : U.toScheme.Opens) :
    (c.schemeDef_70 V).map = V.ι ≫ c.map := rfl

theorem SchemesCurvesNs632.schemes_curves_eq_of_scheme_lem_1118 {X : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {U : X.Opens} {m : ℕ} (c : SchemesCurvesNs632 p U m)
    (V : U.toScheme.Opens) (T : Finset (Fin m)) :
    idealSchemeIdealDef_4 (c.mvpolyPolyIdealDef_54 T) V = (c.schemeDef_70 V).mvpolyPolyIdealDef_54 T := by
  simp only [schemes_curves_eq_of_ideal_scheme_lem_962, SchemesCurvesNs632.schemes_curves_eq_of_scheme_lem_210, SchemesCurvesNs632.schemes_curves_eq_of_scheme_lem_672,
    Scheme.IdealSheafData.comap_comp]

theorem SchemesCurvesNs632.ideal_eq_of_scheme_lem_110 {X : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {U : X.Opens} {m : ℕ} (c : SchemesCurvesNs632 p U m)
    {V : U.toScheme.Opens} (hV : IsAffineOpen V) (T : Finset (Fin m)) :
    (c.mvpolyPolyIdealDef_54 T).ideal ⟨V, hV⟩ = Ideal.span ((c.schemeDef_70 V).artinGaloisDef_50 '' ↑T) := by
  exact SchemesCurvesNs632.ideal_eq_lem_158 (c.schemeDef_70 V) hV (c.mvpolyPolyIdealDef_54 T) T
    (c.schemes_curves_eq_of_scheme_lem_1118 V T)

theorem SchemesCurvesNs632.ideal_eq_of_scheme_lem_64 {X : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {U : X.Opens} {m : ℕ} (c : SchemesCurvesNs632 p U m)
    {V : U.toScheme.Opens} (hV : IsAffineOpen V) (i : Fin m) :
    (c.mvpolyPolyIdealDef_54 {i}).ideal ⟨V, hV⟩ = Ideal.span {(c.schemeDef_70 V).artinGaloisDef_50 i} := by
  rw [c.ideal_eq_of_scheme_lem_110 hV {i}, Finset.coe_singleton, Set.image_singleton]

theorem SchemesCurvesNs632.schemes_curves_eq_of_scheme_lem_146 {X : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {U : X.Opens} {m : ℕ} (c : SchemesCurvesNs632 p U m)
    (j s : Fin m) (hjs : j ≠ s)
    [QuasiCompact (schemeIdealSchemeDef_6 (c.mvpolyPolyIdealDef_54 {s})
      (c.mvpolyPolyIdealDef_54 {j} * c.mvpolyPolyIdealDef_54 {s}))] :
    matrixLinearDef_12 (c.mvpolyPolyIdealDef_54 {s}) (c.mvpolyPolyIdealDef_54 {j} * c.mvpolyPolyIdealDef_54 {s}) = c.mvpolyPolyIdealDef_54 {j} := by
  have key : ∀ V : U.toScheme.affineOpens,
      (matrixLinearDef_12 (c.mvpolyPolyIdealDef_54 {s}) (c.mvpolyPolyIdealDef_54 {j} * c.mvpolyPolyIdealDef_54 {s})).ideal V =
        (c.mvpolyPolyIdealDef_54 {j}).ideal V := by
    intro V
    have ht : (c.mvpolyPolyIdealDef_54 {s}).ideal V = Ideal.span {(c.schemeDef_70 V.1).artinGaloisDef_50 s} :=
      c.ideal_eq_of_scheme_lem_64 V.2 s
    have hu : (c.mvpolyPolyIdealDef_54 {j}).ideal V = Ideal.span {(c.schemeDef_70 V.1).artinGaloisDef_50 j} :=
      c.ideal_eq_of_scheme_lem_64 V.2 j
    have h_eq_hyp_6846 : (c.mvpolyPolyIdealDef_54 {j} * c.mvpolyPolyIdealDef_54 {s}).ideal V =
        Ideal.span {(c.schemeDef_70 V.1).artinGaloisDef_50 s} * (c.mvpolyPolyIdealDef_54 {j}).ideal V := by
      rw [Scheme.IdealSheafData.ideal_mul, Pi.mul_apply, ht]
      exact mul_comm _ _
    have matrix_eq_zero_lem_168 : ∀ g : Γ(U.toScheme, V.1),
        (c.schemeDef_70 V.1).artinGaloisDef_50 s * g ∈ (c.mvpolyPolyIdealDef_54 {j}).ideal V →
          g ∈ (c.mvpolyPolyIdealDef_54 {j}).ideal V := by
      intro g hg
      rw [hu] at hg ⊢
      exact ideal_mem_lem_138 V.2 (c.schemeDef_70 V.1) hjs g hg
    exact schemes_curves_eq_of_ideal_scheme_lem_194 _ _ V _ ht _ h_eq_hyp_6846 matrix_eq_zero_lem_168
  exact Scheme.IdealSheafData.ext (funext key)

theorem SchemesCurvesNs632.schemes_curves_eq_of_scheme_lem_1032 {X : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {U : X.Opens} {m : ℕ} (c : SchemesCurvesNs632 p U m) (s : Fin m)
    [QuasiCompact (schemeIdealSchemeDef_6 (c.mvpolyPolyIdealDef_54 {s}) (c.mvpolyPolyIdealDef_54 {s}))] :
    matrixLinearDef_12 (c.mvpolyPolyIdealDef_54 {s}) (c.mvpolyPolyIdealDef_54 {s}) = ⊤ := by
  have key : ∀ V : U.toScheme.affineOpens,
      (matrixLinearDef_12 (c.mvpolyPolyIdealDef_54 {s}) (c.mvpolyPolyIdealDef_54 {s})).ideal V = ⊤ := by
    intro V
    have ht : (c.mvpolyPolyIdealDef_54 {s}).ideal V = Ideal.span {(c.schemeDef_70 V.1).artinGaloisDef_50 s} :=
      c.ideal_eq_of_scheme_lem_64 V.2 s
    exact schemes_curves_eq_of_ideal_scheme_lem_32 (c.mvpolyPolyIdealDef_54 {s}) (c.mvpolyPolyIdealDef_54 {s}) V
      ((c.schemeDef_70 V.1).artinGaloisDef_50 s) ht 1 (by simp [ht])
  ext V
  simp [key V, Scheme.IdealSheafData.ideal_top, Pi.top_apply]

private theorem ideal_mem_of_scheme_lem {X : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {U : X.Opens} {m : ℕ}
    (hU : IsAffineOpen U) (c : SchemesCurvesNs632 p U m) {j s : Fin m} (hjs : j ≠ s) :
    ∀ (n : ℕ) (x : ↑(X.presheaf.obj (op U))),
      c.artinGaloisDef_50 s ^ n * x ∈ Ideal.span {c.artinGaloisDef_50 j} → x ∈ Ideal.span {c.artinGaloisDef_50 j} := by
  intro n
  induction n with
  | zero =>
      intro x hx
      simpa using hx
  | succ n ih =>
      intro x hx
      refine ideal_mem_lem_138 hU c hjs x (ih (c.artinGaloisDef_50 s * x) ?_)
      have h : c.artinGaloisDef_50 s ^ n * (c.artinGaloisDef_50 s * x) = c.artinGaloisDef_50 s ^ (n + 1) * x := by ring
      rw [h]
      exact hx

theorem SchemesCurvesNs632.schemes_curves_eq_of_scheme_lem_1088 {X : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {U : X.Opens} {m : ℕ} (c : SchemesCurvesNs632 p U m)
    (j s : Fin m) (hjs : j ≠ s)
    [QuasiCompact (schemeIdealSchemeDef_6 (c.mvpolyPolyIdealDef_54 {s}) (c.mvpolyPolyIdealDef_54 {j}))] :
    matrixLinearDef_12 (c.mvpolyPolyIdealDef_54 {s}) (c.mvpolyPolyIdealDef_54 {j}) = c.mvpolyPolyIdealDef_54 {j} := by
  ext V f
  have hVs : (c.mvpolyPolyIdealDef_54 {s}).ideal V = Ideal.span {(c.schemeDef_70 V.1).artinGaloisDef_50 s} :=
    c.ideal_eq_of_scheme_lem_64 V.2 s
  have h_ideal_eq_hyp : (c.mvpolyPolyIdealDef_54 {j}).ideal V = Ideal.span {(c.schemeDef_70 V.1).artinGaloisDef_50 j} :=
    c.ideal_eq_of_scheme_lem_64 V.2 j
  rw [schemes_curves_mem_of_ideal_scheme_lem_36 (c.mvpolyPolyIdealDef_54 {s}) (c.mvpolyPolyIdealDef_54 {j}) V
      ((c.schemeDef_70 V.1).artinGaloisDef_50 s) hVs f, h_ideal_eq_hyp]
  constructor
  · rintro ⟨n, hn⟩
    exact ideal_mem_of_scheme_lem V.2 (c.schemeDef_70 V.1) hjs n f hn
  · intro hf
    exact ⟨0, by simpa using hf⟩

namespace SchemesCurvesNs294

variable {X X₁ : Scheme.{u}} {k : Type u} [Field k]
  {p : X ⟶ Spec (CommRingCat.of k)} {π : X₁ ⟶ X} {U : X.Opens} {m : ℕ}
  {c : SchemesCurvesNs632 p U m} {S : Finset (Fin m)} {s : Fin m}

theorem schemes_curves_eq_of_ideal_lem_92 (B : SchemesCurvesNs294 π c S s)
    (Z D : X.IdealSheafData) [QuasiCompact (schemeIdealSchemeDef_16 π Z D)]
    (hs : s ∈ S) (IsConvexMeasureExistsPred82 : idealSchemeIdealDef_4 Z U = c.mvpolyPolyIdealDef_54 S)
    (j : Fin m) (hj : j ∈ S) (hjs : j ≠ s)
    (hD : idealSchemeIdealDef_4 D U = c.mvpolyPolyIdealDef_54 {j}) :
    idealSchemeIdealDef_4 (idealIdealSchemeDef_4 π Z D) B.domain = B.artin_galois_eq_lem_7100.mvpolyPolyIdealDef_54 {j} := by
  have h_ne_zero_hyp_1238 : QuasiCompact (schemeIdealSchemeDef_6 (Z.comap π) (D.comap π)) :=
    inferInstanceAs (QuasiCompact (schemeIdealSchemeDef_16 π Z D))
  have hE : idealSchemeIdealDef_4 (Z.comap π) B.domain = B.artin_galois_eq_lem_7100.mvpolyPolyIdealDef_54 {s} := by
    have h := B.schemes_curves_dvd_of_ideal_scheme_lem_2 Z hs IsConvexMeasureExistsPred82
    rwa [schemes_curves_eq_of_ideal_scheme_lem_404] at h
  have h_step_hyp_3686 : idealSchemeIdealDef_4 (D.comap π) B.domain =
      B.artin_galois_eq_lem_7100.mvpolyPolyIdealDef_54 {j} * B.artin_galois_eq_lem_7100.mvpolyPolyIdealDef_54 {s} :=
    B.schemes_curves_eq_of_ideal_lem_356 D j hj hjs hD
  have hq := schemes_curves_prop_of_ideal_scheme_lem_60 (Z.comap π) (D.comap π) B.domain
  rw [hE, h_step_hyp_3686] at hq
  have := hq
  rw [schemes_curves_eq_of_ideal_scheme_lem_40, schemes_curves_eq_of_ideal_scheme_lem_450 (Z.comap π) (D.comap π) B.domain,
    hE, h_step_hyp_3686]
  exact B.artin_galois_eq_lem_7100.schemes_curves_eq_of_scheme_lem_146 j s hjs

theorem schemes_curves_eq_of_ideal_lem_218 (B : SchemesCurvesNs294 π c S s)
    (Z D : X.IdealSheafData) [QuasiCompact (schemeIdealSchemeDef_16 π Z D)]
    (hs : s ∈ S) (IsConvexMeasureExistsPred82 : idealSchemeIdealDef_4 Z U = c.mvpolyPolyIdealDef_54 S)
    (hD : idealSchemeIdealDef_4 D U = c.mvpolyPolyIdealDef_54 {s}) :
    idealSchemeIdealDef_4 (idealIdealSchemeDef_4 π Z D) B.domain = ⊤ := by
  have h_ne_zero_hyp_1238 : QuasiCompact (schemeIdealSchemeDef_6 (Z.comap π) (D.comap π)) :=
    inferInstanceAs (QuasiCompact (schemeIdealSchemeDef_16 π Z D))
  have hE : idealSchemeIdealDef_4 (Z.comap π) B.domain = B.artin_galois_eq_lem_7100.mvpolyPolyIdealDef_54 {s} := by
    have h := B.schemes_curves_dvd_of_ideal_scheme_lem_2 Z hs IsConvexMeasureExistsPred82
    rwa [schemes_curves_eq_of_ideal_scheme_lem_404] at h
  have h_step_hyp_3686 : idealSchemeIdealDef_4 (D.comap π) B.domain = B.artin_galois_eq_lem_7100.mvpolyPolyIdealDef_54 {s} :=
    B.schemes_curves_eq_of_ideal_lem_510 D hD
  have hq := schemes_curves_prop_of_ideal_scheme_lem_60 (Z.comap π) (D.comap π) B.domain
  rw [hE, h_step_hyp_3686] at hq
  have := hq
  rw [schemes_curves_eq_of_ideal_scheme_lem_40, schemes_curves_eq_of_ideal_scheme_lem_450 (Z.comap π) (D.comap π) B.domain,
    hE, h_step_hyp_3686]
  exact B.artin_galois_eq_lem_7100.schemes_curves_eq_of_scheme_lem_1032 s

theorem schemes_curves_eq_of_ideal_lem_318 (B : SchemesCurvesNs294 π c S s)
    (Z D : X.IdealSheafData) [QuasiCompact (schemeIdealSchemeDef_16 π Z D)]
    (hs : s ∈ S) (IsConvexMeasureExistsPred82 : idealSchemeIdealDef_4 Z U = c.mvpolyPolyIdealDef_54 S)
    (j : Fin m) (hj : j ∉ S)
    (hD : idealSchemeIdealDef_4 D U = c.mvpolyPolyIdealDef_54 {j}) :
    idealSchemeIdealDef_4 (idealIdealSchemeDef_4 π Z D) B.domain = B.artin_galois_eq_lem_7100.mvpolyPolyIdealDef_54 {j} := by
  have h_ne_zero_hyp_1238 : QuasiCompact (schemeIdealSchemeDef_6 (Z.comap π) (D.comap π)) :=
    inferInstanceAs (QuasiCompact (schemeIdealSchemeDef_16 π Z D))
  have hjs : j ≠ s := by
    rintro rfl
    exact hj hs
  have hE : idealSchemeIdealDef_4 (Z.comap π) B.domain = B.artin_galois_eq_lem_7100.mvpolyPolyIdealDef_54 {s} := by
    have h := B.schemes_curves_dvd_of_ideal_scheme_lem_2 Z hs IsConvexMeasureExistsPred82
    rwa [schemes_curves_eq_of_ideal_scheme_lem_404] at h
  have h_step_hyp_3686 : idealSchemeIdealDef_4 (D.comap π) B.domain = B.artin_galois_eq_lem_7100.mvpolyPolyIdealDef_54 {j} :=
    B.schemes_curves_eq_of_ideal_lem_302 D j hj hD
  have hq := schemes_curves_prop_of_ideal_scheme_lem_60 (Z.comap π) (D.comap π) B.domain
  rw [hE, h_step_hyp_3686] at hq
  have := hq
  rw [schemes_curves_eq_of_ideal_scheme_lem_40, schemes_curves_eq_of_ideal_scheme_lem_450 (Z.comap π) (D.comap π) B.domain,
    hE, h_step_hyp_3686]
  exact B.artin_galois_eq_lem_7100.schemes_curves_eq_of_scheme_lem_1088 j s hjs

theorem schemes_curves_eq_of_ideal_lem_444 (B : SchemesCurvesNs294 π c S s)
    (Z D : X.IdealSheafData) [QuasiCompact (schemeIdealSchemeDef_16 π Z D)]
    (hs : s ∈ S) (IsConvexMeasureExistsPred82 : idealSchemeIdealDef_4 Z U = c.mvpolyPolyIdealDef_54 S)
    (j : Fin m) (hD : idealSchemeIdealDef_4 D U = c.mvpolyPolyIdealDef_54 {j}) :
    idealSchemeIdealDef_4 (idealIdealSchemeDef_4 π Z D) B.domain =
      if j = s then ⊤ else B.artin_galois_eq_lem_7100.mvpolyPolyIdealDef_54 {j} := by
  by_cases hj : j = s
  · rw [if_pos hj]
    have hD' : idealSchemeIdealDef_4 D U = c.mvpolyPolyIdealDef_54 {s} := by rw [hD, hj]
    exact B.schemes_curves_eq_of_ideal_lem_218 Z D hs IsConvexMeasureExistsPred82 hD'
  · rw [if_neg hj]
    by_cases h_mem_hyp_3684 : j ∈ S
    · exact B.schemes_curves_eq_of_ideal_lem_92 Z D hs IsConvexMeasureExistsPred82 j h_mem_hyp_3684 hj hD
    · exact B.schemes_curves_eq_of_ideal_lem_318 Z D hs IsConvexMeasureExistsPred82 j h_mem_hyp_3684 hD

theorem schemes_curves_eq_of_ideal_lem_508 (B : SchemesCurvesNs294 π c S s)
    (Z D : X.IdealSheafData) (hD : idealSchemeIdealDef_4 D U = ⊤) :
    idealSchemeIdealDef_4 (idealIdealSchemeDef_4 π Z D) B.domain = ⊤ := by
  have h1 : idealSchemeIdealDef_4 (D.comap π) B.domain = ⊤ := B.schemes_curves_eq_of_ideal_lem_494 D hD
  have h2 : D.comap π ≤ idealIdealSchemeDef_4 π Z D := schemes_curves_le_of_ideal_scheme_lem_156 π Z D
  have h3 : idealSchemeIdealDef_4 (D.comap π) B.domain ≤
      idealSchemeIdealDef_4 (idealIdealSchemeDef_4 π Z D) B.domain := by
    rw [schemes_curves_eq_of_ideal_scheme_lem_962, schemes_curves_eq_of_ideal_scheme_lem_962]
    exact Scheme.IdealSheafData.comap_mono (Scheme.Opens.ι B.domain) h2
  rw [h1] at h3
  exact le_antisymm le_top h3

end SchemesCurvesNs294

end SchemesCurvesNs936

end
