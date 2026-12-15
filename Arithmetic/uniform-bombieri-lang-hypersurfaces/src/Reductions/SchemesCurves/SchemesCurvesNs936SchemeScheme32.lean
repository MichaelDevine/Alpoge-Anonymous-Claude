import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs810
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesSchemePart26
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart3
import Reductions.SchemesCurves.SchemesCurvesNs936IdealScheme10Part2
import Reductions.SchemesCurves.SchemesCurvesNs936IdealEqSchemePart7
import Reductions.SchemesCurves.SchemesCurvesNs936IdealPrimeAbs
import Reductions.SchemesCurves.IsOpenMapSchemesCurvesMem
import Reductions.SchemesCurves.SchemesCurvesNs936IdealIdealIff
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeClosedScheme
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesClosedPart2
import Reductions.SchemesCurves.SchemesCurvesNs936IdealScheme82
import Reductions.SchemesCurves.SchemesCurvesNs936AbsExists108Part2
import Reductions.SchemesCurves.SchemesCurvesNs936IdealScheme66
import Reductions.SchemesCurves.SchemesCurvesNs936Abs482
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

namespace SchemesCurvesNs936

private def schemeSchemeDef_32 {Y : Scheme.{u}} {k : Type u} [Field k] {q : Y ⟶ Spec (CommRingCat.of k)}
    {V : Y.Opens} {m : ℕ} (c : SchemesCurvesNs632 q V m)
    (h_step_hyp_35400 : AlgebraicGeometry.Etale ((⊤ : V.toScheme.Opens).ι ≫ c.map)) :
    SchemesCurvesNs632 (V.ι ≫ q) (⊤ : V.toScheme.Opens) m where
  map := (⊤ : V.toScheme.Opens).ι ≫ c.map
  val_fld_5964 := by rw [Category.assoc, c.val_fld_5964]
  val_fld_5402 := h_step_hyp_35400

private theorem scheme_eq_lem_188 {Y : Scheme.{u}} {k : Type u} [Field k]
    {q : Y ⟶ Spec (CommRingCat.of k)} {V : Y.Opens} {m : ℕ} (c : SchemesCurvesNs632 q V m)
    (h_step_hyp_35400 : AlgebraicGeometry.Etale ((⊤ : V.toScheme.Opens).ι ≫ c.map))
    (S : Finset (Fin m)) :
    idealSchemeIdealDef_4 (c.mvpolyPolyIdealDef_54 S) (⊤ : V.toScheme.Opens) = (schemeSchemeDef_32 c h_step_hyp_35400).mvpolyPolyIdealDef_54 S := by
  simp only [schemes_curves_eq_of_ideal_scheme_lem_962, SchemesCurvesNs632.schemes_curves_eq_of_scheme_lem_210]
  exact (Scheme.IdealSheafData.comap_comp _ _ _).symm

private theorem schemes_curves_not_of_ideal_supp_lem_8 {Z : Scheme.{u}} {k : Type u} [Field k]
    (p : Z ⟶ Spec (CommRingCat.of k)) (IsConvexMeasureExistsPred82 : IsAffineOpen (⊤ : Z.Opens)) {m : ℕ}
    (c : SchemesCurvesNs632 p (⊤ : Z.Opens) m) (j : Fin m) (D : Z.IdealSheafData)
    (hD : idealSchemeIdealDef_4 D (⊤ : Z.Opens) = c.mvpolyPolyIdealDef_54 {j})
    (hsupp : ∀ y : ↥Z, y ∈ D.support) (y₀ : ↥Z) : False := by
  have hnzd := schemes_curves_mem_of_scheme_lem_6 IsConvexMeasureExistsPred82 c j
  have hno : ∀ y : ↥Z, y ∉ Z.basicOpen (c.artinGaloisDef_50 j) := by
    intro y hy
    have hu := (Z.mem_basicOpen (c.artinGaloisDef_50 j) y trivial).mp hy
    have h1 : IsIdealPrimeAbsExistsPred4 D y ≠ ⊤ := (supp_iff_of_ideal_lem_14 D y).mp (hsupp y)
    apply h1
    rw [ideal_eq_lem_428 p IsConvexMeasureExistsPred82 c j D hD y trivial, Ideal.span_singleton_eq_top]
    exact hu
  have hnil : IsNilpotent (c.artinGaloisDef_50 j) := by
    rw [Scheme.isNilpotent_iff_basicOpen_eq_bot_of_isCompact IsConvexMeasureExistsPred82.isCompact]
    refine le_antisymm ?_ bot_le
    intro y hy
    exact absurd hy (hno y)
  obtain ⟨n, hn⟩ := hnil
  have matrix_linear_le_lem_796 : (1 : ↑(Z.presheaf.obj (Opposite.op (⊤ : Z.Opens)))) = 0 :=
    (mem_nonZeroDivisors_iff.mp (pow_mem hnzd n)).2 1 (by rw [one_mul, hn])
  have h1 : IsIdealPrimeAbsExistsPred4 D y₀ ≠ ⊤ := (supp_iff_of_ideal_lem_14 D y₀).mp (hsupp y₀)
  apply h1
  rw [ideal_eq_lem_428 p IsConvexMeasureExistsPred82 c j D hD y₀ trivial, Ideal.eq_top_iff_one]
  have h_eq_zero_hyp_100 : (1 : ↑(Z.presheaf.stalk y₀)) = 0 := by
    have h := congrArg (CommRingCat.Hom.hom (Z.presheaf.germ (⊤ : Z.Opens) y₀ trivial)) matrix_linear_le_lem_796
    simp at h
  rw [h_eq_zero_hyp_100]
  exact Submodule.zero_mem _

theorem schemes_curves_prop_of_ideal_supp_lem_70 {Y : Scheme.{u}} {k : Type u} [Field k]
    (q : Y ⟶ Spec (CommRingCat.of k)) (K : Y.IdealSheafData)
    (hfin : (irreducibleComponents ↥Y).Finite)
    (hloc : ∀ y : ↥Y, y ∈ K.support → ∃ (U : Y.Opens) (_ : y ∈ U) (m : ℕ)
      (ch : SchemesCurvesNs632 q U m) (S : Finset (Fin m)),
      S.Nonempty ∧ idealSchemeIdealDef_4 K U = ch.mvpolyPolyIdealDef_54 S) :
    SchemesCurvesNs420 K := by
  rw [supp_iff_of_ideal_scheme_lem]
  intro T hT h_ideal_mem_hyp_60
  have h_irred_hyp_10 : IsIrreducible T := hT.1
  have h_eq_hyp_5090 : (irreducibleComponents ↥Y \ {T}).Finite := hfin.subset Set.sdiff_subset
  have h_closed_hyp : IsClosed (⋃₀ (irreducibleComponents ↥Y \ {T})) := by
    rw [Set.sUnion_eq_biUnion]
    exact Set.Finite.isClosed_biUnion h_eq_hyp_5090
      (fun s hs => isClosed_of_mem_irreducibleComponents s hs.1)
  have h_step_hyp_58366 : ∀ z : ↥Y, z ∉ (⋃₀ (irreducibleComponents ↥Y \ {T})) → z ∈ T := by
    intro z hz
    by_cases h_zmod_eq_hyp_14 : irreducibleComponent z = T
    · rw [← h_zmod_eq_hyp_14]
      exact mem_irreducibleComponent
    · exact (hz (Set.mem_sUnion.mpr ⟨irreducibleComponent z,
        ⟨irreducibleComponent_mem_irreducibleComponents z,
          fun hmem => h_zmod_eq_hyp_14 (Set.mem_singleton_iff.mp hmem)⟩,
        mem_irreducibleComponent⟩)).elim
  obtain ⟨x, h_step_hyp_16180, h_eq_hyp_5250⟩ :
      ∃ x : ↥Y, x ∈ T ∧ x ∉ (⋃₀ (irreducibleComponents ↥Y \ {T})) := by
    by_contra hcon
    push Not at hcon
    have hsub : T ⊆ ⋃₀ ((h_eq_hyp_5090.toFinset : Finset (Set ↥Y)) : Set (Set ↥Y)) := by
      intro t ht
      rw [Set.Finite.coe_toFinset]
      exact hcon t ht
    obtain ⟨C, h_poly_hyp_52, h_lt_hyp_1882⟩ := isIrreducible_iff_sUnion_isClosed.mp h_irred_hyp_10 h_eq_hyp_5090.toFinset
      (fun C hC => isClosed_of_mem_irreducibleComponents C (h_eq_hyp_5090.mem_toFinset.mp hC).1) hsub
    have hC := h_eq_hyp_5090.mem_toFinset.mp h_poly_hyp_52
    exact hC.2 (Set.mem_singleton_iff.mpr (Set.Subset.antisymm (hT.2 hC.1.1 h_lt_hyp_1882) h_lt_hyp_1882))
  obtain ⟨U, hxU, m, ch, S, h_nonempty_hyp_44, hKU⟩ := hloc x (h_ideal_mem_hyp_60 h_step_hyp_16180)
  obtain ⟨j, h_mem_hyp_3684⟩ := h_nonempty_hyp_44
  have h_step_hyp_44176 : IsOpen ((U : Set ↥Y) ∩ (⋃₀ (irreducibleComponents ↥Y \ {T}))ᶜ) :=
    U.isOpen.inter h_closed_hyp.isOpen_compl
  obtain ⟨V, h_step_hyp_28078, hxV, h_step_hyp_33630⟩ := exists_isAffineOpen_mem_and_subset
    (show x ∈ (⟨(U : Set ↥Y) ∩ (⋃₀ (irreducibleComponents ↥Y \ {T}))ᶜ, h_step_hyp_44176⟩ : Y.Opens) from
      ⟨hxU, h_eq_hyp_5250⟩)
  have h_scheme_hyp_2 : (V : Set ↥Y) ⊆ ((U : Set ↥Y) ∩ (⋃₀ (irreducibleComponents ↥Y \ {T}))ᶜ) := h_step_hyp_33630
  have hVU : V ≤ U := fun z hz => (h_scheme_hyp_2 hz).1
  have h_step_hyp_39134 : ∀ z : ↥Y, z ∈ V → z ∉ (⋃₀ (irreducibleComponents ↥Y \ {T})) :=
    fun z hz => (h_scheme_hyp_2 hz).2
  have hKV : idealSchemeIdealDef_4 K V = (ch.core_arithmetic_prop_of_inj_lem hVU).mvpolyPolyIdealDef_54 S :=
    schemes_curves_eq_of_ideal_lem_314 hVU ch K S hKU
  have : IsAffine V.toScheme := h_step_hyp_28078
  have h_step_hyp_3492 : IsAffineOpen (⊤ : V.toScheme.Opens) := isAffineOpen_top V.toScheme
  have h_step_hyp_35400 : AlgebraicGeometry.Etale ((⊤ : V.toScheme.Opens).ι ≫ (ch.core_arithmetic_prop_of_inj_lem hVU).map) := by
    have : AlgebraicGeometry.Etale (ch.core_arithmetic_prop_of_inj_lem hVU).map := (ch.core_arithmetic_prop_of_inj_lem hVU).val_fld_5402
    infer_instance
  have h_submodule_mem_hyp_26 : ∀ y : ↥V.toScheme, (V.ι).base y ∈ V := by
    intro y
    have h : ((V.ι).base y) ∈ (V : Set ↥Y) := by
      rw [← Scheme.Opens.range_ι V]
      exact ⟨y, rfl⟩
    exact h
  have hsupp : ∀ y : ↥V.toScheme,
      y ∈ ((ch.core_arithmetic_prop_of_inj_lem hVU).mvpolyPolyIdealDef_54 ({j} : Finset (Fin m))).support := by
    intro y
    have hyV : (V.ι).base y ∈ V := h_submodule_mem_hyp_26 y
    have hyT : (V.ι).base y ∈ T := h_step_hyp_58366 _ (h_step_hyp_39134 _ hyV)
    have hmem : (V.ι).base y ∈ (K.support : Set ↥Y) := h_ideal_mem_hyp_60 hyT
    have h2 : y ∈ ((K.comap V.ι).support : Set ↥V.toScheme) := by
      rw [supp_eq_of_ideal_scheme_lem_34 V.ι K]
      exact hmem
    have h3 : y ∈ ((ch.core_arithmetic_prop_of_inj_lem hVU).mvpolyPolyIdealDef_54 S).support := by
      rw [← hKV, schemes_curves_eq_of_ideal_scheme_lem_962]
      exact h2
    rw [← supp_iff_of_ideal_lem_12] at h3 ⊢
    exact le_trans h3 (schemes_curves_le_of_ideal_lem_88
      ((ch.core_arithmetic_prop_of_inj_lem hVU).schemes_curves_le_of_scheme_lem_10 (Finset.singleton_subset_iff.mpr h_mem_hyp_3684)) y)
  have y₀ : ↥V.toScheme := (⟨x, hxV⟩ : ↥V)
  exact schemes_curves_not_of_ideal_supp_lem_8 (V.ι ≫ q) h_step_hyp_3492 (schemeSchemeDef_32 (ch.core_arithmetic_prop_of_inj_lem hVU) h_step_hyp_35400) j
    ((ch.core_arithmetic_prop_of_inj_lem hVU).mvpolyPolyIdealDef_54 ({j} : Finset (Fin m)))
    (scheme_eq_lem_188 (ch.core_arithmetic_prop_of_inj_lem hVU) h_step_hyp_35400 ({j} : Finset (Fin m))) hsupp y₀

namespace SchemesCurvesNs552

variable {X X' : Scheme.{u}} {k : Type u} [Field k] {p : X' ⟶ Spec (CommRingCat.of k)}
  {τ : X ⟶ X'} {I : X.IdealSheafData} {c : ℕ}

abbrev schemeDef_230 (C : SchemesCurvesNs552 p τ I c) : Scheme.{u} :=
  C.val_fld_2428.idealDef_22.subscheme

abbrev schemesCurvesDef_764 (C : SchemesCurvesNs552 p τ I c) :
    C.schemeDef_230 ⟶ Spec (CommRingCat.of k) :=
  C.val_fld_2428.idealDef_22.subschemeι ≫ C.proj ≫ p

theorem schemes_curves_prop_lem_902 (C : SchemesCurvesNs552 p τ I c) :
    AlgebraicGeometry.Smooth C.schemesCurvesDef_764 :=
  ((schemes_curves_iff_of_ideal_scheme_lem_28 (C.proj ≫ p) C.val_fld_2428.idealDef_22).mp
    C.schemes_curves_prop_lem_1682).2

theorem ideal_prop_lem_42 (C : SchemesCurvesNs552 p τ I c) :
    SchemesCurvesNs108 C.schemesCurvesDef_764 ([] : List C.schemeDef_230.IdealSheafData) := by
  have : AlgebraicGeometry.Smooth C.schemesCurvesDef_764 := C.schemes_curves_prop_lem_902
  exact ideal_prop_of_scheme_lem_2 C.schemesCurvesDef_764

theorem schemes_curves_eq_lem_1098 (C : SchemesCurvesNs552 p τ I c) : IsAffine C.schemeDef_230 := by
  have : IsAffine C.val_fld_2428.matrix_linear_eq_lem_60 := C.schemes_curves_eq_lem_2210
  exact isAffine_of_isAffineHom C.val_fld_2428.idealDef_22.subschemeι

instance h_step_hyp_37384 (C : SchemesCurvesNs552 p τ I c) : IsAffine C.schemeDef_230 :=
  C.schemes_curves_eq_lem_1098

theorem schemes_curves_prop_of_closed_lem_2 (C : SchemesCurvesNs552 p τ I c) [IsClosedImmersion τ] :
    IsAffine C.schemeDef_62 := by
  have : IsAffine C.val_fld_2428.matrix_linear_eq_lem_60 := C.schemes_curves_eq_lem_2210
  have := C.closed_prop_lem_16
  exact isAffine_of_isAffineHom C.schemesCurvesDef_66

instance h_step_hyp_44666 (C : SchemesCurvesNs552 p τ I c) [IsClosedImmersion τ] :
    IsAffine C.schemeDef_62 :=
  C.schemes_curves_prop_of_closed_lem_2

theorem schemes_curves_prop_lem_1412 (C : SchemesCurvesNs552 p τ I c)
    [TopologicalSpace.NoetherianSpace ↥C.val_fld_2428.matrix_linear_eq_lem_60] :
    SchemesCurvesNs420 C.val_fld_2428.idealDef_22 := by
  refine schemes_curves_prop_of_ideal_supp_lem_70 (C.proj ≫ p) C.val_fld_2428.idealDef_22
    TopologicalSpace.NoetherianSpace.finite_irreducibleComponents ?_
  intro y hy
  obtain ⟨i, hi⟩ := C.val_fld_2428.schemes_curves_mem_lem_410 y
  rcases C.ideal_exists_of_mvpoly_poly_lem_16 i with htop | ⟨n, ch, j, hch⟩
  · exfalso
    have h1 : idealSchemeIdealDef_4 C.val_fld_2428.idealDef_22 (C.val_fld_2428.schemesCurvesDef_558 i) = ⊤ := by
      rw [SchemesCurvesNs346.SchemesCurvesNs352.schemes_curves_eq_lem_2212, htop]
      simp
    exact supp_prop_of_ideal_scheme_lem_2 _ _ h1 y hi hy
  · refine ⟨C.val_fld_2428.schemesCurvesDef_558 i, hi, n, C.val_fld_2428.schemesCurvesDef_274 i ch, {j},
      ⟨j, Finset.mem_singleton_self j⟩, ?_⟩
    rw [SchemesCurvesNs346.SchemesCurvesNs352.schemes_curves_eq_lem_2212, hch,
      SchemesCurvesNs346.SchemesCurvesNs352.schemes_curves_eq_lem_3846]

theorem scheme_le_of_closed_lem_2 (C : SchemesCurvesNs552 p τ I c) [IsClosedImmersion τ] :
    Scheme.Hom.ker C.closedDef ≤ C.idealDef_156 := by
  rw [C.schemes_curves_eq_of_closed_lem_6]
  exact schemes_curves_le_of_ideal_scheme_lem_106 C.closedDef (I.comap C.schemesCurvesDef_682)

theorem supp_scheme_subset_of_closed_lem (C : SchemesCurvesNs552 p τ I c)
    [IsClosedImmersion τ] :
    (C.idealDef_156.support : Set ↥C.schemeDef_230) ⊆
      ((Scheme.Hom.ker C.closedDef).support : Set ↥C.schemeDef_230) := by
  intro x hx
  have hx' : x ∈ C.idealDef_156.support := hx
  rw [supp_iff_of_ideal_lem_14] at hx'
  show x ∈ (Scheme.Hom.ker C.closedDef).support
  rw [supp_iff_of_ideal_lem_14]
  intro det_exists_lem_30
  have h1 := schemes_curves_le_of_ideal_lem_36 (scheme_le_of_closed_lem_2 C) x
  rw [det_exists_lem_30, top_le_iff] at h1
  exact hx' h1

theorem scheme_prop_of_closed_lem_4 (C : SchemesCurvesNs552 p τ I c) [IsClosedImmersion τ]
    [TopologicalSpace.NoetherianSpace ↥C.schemeDef_230]
    (hloc : ∀ x : ↥C.schemeDef_62, ∃ (W : C.schemeDef_230.Opens)
      (_ : C.closedDef.base x ∈ W) (m : ℕ) (ch : SchemesCurvesNs632 C.schemesCurvesDef_764 W m)
      (S : Finset (Fin m)),
      S.Nonempty ∧ idealSchemeIdealDef_4 (Scheme.Hom.ker C.closedDef) W = ch.mvpolyPolyIdealDef_54 S) :
    SchemesCurvesNs420 (Scheme.Hom.ker C.closedDef) := by
  refine schemes_curves_prop_of_ideal_supp_lem_70 C.schemesCurvesDef_764 (Scheme.Hom.ker C.closedDef)
    TopologicalSpace.NoetherianSpace.finite_irreducibleComponents ?_
  intro y hy
  obtain ⟨x, hx⟩ : ∃ x : ↥C.schemeDef_62, C.closedDef.base x = y := by
    have hr : ((Scheme.Hom.ker C.closedDef).support : Set ↥C.schemeDef_230)
        = Set.range (⇑C.closedDef) := by
      rw [Scheme.Hom.support_ker]
      exact (AlgebraicGeometry.IsClosedImmersion.isClosedEmbedding
        C.closedDef).isClosed_range.closure_eq
    have hy' : y ∈ Set.range (⇑C.closedDef) := by
      rw [← hr]; exact hy
    exact hy'
  obtain ⟨W, hW, m, ch, S, hS, hres⟩ := hloc x
  exact ⟨W, hx ▸ hW, m, ch, S, hS, hres⟩

theorem schemes_curves_prop_of_closed_scheme_lem_6 (C : SchemesCurvesNs552 p τ I c) [IsClosedImmersion τ]
    [TopologicalSpace.NoetherianSpace ↥C.schemeDef_230]
    (hloc : ∀ x : ↥C.schemeDef_62, ∃ (W : C.schemeDef_230.Opens)
      (_ : C.closedDef.base x ∈ W) (m : ℕ) (ch : SchemesCurvesNs632 C.schemesCurvesDef_764 W m)
      (S : Finset (Fin m)),
      S.Nonempty ∧ idealSchemeIdealDef_4 (Scheme.Hom.ker C.closedDef) W = ch.mvpolyPolyIdealDef_54 S) :
    SchemesCurvesNs420 C.idealDef_156 := by
  have det_exists_lem_30 := C.scheme_prop_of_closed_lem_4 hloc
  rw [supp_iff_of_ideal_scheme_lem] at det_exists_lem_30 ⊢
  intro T hT h_ideal_mem_hyp_60
  exact det_exists_lem_30 T hT (h_ideal_mem_hyp_60.trans (C.supp_scheme_subset_of_closed_lem))

theorem schemes_curves_lt_lem_50 (C : SchemesCurvesNs552 p τ I c)
    [AlgebraicGeometry.LocallyOfFiniteType p]
    [TopologicalSpace.NoetherianSpace ↥C.val_fld_2428.matrix_linear_eq_lem_60]
    [Nonempty ↥C.schemeDef_230] :
    schemeSchemeDef_8 C.schemeDef_230 < schemeSchemeDef_8 C.val_fld_2428.matrix_linear_eq_lem_60 := by
  have : AlgebraicGeometry.LocallyOfFiniteType (C.proj ≫ p) := C.schemes_curves_finite_lem_52
  have : AlgebraicGeometry.QuasiCompact (C.proj ≫ p) := C.schemes_curves_prop_lem_1684
  have det_exists_lem_30 : SchemesCurvesNs420 (Scheme.Hom.ker C.val_fld_2428.idealDef_22.subschemeι) := by
    rw [Scheme.IdealSheafData.ker_subschemeι]
    exact C.schemes_curves_prop_lem_1412
  exact schemes_curves_lt_of_closed_scheme_lem (C.proj ≫ p)
    C.val_fld_2428.idealDef_22.subschemeι det_exists_lem_30

end SchemesCurvesNs552

end SchemesCurvesNs936

end
