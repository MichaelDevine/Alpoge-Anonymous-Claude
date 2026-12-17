import Mathlib
import Reductions.Scheme.SchemeSheafList19
import Reductions.Scheme.SchemeSheafMvpoly5
import Reductions.Scheme.SchemeSheafIdeal27
import Reductions.Scheme.SchemeSheafList54
import Reductions.Scheme.SchemeSheafMvpolyEq11
import Reductions.Scheme.SchemeSheafSubmodule
import Reductions.Scheme.SchemeSheafContinuousMem
import Reductions.Scheme.SchemeSheafFinset
import Reductions.Scheme.SchemeSheafRingHom22
import Reductions.Scheme.SchemeSheafFinset8
import Reductions.Scheme.SchemeSheafIdeal6
import Reductions.Scheme.SchemeSheafIdeal20
import Reductions.Scheme.SchemeSheafList11
import Reductions.Scheme.SchemeSheafList60
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

namespace AuxNs6572

private def schemeDef_128 {Y : Scheme.{u}} {k : Type u} [Field k] {q : Y ⟶ Spec (CommRingCat.of k)}
    {V : Y.Opens} {m : ℕ} (c : AuxNs4495 q V m)
    (h_step_31211 : AlgebraicGeometry.Etale ((⊤ : V.toScheme.Opens).ι ≫ c.map)) :
    AuxNs4495 (V.ι ≫ q) (⊤ : V.toScheme.Opens) m where
  map := (⊤ : V.toScheme.Opens).ι ≫ c.map
  fld_2632 := by rw [Category.assoc, c.fld_2632]
  fld_2378 := h_step_31211

private theorem eq_of_scheme_finset_lem_3 {Y : Scheme.{u}} {k : Type u} [Field k]
    {q : Y ⟶ Spec (CommRingCat.of k)} {V : Y.Opens} {m : ℕ} (c : AuxNs4495 q V m)
    (h_step_31211 : AlgebraicGeometry.Etale ((⊤ : V.toScheme.Opens).ι ≫ c.map))
    (S : Finset (Fin m)) :
    schemeSheafComapDef_13 (c.finsetDef_119 S) (⊤ : V.toScheme.Opens) = (schemeDef_128 c h_step_31211).finsetDef_119 S := by
  simp only [comap_eq_of_scheme_sheaf_lem_196, AuxNs4495.comap_eq_of_scheme_finset_lem_2]
  exact (Scheme.IdealSheafData.comap_comp _ _ _).symm

private theorem of_scheme_sheaf_lem_229 {Z : Scheme.{u}} {k : Type u} [Field k]
    (p : Z ⟶ Spec (CommRingCat.of k)) (aux_sym_5944 : IsAffineOpen (⊤ : Z.Opens)) {m : ℕ}
    (c : AuxNs4495 p (⊤ : Z.Opens) m) (j : Fin m) (D : Z.IdealSheafData)
    (hD : schemeSheafComapDef_13 D (⊤ : Z.Opens) = c.finsetDef_119 {j})
    (hsupp : ∀ y : ↥Z, y ∈ D.support) (y₀ : ↥Z) : False := by
  have hnzd := aux_mem_lem_652 aux_sym_5944 c j
  have hno : ∀ y : ↥Z, y ∉ Z.basicOpen (c.aux_sym_271 j) := by
    intro y hy
    have hu := (Z.mem_basicOpen (c.aux_sym_271 j) y trivial).mp hy
    have h1 : sheafIdealDef D y ≠ ⊤ := (iff_of_sheaf_lem_13 D y).mp (hsupp y)
    apply h1
    rw [ideal_of_sheaf_lem_4 p aux_sym_5944 c j D hD y trivial, Ideal.span_singleton_eq_top]
    exact hu
  have hnil : IsNilpotent (c.aux_sym_271 j) := by
    rw [Scheme.isNilpotent_iff_basicOpen_eq_bot_of_isCompact aux_sym_5944.isCompact]
    refine le_antisymm ?_ bot_le
    intro y hy
    exact absurd hy (hno y)
  obtain ⟨n, hn⟩ := hnil
  have aux_sym_3753 : (1 : ↑(Z.presheaf.obj (Opposite.op (⊤ : Z.Opens)))) = 0 :=
    (mem_nonZeroDivisors_iff.mp (pow_mem hnzd n)).2 1 (by rw [one_mul, hn])
  have h1 : sheafIdealDef D y₀ ≠ ⊤ := (iff_of_sheaf_lem_13 D y₀).mp (hsupp y₀)
  apply h1
  rw [ideal_of_sheaf_lem_4 p aux_sym_5944 c j D hD y₀ trivial, Ideal.eq_top_iff_one]
  have h_step_33560 : (1 : ↑(Z.presheaf.stalk y₀)) = 0 := by
    have h := congrArg (CommRingCat.Hom.hom (Z.presheaf.germ (⊤ : Z.Opens) y₀ trivial)) aux_sym_3753
    simp at h
  rw [h_step_33560]
  exact Submodule.zero_mem _

theorem of_scheme_sheaf_lem_216 {Y : Scheme.{u}} {k : Type u} [Field k]
    (q : Y ⟶ Spec (CommRingCat.of k)) (K : Y.IdealSheafData)
    (hfin : (irreducibleComponents ↥Y).Finite)
    (hloc : ∀ y : ↥Y, y ∈ K.support → ∃ (U : Y.Opens) (_ : y ∈ U) (m : ℕ)
      (ch : AuxNs4495 q U m) (S : Finset (Fin m)),
      S.Nonempty ∧ schemeSheafComapDef_13 K U = ch.finsetDef_119 S) :
    AuxNs2963 K := by
  rw [iff_of_scheme_sheaf_lem]
  intro T hT h_step_50408
  have h_step_4537 : IsIrreducible T := hT.1
  have h_step_29566 : (irreducibleComponents ↥Y \ {T}).Finite := hfin.subset Set.sdiff_subset
  have h_step_263 : IsClosed (⋃₀ (irreducibleComponents ↥Y \ {T})) := by
    rw [Set.sUnion_eq_biUnion]
    exact Set.Finite.isClosed_biUnion h_step_29566
      (fun s hs => isClosed_of_mem_irreducibleComponents s hs.1)
  have h_step_51658 : ∀ z : ↥Y, z ∉ (⋃₀ (irreducibleComponents ↥Y \ {T})) → z ∈ T := by
    intro z hz
    by_cases h_step_12015 : irreducibleComponent z = T
    · rw [← h_step_12015]
      exact mem_irreducibleComponent
    · exact (hz (Set.mem_sUnion.mpr ⟨irreducibleComponent z,
        ⟨irreducibleComponent_mem_irreducibleComponents z,
          fun hmem => h_step_12015 (Set.mem_singleton_iff.mp hmem)⟩,
        mem_irreducibleComponent⟩)).elim
  obtain ⟨x, h_step_14262, h_step_30374⟩ :
      ∃ x : ↥Y, x ∈ T ∧ x ∉ (⋃₀ (irreducibleComponents ↥Y \ {T})) := by
    by_contra hcon
    push Not at hcon
    have hsub : T ⊆ ⋃₀ ((h_step_29566.toFinset : Finset (Set ↥Y)) : Set (Set ↥Y)) := by
      intro t ht
      rw [Set.Finite.coe_toFinset]
      exact hcon t ht
    obtain ⟨C, h_step_27299, h_step_45494⟩ := isIrreducible_iff_sUnion_isClosed.mp h_step_4537 h_step_29566.toFinset
      (fun C hC => isClosed_of_mem_irreducibleComponents C (h_step_29566.mem_toFinset.mp hC).1) hsub
    have hC := h_step_29566.mem_toFinset.mp h_step_27299
    exact hC.2 (Set.mem_singleton_iff.mpr (Set.Subset.antisymm (hT.2 hC.1.1 h_step_45494) h_step_45494))
  obtain ⟨U, hxU, m, ch, S, h_step_50788, hKU⟩ := hloc x (h_step_50408 h_step_14262)
  obtain ⟨j, h_step_47315⟩ := h_step_50788
  have h_step_39023 : IsOpen ((U : Set ↥Y) ∩ (⋃₀ (irreducibleComponents ↥Y \ {T}))ᶜ) :=
    U.isOpen.inter h_step_263.isOpen_compl
  obtain ⟨V, h_step_24819, hxV, h_step_29619⟩ := exists_isAffineOpen_mem_and_subset
    (show x ∈ (⟨(U : Set ↥Y) ∩ (⋃₀ (irreducibleComponents ↥Y \ {T}))ᶜ, h_step_39023⟩ : Y.Opens) from
      ⟨hxU, h_step_30374⟩)
  have h_step_3844 : (V : Set ↥Y) ⊆ ((U : Set ↥Y) ∩ (⋃₀ (irreducibleComponents ↥Y \ {T}))ᶜ) := h_step_29619
  have hVU : V ≤ U := fun z hz => (h_step_3844 hz).1
  have h_step_34579 : ∀ z : ↥Y, z ∈ V → z ∉ (⋃₀ (irreducibleComponents ↥Y \ {T})) :=
    fun z hz => (h_step_3844 hz).2
  have hKV : schemeSheafComapDef_13 K V = (ch.aux_decl_105 hVU).finsetDef_119 S :=
    eq_of_sheaf_finset_lem_3 hVU ch K S hKU
  have : IsAffine V.toScheme := h_step_24819
  have h_step_3062 : IsAffineOpen (⊤ : V.toScheme.Opens) := isAffineOpen_top V.toScheme
  have h_step_31211 : AlgebraicGeometry.Etale ((⊤ : V.toScheme.Opens).ι ≫ (ch.aux_decl_105 hVU).map) := by
    have : AlgebraicGeometry.Etale (ch.aux_decl_105 hVU).map := (ch.aux_decl_105 hVU).fld_2378
    infer_instance
  have h_step_14838 : ∀ y : ↥V.toScheme, (V.ι).base y ∈ V := by
    intro y
    have h : ((V.ι).base y) ∈ (V : Set ↥Y) := by
      rw [← Scheme.Opens.range_ι V]
      exact ⟨y, rfl⟩
    exact h
  have hsupp : ∀ y : ↥V.toScheme,
      y ∈ ((ch.aux_decl_105 hVU).finsetDef_119 ({j} : Finset (Fin m))).support := by
    intro y
    have hyV : (V.ι).base y ∈ V := h_step_14838 y
    have hyT : (V.ι).base y ∈ T := h_step_51658 _ (h_step_34579 _ hyV)
    have hmem : (V.ι).base y ∈ (K.support : Set ↥Y) := h_step_50408 hyT
    have h2 : y ∈ ((K.comap V.ι).support : Set ↥V.toScheme) := by
      rw [comap_eq_of_scheme_sheaf_lem_187 V.ι K]
      exact hmem
    have h3 : y ∈ ((ch.aux_decl_105 hVU).finsetDef_119 S).support := by
      rw [← hKV, comap_eq_of_scheme_sheaf_lem_196]
      exact h2
    rw [← iff_of_sheaf_lem_11] at h3 ⊢
    exact le_trans h3 (le_of_sheaf_lem_17
      ((ch.aux_decl_105 hVU).le_of_scheme_finset_lem (Finset.singleton_subset_iff.mpr h_step_47315)) y)
  have y₀ : ↥V.toScheme := (⟨x, hxV⟩ : ↥V)
  exact of_scheme_sheaf_lem_229 (V.ι ≫ q) h_step_3062 (schemeDef_128 (ch.aux_decl_105 hVU) h_step_31211) j
    ((ch.aux_decl_105 hVU).finsetDef_119 ({j} : Finset (Fin m)))
    (eq_of_scheme_finset_lem_3 (ch.aux_decl_105 hVU) h_step_31211 ({j} : Finset (Fin m))) hsupp y₀

namespace AuxNs3876

variable {X X' : Scheme.{u}} {k : Type u} [Field k] {p : X' ⟶ Spec (CommRingCat.of k)}
  {τ : X ⟶ X'} {I : X.IdealSheafData} {c : ℕ}

abbrev schemeDef_227 (C : AuxNs3876 p τ I c) : Scheme.{u} :=
  C.fld_1085.sheafIInfDef.subscheme

abbrev schemeDef_244 (C : AuxNs3876 p τ I c) :
    C.schemeDef_227 ⟶ Spec (CommRingCat.of k) :=
  C.fld_1085.sheafIInfDef.subschemeι ≫ C.proj ≫ p

theorem aux_lem_18484 (C : AuxNs3876 p τ I c) :
    AlgebraicGeometry.Smooth C.schemeDef_244 :=
  ((iff_of_scheme_sheaf_lem_36 (C.proj ≫ p) C.fld_1085.sheafIInfDef).mp
    C.aux_lem_33384).2

theorem sheaf_list_lem_4 (C : AuxNs3876 p τ I c) :
    AuxNs918 C.schemeDef_244 ([] : List C.schemeDef_227.IdealSheafData) := by
  have : AlgebraicGeometry.Smooth C.schemeDef_244 := C.aux_lem_18484
  exact sheaf_list_of_scheme_lem C.schemeDef_244

theorem aux_lem_9091 (C : AuxNs3876 p τ I c) : IsAffine C.schemeDef_227 := by
  have : IsAffine C.fld_1085.aux_sym_134 := C.aux_lem_17819
  exact isAffine_of_isAffineHom C.fld_1085.sheafIInfDef.subschemeι

instance h_step_33006 (C : AuxNs3876 p τ I c) : IsAffine C.schemeDef_227 :=
  C.aux_lem_9091

theorem aux_lem_9718 (C : AuxNs3876 p τ I c) [IsClosedImmersion τ] :
    IsAffine C.schemeDef_67 := by
  have : IsAffine C.fld_1085.aux_sym_134 := C.aux_lem_17819
  have := C.aux_lem_15125
  exact isAffine_of_isAffineHom C.auxDef_634

instance h_step_39447 (C : AuxNs3876 p τ I c) [IsClosedImmersion τ] :
    IsAffine C.schemeDef_67 :=
  C.aux_lem_9718

theorem aux_lem_28190 (C : AuxNs3876 p τ I c)
    [TopologicalSpace.NoetherianSpace ↥C.fld_1085.aux_sym_134] :
    AuxNs2963 C.fld_1085.sheafIInfDef := by
  refine of_scheme_sheaf_lem_216 (C.proj ≫ p) C.fld_1085.sheafIInfDef
    TopologicalSpace.NoetherianSpace.finite_irreducibleComponents ?_
  intro y hy
  obtain ⟨i, hi⟩ := C.fld_1085.aux_mem_lem_2609 y
  rcases C.aux_sym_10294 i with htop | ⟨n, ch, j, hch⟩
  · exfalso
    have h1 : schemeSheafComapDef_13 C.fld_1085.sheafIInfDef (C.fld_1085.auxDef_8932 i) = ⊤ := by
      rw [AuxNs2495.AuxNs2538.comap_lem_31, htop]
      simp
    exact of_scheme_sheaf_lem_19 _ _ h1 y hi hy
  · refine ⟨C.fld_1085.auxDef_8932 i, hi, n, C.fld_1085.auxDef_4356 i ch, {j},
      ⟨j, Finset.mem_singleton_self j⟩, ?_⟩
    rw [AuxNs2495.AuxNs2538.comap_lem_31, hch,
      AuxNs2495.AuxNs2538.comap_eq_of_finset_lem_9]

theorem scheme_le_lem_8 (C : AuxNs3876 p τ I c) [IsClosedImmersion τ] :
    Scheme.Hom.ker C.auxDef_11190 ≤ C.sheafComapDef_8 := by
  rw [C.comap_eq_lem_40]
  exact le_of_scheme_sheaf_lem_59 C.auxDef_11190 (I.comap C.auxDef_10964)

theorem scheme_subset_lem (C : AuxNs3876 p τ I c)
    [IsClosedImmersion τ] :
    (C.sheafComapDef_8.support : Set ↥C.schemeDef_227) ⊆
      ((Scheme.Hom.ker C.auxDef_11190).support : Set ↥C.schemeDef_227) := by
  intro x hx
  have hx' : x ∈ C.sheafComapDef_8.support := hx
  rw [iff_of_sheaf_lem_13] at hx'
  show x ∈ (Scheme.Hom.ker C.auxDef_11190).support
  rw [iff_of_sheaf_lem_13]
  intro aux_sym_5181
  have h1 := le_of_sheaf_lem_7 (scheme_le_lem_8 C) x
  rw [aux_sym_5181, top_le_iff] at h1
  exact hx' h1

theorem scheme_of_finset_lem_4 (C : AuxNs3876 p τ I c) [IsClosedImmersion τ]
    [TopologicalSpace.NoetherianSpace ↥C.schemeDef_227]
    (hloc : ∀ x : ↥C.schemeDef_67, ∃ (W : C.schemeDef_227.Opens)
      (_ : C.auxDef_11190.base x ∈ W) (m : ℕ) (ch : AuxNs4495 C.schemeDef_244 W m)
      (S : Finset (Fin m)),
      S.Nonempty ∧ schemeSheafComapDef_13 (Scheme.Hom.ker C.auxDef_11190) W = ch.finsetDef_119 S) :
    AuxNs2963 (Scheme.Hom.ker C.auxDef_11190) := by
  refine of_scheme_sheaf_lem_216 C.schemeDef_244 (Scheme.Hom.ker C.auxDef_11190)
    TopologicalSpace.NoetherianSpace.finite_irreducibleComponents ?_
  intro y hy
  obtain ⟨x, hx⟩ : ∃ x : ↥C.schemeDef_67, C.auxDef_11190.base x = y := by
    have hr : ((Scheme.Hom.ker C.auxDef_11190).support : Set ↥C.schemeDef_227)
        = Set.range (⇑C.auxDef_11190) := by
      rw [Scheme.Hom.support_ker]
      exact (AlgebraicGeometry.IsClosedImmersion.isClosedEmbedding
        C.auxDef_11190).isClosed_range.closure_eq
    have hy' : y ∈ Set.range (⇑C.auxDef_11190) := by
      rw [← hr]; exact hy
    exact hy'
  obtain ⟨W, hW, m, ch, S, hS, hres⟩ := hloc x
  exact ⟨W, hx ▸ hW, m, ch, S, hS, hres⟩

theorem of_scheme_finset_lem_2 (C : AuxNs3876 p τ I c) [IsClosedImmersion τ]
    [TopologicalSpace.NoetherianSpace ↥C.schemeDef_227]
    (hloc : ∀ x : ↥C.schemeDef_67, ∃ (W : C.schemeDef_227.Opens)
      (_ : C.auxDef_11190.base x ∈ W) (m : ℕ) (ch : AuxNs4495 C.schemeDef_244 W m)
      (S : Finset (Fin m)),
      S.Nonempty ∧ schemeSheafComapDef_13 (Scheme.Hom.ker C.auxDef_11190) W = ch.finsetDef_119 S) :
    AuxNs2963 C.sheafComapDef_8 := by
  have aux_sym_5181 := C.scheme_of_finset_lem_4 hloc
  rw [iff_of_scheme_sheaf_lem] at aux_sym_5181 ⊢
  intro T hT h_step_50408
  exact aux_sym_5181 T hT (h_step_50408.trans (C.scheme_subset_lem))

theorem aux_lt_lem_355 (C : AuxNs3876 p τ I c)
    [AlgebraicGeometry.LocallyOfFiniteType p]
    [TopologicalSpace.NoetherianSpace ↥C.fld_1085.aux_sym_134]
    [Nonempty ↥C.schemeDef_227] :
    schemeDef_59 C.schemeDef_227 < schemeDef_59 C.fld_1085.aux_sym_134 := by
  have : AlgebraicGeometry.LocallyOfFiniteType (C.proj ≫ p) := C.aux_lem_32272
  have : AlgebraicGeometry.QuasiCompact (C.proj ≫ p) := C.aux_lem_33489
  have aux_sym_5181 : AuxNs2963 (Scheme.Hom.ker C.fld_1085.sheafIInfDef.subschemeι) := by
    rw [Scheme.IdealSheafData.ker_subschemeι]
    exact C.aux_lem_28190
  exact lt_of_scheme_lem_7 (C.proj ≫ p)
    C.fld_1085.sheafIInfDef.subschemeι aux_sym_5181

end AuxNs3876

end AuxNs6572

end
