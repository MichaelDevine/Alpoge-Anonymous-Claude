import Mathlib
import Reductions.Scheme.SchemeSheafList19
import Reductions.Scheme.SchemeSheafMvpolyEq10
import Reductions.Scheme.SchemeSheafDerivation
import Reductions.Scheme.SchemeMvpolyMatrixEq
import Reductions.Scheme.SchemeSheafIdeal27
import Reductions.Scheme.SchemeSheafIdealEq4
import Reductions.Scheme.SchemeMvpolyRingHom3
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace

namespace AuxNs6572

variable {X : Scheme.{u}} {k : Type u} [Field k] {p : X ⟶ Spec (CommRingCat.of k)} {m : ℕ}

theorem of_scheme_i_sup_lem_2 {W Y : Scheme.{u}} (f : W ⟶ Y) {ι : Sort*} (U : ι → W.Opens)
    (hU : iSup U = ⊤) (h : ∀ i, Smooth ((U i).ι ≫ f)) : Smooth f := by
  have aux_sym_5959 : HasRingHomProperty (@Smooth.{u})
      (fun {R S : Type u} [CommRing R] [CommRing S] (g : R →+* S) => g.Smooth) := inferInstance
  have hloc : IsZariskiLocalAtSource (@Smooth.{u}) :=
    @HasRingHomProperty.instIsZariskiLocalAtSource _ _ aux_sym_5959
  have h_step_11698 : (⨆ i : PLift ι, U i.down) = ⊤ := by
    rw [← hU]
    exact le_antisymm (iSup_le fun i => le_iSup U i.down)
      (iSup_le fun i => le_iSup (fun j : PLift ι => U j.down) (PLift.up i))
  exact (IsZariskiLocalAtSource.iff_of_iSup_eq_top (fun i : PLift ι => U i.down) h_step_11698).mpr
    fun i => h i.down

theorem eq_of_sheaf_finset_lem_3 {U V : X.Opens} (hVU : V ≤ U) (c : AuxNs4495 p U m)
    (Z : X.IdealSheafData) (S : Finset (Fin m)) (h : schemeSheafComapDef_13 Z U = c.finsetDef_119 S) :
    schemeSheafComapDef_13 Z V = (c.aux_decl_105 hVU).finsetDef_119 S := by
  have h' : Z.comap U.ι = (schemeSheafIdealDef k m S).comap c.map := by
    rw [← comap_eq_of_scheme_sheaf_lem_196, h, AuxNs4495.comap_eq_of_scheme_finset_lem_2]
  rw [comap_eq_of_scheme_sheaf_lem_196, AuxNs4495.comap_eq_of_scheme_finset_lem_2, AuxNs4495.aux_lem_442,
    Scheme.IdealSheafData.comap_comp, ← h', ← Scheme.IdealSheafData.comap_comp,
    Scheme.homOfLE_ι]

theorem eq_of_scheme_sheaf_lem_278 {Y : Scheme.{u}} (Z : Y.IdealSheafData) {U V : Y.Opens}
    (hVU : V ≤ U) (h : schemeSheafComapDef_13 Z U = ⊤) : schemeSheafComapDef_13 Z V = ⊤ := by
  rw [comap_eq_of_scheme_sheaf_lem_30 Z hVU, h, Scheme.IdealSheafData.comap_top]

theorem of_sheaf_finset_lem_4 (Z : X.IdealSheafData) {U : X.Opens}
    (hU : IsAffineOpen U) (c : AuxNs4495 p U m) (S : Finset (Fin m))
    (h : schemeSheafComapDef_13 Z U = c.finsetDef_119 S) :
    Smooth ((Z.subschemeι ⁻¹ᵁ U).ι ≫ (Z.subschemeι ≫ p)) := by
  have aux_sym_4595 : Smooth (schemeDef_107 k (m - S.card)) := aux_lem_22091 ..
  have het : Etale (c.sheafFinsetCardDef_2 hU Z S h).map :=
    (c.sheafFinsetCardDef_2 hU Z S h).fld_2378
  have h_step_40036 : Smooth (c.sheafFinsetCardDef_2 hU Z S h).map := inferInstance
  have hc : (c.sheafFinsetCardDef_2 hU Z S h).map ≫ schemeDef_107 k (m - S.card)
      = (Z.subschemeι ⁻¹ᵁ U).ι ≫ (Z.subschemeι ≫ p) :=
    (c.sheafFinsetCardDef_2 hU Z S h).fld_2632
  rw [← hc]
  infer_instance

theorem of_sheaf_finset_lem_6 (Z : X.IdealSheafData)
    (h : ∀ x : X, x ∈ Z.support →
      ∃ (U : X.Opens) (_ : x ∈ U) (n : ℕ) (c : AuxNs4495 p U n) (S : Finset (Fin n)),
        schemeSheafComapDef_13 Z U = c.finsetDef_119 S) :
    Smooth (Z.subschemeι ≫ p) := by
  classical
  have aux_sym_5959 : HasRingHomProperty (@Smooth.{u})
      (fun {R S : Type u} [CommRing R] [CommRing S] (g : R →+* S) => g.Smooth) := inferInstance
  have hloc : IsZariskiLocalAtSource (@Smooth.{u}) :=
    @HasRingHomProperty.instIsZariskiLocalAtSource _ _ aux_sym_5959
  have key : ∀ y : ↥Z.subscheme, ∃ W : (Z.subscheme).Opens,
      y ∈ W ∧ Smooth (W.ι ≫ (Z.subschemeι ≫ p)) := by
    intro y
    have hy : Z.subschemeι.base y ∈ Z.support := by
      have hmem : Z.subschemeι.base y ∈ Set.range Z.subschemeι.base := Set.mem_range_self y
      simpa using hmem
    obtain ⟨U, hxU, n, c, S, hS⟩ := h _ hy
    obtain ⟨V, hV, hxV, hVU⟩ :=
      TopologicalSpace.Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens hxU
    have hV' : IsAffineOpen V := hV
    refine ⟨Z.subschemeι ⁻¹ᵁ V, hxV, ?_⟩
    exact of_sheaf_finset_lem_4 Z hV' (c.aux_decl_105 hVU) S
      (eq_of_sheaf_finset_lem_3 hVU c Z S hS)
  choose W h_step_4077 h_step_37073 using key
  have hsup : (⨆ y, W y) = ⊤ := by
    rw [eq_top_iff]
    intro y _
    exact Opens.mem_iSup.mpr ⟨y, h_step_4077 y⟩
  exact (IsZariskiLocalAtSource.iff_of_iSup_eq_top W hsup).mpr h_step_37073

theorem of_sheaf_list_lem_17 (Z : X.IdealSheafData) (E : List X.IdealSheafData)
    (h : AuxNs3933 p Z E) : Smooth (Z.subschemeι ≫ p) := by
  unfold AuxNs3933 at h
  refine of_sheaf_finset_lem_6 Z ?_
  intro x hx
  obtain ⟨U, hxU, n, c, a, S, -, -, -, hS⟩ := h x hx
  exact ⟨U, hxU, n, c, S, hS⟩

private theorem alg_hom_mem_lem_2 {R A : Type u} [CommRing R]
    [CommRing A] [Algebra R A] [Module.Flat R A] {r : R} (hr : r ∈ nonZeroDivisors R) :
    algebraMap R A r ∈ nonZeroDivisors A := by
  have hreg : IsSMulRegular A r := Module.Flat.isSMulRegular_of_nonZeroDivisors hr
  have key : ∀ x : A, algebraMap R A r * x = 0 → x = 0 := by
    intro x hx
    have aux_sym_4595 : r • x = r • (0 : A) := by
      rw [smul_zero, Algebra.smul_def]
      exact hx
    exact hreg aux_sym_4595
  rw [mem_nonZeroDivisors_iff]
  exact ⟨key, fun x hx => key x (by rw [mul_comm]; exact hx)⟩

theorem aux_mem_lem_652 {U : X.Opens} (hU : IsAffineOpen U) (c : AuxNs4495 p U m)
    (j : Fin m) : c.aux_sym_271 j ∈ nonZeroDivisors ↑(X.presheaf.obj (op U)) := by
  let _ : Algebra (MvPolynomial (ULift.{u} (Fin m)) k) ↑(X.presheaf.obj (op U)) := c.algebra
  have : Algebra.Etale (MvPolynomial (ULift.{u} (Fin m)) k) ↑(X.presheaf.obj (op U)) :=
    c.mvpoly_lem_101 hU
  have : Module.Flat (MvPolynomial (ULift.{u} (Fin m)) k) ↑(X.presheaf.obj (op U)) :=
    inferInstance
  have halg : (algebraMap (MvPolynomial (ULift.{u} (Fin m)) k) ↑(X.presheaf.obj (op U)))
      = c.ringHomDef_81 := c.mvpoly_alg_hom_eq_lem_12
  have h_step_46345 : (MvPolynomial.X (ULift.up.{u} j) : MvPolynomial (ULift.{u} (Fin m)) k) ≠ 0 :=
    MvPolynomial.X_ne_zero _
  have h_step_54741 : (MvPolynomial.X (ULift.up.{u} j) : MvPolynomial (ULift.{u} (Fin m)) k)
      ∈ nonZeroDivisors (MvPolynomial (ULift.{u} (Fin m)) k) :=
    mem_nonZeroDivisors_of_ne_zero h_step_46345
  have key : (algebraMap (MvPolynomial (ULift.{u} (Fin m)) k) ↑(X.presheaf.obj (op U)))
      (MvPolynomial.X (ULift.up.{u} j)) ∈ nonZeroDivisors ↑(X.presheaf.obj (op U)) :=
    alg_hom_mem_lem_2 h_step_54741
  rw [halg] at key
  rwa [c.mvpoly_eq_lem_43 j] at key

private theorem mvpoly_ideal_mem_lem_18 {σ : Type u} {k : Type u} [Field k]
    {j s : σ} (hjs : j ≠ s) (r : MvPolynomial σ k)
    (hr : MvPolynomial.X s * r ∈ Ideal.span {(MvPolynomial.X j : MvPolynomial σ k)}) :
    r ∈ Ideal.span {(MvPolynomial.X j : MvPolynomial σ k)} := by
  classical
  obtain ⟨ψ, h_step_12616, h_step_4960, h_step_22602⟩ : ∃ ψ : MvPolynomial σ k →+* MvPolynomial σ k,
      (∀ a : k, ψ (MvPolynomial.C a) = MvPolynomial.C a) ∧
        ψ (MvPolynomial.X j) = 0 ∧
        ∀ i : σ, i ≠ j → ψ (MvPolynomial.X i) = MvPolynomial.X i := by
    refine ⟨MvPolynomial.eval₂Hom (MvPolynomial.C : k →+* MvPolynomial σ k)
        (fun i : σ => if i = j then (0 : MvPolynomial σ k) else MvPolynomial.X i), ?_, ?_, ?_⟩
    · intro a
      simp
    · simp
    · intro i hi
      simp [hi]
  have h_step_6176 : (MvPolynomial.X j : MvPolynomial σ k)
      ∈ Ideal.span {(MvPolynomial.X j : MvPolynomial σ k)} := Ideal.mem_span_singleton_self _
  have key : (Ideal.Quotient.mk (Ideal.span {(MvPolynomial.X j : MvPolynomial σ k)})).comp ψ
      = Ideal.Quotient.mk (Ideal.span {(MvPolynomial.X j : MvPolynomial σ k)}) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      rw [RingHom.comp_apply, h_step_12616]
    · intro i
      rw [RingHom.comp_apply]
      by_cases h : i = j
      · subst h
        rw [h_step_4960, map_zero]
        exact (Ideal.Quotient.eq_zero_iff_mem.mpr h_step_6176).symm
      · rw [h_step_22602 i h]
  obtain ⟨t, ht⟩ := Ideal.mem_span_singleton.mp hr
  have h0 : ψ (MvPolynomial.X s * r) = 0 := by
    rw [ht, map_mul, h_step_4960, zero_mul]
  rw [map_mul, h_step_22602 s (Ne.symm hjs)] at h0
  have hXs : (MvPolynomial.X s : MvPolynomial σ k) ≠ 0 := MvPolynomial.X_ne_zero _
  have h_step_10311 : ψ r = 0 := by
    rcases mul_eq_zero.mp h0 with h | h
    · exact absurd h hXs
    · exact h
  have h3 := DFunLike.congr_fun key r
  rw [RingHom.comp_apply, h_step_10311, map_zero] at h3
  exact Ideal.Quotient.eq_zero_iff_mem.mp h3.symm

private theorem eq_of_mvpoly_ideal_lem_13 {σ : Type u} {k : Type u} [Field k]
    {j s : σ} (hjs : j ≠ s)
    (a b : MvPolynomial σ k ⧸ Ideal.span {(MvPolynomial.X j : MvPolynomial σ k)})
    (h : (Ideal.Quotient.mk (Ideal.span {(MvPolynomial.X j : MvPolynomial σ k)}))
            (MvPolynomial.X s) * a
        = (Ideal.Quotient.mk (Ideal.span {(MvPolynomial.X j : MvPolynomial σ k)}))
            (MvPolynomial.X s) * b) : a = b := by
  obtain ⟨a', rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨b', rfl⟩ := Ideal.Quotient.mk_surjective b
  rw [← map_mul, ← map_mul, Ideal.Quotient.eq, ← mul_sub] at h
  exact Ideal.Quotient.eq.mpr (mvpoly_ideal_mem_lem_18 hjs (a' - b') h)

private theorem ideal_mem_of_ring_hom_lem_3 {P A : Type u} [CommRing P] [CommRing A]
    {f : P →+* A} (hf : f.Etale) (I : Ideal P) (w : P)
    (hw : ∀ a b : P ⧸ I,
      (Ideal.Quotient.mk I) w * a = (Ideal.Quotient.mk I) w * b → a = b)
    (x : A) (hx : f w * x ∈ Ideal.map f I) : x ∈ Ideal.map f I := by
  have hg : (Ideal.quotientMap (Ideal.map f I) f Ideal.le_comap_map).Etale :=
    ideal_of_ring_hom_lem hf I
  let _ : Algebra (P ⧸ I) (A ⧸ Ideal.map f I) :=
    (Ideal.quotientMap (Ideal.map f I) f Ideal.le_comap_map).toAlgebra
  have : Algebra.Etale (P ⧸ I) (A ⧸ Ideal.map f I) := hg
  have : Module.Flat (P ⧸ I) (A ⧸ Ideal.map f I) := inferInstance
  have hreg : IsSMulRegular (P ⧸ I) ((Ideal.Quotient.mk I) w) := by
    intro a b h
    exact hw a b (by simpa only [smul_eq_mul] using h)
  have h_step_26142 : IsSMulRegular (A ⧸ Ideal.map f I) ((Ideal.Quotient.mk I) w) := hreg.of_flat
  have hy : (Ideal.Quotient.mk I) w • (Ideal.Quotient.mk (Ideal.map f I)) x
      = (Ideal.Quotient.mk I) w • (0 : A ⧸ Ideal.map f I) := by
    rw [smul_zero]
    show (Ideal.quotientMap (Ideal.map f I) f Ideal.le_comap_map) ((Ideal.Quotient.mk I) w) *
        (Ideal.Quotient.mk (Ideal.map f I)) x = 0
    rw [Ideal.quotientMap_mk, ← map_mul]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hx
  exact Ideal.Quotient.eq_zero_iff_mem.mp (h_step_26142 hy)

theorem ideal_mem_lem_29 {U : X.Opens} (hU : IsAffineOpen U) (c : AuxNs4495 p U m)
    {j s : Fin m} (hjs : j ≠ s) (x : ↑(X.presheaf.obj (op U)))
    (hx : c.aux_sym_271 s * x ∈ Ideal.span {c.aux_sym_271 j}) : x ∈ Ideal.span {c.aux_sym_271 j} := by
  classical
  have h_step_48530 : Ideal.map c.ringHomDef_81
      (Ideal.span {(MvPolynomial.X (ULift.up j) : MvPolynomial (ULift.{u} (Fin m)) k)})
      = Ideal.span {c.aux_sym_271 j} := by
    rw [Ideal.map_span, Set.image_singleton, c.mvpoly_eq_lem_43]
  have h_step_47659 : (ULift.up j : ULift.{u} (Fin m)) ≠ ULift.up s := by
    intro h
    exact hjs (congrArg ULift.down h)
  have hu : ∀ a b : MvPolynomial (ULift.{u} (Fin m)) k ⧸
        Ideal.span {(MvPolynomial.X (ULift.up j) : MvPolynomial (ULift.{u} (Fin m)) k)},
      (Ideal.Quotient.mk
          (Ideal.span {(MvPolynomial.X (ULift.up j) : MvPolynomial (ULift.{u} (Fin m)) k)}))
          (MvPolynomial.X (ULift.up s)) * a
        = (Ideal.Quotient.mk
          (Ideal.span {(MvPolynomial.X (ULift.up j) : MvPolynomial (ULift.{u} (Fin m)) k)}))
          (MvPolynomial.X (ULift.up s)) * b → a = b :=
    fun a b h => eq_of_mvpoly_ideal_lem_13 h_step_47659 a b h
  have hx' : c.ringHomDef_81 (MvPolynomial.X (ULift.up s)) * x
      ∈ Ideal.map c.ringHomDef_81
          (Ideal.span {(MvPolynomial.X (ULift.up j) : MvPolynomial (ULift.{u} (Fin m)) k)}) := by
    rw [h_step_48530, c.mvpoly_eq_lem_43]
    exact hx
  have hfin := ideal_mem_of_ring_hom_lem_3 (c.aux_lem_1957 hU)
      (Ideal.span {(MvPolynomial.X (ULift.up j) : MvPolynomial (ULift.{u} (Fin m)) k)})
      (MvPolynomial.X (ULift.up s)) hu x hx'
  rw [h_step_48530] at hfin
  exact hfin

private theorem mvpoly_lem_197 {σ : Type u} {k : Type u} [Field k]
    {j s : σ} (hjs : j ≠ s) :
    ∀ (n : ℕ) (r : MvPolynomial σ k),
      (MvPolynomial.X j : MvPolynomial σ k) ^ n ∣ MvPolynomial.X s * r →
        (MvPolynomial.X j : MvPolynomial σ k) ^ n ∣ r := by
  intro n
  induction n with
  | zero =>
    intro r _
    rw [pow_zero]
    exact one_dvd r
  | succ n ih =>
    intro r hr
    have h_step_46345 : (MvPolynomial.X j : MvPolynomial σ k) ≠ 0 := MvPolynomial.X_ne_zero _
    have h1 : (MvPolynomial.X j : MvPolynomial σ k) ∣ MvPolynomial.X s * r :=
      dvd_trans (dvd_pow_self _ (Nat.succ_ne_zero n)) hr
    have h2 : (MvPolynomial.X j : MvPolynomial σ k) ∣ r :=
      Ideal.mem_span_singleton.mp
        (mvpoly_ideal_mem_lem_18 hjs r (Ideal.mem_span_singleton.mpr h1))
    obtain ⟨r', rfl⟩ := h2
    have h3 : (MvPolynomial.X j : MvPolynomial σ k) * MvPolynomial.X j ^ n ∣
        MvPolynomial.X j * (MvPolynomial.X s * r') := by
      have e1 : (MvPolynomial.X j : MvPolynomial σ k) * (MvPolynomial.X s * r')
          = MvPolynomial.X s * (MvPolynomial.X j * r') := by ring
      have e2 : (MvPolynomial.X j : MvPolynomial σ k) * MvPolynomial.X j ^ n
          = MvPolynomial.X j ^ (n + 1) := by ring
      rw [e1, e2]
      exact hr
    have h4 : (MvPolynomial.X j : MvPolynomial σ k) ^ n ∣ MvPolynomial.X s * r' :=
      (mul_dvd_mul_iff_left h_step_46345).mp h3
    have h5 := ih r' h4
    have aux_sym_7858 : (MvPolynomial.X j : MvPolynomial σ k) ^ (n + 1)
        = MvPolynomial.X j * MvPolynomial.X j ^ n := by ring
    rw [aux_sym_7858]
    exact mul_dvd_mul_left _ h5

private theorem eq_of_mvpoly_ideal_lem_7 {σ : Type u} {k : Type u} [Field k]
    {j s : σ} (hjs : j ≠ s) (n : ℕ)
    (a b : MvPolynomial σ k ⧸ Ideal.span {(MvPolynomial.X j : MvPolynomial σ k) ^ n})
    (h : (Ideal.Quotient.mk (Ideal.span {(MvPolynomial.X j : MvPolynomial σ k) ^ n}))
            (MvPolynomial.X s) * a
        = (Ideal.Quotient.mk (Ideal.span {(MvPolynomial.X j : MvPolynomial σ k) ^ n}))
            (MvPolynomial.X s) * b) : a = b := by
  obtain ⟨a', rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨b', rfl⟩ := Ideal.Quotient.mk_surjective b
  rw [← map_mul, ← map_mul, Ideal.Quotient.eq, ← mul_sub] at h
  exact Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr
    (mvpoly_lem_197 hjs n (a' - b') (Ideal.mem_span_singleton.mp h)))

theorem ideal_mem_lem_6 {U : X.Opens} (hU : IsAffineOpen U) (c : AuxNs4495 p U m)
    {j s : Fin m} (hjs : j ≠ s) (n : ℕ) (x : ↑(X.presheaf.obj (op U)))
    (hx : c.aux_sym_271 s * x ∈ Ideal.span {c.aux_sym_271 j ^ n}) :
    x ∈ Ideal.span {c.aux_sym_271 j ^ n} := by
  classical
  have h_step_48530 : Ideal.map c.ringHomDef_81
      (Ideal.span {(MvPolynomial.X (ULift.up j) : MvPolynomial (ULift.{u} (Fin m)) k) ^ n})
      = Ideal.span {c.aux_sym_271 j ^ n} := by
    rw [Ideal.map_span, Set.image_singleton, map_pow, c.mvpoly_eq_lem_43]
  have h_step_47659 : (ULift.up j : ULift.{u} (Fin m)) ≠ ULift.up s := by
    intro h
    exact hjs (congrArg ULift.down h)
  have hu : ∀ a b : MvPolynomial (ULift.{u} (Fin m)) k ⧸
        Ideal.span {(MvPolynomial.X (ULift.up j) : MvPolynomial (ULift.{u} (Fin m)) k) ^ n},
      (Ideal.Quotient.mk
          (Ideal.span {(MvPolynomial.X (ULift.up j) : MvPolynomial (ULift.{u} (Fin m)) k) ^ n}))
          (MvPolynomial.X (ULift.up s)) * a
        = (Ideal.Quotient.mk
          (Ideal.span {(MvPolynomial.X (ULift.up j) : MvPolynomial (ULift.{u} (Fin m)) k) ^ n}))
          (MvPolynomial.X (ULift.up s)) * b → a = b :=
    fun a b h => eq_of_mvpoly_ideal_lem_7 h_step_47659 n a b h
  have hx' : c.ringHomDef_81 (MvPolynomial.X (ULift.up s)) * x
      ∈ Ideal.map c.ringHomDef_81
          (Ideal.span
            {(MvPolynomial.X (ULift.up j) : MvPolynomial (ULift.{u} (Fin m)) k) ^ n}) := by
    rw [h_step_48530, c.mvpoly_eq_lem_43]
    exact hx
  have hfin := ideal_mem_of_ring_hom_lem_3 (c.aux_lem_1957 hU)
      (Ideal.span {(MvPolynomial.X (ULift.up j) : MvPolynomial (ULift.{u} (Fin m)) k) ^ n})
      (MvPolynomial.X (ULift.up s)) hu x hx'
  rw [h_step_48530] at hfin
  exact hfin

theorem ideal_lem_22 {U : X.Opens} (hU : IsAffineOpen U) (c : AuxNs4495 p U m)
    {j s : Fin m} (hjs : j ≠ s) (aux_sym_8036 : Ideal.span {c.aux_sym_271 j} ≠ ⊤) :
    c.aux_sym_271 s ∉ Ideal.span {c.aux_sym_271 j} := by
  intro hmem
  have hmul : c.aux_sym_271 s * 1 ∈ Ideal.span {c.aux_sym_271 j} := by
    rw [mul_one]
    exact hmem
  have h1 : (1 : ↑(X.presheaf.obj (op U))) ∈ Ideal.span {c.aux_sym_271 j} :=
    ideal_mem_lem_29 hU c hjs 1 hmul
  exact aux_sym_8036 ((Ideal.eq_top_iff_one _).mpr h1)

theorem of_ideal_local_ring_lem {U : X.Opens} (hU : IsAffineOpen U)
    (c : AuxNs4495 p U m) {t s : Fin m} (aux_sym_1270 : t ≠ s) (y : X) (hy : y ∈ U)
    (h : Ideal.span {(X.presheaf.germ U y hy).hom (c.aux_sym_271 t)}
        = IsLocalRing.maximalIdeal (X.presheaf.stalk y)) :
    IsUnit ((X.presheaf.germ U y hy).hom (c.aux_sym_271 s)) := by
  obtain ⟨z, rfl⟩ : ∃ z : ↥U, (z : X) = y := ⟨⟨y, hy⟩, rfl⟩
  by_contra h_step_13830
  have hlocal := hU.isLocalization_stalk z
  have halg : (algebraMap ↑(X.presheaf.obj (op U)) ↑(X.presheaf.stalk (z : X)))
      = (X.presheaf.germ U (z : X) hy).hom := rfl
  have hmem : (X.presheaf.germ U (z : X) hy).hom (c.aux_sym_271 s)
      ∈ Ideal.span {(X.presheaf.germ U (z : X) hy).hom (c.aux_sym_271 t)} := by
    rw [h, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    exact h_step_13830
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp hmem
  obtain ⟨⟨b, u⟩, hbu⟩ := IsLocalization.surj
      (M := (hU.primeIdealOf z).asIdeal.primeCompl) a
  have key : (X.presheaf.germ U (z : X) hy).hom
        (c.aux_sym_271 s * (u : ↑(X.presheaf.obj (op U))))
      = (X.presheaf.germ U (z : X) hy).hom (b * c.aux_sym_271 t) := by
    rw [map_mul, map_mul, ← ha, ← halg, ← hbu]
    ring
  have h_step_14979 : (algebraMap ↑(X.presheaf.obj (op U)) ↑(X.presheaf.stalk (z : X)))
        (c.aux_sym_271 s * (u : ↑(X.presheaf.obj (op U))))
      = (algebraMap ↑(X.presheaf.obj (op U)) ↑(X.presheaf.stalk (z : X))) (b * c.aux_sym_271 t) := by
    rw [halg]
    exact key
  obtain ⟨v, aux_sym_6589⟩ := IsLocalization.exists_of_eq
      (M := (hU.primeIdealOf z).asIdeal.primeCompl) h_step_14979
  have h_step_8116 : c.aux_sym_271 s * ((v : ↑(X.presheaf.obj (op U))) * (u : ↑(X.presheaf.obj (op U))))
      ∈ Ideal.span {c.aux_sym_271 t} := by
    have heq : c.aux_sym_271 s * ((v : ↑(X.presheaf.obj (op U))) * (u : ↑(X.presheaf.obj (op U))))
        = ((v : ↑(X.presheaf.obj (op U))) * b) * c.aux_sym_271 t := by
      calc c.aux_sym_271 s * ((v : ↑(X.presheaf.obj (op U))) * (u : ↑(X.presheaf.obj (op U))))
          = (v : ↑(X.presheaf.obj (op U))) * (c.aux_sym_271 s * (u : ↑(X.presheaf.obj (op U)))) := by
            ring
        _ = (v : ↑(X.presheaf.obj (op U))) * (b * c.aux_sym_271 t) := aux_sym_6589
        _ = ((v : ↑(X.presheaf.obj (op U))) * b) * c.aux_sym_271 t := by ring
    rw [heq]
    exact Ideal.mem_span_singleton'.mpr ⟨_, rfl⟩
  have hfin := ideal_mem_lem_29 hU c aux_sym_1270
      ((v : ↑(X.presheaf.obj (op U))) * (u : ↑(X.presheaf.obj (op U)))) h_step_8116
  obtain ⟨w, hw⟩ := Ideal.mem_span_singleton'.mp hfin
  have hunit : IsUnit ((X.presheaf.germ U (z : X) hy).hom
      ((v : ↑(X.presheaf.obj (op U))) * (u : ↑(X.presheaf.obj (op U))))) := by
    rw [map_mul]
    refine IsUnit.mul ?_ ?_
    · rw [← halg]
      exact IsLocalization.map_units _ v
    · rw [← halg]
      exact IsLocalization.map_units _ u
  have h_step_28994 : (X.presheaf.germ U (z : X) hy).hom
      ((v : ↑(X.presheaf.obj (op U))) * (u : ↑(X.presheaf.obj (op U))))
      ∈ IsLocalRing.maximalIdeal ↑(X.presheaf.stalk (z : X)) := by
    rw [← h, ← hw, map_mul]
    exact Ideal.mem_span_singleton'.mpr ⟨_, rfl⟩
  exact (IsLocalRing.maximalIdeal.isMaximal ↑(X.presheaf.stalk (z : X))).ne_top
    (Ideal.eq_top_of_isUnit_mem _ h_step_28994 hunit)

theorem ideal_mem_lem_7 {U : X.Opens} (hU : IsAffineOpen U)
    (c : AuxNs4495 p U m) {j s : Fin m} (hjs : j ≠ s) :
    (Ideal.Quotient.mk (Ideal.span {c.aux_sym_271 j})) (c.aux_sym_271 s) ∈
      nonZeroDivisors (↑(X.presheaf.obj (op U)) ⧸ Ideal.span {c.aux_sym_271 j}) := by
  have key : ∀ x : (↑(X.presheaf.obj (op U)) ⧸ Ideal.span {c.aux_sym_271 j}),
      (Ideal.Quotient.mk (Ideal.span {c.aux_sym_271 j})) (c.aux_sym_271 s) * x = 0 → x = 0 := by
    intro x hx
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    have hx' : c.aux_sym_271 s * y ∈ Ideal.span {c.aux_sym_271 j} := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul]
      exact hx
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (ideal_mem_lem_29 hU c hjs y hx')
  rw [mem_nonZeroDivisors_iff]
  exact ⟨key, fun x hx => key x (by rw [mul_comm]; exact hx)⟩

private theorem eq_of_scheme_lem_454 {Y : Scheme.{u}} (V : Y.Opens)
    (hle : (⊤ : V.toScheme.Opens) ≤ V.ι ⁻¹ᵁ V) :
    V.ι.appLE V ⊤ hle = V.topIso.inv := by
  simp
  rfl

private theorem bijective_of_scheme_lem_2 {Y : Scheme.{u}} (V : Y.Opens)
    (hle : (⊤ : V.toScheme.Opens) ≤ V.ι ⁻¹ᵁ V) :
    Function.Bijective (CommRingCat.Hom.hom (V.ι.appLE V ⊤ hle)) := by
  rw [eq_of_scheme_lem_454 V hle]
  exact V.topIso.commRingCatIsoToRingEquiv.symm.bijective

private theorem eq_of_scheme_sheaf_lem_330 {Y : Scheme.{u}} (D : Y.IdealSheafData)
    {V : Y.Opens} (hV : IsAffineOpen V) (htop : schemeSheafComapDef_13 D V = ⊤) :
    D.ideal ⟨V, hV⟩ = ⊤ := by
  have : IsAffine V.toScheme := hV
  have hle : (⊤ : V.toScheme.Opens) ≤ V.ι ⁻¹ᵁ V := V.ι_preimage_self.ge
  have key := Scheme.IdealSheafData.comap_eq_of_sheaf_lem_13 D V.ι ⟨V, hV⟩
      ⟨⊤, isAffineOpen_top V.toScheme⟩ hle
  rw [← comap_eq_of_scheme_sheaf_lem_196, htop] at key
  have h0 : ((⊤ : V.toScheme.IdealSheafData).ideal ⟨⊤, isAffineOpen_top V.toScheme⟩) = ⊤ := by
    simp
  rw [h0] at key
  have aux_sym_4295 : Ideal.map (CommRingCat.Hom.hom (V.ι.appLE V ⊤ hle)) (D.ideal ⟨V, hV⟩) = ⊤ :=
    key.symm
  have hcomap : Ideal.comap (CommRingCat.Hom.hom (V.ι.appLE V ⊤ hle))
      (Ideal.map (CommRingCat.Hom.hom (V.ι.appLE V ⊤ hle)) (D.ideal ⟨V, hV⟩))
      = D.ideal ⟨V, hV⟩ := by
    apply Ideal.comap_map_of_bijective
    exact bijective_of_scheme_lem_2 V hle
  rw [← hcomap, aux_sym_4295, Ideal.comap_top]

theorem of_sheaf_lem_14 (D : X.IdealSheafData)
    (h : ∀ x : X, ∃ (U : X.Opens) (_ : x ∈ U) (n : ℕ) (c : AuxNs4495 p U n),
      schemeSheafComapDef_13 D U = ⊤ ∨ ∃ j : Fin n, schemeSheafComapDef_13 D U = c.finsetDef_119 {j}) :
    AuxNs5008 D := by
  intro x
  obtain ⟨U, hxU, n, c, hc⟩ := h x
  obtain ⟨V, hV, hxV, hVU⟩ := AlgebraicGeometry.exists_isAffineOpen_mem_and_subset hxU
  obtain ⟨f, hf, h_step_5007⟩ :
      ∃ f : ↑(X.presheaf.obj (op V)), f ∈ nonZeroDivisors ↑(X.presheaf.obj (op V)) ∧
        D.ideal ⟨V, hV⟩ = Ideal.span {f} := by
    rcases hc with htop | ⟨j, hj⟩
    · refine ⟨1, one_mem _, ?_⟩
      rw [eq_of_scheme_sheaf_lem_330 D hV (eq_of_scheme_sheaf_lem_278 D hVU htop),
        Ideal.span_singleton_one]
    · refine ⟨(c.aux_decl_105 hVU).aux_sym_271 j, aux_mem_lem_652 hV (c.aux_decl_105 hVU) j, ?_⟩
      rw [(c.aux_decl_105 hVU).ideal_eq_of_sheaf_finset_lem hV D {j}
        (eq_of_sheaf_finset_lem_3 hVU c D {j} hj), Finset.coe_singleton,
        Set.image_singleton]
  exact ⟨⟨V, hV⟩, f, hxV, hf, h_step_5007⟩

private theorem of_scheme_sheaf_lem_238 {Y : Scheme.{u}}
    (I : Y.IdealSheafData) {U : Y.Opens} (h : schemeSheafComapDef_13 I U = ⊤) {x : Y} (hxU : x ∈ U) :
    x ∉ I.support := by
  intro hx
  have h1 : (⟨x, hxU⟩ : ↥U) ∈ (I.comap U.ι).support := by
    rw [AlgebraicGeometry.Scheme.IdealSheafData.support_comap]
    exact hx
  rw [← comap_eq_of_scheme_sheaf_lem_196, h, AlgebraicGeometry.Scheme.IdealSheafData.support_top] at h1
  have h2 : (⟨x, hxU⟩ : ↥U) ∈ ((⊥ : TopologicalSpace.Closeds ↥U) : Set ↥U) := h1
  simp at h2

theorem of_sheaf_lem_19 (D : X.IdealSheafData)
    (h : ∀ x : X, ∃ (U : X.Opens) (_ : x ∈ U) (n : ℕ) (c : AuxNs4495 p U n),
      schemeSheafComapDef_13 D U = ⊤ ∨ ∃ j : Fin n, schemeSheafComapDef_13 D U = c.finsetDef_119 {j}) :
    schemeSheafDef_14 p D := by
  rw [iff_of_scheme_sheaf_lem_36]
  refine ⟨of_sheaf_lem_14 D h, of_sheaf_finset_lem_6 D ?_⟩
  intro x hx
  obtain ⟨U, hxU, n, c, hc⟩ := h x
  rcases hc with hc | ⟨j, hj⟩
  · exact absurd hx (of_scheme_sheaf_lem_238 D hc hxU)
  · exact ⟨U, hxU, n, c, {j}, hj⟩

end AuxNs6572
