import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs810
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart76
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesIdealPart6
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeEq76
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart3
import Reductions.SchemesCurves.IdealSheafDataSchemesCurvesEq
import Reductions.SchemesCurves.SchemesCurvesNs936MvpolyPoly92
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace

namespace SchemesCurvesNs936

variable {X : Scheme.{u}} {k : Type u} [Field k] {p : X ⟶ Spec (CommRingCat.of k)} {m : ℕ}

theorem schemes_curves_prop_of_scheme_lem_748 {W Y : Scheme.{u}} (f : W ⟶ Y) {ι : Sort*} (U : ι → W.Opens)
    (hU : iSup U = ⊤) (h : ∀ i, Smooth ((U i).ι ≫ f)) : Smooth f := by
  have core_arithmetic_le_lem_3670 : HasRingHomProperty (@Smooth.{u})
      (fun {R S : Type u} [CommRing R] [CommRing S] (g : R →+* S) => g.Smooth) := inferInstance
  have hloc : IsZariskiLocalAtSource (@Smooth.{u}) :=
    @HasRingHomProperty.instIsZariskiLocalAtSource _ _ core_arithmetic_le_lem_3670
  have h_step_hyp_13262 : (⨆ i : PLift ι, U i.down) = ⊤ := by
    rw [← hU]
    exact le_antisymm (iSup_le fun i => le_iSup U i.down)
      (iSup_le fun i => le_iSup (fun j : PLift ι => U j.down) (PLift.up i))
  exact (IsZariskiLocalAtSource.iff_of_iSup_eq_top (fun i : PLift ι => U i.down) h_step_hyp_13262).mpr
    fun i => h i.down

theorem schemes_curves_eq_of_ideal_lem_314 {U V : X.Opens} (hVU : V ≤ U) (c : SchemesCurvesNs632 p U m)
    (Z : X.IdealSheafData) (S : Finset (Fin m)) (h : idealSchemeIdealDef_4 Z U = c.mvpolyPolyIdealDef_54 S) :
    idealSchemeIdealDef_4 Z V = (c.core_arithmetic_prop_of_inj_lem hVU).mvpolyPolyIdealDef_54 S := by
  have h' : Z.comap U.ι = (idealDef_246 k m S).comap c.map := by
    rw [← schemes_curves_eq_of_ideal_scheme_lem_962, h, SchemesCurvesNs632.schemes_curves_eq_of_scheme_lem_210]
  rw [schemes_curves_eq_of_ideal_scheme_lem_962, SchemesCurvesNs632.schemes_curves_eq_of_scheme_lem_210, SchemesCurvesNs632.matrix_linear_eq_of_submodule_matrix_lem,
    Scheme.IdealSheafData.comap_comp, ← h', ← Scheme.IdealSheafData.comap_comp,
    Scheme.homOfLE_ι]

theorem schemes_curves_eq_of_ideal_scheme_lem_806 {Y : Scheme.{u}} (Z : Y.IdealSheafData) {U V : Y.Opens}
    (hVU : V ≤ U) (h : idealSchemeIdealDef_4 Z U = ⊤) : idealSchemeIdealDef_4 Z V = ⊤ := by
  rw [schemes_curves_eq_of_ideal_scheme_lem_158 Z hVU, h, Scheme.IdealSheafData.comap_top]

theorem schemes_curves_prop_of_ideal_lem_214 (Z : X.IdealSheafData) {U : X.Opens}
    (hU : IsAffineOpen U) (c : SchemesCurvesNs632 p U m) (S : Finset (Fin m))
    (h : idealSchemeIdealDef_4 Z U = c.mvpolyPolyIdealDef_54 S) :
    Smooth ((Z.subschemeι ⁻¹ᵁ U).ι ≫ (Z.subschemeι ≫ p)) := by
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 : Smooth (schemesCurvesDef_378 k (m - S.card)) := mvpoly_poly_eq_lem_1770 ..
  have het : Etale (c.cardIdealDef hU Z S h).map :=
    (c.cardIdealDef hU Z S h).val_fld_5402
  have h_step_hyp_45354 : Smooth (c.cardIdealDef hU Z S h).map := inferInstance
  have hc : (c.cardIdealDef hU Z S h).map ≫ schemesCurvesDef_378 k (m - S.card)
      = (Z.subschemeι ⁻¹ᵁ U).ι ≫ (Z.subschemeι ≫ p) :=
    (c.cardIdealDef hU Z S h).val_fld_5964
  rw [← hc]
  infer_instance

theorem schemes_curves_prop_of_ideal_supp_lem_90 (Z : X.IdealSheafData)
    (h : ∀ x : X, x ∈ Z.support →
      ∃ (U : X.Opens) (_ : x ∈ U) (n : ℕ) (c : SchemesCurvesNs632 p U n) (S : Finset (Fin n)),
        idealSchemeIdealDef_4 Z U = c.mvpolyPolyIdealDef_54 S) :
    Smooth (Z.subschemeι ≫ p) := by
  classical
  have core_arithmetic_le_lem_3670 : HasRingHomProperty (@Smooth.{u})
      (fun {R S : Type u} [CommRing R] [CommRing S] (g : R →+* S) => g.Smooth) := inferInstance
  have hloc : IsZariskiLocalAtSource (@Smooth.{u}) :=
    @HasRingHomProperty.instIsZariskiLocalAtSource _ _ core_arithmetic_le_lem_3670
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
    exact schemes_curves_prop_of_ideal_lem_214 Z hV' (c.core_arithmetic_prop_of_inj_lem hVU) S
      (schemes_curves_eq_of_ideal_lem_314 hVU c Z S hS)
  choose W h_step_hyp_4652 h_step_hyp_42030 using key
  have hsup : (⨆ y, W y) = ⊤ := by
    rw [eq_top_iff]
    intro y _
    exact Opens.mem_iSup.mpr ⟨y, h_step_hyp_4652 y⟩
  exact (IsZariskiLocalAtSource.iff_of_iSup_eq_top W hsup).mpr h_step_hyp_42030

theorem schemes_curves_prop_of_ideal_lem_78 (Z : X.IdealSheafData) (E : List X.IdealSheafData)
    (h : SchemesCurvesBaseNs2 p Z E) : Smooth (Z.subschemeι ≫ p) := by
  unfold SchemesCurvesBaseNs2 at h
  refine schemes_curves_prop_of_ideal_supp_lem_90 Z ?_
  intro x hx
  obtain ⟨U, hxU, n, c, a, S, -, -, -, hS⟩ := h x hx
  exact ⟨U, hxU, n, c, S, hS⟩

private theorem schemes_curves_mem_lem_26 {R A : Type u} [CommRing R]
    [CommRing A] [Algebra R A] [Module.Flat R A] {r : R} (hr : r ∈ nonZeroDivisors R) :
    algebraMap R A r ∈ nonZeroDivisors A := by
  have hreg : IsSMulRegular A r := Module.Flat.isSMulRegular_of_nonZeroDivisors hr
  have key : ∀ x : A, algebraMap R A r * x = 0 → x = 0 := by
    intro x hx
    have polynomial_rings_eq_of_mvpoly_poly_lem_560 : r • x = r • (0 : A) := by
      rw [smul_zero, Algebra.smul_def]
      exact hx
    exact hreg polynomial_rings_eq_of_mvpoly_poly_lem_560
  rw [mem_nonZeroDivisors_iff]
  exact ⟨key, fun x hx => key x (by rw [mul_comm]; exact hx)⟩

theorem schemes_curves_mem_of_scheme_lem_6 {U : X.Opens} (hU : IsAffineOpen U) (c : SchemesCurvesNs632 p U m)
    (j : Fin m) : c.artinGaloisDef_50 j ∈ nonZeroDivisors ↑(X.presheaf.obj (op U)) := by
  let _ : Algebra (MvPolynomial (ULift.{u} (Fin m)) k) ↑(X.presheaf.obj (op U)) := c.algebra
  have : Algebra.Etale (MvPolynomial (ULift.{u} (Fin m)) k) ↑(X.presheaf.obj (op U)) :=
    c.mvpoly_poly_prop_lem_136 hU
  have : Module.Flat (MvPolynomial (ULift.{u} (Fin m)) k) ↑(X.presheaf.obj (op U)) :=
    inferInstance
  have halg : (algebraMap (MvPolynomial (ULift.{u} (Fin m)) k) ↑(X.presheaf.obj (op U)))
      = c.idealDef_158 := c.mvpoly_poly_eq_lem_472
  have h_mem_hyp_3608 : (MvPolynomial.X (ULift.up.{u} j) : MvPolynomial (ULift.{u} (Fin m)) k) ≠ 0 :=
    MvPolynomial.X_ne_zero _
  have h_mvpoly_poly_hyp_166 : (MvPolynomial.X (ULift.up.{u} j) : MvPolynomial (ULift.{u} (Fin m)) k)
      ∈ nonZeroDivisors (MvPolynomial (ULift.{u} (Fin m)) k) :=
    mem_nonZeroDivisors_of_ne_zero h_mem_hyp_3608
  have key : (algebraMap (MvPolynomial (ULift.{u} (Fin m)) k) ↑(X.presheaf.obj (op U)))
      (MvPolynomial.X (ULift.up.{u} j)) ∈ nonZeroDivisors ↑(X.presheaf.obj (op U)) :=
    schemes_curves_mem_lem_26 h_mvpoly_poly_hyp_166
  rw [halg] at key
  rwa [c.mvpoly_poly_eq_lem_468 j] at key

private theorem mvpoly_poly_ideal_mem_lem_48 {σ : Type u} {k : Type u} [Field k]
    {j s : σ} (hjs : j ≠ s) (r : MvPolynomial σ k)
    (hr : MvPolynomial.X s * r ∈ Ideal.span {(MvPolynomial.X j : MvPolynomial σ k)}) :
    r ∈ Ideal.span {(MvPolynomial.X j : MvPolynomial σ k)} := by
  classical
  obtain ⟨ψ, h_step_hyp_14316, h_step_hyp_5668, h_step_hyp_25564⟩ : ∃ ψ : MvPolynomial σ k →+* MvPolynomial σ k,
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
  have h_mvpoly_poly_hyp_18 : (MvPolynomial.X j : MvPolynomial σ k)
      ∈ Ideal.span {(MvPolynomial.X j : MvPolynomial σ k)} := Ideal.mem_span_singleton_self _
  have key : (Ideal.Quotient.mk (Ideal.span {(MvPolynomial.X j : MvPolynomial σ k)})).comp ψ
      = Ideal.Quotient.mk (Ideal.span {(MvPolynomial.X j : MvPolynomial σ k)}) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      rw [RingHom.comp_apply, h_step_hyp_14316]
    · intro i
      rw [RingHom.comp_apply]
      by_cases h : i = j
      · subst h
        rw [h_step_hyp_5668, map_zero]
        exact (Ideal.Quotient.eq_zero_iff_mem.mpr h_mvpoly_poly_hyp_18).symm
      · rw [h_step_hyp_25564 i h]
  obtain ⟨t, ht⟩ := Ideal.mem_span_singleton.mp hr
  have h0 : ψ (MvPolynomial.X s * r) = 0 := by
    rw [ht, map_mul, h_step_hyp_5668, zero_mul]
  rw [map_mul, h_step_hyp_25564 s (Ne.symm hjs)] at h0
  have hXs : (MvPolynomial.X s : MvPolynomial σ k) ≠ 0 := MvPolynomial.X_ne_zero _
  have h_step_hyp_11716 : ψ r = 0 := by
    rcases mul_eq_zero.mp h0 with h | h
    · exact absurd h hXs
    · exact h
  have h3 := DFunLike.congr_fun key r
  rw [RingHom.comp_apply, h_step_hyp_11716, map_zero] at h3
  exact Ideal.Quotient.eq_zero_iff_mem.mp h3.symm

private theorem schemes_curves_eq_of_mvpoly_poly_lem_120 {σ : Type u} {k : Type u} [Field k]
    {j s : σ} (hjs : j ≠ s)
    (a b : MvPolynomial σ k ⧸ Ideal.span {(MvPolynomial.X j : MvPolynomial σ k)})
    (h : (Ideal.Quotient.mk (Ideal.span {(MvPolynomial.X j : MvPolynomial σ k)}))
            (MvPolynomial.X s) * a
        = (Ideal.Quotient.mk (Ideal.span {(MvPolynomial.X j : MvPolynomial σ k)}))
            (MvPolynomial.X s) * b) : a = b := by
  obtain ⟨a', rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨b', rfl⟩ := Ideal.Quotient.mk_surjective b
  rw [← map_mul, ← map_mul, Ideal.Quotient.eq, ← mul_sub] at h
  exact Ideal.Quotient.eq.mpr (mvpoly_poly_ideal_mem_lem_48 hjs (a' - b') h)

private theorem ideal_mem_lem_246 {P A : Type u} [CommRing P] [CommRing A]
    {f : P →+* A} (hf : f.Etale) (I : Ideal P) (w : P)
    (hw : ∀ a b : P ⧸ I,
      (Ideal.Quotient.mk I) w * a = (Ideal.Quotient.mk I) w * b → a = b)
    (x : A) (hx : f w * x ∈ Ideal.map f I) : x ∈ Ideal.map f I := by
  have hg : (Ideal.quotientMap (Ideal.map f I) f Ideal.le_comap_map).Etale :=
    ideal_prop_lem_28 hf I
  let _ : Algebra (P ⧸ I) (A ⧸ Ideal.map f I) :=
    (Ideal.quotientMap (Ideal.map f I) f Ideal.le_comap_map).toAlgebra
  have : Algebra.Etale (P ⧸ I) (A ⧸ Ideal.map f I) := hg
  have : Module.Flat (P ⧸ I) (A ⧸ Ideal.map f I) := inferInstance
  have hreg : IsSMulRegular (P ⧸ I) ((Ideal.Quotient.mk I) w) := by
    intro a b h
    exact hw a b (by simpa only [smul_eq_mul] using h)
  have h_step_hyp_29586 : IsSMulRegular (A ⧸ Ideal.map f I) ((Ideal.Quotient.mk I) w) := hreg.of_flat
  have hy : (Ideal.Quotient.mk I) w • (Ideal.Quotient.mk (Ideal.map f I)) x
      = (Ideal.Quotient.mk I) w • (0 : A ⧸ Ideal.map f I) := by
    rw [smul_zero]
    show (Ideal.quotientMap (Ideal.map f I) f Ideal.le_comap_map) ((Ideal.Quotient.mk I) w) *
        (Ideal.Quotient.mk (Ideal.map f I)) x = 0
    rw [Ideal.quotientMap_mk, ← map_mul]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hx
  exact Ideal.Quotient.eq_zero_iff_mem.mp (h_step_hyp_29586 hy)

theorem ideal_mem_lem_138 {U : X.Opens} (hU : IsAffineOpen U) (c : SchemesCurvesNs632 p U m)
    {j s : Fin m} (hjs : j ≠ s) (x : ↑(X.presheaf.obj (op U)))
    (hx : c.artinGaloisDef_50 s * x ∈ Ideal.span {c.artinGaloisDef_50 j}) : x ∈ Ideal.span {c.artinGaloisDef_50 j} := by
  classical
  have h_ideal_hyp_124 : Ideal.map c.idealDef_158
      (Ideal.span {(MvPolynomial.X (ULift.up j) : MvPolynomial (ULift.{u} (Fin m)) k)})
      = Ideal.span {c.artinGaloisDef_50 j} := by
    rw [Ideal.map_span, Set.image_singleton, c.mvpoly_poly_eq_lem_468]
  have h_step_hyp_53842 : (ULift.up j : ULift.{u} (Fin m)) ≠ ULift.up s := by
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
    fun a b h => schemes_curves_eq_of_mvpoly_poly_lem_120 h_step_hyp_53842 a b h
  have hx' : c.idealDef_158 (MvPolynomial.X (ULift.up s)) * x
      ∈ Ideal.map c.idealDef_158
          (Ideal.span {(MvPolynomial.X (ULift.up j) : MvPolynomial (ULift.{u} (Fin m)) k)}) := by
    rw [h_ideal_hyp_124, c.mvpoly_poly_eq_lem_468]
    exact hx
  have hfin := ideal_mem_lem_246 (c.schemes_curves_prop_lem_92 hU)
      (Ideal.span {(MvPolynomial.X (ULift.up j) : MvPolynomial (ULift.{u} (Fin m)) k)})
      (MvPolynomial.X (ULift.up s)) hu x hx'
  rw [h_ideal_hyp_124] at hfin
  exact hfin

private theorem mvpoly_poly_dvd_lem_26 {σ : Type u} {k : Type u} [Field k]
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
    have h_mem_hyp_3608 : (MvPolynomial.X j : MvPolynomial σ k) ≠ 0 := MvPolynomial.X_ne_zero _
    have h1 : (MvPolynomial.X j : MvPolynomial σ k) ∣ MvPolynomial.X s * r :=
      dvd_trans (dvd_pow_self _ (Nat.succ_ne_zero n)) hr
    have h2 : (MvPolynomial.X j : MvPolynomial σ k) ∣ r :=
      Ideal.mem_span_singleton.mp
        (mvpoly_poly_ideal_mem_lem_48 hjs r (Ideal.mem_span_singleton.mpr h1))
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
      (mul_dvd_mul_iff_left h_mem_hyp_3608).mp h3
    have h5 := ih r' h4
    have matrix_linear_eq_lem_9940 : (MvPolynomial.X j : MvPolynomial σ k) ^ (n + 1)
        = MvPolynomial.X j * MvPolynomial.X j ^ n := by ring
    rw [matrix_linear_eq_lem_9940]
    exact mul_dvd_mul_left _ h5

private theorem schemes_curves_eq_of_mvpoly_poly_lem_64 {σ : Type u} {k : Type u} [Field k]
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
    (mvpoly_poly_dvd_lem_26 hjs n (a' - b') (Ideal.mem_span_singleton.mp h)))

theorem ideal_mem_lem_26 {U : X.Opens} (hU : IsAffineOpen U) (c : SchemesCurvesNs632 p U m)
    {j s : Fin m} (hjs : j ≠ s) (n : ℕ) (x : ↑(X.presheaf.obj (op U)))
    (hx : c.artinGaloisDef_50 s * x ∈ Ideal.span {c.artinGaloisDef_50 j ^ n}) :
    x ∈ Ideal.span {c.artinGaloisDef_50 j ^ n} := by
  classical
  have h_ideal_hyp_124 : Ideal.map c.idealDef_158
      (Ideal.span {(MvPolynomial.X (ULift.up j) : MvPolynomial (ULift.{u} (Fin m)) k) ^ n})
      = Ideal.span {c.artinGaloisDef_50 j ^ n} := by
    rw [Ideal.map_span, Set.image_singleton, map_pow, c.mvpoly_poly_eq_lem_468]
  have h_step_hyp_53842 : (ULift.up j : ULift.{u} (Fin m)) ≠ ULift.up s := by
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
    fun a b h => schemes_curves_eq_of_mvpoly_poly_lem_64 h_step_hyp_53842 n a b h
  have hx' : c.idealDef_158 (MvPolynomial.X (ULift.up s)) * x
      ∈ Ideal.map c.idealDef_158
          (Ideal.span
            {(MvPolynomial.X (ULift.up j) : MvPolynomial (ULift.{u} (Fin m)) k) ^ n}) := by
    rw [h_ideal_hyp_124, c.mvpoly_poly_eq_lem_468]
    exact hx
  have hfin := ideal_mem_lem_246 (c.schemes_curves_prop_lem_92 hU)
      (Ideal.span {(MvPolynomial.X (ULift.up j) : MvPolynomial (ULift.{u} (Fin m)) k) ^ n})
      (MvPolynomial.X (ULift.up s)) hu x hx'
  rw [h_ideal_hyp_124] at hfin
  exact hfin

theorem ideal_prop_lem_66 {U : X.Opens} (hU : IsAffineOpen U) (c : SchemesCurvesNs632 p U m)
    {j s : Fin m} (hjs : j ≠ s) (coeff_ne_zero_of_val_lem : Ideal.span {c.artinGaloisDef_50 j} ≠ ⊤) :
    c.artinGaloisDef_50 s ∉ Ideal.span {c.artinGaloisDef_50 j} := by
  intro hmem
  have hmul : c.artinGaloisDef_50 s * 1 ∈ Ideal.span {c.artinGaloisDef_50 j} := by
    rw [mul_one]
    exact hmem
  have h1 : (1 : ↑(X.presheaf.obj (op U))) ∈ Ideal.span {c.artinGaloisDef_50 j} :=
    ideal_mem_lem_138 hU c hjs 1 hmul
  exact coeff_ne_zero_of_val_lem ((Ideal.eq_top_iff_one _).mpr h1)

theorem schemes_curves_prop_of_ideal_lem_10 {U : X.Opens} (hU : IsAffineOpen U)
    (c : SchemesCurvesNs632 p U m) {t s : Fin m} (primeSpectrumIdealPrimeDef : t ≠ s) (y : X) (hy : y ∈ U)
    (h : Ideal.span {(X.presheaf.germ U y hy).hom (c.artinGaloisDef_50 t)}
        = IsLocalRing.maximalIdeal (X.presheaf.stalk y)) :
    IsUnit ((X.presheaf.germ U y hy).hom (c.artinGaloisDef_50 s)) := by
  obtain ⟨z, rfl⟩ : ∃ z : ↥U, (z : X) = y := ⟨⟨y, hy⟩, rfl⟩
  by_contra h_eq_hyp_2426
  have hlocal := hU.isLocalization_stalk z
  have halg : (algebraMap ↑(X.presheaf.obj (op U)) ↑(X.presheaf.stalk (z : X)))
      = (X.presheaf.germ U (z : X) hy).hom := rfl
  have hmem : (X.presheaf.germ U (z : X) hy).hom (c.artinGaloisDef_50 s)
      ∈ Ideal.span {(X.presheaf.germ U (z : X) hy).hom (c.artinGaloisDef_50 t)} := by
    rw [h, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    exact h_eq_hyp_2426
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp hmem
  obtain ⟨⟨b, u⟩, hbu⟩ := IsLocalization.surj
      (M := (hU.primeIdealOf z).asIdeal.primeCompl) a
  have key : (X.presheaf.germ U (z : X) hy).hom
        (c.artinGaloisDef_50 s * (u : ↑(X.presheaf.obj (op U))))
      = (X.presheaf.germ U (z : X) hy).hom (b * c.artinGaloisDef_50 t) := by
    rw [map_mul, map_mul, ← ha, ← halg, ← hbu]
    ring
  have h_step_hyp_16994 : (algebraMap ↑(X.presheaf.obj (op U)) ↑(X.presheaf.stalk (z : X)))
        (c.artinGaloisDef_50 s * (u : ↑(X.presheaf.obj (op U))))
      = (algebraMap ↑(X.presheaf.obj (op U)) ↑(X.presheaf.stalk (z : X))) (b * c.artinGaloisDef_50 t) := by
    rw [halg]
    exact key
  obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := IsLocalization.exists_of_eq
      (M := (hU.primeIdealOf z).asIdeal.primeCompl) h_step_hyp_16994
  have h_mem_hyp_668 : c.artinGaloisDef_50 s * ((v : ↑(X.presheaf.obj (op U))) * (u : ↑(X.presheaf.obj (op U))))
      ∈ Ideal.span {c.artinGaloisDef_50 t} := by
    have heq : c.artinGaloisDef_50 s * ((v : ↑(X.presheaf.obj (op U))) * (u : ↑(X.presheaf.obj (op U))))
        = ((v : ↑(X.presheaf.obj (op U))) * b) * c.artinGaloisDef_50 t := by
      calc c.artinGaloisDef_50 s * ((v : ↑(X.presheaf.obj (op U))) * (u : ↑(X.presheaf.obj (op U))))
          = (v : ↑(X.presheaf.obj (op U))) * (c.artinGaloisDef_50 s * (u : ↑(X.presheaf.obj (op U)))) := by
            ring
        _ = (v : ↑(X.presheaf.obj (op U))) * (b * c.artinGaloisDef_50 t) := core_arithmetic_eq_lem_15176
        _ = ((v : ↑(X.presheaf.obj (op U))) * b) * c.artinGaloisDef_50 t := by ring
    rw [heq]
    exact Ideal.mem_span_singleton'.mpr ⟨_, rfl⟩
  have hfin := ideal_mem_lem_138 hU c primeSpectrumIdealPrimeDef
      ((v : ↑(X.presheaf.obj (op U))) * (u : ↑(X.presheaf.obj (op U)))) h_mem_hyp_668
  obtain ⟨w, hw⟩ := Ideal.mem_span_singleton'.mp hfin
  have hunit : IsUnit ((X.presheaf.germ U (z : X) hy).hom
      ((v : ↑(X.presheaf.obj (op U))) * (u : ↑(X.presheaf.obj (op U))))) := by
    rw [map_mul]
    refine IsUnit.mul ?_ ?_
    · rw [← halg]
      exact IsLocalization.map_units _ v
    · rw [← halg]
      exact IsLocalization.map_units _ u
  have h_step_hyp_32898 : (X.presheaf.germ U (z : X) hy).hom
      ((v : ↑(X.presheaf.obj (op U))) * (u : ↑(X.presheaf.obj (op U))))
      ∈ IsLocalRing.maximalIdeal ↑(X.presheaf.stalk (z : X)) := by
    rw [← h, ← hw, map_mul]
    exact Ideal.mem_span_singleton'.mpr ⟨_, rfl⟩
  exact (IsLocalRing.maximalIdeal.isMaximal ↑(X.presheaf.stalk (z : X))).ne_top
    (Ideal.eq_top_of_isUnit_mem _ h_step_hyp_32898 hunit)

theorem ideal_mem_lem_30 {U : X.Opens} (hU : IsAffineOpen U)
    (c : SchemesCurvesNs632 p U m) {j s : Fin m} (hjs : j ≠ s) :
    (Ideal.Quotient.mk (Ideal.span {c.artinGaloisDef_50 j})) (c.artinGaloisDef_50 s) ∈
      nonZeroDivisors (↑(X.presheaf.obj (op U)) ⧸ Ideal.span {c.artinGaloisDef_50 j}) := by
  have key : ∀ x : (↑(X.presheaf.obj (op U)) ⧸ Ideal.span {c.artinGaloisDef_50 j}),
      (Ideal.Quotient.mk (Ideal.span {c.artinGaloisDef_50 j})) (c.artinGaloisDef_50 s) * x = 0 → x = 0 := by
    intro x hx
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    have hx' : c.artinGaloisDef_50 s * y ∈ Ideal.span {c.artinGaloisDef_50 j} := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul]
      exact hx
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (ideal_mem_lem_138 hU c hjs y hx')
  rw [mem_nonZeroDivisors_iff]
  exact ⟨key, fun x hx => key x (by rw [mul_comm]; exact hx)⟩

private theorem schemes_curves_eq_of_scheme_lem_1018 {Y : Scheme.{u}} (V : Y.Opens)
    (hle : (⊤ : V.toScheme.Opens) ≤ V.ι ⁻¹ᵁ V) :
    V.ι.appLE V ⊤ hle = V.topIso.inv := by
  simp
  rfl

private theorem bij_prop_of_scheme_lem_4 {Y : Scheme.{u}} (V : Y.Opens)
    (hle : (⊤ : V.toScheme.Opens) ≤ V.ι ⁻¹ᵁ V) :
    Function.Bijective (CommRingCat.Hom.hom (V.ι.appLE V ⊤ hle)) := by
  rw [schemes_curves_eq_of_scheme_lem_1018 V hle]
  exact V.topIso.commRingCatIsoToRingEquiv.symm.bijective

private theorem schemes_curves_eq_of_ideal_scheme_lem_964 {Y : Scheme.{u}} (D : Y.IdealSheafData)
    {V : Y.Opens} (hV : IsAffineOpen V) (htop : idealSchemeIdealDef_4 D V = ⊤) :
    D.ideal ⟨V, hV⟩ = ⊤ := by
  have : IsAffine V.toScheme := hV
  have hle : (⊤ : V.toScheme.Opens) ≤ V.ι ⁻¹ᵁ V := V.ι_preimage_self.ge
  have key := Scheme.IdealSheafData.schemes_curves_eq_of_ideal_lem_278 D V.ι ⟨V, hV⟩
      ⟨⊤, isAffineOpen_top V.toScheme⟩ hle
  rw [← schemes_curves_eq_of_ideal_scheme_lem_962, htop] at key
  have h0 : ((⊤ : V.toScheme.IdealSheafData).ideal ⟨⊤, isAffineOpen_top V.toScheme⟩) = ⊤ := by
    simp
  rw [h0] at key
  have core_arithmetic_eq_of_matrix_lem_356 : Ideal.map (CommRingCat.Hom.hom (V.ι.appLE V ⊤ hle)) (D.ideal ⟨V, hV⟩) = ⊤ :=
    key.symm
  have hcomap : Ideal.comap (CommRingCat.Hom.hom (V.ι.appLE V ⊤ hle))
      (Ideal.map (CommRingCat.Hom.hom (V.ι.appLE V ⊤ hle)) (D.ideal ⟨V, hV⟩))
      = D.ideal ⟨V, hV⟩ := by
    apply Ideal.comap_map_of_bijective
    exact bij_prop_of_scheme_lem_4 V hle
  rw [← hcomap, core_arithmetic_eq_of_matrix_lem_356, Ideal.comap_top]

theorem schemes_curves_prop_of_ideal_lem_92 (D : X.IdealSheafData)
    (h : ∀ x : X, ∃ (U : X.Opens) (_ : x ∈ U) (n : ℕ) (c : SchemesCurvesNs632 p U n),
      idealSchemeIdealDef_4 D U = ⊤ ∨ ∃ j : Fin n, idealSchemeIdealDef_4 D U = c.mvpolyPolyIdealDef_54 {j}) :
    SchemesCurvesNs714 D := by
  intro x
  obtain ⟨U, hxU, n, c, hc⟩ := h x
  obtain ⟨V, hV, hxV, hVU⟩ := AlgebraicGeometry.exists_isAffineOpen_mem_and_subset hxU
  obtain ⟨f, hf, h_submodule_hyp_8⟩ :
      ∃ f : ↑(X.presheaf.obj (op V)), f ∈ nonZeroDivisors ↑(X.presheaf.obj (op V)) ∧
        D.ideal ⟨V, hV⟩ = Ideal.span {f} := by
    rcases hc with htop | ⟨j, hj⟩
    · refine ⟨1, one_mem _, ?_⟩
      rw [schemes_curves_eq_of_ideal_scheme_lem_964 D hV (schemes_curves_eq_of_ideal_scheme_lem_806 D hVU htop),
        Ideal.span_singleton_one]
    · refine ⟨(c.core_arithmetic_prop_of_inj_lem hVU).artinGaloisDef_50 j, schemes_curves_mem_of_scheme_lem_6 hV (c.core_arithmetic_prop_of_inj_lem hVU) j, ?_⟩
      rw [(c.core_arithmetic_prop_of_inj_lem hVU).ideal_eq_lem_158 hV D {j}
        (schemes_curves_eq_of_ideal_lem_314 hVU c D {j} hj), Finset.coe_singleton,
        Set.image_singleton]
  exact ⟨⟨V, hV⟩, f, hxV, hf, h_submodule_hyp_8⟩

private theorem supp_prop_of_ideal_scheme_lem_6 {Y : Scheme.{u}}
    (I : Y.IdealSheafData) {U : Y.Opens} (h : idealSchemeIdealDef_4 I U = ⊤) {x : Y} (hxU : x ∈ U) :
    x ∉ I.support := by
  intro hx
  have h1 : (⟨x, hxU⟩ : ↥U) ∈ (I.comap U.ι).support := by
    rw [AlgebraicGeometry.Scheme.IdealSheafData.support_comap]
    exact hx
  rw [← schemes_curves_eq_of_ideal_scheme_lem_962, h, AlgebraicGeometry.Scheme.IdealSheafData.support_top] at h1
  have h2 : (⟨x, hxU⟩ : ↥U) ∈ ((⊥ : TopologicalSpace.Closeds ↥U) : Set ↥U) := h1
  simp at h2

theorem schemes_curves_prop_of_ideal_lem_132 (D : X.IdealSheafData)
    (h : ∀ x : X, ∃ (U : X.Opens) (_ : x ∈ U) (n : ℕ) (c : SchemesCurvesNs632 p U n),
      idealSchemeIdealDef_4 D U = ⊤ ∨ ∃ j : Fin n, idealSchemeIdealDef_4 D U = c.mvpolyPolyIdealDef_54 {j}) :
    IsIdealSchemePropPred2 p D := by
  rw [schemes_curves_iff_of_ideal_scheme_lem_28]
  refine ⟨schemes_curves_prop_of_ideal_lem_92 D h, schemes_curves_prop_of_ideal_supp_lem_90 D ?_⟩
  intro x hx
  obtain ⟨U, hxU, n, c, hc⟩ := h x
  rcases hc with hc | ⟨j, hj⟩
  · exact absurd hx (supp_prop_of_ideal_scheme_lem_6 D hc hxU)
  · exact ⟨U, hxU, n, c, {j}, hj⟩

end SchemesCurvesNs936
