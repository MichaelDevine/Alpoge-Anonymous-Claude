import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesMemPart17
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart2
import Reductions.SchemesCurves.SchemesCurvesNs174SchemesCurvesEq
import Reductions.SchemesCurves.SchemesCurvesNs936IdealIdealSchemePart4
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart37
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry Opposite

noncomputable section

namespace SchemesCurvesNs936

private theorem ideal_prop_of_scheme_lem_14 {X X' : Scheme.{u}} (π : X' ⟶ X) :
    IsIso ((⊥ : X.IdealSheafData).comap π).subschemeι := by
  rw [show (⊥ : X.IdealSheafData).comap π = ⊥ from by simp]
  infer_instance

theorem schemes_curves_eq_of_scheme_lem_1100 {X Y : Scheme.{u}} (f : X ⟶ Y) [IsIso f] (U : Y.Opens) :
    ((f ⁻¹ᵁ U).ι ≫ f).ker = U.ι.ker := by
  have : IsIso (AlgebraicGeometry.morphismRestrict f U) := inferInstance
  rw [← (isPullback_morphismRestrict f U).w]
  exact Scheme.Hom.ker_comp_of_isIso ..

theorem schemes_curves_eq_zero_of_scheme_lem_20 {X : Scheme.{u}} (U : X.Opens)
    (s : X.presheaf.obj (op U))
    (h : ∀ x ∈ U, ∃ V : X.Opens, ∃ hV : V ≤ U, x ∈ V ∧
      X.presheaf.map (homOfLE hV).op s = 0) :
    s = 0 := by
  apply TopCat.Presheaf.section_ext X.sheaf U
  intro x hx
  obtain ⟨V, hV, hxV, hs⟩ := h x hx
  have h1 : X.presheaf.germ V x hxV (X.presheaf.map (homOfLE hV).op s)
      = X.presheaf.germ U x hx s := X.presheaf.germ_res_apply (homOfLE hV) x hxV s
  rw [hs, map_zero] at h1
  show X.presheaf.germ U x hx s = X.presheaf.germ U x hx 0
  rw [map_zero]
  exact h1.symm

private theorem schemes_curves_eq_of_scheme_lem_716 {X : Scheme.{u}} {V V' V'' : X.Opens} (h1 : V' ≤ V) (h2 : V'' ≤ V')
    (s : Γ(X, V)) :
    X.presheaf.map (homOfLE h2).op (X.presheaf.map (homOfLE h1).op s)
      = X.presheaf.map (homOfLE (h2.trans h1)).op s := by
  have hcomp : X.presheaf.map (homOfLE h1).op ≫ X.presheaf.map (homOfLE h2).op
      = X.presheaf.map (homOfLE (h2.trans h1)).op := by
    rw [← Functor.map_comp]
    rfl
  exact congrArg (fun φ : Γ(X, V) ⟶ Γ(X, V'') => (ConcreteCategory.hom φ) s) hcomp

private theorem schemes_curves_eq_zero_of_scheme_lem {X : Scheme.{u}} (W V V' : X.Opens) (s : Γ(X, V))
    (hs : (W.ι.app V).hom s = 0) (h1 : V' ≤ V) (h2 : ∀ y : ↥X, y ∈ V' → y ∈ W) :
    X.presheaf.map (homOfLE h1).op s = 0 := by
  have hT : W.ι ''ᵁ W.ι ⁻¹ᵁ V ≤ V := by
    rintro y ⟨z, hz, rfl⟩
    exact hz
  have hle : V' ≤ W.ι ''ᵁ W.ι ⁻¹ᵁ V := by
    intro y hy
    exact ⟨⟨y, h2 y hy⟩, h1 hy, rfl⟩
  have witt_subspace_eq_zero_lem_174 : X.presheaf.map (homOfLE hT).op s = 0 := by
    rw [Scheme.Opens.ι_app] at hs
    exact hs
  rw [← schemes_curves_eq_of_scheme_lem_716 hT hle s, witt_subspace_eq_zero_lem_174, map_zero]

private theorem schemes_curves_eq_of_scheme_lem_554 {X : Scheme.{u}} {U : X.Opens} (f : Γ(X, U)) (t : Γ(X, U)) :
    algebraMap Γ(X, U) Γ(X, X.basicOpen f) t
      = X.presheaf.map (homOfLE (X.basicOpen_le f)).op t := rfl

private theorem supp_prop_of_ideal_scheme_lem {X : Scheme.{u}} (I : X.IdealSheafData) (U : X.affineOpens)
    (f : Γ(X, U.1)) (hf : f ∈ I.ideal U) (y : ↥X) (hy : y ∈ X.basicOpen f) :
    y ∉ I.support := by
  intro hmem
  have h1 : y ∈ I.supportSet := hmem
  rw [Scheme.IdealSheafData.mem_supportSet_iff] at h1
  have h2 := h1 U
  rw [Scheme.mem_zeroLocus_iff] at h2
  exact h2 f hf hy

private theorem schemes_curves_eq_zero_of_scheme_lem_2 {X : Scheme.{u}} (W V U₀ : X.Opens)
    (hU₀ : IsAffineOpen U₀)
    (s : Γ(X, V)) (hs : (W.ι.app V).hom s = 0)
    (f : Γ(X, U₀)) (hf : f ∈ nonZeroDivisors Γ(X, U₀))
    (h_eq_hyp_7034 : ∀ y : ↥X, y ∈ X.basicOpen f → y ∈ W)
    (b : Γ(X, U₀)) (h_step_hyp_40382 : X.basicOpen b ≤ V) :
    X.presheaf.map (homOfLE h_step_hyp_40382).op s = 0 := by
  have h_step_hyp_8614 : IsAffineOpen (X.basicOpen b) := hU₀.basicOpen b
  have := hU₀.isLocalization_basicOpen b
  have h_le_hyp_676 : X.basicOpen b ≤ U₀ := X.basicOpen_le b
  have h_step_hyp_49736 : X.presheaf.map (homOfLE h_le_hyp_676).op f ∈ nonZeroDivisors Γ(X, X.basicOpen b) := by
    have hq : X.presheaf.map (homOfLE h_le_hyp_676).op f
        = algebraMap Γ(X, U₀) Γ(X, X.basicOpen b) f := rfl
    rw [hq]
    exact IsLocalization.nonZeroDivisors_le_comap (Submonoid.powers b) Γ(X, X.basicOpen b) hf
  have hbg : X.basicOpen (X.presheaf.map (homOfLE h_le_hyp_676).op f)
      = X.basicOpen b ⊓ X.basicOpen f := by
    rw [Scheme.basicOpen_res]
  have hgV : X.basicOpen (X.presheaf.map (homOfLE h_le_hyp_676).op f) ≤ V :=
    (X.basicOpen_le _).trans h_step_hyp_40382
  have hres : X.presheaf.map (homOfLE hgV).op s = 0 := by
    refine schemes_curves_eq_zero_of_scheme_lem W V _ s hs hgV ?_
    intro y hy
    rw [hbg] at hy
    exact h_eq_hyp_7034 y hy.2
  have := h_step_hyp_8614.isLocalization_basicOpen (X.presheaf.map (homOfLE h_le_hyp_676).op f)
  have h_step_hyp_14118 : algebraMap Γ(X, X.basicOpen b)
      Γ(X, X.basicOpen (X.presheaf.map (homOfLE h_le_hyp_676).op f))
      (X.presheaf.map (homOfLE h_step_hyp_40382).op s) = 0 := by
    rw [schemes_curves_eq_of_scheme_lem_554, schemes_curves_eq_of_scheme_lem_716]
    exact hres
  obtain ⟨m, hm⟩ := (IsLocalization.map_eq_zero_iff
    (Submonoid.powers (X.presheaf.map (homOfLE h_le_hyp_676).op f))
    Γ(X, X.basicOpen (X.presheaf.map (homOfLE h_le_hyp_676).op f))
    (X.presheaf.map (homOfLE h_step_hyp_40382).op s)).mp h_step_hyp_14118
  obtain ⟨n, hn⟩ := m.2
  have hmem : (m : Γ(X, X.basicOpen b)) ∈ nonZeroDivisors Γ(X, X.basicOpen b) := by
    rw [← hn]
    exact pow_mem h_step_hyp_49736 n
  refine (mem_nonZeroDivisors_iff.mp hmem).1 (X.presheaf.map (homOfLE h_step_hyp_40382).op s) ?_
  exact hm

theorem SchemesCurvesNs714.scheme_prop_of_ideal_lem_10 {X : Scheme.{u}} {I : X.IdealSheafData}
    (h : SchemesCurvesNs714 I) :
    (Scheme.Opens.ι (X := X) I.support.compl).ker = ⊥ := by
  refine le_antisymm (fun U => ?_) bot_le
  intro s hs
  have hs' : s ∈ RingHom.ker ((Scheme.Opens.ι (X := X) I.support.compl).app U.1).hom :=
    Scheme.IdealSheafData.ideal_ofIdeals_le _ U hs
  rw [show (⊥ : X.IdealSheafData).ideal U = ⊥ from by simp, Ideal.mem_bot]
  refine schemes_curves_eq_zero_of_scheme_lem_20 U.1 s ?_
  intro x hx
  obtain ⟨U₀, f, h_step_hyp_38870, h_step_hyp_60728, hIf⟩ := h x
  obtain ⟨a, b, hab, hxa⟩ := exists_basicOpen_le_affine_inter U.2 U₀.2 x ⟨hx, h_step_hyp_38870⟩
  have h_step_hyp_40382 : X.basicOpen b ≤ U.1 := hab ▸ X.basicOpen_le a
  refine ⟨X.basicOpen b, h_step_hyp_40382, hab ▸ hxa, ?_⟩
  refine schemes_curves_eq_zero_of_scheme_lem_2 I.support.compl U.1 U₀.1 U₀.2 s
    (RingHom.mem_ker.mp hs') f h_step_hyp_60728 ?_ b h_step_hyp_40382
  intro y hy
  show y ∉ I.support
  refine supp_prop_of_ideal_scheme_lem I U₀ f ?_ y hy
  rw [hIf]
  exact Ideal.mem_span_singleton_self f

theorem ideal_eq_of_scheme_lem_36 {X X' : Scheme.{u}} {π : X' ⟶ X}
    {I : X.IdealSheafData} (h : SchemesCurvesNs742 π I) :
    idealIdealSchemeDef_4 π I (⊥ : X.IdealSheafData) = (⊥ : X'.IdealSheafData) := by
  have := ideal_prop_of_scheme_lem_14 π
  rw [schemes_curves_eq_of_ideal_scheme_lem_282, schemes_curves_eq_of_ideal_scheme_lem_1100, supp_eq_of_ideal_scheme_lem_14]
  exact (schemes_curves_eq_of_scheme_lem_1100 _ _).trans h.1.scheme_prop_of_ideal_lem_10

theorem SchemesCurvesNs960.schemes_curves_prop_of_closed_scheme_lem_80 {X' X : Scheme.{u}} (φ : X' ⟶ X)
    [IsIso φ] [IsClosedImmersion φ] {B' : SchemesCurvesNs174 X'} {B : SchemesCurvesNs174 X}
    (h : SchemesCurvesNs138 φ B' B) : SchemesCurvesNs960 φ B' B := by
  obtain ⟨hlen, σ, h_le_hyp_11494, hsq, hc⟩ := h
  have hiso : ∀ (i : ℕ) (hi : i ≤ B'.length), IsIso (σ i hi) := by
    intro i
    induction i with
    | zero =>
        intro hi
        have hz : σ 0 hi = B'.isoZero.hom ≫ φ ≫ B.isoZero.inv := by
          rw [← Category.assoc, ← h_le_hyp_11494]
          simp
        rw [hz]
        infer_instance
    | succ n ih =>
        intro hi
        have hn : n < B'.length := hi
        have := ih hn.le
        exact (hsq n hn).isIso_fst_of_isIso
  refine ⟨hlen, σ, ?_, h_le_hyp_11494, fun i hi => (hsq i hi).w, ?_, ?_⟩
  · intro i hi
    have := hiso i hi
    infer_instance
  · intro i hi
    have := hiso i hi.le
    rw [hc i hi, schemes_curves_eq_of_ideal_scheme_lem_68]
  · intro i hi
    have hi' : i < B.length := hlen ▸ hi
    have := hiso i hi.le
    have := hiso (i + 1) hi
    rw [Scheme.Hom.ker_eq_bot_of_isIso, Scheme.Hom.ker_eq_bot_of_isIso,
      ideal_eq_of_scheme_lem_36 (B.schemes_curves_prop_lem_1402 i hi')]

end SchemesCurvesNs936
