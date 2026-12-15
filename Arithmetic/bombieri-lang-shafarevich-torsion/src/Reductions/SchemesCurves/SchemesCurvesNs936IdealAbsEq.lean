import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart3
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesLePart6
import Reductions.SchemesCurves.SchemesCurvesNs936IdealPrimeAbs
import Reductions.SchemesCurves.SchemesCurvesNs936Scheme52
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs674
import Reductions.SchemesCurves.SchemesCurvesNs936Abs482
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace SchemesCurvesNs936

theorem ideal_abs_eq_of_scheme_lem {X : Scheme.{u}} [AlgebraicGeometry.IsLocallyNoetherian X]
    (J : X.IdealSheafData) :
    IsOpen {x : ↥X | IsIdealPrimeAbsExistsPred4 J x = (⊥ : Ideal (X.presheaf.stalk x))} := by
  rw [isOpen_iff_forall_mem_open]
  intro x hx
  have hx' : IsIdealPrimeAbsExistsPred4 J x = (⊥ : Ideal (X.presheaf.stalk x)) := hx
  obtain ⟨U, hxU⟩ : ∃ U : X.affineOpens, x ∈ (U : X.Opens) := by
    have h1 : x ∈ (⨆ i : X.affineOpens, (i : X.Opens)) := by
      rw [AlgebraicGeometry.iSup_affineOpens_eq_top X]
      trivial
    exact TopologicalSpace.Opens.mem_iSup.mp h1
  have : IsNoetherianRing Γ(X, (U : X.Opens)) :=
    AlgebraicGeometry.IsLocallyNoetherian.component_noetherian U
  obtain ⟨s, hs⟩ : (J.ideal U).FG := IsNoetherian.noetherian (J.ideal U)
  have witt_subspace_eq_zero_lem_174 : ∀ g ∈ s, (X.presheaf.germ (U : X.Opens) x hxU).hom g = 0 := by
    intro g hg
    have h_exists_hyp_126 : g ∈ J.ideal U := by
      rw [← hs]
      exact Submodule.subset_span (Finset.mem_coe.mpr hg)
    have hmem := schemes_curves_mem_of_ideal_lem_86 J x U hxU h_exists_hyp_126
    rw [hx'] at hmem
    simpa using hmem
  have h_step_hyp_10060 : ∀ g : Γ(X, (U : X.Opens)), ∃ (W : X.Opens) (i : W ⟶ (U : X.Opens)),
      x ∈ W ∧ (g ∈ s → (X.presheaf.map i.op).hom g = 0) := by
    intro g
    by_cases hg : g ∈ s
    · obtain ⟨V, idealDef_208, hxV, hi⟩ :=
        X.toLocallyRingedSpace.toRingedSpace.exists_res_eq_zero_of_germ_eq_zero
          (U : X.Opens) g ⟨x, hxU⟩ (witt_subspace_eq_zero_lem_174 g hg)
      exact ⟨V, idealDef_208, hxV, fun _ => hi⟩
    · exact ⟨(U : X.Opens), 𝟙 _, hxU, fun h => absurd h hg⟩
  choose W i hxW hres using h_step_hyp_10060
  refine ⟨((U : X.Opens) : Set ↥X) ∩
      ⋂ g ∈ (s : Set Γ(X, (U : X.Opens))), ((W g : X.Opens) : Set ↥X), ?_, ?_, ?_⟩
  · rintro y ⟨hyU, h_step_hyp_4652⟩
    have h_mem_hyp_2238 : ∀ g ∈ s, y ∈ W g := fun g hg =>
      Set.mem_iInter₂.mp h_step_hyp_4652 g (Finset.mem_coe.mpr hg)
    have h_eq_hyp_1326 : ∀ g ∈ s, (X.presheaf.germ (U : X.Opens) y hyU).hom g = 0 := by
      intro g hg
      have h3 : (X.presheaf.germ (W g) y (h_mem_hyp_2238 g hg)).hom
          ((X.presheaf.map (i g).op).hom g) = 0 := by
        rw [hres g hg, map_zero]
      exact (X.presheaf.germ_res_apply (i g) y (h_mem_hyp_2238 g hg) g).symm.trans h3
    show IsIdealPrimeAbsExistsPred4 J y = ⊥
    rw [ideal_eq_lem_140 J y U hyU, ← le_bot_iff, Ideal.map_le_iff_le_comap, ← hs,
      Submodule.span_le]
    intro g hg
    have hg0 := h_eq_hyp_1326 g (Finset.mem_coe.mp hg)
    have hmem : (X.presheaf.germ (U : X.Opens) y hyU).hom g ∈
        (⊥ : Ideal (X.presheaf.stalk y)) := by
      rw [hg0]
      exact Submodule.zero_mem _
    simpa using hmem
  · exact (TopologicalSpace.Opens.isOpen (U : X.Opens)).inter
      (Set.Finite.isOpen_biInter s.finite_toSet
        (fun g _ => TopologicalSpace.Opens.isOpen (W g)))
  · exact ⟨hxU, Set.mem_iInter₂.mpr (fun g _ => hxW g)⟩

private theorem schemes_curves_prop_lem_468 (T : SchemesCurvesNs932.{u}) (hT : T.CoreArithmeticModelNs) :
    AlgebraicGeometry.IsLocallyNoetherian T.scheme := by
  have := hT.val_fld_6262
  have : IsNoetherianRing T.base := inferInstance
  constructor
  intro U
  exact @schemes_curves_prop_lem_690 T.base _ _ T.scheme T.schemesCurvesDef_52 _ U
    (schemesCurvesDef_540 T.base T.schemesCurvesDef_52 U.1)
    (schemes_curves_eq_of_scheme_lem_832 T.base T.schemesCurvesDef_52 U.1)

private theorem schemes_curves_ne_of_ideal_lem_8 (T : SchemesCurvesNs932.{u}) (hT : T.CoreArithmeticModelNs)
    (J : T.scheme.IdealSheafData) (matrix_eq_zero_lem_168 : SchemesCurvesNs420 J) (x : ↥T.scheme) :
    IsIdealPrimeAbsExistsPred4 J x ≠ ⊥ := by
  have := schemes_curves_prop_lem_468 T hT
  intro hbot
  obtain ⟨y, h_step_hyp_36306, h_step_hyp_6362⟩ := Set.not_subset.mp
    (matrix_eq_zero_lem_168 (irreducibleComponent x) (irreducibleComponent_mem_irreducibleComponents x))
  have hirr : IsIrreducible (irreducibleComponent x) := isIrreducible_irreducibleComponent
  have polynomial_rings_eq_lem_148 : IsClosed ((J.support : Set ↥T.scheme)) := J.support.2
  obtain ⟨z, hzC, matrix_linear_eq_lem_13028, hz2⟩ :=
    hirr.2 {w : ↥T.scheme | IsIdealPrimeAbsExistsPred4 J w = ⊥} ((J.support : Set ↥T.scheme)ᶜ)
      (ideal_abs_eq_of_scheme_lem J) polynomial_rings_eq_lem_148.isOpen_compl
      ⟨x, mem_irreducibleComponent, hbot⟩ ⟨y, h_step_hyp_36306, h_step_hyp_6362⟩
  have h_step_hyp_3250 : IsIdealPrimeAbsExistsPred4 J z = ⊥ := matrix_linear_eq_lem_13028
  have h_mem_hyp_3886 : IsIdealPrimeAbsExistsPred4 J z = ⊤ := by
    by_contra coeff_ne_zero_of_val_lem
    exact hz2 ((supp_iff_of_ideal_lem_14 J z).2 coeff_ne_zero_of_val_lem)
  have h1 : (1 : T.scheme.presheaf.stalk z) ∈ (⊥ : Ideal (T.scheme.presheaf.stalk z)) := by
    rw [← h_step_hyp_3250, h_mem_hyp_3886]
    exact Submodule.mem_top
  rw [Ideal.mem_bot] at h1
  exact one_ne_zero h1

theorem schemes_curves_le_of_ideal_lem_66 (T : SchemesCurvesNs932.{u}) (hT : T.CoreArithmeticModelNs)
    (J : T.scheme.IdealSheafData) (matrix_eq_zero_lem_168 : SchemesCurvesNs420 J) :
    ∃ B : ℕ, ∀ x : ↥T.scheme, idealIdealDef_62 J x ≤ (B : ℕ∞) := by
  have := hT.charZero
  have := hT.smooth
  have := hT.val_fld_6262
  have := schemes_curves_prop_lem_468 T hT
  have hfin : ∀ x : ↥T.scheme, idealIdealDef_62 J x ≠ ⊤ := fun x =>
    schemes_curves_ne_of_ideal_lem_4 J x
      (schemes_curves_ne_of_ideal_lem_8 T hT J matrix_eq_zero_lem_168 x)
  have hclosed : ∀ m : ℕ, IsClosed (IsIdealAbsIdealIffPred2 J m) := fun m =>
    closed_prop_of_ideal_scheme_lem T.base T.schemesCurvesDef_52 J m
  have hspec : IsCompact (Set.univ : Set ↥(Spec (CommRingCat.of T.base))) := by
    simp
  have h_step_hyp_22892 : IsCompact (Set.univ : Set ↥T.scheme) := by
    have h := hT.quasiCompact.isCompact_preimage Set.univ isOpen_univ hspec
    simpa using h
  have hempty : (Set.univ : Set ↥T.scheme) ∩ (⋂ m : ℕ, IsIdealAbsIdealIffPred2 J m) = ∅ := by
    rw [← Set.not_nonempty_iff_eq_empty]
    rintro ⟨x, -, hx⟩
    have hx' := Set.mem_iInter.mp hx
    have h1 : ∀ m : ℕ, (m : ℕ∞) ≤ idealIdealDef_62 J x := fun m => (schemes_curves_iff_of_ideal_lem_38 J m x).1 (hx' m)
    obtain ⟨n, hn⟩ : ∃ n : ℕ, idealIdealDef_62 J x = (n : ℕ∞) :=
      ⟨(idealIdealDef_62 J x).toNat, (ENat.natCast_toNat (hfin x)).symm⟩
    have h3 : ((n + 1 : ℕ) : ℕ∞) ≤ ((n : ℕ) : ℕ∞) := by
      rw [← hn]
      exact h1 (n + 1)
    have h4 : n + 1 ≤ n := by exact_mod_cast h3
    omega
  obtain ⟨u, hu⟩ := h_step_hyp_22892.elim_finite_subfamily_closed (fun m : ℕ => IsIdealAbsIdealIffPred2 J m) hclosed
    (Set.disjoint_iff_inter_eq_empty.mpr hempty)
  have h_not_hyp_38 : ¬ ((Set.univ : Set ↥T.scheme) ∩ ⋂ i ∈ u, IsIdealAbsIdealIffPred2 J i).Nonempty := by
    rw [Set.not_nonempty_iff_eq_empty]
    exact Set.disjoint_iff_inter_eq_empty.mp hu
  refine ⟨u.sup id, fun x => ?_⟩
  have h_step_hyp_31132 : x ∉ IsIdealAbsIdealIffPred2 J (u.sup id) := by
    intro hx
    refine h_not_hyp_38 ⟨x, Set.mem_univ x, ?_⟩
    simp only [Set.mem_iInter]
    intro i hi
    exact schemes_curves_subset_of_ideal_lem J (Finset.le_sup (f := id) hi) hx
  rw [schemes_curves_iff_of_ideal_lem_38] at h_step_hyp_31132
  exact le_of_lt (not_le.mp h_step_hyp_31132)

end SchemesCurvesNs936
