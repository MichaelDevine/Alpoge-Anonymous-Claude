import Mathlib
import Reductions.Scheme.SchemeSheafIdeal27
import Reductions.Scheme.SchemeSheafKaehlerLe
import Reductions.Scheme.SchemeSheafSubmodule
import Reductions.Scheme.SchemeSheafKaehler3
import Reductions.Scheme.SchemeSheafListDefs4
import Reductions.Scheme.SchemeSheafList60
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace AuxNs6572

theorem ideal_eq_of_scheme_sheaf_lem_13 {X : Scheme.{u}} [AlgebraicGeometry.IsLocallyNoetherian X]
    (J : X.IdealSheafData) :
    IsOpen {x : ↥X | sheafIdealDef J x = (⊥ : Ideal (X.presheaf.stalk x))} := by
  rw [isOpen_iff_forall_mem_open]
  intro x hx
  have hx' : sheafIdealDef J x = (⊥ : Ideal (X.presheaf.stalk x)) := hx
  obtain ⟨U, hxU⟩ : ∃ U : X.affineOpens, x ∈ (U : X.Opens) := by
    have h1 : x ∈ (⨆ i : X.affineOpens, (i : X.Opens)) := by
      rw [AlgebraicGeometry.iSup_affineOpens_eq_top X]
      trivial
    exact TopologicalSpace.Opens.mem_iSup.mp h1
  have : IsNoetherianRing Γ(X, (U : X.Opens)) :=
    AlgebraicGeometry.IsLocallyNoetherian.component_noetherian U
  obtain ⟨s, hs⟩ : (J.ideal U).FG := IsNoetherian.noetherian (J.ideal U)
  have aux_sym_6647 : ∀ g ∈ s, (X.presheaf.germ (U : X.Opens) x hxU).hom g = 0 := by
    intro g hg
    have h_step_13974 : g ∈ J.ideal U := by
      rw [← hs]
      exact Submodule.subset_span (Finset.mem_coe.mpr hg)
    have hmem := mem_of_sheaf_lem_7 J x U hxU h_step_13974
    rw [hx'] at hmem
    simpa using hmem
  have h_step_8848 : ∀ g : Γ(X, (U : X.Opens)), ∃ (W : X.Opens) (i : W ⟶ (U : X.Opens)),
      x ∈ W ∧ (g ∈ s → (X.presheaf.map i.op).hom g = 0) := by
    intro g
    by_cases hg : g ∈ s
    · obtain ⟨V, aux_sym_7007, hxV, hi⟩ :=
        X.toLocallyRingedSpace.toRingedSpace.exists_res_eq_zero_of_germ_eq_zero
          (U : X.Opens) g ⟨x, hxU⟩ (aux_sym_6647 g hg)
      exact ⟨V, aux_sym_7007, hxV, fun _ => hi⟩
    · exact ⟨(U : X.Opens), 𝟙 _, hxU, fun h => absurd h hg⟩
  choose W i hxW hres using h_step_8848
  refine ⟨((U : X.Opens) : Set ↥X) ∩
      ⋂ g ∈ (s : Set Γ(X, (U : X.Opens))), ((W g : X.Opens) : Set ↥X), ?_, ?_, ?_⟩
  · rintro y ⟨hyU, h_step_4077⟩
    have h_step_29099 : ∀ g ∈ s, y ∈ W g := fun g hg =>
      Set.mem_iInter₂.mp h_step_4077 g (Finset.mem_coe.mpr hg)
    have h_step_7688 : ∀ g ∈ s, (X.presheaf.germ (U : X.Opens) y hyU).hom g = 0 := by
      intro g hg
      have h3 : (X.presheaf.germ (W g) y (h_step_29099 g hg)).hom
          ((X.presheaf.map (i g).op).hom g) = 0 := by
        rw [hres g hg, map_zero]
      exact (X.presheaf.germ_res_apply (i g) y (h_step_29099 g hg) g).symm.trans h3
    show sheafIdealDef J y = ⊥
    rw [ideal_eq_of_sheaf_lem_2 J y U hyU, ← le_bot_iff, Ideal.map_le_iff_le_comap, ← hs,
      Submodule.span_le]
    intro g hg
    have hg0 := h_step_7688 g (Finset.mem_coe.mp hg)
    have hmem : (X.presheaf.germ (U : X.Opens) y hyU).hom g ∈
        (⊥ : Ideal (X.presheaf.stalk y)) := by
      rw [hg0]
      exact Submodule.zero_mem _
    simpa using hmem
  · exact (TopologicalSpace.Opens.isOpen (U : X.Opens)).inter
      (Set.Finite.isOpen_biInter s.finite_toSet
        (fun g _ => TopologicalSpace.Opens.isOpen (W g)))
  · exact ⟨hxU, Set.mem_iInter₂.mpr (fun g _ => hxW g)⟩

private theorem aux_lem_9858 (T : AuxNs6492.{u}) (hT : T.AuxNs91) :
    AlgebraicGeometry.IsLocallyNoetherian T.scheme := by
  have := hT.fld_2769
  have : IsNoetherianRing T.base := inferInstance
  constructor
  intro U
  exact @aux_lem_14163 T.base _ _ T.scheme T.aux_sym_535 _ U
    (schemeDef_172 T.base T.aux_sym_535 U.1)
    (alg_hom_eq_of_scheme_lem_2 T.base T.aux_sym_535 U.1)

private theorem ne_of_sheaf_lem_3 (T : AuxNs6492.{u}) (hT : T.AuxNs91)
    (J : T.scheme.IdealSheafData) (aux_sym_5952 : AuxNs2963 J) (x : ↥T.scheme) :
    sheafIdealDef J x ≠ ⊥ := by
  have := aux_lem_9858 T hT
  intro hbot
  obtain ⟨y, h_step_32025, h_step_5562⟩ := Set.not_subset.mp
    (aux_sym_5952 (irreducibleComponent x) (irreducibleComponent_mem_irreducibleComponents x))
  have hirr : IsIrreducible (irreducibleComponent x) := isIrreducible_irreducibleComponent
  have aux_sym_446 : IsClosed ((J.support : Set ↥T.scheme)) := J.support.2
  obtain ⟨z, hzC, aux_sym_10234, hz2⟩ :=
    hirr.2 {w : ↥T.scheme | sheafIdealDef J w = ⊥} ((J.support : Set ↥T.scheme)ᶜ)
      (ideal_eq_of_scheme_sheaf_lem_13 J) aux_sym_446.isOpen_compl
      ⟨x, mem_irreducibleComponent, hbot⟩ ⟨y, h_step_32025, h_step_5562⟩
  have h_step_2815 : sheafIdealDef J z = ⊥ := aux_sym_10234
  have h_step_49952 : sheafIdealDef J z = ⊤ := by
    by_contra aux_sym_8036
    exact hz2 ((iff_of_sheaf_lem_13 J z).2 aux_sym_8036)
  have h1 : (1 : T.scheme.presheaf.stalk z) ∈ (⊥ : Ideal (T.scheme.presheaf.stalk z)) := by
    rw [← h_step_2815, h_step_49952]
    exact Submodule.mem_top
  rw [Ideal.mem_bot] at h1
  exact one_ne_zero h1

theorem le_of_sheaf_lem_11 (T : AuxNs6492.{u}) (hT : T.AuxNs91)
    (J : T.scheme.IdealSheafData) (aux_sym_5952 : AuxNs2963 J) :
    ∃ B : ℕ, ∀ x : ↥T.scheme, aux_sym_9990 J x ≤ (B : ℕ∞) := by
  have := hT.charZero
  have := hT.smooth
  have := hT.fld_2769
  have := aux_lem_9858 T hT
  have hfin : ∀ x : ↥T.scheme, aux_sym_9990 J x ≠ ⊤ := fun x =>
    ne_of_sheaf_lem J x
      (ne_of_sheaf_lem_3 T hT J aux_sym_5952 x)
  have hclosed : ∀ m : ℕ, IsClosed (aux_sym_2398 J m) := fun m =>
    of_scheme_sheaf_lem_9 T.base T.aux_sym_535 J m
  have hspec : IsCompact (Set.univ : Set ↥(Spec (CommRingCat.of T.base))) := by
    simp
  have h_step_20265 : IsCompact (Set.univ : Set ↥T.scheme) := by
    have h := hT.fld_16.isCompact_preimage Set.univ isOpen_univ hspec
    simpa using h
  have hempty : (Set.univ : Set ↥T.scheme) ∩ (⋂ m : ℕ, aux_sym_2398 J m) = ∅ := by
    rw [← Set.not_nonempty_iff_eq_empty]
    rintro ⟨x, -, hx⟩
    have hx' := Set.mem_iInter.mp hx
    have h1 : ∀ m : ℕ, (m : ℕ∞) ≤ aux_sym_9990 J x := fun m => (iff_of_sheaf_lem_16 J m x).1 (hx' m)
    obtain ⟨n, hn⟩ : ∃ n : ℕ, aux_sym_9990 J x = (n : ℕ∞) :=
      ⟨(aux_sym_9990 J x).toNat, (ENat.natCast_toNat (hfin x)).symm⟩
    have h3 : ((n + 1 : ℕ) : ℕ∞) ≤ ((n : ℕ) : ℕ∞) := by
      rw [← hn]
      exact h1 (n + 1)
    have h4 : n + 1 ≤ n := by exact_mod_cast h3
    omega
  obtain ⟨u, hu⟩ := h_step_20265.elim_finite_subfamily_closed (fun m : ℕ => aux_sym_2398 J m) hclosed
    (Set.disjoint_iff_inter_eq_empty.mpr hempty)
  have h_step_10245 : ¬ ((Set.univ : Set ↥T.scheme) ∩ ⋂ i ∈ u, aux_sym_2398 J i).Nonempty := by
    rw [Set.not_nonempty_iff_eq_empty]
    exact Set.disjoint_iff_inter_eq_empty.mp hu
  refine ⟨u.sup id, fun x => ?_⟩
  have h_step_27470 : x ∉ aux_sym_2398 J (u.sup id) := by
    intro hx
    refine h_step_10245 ⟨x, Set.mem_univ x, ?_⟩
    simp only [Set.mem_iInter]
    intro i hi
    exact subset_of_sheaf_lem_2 J (Finset.le_sup (f := id) hi) hx
  rw [iff_of_sheaf_lem_16] at h_step_27470
  exact le_of_lt (not_le.mp h_step_27470)

end AuxNs6572
