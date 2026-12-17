import Proofs.General.AuxLemmas303

noncomputable section

open CategoryTheory AlgebraicGeometry aux_sym_5167.V.aux_sym_956

namespace aux_sym_5167.AuxNs5459

namespace SchemeRingHomNs2

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem nonempty_of_scheme_lem_6 {Y : AuxNs400 k K} {X : Scheme.{0}} {f : X ⟶ Spec (CommRingCat.of k)}
    (h : AuxNs1843 Y f) :
    LocallyOfFiniteType f ∧ QuasiCompact f ∧ IsReduced X ∧ Nonempty X := by
  obtain ⟨ι, η, hι, hcov, -⟩ := h
  have : ∀ b, IsOpenImmersion (ι b) := fun b => (hι b).1
  let 𝒰 : X.OpenCover := Scheme.Cover.mkOfCovers (Fin (Y.M + 1))
    (fun b => Spec (CommRingCat.of (Y.aux_sym_7565 b))) ι hcov
  have : Finite 𝒰.I₀ := inferInstanceAs (Finite (Fin (Y.M + 1)))
  have : ∀ b, IsReduced (𝒰.X b) := fun b =>
    inferInstanceAs (IsReduced (Spec (CommRingCat.of (Y.aux_sym_7565 b))))
  have : ∀ b, CompactSpace (𝒰.X b) := fun b =>
    inferInstanceAs (CompactSpace (Spec (CommRingCat.of (Y.aux_sym_7565 b))))
  refine ⟨?_, ?_, ?_, ?_⟩
  · have : IsZariskiLocalAtSource @LocallyOfFiniteType.{0} :=
      HasRingHomProperty.instIsZariskiLocalAtSource (P := @LocallyOfFiniteType.{0})
        (Q := RingHom.FiniteType)
    refine IsZariskiLocalAtSource.of_openCover 𝒰 fun b => ?_
    change LocallyOfFiniteType (ι b ≫ f)
    rw [(hι b).2.1, HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    exact RingHom.finiteType_algebraMap.mpr
      (Algebra.FiniteType.adjoin_of_finite (Set.finite_range _))
  · have := 𝒰.compactSpace
    infer_instance
  · exact IsReduced.of_openCover _ 𝒰
  · exact ⟨(ι 0).base (Classical.arbitrary _)⟩

theorem of_scheme_lem_509 {Y : AuxNs400 k K} {X X' : Scheme.{0}} {f : X ⟶ Spec (CommRingCat.of k)}
    (g : X' ⟶ X) [IsIso g] (h : AuxNs1843 Y f) : AuxNs1843 Y (g ≫ f) := by
  obtain ⟨ι, η, hι, hcov, hiff⟩ := h
  have : ∀ b, IsOpenImmersion (ι b) := fun b => (hι b).1
  have hgi : ∀ y, (inv g).base (g.base y) = y := fun y => by
    simpa using Scheme.hom_inv_apply (asIso g) y
  have hinj : Function.Injective (inv g).base := fun a a' e => by
    simpa [← Scheme.Hom.comp_apply] using congrArg g.base e
  refine ⟨fun b => ι b ≫ inv g, η ≫ inv g, fun b => ⟨by dsimp only; infer_instance, ?_, ?_⟩,
    fun x => ?_, fun b c q => ?_⟩
  · simp [(hι b).2.1]
  · rw [← Category.assoc, (hι b).2.2]
  · obtain ⟨b, q, hq⟩ := hcov (g.base x)
    exact ⟨b, q, by simp only [Scheme.Hom.comp_base, TopCat.comp_app, hq, hgi]⟩
  · rw [← hiff b c q]
    simp only [Scheme.Hom.comp_base, TopCat.comp_app]
    exact ⟨fun ⟨q', e⟩ => ⟨q', hinj e⟩, fun ⟨q', e⟩ => ⟨q', by rw [e]; rfl⟩⟩

end SchemeRingHomNs2

theorem aux_lem_4239
    (resolution : ∃ R : AuxNs6572.schemeDef_214.{0}, AuxNs6572.schemeDef_160 R) :
    auxDef_10565 := by
  intro hS hB k K _ _ _ _ ⟨Y₀⟩
  obtain ⟨R, hR⟩ := resolution
  obtain ⟨X, f, h_step_50514⟩ := hS k K Y₀
  obtain ⟨h₁, h₂, h₃, h₄⟩ := SchemeRingHomNs2.nonempty_of_scheme_lem_6 h_step_50514
  obtain ⟨aux_sym_4595, -, hiso, -, -, -⟩ := hR k X f
  obtain ⟨p, hp⟩ := (f.dense_smoothLocus_of_perfectField).nonempty
  have htop : Nonempty (R k X f).top :=
    ⟨(Scheme.Opens.ι _).base ((inv ((R k X f).auxDef_109 ∣_ f.smoothLocus)).base ⟨p, hp⟩)⟩
  have key : ∀ i, i ≤ (R k X f).length →
      ∃ Y : AuxNs400 k K, AuxNs1843 Y ((R k X f).aux_sym_535 i ≫ f) := by
    intro i
    induction i with
    | zero =>
      intro _
      have hd : (R k X f).aux_decl_44 (Nat.zero_le 0) = 𝟙 _ := by
        rw [AuxNs6572.AuxStruct71.aux_decl_44, show (homOfLE (Nat.zero_le 0)).op = 𝟙 (Opposite.op 0) from
          Subsingleton.elim _ _, CategoryTheory.Functor.map_id]
      have : IsIso ((R k X f).aux_sym_535 0) := by
        rw [AuxNs6572.AuxStruct71.aux_sym_535, hd]
        infer_instance
      exact ⟨Y₀, SchemeRingHomNs2.of_scheme_lem_509 _ h_step_50514⟩
    | succ i ih =>
      intro hi
      obtain ⟨h_step_24135, h_step_23325⟩ := ih (Nat.le_of_succ_le hi)
      have aux_sym_8036 : Nonempty ((R k X f).auxDef_136 (i + 1)) := ⟨((R k X f).aux_decl_44 hi).base htop.some⟩
      obtain ⟨Y', hY'⟩ := hB k K h_step_24135 _ _ _ ((R k X f).aux_sym_1013 i) ((R k X f).center i) h_step_23325
        ((R k X f).fld_1324 i hi) aux_sym_8036
      refine ⟨Y', ?_⟩
      rw [← (R k X f).aux_eq_lem_4611 (Nat.le_succ i), Category.assoc]
      exact hY'
  obtain ⟨Y, hY⟩ := key _ le_rfl
  refine ⟨Y, fun b => ?_⟩
  obtain ⟨ι, _, hι, _, _⟩ := hY
  have := (hι b).1
  have : Smooth ((R k X f).aux_sym_535 (R k X f).length ≫ f) := aux_sym_4595
  have hs : Smooth (ι b ≫ (R k X f).aux_sym_535 (R k X f).length ≫ f) := inferInstance
  rw [(hι b).2.1, HasRingHomProperty.Spec_iff (P := @Smooth)] at hs
  exact RingHom.smooth_algebraMap.mp hs

end aux_sym_5167.AuxNs5459
