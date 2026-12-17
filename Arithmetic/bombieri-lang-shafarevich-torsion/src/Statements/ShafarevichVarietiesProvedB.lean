import Statements.ShafarevichVarieties
import Proofs.General.AuxLemmas518

namespace ShafarevichVarietiesProofB

theorem aux_eq_lem_11606 :
    @ShafarevichVarieties.SmoothHypersurfaces.subst = @_root_.aux_sym_4033.subst ∧
    @ShafarevichVarieties.SmoothHypersurfaces.EffectiveCase.cond = @_root_.aux_sym_4033.AuxNs954.aux_decl_449 ∧
    @ShafarevichVarieties.BirationalTypes.Regular = @_root_.GT.AuxNs315 ∧
    @ShafarevichVarieties.BirationalTypes.GeneralType = @_root_.GT.auxDef_13048 ∧
    @ShafarevichVarieties.ProjectiveVarieties.IsSaturated = @_root_.aux_sym_7646.aux_sym_305 ∧
    @ShafarevichVarieties.ProjectiveVarieties.tangent = @_root_.aux_sym_7646.aux_decl_207 ∧
    @ShafarevichVarieties.ProjectiveVarieties.move = @_root_.aux_sym_7646.move ∧
    @ShafarevichVarieties.ProjectiveVarieties.BirationalCase.IsFunctionField = @_root_.aux_sym_7646.BirationalCaseInternal.auxDef_3164 ∧
    @ShafarevichVarieties.ProjectiveVarieties.BirationalCase.Birational = @_root_.aux_sym_7646.BirationalCaseInternal.AuxNs164 ∧
    @ShafarevichVarieties.ProjectiveVarieties.FieldCase.Smooth = @_root_.aux_sym_7646.FieldCaseInternal.auxDef_101 ∧
    @ShafarevichVarieties.ProjectiveVarieties.FieldCase.GoodOutside = @_root_.aux_sym_7646.FieldCaseInternal.GoodOutsideInternal ∧
    @ShafarevichVarieties.ProjectiveVarieties.GeneralTypeCase.Local = @_root_.aux_sym_7646.GeneralTypeCaseInternal.aux_sym_141 ∧
    @ShafarevichVarieties.ProjectiveVarieties.GeneralTypeCase.SameModel = @_root_.aux_sym_7646.GeneralTypeCaseInternal.SameModelInternal ∧
    @ShafarevichVarieties.ProjectiveVarieties.GeneralTypeCase.Generate = @_root_.aux_sym_7646.GeneralTypeCaseInternal.auxDef_5462 ∧
    @ShafarevichVarieties.ProjectiveVarieties.GeneralTypeCase.Isomorphic = @_root_.aux_sym_7646.GeneralTypeCaseInternal.AuxNs6453 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem aux_sym_710 {N : ℕ} {A : Type} [CommRing A] (n : ℕ) (I : Ideal (MvPolynomial (Fin N) A)) :
    ShafarevichVarieties.ProjectiveVarieties.SmoothCase.IsSmooth n I ↔ _root_.aux_sym_7646.SmoothCaseInternal.aux_decl_873 n I :=
  ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩

theorem iff_of_mvpoly_ideal_lem_9 {N : ℕ} {K : Type} [Field K] (n d : ℕ) (I : Ideal (MvPolynomial (Fin N) K)) :
    ShafarevichVarieties.ProjectiveVarieties.FieldCase.IsGeneral n d I ↔ _root_.aux_sym_7646.FieldCaseInternal.IsGeneralInternal n d I :=
  and_congr (aux_sym_710 n I) Iff.rfl

theorem iff_of_mvpoly_ideal_lem_2 {N : ℕ} {K : Type} [Field K] (n d : ℕ) (I : Ideal (MvPolynomial (Fin N) K)) :
    ShafarevichVarieties.ProjectiveVarieties.GeneralTypeCase.IsCanonicallyPolarised n d I ↔ _root_.aux_sym_7646.GeneralTypeCaseInternal.IsCanonicallyPolarisedInternal n d I :=
  and_congr (aux_sym_710 n I) Iff.rfl

theorem iff_of_mvpoly_ideal_lem_8 {N : ℕ} {K : Type} [Field K] (d : ℕ) (I : Ideal (MvPolynomial (Fin N) K)) :
    ShafarevichVarieties.ProjectiveVarieties.GeneralTypeCase.IsMinimalSurface d I ↔ _root_.aux_sym_7646.GeneralTypeCaseInternal.IsMinimalSurfaceInternal d I :=
  and_congr (iff_of_mvpoly_ideal_lem_9 2 d I) Iff.rfl

theorem iff_of_mvpoly_ideal_lem_7 {N : ℕ} {K : Type} [Field K] (n d : ℕ) (I : Ideal (MvPolynomial (Fin N) K)) :
    ShafarevichVarieties.ProjectiveVarieties.GeneralTypeCase.IsRigid n d I ↔ _root_.aux_sym_7646.GeneralTypeCaseInternal.auxDef_12003 n d I :=
  or_congr (iff_of_mvpoly_ideal_lem_2 n d I) (and_congr Iff.rfl (iff_of_mvpoly_ideal_lem_8 d I))

theorem aux_iff_lem_2073 : ShafarevichVarieties.ProjectiveVarieties.GeneralCase.General ↔ _root_.aux_sym_7646.GeneralCaseInternal.AuxNs1889 := by
  constructor
  · rintro ⟨G, hG, h⟩
    refine ⟨G, hG, fun N n d K _ _ S κ hκ => ?_⟩
    obtain ⟨h1, ⟨T, hT, h2⟩, T', hT', h3⟩ := h N n d K S κ hκ
    exact ⟨fun I hI => h1 I ((iff_of_mvpoly_ideal_lem_9 n d I).2 hI), ⟨T, hT, fun I hI => h2 I ((iff_of_mvpoly_ideal_lem_9 n d I).2 hI)⟩,
      T', hT', fun I hI => h3 I ((iff_of_mvpoly_ideal_lem_7 n d I).2 hI)⟩
  · rintro ⟨G, hG, h⟩
    refine ⟨G, hG, fun N n d K _ _ S κ hκ => ?_⟩
    obtain ⟨h1, ⟨T, hT, h2⟩, T', hT', h3⟩ := h N n d K S κ hκ
    exact ⟨fun I hI => h1 I ((iff_of_mvpoly_ideal_lem_9 n d I).1 hI), ⟨T, hT, fun I hI => h2 I ((iff_of_mvpoly_ideal_lem_9 n d I).1 hI)⟩,
      T', hT', fun I hI => h3 I ((iff_of_mvpoly_ideal_lem_7 n d I).1 hI)⟩

theorem iff : ShafarevichVarieties.Varieties ↔ (type_of% @GeneralVarietyBounds.general_varieties) :=
  aux_iff_lem_2073

theorem aux_sym_8590 : ShafarevichVarieties.Varieties :=
  iff.2 GeneralVarietyBounds.general_varieties

end ShafarevichVarietiesProofB
