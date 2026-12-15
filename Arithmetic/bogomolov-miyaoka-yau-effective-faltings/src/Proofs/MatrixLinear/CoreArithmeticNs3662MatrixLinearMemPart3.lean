import Proofs.ArtinGalois.CoreArithmeticNs3662MatrixLinear1382

namespace Arithmetic2.CoreArithmeticNs3662

open scoped Classical

variable {k F : Type} [Field k] [Field F] [Algebra k F] [MatrixLinearNs232 k F]

private theorem matrix_linear_mem_lem_2536 (hI : ArtinGaloisStruct230) (hM : ArtinGaloisStruct316) {D E : SchemesCurvesNs8 k F} {a b : F}
    (ha : a ∈ matrixDef_200 k D) (hb : b ∈ matrixDef_200 k E) : a * b ∈ matrixDef_200 k (D + E) := by
  rw [hI k F] at ha hb ⊢
  intro P
  rw [Finsupp.add_apply, neg_add]
  exact P.matrix_linear_le_lem_176 hM (ha P) (hb P)

private noncomputable def matrixLinearDef_912 (B : SchemesCurvesNs8 k F) (s t : F) : (matrixDef_200 k B × matrixDef_200 k B) →ₗ[k] F :=
  (LinearMap.mulLeft k s).comp ((matrixDef_200 k B).subtype.comp (LinearMap.fst k _ _)) +
    (LinearMap.mulLeft k t).comp ((matrixDef_200 k B).subtype.comp (LinearMap.snd k _ _))

omit [MatrixLinearNs232 k F] in
private theorem matrix_linear_eq_lem_6642 (B : SchemesCurvesNs8 k F) (s t : F) (p : matrixDef_200 k B × matrixDef_200 k B) :
    matrixLinearDef_912 B s t p = s * p.1 + t * p.2 := rfl

private noncomputable def matrixLinearDef_858 (hI : ArtinGaloisStruct230) (hM : ArtinGaloisStruct316) {A B : SchemesCurvesNs8 k F} {s t : F}
    (hs : s ∈ matrixDef_200 k A) (ht : t ∈ matrixDef_200 k A) : matrixDef_200 k (B - A) →ₗ[k] matrixDef_200 k B × matrixDef_200 k B :=
  LinearMap.prod
    (LinearMap.codRestrict (matrixDef_200 k B) ((LinearMap.mulLeft k t).comp (matrixDef_200 k (B - A)).subtype)
      fun w => by
        have h := matrix_linear_mem_lem_2536 hI hM ht w.2
        rwa [add_sub_cancel] at h)
    (LinearMap.codRestrict (matrixDef_200 k B) (-(LinearMap.mulLeft k s).comp (matrixDef_200 k (B - A)).subtype)
      fun w => by
        have h := matrix_linear_mem_lem_2536 hI hM hs w.2
        rw [add_sub_cancel] at h
        exact neg_mem h)

private theorem matrix_linear_eq_lem_2236 (hP : ArtinGaloisStruct368) (hL : FinrankStruct84) (hN : ArtinGaloisStruct602) (hI : ArtinGaloisStruct230)
    (hF : ArtinGaloisStruct182) (hM : ArtinGaloisStruct316) {A B : SchemesCurvesNs8 k F} {s t : F} (hs : s ∈ matrixDef_200 k A)
    (ht : t ∈ matrixDef_200 k A) (hs0 : s ≠ 0) (matrix_linear_exists_lem_1318 : t ≠ 0)
    (hst : ∀ P : Place k F, P.nat_deg_exists_lem s + A P = 0 ∨ P.nat_deg_exists_lem t + A P = 0)
    (IsPolyCoeffNatDegLePred6 : 2 * (genus k F : ℤ) - 2 < (B - A).deg_ne_lem) :
    LinearMap.range (matrixLinearDef_912 B s t) = matrixDef_200 k (A + B) := by
  have := hF k F B
  have := hF k F (B - A)
  have := hF k F (A + B)
  have hA : 0 ≤ A.deg_ne_lem := by
    by_contra h
    have hbot := hN k F A (by omega)
    rw [hbot, Submodule.mem_bot] at hs
    exact hs0 hs
  have hBA := SchemesCurvesNs8.tot_deg_le_of_mvpoly_poly_lem_258 B A
  have hAB := SchemesCurvesNs8.witt_subspace_le_lem_1044 A B
  have h_le_hyp_2858 := hL k F B (by omega)
  have h_eq_hyp_408 := hL k F (B - A) IsPolyCoeffNatDegLePred6
  have h_nat_deg_eq_hyp_22 := hL k F (A + B) (by omega)
  have hle : LinearMap.range (matrixLinearDef_912 B s t) ≤ matrixDef_200 k (A + B) := by
    rintro _ ⟨p, rfl⟩
    rw [matrix_linear_eq_lem_6642]
    exact add_mem (matrix_linear_mem_lem_2536 hI hM hs p.1.2) (matrix_linear_mem_lem_2536 hI hM ht p.2.2)
  have det_exists_lem_30 : LinearMap.ker (matrixLinearDef_912 B s t) =
      LinearMap.range (matrixLinearDef_858 (B := B) hI hM hs ht) := by
    ext p
    constructor
    · intro hp
      rw [LinearMap.mem_ker, matrix_linear_eq_lem_6642] at hp
      obtain ⟨w, hw, h1, h2⟩ := hP k F A B s t p.1 p.2 hs ht hs0 matrix_linear_exists_lem_1318 hst p.1.2 p.2.2 hp
      refine ⟨⟨w, hw⟩, ?_⟩
      ext
      · exact h1.symm
      · exact h2.symm
    · rintro ⟨w, rfl⟩
      rw [LinearMap.mem_ker, matrix_linear_eq_lem_6642]
      show s * (t * (w : F)) + t * (-(s * (w : F))) = 0
      ring
  have hinj : Function.Injective (matrixLinearDef_858 (B := B) hI hM hs ht) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro w hw
    have h := congrArg (fun p : matrixDef_200 k B × matrixDef_200 k B => (p.1 : F)) hw
    change t * (w : F) = 0 at h
    exact Subtype.ext ((mul_eq_zero.mp h).resolve_left matrix_linear_exists_lem_1318)
  have hrn := LinearMap.finrank_range_add_finrank_ker (matrixLinearDef_912 B s t)
  rw [det_exists_lem_30, LinearMap.finrank_range_of_inj hinj, Module.finrank_prod] at hrn
  apply Submodule.eq_of_le_of_finrank_eq hle
  have h_finrank_hyp_52 : (Module.finrank k (LinearMap.range (matrixLinearDef_912 B s t)) : ℤ) +
      Module.finrank k (matrixDef_200 k (B - A)) = Module.finrank k (matrixDef_200 k B) + Module.finrank k (matrixDef_200 k B) := by
    exact_mod_cast hrn
  have h : (Module.finrank k (LinearMap.range (matrixLinearDef_912 B s t)) : ℤ) =
      Module.finrank k (matrixDef_200 k (A + B)) := by omega
  exact_mod_cast h

theorem matrix_linear_eq_lem_9012 : IsArtinGaloisEqPred2190 := by
  intro hP _ hL hN hI hF hM _ k F _ _ _ _ A B s t hs ht hs0 matrix_linear_exists_lem_1318 hst IsPolyCoeffNatDegLePred6 f hf
  rw [← matrix_linear_eq_lem_2236 hP hL hN hI hF hM hs ht hs0 matrix_linear_exists_lem_1318 hst IsPolyCoeffNatDegLePred6] at hf
  obtain ⟨p, rfl⟩ := hf
  exact ⟨p.1, p.1.2, p.2, p.2.2, rfl⟩

end Arithmetic2.CoreArithmeticNs3662
