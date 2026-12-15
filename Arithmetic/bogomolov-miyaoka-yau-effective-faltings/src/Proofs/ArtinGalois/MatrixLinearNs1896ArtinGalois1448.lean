import Proofs.ArtinGalois.MatrixLinearNs1896DegreeConvexMeasureEq
import Proofs.ArtinGalois.MatrixLinearNs1896ArtinGaloisPred58

noncomputable section

namespace Arithmetic2.Parshin.MatrixLinearNs1896

open Module CoreArithmeticNs3662 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

namespace ArtinGaloisNs1228

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] [MatrixLinearNs232 Ω F] (hC : LinearRecurrenceNs64)

def artinGaloisDef_1448 (E : SchemesCurvesNs8 Ω F) (Z : Finset (Place Ω F)) : matrixDef_200 Ω E →ₗ[Ω] Z → Ω where
  toFun a P := P.1.val ((a : F) * P.1.polynomial_rings_exists_lem_18 ^ E P.1)
  map_add' a b := funext fun P => by
    simp only [Submodule.coe_add, add_mul, Pi.add_apply]
    exact P.1.artin_galois_mem_lem_22 hC.val_eq_lem_308 hC.artinGaloisDef_482 hC.val_fld_270 hC.val_fld_4816 (artin_galois_eq_lem_2166 hC a.2 P.1)
      (artin_galois_eq_lem_2166 hC b.2 P.1)
  map_smul' c a := funext fun P => by
    simp only [Submodule.coe_smul, Algebra.smul_def, mul_assoc, RingHom.id_apply, Pi.smul_apply]
    rw [P.1.artin_galois_mem_lem_24 hC.val_eq_lem_308 hC.artinGaloisDef_482 hC.val_fld_270 hC.val_fld_4816 (P.1.artin_galois_eq_lem_1500 hC.val_fld_270 c)
      (artin_galois_eq_lem_2166 hC a.2 P.1), P.1.val_iff_lem_102 hC.val_eq_lem_308 hC.artinGaloisDef_482 hC.val_fld_270 hC.val_fld_4816]
    simp

include hC in
theorem artin_galois_eq_lem_8386 (P : Place Ω F) {a : F} (ha : a ≠ 0) (n : ℤ) :
    P.nat_deg_exists_lem (a * P.polynomial_rings_exists_lem_18 ^ n) = P.nat_deg_exists_lem a + n := by
  rw [hC.val_eq_lem_308 Ω F P a _ ha (zpow_ne_zero n (P.matrix_linear_ne_zero_lem_230 hC.val_fld_3306)),
    P.artin_galois_eq_zero_lem_668 hC.val_eq_lem_308 (P.matrix_linear_ne_zero_lem_230 hC.val_fld_3306), P.matrix_linear_exists_lem_1188 hC.val_fld_3306, mul_one]

include hC in
theorem artin_galois_iff_lem_208 (P : Place Ω F) (a : F) (n : ℤ) :
    P.suppSumProdDef 1 (a * P.polynomial_rings_exists_lem_18 ^ n) ↔ P.suppSumProdDef (-(n - 1)) a := by
  by_cases ha : a = 0
  · simp [ha, Place.suppSumProdDef]
  have h0 : a * P.polynomial_rings_exists_lem_18 ^ n ≠ 0 :=
    mul_ne_zero ha (zpow_ne_zero n (P.matrix_linear_ne_zero_lem_230 hC.val_fld_3306))
  rw [P.matrix_linear_iff_lem_570 h0, P.matrix_linear_iff_lem_570 ha, artin_galois_eq_lem_8386 hC P ha]
  omega

omit [MatrixLinearNs232 Ω F] in
theorem sum_mem_lem_766 (Z : Finset (Place Ω F)) (Q : Place Ω F) :
    (∑ P ∈ Z, Finsupp.single P 1 : SchemesCurvesNs8 Ω F) Q = if Q ∈ Z then 1 else 0 := by
  rw [Finsupp.finsetSum_apply]
  simp [Finsupp.single_apply]

end ArtinGaloisNs1228

theorem ArtinGaloisNs1228 : IsArtinGaloisEqPred542 := by
  intro hB Ω F _ _ _ _ E Z
  have hC := hB.1
  have := hC.val_fld_3990 Ω F E
  obtain ⟨ev, matrix_linear_eq_of_mvpoly_poly_lem_12⟩ := LinearMap.exists_extend (ArtinGaloisNs1228.artinGaloisDef_1448 hC E Z)
  have zmodDef_48 : ∀ a ∈ matrixDef_200 Ω E, ∀ P : Z, ev a P = P.1.val (a * P.1.polynomial_rings_exists_lem_18 ^ E P) :=
    fun a ha P => by
    have := congrArg (fun g => g ⟨a, ha⟩ P) matrix_linear_eq_of_mvpoly_poly_lem_12
    simpa [ArtinGaloisNs1228.artinGaloisDef_1448] using this
  set D : SchemesCurvesNs8 Ω F := ∑ P ∈ Z, Finsupp.single P 1 with hD
  have IsPolyCoeffNatDegLePred6 : (E - D).deg_ne_lem = E.deg_ne_lem - Z.card := by rw [SchemesCurvesNs8.tot_deg_le_of_mvpoly_poly_lem_258, hD, card_abs_sum_mem_lem_6]
  have det_exists_lem_30 : matrixDef_200 Ω E ⊓ LinearMap.ker ev = matrixDef_200 Ω (E - D) := by
    ext a
    constructor
    · rintro ⟨h_mem_hyp_4078, hk⟩
      have hk : ev a = 0 := hk
      have h_mem_hyp_4078 : a ∈ matrixDef_200 Ω E := h_mem_hyp_4078
      rw [hC.val_fld_2362 Ω F] at h_mem_hyp_4078 ⊢
      intro Q
      rw [Finsupp.sub_apply, hD, ArtinGaloisNs1228.sum_mem_lem_766]
      by_cases hQ : Q ∈ Z
      · rw [if_pos hQ, ← ArtinGaloisNs1228.artin_galois_iff_lem_208 hC]
        have h0 : Q.val (a * Q.polynomial_rings_exists_lem_18 ^ E Q) = 0 := by
          have := congrFun hk ⟨Q, hQ⟩
          rwa [zmodDef_48 a ((hC.val_fld_2362 Ω F E a).mpr h_mem_hyp_4078)] at this
        have := Q.matrix_linear_prop_lem_254 hC.val_fld_4816 (artin_galois_eq_lem_2166 hC ((hC.val_fld_2362 Ω F E a).mpr h_mem_hyp_4078) Q)
        rwa [h0, map_zero, sub_zero] at this
      · rw [if_neg hQ, sub_zero]
        exact h_mem_hyp_4078 Q
    · intro ha
      have h_mem_hyp_4078 : a ∈ matrixDef_200 Ω E := by
        rw [hC.val_fld_2362 Ω F] at ha ⊢
        intro Q
        refine Q.sum_mem_lem_1812 ?_ (ha Q)
        rw [Finsupp.sub_apply, hD, ArtinGaloisNs1228.sum_mem_lem_766]
        split_ifs <;> omega
      refine ⟨h_mem_hyp_4078, ?_⟩
      show ev a = 0
      funext P
      rw [zmodDef_48 a h_mem_hyp_4078 P, Pi.zero_apply]
      apply P.1.matrix_linear_eq_lem_226 hC.val_eq_lem_308 hC.artinGaloisDef_482 hC.val_fld_270 hC.val_fld_4816
      rw [map_zero, sub_zero, ArtinGaloisNs1228.artin_galois_iff_lem_208 hC]
      have := (hC.val_fld_2362 Ω F _ a).mp ha P.1
      rwa [Finsupp.sub_apply, hD, ArtinGaloisNs1228.sum_mem_lem_766, if_pos P.2] at this
  refine ⟨ev, zmodDef_48, det_exists_lem_30, fun h => ?_, IsPolyCoeffNatDegLePred6⟩
  have := hC.val_fld_3990 Ω F (E - D)
  have hE := hC.val_fld_3828 Ω F E (by omega)
  have h_exp_le_hyp_114 := hC.val_fld_3828 Ω F (E - D) (by omega)
  have hrn := LinearMap.finrank_range_add_finrank_ker (ev.domRestrict (matrixDef_200 Ω E))
  rw [LinearMap.range_domRestrict] at hrn
  have hk : Module.finrank Ω (LinearMap.ker (ev.domRestrict (matrixDef_200 Ω E))) =
      Module.finrank Ω (matrixDef_200 Ω (E - D)) := by
    rw [← Submodule.finrank_map_subtype_eq, ← det_exists_lem_30, ← Submodule.map_comap_subtype]
    rfl
  rw [hk] at hrn
  apply Submodule.eq_top_of_finrank_eq
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
  omega

end Arithmetic2.Parshin.MatrixLinearNs1896
