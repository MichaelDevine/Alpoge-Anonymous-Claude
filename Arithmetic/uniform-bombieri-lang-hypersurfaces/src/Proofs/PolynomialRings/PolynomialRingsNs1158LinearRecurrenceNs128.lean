import Mathlib
import Proofs.PolynomialRings.EPolynomialRingsLe
import Proofs.AbelianHeights.XMvpolyPolyStruct20
import Proofs.PolynomialRings.PolynomialRingsNs1158CoeffEq468

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AbelianHeightsNs446.X.PolynomialRingsNs1158

open Polynomial AbelianHeightsNs446.E

abbrev LinearRecurrenceNs128 (z : ℕ) : Type := {i : Fin 10 // i.val < z}

abbrev MvpolyPolyStruct372 (z : ℕ) : Type := {i : LinearRecurrenceNs128 z // i.1.val + 1 < z}

noncomputable def artinGaloisDef_478 {MvpolyPolyStruct378 : Type} [Field MvpolyPolyStruct378] (z : ℕ) (η : Fin 10 → MvpolyPolyStruct378) :
    MvPolynomial (LinearRecurrenceNs128 z) ℤ →ₐ[ℤ] MvpolyPolyStruct378 :=
  MvPolynomial.aeval fun i => η i.1

noncomputable def PolynomialRingsNs988 (z : ℕ) : Subring (MvPolynomial (LinearRecurrenceNs128 z) ℤ) :=
  (MvPolynomial.rename (R := ℤ) (Subtype.val : MvpolyPolyStruct372 z → LinearRecurrenceNs128 z)).range.toSubring

theorem mvpoly_poly_mem_lem_150 {R MvpolyPolyStruct378 ι' S : Type} [CommRing R] [Field MvpolyPolyStruct378] [Algebra R MvpolyPolyStruct378] [SetLike S MvpolyPolyStruct378]
    [SubringClass S MvpolyPolyStruct378] (T : S)
    (x : ι' → MvpolyPolyStruct378) (hx : ∀ i, x i ∈ T) (p : MvPolynomial ι' R)
    (hC : ∀ r : R, algebraMap R MvpolyPolyStruct378 r ∈ T) : MvPolynomial.aeval x p ∈ T := by
  induction p using MvPolynomial.induction_on with
  | C r => rw [MvPolynomial.aeval_C]; exact hC r
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp => rw [map_mul, MvPolynomial.aeval_X]; exact mul_mem hp (hx i)

theorem inj_prop_lem_194 {MvpolyPolyStruct378 : Type} [Field MvpolyPolyStruct378] [CharZero MvpolyPolyStruct378] (z : ℕ) (η : Fin 10 → MvpolyPolyStruct378)
    (hAI : AlgebraicIndependent ℚ (fun i : LinearRecurrenceNs128 z => η i.1)) : Function.Injective (artinGaloisDef_478 z η) := by
  intro a b hab
  have h1 := (algebraicIndependent_iff_injective_aeval.1 hAI)
  have h2 : ∀ p : MvPolynomial (LinearRecurrenceNs128 z) ℤ,
      artinGaloisDef_478 z η p = MvPolynomial.aeval (fun i : LinearRecurrenceNs128 z => η i.1)
        (MvPolynomial.map (algebraMap ℤ ℚ) p) := fun p => by
    rw [MvPolynomial.aeval_map_algebraMap]; rfl
  rw [h2, h2] at hab
  exact MvPolynomial.map_injective _ (RingHom.injective_int (algebraMap ℤ ℚ)) (h1 hab)

theorem polynomial_rings_mem_lem_150 {MvpolyPolyStruct378 : Type} [Field MvpolyPolyStruct378] [CharZero MvpolyPolyStruct378] (z : ℕ) (η : Fin 10 → MvpolyPolyStruct378) (i : Fin 10)
    (hi : i.val + 1 < z) : η i ∈ IsMvpolyPolyAbsLtPred2 z η :=
  IntermediateField.subset_adjoin ℚ _ ⟨i, hi, rfl⟩

theorem polynomial_rings_mem_of_mvpoly_poly_lem_16 {MvpolyPolyStruct378 : Type} [Field MvpolyPolyStruct378] [CharZero MvpolyPolyStruct378] (z : ℕ) (η : Fin 10 → MvpolyPolyStruct378)
    (w : Fin 10) (hw : w.val + 1 = z) (x : MvPolynomial (LinearRecurrenceNs128 z) ℤ) :
    artinGaloisDef_478 z η x ∈ Algebra.adjoin (IsMvpolyPolyAbsLtPred2 z η) {η w} := by
  refine mvpoly_poly_mem_lem_150 (R := ℤ) (Algebra.adjoin (IsMvpolyPolyAbsLtPred2 z η) {η w}) _ (fun i => ?_) x
    (fun r => by rw [eq_intCast]; exact intCast_mem _ r)
  by_cases hi : i.1.val + 1 < z
  · exact Subalgebra.algebraMap_mem _ (⟨η i.1, polynomial_rings_mem_lem_150 z η i.1 hi⟩ : IsMvpolyPolyAbsLtPred2 z η)
  · have : i.1 = w := Fin.ext (by have := i.2; omega)
    rw [this]; exact Algebra.self_mem_adjoin_singleton _ _

theorem polynomial_rings_mem_of_mvpoly_poly_lem_178 {MvpolyPolyStruct378 : Type} [Field MvpolyPolyStruct378] [CharZero MvpolyPolyStruct378] (z : ℕ) (η : Fin 10 → MvpolyPolyStruct378)
    (d : MvPolynomial (LinearRecurrenceNs128 z) ℤ) (hd : d ∈ PolynomialRingsNs988 z) : artinGaloisDef_478 z η d ∈ IsMvpolyPolyAbsLtPred2 z η := by
  have hd' : d ∈ (MvPolynomial.rename (R := ℤ) (Subtype.val : MvpolyPolyStruct372 z → LinearRecurrenceNs128 z)).range := hd
  obtain ⟨d', rfl⟩ := hd'
  rw [artinGaloisDef_478, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_rename]
  have h1 : ∀ i : MvpolyPolyStruct372 z, ((fun i : LinearRecurrenceNs128 z => η i.1) ∘ Subtype.val) i ∈ IsMvpolyPolyAbsLtPred2 z η :=
    fun i => polynomial_rings_mem_lem_150 z η i.1.1 i.2
  have h2 : ∀ r : ℤ, algebraMap ℤ MvpolyPolyStruct378 r ∈ IsMvpolyPolyAbsLtPred2 z η := fun r => by
    rw [eq_intCast]; exact intCast_mem _ r
  exact mvpoly_poly_mem_lem_150 (R := ℤ) (S := IntermediateField ℚ MvpolyPolyStruct378) (IsMvpolyPolyAbsLtPred2 z η) _ h1 d' h2

def IsAbsExistsPred296 {MvpolyPolyStruct378 : Type} [Field MvpolyPolyStruct378] [CharZero MvpolyPolyStruct378] (z : ℕ) (η : Fin 10 → MvpolyPolyStruct378) : Set MvpolyPolyStruct378 :=
  {k | ∃ d ∈ PolynomialRingsNs988 z, ∃ x ∈ PolynomialRingsNs988 z, artinGaloisDef_478 z η d ≠ 0 ∧ artinGaloisDef_478 z η x = artinGaloisDef_478 z η d * k}

noncomputable def polynomialRingsDef_398 {MvpolyPolyStruct378 : Type} [Field MvpolyPolyStruct378] [CharZero MvpolyPolyStruct378] (z : ℕ) (η : Fin 10 → MvpolyPolyStruct378) :
    IntermediateField ℚ MvpolyPolyStruct378 where
  carrier := IsAbsExistsPred296 z η
  mul_mem' := by
    rintro a b ⟨d1, core_arithmetic_eq_lem_3242, x1, hx1, h_le_hyp_1492, h1⟩ ⟨d2, has_deriv_eq_lem_62, core_arithmetic_le_lem_5742, hx2, h_ne_zero_hyp_670, h2⟩
    refine ⟨d1 * d2, (PolynomialRingsNs988 z).mul_mem core_arithmetic_eq_lem_3242 has_deriv_eq_lem_62, x1 * core_arithmetic_le_lem_5742, (PolynomialRingsNs988 z).mul_mem hx1 hx2, ?_, ?_⟩
    · rw [map_mul]; exact mul_ne_zero h_le_hyp_1492 h_ne_zero_hyp_670
    · rw [map_mul, map_mul, h1, h2]; ring
  one_mem' := ⟨1, (PolynomialRingsNs988 z).one_mem, 1, (PolynomialRingsNs988 z).one_mem, by simp, by simp⟩
  add_mem' := by
    rintro a b ⟨d1, core_arithmetic_eq_lem_3242, x1, hx1, h_le_hyp_1492, h1⟩ ⟨d2, has_deriv_eq_lem_62, core_arithmetic_le_lem_5742, hx2, h_ne_zero_hyp_670, h2⟩
    refine ⟨d1 * d2, (PolynomialRingsNs988 z).mul_mem core_arithmetic_eq_lem_3242 has_deriv_eq_lem_62, x1 * d2 + core_arithmetic_le_lem_5742 * d1,
      (PolynomialRingsNs988 z).add_mem ((PolynomialRingsNs988 z).mul_mem hx1 has_deriv_eq_lem_62) ((PolynomialRingsNs988 z).mul_mem hx2 core_arithmetic_eq_lem_3242), ?_, ?_⟩
    · rw [map_mul]; exact mul_ne_zero h_le_hyp_1492 h_ne_zero_hyp_670
    · rw [map_add, map_mul, map_mul, map_mul, h1, h2]; ring
  zero_mem' := ⟨1, (PolynomialRingsNs988 z).one_mem, 0, (PolynomialRingsNs988 z).zero_mem, by simp, by simp⟩
  algebraMap_mem' := by
    intro r
    refine ⟨(r.den : MvPolynomial (LinearRecurrenceNs128 z) ℤ), natCast_mem (PolynomialRingsNs988 z) _,
      (r.num : MvPolynomial (LinearRecurrenceNs128 z) ℤ), intCast_mem (PolynomialRingsNs988 z) _, ?_, ?_⟩
    · rw [map_natCast]; exact_mod_cast r.den_nz
    · rw [map_natCast, map_intCast, eq_ratCast]
      have hd : (r.den : MvpolyPolyStruct378) ≠ 0 := by exact_mod_cast r.den_nz
      rw [Rat.cast_def]
      field_simp
  inv_mem' := by
    rintro k ⟨d, hd, x, hx, core_arithmetic_exists_lem_828, h⟩
    by_cases hk : k = 0
    · rw [hk, inv_zero]; exact ⟨1, (PolynomialRingsNs988 z).one_mem, 0, (PolynomialRingsNs988 z).zero_mem, by simp, by simp⟩
    · refine ⟨x, hx, d, hd, ?_, ?_⟩
      · rw [h]; exact mul_ne_zero core_arithmetic_exists_lem_828 hk
      · rw [h]; field_simp

theorem polynomial_rings_exists_lem_426 {MvpolyPolyStruct378 : Type} [Field MvpolyPolyStruct378] [CharZero MvpolyPolyStruct378] (z : ℕ) (η : Fin 10 → MvpolyPolyStruct378)
    (k : MvpolyPolyStruct378) (hk : k ∈ IsMvpolyPolyAbsLtPred2 z η) :
    ∃ d ∈ PolynomialRingsNs988 z, ∃ x ∈ PolynomialRingsNs988 z, artinGaloisDef_478 z η d ≠ 0 ∧ artinGaloisDef_478 z η x = artinGaloisDef_478 z η d * k := by
  have hle : IsMvpolyPolyAbsLtPred2 z η ≤ polynomialRingsDef_398 z η := by
    rw [IsMvpolyPolyAbsLtPred2, IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, hi, rfl⟩
    have hi' : i.val + 1 < z := hi
    refine ⟨1, (PolynomialRingsNs988 z).one_mem, MvPolynomial.rename Subtype.val
      (MvPolynomial.X (⟨⟨i, by omega⟩, hi'⟩ : MvpolyPolyStruct372 z)), ⟨_, rfl⟩, by simp, ?_⟩
    simp [artinGaloisDef_478]
  exact hle hk

theorem polynomial_rings_finite_lem_14 {MvpolyPolyStruct378 : Type} [Field MvpolyPolyStruct378] [CharZero MvpolyPolyStruct378] (z : ℕ) (η : Fin 10 → MvpolyPolyStruct378)
    (w : Fin 10) (hw : w.val + 1 = z) (hfin : FiniteDimensional (polynomialRingsDef_314 z η) MvpolyPolyStruct378) :
    FiniteDimensional (IntermediateField.adjoin (IsMvpolyPolyAbsLtPred2 z η) {η w}) MvpolyPolyStruct378 := by
  set E := IntermediateField.adjoin (IsMvpolyPolyAbsLtPred2 z η) {η w}
  have hle : polynomialRingsDef_314 z η ≤ E.restrictScalars ℚ := by
    rw [polynomialRingsDef_314, IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, hi, rfl⟩
    change η i ∈ E
    by_cases hi' : i.val + 1 < z
    · exact E.algebraMap_mem (⟨η i, polynomial_rings_mem_lem_150 z η i hi'⟩ : IsMvpolyPolyAbsLtPred2 z η)
    · have : i = w := Fin.ext (by simp [IsAbsLtPred4] at hi; omega)
      rw [this]; exact IntermediateField.mem_adjoin_simple_self _ _
  let _ := (IntermediateField.inclusion hle).toAlgebra
  have : IsScalarTower (polynomialRingsDef_314 z η) (E.restrictScalars ℚ) MvpolyPolyStruct378 := .of_algebraMap_eq' rfl
  have h2 : FiniteDimensional (E.restrictScalars ℚ) MvpolyPolyStruct378 :=
    Module.Finite.of_restrictScalars_finite (polynomialRingsDef_314 z η) _ MvpolyPolyStruct378
  exact h2


open scoped IntermediateField.algebraAdjoinAdjoin in
theorem polynomial_rings_prop_of_mvpoly_poly_lem_938 {MvpolyPolyStruct378 : Type} [Field MvpolyPolyStruct378] [CharZero MvpolyPolyStruct378] (z : ℕ) (η : Fin 10 → MvpolyPolyStruct378)
    (w : Fin 10) (hw : w.val + 1 = z)
    (hAI : AlgebraicIndependent ℚ (fun i : LinearRecurrenceNs128 z => η i.1))
    (hfin : FiniteDimensional (polynomialRingsDef_314 z η) MvpolyPolyStruct378)
    (P : (MvPolynomial (LinearRecurrenceNs128 z) ℤ)[X]) (hP : Irreducible P) (IsPolyCoeffNatDegLePred6 : 1 ≤ P.natDegree) (φ : MvpolyPolyStruct378)
    (hφ : (P.map (artinGaloisDef_478 z η).toRingHom).eval φ = 0) (N : MvPolynomial (LinearRecurrenceNs128 z) ℤ)
    (hN : ∀ (v : AddValuation MvpolyPolyStruct378 (WithTop ℤ)) (π : MvpolyPolyStruct378),
      AbelianHeightsNs446.G.IsWittSubspacePropPred56 (κ := IsMvpolyPolyAbsLtPred2 z η) (η w) v π → 0 < v (artinGaloisDef_478 z η N) → 0 ≤ v φ) :
    IsPolyExistsPred32 z (MvPolynomial.rename Subtype.val N)
      (MvPolynomial.rename Subtype.val P.leadingCoeff) := by
  classical
  let ι : MvPolynomial (LinearRecurrenceNs128 z) ℤ →+* Algebra.adjoin (IsMvpolyPolyAbsLtPred2 z η) {η w} :=
    (artinGaloisDef_478 z η).toRingHom.codRestrict _ (polynomial_rings_mem_of_mvpoly_poly_lem_16 z η w hw)
  have h_step_hyp_62964 : ∀ x, ((ι x : Algebra.adjoin (IsMvpolyPolyAbsLtPred2 z η) {η w}) : MvpolyPolyStruct378) = artinGaloisDef_478 z η x := fun x => rfl
  have hι : Function.Injective ι := fun a b h =>
    inj_prop_lem_194 z η hAI (by rw [← h_step_hyp_62964, ← h_step_hyp_62964, h])
  have IsConvexMeasureExistsPred82 : ∀ d ∈ (PolynomialRingsNs988 z).toSubmonoid, d ≠ 0 → IsUnit (ι d) := by
    intro d hd core_arithmetic_exists_lem_828
    have hmem := polynomial_rings_mem_of_mvpoly_poly_lem_178 z η d hd
    let k : IsMvpolyPolyAbsLtPred2 z η := ⟨artinGaloisDef_478 z η d, hmem⟩
    have hk : k ≠ 0 := fun h => core_arithmetic_exists_lem_828 (inj_prop_lem_194 z η hAI (by
      rw [map_zero]; exact congrArg Subtype.val h))
    refine isUnit_iff_exists_inv.2 ⟨algebraMap (IsMvpolyPolyAbsLtPred2 z η) _ k⁻¹, ?_⟩
    apply Subtype.ext
    rw [Subalgebra.coe_mul, h_step_hyp_62964, Subalgebra.coe_algebraMap, Subalgebra.coe_one]
    have e : artinGaloisDef_478 z η d = algebraMap (IsMvpolyPolyAbsLtPred2 z η) MvpolyPolyStruct378 k := rfl
    rw [e, ← map_mul, mul_inv_cancel₀ hk, map_one]
  have hlift : ∀ a : Algebra.adjoin (IsMvpolyPolyAbsLtPred2 z η) {η w},
      ∃ d ∈ (PolynomialRingsNs988 z).toSubmonoid, d ≠ 0 ∧ ∃ x, ι x = ι d * a := by
    have key : ∀ p : Polynomial (IsMvpolyPolyAbsLtPred2 z η), ∃ d ∈ PolynomialRingsNs988 z, d ≠ 0 ∧ ∃ x,
        artinGaloisDef_478 z η x = artinGaloisDef_478 z η d * Polynomial.aeval (η w) p := by
      intro p
      induction p using Polynomial.induction_on' with
      | add f g hf hg =>
        obtain ⟨d1, h_step_hyp_42422, core_arithmetic_eq_lem_3242, x1, hx1⟩ := hf
        obtain ⟨d2, h_step_hyp_10320, has_deriv_eq_lem_62, core_arithmetic_le_lem_5742, hx2⟩ := hg
        refine ⟨d1 * d2, (PolynomialRingsNs988 z).mul_mem h_step_hyp_42422 h_step_hyp_10320, mul_ne_zero core_arithmetic_eq_lem_3242 has_deriv_eq_lem_62, x1 * d2 + core_arithmetic_le_lem_5742 * d1, ?_⟩
        rw [map_add, map_mul, map_mul, map_mul, hx1, hx2, map_add]; ring
      | monomial n k =>
        obtain ⟨d, hd, x, hx, core_arithmetic_exists_lem_828, h⟩ := polynomial_rings_exists_lem_426 z η k k.2
        refine ⟨d, hd, fun h0 => core_arithmetic_exists_lem_828 (by rw [h0, map_zero]),
          x * MvPolynomial.X ⟨w, by omega⟩ ^ n, ?_⟩
        rw [map_mul, map_pow, h, Polynomial.aeval_monomial]
        simp only [artinGaloisDef_478, MvPolynomial.aeval_X]
        rw [IntermediateField.algebraMap_apply]
        ring
    rintro ⟨a, ha⟩
    have ha' := ha
    rw [Algebra.adjoin_singleton_eq_range_aeval] at ha'
    obtain ⟨p, hp⟩ := ha'
    obtain ⟨d, hd, core_arithmetic_exists_lem_828, x, hx⟩ := key p
    refine ⟨d, hd, core_arithmetic_exists_lem_828, x, Subtype.ext ?_⟩
    rw [Subalgebra.coe_mul, h_step_hyp_62964, h_step_hyp_62964, hx]
    exact congrArg _ hp
  have hK := polynomial_rings_finite_lem_14 z η w hw hfin
  have hφ' : Polynomial.aeval φ (P.map ι) = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    rw [Polynomial.eval_map] at hφ
    exact hφ
  obtain ⟨x, y, d, h_step_hyp_33460, core_arithmetic_exists_lem_828, hxy⟩ := polynomial_rings_prop_of_inj_lem_34 hK _ rfl ι hι (PolynomialRingsNs988 z).toSubmonoid IsConvexMeasureExistsPred82
    hlift P hP IsPolyCoeffNatDegLePred6 φ hφ' N (fun v π core_arithmetic_eq_lem_15176 h_card_hyp_180 => hN v π core_arithmetic_eq_lem_15176 h_card_hyp_180)
  have h_ne_zero_hyp_400 : ∀ p : MvPolynomial (LinearRecurrenceNs128 z) ℤ, (MvPolynomial.rename Subtype.val p).vars ⊆ IsPolynomialRingsLtPred94 z := by
    intro p i hi
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 (MvPolynomial.vars_rename _ p hi)
    simp [IsPolynomialRingsLtPred94, j.2]
  refine ⟨MvPolynomial.rename Subtype.val x, MvPolynomial.rename Subtype.val y, h_ne_zero_hyp_400 x, h_ne_zero_hyp_400 y, ?_, ?_⟩
  · rw [← map_mul, ← map_mul, ← map_add, hxy]
    exact fun h => core_arithmetic_exists_lem_828 (MvPolynomial.rename_injective _ Subtype.val_injective (by rw [h, map_zero]))
  · rw [← map_mul, ← map_mul, ← map_add, hxy]
    have hd' : d ∈ (MvPolynomial.rename (R := ℤ) (Subtype.val : MvpolyPolyStruct372 z → LinearRecurrenceNs128 z)).range := h_step_hyp_33460
    obtain ⟨d', rfl⟩ := hd'
    rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.rename_rename]
    intro i hi
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 (MvPolynomial.vars_rename _ d' hi)
    simp only [IsPolynomialRingsLtPred94, Finset.mem_filter, Finset.mem_univ, true_and, Function.comp]
    have := j.2; omega

end AbelianHeightsNs446.X.PolynomialRingsNs1158
