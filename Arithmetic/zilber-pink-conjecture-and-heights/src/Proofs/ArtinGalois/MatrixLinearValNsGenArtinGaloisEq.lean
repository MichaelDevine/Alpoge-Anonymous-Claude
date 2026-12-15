import Mathlib
import Proofs.MatrixLinear.MatrixLinearValNsValArtinGaloisNs3068
import Proofs.ArtinGalois.ArtinGaloisConvNsConvArtinGalois942
import Proofs.CoreArithmetic.MCoreArithmeticEqPart5
import Proofs.MatrixLinear.MatrixLinearLocNsLocMatrixLinearLe
import Proofs.PolynomialRings.GCoeffSumMem
import Proofs.PolynomialRings.MTotDegLe
import Proofs.PolynomialRings.EDerivSuppMemMvpoly

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AbelianHeightsNs446.M.MatrixLinearValNs

open MvPolynomial AbelianHeightsNs446 AbelianHeightsNs446.M AbelianHeightsNs446.E AbelianHeightsNs446.G IntermediateField AbelianHeightsNs446.M.MatrixLinearNs1122

noncomputable section

section MatrixLinearNs708
variable {MvpolyPolyStruct378 : Type} [Field MvpolyPolyStruct378] [CharZero MvpolyPolyStruct378] (z : ℕ) (η : Fin 10 → MvpolyPolyStruct378)

theorem artin_galois_eq_zero_lem_748 {j : Fin 10} (hj : j.val + 1 < z) : η j ∈ IsMvpolyPolyAbsLtPred2 z η :=
  IntermediateField.subset_adjoin _ _ ⟨j, hj, rfl⟩

theorem artin_galois_eq_zero_lem_150 (d : Derivation ℚ MvpolyPolyStruct378 MvpolyPolyStruct378)
    (hS : ∀ j : Fin 10, j.val + 1 < z → d (η j) = 0) : ∀ x ∈ IsMvpolyPolyAbsLtPred2 z η, d x = 0 := by
  intro x hx
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx => obtain ⟨j, hj, rfl⟩ := hx; exact hS j hj
  | algebraMap c => exact d.map_algebraMap c
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | inv x _ hx => rw [Derivation.leibniz_inv, hx, smul_zero]
  | mul x y _ _ hx hy => rw [Derivation.leibniz, hx, hy, smul_zero, smul_zero, add_zero]

theorem artin_galois_mem_lem_86 (d : Derivation ℚ MvpolyPolyStruct378 MvpolyPolyStruct378)
    (hS : ∀ j : Fin 10, j.val + 1 < z → d (η j) ∈ IsMvpolyPolyAbsLtPred2 z η) : ∀ x ∈ IsMvpolyPolyAbsLtPred2 z η, d x ∈ IsMvpolyPolyAbsLtPred2 z η := by
  intro x hx
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx => obtain ⟨j, hj, rfl⟩ := hx; exact hS j hj
  | algebraMap c => rw [d.map_algebraMap]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | inv x hx' hx =>
    rw [Derivation.leibniz_inv, smul_eq_mul]
    exact mul_mem (neg_mem (pow_mem (inv_mem hx') 2)) hx
  | mul x y hx' hy' hx hy =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (mul_mem hx' hy) (mul_mem hy' hx)

theorem artin_galois_eq_lem_3404 (d : Derivation ℚ MvpolyPolyStruct378 MvpolyPolyStruct378) (hk : ∀ x ∈ IsMvpolyPolyAbsLtPred2 z η, d x = 0) :
    ∃ mvpoly_poly_det_exists_lem_2 : Derivation (IsMvpolyPolyAbsLtPred2 z η) MvpolyPolyStruct378 MvpolyPolyStruct378, ⇑mvpoly_poly_det_exists_lem_2 = ⇑d := by
  let L : MvpolyPolyStruct378 →ₗ[IsMvpolyPolyAbsLtPred2 z η] MvpolyPolyStruct378 :=
    { toFun := d
      map_add' := d.map_add
      map_smul' := fun c x => by
        rw [Algebra.smul_def, Derivation.leibniz, smul_eq_mul, smul_eq_mul, RingHom.id_apply,
          Algebra.smul_def]
        have : d (algebraMap (IsMvpolyPolyAbsLtPred2 z η) MvpolyPolyStruct378 c) = 0 := hk _ c.2
        rw [this, mul_zero, add_zero] }
  exact ⟨Derivation.mk' L fun a b => d.leibniz a b, rfl⟩

theorem artin_galois_prop_lem_2590 (w : Fin 10) (d : Derivation ℚ MvpolyPolyStruct378 MvpolyPolyStruct378) (hk : ∀ x ∈ IsMvpolyPolyAbsLtPred2 z η, d x ∈ IsMvpolyPolyAbsLtPred2 z η)
    (hσ : d (η w) ∈ IsMvpolyPolyAbsLtPred2 z η) : IsWittSubspacePropPred22 (κ := IsMvpolyPolyAbsLtPred2 z η) (η w) (d.restrictScalars ℤ) := by
  intro p
  refine ⟨∑ j ∈ Finset.range (p.natDegree + 1),
    (Polynomial.C ⟨d (p.coeff j), hk _ (p.coeff j).2⟩ * Polynomial.X ^ j +
      Polynomial.C (p.coeff j * (j : IsMvpolyPolyAbsLtPred2 z η) * ⟨d (η w), hσ⟩) * Polynomial.X ^ (j - 1)), ?_⟩
  rw [Polynomial.aeval_eq_sum_range, map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Derivation.coe_restrictScalars, Algebra.smul_def, Derivation.leibniz, Derivation.leibniz_pow,
    map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X_pow, map_natCast,
    Algebra.algebraMap_self, RingHom.id_apply, IntermediateField.algebraMap_apply]
  rw [show (algebraMap ℕ MvpolyPolyStruct378) j = (j : MvpolyPolyStruct378) from rfl]
  ring

theorem artin_galois_eq_lem_2084 (w : Fin 10) (hw : w.val + 1 = z) :
    (IntermediateField.adjoin (IsMvpolyPolyAbsLtPred2 z η) {η w}).restrictScalars ℚ = polynomialRingsDef_314 z η := by
  refine (IntermediateField.adjoin_adjoin_left ℚ (η '' {i : Fin 10 | i.val + 1 < z}) {η w}).trans ?_
  rw [polynomialRingsDef_314]
  congr 1
  ext x
  simp only [Set.mem_union, Set.mem_image, Set.mem_setOf_eq, Set.mem_singleton_iff, IsAbsLtPred4]
  constructor
  · rintro (⟨j, hj, rfl⟩ | rfl)
    · exact ⟨j, by omega, rfl⟩
    · exact ⟨w, by omega, rfl⟩
  · rintro ⟨j, hj, rfl⟩
    by_cases h : j.val + 1 < z
    · exact Or.inl ⟨j, h, rfl⟩
    · right; congr 1; ext; omega

omit [CharZero MvpolyPolyStruct378] in
theorem artin_galois_prop_lem_1538 (nu : AddValuation MvpolyPolyStruct378 (WithTop ℤ)) (e : ℕ) (d : Derivation ℤ MvpolyPolyStruct378 MvpolyPolyStruct378)
    (h : ∀ f : MvpolyPolyStruct378, nu f ≤ nu (d f) + ((e : ℤ) : WithTop ℤ)) :
    ∀ (k : ℤ) (f : MvpolyPolyStruct378), ArtinGaloisNs3068 nu k f → ArtinGaloisNs3068 nu (k - e) (d f) := by
  intro k f hf
  unfold ArtinGaloisNs3068 at *
  have h1 := le_trans hf (h f)
  cases artin_galois_eq_lem_6832 : nu (d f) with
  | top => exact le_top
  | coe b =>
    rw [artin_galois_eq_lem_6832, ← WithTop.coe_add] at h1
    have : k ≤ b + e := by exact_mod_cast h1
    exact_mod_cast (show k - e ≤ b by omega)

end MatrixLinearNs708

section Gen
variable {MvpolyPolyStruct378 : Type} [Field MvpolyPolyStruct378] [CharZero MvpolyPolyStruct378]

theorem abs_le_lem_494 {k : ℤ} {x : WithTop ℤ} (h : ((k : ℤ) : WithTop ℤ) < x) : ((k + 1 : ℤ) : WithTop ℤ) ≤ x := by
  cases x with
  | top => exact le_top
  | coe b => have : k < b := by exact_mod_cast h
             exact_mod_cast (show k + 1 ≤ b by omega)

theorem artin_galois_prop_lem_1634 {z : ℕ} {η : Fin 10 → MvpolyPolyStruct378} {σ : MvpolyPolyStruct378} (nu : AddValuation MvpolyPolyStruct378 (WithTop ℤ)) (π : MvpolyPolyStruct378)
    (h_step_hyp_10226 : IsWittSubspacePropPred56 (κ := IsMvpolyPolyAbsLtPred2 z η) σ nu π) : ∀ c : ℚ, c ≠ 0 → nu (algebraMap ℚ MvpolyPolyStruct378 c) = 0 := by
  intro c hc
  have := h_step_hyp_10226.1 (algebraMap ℚ (IsMvpolyPolyAbsLtPred2 z η) c) (by simpa using hc)
  rwa [← IsScalarTower.algebraMap_apply] at this

theorem artin_galois_prop_of_mvpoly_poly_lem_180 {F : Type} [Field F] [CharZero F] {z δ : ℕ} {ξ : Fin 10 → F}
    {m : Fin 10 → MvPolynomial (Fin 10) ℤ} {η : Fin 10 → MvpolyPolyStruct378} (hG : IsMvpolyPolyPropPred194 z δ ξ m η) (w : Fin 10)
    (hw : w.val + 1 = z) (nu : AddValuation MvpolyPolyStruct378 (WithTop ℤ)) (π : MvpolyPolyStruct378)
    (h_step_hyp_10226 : IsWittSubspacePropPred56 (κ := IsMvpolyPolyAbsLtPred2 z η) (η w) nu π) (p : MvPolynomial (Fin 10) ℤ) :
    ArtinGaloisNs3068 nu 0 (aeval η p) := by
  have hQ := artin_galois_prop_lem_1634 nu π h_step_hyp_10226
  have hs : ∀ x ∈ polynomialRingsDef_806 z η, 0 ≤ nu x := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨j, hj, rfl⟩ := hx
      by_cases h : j.val + 1 < z
      · exact AbelianHeightsNs446.G.MatrixLinearLocNs.matrix_linear_le_lem_1146 nu h_step_hyp_10226.1 ⟨η j, artin_galois_eq_zero_lem_748 z η h⟩
      · have : j = w := Fin.ext (by simp [IsAbsLtPred4] at hj; omega)
        subst this; exact h_step_hyp_10226.2.1
    | algebraMap c => exact AbelianHeightsNs446.G.MatrixLinearLocNs.matrix_linear_le_lem_1146 nu hQ c
    | add x y _ _ hx hy => exact le_trans (le_min hx hy) (nu.map_add x y)
    | mul x y _ _ hx hy => rw [nu.map_mul]; exact add_nonneg hx hy
  have hη : ∀ i, ArtinGaloisNs3068 nu 0 (η i) := fun i => by
    simpa [ArtinGaloisNs3068] using AbelianHeightsNs446.G.MatrixLinearLocNs.matrix_linear_le_lem_28 nu (polynomialRingsDef_806 z η) hs (hG.2.2.1 i)
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C, show algebraMap ℤ MvpolyPolyStruct378 a = algebraMap ℚ MvpolyPolyStruct378 (a : ℚ) by simp]
    exact matrix_linear_eq_zero_lem_38 nu hQ _
  | add p q hp hq => rw [map_add]; exact matrix_linear_eq_lem_11100 nu hp hq
  | mul_X p n hp => rw [map_mul, aeval_X]; simpa using matrix_linear_le_lem_176 nu hp (hη n)

theorem transfer {F : Type} [Field F] [CharZero F] {z δ : ℕ} {ξ : Fin 10 → F}
    {m : Fin 10 → MvPolynomial (Fin 10) ℤ} {η : Fin 10 → MvpolyPolyStruct378} (hG : IsMvpolyPolyPropPred194 z δ ξ m η)
    (G : MvPolynomial (Fin 10) ℤ) (h : aeval η G = 0) : aeval ξ G = 0 := by
  have := hG.2.2.2.2.2.2 (map (algebraMap ℤ ℚ) G)
  rw [aeval_map_algebraMap, aeval_map_algebraMap] at this
  exact this h

theorem witt_subspace_eq_lem_14 (p : LinearRecurrenceStruct16 ℤ) : map (algebraMap ℤ ℚ) (D ℤ p) = D ℚ (map (algebraMap ℤ ℚ) p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    have h1 : D ℤ (C a : LinearRecurrenceStruct16 ℤ) = 0 := by
      rw [show (C a : LinearRecurrenceStruct16 ℤ) = algebraMap ℤ (LinearRecurrenceStruct16 ℤ) a from rfl, Derivation.map_algebraMap]
    have h2 : D ℚ (C (algebraMap ℤ ℚ a) : LinearRecurrenceStruct16 ℚ) = 0 := by
      rw [show (C (algebraMap ℤ ℚ a) : LinearRecurrenceStruct16 ℚ) = algebraMap ℚ (LinearRecurrenceStruct16 ℚ) (algebraMap ℤ ℚ a) from rfl,
        Derivation.map_algebraMap]
    rw [h1, map_zero, map_C, h2]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, map_add]
  | mul_X p n hp =>
    have hX : map (algebraMap ℤ ℚ) (D ℤ (X n)) = D ℚ (X n) := by
      fin_cases n <;> simp [matrix_linear_eq_lem_10974]
    rw [Derivation.leibniz, map_add, map_mul, map_X, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, map_mul, map_mul, hX, hp, map_X]

theorem artin_galois_eq_lem_10028 (y : Fin 5 → MvpolyPolyStruct378) (j : ℕ) (i : Fin 5) :
    aeval y ((D ℤ)^[j] (X i)) = aeval y ((D ℚ)^[j] (X i)) := by
  have : ∀ p : LinearRecurrenceStruct16 ℤ, map (algebraMap ℤ ℚ) ((D ℤ)^[j] p) = (D ℚ)^[j] (map (algebraMap ℤ ℚ) p) := by
    induction j with
    | zero => intro p; rfl
    | succ j ih => intro p; rw [Function.iterate_succ_apply', witt_subspace_eq_lem_14, ih, Function.iterate_succ_apply']
  rw [← aeval_map_algebraMap ℚ, this, map_X]

theorem mvpoly_poly_sum_mem_lem_26 (lam : Fin 10 → MvPolynomial (Fin 10) ℤ) (η : Fin 10 → MvpolyPolyStruct378) (μ : ℕ) (i : Fin 5) :
    aeval η (bind₁ lam (mvpolyPolySumDef_6 μ i)) / (μ.factorial : MvpolyPolyStruct378) =
      mvpolyPolyMvpolyDef_294 lam η i - ev (mvpolyPolyMvpolyDef_70 lam η) (mvpolyPolyMvpolyDef_136 lam η) μ (matrixAbsDef_14 (X i)) := by
  have hf : (μ.factorial : MvpolyPolyStruct378) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [div_eq_iff hf]
  simp only [mvpolyPolySumDef_6, ev, matrixAbsDef_14, map_sub, map_mul, map_sum, map_pow, map_natCast, mvpolyPolyDef_1216, mvpolyPolyDef_290,
    bind₁_X_right, PowerSeries.coeff_mk, map_smul, aeval_bind₁, aeval_X, mvpolyPolyMvpolyDef_294, mvpolyPolyMvpolyDef_70, mvpolyPolyMvpolyDef_136]
  rw [sub_mul, Finset.sum_mul]
  congr 1
  · ring
  · refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j.factorial ∣ μ.factorial :=
      Nat.factorial_dvd_factorial (by simpa [Nat.lt_succ_iff] using hj)
    have core_arithmetic_lt_lem_364 : (j.factorial : MvpolyPolyStruct378) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [Nat.cast_div hj' core_arithmetic_lt_lem_364, artin_galois_eq_lem_10028, Algebra.smul_def, map_inv₀, map_natCast]
    field_simp
    rw [mul_comm]; rfl

theorem deriv_sum_eq_of_mvpoly_poly_lem_142 (d : Derivation ℚ MvpolyPolyStruct378 MvpolyPolyStruct378) (η : Fin 10 → MvpolyPolyStruct378) (p : MvPolynomial (Fin 10) ℤ) :
    d (aeval η p) = ∑ j, aeval η (pderiv j p) * d (η j) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C, show algebraMap ℤ MvpolyPolyStruct378 a = algebraMap ℚ MvpolyPolyStruct378 (a : ℚ) by simp, d.map_algebraMap]
    simp
  | add p q hp hq => simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p n hp =>
    rw [map_mul, aeval_X, Derivation.leibniz, hp, smul_eq_mul, smul_eq_mul]
    simp only [Derivation.leibniz, pderiv_X, map_add, map_mul, smul_eq_mul, aeval_X, add_mul,
      Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    · rw [Finset.sum_eq_single n]
      · simp
      · intro b _ hb; simp [hb]
      · simp
    · exact Finset.sum_congr rfl fun j _ => by ring

end Gen

section Main
open AbelianHeightsNs446.M.PolynomialRingsNs1690

theorem artin_galois_prop_lem_1410 (h_step_hyp_17346 : AbelianHeightsNs446.E.MvpolyPolyTotDegStruct34) (h_step_hyp_13202 : AbelianHeightsNs446.E.MvpolyPolyStruct368) (h_step_hyp_7818 : AbelianHeightsNs446.E.MvpolyPolyStruct22) (h_step_hyp_46154 : AbelianHeightsNs446.M.MvpolyPolyStruct414) :
    AbelianHeightsNs446.M.MatrixLinearNs228 := by
  intro F _ _ y q h_tendsto_hyp_40 h_card_hyp_48 polynomial_rings_le_lem_1402 z δ ξ lam mu m hδ hz hSt MvpolyPolyStruct378 _ _ η d h_eq_hyp_2758 hr0 h_sum_hyp_218 w hw h_deg_hyp_22 i hi n n'
    hn hn' core_arithmetic_le_lem_1142 nu π h_step_hyp_10226 h_le_hyp_1062
  by_contra H
  push_neg at H
  set Y := mvpolyPolyMvpolyDef_70 lam η with h_tot_deg_le_hyp_96
  set Q := mvpolyPolyMvpolyDef_294 lam η with h_step_hyp_19510
  have hQ := artin_galois_prop_lem_1634 nu π h_step_hyp_10226
  have hO := artin_galois_prop_of_mvpoly_poly_lem_180 h_eq_hyp_2758 w hw nu π h_step_hyp_10226
  have hy : ∀ j, ArtinGaloisNs3068 nu 0 (Y j) := fun j => hO _
  have hq : ∀ j, ArtinGaloisNs3068 nu 0 (Q j) := fun j => hO _
  have hr : ∀ Z : Fin 5 → MvpolyPolyStruct378, aeval Z (abelianHeightsDef_526 ℤ) = 0 → 2 * Z 0 * (Z 0 - 1) * Z 1 = 1 := by
    intro Z h; simp [abelianHeightsDef_526, abelianHeightsDef_498, abelianHeightsDef_204] at h; linear_combination h
  have h_step_hyp_59334 := hr Y hr0.1
  have hrq := hr Q hr0.2
  have coeff_ne_zero_of_val_lem : ∀ Z : Fin 5 → MvpolyPolyStruct378, 2 * Z 0 * (Z 0 - 1) * Z 1 = 1 → Z 0 ≠ 0 ∧ Z 0 ≠ 1 := by
    intro Z IsConvexMeasureExistsPred82
    exact ⟨fun h => by rw [h] at IsConvexMeasureExistsPred82; simp at IsConvexMeasureExistsPred82, fun h => by rw [h] at IsConvexMeasureExistsPred82; simp at IsConvexMeasureExistsPred82⟩
  have ht : ArtinGaloisNs3068 nu 1 (Q 0 - Y 0) := by
    have h0 : ((0 : ℤ) : WithTop ℤ) < nu (Q 0 - Y 0) := h_le_hyp_1062
    have := abs_le_lem_494 h0
    simpa [ArtinGaloisNs3068] using this
  have hg : ∀ j ∈ ({2, 3, 4} : Finset (Fin 5)),
      ArtinGaloisNs3068 nu ((polynomialRingsDef_702 δ : ℕ) + 1) (ev Y (Q 0 - Y 0) (polynomialRingsDef_702 δ) (matrixAbsDef_14 (X j)) - Q j) := by
    intro j hj
    have h1 := H j hj
    rw [mvpoly_poly_sum_mem_lem_26] at h1
    have h3 := matrix_linear_eq_lem_9004 nu (abs_le_lem_494 (k := ((polynomialRingsDef_702 δ : ℕ) : ℤ)) (by exact_mod_cast h1))
    rw [neg_sub] at h3
    exact h3
  have hwz : w.val < z := by omega
  have h_le_hyp_5788 : ∀ x ∈ IsMvpolyPolyAbsLtPred2 z η, d w x = 0 := artin_galois_eq_zero_lem_150 z η (d w) fun j hj => by
    rw [h_sum_hyp_218 w hwz j (by omega), if_neg (fun h => by subst h; omega)]
  obtain ⟨mvpoly_poly_det_exists_lem_2, h_diff_on_diff_hyp_6⟩ := artin_galois_eq_lem_3404 z η (d w) h_le_hyp_5788
  have hσ1 : d w (η w) = 1 := by rw [h_sum_hyp_218 w hwz w hwz, if_pos rfl]
  have matrix_linear_mem_lem_1702 : Transcendental (IsMvpolyPolyAbsLtPred2 z η) (η w) :=
    AbelianHeightsNs446.M.ArtinGaloisConvNs.artin_galois_prop_lem_942 mvpoly_poly_det_exists_lem_2 (by rw [h_diff_on_diff_hyp_6, hσ1]; exact one_ne_zero)
  have matrix_linear_exists_of_surj_lem := artin_galois_eq_lem_2084 z η w hw
  have hfin : FiniteDimensional (IntermediateField.adjoin (IsMvpolyPolyAbsLtPred2 z η) {η w}) MvpolyPolyStruct378 := by
    have h := h_eq_hyp_2758.2.2.2.2.1; rw [← matrix_linear_exists_of_surj_lem] at h; exact h
  have hrank : Module.finrank (IntermediateField.adjoin (IsMvpolyPolyAbsLtPred2 z η) {η w}) MvpolyPolyStruct378 ≤ rho δ := by
    have h := h_eq_hyp_2758.2.2.2.2.2.1; rw [← matrix_linear_exists_of_surj_lem] at h; exact h
  set e := Module.finrank (IntermediateField.adjoin (IsMvpolyPolyAbsLtPred2 z η) {η w}) MvpolyPolyStruct378
  have supp_coeff_le_of_mvpoly_poly_lem_80 : ∀ j : Fin 10, j.val < z → ∀ (k : ℤ) (f : MvpolyPolyStruct378), ArtinGaloisNs3068 nu k f → ArtinGaloisNs3068 nu (k - e) (d j f) := by
    intro j hj
    have hgen : ∀ l : Fin 10, l.val + 1 < z → d j (η l) ∈ IsMvpolyPolyAbsLtPred2 z η := fun l hl => by
      rw [h_sum_hyp_218 j hj l (by omega)]; split_ifs
      · exact one_mem _
      · exact zero_mem _
    have hσ : d j (η w) ∈ IsMvpolyPolyAbsLtPred2 z η := by
      rw [h_sum_hyp_218 j hj w hwz]; split_ifs
      · exact one_mem _
      · exact zero_mem _
    exact artin_galois_prop_lem_1538 nu e ((d j).restrictScalars ℤ)
      (AbelianHeightsNs446.G.matrix_linear_eq_lem_13714 (IsMvpolyPolyAbsLtPred2 z η) MvpolyPolyStruct378 (η w) matrix_linear_mem_lem_1702 hfin nu π h_step_hyp_10226 _
        (artin_galois_prop_lem_2590 z η w (d j) (artin_galois_mem_lem_86 z η (d j) hgen) hσ))
  have val_fld_5152 : ∀ (Z : Fin 5 → F) (IsCoreArithmeticExistsPred526 : Fin 5 → Fin 10), (∀ j, aeval ξ (lam (IsCoreArithmeticExistsPred526 j)) = Z j) →
      aeval Z (MatrixLinearNs90 ℤ) ≠ 0 → aeval η (bind₁ (fun j => lam (IsCoreArithmeticExistsPred526 j)) (MatrixLinearNs90 ℤ)) ≠ 0 := by
    intro Z IsCoreArithmeticExistsPred526 IsConvexMeasureExistsPred82 h_step_hyp_11710 h0
    apply h_step_hyp_11710
    have := transfer h_eq_hyp_2758 _ h0
    rw [aeval_bind₁] at this
    have hf : (fun j => aeval ξ (lam (IsCoreArithmeticExistsPred526 j))) = Z := funext IsConvexMeasureExistsPred82
    rwa [hf] at this
  have h_step_hyp_14078 : ∀ j, aeval ξ (lam (Fin.castAdd 5 j)) = y j := fun j => by rw [hSt.2.2.1]; exact Fin.append_left y q j
  have h_step_hyp_58618 : ∀ j, aeval ξ (lam (Fin.natAdd 5 j)) = q j := fun j => by
    rw [hSt.2.2.1]; exact Fin.append_right y q j
  have h_eq_hyp_9746 := val_fld_5152 y (Fin.castAdd 5) h_step_hyp_14078 h_tendsto_hyp_40.2
  have h_eq_hyp_5884 := val_fld_5152 q (Fin.natAdd 5) h_step_hyp_58618 h_card_hyp_48.2
  have h_step_hyp_50728 : aeval Y (MatrixLinearNs90 ℤ) ≠ 0 := by rw [aeval_bind₁] at h_eq_hyp_9746; exact h_eq_hyp_9746
  have h_step_hyp_59602 : aeval Q (MatrixLinearNs90 ℤ) ≠ 0 := by rw [aeval_bind₁] at h_eq_hyp_5884; exact h_eq_hyp_5884
  have htne : Q 0 - Y 0 ≠ 0 := by
    intro h0; apply polynomial_rings_le_lem_1402
    have := transfer h_eq_hyp_2758 (lam (Fin.natAdd 5 (0 : Fin 5)) - lam (Fin.castAdd 5 (0 : Fin 5))) (by rw [map_sub]; exact h0)
    rw [map_sub, h_step_hyp_14078, h_step_hyp_58618] at this; exact this
  have hΔ : aeval η (CoreArithmeticNs182 z m) ≠ 0 := by
    intro h0
    have := transfer h_eq_hyp_2758 _ h0
    simp only [CoreArithmeticNs182, map_prod] at this
    obtain ⟨j, hj, hj0⟩ := Finset.prod_eq_zero_iff.1 this
    exact (hSt.2.2.2.2 j (by simpa [IsPolynomialRingsLePred120] using hj)).2 hj0
  have h_step_hyp_24928 : sumDef_606 z lam m η ≠ 0 := mul_ne_zero (mul_ne_zero hΔ h_step_hyp_50728) h_step_hyp_59602
  obtain ⟨matrixLinearDef_216, hnl, -⟩ := AbelianHeightsNs446.M.polynomial_rings_eq_lem_3500 MvpolyPolyStruct378 (d w) Y h_step_hyp_50728
  have hC := h_step_hyp_13202 F MvpolyPolyStruct378 z δ ξ lam mu m η (by omega) hSt.2.1 hSt.2.2.2.1 h_eq_hyp_2758 h_step_hyp_24928
  have val_exists_lem_66 : ∀ k φ ψ, φ ∈ MatrixLinearNs718 z δ lam m η k → ψ ∈ MatrixLinearNs718 z δ lam m η k → φ + ψ ∈ MatrixLinearNs718 z δ lam m η k :=
    fun k φ ψ h1 h2 => ((hC.1 k).2 φ ψ h1 h2).1
  have h_mem_hyp_148 : ∀ k φ, φ ∈ MatrixLinearNs718 z δ lam m η k → -φ ∈ MatrixLinearNs718 z δ lam m η k :=
    fun k φ h => ((hC.1 k).2 φ φ h h).2
  have artin_galois_finite_of_inj_lem_4 : ∀ k φ ψ, φ ∈ MatrixLinearNs718 z δ lam m η k → ψ ∈ MatrixLinearNs718 z δ lam m η k → φ - ψ ∈ MatrixLinearNs718 z δ lam m η k :=
    fun k φ ψ h1 h2 => by rw [sub_eq_add_neg]; exact val_exists_lem_66 k _ _ h1 (h_mem_hyp_148 k _ h2)
  have h_step_hyp_24586 : ∀ k, (0 : MvpolyPolyStruct378) ∈ MatrixLinearNs718 z δ lam m η k := fun k => (hC.1 k).1
  have polynomial_rings_le_lem_676 : ∀ k k' φ, k ≤ k' → φ ∈ MatrixLinearNs718 z δ lam m η k → φ ∈ MatrixLinearNs718 z δ lam m η k' :=
    fun k k' φ h hφ => hC.2.2.1 k k' h hφ
  have matrix_linear_le_lem_816 : ∀ k k' k'' φ ψ, φ ∈ MatrixLinearNs718 z δ lam m η k → ψ ∈ MatrixLinearNs718 z δ lam m η k' → k + k' ≤ k'' →
      φ * ψ ∈ MatrixLinearNs718 z δ lam m η k'' := fun k k' k'' φ ψ h1 h2 h3 => polynomial_rings_le_lem_676 _ _ _ h3 (hC.2.1 k k' φ ψ h1 h2)
  have h_mem_hyp_2208 : ∀ k φ, φ ∈ MatrixLinearNs718 z δ lam m η k → mvpoly_poly_det_exists_lem_2 φ ∈ MatrixLinearNs718 z δ lam m η (k + 2) := fun k φ h => by
    rw [h_diff_on_diff_hyp_6]; exact hC.2.2.2 (d w) w hwz (h_sum_hyp_218 w hwz) k φ h
  have h_step_hyp_50016 : ∀ (c : ℚ) k, algebraMap ℚ MvpolyPolyStruct378 c ∈ MatrixLinearNs718 z δ lam m η k := fun c k =>
    polynomial_rings_le_lem_676 0 k _ (Nat.zero_le _) ⟨C c, by simp, by simp⟩
  have h_le_hyp_9244 : ∀ j, (lam j).totalDegree ≤ 1 := fun j => (hSt.2.1.1 j).1.totalDegree_le
  have h_tot_deg_le_hyp_58 : (MatrixLinearNs90 ℤ).totalDegree ≤ 3 := by
    unfold MatrixLinearNs90 abelianHeightsDef_854 abelianHeightsDef_766; exact le_trans (tot_deg_le_of_mvpoly_poly_lem_84 (sum_prod_exists_lem_10 3 (mvpoly_poly_tot_deg_le_lem _)) (sum_prod_exists_lem_10 2 (mvpoly_poly_tot_deg_le_lem _))) (by norm_num)
  have h_tot_deg_le_hyp_74 : (CoreArithmeticNs182 z m).totalDegree ≤ 10 * δ := by
    refine (totalDegree_finsetProd _ _).trans ?_
    refine le_trans (Finset.sum_le_sum fun j hj =>
      ((AbelianHeightsNs446.E.PolynomialRingsDerivNs.deriv_tot_deg_le_of_mvpoly_poly_lem_30 j (m j)).trans (Nat.sub_le _ _)).trans
        (hSt.2.2.2.1 j (by simpa [IsPolynomialRingsLePred120] using hj)).2.1) ?_
    rw [Finset.sum_const, smul_eq_mul]
    exact Nat.mul_le_mul_right _ ((Finset.card_le_univ _).trans (by simp))
  have hby : (bind₁ (fun j => lam (Fin.castAdd 5 j)) (MatrixLinearNs90 ℤ)).totalDegree ≤ 3 :=
    (tot_deg_le_of_mvpoly_poly_lem_18 _ (fun j => h_le_hyp_9244 _) _).trans h_tot_deg_le_hyp_58
  have hbq : (bind₁ (fun j => lam (Fin.natAdd 5 j)) (MatrixLinearNs90 ℤ)).totalDegree ≤ 3 :=
    (tot_deg_le_of_mvpoly_poly_lem_18 _ (fun j => h_le_hyp_9244 _) _).trans h_tot_deg_le_hyp_58
  set h_eq_hyp_5102 := CoreArithmeticNs182 z m * bind₁ (fun j => lam (Fin.castAdd 5 j)) (MatrixLinearNs90 ℤ) *
    bind₁ (fun j => lam (Fin.natAdd 5 j)) (MatrixLinearNs90 ℤ) with h_step_hyp_8942
  have h_step_hyp_24156 : aeval η h_eq_hyp_5102 = sumDef_606 z lam m η := by
    simp only [h_step_hyp_8942, map_mul, aeval_bind₁, sumDef_606]; rfl
  have h_tot_deg_le_hyp_38 : h_eq_hyp_5102.totalDegree ≤ 10 * δ + 6 := (combinatorics_graph_prop_of_mvpoly_poly_lem_126 (combinatorics_graph_prop_of_mvpoly_poly_lem_126 h_tot_deg_le_hyp_74 hby) hbq).trans (by omega)
  have fint : ∀ p : MvPolynomial (Fin 10) ℤ, p.totalDegree ≤ 19 * δ → aeval η p ∈ MatrixLinearNs718 z δ lam m η 1 := by
    intro p hp
    refine ⟨map (algebraMap ℤ ℚ) (p * h_eq_hyp_5102), (tot_deg_le_of_mvpoly_poly_lem_164 _ _).trans ((combinatorics_graph_prop_of_mvpoly_poly_lem_126 hp h_tot_deg_le_hyp_38).trans (by omega)), ?_⟩
    rw [aeval_map_algebraMap, map_mul, h_step_hyp_24156, pow_one, mul_div_assoc, div_self h_step_hyp_24928, mul_one]
  have h_le_hyp_11368 : Y 1 ∈ MatrixLinearNs718 z δ lam m η 1 := fint _ ((h_le_hyp_9244 _).trans (by omega))
  have h_step_hyp_9322 : Q 1 ∈ MatrixLinearNs718 z δ lam m η 1 := fint _ ((h_le_hyp_9244 _).trans (by omega))
  have core_arithmetic_eq_lem_1284 : Q 0 - Y 0 ∈ MatrixLinearNs718 z δ lam m η 1 := by
    have := fint (lam (Fin.natAdd 5 (0 : Fin 5)) - lam (Fin.castAdd 5 (0 : Fin 5))) ((tot_deg_le_of_mvpoly_poly_lem_84 (h_le_hyp_9244 _) (h_le_hyp_9244 _)).trans (by omega))
    rwa [map_sub] at this
  have h_step_hyp_39176 : aeval Q (MatrixLinearNs90 ℤ) ∈ MatrixLinearNs718 z δ lam m η 1 := by
    have := fint _ (hbq.trans (by omega)); rwa [aeval_bind₁] at this
  choose G hG using h_step_hyp_17346 F MvpolyPolyStruct378 z δ ξ m η (d w) w (by omega) hSt.2.2.2.1 h_eq_hyp_2758 hΔ hwz (h_sum_hyp_218 w hwz)
  have diff_deriv_eq_lem_12 : ∀ p : MvPolynomial (Fin 10) ℤ, p.totalDegree ≤ 1 → mvpoly_poly_det_exists_lem_2 (aeval η p) ∈ MatrixLinearNs718 z δ lam m η 1 := by
    intro p hp
    refine ⟨(∑ j, map (algebraMap ℤ ℚ) (pderiv j p) * G j) *
      map (algebraMap ℤ ℚ) (bind₁ (fun j => lam (Fin.castAdd 5 j)) (MatrixLinearNs90 ℤ) *
        bind₁ (fun j => lam (Fin.natAdd 5 j)) (MatrixLinearNs90 ℤ)), ?_, ?_⟩
    · refine (combinatorics_graph_prop_of_mvpoly_poly_lem_126 ((totalDegree_finsetSum _ _).trans (Finset.sup_le fun j _ =>
        combinatorics_graph_prop_of_mvpoly_poly_lem_126 ((tot_deg_le_of_mvpoly_poly_lem_164 _ _).trans ((AbelianHeightsNs446.E.PolynomialRingsDerivNs.deriv_tot_deg_le_of_mvpoly_poly_lem_30 j p).trans (Nat.sub_le _ _)))
          (hG j).1)) ((tot_deg_le_of_mvpoly_poly_lem_164 _ _).trans (combinatorics_graph_prop_of_mvpoly_poly_lem_126 hby hbq))).trans ?_
      nlinarith
    · rw [pow_one, eq_div_iff h_step_hyp_24928, ← h_step_hyp_24156, h_diff_on_diff_hyp_6, deriv_sum_eq_of_mvpoly_poly_lem_142]
      simp only [h_step_hyp_8942, map_mul, map_sum, aeval_map_algebraMap, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← (hG j).2]; ring
  have h_step_hyp_29730 : mvpoly_poly_det_exists_lem_2 (Y 0) ∈ MatrixLinearNs718 z δ lam m η 1 := diff_deriv_eq_lem_12 _ (h_le_hyp_9244 _)
  have h_step_hyp_10896 : mvpoly_poly_det_exists_lem_2 (Q 0) ∈ MatrixLinearNs718 z δ lam m η 1 := diff_deriv_eq_lem_12 _ (h_le_hyp_9244 _)
  have hBK : ∀ Z : Fin 5 → MvpolyPolyStruct378, 2 * Z 0 * (Z 0 - 1) * Z 1 = 1 → Z 1 ∈ MatrixLinearNs718 z δ lam m η 1 →
      ∀ a b, matrixDef_876 (Z 0) a b ∈ MatrixLinearNs718 z δ lam m η 1 := by
    intro Z IsConvexMeasureExistsPred82 val_fld_588 a b
    rw [← matrix_linear_eq_lem_2758 nu hQ IsConvexMeasureExistsPred82]
    have hc : Z 1 * Z 0 * (Z 0 - 1) = 1 / 2 := by linear_combination IsConvexMeasureExistsPred82 / 2
    have h2 : (2 : MvpolyPolyStruct378) ∈ MatrixLinearNs718 z δ lam m η 0 := by simpa using h_step_hyp_50016 2 0
    have hh : (2⁻¹ : MvpolyPolyStruct378) ∈ MatrixLinearNs718 z δ lam m η 1 := by simpa using h_step_hyp_50016 2⁻¹ 1
    have h1 : (1 : MvpolyPolyStruct378) ∈ MatrixLinearNs718 z δ lam m η 1 := by simpa using h_step_hyp_50016 1 1
    fin_cases a <;> fin_cases b <;> simp [matrixDef_280, matrixDef_336, abelianHeightsDef_204, abelianHeightsDef_244, abelianHeightsDef_498, hc] <;>
      (first | exact h_step_hyp_24586 1 | exact val_fld_588 | exact h_mem_hyp_148 1 _ hh | exact h_mem_hyp_148 1 _ h1 |
        exact matrix_linear_le_lem_816 0 1 1 _ _ h2 val_fld_588 (by norm_num))
  have h_step_hyp_22250 := hBK Y h_step_hyp_59334 h_le_hyp_11368
  have h_step_hyp_25968 := hBK Q hrq h_step_hyp_9322
  have hnab : ∀ Z : Fin 5 → MvpolyPolyStruct378, (∀ a b, matrixDef_876 (Z 0) a b ∈ MatrixLinearNs718 z δ lam m η 1) → mvpoly_poly_det_exists_lem_2 (Z 0) ∈ MatrixLinearNs718 z δ lam m η 1 →
      ∀ k (v : Fin 3 → MvpolyPolyStruct378), (∀ r, v r ∈ MatrixLinearNs718 z δ lam m η k) → ∀ r, matrixDef_160 mvpoly_poly_det_exists_lem_2 (Z 0) v r ∈ MatrixLinearNs718 z δ lam m η (k + 2) := by
    intro Z hB core_arithmetic_exists_lem_828 k v core_arithmetic_eq_lem_15176 r
    simp only [matrixDef_160, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    refine artin_galois_finite_of_inj_lem_4 _ _ _ (h_mem_hyp_2208 k _ (core_arithmetic_eq_lem_15176 r)) (matrix_linear_le_lem_816 1 (k + 1) _ _ _ core_arithmetic_exists_lem_828 (val_exists_lem_66 _ _ _ (val_exists_lem_66 _ _ _
      (matrix_linear_le_lem_816 1 k _ _ _ (hB r 0) (core_arithmetic_eq_lem_15176 0) (by omega)) (matrix_linear_le_lem_816 1 k _ _ _ (hB r 1) (core_arithmetic_eq_lem_15176 1) (by omega)))
      (matrix_linear_le_lem_816 1 k _ _ _ (hB r 2) (core_arithmetic_eq_lem_15176 2) (by omega))) (by omega))
  have h_step_hyp_52292 : ∀ (M : Matrix (Fin 3) (Fin 3) MvpolyPolyStruct378) (linear_recurrence_eq_lem_476 linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500 : ℕ), (∀ a, M a 0 ∈ MatrixLinearNs718 z δ lam m η linear_recurrence_eq_lem_476) →
      (∀ a, M a 1 ∈ MatrixLinearNs718 z δ lam m η linear_recurrence_eq_lem_486) → (∀ a, M a 2 ∈ MatrixLinearNs718 z δ lam m η linear_recurrence_eq_lem_500) →
      M.det ∈ MatrixLinearNs718 z δ lam m η (linear_recurrence_eq_lem_476 + linear_recurrence_eq_lem_486 + linear_recurrence_eq_lem_500) := by
    intro M linear_recurrence_eq_lem_476 linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500 h0 h1 h2
    have matrix_linear_le_lem_2088 : ∀ (x y u : MvpolyPolyStruct378) (matrixLinearDef_800 coreArithmeticDef_352 IsNormNormLePred : ℕ), x ∈ MatrixLinearNs718 z δ lam m η matrixLinearDef_800 → y ∈ MatrixLinearNs718 z δ lam m η coreArithmeticDef_352 →
        u ∈ MatrixLinearNs718 z δ lam m η IsNormNormLePred → matrixLinearDef_800 + coreArithmeticDef_352 + IsNormNormLePred = linear_recurrence_eq_lem_476 + linear_recurrence_eq_lem_486 + linear_recurrence_eq_lem_500 → x * y * u ∈ MatrixLinearNs718 z δ lam m η (linear_recurrence_eq_lem_476 + linear_recurrence_eq_lem_486 + linear_recurrence_eq_lem_500) :=
      fun x y u matrixLinearDef_800 coreArithmeticDef_352 IsNormNormLePred hx hy hu he => matrix_linear_le_lem_816 (matrixLinearDef_800 + coreArithmeticDef_352) IsNormNormLePred _ _ _ (matrix_linear_le_lem_816 matrixLinearDef_800 coreArithmeticDef_352 _ _ _ hx hy le_rfl) hu (by omega)
    rw [Matrix.det_fin_three]
    refine artin_galois_finite_of_inj_lem_4 _ _ _ (val_exists_lem_66 _ _ _ (val_exists_lem_66 _ _ _ (artin_galois_finite_of_inj_lem_4 _ _ _ (artin_galois_finite_of_inj_lem_4 _ _ _ ?_ ?_) ?_) ?_) ?_) ?_
    · exact matrix_linear_le_lem_2088 _ _ _ linear_recurrence_eq_lem_476 linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500 (h0 0) (h1 1) (h2 2) rfl
    · exact matrix_linear_le_lem_2088 _ _ _ linear_recurrence_eq_lem_476 linear_recurrence_eq_lem_500 linear_recurrence_eq_lem_486 (h0 0) (h2 1) (h1 2) (by omega)
    · exact matrix_linear_le_lem_2088 _ _ _ linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_476 linear_recurrence_eq_lem_500 (h1 0) (h0 1) (h2 2) (by omega)
    · exact matrix_linear_le_lem_2088 _ _ _ linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500 linear_recurrence_eq_lem_476 (h1 0) (h2 1) (h0 2) (by omega)
    · exact matrix_linear_le_lem_2088 _ _ _ linear_recurrence_eq_lem_500 linear_recurrence_eq_lem_476 linear_recurrence_eq_lem_486 (h2 0) (h0 1) (h1 2) (by omega)
    · exact matrix_linear_le_lem_2088 _ _ _ linear_recurrence_eq_lem_500 linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_476 (h2 0) (h1 1) (h0 2) (by omega)
  have h_le_hyp_8008 := h_step_hyp_46154 F (mvpolyPolyDef_302 y q) z δ ξ lam mu m MvpolyPolyStruct378 η (d i) i hδ hSt h_eq_hyp_2758 h_step_hyp_24928 hi (h_sum_hyp_218 i hi)
  have h_ne_zero_hyp_980 : ∀ r, n r ∈ MatrixLinearNs718 z δ lam m η 1 := h_le_hyp_8008.1 n hn
  have h_step_hyp_23760 : ∀ r, n' r ∈ MatrixLinearNs718 z δ lam m η 1 := h_le_hyp_8008.2 n' hn'
  have c1 := hnab Y h_step_hyp_22250 h_step_hyp_29730 1 n h_ne_zero_hyp_980
  have c2 := hnab Y h_step_hyp_22250 h_step_hyp_29730 _ _ c1
  have matrix_linear_eq_lem_12938 := hnab Y h_step_hyp_22250 h_step_hyp_29730 _ _ c2
  have h_eq_hyp_2988 := hnab Q h_step_hyp_25968 h_step_hyp_10896 1 n' h_step_hyp_23760
  have h_le_hyp_13938 := hnab Q h_step_hyp_25968 h_step_hyp_10896 _ _ h_eq_hyp_2988
  have h_eq_hyp_6766 := hnab Q h_step_hyp_25968 h_step_hyp_10896 _ _ h_le_hyp_13938
  have h_det_mem_hyp_8 : (matrixDef_324 mvpoly_poly_det_exists_lem_2 (Y 0) n).det ∈ MatrixLinearNs718 z δ lam m η 9 :=
    h_step_hyp_52292 _ 1 3 5 (fun a => by simpa [matrixDef_324] using h_ne_zero_hyp_980 a) (fun a => by simpa [matrixDef_324] using c1 a)
      (fun a => by simpa [matrixDef_324] using c2 a)
  have h_step_hyp_54238 : ∀ r, ((matrixDef_324 mvpoly_poly_det_exists_lem_2 (Y 0) n).det • matrixDef_160 mvpoly_poly_det_exists_lem_2 (Q 0) (matrixDef_160 mvpoly_poly_det_exists_lem_2 (Q 0) (matrixDef_160 mvpoly_poly_det_exists_lem_2 (Q 0) n')) -
      (matrixDef_324 mvpoly_poly_det_exists_lem_2 (Q 0) n').mulVec ((matrixDef_324 mvpoly_poly_det_exists_lem_2 (Y 0) n).adjugate.mulVec
        (matrixDef_160 mvpoly_poly_det_exists_lem_2 (Y 0) (matrixDef_160 mvpoly_poly_det_exists_lem_2 (Y 0) (matrixDef_160 mvpoly_poly_det_exists_lem_2 (Y 0) n))))) r ∈ MatrixLinearNs718 z δ lam m η 16 := by
    intro r
    rw [← Matrix.cramer_eq_adjugate_mulVec]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      Matrix.cramer_apply]
    refine artin_galois_finite_of_inj_lem_4 _ _ _ (matrix_linear_le_lem_816 9 7 _ _ _ h_det_mem_hyp_8 (h_eq_hyp_6766 r) le_rfl) (val_exists_lem_66 _ _ _ (val_exists_lem_66 _ _ _ ?_ ?_) ?_)
    · refine matrix_linear_le_lem_816 1 15 _ _ _ (by simpa [matrixDef_324] using h_step_hyp_23760 r) (h_step_hyp_52292 _ 7 3 5 ?_ ?_ ?_) le_rfl <;>
        intro a <;> simp [Matrix.updateCol_apply, matrixDef_324] <;> first | exact matrix_linear_eq_lem_12938 a | exact c1 a | exact c2 a
    · refine matrix_linear_le_lem_816 3 13 _ _ _ (by simpa [matrixDef_324] using h_eq_hyp_2988 r) (h_step_hyp_52292 _ 1 7 5 ?_ ?_ ?_) le_rfl <;>
        intro a <;> simp [Matrix.updateCol_apply, matrixDef_324] <;> first | exact matrix_linear_eq_lem_12938 a | exact h_ne_zero_hyp_980 a | exact c2 a
    · refine matrix_linear_le_lem_816 5 11 _ _ _ (by simpa [matrixDef_324] using h_le_hyp_13938 r) (h_step_hyp_52292 _ 1 3 7 ?_ ?_ ?_) le_rfl <;>
        intro a <;> simp [Matrix.updateCol_apply, matrixDef_324] <;> first | exact matrix_linear_eq_lem_12938 a | exact h_ne_zero_hyp_980 a | exact c1 a
  have hε := h_step_hyp_7818 F MvpolyPolyStruct378 z δ ξ lam mu m η w hw hδ hSt.2.1 hSt.2.2.2.1 h_eq_hyp_2758 h_step_hyp_24928 nu π h_step_hyp_10226
  have h_le_hyp_11598 : ∀ φ (k : ℕ), φ ∈ MatrixLinearNs718 z δ lam m η k → k ≤ 20 → φ ≠ 0 →
      ((-(polynomialRingsDef_666 δ : ℤ) : ℤ) : WithTop ℤ) ≤ nu φ ∧ nu φ ≤ (((polynomialRingsDef_666 δ : ℕ) : ℤ) : WithTop ℤ) :=
    fun φ k h hk coeff_ne_zero_of_val_lem => hε φ (polynomial_rings_le_lem_676 k 20 φ hk h) coeff_ne_zero_of_val_lem
  have hnb : ∀ r, ArtinGaloisNs3068 nu (-((polynomialRingsDef_666 δ : ℕ) : ℤ)) (n r) := by
    intro r
    by_cases h0 : n r = 0
    · rw [h0]; exact matrix_linear_eq_lem_12404 nu _
    · exact (h_le_hyp_11598 _ 1 (h_ne_zero_hyp_980 r) (by norm_num) h0).1
  have h_closed_hyp_32 : MatrixLinearNs708 (η w) mvpoly_poly_det_exists_lem_2 (Y 0) := ⟨matrix_linear_mem_lem_1702, hfin, by rw [h_diff_on_diff_hyp_6]; exact h_deg_hyp_22, (coeff_ne_zero_of_val_lem Y h_step_hyp_59334).1, (coeff_ne_zero_of_val_lem Y h_step_hyp_59334).2⟩
  have h_matrix_det_eq_zero_hyp := AbelianHeightsNs446.M.core_arithmetic_eq_lem_8824 (IsMvpolyPolyAbsLtPred2 z η) MvpolyPolyStruct378 (η w) mvpoly_poly_det_exists_lem_2 (Y 0) h_closed_hyp_32 n core_arithmetic_le_lem_1142
  have h_step_hyp_8416 : aeval Q (MatrixLinearNs90 ℚ) = aeval Q (MatrixLinearNs90 ℤ) := by simp [MatrixLinearNs90, abelianHeightsDef_854, abelianHeightsDef_766]
  have hrk : e ≤ δ ^ 10 := hrank
  have hμ : δ ^ 28 = δ * δ ^ 27 := by ring
  have h_le_hyp_312 : δ ^ 10 ≤ δ ^ 27 := Nat.pow_le_pow_right (by omega) (by norm_num)
  refine matrix_linear_prop_lem_442 nu hQ mvpoly_poly_det_exists_lem_2 π h_step_hyp_10226.2.2 hy hq ht h_step_hyp_59334 hrq (polynomialRingsDef_702 δ) ?_ hg (d i) (d w) h_diff_on_diff_hyp_6.symm e (polynomialRingsDef_666 δ)
    (polynomialRingsDef_666 δ) (polynomialRingsDef_666 δ) (polynomialRingsDef_666 δ) (polynomialRingsDef_666 δ) (supp_coeff_le_of_mvpoly_poly_lem_80 i hi) (supp_coeff_le_of_mvpoly_poly_lem_80 w hwz) n n' matrixLinearDef_216 hn hn' hnl hnb ?_ ?_ h_matrix_det_eq_zero_hyp
    ?_ ?_ ?_ ?_
  · unfold polynomialRingsDef_702; exact le_trans (by omega) (Nat.le_self_pow (by norm_num) δ)
  · rw [h_step_hyp_8416]; exact_mod_cast (h_le_hyp_11598 _ 1 h_step_hyp_39176 (by norm_num) h_step_hyp_59602).2
  · exact_mod_cast (h_le_hyp_11598 _ 1 core_arithmetic_eq_lem_1284 (by norm_num) htne).2
  · exact_mod_cast (h_le_hyp_11598 _ 9 h_det_mem_hyp_8 (by norm_num) h_matrix_det_eq_zero_hyp).2
  · intro r h_poly_hyp_34; exact_mod_cast (h_le_hyp_11598 _ 16 (h_step_hyp_54238 r) (by norm_num) h_poly_hyp_34).2
  · intro Ψ hΨ
    exact AbelianHeightsNs446.M.artin_galois_eq_lem_9748 (IsMvpolyPolyAbsLtPred2 z η) MvpolyPolyStruct378 (η w) mvpoly_poly_det_exists_lem_2 (Y 0) (Q 0) h_closed_hyp_32 (coeff_ne_zero_of_val_lem Q hrq).1 (coeff_ne_zero_of_val_lem Q hrq).2 Ψ hΨ
  · have hA : 1024 * δ ^ 27 ≤ δ ^ 28 := by rw [hμ]; exact Nat.mul_le_mul_right _ hδ
    have hp : 0 < δ ^ 27 := by positivity
    unfold polynomialRingsDef_702 polynomialRingsDef_666; linarith

end Main

end

end AbelianHeightsNs446.M.MatrixLinearValNs
