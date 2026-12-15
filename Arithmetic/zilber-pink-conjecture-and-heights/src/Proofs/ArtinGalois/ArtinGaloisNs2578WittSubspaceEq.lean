import Mathlib
import Proofs.AbelianHeights.LRingAbelianHeights726
import Proofs.AbelianHeights.AbelianHeightsRingNsRingMvpolyPolyPrime
import Proofs.ArtinGalois.ArtinGaloisNs2578IntMvpolyPolyNat
import Proofs.CombinatoricsGraph.AbelianHeightsNs202CombinatoricsGraphEq

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AbelianHeightsNs446.L.ArtinGaloisNs2578

open Polynomial IntermediateField WeierstrassCurve.Affine

noncomputable section

theorem witt_subspace_eq_of_mvpoly_poly_lem_66 {R S : Type} [CommRing R] [CommRing S] [Algebra ℚ R] [Algebra ℚ S] (f : R →+* S)
    {ι : Type} (g : ι → R) (G : MvPolynomial ι ℚ) :
    f (MvPolynomial.aeval g G) = MvPolynomial.aeval (f ∘ g) G := by
  induction G using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.aeval_C]
    exact congrFun (congrArg DFunLike.coe (RingHom.ext_rat (f.comp (algebraMap ℚ R)) (algebraMap ℚ S))) a
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p n hp => simp [map_mul, hp]

theorem mvpoly_poly_eq_lem_860 (k : Fin 5) : D ℚ (MvPolynomial.X k) =
    MvPolynomial.map (algebraMap ℤ ℚ) (D ℤ (MvPolynomial.X k)) := by
  fin_cases k <;> simp [D, e, artin_galois_prop_of_ideal_lem_22, abelianHeightsDef_244, abelianHeightsDef_498, abelianHeightsDef_204, abelianHeightsDef_604, abelianHeightsDef_854, abelianHeightsDef_766, MvPolynomial.pderiv_X]

theorem mvpoly_poly_eq_lem_2158 (p : MvPolynomial (Fin 5) ℤ) :
    D ℚ (MvPolynomial.map (algebraMap ℤ ℚ) p) = MvPolynomial.map (algebraMap ℤ ℚ) (D ℤ p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [MvPolynomial.derivation_C]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p n hp =>
    simp only [map_mul, MvPolynomial.map_X, Derivation.leibniz, smul_eq_mul, map_add, hp, mvpoly_poly_eq_lem_860 n]

theorem mvpoly_poly_eq_lem_2362 (j : ℕ) (p : MvPolynomial (Fin 5) ℤ) :
    (D ℚ)^[j] (MvPolynomial.map (algebraMap ℤ ℚ) p) =
      MvPolynomial.map (algebraMap ℤ ℚ) ((D ℤ)^[j] p) := by
  induction j generalizing p with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, mvpoly_poly_eq_lem_2158, ih]

theorem mvpoly_poly_eq_lem_928 {F : Type} [Field F] [CharZero F] (y : Fin 5 → F) (j : ℕ) (i : Fin 5) :
    MvPolynomial.aeval y ((D ℚ)^[j] (MvPolynomial.X i)) =
      MvPolynomial.aeval y ((D ℤ)^[j] (MvPolynomial.X i)) := by
  rw [show (MvPolynomial.X i : LinearRecurrenceStruct16 ℚ) = MvPolynomial.map (algebraMap ℤ ℚ) (MvPolynomial.X i) by simp,
    mvpoly_poly_eq_lem_2362, MvPolynomial.aeval_map_algebraMap]

theorem val_eq_lem_86 {F : Type} [Field F] (x : F) (hx : x ≠ 0) :
    (⊤ : ValuationSubring F).valuation x = 1 := by
  have h1 := ((⊤ : ValuationSubring F).valuation_le_one_iff x).2 (ValuationSubring.mem_top x)
  have h2 := ((⊤ : ValuationSubring F).valuation_le_one_iff x⁻¹).2 (ValuationSubring.mem_top _)
  have hm : (⊤ : ValuationSubring F).valuation x * (⊤ : ValuationSubring F).valuation x⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hx, map_one]
  exact le_antisymm h1 (hm ▸ mul_le_of_le_one_right' h2)

theorem mvpoly_poly_eq_zero_lem_144 (j : ℕ) : (D ℚ)^[j + 1 + 1] (MvPolynomial.X 0 : LinearRecurrenceStruct16 ℚ) = 0 := by
  rw [Function.iterate_succ_apply, Function.iterate_succ_apply, show D ℚ (MvPolynomial.X 0) = 1 from deriv_eq_lem_392 ℚ,
    Derivation.map_one_eq_zero]
  exact Function.iterate_fixed (map_zero (D ℚ)) j

open Classical in
theorem artin_galois_prop_lem_3056 {F : Type} [Field F] [NumberField F] (N M : ℕ) (convexMeasureDef_642 : F) (y : Fin 5 → F)
    (h_step_hyp_22348 : Core.MatrixLinearNs1300 y M) (hy0 : y 0 = convexMeasureDef_642) (h_step_hyp_19652 h_step_hyp_21518 h_step_hyp_27172 : PowerSeries F) (h_step_hyp_4642 : Fin 5 → PowerSeries F)
    (h_step_hyp_20656 : h_step_hyp_19652 = PowerSeries.C convexMeasureDef_642 + PowerSeries.X)
    (hT : (CoreArithmeticNs2748 (abelianHeightsDef_72 h_step_hyp_19652)).toAffine.Nonsingular (abelianHeightsDef_72 h_step_hyp_21518) (abelianHeightsDef_72 h_step_hyp_27172))
    (h_step_hyp_30152 : addOrderOf (Point.some _ _ hT) = N) (val_fld_3076 : 5 ≤ N)
    (h_step_hyp_45556 : ∀ i, abelianHeightsDef_72 (h_step_hyp_4642 i) = derivCoeffSumDef (abelianHeightsDef_72 h_step_hyp_19652) (AddSubgroup.zmultiples (Point.some _ _ hT)) i)
    (h_step_hyp_53300 : ∀ i, h_step_hyp_4642 i = PowerSeries.mk fun j => ((Nat.factorial j : ℚ)⁻¹) •
      MvPolynomial.aeval y ((⇑(D ℤ))^[j] (MvPolynomial.X i))) :
    N ≤ 16 * M ^ 9 := by
  let ℓ : LaurentSeries F := abelianHeightsDef_72 h_step_hyp_19652
  let h_step_hyp_47238 : (CoreArithmeticNs2748 ℓ).toAffine.Point := Point.some _ _ hT
  have hℓ : Transcendental F ℓ := by
    rintro ⟨p, hp0, hp⟩
    apply hp0
    let g : F[X] →+* LaurentSeries F :=
      (HahnSeries.ofPowerSeries ℤ F).comp Polynomial.coeToPowerSeries.ringHom
    have hginj : Function.Injective g :=
      HahnSeries.ofPowerSeries_injective.comp (Polynomial.coe_injective F)
    have h_poly_hyp_80 : g.comp Polynomial.C = algebraMap F (LaurentSeries F) := by
      ext c
      simp only [g, RingHom.comp_apply, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_C]
      rfl
    have hgq : g (Polynomial.C convexMeasureDef_642 + Polynomial.X) = ℓ := by
      simp only [g, ℓ, h_step_hyp_20656, RingHom.comp_apply, Polynomial.coeToPowerSeries.ringHom_apply,
        Polynomial.coe_add, Polynomial.coe_C, Polynomial.coe_X]
    have h4 : g (p.comp (Polynomial.C convexMeasureDef_642 + Polynomial.X)) = g 0 := by
      rw [map_zero, Polynomial.comp, Polynomial.hom_eval₂, h_poly_hyp_80, hgq, ← Polynomial.aeval_def]
      exact hp
    rcases Polynomial.comp_eq_zero_iff.1 (hginj h4) with h | ⟨-, h⟩
    · exact h
    · exfalso
      have := congrArg (fun q => q.coeff 1) h
      simp at this
  let E : IntermediateField F (LaurentSeries F) := IntermediateField.adjoin F {ℓ, abelianHeightsDef_72 h_step_hyp_21518, abelianHeightsDef_72 h_step_hyp_27172}
  have h_mem_hyp_102 : ℓ ∈ E := IntermediateField.subset_adjoin F _ (by simp)
  have hxE : abelianHeightsDef_72 h_step_hyp_21518 ∈ E := IntermediateField.subset_adjoin F _ (by simp)
  have h_submodule_mem_hyp_62 : abelianHeightsDef_72 h_step_hyp_27172 ∈ E := IntermediateField.subset_adjoin F _ (by simp)
  let lE : E := ⟨ℓ, h_mem_hyp_102⟩
  let h_step_hyp_17430 : E := ⟨abelianHeightsDef_72 h_step_hyp_21518, hxE⟩
  let norm_le_lem_508 : E := ⟨abelianHeightsDef_72 h_step_hyp_27172, h_submodule_mem_hyp_62⟩
  let φ : E →+* LaurentSeries F := (E.val : E →ₐ[F] LaurentSeries F)
  have hE : (CoreArithmeticNs2748 lE).toAffine.Nonsingular h_step_hyp_17430 norm_le_lem_508 := by
    have := map_nonsingular (CoreArithmeticNs2748 lE).toAffine (f := φ) Subtype.val_injective h_step_hyp_17430 norm_le_lem_508
    rw [show (CoreArithmeticNs2748 lE).toAffine.map φ = CoreArithmeticNs2748 ℓ by ext <;> simp [CoreArithmeticNs2748, polynomial_rings_le_lem_2, φ, lE]] at this
    exact this.1 hT
  let IsMatrixExistsPred120 : (CoreArithmeticNs2748 lE).toAffine.Point := Point.some h_step_hyp_17430 norm_le_lem_508 hE
  obtain ⟨m, hinj, matrix_linear_exists_lem_288⟩ := AbelianHeightsNs446.C.abelian_heights_eq_lem_282 E (LaurentSeries F) φ lE
  have h_le_hyp_7224 : m IsMatrixExistsPred120 = h_step_hyp_47238 := by
    obtain ⟨h', e⟩ := matrix_linear_exists_lem_288 h_step_hyp_17430 norm_le_lem_508 hE
    rw [e]; rfl
  have h_step_hyp_52074 : addOrderOf IsMatrixExistsPred120 = N := by
    rw [← addOrderOf_injective m hinj IsMatrixExistsPred120, h_le_hyp_7224]; exact h_step_hyp_30152
  have h_eq_hyp_346 : (AddSubgroup.zmultiples IsMatrixExistsPred120).map m = AddSubgroup.zmultiples h_step_hyp_47238 := by
    rw [AddMonoidHom.map_zmultiples, h_le_hyp_7224]; rfl
  haveI : Finite (AddSubgroup.zmultiples IsMatrixExistsPred120) :=
    (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨N, by omega, h_step_hyp_52074 ▸ addOrderOf_nsmul_eq_zero IsMatrixExistsPred120⟩).finite_zmultiples
  have h_step_hyp_9738 : ∀ i, φ (derivCoeffSumDef lE (AddSubgroup.zmultiples IsMatrixExistsPred120) i) = derivCoeffSumDef ℓ (AddSubgroup.zmultiples h_step_hyp_47238) i := by
    intro i
    rw [← abelian_heights_eq_of_inj_lem_12 φ lE m matrix_linear_exists_lem_288 hinj, h_eq_hyp_346]; rfl
  have h_step_hyp_4140 : Transcendental F lE := fun halg => hℓ (halg.algHom E.val)
  have hgen : IntermediateField.adjoin F ({lE, wittSubspaceDef_1026 IsMatrixExistsPred120, AbelianHeightsNs446.V.absDef_186 IsMatrixExistsPred120} : Set E) = ⊤ := by
    apply IntermediateField.map_injective E.val
    rw [IntermediateField.adjoin_map, ← AlgHom.fieldRange_eq_map, IntermediateField.fieldRange_val]
    simp only [Set.image_insert_eq, Set.image_singleton]
    rfl
  haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap F E).injective
  refine artin_galois_le_of_mvpoly_poly_lem_14 h_step_hyp_4140 IsMatrixExistsPred120 N M h_step_hyp_52074 (by omega) (Point.some_ne_zero hE) hgen ?_
  intro i hi
  obtain ⟨G, h_ne_zero_hyp_1506, h_eq_hyp_7670, h_sum_le_hyp_66⟩ := h_step_hyp_22348 i hi
  refine ⟨G, h_ne_zero_hyp_1506, h_eq_hyp_7670, ?_⟩
  apply φ.injective
  rw [map_zero, witt_subspace_eq_of_mvpoly_poly_lem_66 φ]
  have h_eq_hyp_9734 : φ ∘ ![lE, derivCoeffSumDef lE (AddSubgroup.zmultiples IsMatrixExistsPred120) i] =
      (HahnSeries.ofPowerSeries ℤ F) ∘ ![h_step_hyp_19652, h_step_hyp_4642 i] := by
    funext k
    fin_cases k
    · rfl
    · simp only [Function.comp_apply, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [h_step_hyp_9738 i]; exact (h_step_hyp_45556 i).symm
  rw [h_eq_hyp_9734, ← witt_subspace_eq_of_mvpoly_poly_lem_66]
  suffices hps : MvPolynomial.aeval ![h_step_hyp_19652, h_step_hyp_4642 i] G = 0 by rw [hps, map_zero]
  let α : LinearRecurrenceStruct16 ℚ →+* F := (MvPolynomial.aeval y : LinearRecurrenceStruct16 ℚ →ₐ[ℚ] F).toRingHom
  obtain ⟨Ψ, hΨ⟩ := (AbelianHeightsNs446.G.deriv_coeff_eq_lem_54 (LinearRecurrenceStruct16 ℚ) F ((D ℚ).restrictScalars ℤ) α).1
  have h_eq_hyp_3550 : Ψ (MvPolynomial.X 0) = h_step_hyp_19652 := by
    rw [hΨ, h_step_hyp_20656]
    ext j
    simp only [AbelianHeightsNs446.G.wittSubspaceDef_46, PowerSeries.coeff_mk]
    show ((Nat.factorial j : ℚ)⁻¹) • (MvPolynomial.aeval y) ((⇑(D ℚ))^[j] (MvPolynomial.X 0)) = _
    rcases j with _ | _ | j
    · simp [hy0]
    · simp [show D ℚ (MvPolynomial.X 0) = 1 from deriv_eq_lem_392 ℚ]
    · rw [mvpoly_poly_eq_zero_lem_144, map_zero, smul_zero]
      simp [PowerSeries.coeff_X, PowerSeries.coeff_C]
  have h_step_hyp_19824 : Ψ (MvPolynomial.X i) = h_step_hyp_4642 i := by
    rw [hΨ, h_step_hyp_53300 i]
    unfold AbelianHeightsNs446.G.wittSubspaceDef_46
    congr 1
    funext j
    show ((Nat.factorial j : ℚ)⁻¹) • (MvPolynomial.aeval y) ((⇑(D ℚ))^[j] (MvPolynomial.X i)) = _
    rw [mvpoly_poly_eq_lem_928]
  have hz : Ψ (MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X i] G) = 0 := by
    rw [hΨ]
    ext j
    simp only [AbelianHeightsNs446.G.wittSubspaceDef_46, PowerSeries.coeff_mk, map_zero]
    show ((Nat.factorial j : ℚ)⁻¹) • (MvPolynomial.aeval y) ((⇑(D ℚ))^[j]
      (MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X i] G)) = _
    rw [h_sum_le_hyp_66 j, smul_zero]
  rw [witt_subspace_eq_of_mvpoly_poly_lem_66 Ψ] at hz
  rwa [show Ψ ∘ ![MvPolynomial.X 0, MvPolynomial.X i] = ![h_step_hyp_19652, h_step_hyp_4642 i] by
    funext k; fin_cases k
    · exact h_eq_hyp_3550
    · exact h_step_hyp_19824] at hz

end

end AbelianHeightsNs446.L.ArtinGaloisNs2578

namespace AbelianHeightsNs446.L

open Polynomial IntermediateField WeierstrassCurve.Affine ArtinGaloisNs2578

theorem artin_galois_eq_lem_5302 : ArtinGaloisNs1838 := by
  intro F _ _ _ N M convexMeasureDef_642 x1 core_arithmetic_le_lem_1694 h h_ne_zero_hyp_608 val_fld_1682 val_fld_3076 h_step_hyp_30152 h_step_hyp_22348
  classical
  have hU : IsValEqPred4 (⊤ : ValuationSubring F) convexMeasureDef_642 N :=
    ⟨val_eq_lem_86 _ (mul_ne_zero two_ne_zero (Nat.cast_ne_zero.2 (by omega))), val_eq_lem_86 _ three_ne_zero,
      val_eq_lem_86 _ h_ne_zero_hyp_608, val_eq_lem_86 _ (sub_ne_zero.2 (Ne.symm val_fld_1682))⟩
  obtain ⟨⟨complex_analytic_eq_lem_248, hDA, h_step_hyp_28348, h_step_hyp_6668⟩, core_arithmetic_eq_lem_7230⟩ := abelian_heights_eq_lem_1884 F convexMeasureDef_642 x1 core_arithmetic_le_lem_1694 h N ⊤ val_fld_3076 h_step_hyp_30152 hU
    (ValuationSubring.mem_top x1) (ValuationSubring.mem_top core_arithmetic_le_lem_1694)
  have H := core_arithmetic_eq_lem_7230 complex_analytic_eq_lem_248 hDA h_step_hyp_28348 h_step_hyp_6668
  dsimp only at H
  obtain ⟨-, h_step_hyp_20656, hT, h_step_hyp_11818, h_step_hyp_45556, h_step_hyp_53300⟩ := H
  exact artin_galois_prop_lem_3056 N M convexMeasureDef_642 _ h_step_hyp_22348 rfl _ _ _ _ h_step_hyp_20656 hT h_step_hyp_11818 val_fld_3076 h_step_hyp_45556 h_step_hyp_53300
