import Mathlib
import Proofs.Weierstrass.WeierstrassNumberFieldDerivation2
import Proofs.Weierstrass.WeierstrassValuationDerivation
import Proofs.Weierstrass.WeierstrassGaloisIntermediateFieldLe
import Proofs.Derivation.DerivationPolyPowerSeriesEq

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_8266.L.AuxNs5636

open Polynomial IntermediateField WeierstrassCurve.Affine

noncomputable section

theorem aeval_eq_of_ring_hom_lem {R S : Type} [CommRing R] [CommRing S] [Algebra ℚ R] [Algebra ℚ S] (f : R →+* S)
    {ι : Type} (g : ι → R) (G : MvPolynomial ι ℚ) :
    f (MvPolynomial.aeval g G) = MvPolynomial.aeval (f ∘ g) G := by
  induction G using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.aeval_C]
    exact congrFun (congrArg DFunLike.coe (RingHom.ext_rat (f.comp (algebraMap ℚ R)) (algebraMap ℚ S))) a
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p n hp => simp [map_mul, hp]

theorem aux_lem_10795 (k : Fin 5) : D ℚ (MvPolynomial.X k) =
    MvPolynomial.map (algebraMap ℤ ℚ) (D ℤ (MvPolynomial.X k)) := by
  fin_cases k <;> simp [D, e, aux_sym_5926, aux_sym_2906, aux_sym_6285, aux_sym_2453, aux_sym_7821, auxDef_14107, auxDef_12785, MvPolynomial.pderiv_X]

theorem mvpoly_alg_hom_eq_lem_60 (p : MvPolynomial (Fin 5) ℤ) :
    D ℚ (MvPolynomial.map (algebraMap ℤ ℚ) p) = MvPolynomial.map (algebraMap ℤ ℚ) (D ℤ p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [MvPolynomial.derivation_C]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p n hp =>
    simp only [map_mul, MvPolynomial.map_X, Derivation.leibniz, smul_eq_mul, map_add, hp, aux_lem_10795 n]

theorem mvpoly_alg_hom_lem_35 (j : ℕ) (p : MvPolynomial (Fin 5) ℤ) :
    (D ℚ)^[j] (MvPolynomial.map (algebraMap ℤ ℚ) p) =
      MvPolynomial.map (algebraMap ℤ ℚ) ((D ℤ)^[j] p) := by
  induction j generalizing p with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, mvpoly_alg_hom_eq_lem_60, ih]

theorem mvpoly_aeval_lem_25 {F : Type} [Field F] [CharZero F] (y : Fin 5 → F) (j : ℕ) (i : Fin 5) :
    MvPolynomial.aeval y ((D ℚ)^[j] (MvPolynomial.X i)) =
      MvPolynomial.aeval y ((D ℤ)^[j] (MvPolynomial.X i)) := by
  rw [show (MvPolynomial.X i : auxDef_8039 ℚ) = MvPolynomial.map (algebraMap ℤ ℚ) (MvPolynomial.X i) by simp,
    mvpoly_alg_hom_lem_35, MvPolynomial.aeval_map_algebraMap]

theorem aux_eq_lem_2629 {F : Type} [Field F] (x : F) (hx : x ≠ 0) :
    (⊤ : ValuationSubring F).valuation x = 1 := by
  have h1 := ((⊤ : ValuationSubring F).valuation_le_one_iff x).2 (ValuationSubring.mem_top x)
  have h2 := ((⊤ : ValuationSubring F).valuation_le_one_iff x⁻¹).2 (ValuationSubring.mem_top _)
  have hm : (⊤ : ValuationSubring F).valuation x * (⊤ : ValuationSubring F).valuation x⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hx, map_one]
  exact le_antisymm h1 (hm ▸ mul_le_of_le_one_right' h2)

theorem mvpoly_eq_zero_lem_29 (j : ℕ) : (D ℚ)^[j + 1 + 1] (MvPolynomial.X 0 : auxDef_8039 ℚ) = 0 := by
  rw [Function.iterate_succ_apply, Function.iterate_succ_apply, show D ℚ (MvPolynomial.X 0) = 1 from aux_eq_lem_6763 ℚ,
    Derivation.map_one_eq_zero]
  exact Function.iterate_fixed (map_zero (D ℚ)) j

open Classical in
theorem le_of_number_field_mvpoly_lem_12 {F : Type} [Field F] [NumberField F] (N M : ℕ) (aux_sym_7933 : F) (y : Fin 5 → F)
    (h_step_19757 : Core.AuxNs3273 y M) (hy0 : y 0 = aux_sym_7933) (h_step_17405 h_step_19028 h_step_24030 : PowerSeries F) (h_step_4068 : Fin 5 → PowerSeries F)
    (h_step_18276 : h_step_17405 = PowerSeries.C aux_sym_7933 + PowerSeries.X)
    (hT : (aux_sym_7379 (aux_sym_1056 h_step_17405)).toAffine.Nonsingular (aux_sym_1056 h_step_19028) (aux_sym_1056 h_step_24030))
    (h_step_26621 : addOrderOf (Point.some _ _ hT) = N) (aux_sym_5204 : 5 ≤ N)
    (h_step_40213 : ∀ i, aux_sym_1056 (h_step_4068 i) = aux_sym_2737 (aux_sym_1056 h_step_17405) (AddSubgroup.zmultiples (Point.some _ _ hT)) i)
    (h_step_47198 : ∀ i, h_step_4068 i = PowerSeries.mk fun j => ((Nat.factorial j : ℚ)⁻¹) •
      MvPolynomial.aeval y ((⇑(D ℤ))^[j] (MvPolynomial.X i))) :
    N ≤ 16 * M ^ 9 := by
  let ℓ : LaurentSeries F := aux_sym_1056 h_step_17405
  let h_step_41757 : (aux_sym_7379 ℓ).toAffine.Point := Point.some _ _ hT
  have hℓ : Transcendental F ℓ := by
    rintro ⟨p, hp0, hp⟩
    apply hp0
    let g : F[X] →+* LaurentSeries F :=
      (HahnSeries.ofPowerSeries ℤ F).comp Polynomial.coeToPowerSeries.ringHom
    have hginj : Function.Injective g :=
      HahnSeries.ofPowerSeries_injective.comp (Polynomial.coe_injective F)
    have h_step_46364 : g.comp Polynomial.C = algebraMap F (LaurentSeries F) := by
      ext c
      simp only [g, RingHom.comp_apply, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_C]
      rfl
    have hgq : g (Polynomial.C aux_sym_7933 + Polynomial.X) = ℓ := by
      simp only [g, ℓ, h_step_18276, RingHom.comp_apply, Polynomial.coeToPowerSeries.ringHom_apply,
        Polynomial.coe_add, Polynomial.coe_C, Polynomial.coe_X]
    have h4 : g (p.comp (Polynomial.C aux_sym_7933 + Polynomial.X)) = g 0 := by
      rw [map_zero, Polynomial.comp, Polynomial.hom_eval₂, h_step_46364, hgq, ← Polynomial.aeval_def]
      exact hp
    rcases Polynomial.comp_eq_zero_iff.1 (hginj h4) with h | ⟨-, h⟩
    · exact h
    · exfalso
      have := congrArg (fun q => q.coeff 1) h
      simp at this
  let E : IntermediateField F (LaurentSeries F) := IntermediateField.adjoin F {ℓ, aux_sym_1056 h_step_19028, aux_sym_1056 h_step_24030}
  have h_step_1156 : ℓ ∈ E := IntermediateField.subset_adjoin F _ (by simp)
  have hxE : aux_sym_1056 h_step_19028 ∈ E := IntermediateField.subset_adjoin F _ (by simp)
  have h_step_40408 : aux_sym_1056 h_step_24030 ∈ E := IntermediateField.subset_adjoin F _ (by simp)
  let lE : E := ⟨ℓ, h_step_1156⟩
  let h_step_15380 : E := ⟨aux_sym_1056 h_step_19028, hxE⟩
  let aux_sym_4653 : E := ⟨aux_sym_1056 h_step_24030, h_step_40408⟩
  let φ : E →+* LaurentSeries F := (E.val : E →ₐ[F] LaurentSeries F)
  have hE : (aux_sym_7379 lE).toAffine.Nonsingular h_step_15380 aux_sym_4653 := by
    have := map_nonsingular (aux_sym_7379 lE).toAffine (f := φ) Subtype.val_injective h_step_15380 aux_sym_4653
    rw [show (aux_sym_7379 lE).toAffine.map φ = aux_sym_7379 ℓ by ext <;> simp [aux_sym_7379, aux_decl_67, φ, lE]] at this
    exact this.1 hT
  let aux_sym_5379 : (aux_sym_7379 lE).toAffine.Point := Point.some h_step_15380 aux_sym_4653 hE
  obtain ⟨m, hinj, aux_sym_2202⟩ := aux_sym_8266.C.aux_lem_3361 E (LaurentSeries F) φ lE
  have h_step_25893 : m aux_sym_5379 = h_step_41757 := by
    obtain ⟨h', e⟩ := aux_sym_2202 h_step_15380 aux_sym_4653 hE
    rw [e]; rfl
  have h_step_46107 : addOrderOf aux_sym_5379 = N := by
    rw [← addOrderOf_injective m hinj aux_sym_5379, h_step_25893]; exact h_step_26621
  have h_step_2168 : (AddSubgroup.zmultiples aux_sym_5379).map m = AddSubgroup.zmultiples h_step_41757 := by
    rw [AddMonoidHom.map_zmultiples, h_step_25893]; rfl
  haveI : Finite (AddSubgroup.zmultiples aux_sym_5379) :=
    (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨N, by omega, h_step_46107 ▸ addOrderOf_nsmul_eq_zero aux_sym_5379⟩).finite_zmultiples
  have h_step_8564 : ∀ i, φ (aux_sym_2737 lE (AddSubgroup.zmultiples aux_sym_5379) i) = aux_sym_2737 ℓ (AddSubgroup.zmultiples h_step_41757) i := by
    intro i
    rw [← aux_eq_lem_9992 φ lE m aux_sym_2202 hinj, h_step_2168]; rfl
  have h_step_3645 : Transcendental F lE := fun halg => hℓ (halg.algHom E.val)
  have hgen : IntermediateField.adjoin F ({lE, aux_sym_10735 aux_sym_5379, aux_sym_8266.V.aux_sym_3429 aux_sym_5379} : Set E) = ⊤ := by
    apply IntermediateField.map_injective E.val
    rw [IntermediateField.adjoin_map, ← AlgHom.fieldRange_eq_map, IntermediateField.fieldRange_val]
    simp only [Set.image_insert_eq, Set.image_singleton]
    rfl
  haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap F E).injective
  refine le_of_intermediate_field_mvpoly_lem_3 h_step_3645 aux_sym_5379 N M h_step_46107 (by omega) (Point.some_ne_zero hE) hgen ?_
  intro i hi
  obtain ⟨G, h_step_41509, h_step_43943, h_step_26091⟩ := h_step_19757 i hi
  refine ⟨G, h_step_41509, h_step_43943, ?_⟩
  apply φ.injective
  rw [map_zero, aeval_eq_of_ring_hom_lem φ]
  have h_step_55675 : φ ∘ ![lE, aux_sym_2737 lE (AddSubgroup.zmultiples aux_sym_5379) i] =
      (HahnSeries.ofPowerSeries ℤ F) ∘ ![h_step_17405, h_step_4068 i] := by
    funext k
    fin_cases k
    · rfl
    · simp only [Function.comp_apply, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [h_step_8564 i]; exact (h_step_40213 i).symm
  rw [h_step_55675, ← aeval_eq_of_ring_hom_lem]
  suffices hps : MvPolynomial.aeval ![h_step_17405, h_step_4068 i] G = 0 by rw [hps, map_zero]
  let α : auxDef_8039 ℚ →+* F := (MvPolynomial.aeval y : auxDef_8039 ℚ →ₐ[ℚ] F).toRingHom
  obtain ⟨Ψ, hΨ⟩ := (aux_sym_8266.G.aux_lem_24701 (auxDef_8039 ℚ) F ((D ℚ).restrictScalars ℤ) α).1
  have h_step_20187 : Ψ (MvPolynomial.X 0) = h_step_17405 := by
    rw [hΨ, h_step_18276]
    ext j
    simp only [aux_sym_8266.G.derivationPowerSeriesRingHomDef, PowerSeries.coeff_mk]
    show ((Nat.factorial j : ℚ)⁻¹) • (MvPolynomial.aeval y) ((⇑(D ℚ))^[j] (MvPolynomial.X 0)) = _
    rcases j with _ | _ | j
    · simp [hy0]
    · simp [show D ℚ (MvPolynomial.X 0) = 1 from aux_eq_lem_6763 ℚ]
    · rw [mvpoly_eq_zero_lem_29, map_zero, smul_zero]
      simp [PowerSeries.coeff_X, PowerSeries.coeff_C]
  have h_step_17546 : Ψ (MvPolynomial.X i) = h_step_4068 i := by
    rw [hΨ, h_step_47198 i]
    unfold aux_sym_8266.G.derivationPowerSeriesRingHomDef
    congr 1
    funext j
    show ((Nat.factorial j : ℚ)⁻¹) • (MvPolynomial.aeval y) ((⇑(D ℚ))^[j] (MvPolynomial.X i)) = _
    rw [mvpoly_aeval_lem_25]
  have hz : Ψ (MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X i] G) = 0 := by
    rw [hΨ]
    ext j
    simp only [aux_sym_8266.G.derivationPowerSeriesRingHomDef, PowerSeries.coeff_mk, map_zero]
    show ((Nat.factorial j : ℚ)⁻¹) • (MvPolynomial.aeval y) ((⇑(D ℚ))^[j]
      (MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X i] G)) = _
    rw [h_step_26091 j, smul_zero]
  rw [aeval_eq_of_ring_hom_lem Ψ] at hz
  rwa [show Ψ ∘ ![MvPolynomial.X 0, MvPolynomial.X i] = ![h_step_17405, h_step_4068 i] by
    funext k; fin_cases k
    · exact h_step_20187
    · exact h_step_17546] at hz

end

end aux_sym_8266.L.AuxNs5636

namespace aux_sym_8266.L

open Polynomial IntermediateField WeierstrassCurve.Affine AuxNs5636

theorem aux_lem_17026 : aux_sym_6390 := by
  intro F _ _ _ N M aux_sym_7933 x1 aux_sym_2778 h h_step_17229 aux_sym_2961 aux_sym_5204 h_step_26621 h_step_19757
  classical
  have hU : auxDef_10305 (⊤ : ValuationSubring F) aux_sym_7933 N :=
    ⟨aux_eq_lem_2629 _ (mul_ne_zero two_ne_zero (Nat.cast_ne_zero.2 (by omega))), aux_eq_lem_2629 _ three_ne_zero,
      aux_eq_lem_2629 _ h_step_17229, aux_eq_lem_2629 _ (sub_ne_zero.2 (Ne.symm aux_sym_2961))⟩
  obtain ⟨⟨aux_sym_2868, hDA, h_step_25054, h_step_5826⟩, aux_sym_3246⟩ := aux_lem_19305 F aux_sym_7933 x1 aux_sym_2778 h N ⊤ aux_sym_5204 h_step_26621 hU
    (ValuationSubring.mem_top x1) (ValuationSubring.mem_top aux_sym_2778)
  have H := aux_sym_3246 aux_sym_2868 hDA h_step_25054 h_step_5826
  dsimp only at H
  obtain ⟨-, h_step_18276, hT, h_step_10413, h_step_40213, h_step_47198⟩ := H
  exact le_of_number_field_mvpoly_lem_12 N M aux_sym_7933 _ h_step_19757 rfl _ _ _ _ h_step_18276 hT h_step_10413 aux_sym_5204 h_step_40213 h_step_47198
