import Mathlib
import Proofs.AbelianHeights.UAbelianHeights652
import Proofs.MatrixLinear.ZDerivMemPred4

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AbelianHeightsNs446.MatrixLinearNs1640.AbelianHeightsNs262

open AbelianHeightsNs446.MatrixLinearNs1640 AbelianHeightsNs446.MatrixLinearNs1640.Z

noncomputable section

def abelianHeightsDef_308 (J : Finset (Fin 4)) : absDef_26 J ≃ₗ[ℂ] (J → ℂ) where
  toFun v := fun i => (v : Fin 4 → ℂ) i
  invFun g := ⟨fun i => if h : i ∈ J then g ⟨i, h⟩ else 0, fun i hi => dif_neg hi⟩
  map_add' v w := rfl
  map_smul' c v := rfl
  left_inv v := by
    apply Subtype.ext
    funext i
    by_cases hi : i ∈ J
    · simp [hi]
    · simp [hi, v.2 i hi]
  right_inv g := by
    funext i
    simp [i.2]

theorem finrank_card_eq_lem_16 (J : Finset (Fin 4)) : Module.finrank ℂ (absDef_26 J) = J.card := by
  rw [(abelianHeightsDef_308 J).finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_coe]

theorem finrank_card_lt_of_lin_indep_lem (J : Finset (Fin 4)) (P : Submodule ℂ (Fin 4 → ℂ)) (hP : P ≤ absDef_26 J) :
    ∃ u : Fin J.card → Fin 4 → ℂ, Module.finrank ℂ P ≤ J.card ∧ LinearIndependent ℂ u ∧
      (∀ j, u j ∈ absDef_26 J) ∧ ∀ j : Fin J.card, (j : ℕ) < Module.finrank ℂ P → u j ∈ P := by
  set P' : Submodule ℂ (absDef_26 J) := P.comap (absDef_26 J).subtype with hP'
  obtain ⟨Q, hQ⟩ := Submodule.exists_isCompl P'
  have ha : Module.finrank ℂ P' = Module.finrank ℂ P :=
    (Submodule.comapSubtypeEquivOfLe hP).finrank_eq
  let IsConvexMeasureLtPred50 := Module.finBasis ℂ P'
  let bQ := Module.finBasis ℂ Q
  let B := (IsConvexMeasureLtPred50.prod bQ).map (Submodule.prodEquivOfIsCompl P' Q hQ)
  have hab : Module.finrank ℂ P' + Module.finrank ℂ Q = J.card := by
    rw [← finrank_card_eq_lem_16 J, Module.finrank_eq_card_basis B]
    simp
  let B' := B.reindex (finSumFinEquiv.trans (finCongr hab))
  refine ⟨fun j => ((B' j : absDef_26 J) : Fin 4 → ℂ), ?_, ?_, fun j => (B' j).2, ?_⟩
  · rw [← ha, ← hab]
    exact Nat.le_add_right _ _
  · exact B'.linearIndependent.map' (absDef_26 J).subtype (Submodule.ker_subtype _)
  · intro j hj
    rw [← ha] at hj
    have hj' : (finSumFinEquiv.trans (finCongr hab)).symm j = Sum.inl ⟨j, hj⟩ := by
      rw [Equiv.symm_apply_eq]
      ext
      simp
    have hmem : (B' j : absDef_26 J) ∈ P' := by
      simp only [B', Module.Basis.reindex_apply, hj', B, Module.Basis.map_apply, Module.Basis.prod_apply,
        Sum.elim_inl, Function.comp_apply, LinearMap.inl_apply, Submodule.coe_prodEquivOfIsCompl',
        Submodule.coe_zero, add_zero]
      exact (IsConvexMeasureLtPred50 ⟨j, hj⟩).2
    exact hmem

end

end AbelianHeightsNs446.MatrixLinearNs1640.AbelianHeightsNs262

namespace AbelianHeightsNs446.MatrixLinearNs1640.AbelianHeightsNs262

open AbelianHeightsNs446.MatrixLinearNs1640 AbelianHeightsNs446.MatrixLinearNs1640.Z

theorem abelian_heights_le_of_submodule_lem {J : Finset (Fin 4)} {V : Submodule ℂ (Fin 4 → ℂ)} (h : IsCompl (absDef_26 J) V)
    (W : Submodule ℂ (Fin 4 → ℂ)) : W.map (proj h) ≤ absDef_26 J := by
  rintro _ ⟨w, -, rfl⟩
  exact (Submodule.projectionOnto (absDef_26 J) V h w).2

theorem abelian_heights_mem_of_submodule_lem_2 {J : Finset (Fin 4)} {V : Submodule ℂ (Fin 4 → ℂ)} (h : IsCompl (absDef_26 J) V)
    (w : Fin 4 → ℂ) : proj h w ∈ absDef_26 J :=
  (Submodule.projectionOnto (absDef_26 J) V h w).2

theorem mvpoly_poly_le_lem_52 (h_step_hyp_26768 : IsDerivLePred2) {l : ℂ} (Λ : AbelianHeightsNs22 l) :
    mvpolyPolyIdealDef_48 Λ ≤ RingHom.ker (MvPolynomial.aeval Λ.tensorLiouvilleDef_20) := by
  intro b hb
  rw [RingHom.mem_ker]
  exact h_step_hyp_26768 l Λ _ (mvpoly_poly_le_lem_316 Λ) b hb

end AbelianHeightsNs446.MatrixLinearNs1640.AbelianHeightsNs262

namespace AbelianHeightsNs446.MatrixLinearNs1640

open AbelianHeightsNs446.MatrixLinearNs1640.Z AbelianHeightsNs446.MatrixLinearNs1640.AbelianHeightsNs262

theorem abelian_heights_eq_lem_1274 : AbelianHeightsNs446.MatrixLinearNs1640.Z.IsMatrixLinearEqPred76 := by
  intro h_step_hyp_41188 h_step_hyp_26768 h_step_hyp_3780 h_step_hyp_43098 h_step_hyp_25608 h_step_hyp_17438 h_step_hyp_15514 h_step_hyp_31134 h_le_hyp_11548 h_lt_hyp_1888 hinj matrix_linear_le_lem_250 h_eq_hyp_158 l Λ D T hT F hF IsPolyCoeffNatDegLePred6 h_mem_hyp_1406 hβ
  obtain ⟨r, -, p, hp, hIp, hpq, e, he, c, artin_galois_eq_lem_7246⟩ :=
    h_step_hyp_41188 (fun r => CoreArithmeticNs2696 Λ F (r * ((144 * D) ^ 2 + 1))) (RingHom.ker (MvPolynomial.aeval Λ.tensorLiouvilleDef_20))
      (RingHom.ker_isPrime _)
      (fun r _ => matrix_linear_le_of_mvpoly_poly_lem_38 Λ F (Nat.mul_le_mul_right _ (Nat.le_succ r)))
      (by
        refine sup_le (mvpoly_poly_le_lem_52 h_step_hyp_26768 Λ) ?_
        rw [Ideal.span_le]
        rintro b ⟨κ, hκ, rfl⟩
        exact RingHom.mem_ker.mpr (h_mem_hyp_1406 κ (hκ.trans_lt hT)))
  have h_step_hyp_62788 : CoreArithmeticNs2696 Λ F (r * ((144 * D) ^ 2 + 1)) ≤ p :=
    (matrix_linear_le_of_mvpoly_poly_lem_38 Λ F (Nat.mul_le_mul_right _ (Nat.le_succ r))).trans hIp
  have h_le_hyp_4836 : mvpolyPolyIdealDef_48 Λ ≤ p := le_sup_left.trans h_step_hyp_62788
  have h_step_hyp_38824 : mvpolyPolyDef_1246 F ∈ p :=
    hIp (Ideal.mem_sup_right (Ideal.subset_span ⟨fun _ => 0, by simp, rfl⟩))
  have coeff_ne_zero_of_val_lem : (PolynomialRingsNs988 Λ p).Nonempty :=
    ⟨fun i => Λ.abelianHeightsDef_634 i / 2, mvpoly_poly_le_lem_316 Λ, fun b hb => RingHom.mem_ker.mp (hpq hb)⟩
  refine h_lt_hyp_1888 l Λ D (Stab Λ p) (h_step_hyp_3780 l Λ p F hF h_step_hyp_38824 coeff_ne_zero_of_val_lem) hβ ?_
  intro J h Γ hΓ hdist
  obtain ⟨p1, hgen⟩ := h_step_hyp_17438 l Λ p hp J Γ
  obtain ⟨u, h_step_hyp_47972, h_lin_indep_hyp_50, h_step_hyp_33244, h_step_hyp_2720⟩ := finrank_card_lt_of_lin_indep_lem J _ (abelian_heights_le_of_submodule_lem h Λ.submoduleMatrixDef_18)
  have h_mem_hyp_4260 : ∀ γ ∈ Γ, γ ∈ absDef_26 J := by
    intro γ hγ
    obtain ⟨la, -, rfl⟩ := hΓ γ hγ
    exact abelian_heights_mem_of_submodule_lem_2 h la
  refine h_le_hyp_11548 hinj l Λ D ((144 * D) ^ 2 + 1) c (sig Λ h) J u Γ p1
    (mvpolyPolyDef_238 Λ F D (r * ((144 * D) ^ 2 + 1)) p J Γ p1) (Nat.le_add_left _ _) rfl h_step_hyp_47972 h_step_hyp_33244 h_lin_indep_hyp_50
    h_mem_hyp_4260 hdist hgen.1 (fun γ hγ i hi => (hgen.2 i hi).1 γ hγ)
    (h_step_hyp_43098 l Λ F D (r * ((144 * D) ^ 2 + 1)) p J Γ p1 IsPolyCoeffNatDegLePred6) ?_
  intro γ hγ
  rw [h_step_hyp_25608 matrix_linear_le_lem_250 l Λ F D (r * ((144 * D) ^ 2 + 1)) p J Γ p1 u IsPolyCoeffNatDegLePred6 h_step_hyp_33244 h_mem_hyp_4260 hgen γ hγ]
  exact ⟨fun f hf => h_step_hyp_15514 l Λ F ((144 * D) ^ 2 + 1) r p J h Γ p1 u hIp h_step_hyp_2720 hΓ γ hγ f hf,
    fun k => h_step_hyp_31134 h_eq_hyp_158 hinj l Λ F (r * ((144 * D) ^ 2 + 1)) c p e J h Γ p1 u hp h_le_hyp_4836 h_step_hyp_62788 he artin_galois_eq_lem_7246
      coeff_ne_zero_of_val_lem rfl h_step_hyp_33244 h_lin_indep_hyp_50 hΓ hgen γ hγ k⟩

end AbelianHeightsNs446.MatrixLinearNs1640

namespace AbelianHeightsNs446.MatrixLinearNs1640.AbelianHeightsNs262

open AbelianHeightsNs446.MatrixLinearNs1640 AbelianHeightsNs446.MatrixLinearNs1640.U

theorem abelian_heights_prop_lem_676 (L : PeriodPair) (c z : ℂ) (h : abelianHeightsDef_532 L c (abelianHeightsDef_652 L c) z ≠ 0) :
    z ∉ L.lattice ∧ (abelianHeightsDef_652 L c).toAffine.Nonsingular (abelianHeightsDef_238 L c z) (derivDef_122 L z) := by
  by_contra hc
  apply h
  simp only [abelianHeightsDef_532, dif_neg hc]

end AbelianHeightsNs446.MatrixLinearNs1640.AbelianHeightsNs262

namespace AbelianHeightsNs446.MatrixLinearNs1640

open AbelianHeightsNs446.MatrixLinearNs1640.U AbelianHeightsNs446.MatrixLinearNs1640.AbelianHeightsNs262 WeierstrassCurve.Affine

theorem abelian_heights_eq_lem_1996 (h : IsDerivMemPred6) : AbelianHeightsNs446.MatrixLinearNs1640.Z.IsDerivMemPred4 := h

theorem abelian_heights_eq_lem_782 (h : IsAbelianHeightsExistsPred8) : AbelianHeightsNs446.MatrixLinearNs1640.Z.IsIdealDerivExistsPred := by
  intro L x y hxy
  obtain ⟨z, hz, hx⟩ := h L x
  have hsq := L.derivWeierstrassP_sq z hz
  rw [hx] at hsq
  have hfac : (PeriodPair.derivWeierstrassP L z - y) * (PeriodPair.derivWeierstrassP L z + y) = 0 := by
    linear_combination hsq - hxy
  rcases mul_eq_zero.mp hfac with h1 | h1
  · exact ⟨z, hz, hx, by linear_combination h1⟩
  · refine ⟨-z, by simpa using hz, by rw [L.weierstrassP_neg, hx], ?_⟩
    rw [L.derivWeierstrassP_neg]
    linear_combination -h1

theorem abelian_heights_eq_lem_1736 (h : PolynomialRingsNs2000) : AbelianHeightsNs446.MatrixLinearNs1640.Z.IsDerivNePred2 := by
  intro L a b ha hb hab coeff_ne_zero_of_val_lem
  obtain ⟨h_step_hyp_15458, det_exists_lem_30, -⟩ := h L 0
  have key := h_step_hyp_15458 a b
  have Ha := abelian_heights_prop_lem_676 L 0 a (fun h0 => ha ((det_exists_lem_30 a).mp h0))
  have CoreArithmeticNs2000 := abelian_heights_prop_lem_676 L 0 b (fun h0 => hb ((det_exists_lem_30 b).mp h0))
  have Hab := abelian_heights_prop_lem_676 L 0 (a + b) (fun h0 => hab ((det_exists_lem_30 (a + b)).mp h0))
  have hx : abelianHeightsDef_238 L 0 a ≠ abelianHeightsDef_238 L 0 b := by simpa [abelianHeightsDef_238] using coeff_ne_zero_of_val_lem
  simp only [abelianHeightsDef_532, dif_pos Ha, dif_pos CoreArithmeticNs2000, dif_pos Hab] at key
  rw [Point.add_of_X_ne hx] at key
  simp only [Point.some.injEq] at key
  have linear_recurrence_eq_lem_486 := key.1
  rw [slope_of_X_ne hx] at linear_recurrence_eq_lem_486
  simp only [addX, abelianHeightsDef_238, derivDef_122, abelianHeightsDef_652] at linear_recurrence_eq_lem_486
  have hd : PeriodPair.weierstrassP L a - PeriodPair.weierstrassP L b ≠ 0 := sub_ne_zero.mpr coeff_ne_zero_of_val_lem
  simp only [zero_div, sub_zero, zero_mul, add_zero] at linear_recurrence_eq_lem_486
  rw [linear_recurrence_eq_lem_486]
  field_simp
  ring

end AbelianHeightsNs446.MatrixLinearNs1640
