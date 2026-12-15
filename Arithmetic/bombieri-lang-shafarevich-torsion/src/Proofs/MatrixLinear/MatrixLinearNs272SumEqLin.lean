import Mathlib
import Proofs.MatrixLinear.MatrixLinearNs272ProdEq2

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AbelianHeightsNs446.MatrixLinearNs1640.MatrixLinearNs272

open MvPowerSeries AbelianHeightsNs446.MatrixLinearNs1640 AbelianHeightsNs446.MatrixLinearNs1640.Z AbelianHeightsNs446.MatrixLinearNs1640.MatrixLinearNs1864 AbelianHeightsNs446.MatrixLinearNs1640.PolynomialRingsNs408

noncomputable section

theorem sum_eq_of_lin_indep_lem_6 {m : ℕ} (u : Fin m → Fin 4 → ℂ) (hli : LinearIndependent ℂ u) (t : Fin m → ℂ) :
    ∃ d : Fin 4 → ℂ, ∀ k, ∑ i, u k i * d i = t k := by
  set U : Matrix (Fin m) (Fin 4) ℂ := Matrix.of u with hU
  have hrank : U.rank = m := by
    rw [Matrix.rank_eq_finrank_span_row]
    have : Set.range U.row = Set.range u := rfl
    rw [this, finrank_span_eq_card hli, Fintype.card_fin]
  have htop : LinearMap.range U.mulVecLin = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [Module.finrank_fin_fun]
    exact hrank
  obtain ⟨d, hd⟩ := LinearMap.range_eq_top.mp htop t
  refine ⟨d, fun k => ?_⟩
  have := congrFun hd k
  simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, U] using this

variable {l : ℂ} (Λ : AbelianHeightsNs22 l) {m : ℕ}

theorem mvpoly_poly_deriv_eq_lem_248 (u : Fin m → Fin 4 → ℂ) (w : Fin 4 → ℂ) (i : Fin 4) (k : Fin m) (c : ℂ) :
    coeff (Finsupp.single k 1) (MatrixLinearNs1182 Λ u w (convexMeasureDef_152 i - MvPolynomial.C c)) =
      u k i * PeriodPair.derivWeierstrassP (Λ.core_arithmetic_eq_lem_17920 i) (w i) := by
  rw [mvpoly_poly_coeff_eq_lem_188, map_sub, abelian_heights_eq_lem_2628, show (MvPolynomial.C c : MatrixLinearNs2040) = algebraMap ℂ MatrixLinearNs2040 c from rfl,
    Derivation.map_algebraMap, sub_zero, map_smul, map_mul, artinGaloisDef_864, MvPolynomial.aeval_X, abelian_heights_eq_lem_442]
  simp only [AbelianHeightsNs22.derivDef_4, smul_eq_mul, map_ofNat]
  ring

theorem mvpoly_poly_eq_zero_lem_106 (u : Fin m → Fin 4 → ℂ) (w : Fin 4 → ℂ) (i : Fin 4) :
    constantCoeff (MatrixLinearNs1182 Λ u w (convexMeasureDef_152 i - MvPolynomial.C (Λ.abelianHeightsDef_14 i (w i)))) = 0 := by
  rw [mvpoly_poly_eq_lem_1796, map_sub, convexMeasureDef_152, MvPolynomial.aeval_X, abelian_heights_eq_lem_2708, MvPolynomial.aeval_C]
  simp

theorem mvpoly_poly_mem_of_lin_indep_lem (hinj : IsDerivMemPred4) (J : Finset (Fin 4)) (u : Fin m → Fin 4 → ℂ)
    (hu : ∀ j, u j ∈ absDef_26 J) (hli : LinearIndependent ℂ u) (w : Fin 4 → ℂ)
    (hw : ∀ i ∈ J, 2 * w i ∉ (Λ.core_arithmetic_eq_lem_17920 i).lattice) :
    ∀ r ∈ idealDef_180 m, ∃ c : Fin 4 → ℂ,
      r - ∑ i ∈ J, c i • MatrixLinearNs1182 Λ u w (convexMeasureDef_152 i - MvPolynomial.C (Λ.abelianHeightsDef_14 i (w i))) ∈ idealDef_180 m ^ 2 := by
  intro r hr
  obtain ⟨d, hd⟩ := sum_eq_of_lin_indep_lem_6 u hli (fun k => coeff (Finsupp.single k 1) r)
  refine ⟨fun i => d i / PeriodPair.derivWeierstrassP (Λ.core_arithmetic_eq_lem_17920 i) (w i), matrix_linear_mem_of_coeff_lem_6 _ ?_ ?_⟩
  · have hz : ∀ (c : ℂ) (i : Fin 4),
        constantCoeff (c • MatrixLinearNs1182 Λ u w (convexMeasureDef_152 i - MvPolynomial.C (Λ.abelianHeightsDef_14 i (w i)))) = 0 := fun c i => by
      rw [smul_eq_C_mul, map_mul, mvpoly_poly_eq_zero_lem_106, mul_zero]
    rw [map_sub, map_sum]
    simp only [hz, Finset.sum_const_zero, sub_zero]
    exact hr
  · intro k
    rw [map_sub, map_sum]
    simp only [coeff_smul, mvpoly_poly_deriv_eq_lem_248]
    have h1 : ∑ i ∈ J, d i / PeriodPair.derivWeierstrassP (Λ.core_arithmetic_eq_lem_17920 i) (w i) *
        (u k i * PeriodPair.derivWeierstrassP (Λ.core_arithmetic_eq_lem_17920 i) (w i)) = ∑ i ∈ J, u k i * d i := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have := deriv_ne_zero_lem_42 hinj _ _ (hw i hi)
      field_simp
    have h2 : ∑ i ∈ J, u k i * d i = ∑ i, u k i * d i := by
      refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
      rw [hu k i hi, zero_mul]
    rw [h1, h2, hd k, sub_self]

theorem matrix_linear_exists_of_lin_indep_lem_4 (hinj : IsDerivMemPred4) (J : Finset (Fin 4)) (u : Fin m → Fin 4 → ℂ)
    (hu : ∀ j, u j ∈ absDef_26 J) (hli : LinearIndependent ℂ u) (w : Fin 4 → ℂ)
    (hw : ∀ i ∈ J, 2 * w i ∉ (Λ.core_arithmetic_eq_lem_17920 i).lattice) :
    ∀ (n : ℕ) (f : MvPowerSeries (Fin m) ℂ), ∃ q ∈ towerBound J (2 * n), f - MatrixLinearNs1182 Λ u w q ∈ idealDef_180 m ^ n :=
  matrix_linear_prop_of_submodule_mono_lem (MatrixLinearNs1182 Λ u w) (abelian_heights_eq_lem_800 Λ u w) (towerBound J) (mvpoly_poly_mem_lem_54 J) (submodule_mono_mem_lem_2 J) (matrix_linear_mem_lem_1446 J) J
    (fun i => convexMeasureDef_152 i - MvPolynomial.C (Λ.abelianHeightsDef_14 i (w i)))
    (fun i hi => Submodule.sub_mem _ (matrix_linear_mem_lem_2560 J i hi) (mvpoly_poly_mem_lem_134 J 2 _))
    (fun i _ => RingHom.mem_ker.mpr (mvpoly_poly_eq_zero_lem_106 Λ u w i))
    (mvpoly_poly_mem_of_lin_indep_lem Λ hinj J u hu hli w hw)

theorem card_exists_of_lin_indep_lem (hinj : IsDerivMemPred4) (J : Finset (Fin 4)) (u : Fin m → Fin 4 → ℂ)
    (hu : ∀ j, u j ∈ absDef_26 J) (hli : LinearIndependent ℂ u) (Γ : Finset (Fin 4 → ℂ))
    (p1 : Fin 4 → ℂ) (h_mem_hyp_1376 : ∀ γ ∈ Γ, γ ∈ absDef_26 J)
    (hdist : ∀ γ ∈ Γ, ∀ γ' ∈ Γ, γ - γ' ∈ matrixLinearDef_1222 Λ J → γ = γ')
    (h2 : ∀ γ ∈ Γ, ∀ i ∈ J, 2 * (p1 i + γ i) ∉ (Λ.core_arithmetic_eq_lem_17920 i).lattice) (n : ℕ)
    (t : (Fin 4 → ℂ) → MvPowerSeries (Fin m) ℂ) :
    ∃ q ∈ towerBound J (2 * n + 3 * n * Γ.card), ∀ γ ∈ Γ, t γ - MatrixLinearNs1182 Λ u (p1 + γ) q ∈ idealDef_180 m ^ n := by
  classical
  have hsep : ∀ γ γ' : Fin 4 → ℂ, ∃ g ∈ towerBound J 3, γ ∈ Γ → γ' ∈ Γ → γ ≠ γ' →
      MatrixLinearNs1182 Λ u (p1 + γ') g ∈ idealDef_180 m ∧ constantCoeff (MatrixLinearNs1182 Λ u (p1 + γ) g) = 1 := by
    intro γ γ'
    by_cases hc : γ ∈ Γ ∧ γ' ∈ Γ ∧ γ ≠ γ'
    · obtain ⟨i, hi, hxy⟩ := abelian_heights_exists_lem_26 Λ hinj J p1 γ γ' (h_mem_hyp_1376 γ hc.1) (h_mem_hyp_1376 γ' hc.2.1)
        (fun i hi => abelian_heights_eq_lem_166 _ _ (h2 γ hc.1 i hi))
        (fun i hi => abelian_heights_eq_lem_166 _ _ (h2 γ' hc.2.1 i hi)) (hdist γ hc.1 γ' hc.2.1) hc.2.2
      have key : ∃ V ∈ towerBound J 3, MvPolynomial.aeval (Λ.IsSuppAbsLePred (p1 + γ)) V ≠
          MvPolynomial.aeval (Λ.IsSuppAbsLePred (p1 + γ')) V := by
        rcases hxy with h | h
        · refine ⟨convexMeasureDef_152 i, submodule_mono_mem_lem_2 J (by norm_num) (matrix_linear_mem_lem_2560 J i hi), ?_⟩
          rw [convexMeasureDef_152, MvPolynomial.aeval_X, MvPolynomial.aeval_X, abelian_heights_eq_lem_2708, abelian_heights_eq_lem_2708]
          exact h
        · refine ⟨artinGaloisDef_864 i, matrix_linear_mem_lem_1118 J i hi, ?_⟩
          rw [artinGaloisDef_864, MvPolynomial.aeval_X, MvPolynomial.aeval_X, abelian_heights_eq_lem_442, abelian_heights_eq_lem_442]
          exact h
      obtain ⟨V, hV, coeff_ne_zero_of_val_lem⟩ := key
      set a := MvPolynomial.aeval (Λ.IsSuppAbsLePred (p1 + γ)) V with ha
      set b := MvPolynomial.aeval (Λ.IsSuppAbsLePred (p1 + γ')) V with hb
      refine ⟨MvPolynomial.C (a - b)⁻¹ * (V - MvPolynomial.C b), ?_, fun _ _ _ => ⟨?_, ?_⟩⟩
      · have := matrix_linear_mem_lem_1446 J 0 3 (MvPolynomial.C (a - b)⁻¹) (V - MvPolynomial.C b) (mvpoly_poly_mem_lem_134 J 0 _)
          (Submodule.sub_mem _ hV (mvpoly_poly_mem_lem_134 J 3 b))
        simpa using this
      · show _ ∈ RingHom.ker constantCoeff
        rw [RingHom.mem_ker, mvpoly_poly_eq_lem_1796, map_mul, map_sub, MvPolynomial.aeval_C,
          MvPolynomial.aeval_C, ← hb]
        simp
      · rw [mvpoly_poly_eq_lem_1796, map_mul, map_sub, MvPolynomial.aeval_C, MvPolynomial.aeval_C, ← ha]
        simp only [Algebra.algebraMap_self, RingHom.id_apply]
        exact inv_mul_cancel₀ (sub_ne_zero.mpr coeff_ne_zero_of_val_lem)
    · exact ⟨1, submodule_mono_mem_lem_2 J (Nat.zero_le 3) (mvpoly_poly_mem_lem_54 J), fun h1 h2' h3 => absurd ⟨h1, h2', h3⟩ hc⟩
  choose G h_measurable_hyp_90 hG using hsep
  set e : (Fin 4 → ℂ) → MatrixLinearNs2040 := fun γ => ∏ γ' ∈ Γ.erase γ, G γ γ' ^ n with he
  have h_mem_hyp_2164 : ∀ γ, e γ ∈ towerBound J (3 * n * Γ.card) := by
    intro γ
    have := card_prod_mem_lem_48 J (3 * n) (Γ.erase γ) _ (fun γ' _ => card_prod_mem_of_abs_lem J 3 _ (h_measurable_hyp_90 γ γ') n)
    exact submodule_mono_mem_lem_2 J (Nat.mul_le_mul_left _ (Finset.card_erase_le)) this
  have h_ne_hyp_156 : ∀ γ ∈ Γ, ∀ γ' ∈ Γ, γ ≠ γ' → MatrixLinearNs1182 Λ u (p1 + γ') (e γ) ∈ idealDef_180 m ^ n := by
    intro γ hγ γ' hγ' coeff_ne_zero_of_val_lem
    have hmem : γ' ∈ Γ.erase γ := Finset.mem_erase.mpr ⟨coeff_ne_zero_of_val_lem.symm, hγ'⟩
    rw [he]
    simp only
    rw [map_prod, ← Finset.mul_prod_erase _ _ hmem]
    refine Ideal.mul_mem_right _ _ ?_
    rw [map_pow]
    exact Ideal.pow_mem_pow (hG γ γ' hγ hγ' coeff_ne_zero_of_val_lem).1 n
  have h_mem_hyp_4112 : ∀ γ ∈ Γ, IsUnit (MatrixLinearNs1182 Λ u (p1 + γ) (e γ)) := by
    intro γ hγ
    refine isUnit_iff_constantCoeff.mpr ?_
    rw [he]
    simp only
    rw [map_prod, map_prod, Finset.prod_eq_one]
    · exact isUnit_one
    · intro γ' hγ'
      rw [map_pow, map_pow, (hG γ γ' hγ (Finset.mem_of_mem_erase hγ')
        (Finset.ne_of_mem_erase hγ').symm).2, one_pow]
  have hloc : ∀ γ, ∃ q ∈ towerBound J (2 * n), γ ∈ Γ →
      t γ - MatrixLinearNs1182 Λ u (p1 + γ) q * MatrixLinearNs1182 Λ u (p1 + γ) (e γ) ∈ idealDef_180 m ^ n := by
    intro γ
    by_cases hγ : γ ∈ Γ
    · have hU := h_mem_hyp_4112 γ hγ
      obtain ⟨q, hq, hqm⟩ := matrix_linear_exists_of_lin_indep_lem_4 Λ hinj J u hu hli (p1 + γ) (fun i hi => h2 γ hγ i hi) n
        (t γ * ↑hU.unit⁻¹)
      refine ⟨q, hq, fun _ => ?_⟩
      have : t γ - MatrixLinearNs1182 Λ u (p1 + γ) q * MatrixLinearNs1182 Λ u (p1 + γ) (e γ) =
          (t γ * ↑hU.unit⁻¹ - MatrixLinearNs1182 Λ u (p1 + γ) q) * MatrixLinearNs1182 Λ u (p1 + γ) (e γ) := by
        rw [sub_mul, mul_assoc, IsUnit.val_inv_mul, mul_one]
      rw [this]
      exact Ideal.mul_mem_right _ _ hqm
    · exact ⟨0, Submodule.zero_mem _, fun h => absurd h hγ⟩
  choose Q h_eq_hyp_5318 hQ using hloc
  refine ⟨∑ h_det_ne_zero_hyp_26 ∈ Γ, Q h_det_ne_zero_hyp_26 * e h_det_ne_zero_hyp_26, Submodule.sum_mem _ fun h_det_ne_zero_hyp_26 _ =>
    matrix_linear_mem_lem_1446 J _ _ _ _ (h_eq_hyp_5318 h_det_ne_zero_hyp_26) (h_mem_hyp_2164 h_det_ne_zero_hyp_26), fun γ hγ => ?_⟩
  rw [map_sum, ← Finset.add_sum_erase _ _ hγ, map_mul]
  rw [show ∀ x y z : MvPowerSeries (Fin m) ℂ, x - (y + z) = (x - y) - z from fun x y z => by ring]
  refine Ideal.sub_mem _ (hQ γ hγ) (Ideal.sum_mem _ fun h_det_ne_zero_hyp_26 h_le_hyp_8336 => ?_)
  rw [map_mul]
  exact Ideal.mul_mem_left _ _ (h_ne_hyp_156 h_det_ne_zero_hyp_26 (Finset.mem_of_mem_erase h_le_hyp_8336) γ hγ
    (Finset.ne_of_mem_erase h_le_hyp_8336))

end

end AbelianHeightsNs446.MatrixLinearNs1640.MatrixLinearNs272
