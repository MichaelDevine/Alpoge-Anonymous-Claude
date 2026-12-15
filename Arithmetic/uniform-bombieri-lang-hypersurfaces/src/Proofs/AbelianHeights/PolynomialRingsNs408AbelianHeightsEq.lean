import Mathlib
import Proofs.MatrixLinear.ZDerivMemPred4

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AbelianHeightsNs446.MatrixLinearNs1640.PolynomialRingsNs408

open AbelianHeightsNs446.MatrixLinearNs1640 AbelianHeightsNs446.MatrixLinearNs1640.Z

noncomputable section

theorem abelian_heights_eq_lem_2708 {l : ℂ} (Λ : AbelianHeightsNs22 l) (z : Fin 4 → ℂ) (i : Fin 4) :
    Λ.IsSuppAbsLePred z (Fin.castAdd 4 i) = Λ.abelianHeightsDef_14 i (z i) := by
  rw [AbelianHeightsNs22.IsSuppAbsLePred, Fin.addCases_left]

theorem abelian_heights_eq_lem_442 {l : ℂ} (Λ : AbelianHeightsNs22 l) (z : Fin 4 → ℂ) (i : Fin 4) :
    Λ.IsSuppAbsLePred z (Fin.natAdd 4 i) = Λ.derivDef_4 i (z i) := by
  rw [AbelianHeightsNs22.IsSuppAbsLePred, Fin.addCases_right]

theorem deriv_eq_lem_256 (L : PeriodPair) (c w : ℂ) (hw : w ∉ L.lattice) :
    (polyDef_8 L c).eval (PeriodPair.weierstrassP L w - c / 3) =
      (PeriodPair.derivWeierstrassP L w / 2) ^ 2 := by
  simp only [polyDef_8, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_mul]
  rw [div_pow, PeriodPair.derivWeierstrassP_sq L w hw]
  ring

theorem nat_deg_le_lem_290 (L : PeriodPair) (c : ℂ) : (polyDef_8 L c).Monic := by
  unfold polyDef_8
  monicity!

theorem poly_separable_deg_eq_zero_lem (L : PeriodPair) (c : ℂ) : (polyDef_8 L c).natDegree ≤ 3 := by
  unfold polyDef_8
  compute_degree

theorem separable_prop_of_poly_nat_deg_lem (P : Polynomial ℂ) (hm : P.Monic) (hd : P.natDegree ≤ 3) (r1 r2 matrix_linear_le_lem_238 : ℂ)
    (h1 : P.eval r1 = 0) (h2 : P.eval r2 = 0) (h3 : P.eval matrix_linear_le_lem_238 = 0) (h12 : r1 ≠ r2)
    (h13 : r1 ≠ matrix_linear_le_lem_238) (h23 : r2 ≠ matrix_linear_le_lem_238) : P.Separable := by
  have coeff_ne_zero_of_val_lem : P ≠ 0 := hm.ne_zero
  have hnd : (r1 ::ₘ r2 ::ₘ {matrix_linear_le_lem_238} : Multiset ℂ).Nodup := by simp [h12, h13, h23]
  have hle : (r1 ::ₘ r2 ::ₘ {matrix_linear_le_lem_238} : Multiset ℂ) ≤ P.roots := by
    rw [Multiset.le_iff_subset hnd]
    intro x hx
    simp only [Multiset.mem_cons, Multiset.mem_singleton] at hx
    rw [Polynomial.mem_roots coeff_ne_zero_of_val_lem]
    rcases hx with rfl | rfl | rfl <;> assumption
  have heq : (r1 ::ₘ r2 ::ₘ {matrix_linear_le_lem_238} : Multiset ℂ) = P.roots :=
    Multiset.eq_of_le_of_card_le hle (by simpa using (P.card_roots').trans hd)
  rw [← Polynomial.nodup_roots_iff_of_splits coeff_ne_zero_of_val_lem (IsAlgClosed.splits P), ← heq]
  exact hnd

def det_eq_lem_278 (L : PeriodPair) (a b : ℚ) : ℂ := (a : ℂ) * L.ω₁ + (b : ℂ) * L.ω₂

theorem abelian_heights_iff_lem_62 (L : PeriodPair) (a b : ℚ) :
    det_eq_lem_278 L a b ∈ L.lattice ↔ a.den = 1 ∧ b.den = 1 :=
  PeriodPair.mul_ω₁_add_mul_ω₂_mem_lattice

theorem abelian_heights_eq_lem_28 (L : PeriodPair) (a b a' b' : ℚ) :
    det_eq_lem_278 L a b - det_eq_lem_278 L a' b' = det_eq_lem_278 L (a - a') (b - b') := by
  simp only [det_eq_lem_278]
  push_cast
  ring

theorem deriv_eq_zero_lem_44 (L : PeriodPair) (a b : ℚ) (ha : (2 * a).den = 1) (hb : (2 * b).den = 1) :
    PeriodPair.derivWeierstrassP L (det_eq_lem_278 L a b) = 0 := by
  have h2 : det_eq_lem_278 L (2 * a) (2 * b) ∈ L.lattice := (abelian_heights_iff_lem_62 L _ _).2 ⟨ha, hb⟩
  have hneg := PeriodPair.derivWeierstrassP_neg L (det_eq_lem_278 L a b)
  have hsub := PeriodPair.derivWeierstrassP_sub_coe L (det_eq_lem_278 L a b) ⟨_, h2⟩
  have e : det_eq_lem_278 L a b - det_eq_lem_278 L (2 * a) (2 * b) = -det_eq_lem_278 L a b := by
    simp only [det_eq_lem_278]
    push_cast
    ring
  simp only at hsub
  rw [e, hneg] at hsub
  have : (2 : ℂ) * PeriodPair.derivWeierstrassP L (det_eq_lem_278 L a b) = 0 := by
    linear_combination -hsub
  simpa using this

theorem separable_eq_zero_lem (hinj : IsDerivMemPred4) (L : PeriodPair) (c : ℂ) : (polyDef_8 L c).Separable := by
  have hr : ∀ a b : ℚ, (2 * a).den = 1 → (2 * b).den = 1 → ¬ (a.den = 1 ∧ b.den = 1) →
      (polyDef_8 L c).eval (PeriodPair.weierstrassP L (det_eq_lem_278 L a b) - c / 3) = 0 := by
    intro a b ha hb hn
    rw [deriv_eq_lem_256 L c _ (fun h => hn ((abelian_heights_iff_lem_62 L a b).1 h)), deriv_eq_zero_lem_44 L a b ha hb]
    simp
  have hd : ∀ a b a' b' : ℚ, (2 * a).den = 1 → (2 * b).den = 1 → ¬ (a.den = 1 ∧ b.den = 1) →
      (2 * a').den = 1 → (2 * b').den = 1 → ¬ (a'.den = 1 ∧ b'.den = 1) →
      ¬ ((a - a').den = 1 ∧ (b - b').den = 1) →
      PeriodPair.weierstrassP L (det_eq_lem_278 L a b) - c / 3 ≠
        PeriodPair.weierstrassP L (det_eq_lem_278 L a' b') - c / 3 := by
    intro a b a' b' ha hb hn ha' hb' hn' hd heq
    have h := hinj L (det_eq_lem_278 L a b) (det_eq_lem_278 L a' b') (fun h => hn ((abelian_heights_iff_lem_62 L a b).1 h))
      (fun h => hn' ((abelian_heights_iff_lem_62 L a' b').1 h)) (by linear_combination heq)
      (by rw [deriv_eq_zero_lem_44 L a b ha hb, deriv_eq_zero_lem_44 L a' b' ha' hb'])
    rw [abelian_heights_eq_lem_28, abelian_heights_iff_lem_62] at h
    exact hd h
  exact separable_prop_of_poly_nat_deg_lem _ (nat_deg_le_lem_290 L c) (poly_separable_deg_eq_zero_lem L c) _ _ _
    (hr (1 / 2) 0 (by norm_num) (by norm_num) (by norm_num))
    (hr 0 (1 / 2) (by norm_num) (by norm_num) (by norm_num))
    (hr (1 / 2) (1 / 2) (by norm_num) (by norm_num) (by norm_num))
    (hd _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num))
    (hd _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num))
    (hd _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num))

theorem abelian_heights_eq_lem_2628 {l : ℂ} (Λ : AbelianHeightsNs22 l) (v : Fin 4 → ℂ) (i : Fin 4) :
    Λ.val_iff_lem_160 v (convexMeasureDef_152 i) = v i • (2 * artinGaloisDef_864 i) := by
  simp only [AbelianHeightsNs22.val_iff_lem_160, AbelianHeightsNs22.mvpolyPolyDerivDef_18, Fin.sum_univ_four, Derivation.add_apply, Derivation.smul_apply, convexMeasureDef_152,
    MvPolynomial.pderiv_X]
  fin_cases i <;> simp [Fin.ext_iff]

theorem poly_deriv_eq_lem_110 {l : ℂ} (Λ : AbelianHeightsNs22 l) (v : Fin 4 → ℂ) (i : Fin 4) :
    Λ.val_iff_lem_160 v (artinGaloisDef_864 i) = v i • Polynomial.aeval (convexMeasureDef_152 i) (Polynomial.derivative (Λ.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 i)) := by
  simp only [AbelianHeightsNs22.val_iff_lem_160, AbelianHeightsNs22.mvpolyPolyDerivDef_18, Fin.sum_univ_four, Derivation.add_apply, Derivation.smul_apply, artinGaloisDef_864,
    MvPolynomial.pderiv_X]
  fin_cases i <;> simp [Fin.ext_iff]

end

end AbelianHeightsNs446.MatrixLinearNs1640.PolynomialRingsNs408

namespace AbelianHeightsNs446.MatrixLinearNs1640

open AbelianHeightsNs446.MatrixLinearNs1640.PolynomialRingsNs408 AbelianHeightsNs446.MatrixLinearNs1640.Z

theorem mvpoly_poly_le_lem_292 : AbelianHeightsNs446.MatrixLinearNs1640.Z.IsDerivLePred2 := by
  intro l Λ z hz b hb
  have hle : mvpolyPolyIdealDef_48 Λ ≤ RingHom.ker (MvPolynomial.aeval (Λ.IsSuppAbsLePred z)).toRingHom := by
    rw [mvpolyPolyIdealDef_48, Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    have hzi : z i ∉ (Λ.core_arithmetic_eq_lem_17920 i).lattice := hz i
    simp only [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      map_sub, map_pow, ← Polynomial.aeval_algHom_apply]
    simp only [convexMeasureDef_152, artinGaloisDef_864, MvPolynomial.aeval_X, abelian_heights_eq_lem_2708, abelian_heights_eq_lem_442, Polynomial.coe_aeval_eq_eval,
      AbelianHeightsNs22.linear_recurrence_eq_zero_of_submodule_matrix_lem_4, AbelianHeightsNs22.abelianHeightsDef_14, AbelianHeightsNs22.derivDef_4]
    rw [deriv_eq_lem_256 _ _ _ hzi]
    ring
  exact hle hb

theorem abelian_heights_eq_lem_2188 : AbelianHeightsNs446.MatrixLinearNs1640.Z.IsSeparableEqPred4 := by
  intro hinj l Λ i
  exact separable_eq_zero_lem hinj _ _

theorem abelian_heights_eq_lem_318 : AbelianHeightsNs446.MatrixLinearNs1640.Z.IsMvpolyPolyIdealEqZeroPred4 := by
  intro hinj l Λ p hp h_le_hyp_4836 i c hxc v core_arithmetic_eq_lem_15176
  by_contra h_eq_hyp_7176
  have := hp
  let π := Ideal.Quotient.mkₐ ℂ p
  have hπ : ∀ b, b ∈ p ↔ π b = 0 := fun b => (Ideal.Quotient.eq_zero_iff_mem).symm
  have h_inj_hyp_356 : Function.Injective (algebraMap ℂ (MatrixLinearNs2040 ⧸ p)) := (algebraMap ℂ (MatrixLinearNs2040 ⧸ p)).injective
  have hx : π (convexMeasureDef_152 i) = algebraMap ℂ _ c := by
    have := (hπ _).1 hxc
    rw [map_sub, sub_eq_zero] at this
    rw [this]
    simp [π]
  have hdx : Λ.val_iff_lem_160 v (convexMeasureDef_152 i) ∈ p := by
    have := core_arithmetic_eq_lem_15176 _ hxc
    simpa using this
  have hy : artinGaloisDef_864 i ∈ p := by
    rw [abelian_heights_eq_lem_2628] at hdx
    rw [hπ] at hdx ⊢
    rw [map_smul, map_mul, Algebra.smul_def, map_ofNat] at hdx
    have h2 : (2 : MatrixLinearNs2040 ⧸ p) = algebraMap ℂ _ 2 := (map_ofNat _ 2).symm
    rw [h2, ← mul_assoc, ← map_mul] at hdx
    rcases mul_eq_zero.1 hdx with h | h
    · exact absurd (h_inj_hyp_356 (h.trans (map_zero _).symm)) (mul_ne_zero h_eq_hyp_7176 two_ne_zero)
    · exact h
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ P : Polynomial ℂ, π (Polynomial.aeval (convexMeasureDef_152 i) P) = algebraMap ℂ _ (P.eval c) := by
    intro P
    rw [← Polynomial.aeval_algHom_apply, hx, Polynomial.aeval_algebraMap_apply,
      Polynomial.coe_aeval_eq_eval]
  have hf : (Λ.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 i).eval c = 0 := by
    have hc : artinGaloisDef_864 i ^ 2 - Polynomial.aeval (convexMeasureDef_152 i) (Λ.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 i) ∈ p := h_le_hyp_4836 (Ideal.subset_span ⟨i, rfl⟩)
    rw [hπ, map_sub, map_pow, (hπ _).1 hy, matrix_linear_eq_of_mvpoly_poly_lem_12] at hc
    apply h_inj_hyp_356
    simpa using hc
  have hf' : (Polynomial.derivative (Λ.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 i)).eval c = 0 := by
    have hd := core_arithmetic_eq_lem_15176 _ hy
    rw [poly_deriv_eq_lem_110, hπ, map_smul, matrix_linear_eq_of_mvpoly_poly_lem_12, Algebra.smul_def, ← map_mul] at hd
    have := h_inj_hyp_356 (hd.trans (map_zero _).symm)
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h h_eq_hyp_7176
    · exact h
  have hs := (abelian_heights_eq_lem_2188 hinj l Λ i).aeval_derivative_ne_zero (x := c)
    (by rw [Polynomial.coe_aeval_eq_eval]; exact hf)
  rw [Polynomial.coe_aeval_eq_eval] at hs
  exact hs hf'

end AbelianHeightsNs446.MatrixLinearNs1640
