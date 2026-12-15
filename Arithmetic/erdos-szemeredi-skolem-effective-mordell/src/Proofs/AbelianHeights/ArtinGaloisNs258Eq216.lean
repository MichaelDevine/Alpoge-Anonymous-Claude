module
public import Proofs.ArtinGalois.ArtinGaloisNs258ArtinGaloisEq

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeights.Neron.ArtinGaloisNs258
open NumberField IsDedekindDomain
open scoped WithZero nonZeroDivisors

variable {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K] {g : ℕ} (w : HeightOneSpectrum (𝓞 L))
  (R : Subring K) (τ : R →+* MvPowerSeries (Fin g) L) (h_step_hyp_59808 : Valuation K ℤᵐ⁰)
  (h_step_hyp_47070 : ∀ r : R, h_step_hyp_59808 (r : K) = supp_eq_lem_16 (w.valuation L) (τ r))

include h_step_hyp_47070 in
theorem val_eq_lem_216 (hR : ∀ c : L, w.valuation L c ≤ 1 → algebraMap L K c ∈ R)
    (h_step_hyp_34098 : ∀ (c : L) (h : algebraMap L K c ∈ R), w.valuation L c ≤ 1 → τ ⟨_, h⟩ = MvPowerSeries.C c) (c : L) :
    h_step_hyp_59808 (algebraMap L K c) = w.valuation L c := by
  have hint : ∀ c, w.valuation L c ≤ 1 → h_step_hyp_59808 (algebraMap L K c) = w.valuation L c := by
    intro c hc
    have h1 : CoreArithmeticNs3328 (w.valuation L) (MvPowerSeries.C c : MvPowerSeries (Fin g) L) (w.valuation L c) := by
      simpa using core_arithmetic_prop_lem_3078 (coeff_lt_lem_2 (v := w.valuation L) (g := g)) c
    have := h_step_hyp_47070 ⟨_, hR c hc⟩
    rw [h_step_hyp_34098 c _ hc, h1.core_arithmetic_eq_lem_12786] at this
    exact this
  by_cases hc : w.valuation L c ≤ 1
  · exact hint c hc
  · have hc0 : c ≠ 0 := by
      rintro rfl
      simp at hc
    have hinv : w.valuation L c⁻¹ ≤ 1 := ((Valuation.one_lt_val_iff _ hc0).1 (lt_of_not_ge hc)).le
    have := hint c⁻¹ hinv
    rw [map_inv₀, map_inv₀, map_inv₀] at this
    exact inv_injective this

variable {q : ℤᵐ⁰} (hq : q < 1) (h_step_hyp_3828 : ∀ r, IsExpNormExistsPred4 (w.valuation L) q (τ r))

include h_step_hyp_47070 hq h_step_hyp_3828 in
theorem abelian_heights_eq_of_val_lem_8 [IsFractionRing R K] (hinj : ∀ r : R, r ≠ 0 → τ r ≠ 0)
    (zmodDef_48 : ∀ c : L, h_step_hyp_59808 (algebraMap L K c) = w.valuation L c) (x : K) :
    ∃ c : L, h_step_hyp_59808 x = h_step_hyp_59808 (algebraMap L K c) := by
  obtain ⟨r, s, hs, rfl⟩ := IsFractionRing.div_surjective (A := R) x
  have hs0 : s ≠ 0 := nonZeroDivisors.ne_zero hs
  obtain ⟨α, hα⟩ := (core_arithmetic_prop_lem_1618 hq (h_step_hyp_3828 r)).2
  have hG := core_arithmetic_prop_lem_1618 hq (h_step_hyp_3828 s)
  obtain ⟨β, hβ⟩ := hG.2
  refine ⟨MvPowerSeries.coeff α (τ r) / MvPowerSeries.coeff β (τ s), ?_⟩
  rw [map_div₀ (algebraMap L K), map_div₀ h_step_hyp_59808, map_div₀ h_step_hyp_59808, zmodDef_48, zmodDef_48, hα, hβ]
  exact congrArg₂ (· / ·) (h_step_hyp_47070 r) (h_step_hyp_47070 s)

def IsMvpolyPolyCoeffLtPred (N : ℕ) (H : MvPowerSeries (Fin g) L) : MvPolynomial (Fin g) L :=
  ∑ α ∈ (Finset.Iic (Finsupp.equivFunOnFinite.symm fun _ => N)).filter (fun α => α.degree < N),
    MvPolynomial.monomial α (MvPowerSeries.coeff α H)

omit [NumberField L] in
theorem coeff_deg_lt_lem (N : ℕ) (H : MvPowerSeries (Fin g) L) (α : Fin g →₀ ℕ) :
    (IsMvpolyPolyCoeffLtPred N H).coeff α = if α.degree < N then MvPowerSeries.coeff α H else 0 := by
  classical
  simp only [IsMvpolyPolyCoeffLtPred, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  by_cases hd : α.degree < N
  · have hmem : α ∈ Finset.Iic (Finsupp.equivFunOnFinite.symm fun _ => N) := by
      rw [Finset.mem_Iic, Finsupp.le_def]
      intro j
      have : α j ≤ α.degree := by
        rw [Finsupp.degree_eq_sum]
        exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      simpa using (this.trans hd.le)
    simp [hd, hmem]
  · simp [hd]

include h_step_hyp_47070 in
theorem mvpoly_poly_val_prop_lem (T : Fin g → K) {π : L} (hπ : π ≠ 0)
    (zmodDef_48 : ∀ c : L, h_step_hyp_59808 (algebraMap L K c) = w.valuation L c)
    (hS : ∀ P : MvPolynomial (Fin g) L, ∃ k₀ : ℕ, ∀ k ≥ k₀, ∃ z : R, (z : K) = algebraMap L K (π ^ k) *
      MvPolynomial.aeval T P ∧ τ z = MvPowerSeries.C (π ^ k) * (P : MvPowerSeries (Fin g) L))
    (P : MvPolynomial (Fin g) L) :
    CoreArithmeticNs3328 (w.valuation L) (P : MvPowerSeries (Fin g) L) (h_step_hyp_59808 (MvPolynomial.aeval T P)) := by
  obtain ⟨k₀, hk⟩ := hS P
  obtain ⟨z, h_mem_hyp_3330, h_step_hyp_514⟩ := hk k₀ le_rfl
  obtain ⟨a, ha⟩ := polynomial_rings_exists_of_mvpoly_poly_lem_96 (w.valuation L) P
  have h := h_step_hyp_47070 z
  rw [h_mem_hyp_3330, h_step_hyp_514, (core_arithmetic_prop_lem_3078 ha _).core_arithmetic_eq_lem_12786, map_mul, zmodDef_48] at h
  have coeff_ne_zero_of_val_lem : w.valuation L (π ^ k₀) ≠ 0 := (Valuation.ne_zero_iff _).2 (pow_ne_zero _ hπ)
  rwa [mul_left_cancel₀ coeff_ne_zero_of_val_lem h]

include h_step_hyp_47070 hq h_step_hyp_3828 in
theorem abelian_heights_prop_of_mvpoly_poly_lem_34 [IsFractionRing R K] (hinj : ∀ r : R, r ≠ 0 → τ r ≠ 0)
    (zmodDef_48 : ∀ c : L, h_step_hyp_59808 (algebraMap L K c) = w.valuation L c) (T : Fin g → K)
    (h_step_hyp_43754 : ∀ P : MvPolynomial (Fin g) L,
      CoreArithmeticNs3328 (w.valuation L) (P : MvPowerSeries (Fin g) L) (h_step_hyp_59808 (MvPolynomial.aeval T P)))
    {π : L} (hπ : π ≠ 0)
    (hS : ∀ P : MvPolynomial (Fin g) L, ∃ k₀ : ℕ, ∀ k ≥ k₀, ∃ z : R, (z : K) = algebraMap L K (π ^ k) *
      MvPolynomial.aeval T P ∧ τ z = MvPowerSeries.C (π ^ k) * (P : MvPowerSeries (Fin g) L))
    {x : K} (hx : h_step_hyp_59808 x ≤ 1) :
    ∃ (B A : MvPolynomial (Fin g) L) (b : L), b ≠ 0 ∧ h_step_hyp_59808 (MvPolynomial.aeval T B) = w.valuation L b ∧
      h_step_hyp_59808 (MvPolynomial.aeval T A) ≤ w.valuation L b ∧
      h_step_hyp_59808 (MvPolynomial.aeval T B * x - MvPolynomial.aeval T A) < w.valuation L b := by
  obtain ⟨r, s, hs, rfl⟩ := IsFractionRing.div_surjective (A := R) x
  rw [show algebraMap R K r = (r : K) from rfl, show algebraMap R K s = (s : K) from rfl] at hx ⊢
  have hs0 : s ≠ 0 := nonZeroDivisors.ne_zero hs
  have hsK : (s : K) ≠ 0 := by simpa using hs0
  have hF := core_arithmetic_prop_lem_1618 hq (h_step_hyp_3828 r)
  have hG := core_arithmetic_prop_lem_1618 hq (h_step_hyp_3828 s)
  have hbv : supp_eq_lem_16 (w.valuation L) (τ s) ≠ 0 := fun h => hinj s hs0 (hG.matrix_linear_iff_lem_8.1 h)
  obtain ⟨α₀, hα₀⟩ := hG.2
  have polynomial_rings_eq_lem_496 : MvPowerSeries.coeff α₀ (τ s) ≠ 0 := by
    intro h
    apply hbv
    rw [← hα₀, h, map_zero]
  have hrs : supp_eq_lem_16 (w.valuation L) (τ r) ≤ supp_eq_lem_16 (w.valuation L) (τ s) := by
    rw [map_div₀, h_step_hyp_47070 r, h_step_hyp_47070 s] at hx
    exact (div_le_one₀ (zero_lt_iff.2 hbv)).1 hx
  obtain ⟨N, hN⟩ := exists_pow_lt₀ hq (Units.mk0 _ hbv)
  simp only [Units.val_mk0] at hN
  set bv := supp_eq_lem_16 (w.valuation L) (τ s)
  have h_step_hyp_47216 : ∀ H : MvPowerSeries (Fin g) L, IsExpNormExistsPred4 (w.valuation L) q H → ∀ α,
      w.valuation L (MvPowerSeries.coeff α (H - (IsMvpolyPolyCoeffLtPred N H : MvPowerSeries (Fin g) L))) < bv := by
    intro H hH α
    rw [map_sub, MvPolynomial.coeff_coe, coeff_deg_lt_lem]
    split_ifs with hd
    · rw [sub_self, map_zero]
      exact zero_lt_iff.2 hbv
    · rw [sub_zero]
      exact (hH α).trans_lt ((pow_le_pow_right_of_le_one' hq.le (not_lt.1 hd)).trans_lt hN)
  have hle : ∀ (H : MvPowerSeries (Fin g) L) (a : ℤᵐ⁰), CoreArithmeticNs3328 (w.valuation L) H a → a ≤ bv → ∀ α,
      w.valuation L (MvPowerSeries.coeff α (IsMvpolyPolyCoeffLtPred N H : MvPowerSeries (Fin g) L)) ≤ bv := by
    intro H a ha hab α
    rw [MvPolynomial.coeff_coe, coeff_deg_lt_lem]
    split_ifs
    · exact (ha.1 α).trans hab
    · rw [map_zero]
      exact zero_le'
  have h_eq_hyp_8844 := hle (τ s) bv hG le_rfl
  have h_eq_hyp_76 := hle (τ r) _ hF hrs
  have h_deg_lt_hyp_2 : α₀.degree < N := by
    by_contra h
    have := (h_step_hyp_3828 s α₀).trans (pow_le_pow_right_of_le_one' hq.le (not_lt.1 h))
    rw [hα₀] at this
    exact absurd hN (not_lt.2 this)
  have hBmax : CoreArithmeticNs3328 (w.valuation L) (IsMvpolyPolyCoeffLtPred N (τ s) : MvPowerSeries (Fin g) L) bv :=
    ⟨h_eq_hyp_8844, α₀, by rw [MvPolynomial.coeff_coe, coeff_deg_lt_lem, if_pos h_deg_lt_hyp_2, hα₀]⟩
  have h_step_hyp_39752 : h_step_hyp_59808 (MvPolynomial.aeval T (IsMvpolyPolyCoeffLtPred N (τ s))) = bv := (h_step_hyp_43754 _).convex_measure_mem_lem_14 hBmax
  have h_step_hyp_16050 : h_step_hyp_59808 (MvPolynomial.aeval T (IsMvpolyPolyCoeffLtPred N (τ r))) ≤ bv := by
    obtain ⟨α, hα⟩ := (h_step_hyp_43754 (IsMvpolyPolyCoeffLtPred N (τ r))).2
    rw [← hα]
    exact h_eq_hyp_76 α
  refine ⟨IsMvpolyPolyCoeffLtPred N (τ s), IsMvpolyPolyCoeffLtPred N (τ r), _, polynomial_rings_eq_lem_496, h_step_hyp_39752.trans hα₀.symm, hα₀.symm ▸ h_step_hyp_16050, ?_⟩
  rw [hα₀]
  obtain ⟨polynomial_rings_eq_lem_418, h_zmod_hyp_30⟩ := hS (IsMvpolyPolyCoeffLtPred N (τ s))
  obtain ⟨polynomial_rings_eq_lem_3802, h_step_hyp_62032⟩ := hS (IsMvpolyPolyCoeffLtPred N (τ r))
  obtain ⟨zmodZmodDef_114, h_step_hyp_19854, h_step_hyp_37478⟩ := h_zmod_hyp_30 (max polynomial_rings_eq_lem_418 polynomial_rings_eq_lem_3802) (le_max_left _ _)
  obtain ⟨zmodZmodDef_140, h_step_hyp_26404, h_step_hyp_30810⟩ := h_step_hyp_62032 (max polynomial_rings_eq_lem_418 polynomial_rings_eq_lem_3802) (le_max_right _ _)
  have hm0 : w.valuation L (π ^ max polynomial_rings_eq_lem_418 polynomial_rings_eq_lem_3802) ≠ 0 := (Valuation.ne_zero_iff _).2 (pow_ne_zero _ hπ)
  have log_height_le_lem_26 : (s : K) * ((r : K) / s) = r := by field_simp
  have h_eq_hyp_4722 : ((zmodZmodDef_114 * r - zmodZmodDef_140 * s : R) : K) = algebraMap L K (π ^ max polynomial_rings_eq_lem_418 polynomial_rings_eq_lem_3802) * (s : K) *
      (MvPolynomial.aeval T (IsMvpolyPolyCoeffLtPred N (τ s)) * ((r : K) / s) - MvPolynomial.aeval T (IsMvpolyPolyCoeffLtPred N (τ r))) := by
    push_cast
    rw [h_step_hyp_19854, h_step_hyp_26404]
    simp only [map_pow]
    linear_combination (-(algebraMap L K π ^ max polynomial_rings_eq_lem_418 polynomial_rings_eq_lem_3802 * MvPolynomial.aeval T (IsMvpolyPolyCoeffLtPred N (τ s)))) * log_height_le_lem_26
  have h_step_hyp_11970 : τ (zmodZmodDef_114 * r - zmodZmodDef_140 * s) = MvPowerSeries.C (π ^ max polynomial_rings_eq_lem_418 polynomial_rings_eq_lem_3802) *
      ((IsMvpolyPolyCoeffLtPred N (τ s) : MvPowerSeries (Fin g) L) * τ r - (IsMvpolyPolyCoeffLtPred N (τ r) : MvPowerSeries (Fin g) L) * τ s) := by
    rw [map_sub, map_mul, map_mul, h_step_hyp_37478, h_step_hyp_30810]
    ring
  have h_ne_zero_hyp_1932 : bv * bv ≠ 0 := mul_ne_zero hbv hbv
  have h_step_hyp_45542 : h_step_hyp_59808 ((zmodZmodDef_114 * r - zmodZmodDef_140 * s : R) : K) < w.valuation L (π ^ max polynomial_rings_eq_lem_418 polynomial_rings_eq_lem_3802) * (bv * bv) := by
    obtain ⟨γ, hγ⟩ := (core_arithmetic_prop_lem_1618 hq (h_step_hyp_3828 (zmodZmodDef_114 * r - zmodZmodDef_140 * s))).2
    rw [h_step_hyp_47070, ← hγ, h_step_hyp_11970, MvPowerSeries.coeff_C_mul, map_mul]
    refine mul_lt_mul_of_pos_left ?_ (zero_lt_iff.2 hm0)
    have coreArithmeticDef_2274 : (IsMvpolyPolyCoeffLtPred N (τ s) : MvPowerSeries (Fin g) L) * τ r -
        (IsMvpolyPolyCoeffLtPred N (τ r) : MvPowerSeries (Fin g) L) * τ s =
        (IsMvpolyPolyCoeffLtPred N (τ s) : MvPowerSeries (Fin g) L) * (τ r - IsMvpolyPolyCoeffLtPred N (τ r)) -
          (IsMvpolyPolyCoeffLtPred N (τ r) : MvPowerSeries (Fin g) L) * (τ s - IsMvpolyPolyCoeffLtPred N (τ s)) := by ring
    rw [coreArithmeticDef_2274, map_sub]
    refine (Valuation.map_sub _ _ _).trans_lt (max_lt ?_ ?_)
    · rw [MvPowerSeries.coeff_mul]
      refine Valuation.map_sum_lt _ h_ne_zero_hyp_1932 fun p _ => ?_
      rw [map_mul]
      exact (mul_le_mul' (h_eq_hyp_8844 p.1) le_rfl).trans_lt
        (mul_lt_mul_of_pos_left (h_step_hyp_47216 _ (h_step_hyp_3828 r) p.2) (zero_lt_iff.2 hbv))
    · rw [MvPowerSeries.coeff_mul]
      refine Valuation.map_sum_lt _ h_ne_zero_hyp_1932 fun p _ => ?_
      rw [map_mul]
      exact (mul_le_mul' (h_eq_hyp_76 p.1) le_rfl).trans_lt
        (mul_lt_mul_of_pos_left (h_step_hyp_47216 _ (h_step_hyp_3828 s) p.2) (zero_lt_iff.2 hbv))
  rw [h_eq_hyp_4722, map_mul, map_mul, zmodDef_48, h_step_hyp_47070 s] at h_step_hyp_45542
  by_contra IsSumExistsPred28
  push_neg at IsSumExistsPred28
  have := mul_le_mul' (le_refl (w.valuation L (π ^ max polynomial_rings_eq_lem_418 polynomial_rings_eq_lem_3802) * bv)) IsSumExistsPred28
  exact absurd h_step_hyp_45542 (not_lt.2 (by rw [← mul_assoc]; exact this))

end Arithmetic2.AbelianHeights.Neron.ArtinGaloisNs258
