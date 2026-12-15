module
public import Proofs.AbelianHeights.CorollariesTorsionPrimeSpectrumAbs
public import Proofs.AbelianHeights.CorollariesAbelianHeights192Part2
public import Proofs.PolynomialRings.CorollariesPolyIdealSum
public import Proofs.CoreArithmetic.CorollariesMatrixDetPrime
public import Proofs.ArtinGalois.CorollariesAbelianHeightsEq
public import Proofs.AbelianHeights.CorollariesAbelianHeights154
public import Proofs.AbelianHeights.CorollariesTorsionAbelianHeightsLePart2
public import Proofs.AbelianHeights.CorollariesLinearMvpolyPoly812Part2
public import Proofs.AbelianHeights.CorollariesHelpersMatrixLinearEqPart2
public import Proofs.MatrixLinear.CorollariesMatrixLinearEq
public import Proofs.MatrixLinear.CorollariesHelpersAbelianHeightsNePart2
public import Proofs.AbelianHeights.CorollariesHelpersLe128Part2
public import Proofs.AbelianHeights.CorollariesZmodEq778Part2

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical NNReal

section Helpers

variable {p : ℕ} [Fact p.Prime]

private lemma val_le_of_prime_spectrum_lem_8 {K : Type} [Field K] [NumberField K]
    {v : HeightOneSpectrum (𝓞 K)} {x : K} (h : 0 ≤ valPrimeSpectrumDef_6 v x) : v.valuation K x ≤ 1 := by
  have h' : WithZero.log (v.valuation K x) ≤ 0 := by
    unfold valPrimeSpectrumDef_6 at h
    linarith
  simpa using WithZero.le_exp_of_log_le h'

lemma zmod_eq_lem_542 (g U : SL(2, ℤ)) :
    ((g * U * g⁻¹).1.map ((↑) : ℤ → ZMod p)).trace = (U.1.trace : ZMod p) := by
  have h : (g * U * g⁻¹).1.trace = U.1.trace := by
    have hg : (g⁻¹).1 * g.1 = 1 := congrArg Subtype.val (inv_mul_cancel g)
    rw [show (g * U * g⁻¹).1 = g.1 * U.1 * (g⁻¹).1 from rfl, Matrix.trace_mul_cycle, hg,
      Matrix.one_mul]
  rw [← h, Matrix.trace_fin_two, Matrix.trace_fin_two]
  simp

lemma abelian_heights_ne_of_zmod_lem {g U : SL(2, ℤ)}
    (h : ∀ s : ZMod p, (g * U * g⁻¹).1.map ((↑) : ℤ → ZMod p) ≠ s • 1) : ∀ s : ℤ, U.1 ≠ s • 1 := by
  intro s hs
  apply h s
  have e : (g * U * g⁻¹).1 = s • 1 := by
    have hg : g.1 * (g⁻¹).1 = 1 := congrArg Subtype.val (mul_inv_cancel g)
    rw [show (g * U * g⁻¹).1 = g.1 * U.1 * (g⁻¹).1 from rfl, hs, Matrix.mul_smul, Matrix.mul_one,
      Matrix.smul_mul, hg]
  ext i j
  rw [Matrix.map_apply, e]
  simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs <;> simp

end Helpers

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  [FiniteDimensional F L] [IsGalois F L]

lemma abelian_heights_prop_of_prime_spectrum_prime_lem_16
    (h_mem_hyp_660 : IsPrimeZmodEqPred4) (h_le_hyp_7008 : IsPrimeZmodExistsPred2) (val_fld_4384 : IsPrimeZmodEqPred12) (h_step_hyp_20798 : IsPrimeZmodExistsPred22)
    (h_step_hyp_22306 : IsMvpolyPolySumExistsPred4) (h_step_hyp_9506 : IsMatrixPrimeCardExistsPred) (h_mem_hyp_3164 : IsAbelianHeightsIffPred10) (matrix_eq_zero_lem_168 : IsAbelianHeightsEqPred250)
    (h_step_hyp_9322 : PolyIdealHasSumStruct2) (h_lt_hyp_898 : PolyIdealHasSumStruct)
    {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) {p : ℕ} [Fact p.Prime] (hp : 37 ≤ p) {ι : L →+* ℂ}
    {ζ : L} (hζ : IsPrimitiveRoot ζ p) (P : IsMvpolyPolyInfPlaceExistsPred4 F L W p ι ζ) {w : HeightOneSpectrum (𝓞 L)}
    {v : HeightOneSpectrum (𝓞 F)} (hwv : IsPrimeSpectrumIdealPrimeSpectrumEqPred w v) (h_le_hyp_9886 : valPrimeSpectrumDef_6 v (6 * p : F) = 0)
    (hj : v.valuation F (jInv W) ≤ 1) {σ : L ≃ₐ[F] L} {M : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (hσ : IsInertiaAt w σ) (hM : AbelianHeightsOrderNs P.e σ M) (hns : ∀ s : ZMod p, M ≠ s • 1) :
    ∃ c : ℕ, (c = 0 ∨ c = 1728) ∧ v.valuation F (jInv W - c) < 1 := by
  by_contra coeff_ne_zero_of_val_lem
  push Not at coeff_ne_zero_of_val_lem
  have h0 := coeff_ne_zero_of_val_lem 0 (Or.inl rfl)
  have h1728 := coeff_ne_zero_of_val_lem 1728 (Or.inr rfl)
  simp only [Nat.cast_zero, sub_zero, Nat.cast_ofNat] at h0 h1728
  obtain ⟨s, hs⟩ := abelian_heights_prop_of_prime_spectrum_prime_lem_14 h_mem_hyp_660 h_le_hyp_7008 val_fld_4384 h_step_hyp_20798 h_step_hyp_22306 h_step_hyp_9506 h_mem_hyp_3164 matrix_eq_zero_lem_168 h_step_hyp_9322 h_lt_hyp_898 hΔ hp hζ
    P hwv h_le_hyp_9886 hj (not_lt.2 h0) (not_lt.2 h1728) hσ hM
  exact hns s hs

lemma abelian_heights_eq_zero_of_prime_spectrum_prime_lem (h_mem_hyp_660 : IsPrimeZmodEqPred4) (h_le_hyp_7008 : IsPrimeZmodExistsPred2)
    (h_step_hyp_20798 : IsPrimeZmodExistsPred22) (h_step_hyp_22306 : IsMvpolyPolySumExistsPred4) (h_lt_hyp_898 : PolyIdealHasSumStruct) (matrix_eq_zero_lem_168 : IsAbelianHeightsEqPred250)
    (ι : L →+* ℂ) (w : HeightOneSpectrum (𝓞 L)) (p : ℕ) [Fact p.Prime] :
    ∃ (K : Subfield ℂ) (hK : ∀ x : L, ι x ∈ K) (v' : Valuation K ℝ≥0), IsPrimeSpectrumPropPred2 ι w K hK v' ∧
      ∀ c : ℕ, (c = 0 ∨ c = 1728) → IsPrimeSpectrumZmodMemPred K p c := by
  obtain ⟨S₀, h_eq_hyp_2056, h_step_hyp_34272, h_step_hyp_640⟩ :=
    zmod_mem_of_prime_lem h_mem_hyp_660 h_le_hyp_7008 h_step_hyp_20798 h_step_hyp_22306 h_lt_hyp_898 matrix_eq_zero_lem_168 p (c := 0) (Or.inl rfl)
  obtain ⟨S₁, hS₁, h_step_hyp_36756, h_measurable_hyp_104⟩ :=
    zmod_mem_of_prime_lem h_mem_hyp_660 h_le_hyp_7008 h_step_hyp_20798 h_step_hyp_22306 h_lt_hyp_898 matrix_eq_zero_lem_168 p (c := 1728) (Or.inr rfl)
  have h_sum_hyp_320 : ∀ s ∈ S₀ ∪ S₁, IsAlgebraic ℚ s := by
    rintro s (hs | hs)
    exacts [h_step_hyp_34272 s hs, h_step_hyp_36756 s hs]
  obtain ⟨K, hK, v', hSK, schemes_curves_eq_lem_3492⟩ := abelian_heights_exists_of_prime_spectrum_lem_4 ι w (S₀ ∪ S₁) (h_eq_hyp_2056.union hS₁) h_sum_hyp_320
  refine ⟨K, hK, v', schemes_curves_eq_lem_3492, fun c hc γ k a b => ?_⟩
  rcases hc with rfl | rfl
  · exact ⟨hSK (Set.mem_union_left _ (h_step_hyp_640 γ k a b).1), hSK (Set.mem_union_left _ (h_step_hyp_640 γ k a b).2)⟩
  · exact ⟨hSK (Set.mem_union_right _ (h_measurable_hyp_104 γ k a b).1),
      hSK (Set.mem_union_right _ (h_measurable_hyp_104 γ k a b).2)⟩

theorem abelian_heights_prop_lem_74
    (h_mem_hyp_660 : IsPrimeZmodEqPred4) (h_le_hyp_7008 : IsPrimeZmodExistsPred2) (h_eq_hyp_5290 : IsPrimeZmodNeZeroPred2) (val_fld_4384 : IsPrimeZmodEqPred12)
    (h_step_hyp_20798 : IsPrimeZmodExistsPred22) (h_step_hyp_22306 : IsMvpolyPolySumExistsPred4) (h_step_hyp_9506 : IsMatrixPrimeCardExistsPred) (h_mem_hyp_3164 : IsAbelianHeightsIffPred10)
    (h_mem_hyp_1868 : IsAnalyticOrderEqZeroPred) (matrix_eq_zero_lem_168 : IsAbelianHeightsEqPred250) (h_subset_hyp_124 : MvpolyPolyCoeffStruct14) (h_step_hyp_9322 : PolyIdealHasSumStruct2)
    (h_lt_hyp_898 : PolyIdealHasSumStruct) (h_le_hyp_5894 : MvpolyPolyIdealStruct30)
    (h_step_hyp_40032 : IsMatrixDetPrimeExistsPred6) (h_step_hyp_11294 : IsMatrixDetPrimeEqZeroPred)
    {W₁ W₂ : WeierstrassCurve F} (hΔ₁ : W₁.Δ ≠ 0) (h_ne_zero_hyp_408 : W₂.Δ ≠ 0) {p : ℕ} [Fact p.Prime]
    (h_le_hyp_2166 : 100 ≤ p) {ι : L →+* ℂ} {ζ : L} (hζ : IsPrimitiveRoot ζ p) (P₁ : IsMvpolyPolyInfPlaceExistsPred4 F L W₁ p ι ζ)
    (P₂ : IsMvpolyPolyInfPlaceExistsPred4 F L W₂ p ι ζ) {t : ZMod p} {N A r : ℕ} {b : Fin r → ℍ → ℂ}
    {β : Fin r → ℕ → matrixZmodPrimeDef p} {n : ℕ}
    {m : Matrix (Fin 2) (Fin 2) (ZMod p) → Fin r → Fin r → matrixZmodPrimeDef p}
    {R : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℍ → ℂ} (hR : ConvexMeasureNs256 t N A r b β n m R)
    (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) (hψ : ψ.det = t) (ht : t ≠ 0) (ρ : L) (hρ : ι ρ = R ψ P₁.τ P₂.τ) (h_lt_hyp_894 : ρ ≠ 0)
    {w : HeightOneSpectrum (𝓞 L)} {v : HeightOneSpectrum (𝓞 F)} (hwv : IsPrimeSpectrumIdealPrimeSpectrumEqPred w v)
    (h_le_hyp_9886 : valPrimeSpectrumDef_6 v (6 * p : F) = 0)
    (h₁ : 0 ≤ valPrimeSpectrumDef_6 v (jInv W₁)) (h₂ : 0 ≤ valPrimeSpectrumDef_6 v (jInv W₂))
    (h_step_hyp_32562 : IsPrimeSpectrumLtPred v (jInv W₁) ∨ IsPrimeSpectrumLtPred v (jInv W₂))
    (h_eq_hyp_1154 : ∃ (σ : L ≃ₐ[F] L) (M₁ M₂ : Matrix (Fin 2) (Fin 2) (ZMod p)), IsInertiaAt w σ ∧
      AbelianHeightsOrderNs P₁.e σ M₁ ∧ AbelianHeightsOrderNs P₂.e σ M₂ ∧ (∀ s : ZMod p, M₁ ≠ s • 1) ∧
      IsPrimeSpectrumZmodMatrixExistsPred ψ M₁ M₂)
    (hτ : P₁.τ = P₂.τ ∨ ∀ (σ : L ≃ₐ[F] L) (M₁ M₂ : Matrix (Fin 2) (Fin 2) (ZMod p)),
      AbelianHeightsOrderNs P₁.e σ M₁ → AbelianHeightsOrderNs P₂.e σ M₂ → ψ * M₁ = M₂ * ψ) :
    PrimeSpectrumMatrixDetStruct p A N ρ (algebraMap F L (jInv W₁)) (algebraMap F L (jInv W₂)) w
      (primeSpectrumIdealPrimeSpectrumDef (F := F) w * abelianHeightsDef_494 p) := by
  obtain ⟨σ, M₁, M₂, hσ, hM₁, hM₂, hns, hcomp⟩ := h_eq_hyp_1154
  have hv₁ := val_le_of_prime_spectrum_lem_8 h₁
  have hv₂ := val_le_of_prime_spectrum_lem_8 h₂
  have h_ne_zero_hyp_1598 : ψ.det ≠ 0 := hψ ▸ ht
  have diff_det_eq_of_matrix_lem_6 : IsUnit ψ.det := isUnit_iff_ne_zero.2 h_ne_zero_hyp_1598
  have h_integrable_hyp_66 : IsUnit ψ := (Matrix.isUnit_iff_isUnit_det ψ).2 diff_det_eq_of_matrix_lem_6
  have h_step_hyp_19376 : ∀ s : ZMod p, M₂ ≠ s • 1 := by
    intro s hs
    rcases hcomp with h | ⟨h, -⟩
    · apply hns s
      refine h_integrable_hyp_66.mul_left_cancel ?_
      rw [h, hs, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
    · exact hns s (h.trans hs)
  have matrix_linear_mem_lem_1702 : M₁.trace = M₂.trace := by
    rcases hcomp with h | ⟨h, -⟩
    · have e : M₂ = ψ * M₁ * ψ⁻¹ := by
        rw [h, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ diff_det_eq_of_matrix_lem_6, Matrix.mul_one]
      rw [e, Matrix.trace_mul_cycle, Matrix.nonsing_inv_mul _ diff_det_eq_of_matrix_lem_6, Matrix.one_mul]
    · rw [h]
  have hp : 37 ≤ p := by omega
  obtain ⟨c₁, hc₁, h_step_hyp_41536⟩ := abelian_heights_prop_of_prime_spectrum_prime_lem_16 h_mem_hyp_660 h_le_hyp_7008 val_fld_4384 h_step_hyp_20798 h_step_hyp_22306 h_step_hyp_9506 h_mem_hyp_3164 matrix_eq_zero_lem_168 h_step_hyp_9322 h_lt_hyp_898 hΔ₁ hp hζ
    P₁ hwv h_le_hyp_9886 hv₁ hσ hM₁ hns
  obtain ⟨c₂, hc₂, h_step_hyp_23528⟩ := abelian_heights_prop_of_prime_spectrum_prime_lem_16 h_mem_hyp_660 h_le_hyp_7008 val_fld_4384 h_step_hyp_20798 h_step_hyp_22306 h_step_hyp_9506 h_mem_hyp_3164 matrix_eq_zero_lem_168 h_step_hyp_9322 h_lt_hyp_898 h_ne_zero_hyp_408 hp hζ
    P₂ hwv h_le_hyp_9886 hv₂ hσ hM₂ h_step_hyp_19376
  obtain ⟨K, hK, v', schemes_curves_eq_lem_3492, h_step_hyp_998⟩ :=
    abelian_heights_eq_zero_of_prime_spectrum_prime_lem h_mem_hyp_660 h_le_hyp_7008 h_step_hyp_20798 h_step_hyp_22306 h_lt_hyp_898 matrix_eq_zero_lem_168 ι w p
  obtain ⟨g₁, hm₁⟩ := abelian_heights_prop_of_prime_spectrum_prime_lem_4 h_mem_hyp_660 h_le_hyp_7008 val_fld_4384 h_step_hyp_20798 h_step_hyp_22306 h_mem_hyp_3164 matrix_eq_zero_lem_168 h_step_hyp_9322 h_lt_hyp_898 hΔ₁ hp hζ P₁ hwv h_le_hyp_9886
    hc₁ h_step_hyp_41536 K hK v' schemes_curves_eq_lem_3492 (h_step_hyp_998 c₁ hc₁)
  obtain ⟨g₂', h_step_hyp_32528⟩ := abelian_heights_prop_of_prime_spectrum_prime_lem_4 h_mem_hyp_660 h_le_hyp_7008 val_fld_4384 h_step_hyp_20798 h_step_hyp_22306 h_mem_hyp_3164 matrix_eq_zero_lem_168 h_step_hyp_9322 h_lt_hyp_898 h_ne_zero_hyp_408 hp hζ P₂ hwv h_le_hyp_9886
    hc₂ h_step_hyp_23528 K hK v' schemes_curves_eq_lem_3492 (h_step_hyp_998 c₂ hc₂)
  obtain ⟨U₁, hU₁, h_step_hyp_29506⟩ := abelian_heights_prop_of_prime_spectrum_prime_lem_22 h_mem_hyp_660 h_le_hyp_7008 h_eq_hyp_5290 val_fld_4384 h_step_hyp_20798 h_step_hyp_9506 matrix_eq_zero_lem_168 h_step_hyp_9322 h_lt_hyp_898
    hΔ₁ hp hζ P₁ hwv h_le_hyp_9886 hv₁ hc₁ K hK v' schemes_curves_eq_lem_3492 (h_step_hyp_998 c₁ hc₁) hm₁ hσ hM₁
  obtain ⟨h_step_hyp_43716, h_step_hyp_49122, h_step_hyp_25016⟩ := abelian_heights_prop_of_prime_spectrum_prime_lem_22 h_mem_hyp_660 h_le_hyp_7008 h_eq_hyp_5290 val_fld_4384 h_step_hyp_20798 h_step_hyp_9506 matrix_eq_zero_lem_168 h_step_hyp_9322 h_lt_hyp_898
    h_ne_zero_hyp_408 hp hζ P₂ hwv h_le_hyp_9886 hv₂ hc₂ K hK v' schemes_curves_eq_lem_3492 (h_step_hyp_998 c₂ hc₂) h_step_hyp_32528 hσ hM₂
  have hc : c₁ = c₂ := by
    have e : ((U₁.1.trace : ℤ) : ZMod p) = ((h_step_hyp_43716.1.trace : ℤ) : ZMod p) := by
      rw [← zmod_eq_lem_542 g₁ U₁, ← zmod_eq_lem_542 g₂' h_step_hyp_43716, ← h_step_hyp_29506, ← h_step_hyp_25016, matrix_linear_mem_lem_1702]
    have t₁ := matrix_linear_ne_zero_lem_180 c₁ U₁ hU₁ (abelian_heights_ne_of_zmod_lem (h_step_hyp_29506 ▸ hns))
    have t₂ := matrix_linear_ne_zero_lem_180 c₂ h_step_hyp_43716 h_step_hyp_49122 (abelian_heights_ne_of_zmod_lem (h_step_hyp_25016 ▸ h_step_hyp_19376))
    rcases hc₁ with rfl | rfl <;> rcases hc₂ with rfl | rfl
    · rfl
    · rcases t₁.1 rfl with h | h <;> rw [h, t₂.2 (by norm_num)] at e <;> simp at e
    · rcases t₂.1 rfl with h | h <;> rw [h, t₁.2 (by norm_num)] at e <;> simp at e
    · rfl
  subst hc
  obtain ⟨g₂, hm₂, hg⟩ : ∃ g₂ : SL(2, ℤ),
      IsPrimeSpectrumPropPred26 ι w p (IsPrimeSpectrumEqZeroPred c₁) P₂.τ (abelianHeightsDef_154 c₁) g₂ K v' ∧
        (ψ * M₁ = M₂ * ψ ∨ g₁ = g₂) := by
    rcases hτ with h | h
    · exact ⟨g₁, h ▸ hm₁, Or.inr rfl⟩
    · exact ⟨g₂', h_step_hyp_32528, Or.inl (h σ M₁ M₂ hM₁ hM₂)⟩
  obtain ⟨U₂, hU₂, h_step_hyp_6146⟩ := abelian_heights_prop_of_prime_spectrum_prime_lem_22 h_mem_hyp_660 h_le_hyp_7008 h_eq_hyp_5290 val_fld_4384 h_step_hyp_20798 h_step_hyp_9506 matrix_eq_zero_lem_168 h_step_hyp_9322 h_lt_hyp_898
    h_ne_zero_hyp_408 hp hζ P₂ hwv h_le_hyp_9886 hv₂ hc₁ K hK v' schemes_curves_eq_lem_3492 (h_step_hyp_998 c₁ hc₁) hm₂ hσ hM₂
  obtain ⟨s, hcard, hs⟩ := matrix_linear_prop_of_matrix_det_lem_76 h_step_hyp_40032 h_step_hyp_11294 h_le_hyp_2166 c₁ hU₁ hU₂ h_ne_zero_hyp_1598
    (by rw [← h_step_hyp_29506]; exact hns) (by rw [← h_step_hyp_29506, ← h_step_hyp_6146]; exact hcomp)
    (by rw [← h_step_hyp_29506, ← h_step_hyp_6146]; exact hg)
  have h_eq_hyp_1620 := abelian_heights_prop_of_prime_lem_38 h_mem_hyp_660 h_le_hyp_7008 h_eq_hyp_5290 val_fld_4384 h_step_hyp_20798 h_step_hyp_22306 h_step_hyp_9506 h_mem_hyp_3164 h_mem_hyp_1868 matrix_eq_zero_lem_168 h_subset_hyp_124 h_step_hyp_9322 h_lt_hyp_898 h_le_hyp_5894
    hΔ₁ h_ne_zero_hyp_408 hp hζ P₁ P₂ hR ψ hψ ρ hρ h_lt_hyp_894 hwv h_le_hyp_9886 hc₁ h_step_hyp_41536 h_step_hyp_23528 K hK v' schemes_curves_eq_lem_3492 (h_step_hyp_998 c₁ hc₁) hm₁ hm₂
    (hR.order ψ _ _ s hψ hs)
  replace h_eq_hyp_1620 := (div_le_div_of_nonneg_left (b := 3) (by positivity) (by split_ifs <;> norm_num)
    (by split_ifs <;> norm_num)).trans h_eq_hyp_1620
  push_cast at h_eq_hyp_1620
  have hb : ∀ j : F, 0 ≤ valPrimeSpectrumDef_6 v j → min 0 (valPrimeSpectrumDef_6 w (algebraMap F L j) : ℝ) = 0 := by
    intro j hj
    rw [abelian_heights_eq_of_prime_spectrum_lem_44 hwv]
    have : (0 : ℤ) ≤ primeSpectrumIdealPrimeSpectrumDef (F := F) w * valPrimeSpectrumDef_6 v j := mul_nonneg (by positivity) hj
    exact min_eq_left (by exact_mod_cast this)
  unfold PrimeSpectrumMatrixDetStruct primeSpectrumPrimeSpectrumDef_8 abelianHeightsDef_494
  rw [hb _ h₁, hb _ h₂, ← hcard]
  have e : (N : ℝ) * (primeSpectrumIdealPrimeSpectrumDef (F := F) w * ((s.card : ℝ) / 3)) =
      (N * s.card * primeSpectrumIdealPrimeSpectrumDef (F := F) w : ℝ) / 3 := by ring
  linarith

end Corollaries
