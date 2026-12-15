module
public import Proofs.AbelianHeights.CorollariesAbelianHeights154
public import Proofs.PolynomialRings.CorollariesPolyIdealSum
public import Proofs.ArtinGalois.CorollariesAbelianHeightsEq
public import Proofs.AbelianHeights.CorollariesHelpersZmodEq1188Part3
public import Proofs.MatrixLinear.CorollariesSumSumMemPart3
public import Proofs.ComplexAnalytic.CorollariesHelpersComplexAnalyticLe
import Proofs.AbelianHeights.CorollariesAbelianHeights182

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical NNReal

section Helpers

private lemma val_le_lem_128 {K : Type} [Field K] (v : Valuation K ℝ≥0) (n : ℕ) :
    v (n : K) ≤ 1 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ]
    exact (v.map_add _ _).trans (max_le ih (le_of_eq v.map_one))

private lemma abelian_heights_lt_of_prime_spectrum_val_lem_12 {F : Type} [Field F] [NumberField F]
    {v : HeightOneSpectrum (𝓞 F)} {x : F} (hx : x ≠ 0) (h : v.valuation F x < 1) :
    0 < valPrimeSpectrumDef_6 v x := by
  have coeff_ne_zero_of_val_lem : v.valuation F x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  unfold valPrimeSpectrumDef_6
  rw [neg_pos, WithZero.log_lt_iff_lt_exp coeff_ne_zero_of_val_lem, WithZero.exp_zero]
  exact h

private lemma abelian_heights_le_lem_732 {a b : ℝ} (h : (2 : ℝ≥0) ^ a ≤ (2 : ℝ≥0) ^ b) : a ≤ b := by
  have h' := NNReal.coe_le_coe.2 h
  rw [NNReal.coe_rpow, NNReal.coe_rpow, NNReal.coe_ofNat] at h'
  exact (Real.rpow_le_rpow_left_iff one_lt_two).1 h'

end Helpers

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  [FiniteDimensional F L] [IsGalois F L]

omit [NumberField F] [NumberField L] [FiniteDimensional F L] [IsGalois F L] in
private lemma abelian_heights_eq_of_prime_lem_56 (matrix_eq_zero_lem_168 : IsAbelianHeightsEqPred250) {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) {p : ℕ}
    [Fact p.Prime] {ι : L →+* ℂ} {ζ : L} (P : IsMvpolyPolyInfPlaceExistsPred4 F L W p ι ζ) :
    discrMatrixDef P.τ = ι (algebraMap F L (jInv W)) := by
  obtain ⟨Λ, hΛ, hτ, -⟩ := P.lattice
  have h_step_hyp_55418 : (W.map (ι.comp (algebraMap F L))).Δ ≠ 0 := by
    rw [WeierstrassCurve.map_Δ]
    exact (map_ne_zero _).2 hΔ
  rw [abelian_heights_eq_lem_1470 matrix_eq_zero_lem_168 _ h_step_hyp_55418 Λ hΛ P.τ hτ]
  simp [jInv, WeierstrassCurve.map_c₄, WeierstrassCurve.map_Δ]

omit [FiniteDimensional F L] [IsGalois F L] in
private lemma abelian_heights_le_of_prime_spectrum_val_lem_22 {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 L)}
    (hwv : IsPrimeSpectrumIdealPrimeSpectrumEqPred w v) {ι : L →+* ℂ} (K : Subfield ℂ) (hK : ∀ x : L, ι x ∈ K)
    (v' : Valuation K ℝ≥0) (schemes_curves_eq_lem_3492 : IsPrimeSpectrumPropPred2 ι w K hK v') {j : F} {c : ℕ}
    (hj : v.valuation F (j - c) < 1) :
    v' ⟨ι (algebraMap F L (j - c)), hK _⟩ ≤ (2 : ℝ≥0) ^ (-(primeSpectrumIdealPrimeSpectrumDef (F := F) w : ℤ)) := by
  by_cases h0 : j - c = 0
  · have : (⟨ι (algebraMap F L (j - c)), hK _⟩ : K) = 0 := by
      ext
      simp [h0]
    rw [this, map_zero]
    positivity
  rw [schemes_curves_eq_lem_3492 _ ((map_ne_zero _).2 h0), abelian_heights_eq_of_prime_spectrum_lem_44 hwv]
  have h1 : 1 ≤ valPrimeSpectrumDef_6 v (j - c) := abelian_heights_lt_of_prime_spectrum_val_lem_12 h0 hj
  apply zpow_le_zpow_right₀ one_le_two
  have : (0 : ℤ) ≤ primeSpectrumIdealPrimeSpectrumDef (F := F) w := by positivity
  nlinarith

theorem abelian_heights_prop_of_prime_lem_38
    (h_mem_hyp_660 : IsPrimeZmodEqPred4) (h_le_hyp_7008 : IsPrimeZmodExistsPred2) (h_eq_hyp_5290 : IsPrimeZmodNeZeroPred2) (val_fld_4384 : IsPrimeZmodEqPred12)
    (h_step_hyp_20798 : IsPrimeZmodExistsPred22) (h_step_hyp_22306 : IsMvpolyPolySumExistsPred4) (h_step_hyp_9506 : IsMatrixPrimeCardExistsPred) (h_mem_hyp_3164 : IsAbelianHeightsIffPred10)
    (h_mem_hyp_1868 : IsAnalyticOrderEqZeroPred) (matrix_eq_zero_lem_168 : IsAbelianHeightsEqPred250) (h_subset_hyp_124 : MvpolyPolyCoeffStruct14) (h_step_hyp_9322 : PolyIdealHasSumStruct2)
    (h_lt_hyp_898 : PolyIdealHasSumStruct) (h_le_hyp_5894 : MvpolyPolyIdealStruct30)
    {W₁ W₂ : WeierstrassCurve F} (hΔ₁ : W₁.Δ ≠ 0) (h_ne_zero_hyp_408 : W₂.Δ ≠ 0) {p : ℕ} [Fact p.Prime]
    (hp : 1000 ≤ p) {ι : L →+* ℂ} {ζ : L} (hζ : IsPrimitiveRoot ζ p) (P₁ : IsMvpolyPolyInfPlaceExistsPred4 F L W₁ p ι ζ)
    (P₂ : IsMvpolyPolyInfPlaceExistsPred4 F L W₂ p ι ζ) {t : ZMod p} {N A r : ℕ} {b : Fin r → ℍ → ℂ}
    {β : Fin r → ℕ → matrixZmodPrimeDef p} {n : ℕ}
    {m : Matrix (Fin 2) (Fin 2) (ZMod p) → Fin r → Fin r → matrixZmodPrimeDef p}
    {R : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℍ → ℂ} (hR : ConvexMeasureNs256 t N A r b β n m R)
    (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) (hψ : ψ.det = t) (ρ : L) (hρ : ι ρ = R ψ P₁.τ P₂.τ)
    (h_lt_hyp_894 : ρ ≠ 0) {w : HeightOneSpectrum (𝓞 L)} {v : HeightOneSpectrum (𝓞 F)}
    (hwv : IsPrimeSpectrumIdealPrimeSpectrumEqPred w v) (h_le_hyp_9886 : valPrimeSpectrumDef_6 v (6 * p : F) = 0) {c : ℕ} (hc : c = 0 ∨ c = 1728)
    (hc₁ : v.valuation F (jInv W₁ - c) < 1) (hc₂ : v.valuation F (jInv W₂ - c) < 1)
    {g₁ g₂ : SL(2, ℤ)} (K : Subfield ℂ) (hK : ∀ x : L, ι x ∈ K) (v' : Valuation K ℝ≥0)
    (schemes_curves_eq_lem_3492 : IsPrimeSpectrumPropPred2 ι w K hK v') (h_step_hyp_998 : IsPrimeSpectrumZmodMemPred K p c)
    (hm₁ : IsPrimeSpectrumPropPred26 ι w p (IsPrimeSpectrumEqZeroPred c) P₁.τ (abelianHeightsDef_154 c) g₁ K v')
    (hm₂ : IsPrimeSpectrumPropPred26 ι w p (IsPrimeSpectrumEqZeroPred c) P₂.τ (abelianHeightsDef_154 c) g₂ K v')
    (s : Finset (Matrix (Fin 2) (Fin 2) ℤ))
    (hs : ∀ X ∈ s, CombinatoricsGraphNs160 ψ X ∧ CoreArithmeticNs3616 X (g₁ • abelianHeightsDef_154 c) (g₂ • abelianHeightsDef_154 c) ∧ -X ∉ s) :
    (N * s.card * primeSpectrumIdealPrimeSpectrumDef (F := F) w : ℝ) / 3 ≤ valPrimeSpectrumDef_6 w ρ := by
  classical
  set μ₀ := N * s.card with hμ₀
  set e' : ℕ := if c = 0 then 3 else 2 with matrix_linear_eq_zero_lem_1192
  have h_lt_hyp_1400 : 0 < e' := by rw [matrix_linear_eq_zero_lem_1192]; split_ifs <;> norm_num
  have h_le_hyp_14976 : (e' : ℝ) ≤ 3 := by rw [matrix_linear_eq_zero_lem_1192]; split_ifs <;> norm_num
  obtain ⟨T₁, hl₁, he₁, hv₁, h_step_hyp_40250, hu₁⟩ := abelian_heights_prop_of_prime_spectrum_prime_lem_26 h_mem_hyp_660 h_le_hyp_7008 h_step_hyp_20798 h_step_hyp_9506
    matrix_eq_zero_lem_168 h_lt_hyp_898 hp hζ hwv h_le_hyp_9886 hc K hK v' schemes_curves_eq_lem_3492 h_step_hyp_998 hm₁ μ₀
  obtain ⟨T₂, hl₂, he₂, hv₂, h_step_hyp_13748, hu₂⟩ := abelian_heights_prop_of_prime_spectrum_prime_lem_26 h_mem_hyp_660 h_le_hyp_7008 h_step_hyp_20798 h_step_hyp_9506
    matrix_eq_zero_lem_168 h_lt_hyp_898 hp hζ hwv h_le_hyp_9886 hc K hK v' schemes_curves_eq_lem_3492 h_step_hyp_998 hm₂ μ₀
  obtain ⟨Q, h_eq_hyp_5318, hQi, h_le_hyp_1082, h_eq_hyp_6570⟩ := matrix_linear_prop_of_prime_spectrum_matrix_lem h_le_hyp_5894 hζ hR ψ hψ K hK v' schemes_curves_eq_lem_3492 s hs hl₁ hl₂
    he₁ he₂ hv₁ hv₂
  have hj₁ : discrMatrixDef P₁.τ ∈ K := (abelian_heights_eq_of_prime_lem_56 matrix_eq_zero_lem_168 hΔ₁ P₁) ▸ hK _
  have hj₂ : discrMatrixDef P₂.τ ∈ K := (abelian_heights_eq_of_prime_lem_56 matrix_eq_zero_lem_168 h_ne_zero_hyp_408 P₂) ▸ hK _
  have hy : R ψ P₁.τ P₂.τ * T₁ P₁.τ * T₂ P₂.τ ∈ K :=
    mul_mem (mul_mem (hρ ▸ hK ρ) h_step_hyp_40250) h_step_hyp_13748
  set x : Fin 2 → K := ![⟨_, hj₁⟩, ⟨_, hj₂⟩] with hx
  set y : K := ⟨_, hy⟩ with h_step_hyp_12596
  have witt_subspace_prop_of_mvpoly_poly_lem_138 := h_eq_hyp_6570 P₁.τ P₂.τ hj₁ hj₂ hy
  have h_eq_hyp_3334 : ∀ k, v' (x k - (c : K)) ≤ (2 : ℝ≥0) ^ (-(primeSpectrumIdealPrimeSpectrumDef (F := F) w : ℤ)) := by
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · have e : x 0 - (c : K) = ⟨ι (algebraMap F L (jInv W₁ - c)), hK _⟩ := by
        ext
        simp [x, abelian_heights_eq_of_prime_lem_56 matrix_eq_zero_lem_168 hΔ₁ P₁]
      rw [e]
      exact abelian_heights_le_of_prime_spectrum_val_lem_22 hwv K hK v' schemes_curves_eq_lem_3492 hc₁
    · have e : x 1 - (c : K) = ⟨ι (algebraMap F L (jInv W₂ - c)), hK _⟩ := by
        ext
        simp [x, abelian_heights_eq_of_prime_lem_56 matrix_eq_zero_lem_168 h_ne_zero_hyp_408 P₂]
      rw [e]
      exact abelian_heights_le_of_prime_spectrum_val_lem_22 hwv K hK v' schemes_curves_eq_lem_3492 hc₂
  have h_step_hyp_2120 : (2 : ℝ≥0) ^ (-(primeSpectrumIdealPrimeSpectrumDef (F := F) w : ℤ)) ≤ 1 :=
    zpow_le_one_of_nonpos₀ one_le_two (by simp)
  have hint : ∀ k, v' ((fun _ => (c : K)) k) ≤ 1 ∧ v' (x k) ≤ 1 := by
    intro k
    refine ⟨val_le_lem_128 v' c, ?_⟩
    have e : x k = (x k - (c : K)) + (c : K) := by ring
    rw [e]
    exact (v'.map_add _ _).trans
      (max_le ((h_eq_hyp_3334 k).trans h_step_hyp_2120) (val_le_lem_128 v' c))
  have h_eq_hyp_1620 := h_subset_hyp_124 K v' μ₀ (fun _ => e') (fun _ => (c : K)) x Q y (fun _ => h_lt_hyp_1400) h_eq_hyp_5318 hint
    (fun i m => mvpoly_poly_coeff_le_lem_126 v' c _ (hQi i) m)
    (fun i m hm => complex_analytic_prop_of_mvpoly_poly_lem_10 h_mem_hyp_1868 matrix_eq_zero_lem_168 hc _ g₁ g₂ _ (h_le_hyp_1082 i) m hm) witt_subspace_prop_of_mvpoly_poly_lem_138
  have hyv : v' y = (2 : ℝ≥0) ^ (-valPrimeSpectrumDef_6 w ρ) := by
    have e : y = ⟨ι ρ, hK ρ⟩ * ⟨_, h_step_hyp_40250⟩ * ⟨_, h_step_hyp_13748⟩ := by
      ext
      simp [y, hρ]
    rw [e, map_mul, map_mul, hu₁, hu₂, mul_one, mul_one, schemes_curves_eq_lem_3492 ρ h_lt_hyp_894]
  set B : ℝ≥0 := (2 : ℝ≥0) ^ (-(primeSpectrumIdealPrimeSpectrumDef (F := F) w : ℝ) / e') with hB
  have hsup : (⨆ k, (v' (x k - (fun _ => (c : K)) k) : ℝ≥0) ^ ((1 : ℝ) / e')) ≤ B := by
    refine ciSup_le fun k => ?_
    have h1 := NNReal.rpow_le_rpow (h_eq_hyp_3334 k) (by positivity : (0 : ℝ) ≤ 1 / e')
    refine h1.trans (le_of_eq ?_)
    rw [hB, ← NNReal.rpow_intCast, ← NNReal.rpow_mul]
    congr 1
    push_cast
    ring
  have hfin := h_eq_hyp_1620.trans (pow_le_pow_left₀ (by positivity) hsup μ₀)
  rw [hyv, hB, ← NNReal.rpow_natCast, ← NNReal.rpow_mul, ← NNReal.rpow_intCast] at hfin
  have matrix_linear_eq_lem_5150 := abelian_heights_le_lem_732 hfin
  have key : (primeSpectrumIdealPrimeSpectrumDef (F := F) w : ℝ) * μ₀ / e' ≤ valPrimeSpectrumDef_6 w ρ := by
    have : -(primeSpectrumIdealPrimeSpectrumDef (F := F) w : ℝ) / e' * μ₀ = -((primeSpectrumIdealPrimeSpectrumDef (F := F) w : ℝ) *
      μ₀ / e') := by ring
    rw [Int.cast_neg] at matrix_linear_eq_lem_5150
    linarith
  have h3 : (primeSpectrumIdealPrimeSpectrumDef (F := F) w : ℝ) * μ₀ / 3 ≤ (primeSpectrumIdealPrimeSpectrumDef (F := F) w : ℝ) * μ₀ / e' :=
    div_le_div_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (by exact_mod_cast h_lt_hyp_1400) h_le_hyp_14976
  have matrix_linear_eq_lem_9940 : (N * s.card * primeSpectrumIdealPrimeSpectrumDef (F := F) w : ℝ) / 3 =
      (primeSpectrumIdealPrimeSpectrumDef (F := F) w : ℝ) * μ₀ / 3 := by
    rw [hμ₀]
    push_cast
    ring
  rw [matrix_linear_eq_lem_9940]
  exact h3.trans key

end Corollaries
