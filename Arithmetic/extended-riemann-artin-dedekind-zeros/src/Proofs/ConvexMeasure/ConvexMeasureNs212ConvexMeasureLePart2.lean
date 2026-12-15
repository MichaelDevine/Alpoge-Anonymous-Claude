module
public import Proofs.ConvexMeasure.ConvexMeasureNs1782CardZmodLe
public import Proofs.ConvexMeasure.ConvexMeasureNs212ConvexMeasureLog
public import Proofs.ConvexMeasure.ConvexMeasureNs212ExpLe304
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesBasicConvexMeasureEq
public import Proofs.CoreArithmetic.AnalyticZeroFreeMono

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.MatrixLinearNs28.ConvexMeasureNs212

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.Filter

theorem convex_measure_le_lem_3072 {Θ T : ℝ} {K j r : ℕ} (hΘ : 1 ≤ Θ) (hT : Θ ^ K ≤ T) (hr : r ≠ 0) (hj : j * r ≤ K) :
    Θ ^ j ≤ T ^ (1 / r : ℝ) := by
  have h0 : (0 : ℝ) ≤ Θ := by linarith
  calc Θ ^ j = ((Θ ^ j) ^ r) ^ ((r : ℝ)⁻¹) := (Real.pow_rpow_inv_natCast (by positivity) hr).symm
    _ ≤ (Θ ^ K) ^ ((r : ℝ)⁻¹) :=
        Real.rpow_le_rpow (by positivity) (by rw [← pow_mul]; exact pow_le_pow_right₀ hΘ hj) (by positivity)
    _ ≤ T ^ ((r : ℝ)⁻¹) := Real.rpow_le_rpow (by positivity) hT (by positivity)
    _ = T ^ (1 / r : ℝ) := by rw [one_div]

theorem log_le_lem_648 {Θ T : ℝ} {K : ℕ} (hΘ : 100 ≤ Θ) (hT : Θ ^ K ≤ T) (hK : 20000 ≤ K) :
    T ^ (1 / 2000 : ℝ) + 21 * Real.log T ≤ T ^ (1 / 1000 : ℝ) := by
  have h_le_hyp_10286 : (1 : ℝ) ≤ Θ := by linarith
  have h_step_hyp_8388 : Θ ^ 10 ≤ T ^ (1 / 2000 : ℝ) := by
    have h := convex_measure_le_lem_3072 (j := 10) (r := 2000) h_le_hyp_10286 hT (by norm_num) (by omega)
    norm_num at h ⊢
    exact h
  have val_fld_2864 : 0 < T := lt_of_lt_of_le (by positivity) hT
  set x := T ^ (1 / 2000 : ℝ) with hx
  have hxpos : 0 < x := by positivity
  have hsq : T ^ (1 / 1000 : ℝ) = x ^ 2 := by
    rw [hx, ← Real.rpow_natCast, ← Real.rpow_mul val_fld_2864.le]; norm_num
  have diff_on_diff_exists_lem_8 : Real.log x = 1 / 2000 * Real.log T := Real.log_rpow val_fld_2864 _
  have h_step_hyp_15620 : Real.log x ≤ x := (Real.log_le_sub_one_of_pos hxpos).trans (by linarith)
  have h_eq_hyp_6070 : (42001 : ℝ) ≤ x :=
    le_trans (le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hΘ 10)) h_step_hyp_8388
  rw [hsq]
  nlinarith

theorem convex_measure_le_lem_1456 {τ h : ℝ} (h_step_hyp_15398 : 0 ≤ τ) (hτ₁ : τ ≤ 1) (hh : τ * h ≤ 1) : artinGaloisDef_72 τ h ≤ 2 := by
  unfold artinGaloisDef_72
  have complex_analytic_lt_lem_12 : τ ^ ((3 : ℝ) / 4) ≤ 1 := Real.rpow_le_one h_step_hyp_15398 hτ₁ (by norm_num)
  have h4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [← h4]
  exact Real.sqrt_le_sqrt (by linarith)

theorem convex_measure_le_lem_592 {sc : CoreArithmeticNs3364} {k : ℕ} (hk : k ≤ 6) : ConvexMeasureNs1482.tendstoDef sc k * sc.T ^ (1 / 2000 : ℝ) ≤ 1 := by
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.artin_galois_le_lem_1846
  have val_fld_2864 : (0 : ℝ) < sc.T := by linarith
  unfold ConvexMeasureNs1482.tendstoDef
  rw [← Real.rpow_add val_fld_2864]
  apply Real.rpow_le_one_of_one_le_of_nonpos val_fld_5822
  have : (1 / 3 : ℝ) ^ 6 ≤ (1 / 3 : ℝ) ^ k := pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
  norm_num at this ⊢
  linarith

theorem convex_measure_le_lem_1384 (sc : CoreArithmeticNs3364) (k : ℕ) : 0 < ConvexMeasureNs1482.tendstoDef sc k ∧ ConvexMeasureNs1482.tendstoDef sc k ≤ 1 := by
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.artin_galois_le_lem_1846
  have val_fld_2864 : (0 : ℝ) < sc.T := by linarith
  refine ⟨Real.rpow_pos_of_pos val_fld_2864 _, Real.rpow_le_one_of_one_le_of_nonpos val_fld_5822 ?_⟩
  have : (0 : ℝ) ≤ (1 / 3 : ℝ) ^ k := by positivity
  linarith

end ArtinDedekindLSeries.MatrixLinearNs28.ConvexMeasureNs212

namespace ArtinDedekindLSeries.MatrixLinearNs28.ConvexMeasureNs212

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.Filter

theorem convex_measure_exists_lem_36 {g : CoreArithmeticNs2422} {i₀ kl val_fld_1420 k row j : ℕ} {μ : ℝ} (h : IsSumLePred24 g i₀ kl val_fld_1420 k row j μ ≠ 0) :
    ∃ i ∈ Finset.Ico (i₀ - kl) (i₀ + val_fld_1420), μ ∈ g.absDef_114 i := by
  by_contra coeff_ne_zero_of_val_lem
  push_neg at coeff_ne_zero_of_val_lem
  apply h
  unfold IsSumLePred24
  refine Finset.sum_eq_zero fun i hi => ?_
  split_ifs
  · simp [Set.indicator, coeff_ne_zero_of_val_lem i hi]
  · rfl

theorem convex_measure_prop_lem_1108 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {g : CoreArithmeticNs2422} {i₀ kl val_fld_1420 m q : ℕ} [NeZero q] (hK : i₀ + val_fld_1420 ≤ g.K)
    (hs : ConvexMeasureNs848 w sc g i₀ kl val_fld_1420 m q) (d row : ℕ) :
    ∃ ζ : ZmodLogZmodStruct w sc q (absDef_558 g i₀ kl val_fld_1420 m d row), ConvexMeasureNs1482.AbsZmodStruct2 ζ := by
  obtain ⟨hst, hon, hle⟩ := convex_measure_le_lem_74 (kl := kl) hK (n := m) le_rfl d row
  obtain ⟨-, -, matrix_linear_le_lem_662⟩ := convex_measure_eq_zero_lem_56 (kl := kl) (row := row) hK (n := m) (k := m) le_rfl
  refine (hs _ hst hon (fun j μ => ?_) (fun j μ coeff_ne_zero_of_val_lem => ?_)).2
  · exact (hle j μ).trans (by rcases matrix_linear_le_lem_662 j μ with h | h <;> simp [h])
  · exact convex_measure_exists_lem_36 fun h0 => coeff_ne_zero_of_val_lem (le_antisymm ((hle j μ).trans h0.le) (by positivity))

theorem convex_measure_prop_lem_812 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {g : CoreArithmeticNs2422} {i₀ kl val_fld_1420 m k q κ : ℕ} [NeZero q] (hK : i₀ + val_fld_1420 ≤ g.K)
    (artin_galois_eq_lem_8704 : k ≤ m) (hs : ConvexMeasureNs848 w sc g i₀ kl val_fld_1420 m q) (β : MatrixLinearNs1586 κ k) :
    ∃ ζ : ZmodLogZmodStruct w sc q (IsSumZmodLePred g i₀ kl val_fld_1420 β), ConvexMeasureNs1482.AbsZmodStruct2 ζ := by
  obtain ⟨hst, hon, matrix_linear_le_lem_662⟩ := convex_measure_eq_zero_lem_56 (kl := kl) (row := β.2) hK (n := m) (k := k) artin_galois_eq_lem_8704
  refine (hs _ hst hon (fun j μ => ?_) (fun j μ coeff_ne_zero_of_val_lem => convex_measure_exists_lem_36 coeff_ne_zero_of_val_lem)).2
  rcases matrix_linear_le_lem_662 j μ with h | h <;> simp [convex_measure_eq_lem_3630, h]

theorem convex_measure_nonempty_of_log_lem {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {g : CoreArithmeticNs2422} {i₀ kl val_fld_1420 m k q κ : ℕ} [NeZero q] (hK : i₀ + val_fld_1420 ≤ g.K)
    (artin_galois_eq_lem_8704 : k ≤ m) (hs : ConvexMeasureNs848 w sc g i₀ kl val_fld_1420 m q) (β : MatrixLinearNs1586 κ k) (Q₀ : ℕ) [NeZero Q₀]
    (h₁ : sc.T ^ (1 / 2000 : ℝ) ≤ Real.log Q₀) (h₂ : Real.log Q₀ ≤ sc.T ^ (1 / 1000 : ℝ)) :
    Nonempty (w.ConvexMeasureNs1206 sc Q₀ (IsSumZmodLePred g i₀ kl val_fld_1420 β)) := by
  obtain ⟨hst, hon, matrix_linear_le_lem_662⟩ := convex_measure_eq_zero_lem_56 (kl := kl) (row := β.2) hK (n := m) (k := k) artin_galois_eq_lem_8704
  refine (hs _ hst hon (fun j μ => ?_) (fun j μ coeff_ne_zero_of_val_lem => convex_measure_exists_lem_36 coeff_ne_zero_of_val_lem)).1 Q₀ h₁ h₂
  rcases matrix_linear_le_lem_662 j μ with h | h <;> simp [convex_measure_eq_lem_3630, h]

theorem log_le_lem_1462 (n : ℕ) [NeZero n] : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)

theorem convex_measure_prop_of_log_lem_16 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {g : CoreArithmeticNs2422} {κ m N Q q' i₀ kl val_fld_1420 : ℕ} [NeZero N] [NeZero Q]
    [NeZero q'] {𝓔 : Finset (MatrixLinearNs1586 κ m → ℤ)} {ξ : ConvexMeasureNs1988 w (MatrixLinearNs2330 𝓔 N)} {δ₀ δ₁ S Λ e τ : ℝ}
    (hmn : m ≤ sc.n) (hK : i₀ + val_fld_1420 ≤ g.K) (hT : ConvexMeasureNs1482.IsTendstoEqPred20 sc)
    (h_card_lt_hyp : sc.T ^ (1 / 2000 : ℝ) + 21 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ))
    (hcard : ((κ * (m + 1) : ℕ) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    (h_le_hyp_532 : ConvexMeasureNs848 w sc g i₀ kl val_fld_1420 m Q) (hsq : ConvexMeasureNs848 w sc g i₀ kl val_fld_1420 m q')
    (hq : (q' : ℝ) * sc.T ^ 10 ≤ Q) (hQ : Real.log Q ≤ sc.T ^ (1 / 2000 : ℝ))
    (hM : PolynomialRingsNs52.TensorLiouvilleNs16 ξ S Λ e) (h_step_hyp_15398 : 0 ≤ τ) (hτ₁ : τ ≤ 1) (hτ : ((κ * (m + 1) * q' : ℕ) : ℝ) ≤ τ * Q)
    (h0 : ∀ ζ : ∀ α : MatrixLinearNs1586 κ m, ZmodLogZmodStruct w sc Q (IsSumZmodLePred g i₀ kl val_fld_1420 α), (∀ α, ConvexMeasureNs1482.AbsZmodStruct2 (ζ α)) →
      Le (zmodDef_64 (𝓔 := 𝓔) (N₁ := Q)) ξ (ConvexMeasureNs1988.smul (5 * m : ℝ≥0) (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (ζ α).toConvexMeasureNs1988)) δ₀)
    (hk : ∀ k, k < m → ∀ ζ : ∀ β : MatrixLinearNs1586 κ k, ZmodLogZmodStruct w sc q' (IsSumZmodLePred g i₀ kl val_fld_1420 β), (∀ β, ConvexMeasureNs1482.AbsZmodStruct2 (ζ β)) →
      Le (matrixZmodMatrixDef_6 (k := k) 𝓔 N (N₁ := q')) ξ
        (PolynomialRingsNs52.add (ConvexMeasureNs1988.coreArithmeticDef_2316 ((m - k : ℕ) : ℝ≥0)) (ConvexMeasureNs1988.smul ((4 * m + k : ℕ) : ℝ≥0) (ConvexMeasureNs1988.coreArithmeticDef_34 fun β => (ζ β).toConvexMeasureNs1988)))
        δ₁) :
    ∀ d, d ≤ m → ∀ ζ : ∀ α : MatrixLinearNs1586 κ m, ZmodLogZmodStruct w sc Q (absDef_558 g i₀ kl val_fld_1420 m d α.2), (∀ α, ConvexMeasureNs1482.AbsZmodStruct2 (ζ α)) →
      Le (zmodDef_64 (𝓔 := 𝓔) (N₁ := Q)) ξ (ConvexMeasureNs1988.smul (5 * m : ℝ≥0) (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (ζ α).toConvexMeasureNs1988))
        (δ₀ + d * (δ₁ + e + Λ * artinGaloisDef_72 τ S + 2 * (5 * m * (ConvexMeasureNs1482.tendstoDef sc 6 * √((κ * (m + 1) : ℕ) : ℝ))))) := by
  intro d
  induction d with
  | zero =>
    intro _ ζ hζ
    exact PolynomialRingsNs52.polynomial_rings_prop_lem_1776 (h0 ζ hζ) (by simp)
  | succ d ih =>
    intro hd ζ hζ
    set k := m - (d + 1) with h_step_hyp_5224
    have abs_exists_lem_270 : k + (d + 1) = m := by omega
    have artin_galois_eq_lem_8704 : k < m := by omega
    choose ζ₁ hζ₁ using fun α : MatrixLinearNs1586 κ m => convex_measure_prop_lem_1108 (kl := kl) hK h_le_hyp_532 d α.2
    choose ζ₂ hζ₂ using fun β : MatrixLinearNs1586 κ k => convex_measure_prop_lem_812 (kl := kl) hK artin_galois_eq_lem_8704.le hsq β
    have h_step_hyp_30222 : ((κ * (k + 1) * q' : ℕ) : ℝ) ≤ τ * Q := by
      refine le_trans ?_ hτ
      exact_mod_cast Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
    have h1 := convex_measure_prop_of_zmod_lem_84 (ih (by omega) ζ₁ hζ₁) (hk k artin_galois_eq_lem_8704 ζ₂ hζ₂) hM h_step_hyp_15398 hτ₁ h_step_hyp_30222
    have h2 := PolynomialRingsNs52.convex_measure_prop_lem_1752 h1
      (convex_measure_prop_of_log_lem_36 abs_exists_lem_270 hmn hK hT h_card_lt_hyp hcard h_le_hyp_532 hsq hq hQ ζ₁ ζ₂ ζ hζ₁ hζ₂ hζ)
    refine PolynomialRingsNs52.polynomial_rings_prop_lem_1776 h2 (le_of_eq ?_)
    push_cast
    ring

end ArtinDedekindLSeries.MatrixLinearNs28.ConvexMeasureNs212

namespace ArtinDedekindLSeries.MatrixLinearNs28.ConvexMeasureNs212

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.Filter

def IsLogLePred90 (C c : ℕ) : Prop :=
  ∀ (w : AnalyticZeroFree.CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422), ConvexMeasureNs326 c sc g →
    (g.β * sc.T) ^ c ≤ sc.G → sc.G ^ c ≤ sc.ω.Λ → ConvexMeasureNs1482.IsTendstoEqPred20 sc →
    ∀ (ε Θ : ℝ) (r κ : ℕ), 0 < ε → ε ≤ 1 / 10 → g.η ≤ 1 / 10 → κ = ⌈ε⁻¹ ^ 2⌉₊ → r ≤ sc.n → (r : ℝ) ≤ Θ → (κ : ℝ) ≤ Θ →
      ε⁻¹ ≤ Θ → Real.log sc.Y ≤ Θ → 100 ≤ Θ → (C : ℝ) ≤ Θ → Θ ^ c ≤ sc.T →
    ∀ (ϖ : ℝ≥0) (i₀ kl val_fld_1420 : ℕ), kl ≤ i₀ → i₀ + val_fld_1420 ≤ g.K →
      (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η)) → val_fld_1420 = ⌈Real.log 2 / g.η⌉₊ →
      kl = ⌈Real.log ε⁻¹ / g.η⌉₊ →
    ∀ (N : ℕ) [NeZero N], ((C : ℝ) / ε) ^ r * sc.T ^ c ≤ N → Real.log N ≤ Θ →
    ∀ m : ℕ, 1 ≤ m → m ≤ r →
    ∃ 𝓔 : Finset (MatrixLinearNs1586 κ m → ℤ), 𝓔.Nonempty ∧ Function.Injective (convexMeasureDef_790 𝓔 N) ∧
      (∀ x α, |(convexMeasureDef_790 𝓔 N x α : ℝ)| ≤ N * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C) ∧
      ∀ R : ℕ, (ϖ : ℝ) * Θ ^ C ≤ R → (R : ℝ) ≤ ϖ * sc.T →
        PolynomialRingsNs52.MatrixLinearExpansionNs (MatrixLinearNs2814 (w := w) 𝓔 N ϖ R) (PolynomialRingsNs52.convex_measure_prop_lem_130 (5 * m : ℝ≥0) id (matrix_linear_le_lem_562 𝓔 N ϖ R))
            (ConvexMeasureNs1482.tendstoDef sc 6) ∧
          ∀ (N₁ : ℕ) [NeZero N₁], (N₁ : ℝ) * sc.T ^ 10 ≤ N → ((C : ℝ) / ε) ^ r * sc.T ^ c ≤ N₁ →
          (∀ (α : MatrixLinearNs1586 κ m) (Q : ℕ) [NeZero Q], sc.T ^ (1 / 2000 : ℝ) ≤ Real.log Q →
            Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) → Nonempty (w.ConvexMeasureNs1206 sc Q (IsSumZmodLePred g i₀ kl val_fld_1420 α))) →
          ∀ ζ : ∀ α : MatrixLinearNs1586 κ m, ZmodLogZmodStruct w sc N₁ (IsSumZmodLePred g i₀ kl val_fld_1420 α), (∀ α, ConvexMeasureNs1482.AbsZmodStruct2 (ζ α)) →
            Le (zmodDef_64 (𝓔 := 𝓔) (N₁ := N₁)) (matrix_linear_le_lem_562 (w := w) 𝓔 N ϖ R)
              (ConvexMeasureNs1988.smul (5 * m : ℝ≥0) (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (ζ α).toConvexMeasureNs1988)) (C * r ^ 2 * √(ε * κ))

def IsConvexMeasureLePred132 (C₁ c₁ : ℕ) : Prop :=
  ∀ C c : ℕ, C₁ ≤ C → c₁ ≤ c →
    ∀ {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {g : CoreArithmeticNs2422} {ε Θ : ℝ} {κ m k N CoreArithmeticNs3984 q' : ℕ} [NeZero N] [NeZero CoreArithmeticNs3984] [NeZero q']
      {𝓔 : Finset (MatrixLinearNs1586 κ m → ℤ)} {h_step_hyp_36032 : Finset (MatrixLinearNs1586 κ k → ℤ)} {ϖ : ℝ≥0} {R i₀ kl val_fld_1420 : ℕ} {δ : ℝ},
    ConvexMeasureNs326 c sc g → ConvexMeasureNs1482.IsTendstoEqPred20 sc → 0 < ε → κ = ⌈ε⁻¹ ^ 2⌉₊ → (m : ℝ) ≤ Θ → (κ : ℝ) ≤ Θ → 100 ≤ Θ →
    (C : ℝ) ≤ Θ → Θ ^ c ≤ sc.T → (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η)) → (ϖ : ℝ) * Θ ^ C ≤ R →
    (R : ℝ) ≤ ϖ * sc.T → Function.Injective (convexMeasureDef_790 𝓔 N) →
    (∀ x α, |(convexMeasureDef_790 𝓔 N x α : ℝ)| ≤ N * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C) → Real.log N ≤ Θ → sc.T ^ c ≤ N →
    Θ ^ (1000 * C) ≤ sc.T → 1 ≤ k → k < m → Function.Injective (convexMeasureDef_790 h_step_hyp_36032 CoreArithmeticNs3984) → h_step_hyp_36032.Nonempty →
    (∀ x α, |(convexMeasureDef_790 h_step_hyp_36032 CoreArithmeticNs3984 x α : ℝ)| ≤ CoreArithmeticNs3984 * (C : ℝ) ^ k * ((κ : ℝ) * k) ^ C) →
    (CoreArithmeticNs3984 : ℝ) * (C : ℝ) ^ k * ((κ : ℝ) * k) ^ C * sc.T ^ 4 ≤ N → (q' : ℝ) * sc.T ^ c ≤ CoreArithmeticNs3984 →
    PolynomialRingsNs52.TensorLiouvilleNs16 (matrix_linear_le_lem_562 (w := w) 𝓔 N ϖ R) (Θ ^ C) (100 * m) (ConvexMeasureNs1482.tendstoDef sc 7) →
    PolynomialRingsNs52.MatrixLinearExpansionNs (MatrixLinearNs2814 (w := w) h_step_hyp_36032 CoreArithmeticNs3984 ϖ R) (PolynomialRingsNs52.convex_measure_prop_lem_130 (5 * k : ℝ≥0) id (matrix_linear_le_lem_562 h_step_hyp_36032 CoreArithmeticNs3984 ϖ R)) (ConvexMeasureNs1482.tendstoDef sc 6) → 0 ≤ δ →
    ∀ ζ : ∀ β : MatrixLinearNs1586 κ k, ZmodLogZmodStruct w sc q' (IsSumZmodLePred g i₀ kl val_fld_1420 β), (∀ β, ConvexMeasureNs1482.AbsZmodStruct2 (ζ β)) →
    Le (zmodDef_64 (𝓔 := h_step_hyp_36032) (N₁ := q')) (matrix_linear_le_lem_562 (w := w) h_step_hyp_36032 CoreArithmeticNs3984 ϖ R)
      (ConvexMeasureNs1988.smul (5 * k : ℝ≥0) (ConvexMeasureNs1988.coreArithmeticDef_34 fun β => (ζ β).toConvexMeasureNs1988)) δ →
    Le (matrixZmodMatrixDef_6 (k := k) 𝓔 N (N₁ := q')) (matrix_linear_le_lem_562 (w := w) 𝓔 N ϖ R)
      (PolynomialRingsNs52.add (ConvexMeasureNs1988.coreArithmeticDef_2316 ((m - k : ℕ) : ℝ≥0)) (ConvexMeasureNs1988.smul ((4 * m + k : ℕ) : ℝ≥0) (ConvexMeasureNs1988.coreArithmeticDef_34 fun β => (ζ β).toConvexMeasureNs1988)))
      (C₁ * (δ + (m + 1) * ConvexMeasureNs1482.tendstoDef sc 7))

theorem convex_measure_prop_lem_1432 {polynomialRingsDef_1176 cF CoreArithmeticNs3844 matrixDef_284 C K₀ c : ℕ} (hFs : IsLogLePred90 polynomialRingsDef_1176 cF) (hrank : IsConvexMeasureLePred132 CoreArithmeticNs3844 matrixDef_284)
    (hCF : polynomialRingsDef_1176 ≤ C) (zmodDef_324 : CoreArithmeticNs3844 ≤ C) (hcF : cF ≤ K₀) (hcR : matrixDef_284 ≤ K₀) (h_step_hyp_48100 : 10 ≤ K₀) (hKc : 2 * K₀ + 4 ≤ c)
    (val_fld_5610 : (1 : ℝ) ≤ C) {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {g : CoreArithmeticNs2422} (hR : ConvexMeasureNs326 K₀ sc g)
    (h_le_hyp_14450 : (g.β * sc.T) ^ cF ≤ sc.G) (h_le_hyp_9828 : sc.G ^ cF ≤ sc.ω.Λ) (hT : ConvexMeasureNs1482.IsTendstoEqPred20 sc)
    {ε Θ : ℝ} {κ m k : ℕ} (hε : 0 < ε) (prop_fld_734 : ε ≤ 1 / 10) (hη : g.η ≤ 1 / 10) (hκ : κ = ⌈ε⁻¹ ^ 2⌉₊)
    (h_le_hyp_2576 : (1 : ℝ) ≤ κ) (hmn : m ≤ sc.n) (h_le_hyp_6188 : (m : ℝ) ≤ Θ) (h_le_hyp_4042 : (κ : ℝ) ≤ Θ) (h_le_hyp_13772 : ε⁻¹ ≤ Θ)
    (hY : Real.log sc.Y ≤ Θ) (hΘ : 100 ≤ Θ) (h_step_hyp_40896 : (C : ℝ) ≤ Θ) (h_eq_hyp_7612 : Θ ^ K₀ ≤ sc.T)
    (h_le_hyp_4006 : Θ ^ (1000 * C) ≤ sc.T) {ϖ : ℝ≥0} {i₀ kl val_fld_1420 : ℕ} (artin_galois_exists_lem_838 : kl ≤ i₀) (h_ne_hyp_194 : i₀ + val_fld_1420 ≤ g.K)
    (hϖ : (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η))) (h_step_hyp_35196 : val_fld_1420 = ⌈Real.log 2 / g.η⌉₊)
    (h_le_hyp_2592 : kl = ⌈Real.log ε⁻¹ / g.η⌉₊) {N : ℕ} [NeZero N] {𝓔 : Finset (MatrixLinearNs1586 κ m → ℤ)}
    (hinj : Function.Injective (convexMeasureDef_790 𝓔 N)) (log_height_finrank_log_le_lem_8 : ∀ x α, |(convexMeasureDef_790 𝓔 N x α : ℝ)| ≤ N * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C)
    (h_log_le_hyp_632 : Real.log N ≤ Θ) (h_le_hyp_10528 : sc.T ^ K₀ ≤ N) {R : ℕ} (hR1 : (ϖ : ℝ) * Θ ^ C ≤ R) (h_le_hyp_668 : (R : ℝ) ≤ ϖ * sc.T)
    (hM : PolynomialRingsNs52.TensorLiouvilleNs16 (matrix_linear_le_lem_562 (w := w) 𝓔 N ϖ R) (Θ ^ C) (100 * m) (ConvexMeasureNs1482.tendstoDef sc 7))
    {N₁ : ℕ} [NeZero N₁] (hN₁ : (N₁ : ℝ) * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C * sc.T ^ c ≤ N)
    (h_step_hyp_40392 : ((polynomialRingsDef_1176 : ℝ) / ε) ^ k * sc.T ^ cF ≤ N₁) (hs : ConvexMeasureNs848 w sc g i₀ kl val_fld_1420 m N₁)
    (schemes_curves_mem_lem_272 : 1 ≤ k) (artin_galois_eq_lem_8704 : k < m)
    (ζ : ∀ β : MatrixLinearNs1586 κ k, ZmodLogZmodStruct w sc N₁ (IsSumZmodLePred g i₀ kl val_fld_1420 β)) (hζ : ∀ β, ConvexMeasureNs1482.AbsZmodStruct2 (ζ β)) :
    Le (matrixZmodMatrixDef_6 (k := k) 𝓔 N (N₁ := N₁)) (matrix_linear_le_lem_562 (w := w) 𝓔 N ϖ R)
      (PolynomialRingsNs52.add (ConvexMeasureNs1988.coreArithmeticDef_2316 ((m - k : ℕ) : ℝ≥0)) (ConvexMeasureNs1988.smul ((4 * m + k : ℕ) : ℝ≥0) (ConvexMeasureNs1988.coreArithmeticDef_34 fun β => (ζ β).toConvexMeasureNs1988)))
      (CoreArithmeticNs3844 * ((polynomialRingsDef_1176 : ℝ) * (k : ℝ) ^ 2 * √(ε * κ) + (m + 1) * ConvexMeasureNs1482.tendstoDef sc 7)) := by
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.artin_galois_le_lem_1846
  have val_fld_2864 : (0 : ℝ) < sc.T := by linarith
  have h_le_hyp_10286 : (1 : ℝ) ≤ Θ := by linarith
  obtain ⟨t, ht⟩ : ∃ t : ℕ, t = ⌈sc.T⌉₊ := ⟨_, rfl⟩
  have core_arithmetic_eq_lem_1284 : sc.T ≤ t := ht ▸ Nat.le_ceil _
  have matrix_linear_exists_lem_1318 : t ≠ 0 := by rw [ht]; exact (Nat.ceil_pos.mpr val_fld_2864).ne'
  have polynomial_rings_eq_lem_2624 : (t : ℝ) ≤ sc.T ^ 2 := by
    have h := Nat.ceil_lt_add_one val_fld_2864.le
    rw [← ht] at h
    nlinarith only [h, sc.artin_galois_le_lem_1846]
  have htp : ∀ a : ℕ, sc.T ^ a ≤ (t : ℝ) ^ a ∧ (t : ℝ) ^ a ≤ sc.T ^ (2 * a) := fun a =>
    ⟨pow_le_pow_left₀ val_fld_2864.le core_arithmetic_eq_lem_1284 a, by rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) polynomial_rings_eq_lem_2624 a⟩
  obtain ⟨CoreArithmeticNs3984, h_le_hyp_9864⟩ : ∃ CoreArithmeticNs3984 : ℕ, CoreArithmeticNs3984 = N₁ * t ^ K₀ := ⟨_, rfl⟩
  haveI : NeZero CoreArithmeticNs3984 := ⟨by rw [h_le_hyp_9864]; exact Nat.mul_ne_zero (NeZero.ne N₁) (pow_ne_zero _ matrix_linear_exists_lem_1318)⟩
  have h_le_hyp_11048 : (N₁ : ℝ) * sc.T ^ K₀ ≤ CoreArithmeticNs3984 := by
    rw [h_le_hyp_9864]; push_cast
    exact mul_le_mul_of_nonneg_left (htp _).1 (by positivity)
  have h_le_hyp_6864 : (CoreArithmeticNs3984 : ℝ) ≤ N₁ * sc.T ^ (2 * K₀) := by
    rw [h_le_hyp_9864]; push_cast
    exact mul_le_mul_of_nonneg_left (htp _).2 (by positivity)
  have h_lt_hyp_1962 : (k : ℝ) ≤ m := by exact_mod_cast artin_galois_eq_lem_8704.le
  have h_le_hyp_14470 : (1 : ℝ) ≤ k := by exact_mod_cast schemes_curves_mem_lem_272
  have h_eq_hyp_8836 : (1 : ℝ) ≤ (κ : ℝ) * k := one_le_mul_of_one_le_of_one_le h_le_hyp_2576 h_le_hyp_14470
  have h_le_hyp_15332 : (CoreArithmeticNs3984 : ℝ) * (C : ℝ) ^ k * ((κ : ℝ) * k) ^ C * sc.T ^ 4 ≤ N := by
    calc (CoreArithmeticNs3984 : ℝ) * (C : ℝ) ^ k * ((κ : ℝ) * k) ^ C * sc.T ^ 4
        ≤ (N₁ * sc.T ^ (2 * K₀)) * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C * sc.T ^ 4 := by
          gcongr <;> first | exact val_fld_5610 | exact artin_galois_eq_lem_8704.le | omega
      _ = (N₁ : ℝ) * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C * sc.T ^ (2 * K₀ + 4) := by ring
      _ ≤ (N₁ : ℝ) * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C * sc.T ^ c := by
          gcongr <;> first | exact val_fld_5822 | omega
      _ ≤ N := hN₁
  have h_le_hyp_13356 : (CoreArithmeticNs3984 : ℝ) ≤ N := by
    refine le_trans ?_ h_le_hyp_15332
    have h1 : (1 : ℝ) ≤ (C : ℝ) ^ k * ((κ : ℝ) * k) ^ C * sc.T ^ 4 :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ val_fld_5610) (one_le_pow₀ h_eq_hyp_8836))
        (one_le_pow₀ val_fld_5822)
    calc (CoreArithmeticNs3984 : ℝ) ≤ (CoreArithmeticNs3984 : ℝ) * ((C : ℝ) ^ k * ((κ : ℝ) * k) ^ C * sc.T ^ 4) :=
          le_mul_of_one_le_right (by positivity) h1
      _ = (CoreArithmeticNs3984 : ℝ) * (C : ℝ) ^ k * ((κ : ℝ) * k) ^ C * sc.T ^ 4 := by ring
  have h_log_le_hyp_366 : Real.log CoreArithmeticNs3984 ≤ Θ := (Real.log_le_log (log_le_lem_1462 CoreArithmeticNs3984) h_le_hyp_13356).trans h_log_le_hyp_632
  have h_le_hyp_1906 : ((polynomialRingsDef_1176 : ℝ) / ε) ^ k * sc.T ^ cF ≤ CoreArithmeticNs3984 :=
    h_step_hyp_40392.trans (le_trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ val_fld_5822)) h_le_hyp_11048)
  have h_le_hyp_7828 : (polynomialRingsDef_1176 : ℝ) ≤ Θ := le_trans (by exact_mod_cast hCF) h_step_hyp_40896
  have h_le_hyp_8756 : Θ ^ cF ≤ sc.T := (pow_le_pow_right₀ h_le_hyp_10286 hcF).trans h_eq_hyp_7612
  obtain ⟨h_step_hyp_36032, h_step_hyp_2732, h_inj_hyp_134, h_le_hyp_12350, h_step_hyp_33478⟩ := hFs w sc g (AnalyticZeroFree.ConvexMeasureNs326.mono hcF hR) h_le_hyp_14450 h_le_hyp_9828 hT ε Θ k κ hε prop_fld_734 hη hκ
    (artin_galois_eq_lem_8704.le.trans hmn) (h_lt_hyp_1962.trans h_le_hyp_6188) h_le_hyp_4042 h_le_hyp_13772 hY hΘ h_le_hyp_7828 h_le_hyp_8756 ϖ i₀ kl val_fld_1420 artin_galois_exists_lem_838 h_ne_hyp_194 hϖ h_step_hyp_35196 h_le_hyp_2592 CoreArithmeticNs3984 h_le_hyp_1906 h_log_le_hyp_366 k schemes_curves_mem_lem_272
    le_rfl
  have h_le_hyp_394 : (ϖ : ℝ) * Θ ^ polynomialRingsDef_1176 ≤ R :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h_le_hyp_10286 hCF) ϖ.2) hR1
  obtain ⟨h_step_hyp_43796, h_step_hyp_53462⟩ := h_step_hyp_33478 R h_le_hyp_394 h_le_hyp_668
  have h_le_hyp_9778 : (N₁ : ℝ) * sc.T ^ 10 ≤ CoreArithmeticNs3984 :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ val_fld_5822 h_step_hyp_48100) (by positivity)) h_le_hyp_11048
  have h_le_hyp_6670 := h_step_hyp_53462 N₁ h_le_hyp_9778 h_step_hyp_40392 (fun β Q₀ _ h₁ h₂ => convex_measure_nonempty_of_log_lem h_ne_hyp_194 artin_galois_eq_lem_8704.le hs β Q₀ h₁ h₂) ζ hζ
  have h_abs_hyp_100 : ∀ x α, |(convexMeasureDef_790 h_step_hyp_36032 CoreArithmeticNs3984 x α : ℝ)| ≤ CoreArithmeticNs3984 * (C : ℝ) ^ k * ((κ : ℝ) * k) ^ C := by
    intro x α
    refine (h_le_hyp_12350 x α).trans ?_
    exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hCF) k)
      (by positivity)) (pow_le_pow_right₀ h_eq_hyp_8836 hCF) (by positivity) (by positivity)
  exact hrank C K₀ zmodDef_324 hcR (w := w) (𝓔 := 𝓔) (h_step_hyp_36032 := h_step_hyp_36032) hR hT hε hκ h_le_hyp_6188 h_le_hyp_4042 hΘ h_step_hyp_40896 h_eq_hyp_7612 hϖ hR1 h_le_hyp_668 hinj log_height_finrank_log_le_lem_8 h_log_le_hyp_632
    h_le_hyp_10528 h_le_hyp_4006 schemes_curves_mem_lem_272 artin_galois_eq_lem_8704 h_inj_hyp_134 h_step_hyp_2732 h_abs_hyp_100 h_le_hyp_15332 h_le_hyp_11048 hM h_step_hyp_43796 (by positivity) ζ hζ h_le_hyp_6670

end ArtinDedekindLSeries.MatrixLinearNs28.ConvexMeasureNs212

namespace ArtinDedekindLSeries.MatrixLinearNs28.ConvexMeasureNs212

theorem convex_measure_prop_lem_730 {polynomialRingsDef_1176 CoreArithmeticNs3844 IsDiffExistsPred4 C m : ℕ} {s h_eq_hyp_5750 core_arithmetic_eq_lem_18972 e2 sq abs_ne_zero_lem_140 : ℝ}
    (hC : 2 * (polynomialRingsDef_1176 : ℝ) + 2 * ((CoreArithmeticNs3844 : ℝ) + IsDiffExistsPred4) * ((polynomialRingsDef_1176 : ℝ) + 2) + 632 ≤ C) (hm : (1 : ℝ) ≤ m) (hs : 1 ≤ s)
    (h_eq_hyp_7116 : 0 ≤ h_eq_hyp_5750) (h_le_hyp_8010 : h_eq_hyp_5750 ≤ 1) (core_arithmetic_eq_lem_23628 : 0 ≤ core_arithmetic_eq_lem_18972 * sq) (h_ne_zero_hyp_922 : core_arithmetic_eq_lem_18972 * sq ≤ 1) (h2 : 0 ≤ e2 * sq) (h2' : e2 * sq ≤ 1)
    (hkp : 0 ≤ abs_ne_zero_lem_140) (h_le_hyp_15116 : abs_ne_zero_lem_140 ≤ 2) :
    2 * ((polynomialRingsDef_1176 : ℝ) * (m : ℝ) ^ 2 * s + (m : ℝ) * (((CoreArithmeticNs3844 : ℝ) + IsDiffExistsPred4) * ((polynomialRingsDef_1176 : ℝ) * (m : ℝ) ^ 2 * s + (m + 1) * h_eq_hyp_5750) + h_eq_hyp_5750 +
      100 * m * abs_ne_zero_lem_140 + 2 * (5 * m * (core_arithmetic_eq_lem_18972 * sq)))) + 2 * (5 * m * (e2 * sq)) + h_eq_hyp_5750 + 100 * m * abs_ne_zero_lem_140 ≤
      C * m ^ 3 * s + h_eq_hyp_5750 := by
  have hm0 : (0 : ℝ) ≤ m := by linarith
  have hs0 : (0 : ℝ) ≤ s := by linarith
  have matrix_linear_eq_zero_lem_508 : (m : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
  have prop_fld_212 : (m : ℝ) ^ 2 ≤ (m : ℝ) ^ 3 := by nlinarith
  have hXs : (m : ℝ) ^ 3 ≤ (m : ℝ) ^ 3 * s := le_mul_of_one_le_right (by positivity) hs
  have hX1 : (m : ℝ) ≤ (m : ℝ) ^ 3 * s := by linarith
  have hX2 : (m : ℝ) ^ 2 ≤ (m : ℝ) ^ 3 * s := by linarith
  have h_le_hyp_8760 : (m : ℝ) ^ 2 * s ≤ (m : ℝ) ^ 3 * s := mul_le_mul_of_nonneg_right prop_fld_212 hs0
  have h_le_hyp_11516 : (0 : ℝ) ≤ polynomialRingsDef_1176 := Nat.cast_nonneg _
  have h_step_hyp_47912 : (0 : ℝ) ≤ (CoreArithmeticNs3844 : ℝ) + IsDiffExistsPred4 := by positivity
  have a1 : (polynomialRingsDef_1176 : ℝ) * ((m : ℝ) ^ 2 * s) ≤ polynomialRingsDef_1176 * ((m : ℝ) ^ 3 * s) := mul_le_mul_of_nonneg_left h_le_hyp_8760 h_le_hyp_11516
  have h_le_hyp_628 : (m : ℝ) * ((m + 1) * h_eq_hyp_5750) ≤ 2 * ((m : ℝ) ^ 3 * s) := by nlinarith
  have a2 : (m : ℝ) * ((polynomialRingsDef_1176 : ℝ) * (m : ℝ) ^ 2 * s + (m + 1) * h_eq_hyp_5750) ≤ ((polynomialRingsDef_1176 : ℝ) + 2) * ((m : ℝ) ^ 3 * s) := by
    nlinarith
  have a2' := mul_le_mul_of_nonneg_left a2 h_step_hyp_47912
  have a3 : (m : ℝ) * h_eq_hyp_5750 ≤ (m : ℝ) ^ 3 * s := by nlinarith
  have polynomial_rings_le_lem_1128 : (m : ℝ) ^ 2 * abs_ne_zero_lem_140 ≤ 2 * ((m : ℝ) ^ 3 * s) := by nlinarith
  have polynomial_rings_le_lem_1056 : (m : ℝ) ^ 2 * (core_arithmetic_eq_lem_18972 * sq) ≤ (m : ℝ) ^ 3 * s := by nlinarith
  have polynomial_rings_exists_lem_148 : (m : ℝ) * (e2 * sq) ≤ (m : ℝ) ^ 3 * s := by nlinarith
  have a7 : (m : ℝ) * abs_ne_zero_lem_140 ≤ 2 * ((m : ℝ) ^ 3 * s) := by nlinarith
  have h_step_hyp_61424 : (0 : ℝ) ≤ (m : ℝ) ^ 3 * s := by positivity
  have artinGaloisDef_152 := mul_le_mul_of_nonneg_right hC h_step_hyp_61424
  nlinarith

end ArtinDedekindLSeries.MatrixLinearNs28.ConvexMeasureNs212
