module
public import Proofs.CoreArithmetic.CoreArithmeticNs130ArtinGalois26
public import Proofs.CoreArithmetic.BaseCoreArithmetic2856
public import Proofs.CoreArithmetic.BaseCoprime2
public import Proofs.CoreArithmetic.BaseChoice
public import Proofs.CoreArithmetic.ConvexMeasureNs1532LogStruct46
public import Proofs.ConvexMeasure.MatrixLinearNs28LogExistsPred12
public import Proofs.ConvexMeasure.AnalyticZeroFreeCoreArithmeticNs2604

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.Base

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CoreArithmeticNs130

open Classical

theorem artinGaloisDef_1120 (hH : AnalyticZeroFree.IsExpGaloisExistsPred) (hT : MatrixLinearNs28.IsLogExistsPred12) : ∃ h_step_hyp_17068 : ℕ, ∀ ce : ℕ, h_step_hyp_17068 ≤ ce →
    ∀ C₀ β : ℝ, 0 < C₀ → 0 < β → β ≤ 1 / 20 → ∃ h_lt_hyp_726 : ℝ, 0 < h_lt_hyp_726 ∧ ∀ CoreArithmeticNs816 : ℝ,
    ∃ C C' : ℝ, CoreArithmeticNs816 ≤ C ∧ 0 < C' ∧ ∀ ϑ A : ℝ, 0 < ϑ → ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ a : ℝ,
    ∃ (a' : ℝ) (c : ℕ), ∀ B : ℝ, ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
    ∀ η : ℝ, x ^ (-a) ≤ η → η ≤ x ^ (-h₀) →
    ∀ n : ℕ, x ^ ϑ ≤ n → (n : ℝ) ≤ x ^ (0.95 : ℝ) →
    ∃ N eq eq₁ : ℕ, 1 ≤ N ∧ (N : ℝ) ≤ x ^ a' ∧ eq₁ ≤ eq ∧
      (CoreArithmeticNs816 + 2 * h_lt_hyp_726) * n * Real.log n ≤ eq₁ * Real.log 2 ∧ (eq : ℝ) * Real.log 2 ≤ C * n * Real.log n ∧
    ∀ (w : CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (h U : ℝ), ConvexMeasureNs1532.LogStruct46 ce c B x sc h → n ≤ sc.n → sc.n ≤ 2000 * n →
      sc.T ^ (1 / 1000 : ℝ) / 4 ≤ U → U ≤ 2 / 5 * sc.T ^ (1 / 1000 : ℝ) →
    Nonempty (CoreArithmeticNs3078 w sc h η β n (Fin ⌈((n : ℝ) ^ (-h_lt_hyp_726))⁻¹ ^ 2⌉₊ × Fin N) (2 ^ eq) (2 ^ eq₁)
        (coreArithmeticDef_384 η n) ⌊Real.log ((n : ℝ) ^ (-h_lt_hyp_726)) / η⌋
        (C' * h * Fintype.card (CoreArithmeticStruct66 ⌈((n : ℝ) ^ (-h_lt_hyp_726))⁻¹ ^ 2⌉₊ N n) * n ^ 2 * Real.log n)
        ((n : ℝ) ^ 2 * Real.sqrt (Fintype.card (CoreArithmeticStruct66 ⌈((n : ℝ) ^ (-h_lt_hyp_726))⁻¹ ^ 2⌉₊ N n)))
        (sc.T ^ (-(4 / 5 : ℝ)))
        (Real.sqrt (C' * Fintype.card (CoreArithmeticStruct66 ⌈((n : ℝ) ^ (-h_lt_hyp_726))⁻¹ ^ 2⌉₊ N n) * n * Real.log n))
        (3 * sc.n * Real.log sc.Y) U (x ^ (-A)) ((n : ℝ) ^ (-C₀))
        (sc.T ^ (1 / 1000 : ℝ)) (sc.T ^ (1 / 100 : ℝ)) (sc.T ^ (-(1 / 2 : ℝ)))) := by
  obtain ⟨h_step_hyp_17068, hW⟩ := coprimeDef_2 hH hT
  refine ⟨max h_step_hyp_17068 20, fun ce hce C₀ β hC₀ hβ hβ' => ?_⟩
  obtain ⟨h_lt_hyp_726, h_lt_hyp_398, hW⟩ := hW ce (le_trans (le_max_left _ _) hce) C₀ β hC₀ hβ hβ'
  refine ⟨h_lt_hyp_726, h_lt_hyp_398, fun CoreArithmeticNs816 => ?_⟩
  obtain ⟨C, ArtinGaloisNs2926, h_step_hyp_5396, h_card_hyp_78⟩ := choice h_lt_hyp_726 h_lt_hyp_398 CoreArithmeticNs816
  obtain ⟨C', hC', hW⟩ := hW ArtinGaloisNs2926
  refine ⟨C, C', h_step_hyp_5396, hC', fun ϑ A val_fld_2606 => ?_⟩
  obtain ⟨h₀, hh₀, C₁, K, c₀, hW⟩ := hW ϑ A val_fld_2606
  refine ⟨h₀, hh₀, fun a => ?_⟩
  obtain ⟨a', c, -, h_card_hyp_78⟩ := h_card_hyp_78 ϑ h₀ a val_fld_2606 hh₀ C₁ K c₀
  refine ⟨a', c, fun B => ?_⟩
  obtain ⟨x₀, h_card_hyp_78⟩ := h_card_hyp_78 ce (le_trans (le_max_right _ _) hce) B
  obtain ⟨x₁, hW⟩ := hW B
  refine ⟨max x₀ x₁, fun x hx η hη₁ hη₂ n hn₁ hn₂ => ?_⟩
  obtain ⟨N, eq, eq₁, hN₁, h_step_hyp_62530, heq, h_le_hyp_3394, h_le_hyp_8660, h_card_hyp_78⟩ :=
    h_card_hyp_78 x (le_trans (le_max_left _ _) hx) η hη₁ hη₂ n hn₁ hn₂
  refine ⟨N, eq, eq₁, hN₁, h_step_hyp_62530, heq, h_le_hyp_3394, h_le_hyp_8660, fun w sc h U hS hn₃ hn₄ hU₁ hU₂ => ?_⟩
  obtain ⟨Θ, kl, val_fld_1420, ArtinGaloisNs2082, R, W, hSt, prop_fld_1712, hR, log_le_fld_16, hq₁, hq, h_step_hyp_55964, h_le_hyp_8788, hY, hK₁, hK₂⟩ :=
    h_card_hyp_78 sc h hS hn₃ hn₄
  exact hW x w sc h η _ Θ U n _ kl val_fld_1420 ArtinGaloisNs2082 R W N (2 ^ eq) (2 ^ eq₁) (le_trans (le_max_right _ _) hx) hSt rfl
    hn₁ hn₂ hn₃ hn₄ hη₂ prop_fld_1712 hR log_le_fld_16 hq₁ hq h_step_hyp_55964 h_le_hyp_8788 hY hU₁ hU₂ hN₁ hK₁ hK₂

end ArtinDedekindLSeries.Base
