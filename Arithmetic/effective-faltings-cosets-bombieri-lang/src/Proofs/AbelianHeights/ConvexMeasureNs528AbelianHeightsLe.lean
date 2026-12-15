module
public import Proofs.WittSubspace.ConvexMeasureNs528EvaluationWittSubspaceEq
public import Proofs.PolynomialRings.ConvexMeasureNs528CalculusMvpolyPolyLe
public import Proofs.WittSubspace.WittSubspaceWeightsNs4WittSubspaceMem
public import Proofs.AbelianHeights.WittSubspaceWeightsNs4WittSubspaceEq
public import Proofs.WittSubspace.WittSubspaceWeightsNs2WeightsMatrixLinearEq
public import Proofs.PolynomialRings.WittSubspaceWeightsNs4SuppSumMem
public import Proofs.WittSubspace.WittSubspaceWeightsNs4WittCoeffIff
public import Proofs.MatrixLinear.WittSubspaceWeightsNs4MvpolyPoly1162
public import Proofs.WittSubspace.WittSubspaceUniversalNs2UniversalWittMvpolyPoly
public import Proofs.WittSubspace.WittSubspaceNs558WittSubspace672
public import Proofs.MatrixLinear.WittSubspaceWeightsNs4MatrixLinearLe
public import Proofs.ArtinGalois.WittSubspaceWeightsNs4PrimeSpectrum12
public import Proofs.WittSubspace.WittSubspaceWeightsNs4Ideal50
public import Proofs.WittSubspace.WittSubspaceWeightsNs4WittSubspaceEq
public import Proofs.CoreArithmetic.WittSubspaceWeightsNs4CoreArithmeticLt
public import Proofs.WittSubspace.WittSubspaceWeightsNs4Prime72
public import Proofs.WittSubspace.WittSubspaceWeightsNs4LogSumLe
public import Proofs.AbelianHeights.WittSubspaceWeightsNs4Exp30
public import Proofs.ArtinGalois.WittSubspaceWeightsNs4ArtinGaloisEq

@[expose] public section

noncomputable section
namespace Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs38.ConvexMeasureNs528
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial NumberField Arithmetic2.WittSubspaceWeightNs10.Core Arithmetic2.WittSubspaceWeightNs10.WittSubspaceWeightsNs4 Arithmetic2.WittSubspaceWeightNs10.WittSubspaceWeightsNs4.WittSubspaceNs274

theorem abelian_heights_le_lem_880 {J X h_step_hyp_14864 : ℝ} {k k' l D₀ c s C₁ W A dg : ℕ} (hk : 0 < k)
    (hl : k * ((2 * D₀ + c + s + 3) * C₁ + 3) ≤ l) (hk' : 1 ≤ k') (h_lt_hyp_1466 : 0 ≤ J)
    (h_eq_hyp_6070 : (D₀ : ℝ) + W + A * dg ^ 2 ≤ J) (hE : (A : ℝ) * h_step_hyp_14864 ≤ J) (hX : J / k ≤ X) :
    J / k' ≤ l * X - (2 * (D₀ : ℝ) + c + s + 3) * ((C₁ : ℝ) * J) - D₀ - W - A * (h_step_hyp_14864 + (dg : ℝ) ^ 2) := by
  have wittSubspaceDef_534 := abelian_heights_le_lem_226 J X h_step_hyp_14864 k k' _ D₀ c s C₁ W A dg hk rfl hk' h_lt_hyp_1466 h_eq_hyp_6070 hE hX
  have more := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).2 hl)
    ((div_nonneg h_lt_hyp_1466 (Nat.cast_nonneg k)).trans hX)
  linarith

theorem abelian_heights_prop_lem_200 (h_step_hyp_31332 : CoreArithmeticNs3694) (hM : PadicValLogPrimeStruct4) {γ Φ B : Type} [Fintype B] {s : ℕ} (𝓜 : ArtinGaloisNs80 γ s Φ B)
    {k c D₀ C₁ l W dg C A k' κ m J₀ J₁ : ℕ} (hs : 0 < s) (hk : 0 < k) (h_prod_ne_zero_hyp_6 : 0 < W)
    (hl : k * ((2 * D₀ + c + s + 3) * C₁ + 3) ≤ l) (matrix_linear_eq_lem_5466 : k ≤ dg) (hA : W + C * (4 * W + 1) ≤ A)
    (hk' : k + 2 * C₁ + 1 + 2 * 2 ^ l + A + D₀ + 4 * W ≤ k') (hJ₁ : J₀ + (D₀ + W + A * dg ^ 2 + A + 1) ≤ J₁)
    (h_step_hyp_62958 : ∀ (J : ℝ) (cp : γ → ℤ) (t : Fin s → ℚ) (L : Type) [Field L] [NumberField L] (ϑ : L), 1 ≤ J →
      (∀ g, artinGaloisDef (cp g) ≤ J) → (∀ i, Height.logHeight₁ (t i) ≤ k * J) → mvpolyPolyDef_454 cp t 𝓜.dl ≠ 0 →
      zmodDef_250 cp (fun i => (t i : L)) ϑ 𝓜.W = 0 →
      ∃ v : ℤ, v ≠ 0 ∧ artinGaloisDef v ≤ C₁ * J ∧ ∀ a, IsIntegral ℤ ((v : L) * 𝓜.val cp t ϑ a) ∧
        ∀ τ : L →+* ℂ, ‖τ (𝓜.val cp t ϑ a)‖ ≤ Real.exp (C₁ * J))
    (𝒜 : WittSubspaceNs338 B s A → wittSubspaceDef_950 γ Φ B s A) (h_step_hyp_63300 : ∀ artin_galois_mem_lem_526, (𝒜 artin_galois_mem_lem_526).inf = artin_galois_mem_lem_526)
    (h𝒜 : ∀ artin_galois_mem_lem_526, IsWittSubspaceEqPred1530 𝓜 l c W D₀ (𝒜 artin_galois_mem_lem_526))
    (h_eq_hyp_862 : ∀ artin_galois_mem_lem_526 cp, 𝓜.MatrixLinearNs622 cp → ∀ (p : ℕ) [Fact p.Prime], 2 * 2 ^ l ≤ p → A < p →
      ∃ (Q₀ : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : Fin s => 2 ^ l + 1)
        (R : WittSubspaceNs338 B s A → CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : (Φ ⊕ Unit ⊕ Fin s) ⊕ Option (Fin s) => 2 ^ l + 1),
        Q₀ ≠ 0 ∧ Q₀ ∈ IsSubmoduleAbsLePred p _ _ 1 (4 * W : ℕ) ∧ ∀ f, R f ∈ IsSubmoduleAbsLePred p _ _ 1 (D₀ + 4 * W : ℕ) ∧
          R f ∈ IsSubmoduleAbsLePred p _ _ (Sum.elim 0 1) (4 * W : ℕ) ∧ (𝒜 artin_galois_mem_lem_526).PolynomialRingsNs232 cp p (2 ^ l + 1) f Q₀ (R f))
    (h_le_hyp_6572 : ∀ artin_galois_mem_lem_526, IsLogHeightGaloisPrimeNeZeroPred2 (𝒜 artin_galois_mem_lem_526) dg (2 ^ l + 1) C (4 * W) k' κ m J₀ J₀) : IsLogHeightGaloisPrimeNeZeroPred 𝓜 k κ m J₁ J₁ := by
  intro J cp t E matrix_eq_zero_lem_168 hQ h_step_hyp_908 ht hdl hsep hE h_le_hyp_1350 L _ _ _ ϑ w β τ βi hcard h_step_hyp_25882 h_step_hyp_60702 h_step_hyp_4764 hw h_eq_hyp_1620
  have combinatorics_graph_ne_zero_lem_98 : ∀ x : ℤ, 0 ≤ artinGaloisDef x := fun x => Real.log_nonneg (le_max_left _ _)
  have h_eq_hyp_6070 : (D₀ : ℝ) + W + A * dg ^ 2 ≤ J :=
    le_trans (by exact_mod_cast (show D₀ + W + A * dg ^ 2 ≤ J₁ by omega)) matrix_eq_zero_lem_168
  have h_step_hyp_9322 : (1 : ℝ) ≤ (J₁ : ℝ) := by exact_mod_cast (show 1 ≤ J₁ by omega)
  have h_eq_hyp_7572 : (A : ℝ) ≤ (J₁ : ℝ) := by exact_mod_cast (show A ≤ J₁ by omega)
  have hJ₀ : (J₀ : ℝ) ≤ (J₁ : ℝ) := by exact_mod_cast (show J₀ ≤ J₁ by omega)
  have hJ1 : (1 : ℝ) ≤ J := h_step_hyp_9322.trans matrix_eq_zero_lem_168
  have h_lt_hyp_1466 : (0 : ℝ) ≤ J := zero_le_one.trans hJ1
  have h_step_hyp_12322 : ∀ g, artinGaloisDef (cp g) ≤ J := fun g =>
    le_trans (by simpa using mul_le_mul_of_nonneg_right h_step_hyp_9322 (combinatorics_graph_ne_zero_lem_98 (cp g))) (hQ g)
  have h_step_hyp_7626 : (A : ℝ) * artinGaloisDef E ≤ J := (mul_le_mul_of_nonneg_right h_eq_hyp_7572 (combinatorics_graph_ne_zero_lem_98 E)).trans h_le_hyp_1350
  have hkk' : (k : ℝ) ≤ k' := by exact_mod_cast (show k ≤ k' by omega)
  have h_le_hyp_12630 : (C₁ : ℝ) ≤ k' := by exact_mod_cast (show C₁ ≤ k' by omega)
  have h_step_hyp_24988 : 2 * (C₁ : ℝ) + 1 ≤ k' := by exact_mod_cast (show 2 * C₁ + 1 ≤ k' by omega)
  have h_step_hyp_50328 : mvpolyPolyDef_454 cp (fun i => ((t i : ℚ) : L)) 𝓜.dl ≠ 0 := by
    rw [witt_subspace_eq_of_mvpoly_poly_lem_412]
    exact_mod_cast hdl
  obtain ⟨-, hinv, witt_subspace_prop_of_mvpoly_poly_lem_138, -, -⟩ := h_step_hyp_908 L (fun i => ((t i : ℚ) : L)) ϑ (𝓜.val cp t ϑ)
    (isUnit_iff_ne_zero.mpr h_step_hyp_50328) h_step_hyp_4764 (fun f => by rw [ArtinGaloisNs80.val]; field_simp)
  have h_ne_zero_hyp_116 : ∀ y, 𝓜.val cp t ϑ y ≠ 0 := fun y => left_ne_zero_of_mul_eq_one (hinv y).1
  obtain ⟨v, abs_sum_le_lem_246, h_step_hyp_5540, h_mem_hyp_2982⟩ := h_step_hyp_62958 J cp t L ϑ hJ1 h_step_hyp_12322 ht hdl h_step_hyp_4764
  obtain ⟨a, Ps, cls, artin_galois_mem_lem_526, ha, hPs, h_mem_hyp_1784, hfi, hineq⟩ := h_step_hyp_31332 Φ B s A l c W D₀ (C * (4 * W + 1)) dg L
    (𝓜.val cp t ϑ) 𝓜.inv 𝓜.fr 𝓜.absDef_232 w β τ βi v E ((C₁ : ℝ) * J) hs h_prod_ne_zero_hyp_6 hA abs_sum_le_lem_246 hE h_step_hyp_5540
    (fun y => ⟨(hinv y).1, (h_mem_hyp_2982 y).1, (h_mem_hyp_2982 y).2 τ⟩) hw
  beta_reduce at h_mem_hyp_1784 hfi hineq
  obtain ⟨h_step_hyp_41694, h_step_hyp_38784, hnone, hsome, -⟩ := h𝒜 artin_galois_mem_lem_526
  have h_step_hyp_30842 := fun f => witt_subspace_prop_lem_396 (h𝒜 artin_galois_mem_lem_526) cp t a ϑ h_step_hyp_50328 (fun n => (ha n).1) f
  have hif : ∀ f : WittSubspaceNs338 B s A, (if (𝒜 artin_galois_mem_lem_526).schemes_curves_eq_lem_2522 f then (C : ℝ) * (((4 * W : ℕ) : ℝ) + 1) else 0) =
      if f.2.1 = 0 then 0 else ((C * (4 * W + 1) : ℕ) : ℝ) := by
    intro f
    cases hb : (𝒜 artin_galois_mem_lem_526).schemes_curves_eq_lem_2522 f
    · simp [(h_step_hyp_41694 f).mp hb]
    · have : f.2.1 ≠ 0 := fun h0 => by simp [(h_step_hyp_41694 f).mpr h0] at hb
      simp [this]
  refine h_le_hyp_6572 artin_galois_mem_lem_526 J cp (Sum.elim t a) 1 ?_ ?_ (witt_subspace_prop_lem_470 (h𝒜 artin_galois_mem_lem_526) h_step_hyp_908) ?_ ?_ ?_ one_ne_zero ?_
    L ϑ Ps cls w τ (hcard.trans matrix_linear_eq_lem_5466) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact hJ₀.trans matrix_eq_zero_lem_168
  · exact fun g => (mul_le_mul_of_nonneg_right hJ₀ (combinatorics_graph_ne_zero_lem_98 _)).trans (hQ g)
  · rintro (i | n)
    · exact (ht i).trans (mul_le_mul_of_nonneg_right hkk' h_lt_hyp_1466)
    · have h2 := (ha n).2
      have h3 := mul_le_mul_of_nonneg_right h_step_hyp_24988 h_lt_hyp_1466
      simp only [Sum.elim_inr]
      linarith
  · obtain ⟨-, -, -, -, matrix_linear_eq_of_mvpoly_poly_lem_12⟩ := h𝒜 artin_galois_mem_lem_526
    obtain ⟨hD, -⟩ := matrix_linear_eq_of_mvpoly_poly_lem_12 cp ℚ (Sum.elim t a) 0
    exact (hD.mpr ⟨isUnit_iff_ne_zero.mpr hdl, fun n => isUnit_iff_ne_zero.mpr (ha n).1⟩).ne_zero
  · rintro f (_ | i)
    · rw [(hnone f).1, Polynomial.map_X]
      exact Polynomial.separable_X
    · rw [(hsome f i).1, mvpoly_poly_eq_lem_2232]
      exact hsep _
  · exact (le_of_eq (by simp [artinGaloisDef] : artinGaloisDef 1 = 0)).trans (mul_nonneg (Nat.cast_nonneg _) h_lt_hyp_1466)
  · rw [h_step_hyp_38784, mvpoly_poly_eq_lem_2232]
    exact h_step_hyp_25882
  · rintro f (_ | i)
    · rw [(hnone f).1, Polynomial.map_X]
      exact Polynomial.Splits.X
    · rw [(hsome f i).1, mvpoly_poly_eq_lem_2232]
      exact h_step_hyp_60702 _
  · rw [h_step_hyp_38784, WittSubspaceNs274.mvpoly_poly_eq_lem_1184]
    exact h_step_hyp_4764
  · intro f
    rw [(h_step_hyp_30842 f).2.1]
    exact div_ne_zero (pow_ne_zero _ (h_ne_zero_hyp_116 _))
      (mul_ne_zero (pow_ne_zero _ (Rat.cast_ne_zero.mpr (ha _).1)) (pow_ne_zero _ (Rat.cast_ne_zero.mpr (ha _).1)))
  · intro q hq i
    haveI : Fact (q : ℕ).Prime := ⟨q.2⟩
    have hint : IsIntegral ℤ ((((v : ℚ) * t i : ℚ)) : L) := by
      have := (h_mem_hyp_2982 (𝓜.fr 𝓜.root i)).1
      rw [witt_subspace_prop_of_mvpoly_poly_lem_138 i] at this
      rw [Rat.cast_mul, Rat.cast_intCast]
      exact this
    obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp
      ((isIntegral_algHom_iff (x := (v : ℚ) * t i) ((Algebra.ofId ℚ L).restrictScalars ℤ)
        (algebraMap ℚ L).injective).mp (by simpa using hint))
    exact padic_val_le_of_prime_lem_14 abs_sum_le_lem_246 (fun h => hq ((hPs q).mpr h)) (by simpa using hz)
  · exact (log_sum_le_of_prime_lem_44 hM abs_sum_le_lem_246 hPs).trans (h_step_hyp_5540.trans (mul_le_mul_of_nonneg_right h_le_hyp_12630 h_lt_hyp_1466))
  · intro q hq
    obtain ⟨hβ, zmodZmodDef_176, h_step_hyp_23306⟩ := h_mem_hyp_1784 q hq
    have hyz := (h_step_hyp_30842 (cls q)).1 (fun y => (w q).valuation L y ≤ 1) zmodZmodDef_176
    refine ⟨(hw q).1, hyz.1, hyz.2, fun hc0 => ?_⟩
    obtain ⟨hδ, h_exp_le_hyp_114⟩ := h_step_hyp_23306 ((h_step_hyp_41694 (cls q)).mp hc0)
    refine ⟨hδ, ?_⟩
    rintro (_ | j) g hg
    · rw [(h_step_hyp_30842 (cls q)).2.2.1, map_zero]
    · rw [(h_step_hyp_30842 (cls q)).2.2.2 j, hβ, witt_subspace_eq_of_mvpoly_poly_lem_412, map_mul, map_ratCast, (hw q).2 h_exp_le_hyp_114 j g hg]
  · rw [h_step_hyp_63300 artin_galois_mem_lem_526]
    intro i
    have hn := ((h_step_hyp_30842 artin_galois_mem_lem_526).1 (fun y => ‖τ y‖ ≤ 1) hfi).1 i
    beta_reduce at hn
    rw [max_eq_left hn, Real.log_one, mul_zero]
    exact h_lt_hyp_1466
  · rw [h_step_hyp_63300 artin_galois_mem_lem_526]
    intro i
    have hn := ((h_step_hyp_30842 artin_galois_mem_lem_526).1 (fun y => ‖τ y‖ ≤ 1) hfi).2 i
    beta_reduce at hn
    rw [max_eq_left hn, Real.log_one, mul_zero]
    exact h_lt_hyp_1466
  · rw [h_step_hyp_63300 artin_galois_mem_lem_526]
    simp only [fun f => (h_step_hyp_30842 f).2.1, hif]
    refine le_trans ?_ hineq
    exact abelian_heights_le_lem_880 hk hl (by omega) h_lt_hyp_1466 h_eq_hyp_6070 h_step_hyp_7626 h_eq_hyp_1620
  · intro p _ hp _
    obtain ⟨Q₀, R, h_ne_zero_hyp_604, h_step_hyp_24324, hR⟩ := h_eq_hyp_862 artin_galois_mem_lem_526 cp h_step_hyp_908 p (by omega) (by omega)
    refine ⟨Q₀, R, h_ne_zero_hyp_604, witt_subspace_mem_lem_182 h_step_hyp_24324 (by exact_mod_cast (show 4 * W ≤ k' by omega)), fun f =>
      ⟨witt_subspace_mem_lem_182 (hR f).1 (by exact_mod_cast (show D₀ + 4 * W ≤ k' by omega)), (hR f).2.1, (hR f).2.2⟩⟩

def abelianHeightsDef_170 (b : ℕ) : ℕ := IsWittSubspaceLtPred42 b (artinGaloisDef_1252 b) b b

def abelianHeightsDef_174 (b : ℕ) : ℕ := 27 * artinGaloisDef_1252 b * b ^ 2 * (4 * abelianHeightsDef_170 b)

def abelianHeightsDef_756 (b : ℕ) : ℕ := b * ((2 * abelianHeightsDef_174 b + 4 * abelianHeightsDef_170 b + b + 3) * IsAbelianHeightsLePred34 b + 3)

def wittSubspaceDef_150 (b : ℕ) : ℕ := 2 ^ abelianHeightsDef_756 b * b * (abelianHeightsDef_756 b + 4 * abelianHeightsDef_170 b) + 4 * abelianHeightsDef_170 b

def abelianHeightsDef_266 (IsLogPrimeEqPred : ℕ → ℕ → ℕ) (b : ℕ) : ℕ :=
  wittSubspaceDef_150 b + IsLogPrimeEqPred b (2 ^ abelianHeightsDef_756 b + 1) * (4 * wittSubspaceDef_150 b + 1)

def matrix_linear_le_lem_536 (IsLogPrimeEqPred : ℕ → ℕ → ℕ) (b : ℕ) : ℕ :=
  b + 2 * IsAbelianHeightsLePred34 b + 1 + 2 * 2 ^ abelianHeightsDef_756 b + abelianHeightsDef_266 IsLogPrimeEqPred b + abelianHeightsDef_174 b + 4 * wittSubspaceDef_150 b

def abelianHeightsDef_242 (IsLogPrimeEqPred : ℕ → ℕ → ℕ) (b : ℕ) : ℕ := b * (3 * (2 * abelianHeightsDef_266 IsLogPrimeEqPred b + 1) ^ b)

end Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs38.ConvexMeasureNs528

namespace Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs38
open PlacedTensorLiouville Arithmetic2.WittSubspaceWeightNs10.Core Arithmetic2.WittSubspaceWeightNs10.WittSubspaceWeightsNs4 ConvexMeasureNs528

def IsPrimeEqPred32 (IsLogPrimeEqPred : ℕ → ℕ → ℕ) (b : ℕ) : ℕ :=
  IsCardLePred78 b (abelianHeightsDef_242 IsLogPrimeEqPred b) (abelianHeightsDef_756 b) (abelianHeightsDef_266 IsLogPrimeEqPred b + wittSubspaceDef_150 b + abelianHeightsDef_174 b + 1) +
    (5 * b + 2 ^ abelianHeightsDef_756 b + 4 * wittSubspaceDef_150 b + matrix_linear_le_lem_536 IsLogPrimeEqPred b + 3 * abelianHeightsDef_242 IsLogPrimeEqPred b + 3) +
    (abelianHeightsDef_174 b + wittSubspaceDef_150 b + abelianHeightsDef_266 IsLogPrimeEqPred b * b ^ 2 + abelianHeightsDef_266 IsLogPrimeEqPred b + 1)

theorem abelian_heights_prop_of_prime_lem_26 (h_step_hyp_36448 : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p], IsValidWittAuxiliaryPolynomial.WittSubspaceNs392 p K)
    (IsLogPrimeEqPred : ℕ → ℕ → ℕ) : IsWittSubspaceEqPred708 IsLogPrimeEqPred (IsPrimeEqPred32 IsLogPrimeEqPred) := by
  intro ackermannBound monoAbsDef h_step_hyp_44288 γ Φ B _ _ _ s 𝓜 k b m hs hk hb h_step_hyp_62824
  have h_step_hyp_57816 : ∀ (p : ℕ) [Fact p.Prime], IsWittCardExistsPred p (MatrixLinearNs370.AlgClosureLoc6 p) := fun p _ =>
    prime_eq_lem_22 p _ (h_step_hyp_36448 p _) (prime_prop_lem_24 p _ coeffNatDegSumDef_18) (prime_prop_lem_38 p _ (prime_lt_lem_12 p) coeffNatDegSumDef_18)
      (prime_prop_lem_16 p _ (prime_lt_lem_12 p) coeffNatDegSumDef_18) (SubmoduleTotDegStruct _)
  have finrank_le_lem_260 : s ≤ b := by omega
  have abs_eq_lem_1206 : k ≤ b := by omega
  have hB : Fintype.card B ≤ b := by omega
  have hg : 1 ≤ artinGaloisDef_1252 b := by
    rw [artinGaloisDef_1252]
    omega
  have hc : 1 ≤ abelianHeightsDef_170 b := Nat.le_add_left 1 _
  have h_card_hyp_132 : 100 * Fintype.card B * ((𝓜.W.natDegree + 1) * artinGaloisDef_1252 b ^ s) *
      (2000 * artinGaloisDef_1252 b * s ^ 3) ^ s < 2 ^ abelianHeightsDef_170 b := by
    refine lt_of_le_of_lt ?_ (witt_subspace_lt_lem_12 b (artinGaloisDef_1252 b) b b)
    have polynomial_rings_eq_lem_496 : 0 < b := by omega
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 100 hB)
      (Nat.mul_le_mul (Nat.succ_le_succ h_step_hyp_62824.2.1.1) (Nat.pow_le_pow_right hg finrank_le_lem_260)))
      ((Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left finrank_le_lem_260 3)) s).trans
        (Nat.pow_le_pow_right (by positivity) finrank_le_lem_260))
  obtain ⟨D₀, h_eq_hyp_3386⟩ : ∃ D₀, D₀ = 27 * artinGaloisDef_1252 b * s ^ 2 * (4 * abelianHeightsDef_170 b) := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, W = 2 ^ abelianHeightsDef_756 b * s * (abelianHeightsDef_756 b + 4 * abelianHeightsDef_170 b) + 4 * abelianHeightsDef_170 b :=
    ⟨_, rfl⟩
  have h_prod_le_hyp_10 : D₀ ≤ abelianHeightsDef_174 b := by
    rw [h_eq_hyp_3386, abelianHeightsDef_174]
    gcongr
  have h_le_hyp_9018 : W ≤ wittSubspaceDef_150 b := by
    rw [hW, wittSubspaceDef_150]
    gcongr
  have hn := card_le_lem_530 (B := B) (s := s) hB finrank_le_lem_260 (le_refl (abelianHeightsDef_266 IsLogPrimeEqPred b))
  rw [← abelianHeightsDef_242] at hn
  have hsize : IsPrimeEqPred32 IsLogPrimeEqPred b = _ := IsPrimeEqPred32.eq_1 IsLogPrimeEqPred b
  have h_eq_hyp_5212 : 0 < 2 ^ abelianHeightsDef_756 b := Nat.two_pow_pos _
  have h_le_hyp_11664 : 0 ≤ abelianHeightsDef_266 IsLogPrimeEqPred b * b ^ 2 := Nat.zero_le _
  refine abelian_heights_prop_lem_200 (witt_subspace_eq_lem_1298 artin_galois_mem_lem_842 witt_subspace_eq_lem_2268 witt_subspace_lt_lem_90 core_arithmetic_lt_lem_804 convexMeasureDef_76 witt_subspace_eq_lem_3428 (abelian_heights_eq_lem_3096 core_arithmetic_lt_lem_804))
    convexMeasureDef_76 𝓜 (c := 4 * abelianHeightsDef_170 b) (D₀ := D₀) (C₁ := IsAbelianHeightsLePred34 b) (l := abelianHeightsDef_756 b) (W := W) (dg := b)
    (C := IsLogPrimeEqPred b (2 ^ abelianHeightsDef_756 b + 1)) (A := abelianHeightsDef_266 IsLogPrimeEqPred b) (k' := matrix_linear_le_lem_536 IsLogPrimeEqPred b)
    (J₀ := monoAbsDef (IsPrimeEqPred32 IsLogPrimeEqPred b) m) hs hk (by omega) ?_ abs_eq_lem_1206 ?_ ?_ ?_
    (fun _ _ _ _ _ _ _ matrix_eq_zero_lem_168 hκ ht hdl val_fld_2606 => abelian_heights_ne_zero_of_log_height_lem 𝓜 hk abs_eq_lem_1206 finrank_le_lem_260 h_step_hyp_62824.1 h_step_hyp_62824.2.1 h_step_hyp_62824.2.2.1 matrix_eq_zero_lem_168 hκ ht hdl val_fld_2606)
    (polynomialRingsDef_458 𝓜 _ (abelianHeightsDef_756 b) (4 * abelianHeightsDef_170 b) W D₀) (fun _ => rfl) (polynomial_rings_prop_lem_784 𝓜 _ _ _ _) ?_
    fun artin_galois_mem_lem_526 => h_step_hyp_44288 b _ γ (Fin s) _ _ _ _ _ (4 * W) _ (IsPrimeEqPred32 IsLogPrimeEqPred b) m (Nat.succ_pos _) ?_
      (Polynomial.natDegree_map_le.trans h_step_hyp_62824.2.1.1) ?_ ?_
      (polynomial_rings_prop_of_card_lem_24 h_step_hyp_62824 hn (E := abelianHeightsDef_266 IsLogPrimeEqPred b + wittSubspaceDef_150 b + abelianHeightsDef_174 b + 1) (by omega)
        (by omega) artin_galois_mem_lem_526)
  · rw [abelianHeightsDef_756]
    gcongr
  · rw [abelianHeightsDef_266]
    gcongr
  · rw [matrix_linear_le_lem_536]
    omega
  · have hpos : 0 < IsPrimeEqPred32 IsLogPrimeEqPred b := by omega
    have hmul := Nat.le_mul_of_pos_right (monoAbsDef (IsPrimeEqPred32 IsLogPrimeEqPred b) m) hpos
    rw [wittSubspaceDef_570, add_one_mul]
    omega
  · intro artin_galois_mem_lem_526 cp hcp p _ hp hA
    subst h_eq_hyp_3386 hW
    exact witt_subspace_exists_of_prime_card_lem h_step_hyp_57816 𝓜 hs (witt_subspace_le_lem_842 h_step_hyp_62824) hc h_card_hyp_132 _ (polynomial_rings_prop_lem_784 𝓜 _ _ _ _ artin_galois_mem_lem_526) cp hcp p hp hA
  · rw [matrix_linear_le_lem_536]
    omega
  · rintro f (_ | i)
    · exact Polynomial.natDegree_X_le.trans (by omega)
    · exact Polynomial.natDegree_map_le.trans (h_step_hyp_62824.2.2.2.1 _).1
  · rw [Fintype.card_prod (WittSubspaceNs338 B s (abelianHeightsDef_266 IsLogPrimeEqPred b)) Bool, Fintype.card_bool, Fintype.card_sum,
      Fintype.card_sum, Fintype.card_option, Fintype.card_unit, Fintype.card_fin]
    omega

end Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs38
