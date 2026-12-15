module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart64
public import Proofs.ArtinGalois.CombinatoricsGraphNs618LogCardExists
public import Proofs.ArtinGalois.CombinatoricsGraphNs618LogCardLePart5
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ZmodEventually12
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart62
public import Proofs.ArtinGalois.CombinatoricsGraphNs618BijEq8
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisLePart63
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGalois2284
public import Proofs.ArtinGalois.CombinatoricsGraphNs618AbsMem8
public import Proofs.ArtinGalois.CombinatoricsGraphNs618MonoPart3

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace AnalyticZeroFree.Field.Quantitative
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : CombinatoricsGraphNs232 L} {c c₁ k : ℕ} {κ : Type} [Fintype κ]
  [DecidableEq κ] {sumDef_204 : κ → ℕ} [∀ α, NeZero (sumDef_204 α)] {matrix_linear_exists_lem_1364 : ℕ} [NeZero matrix_linear_exists_lem_1364]

namespace ArtinGaloisNs2172

def artinGaloisDef_442 (D : ArtinGaloisNs2172 w c c₁ k κ sumDef_204 matrix_linear_exists_lem_1364) (X : κ × Fin D.N → towerBound → convexMeasureDef_696 w.D matrix_linear_exists_lem_1364) : w.W.M.F :=
  (w.IsZmodEqPred2 (fun i : κ × Fin D.N => D.prop_fld_1008 i.1) (fun i o => IsZmodZmodLePred (sumDef_204 i.1) (X i o)) ⊞₂
      (w.IsZmodEqPred2 (fun i : κ × Fin D.N => D.JB i.1) X ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.W (fun o i => zmodDef_248 (sumDef_204 i.1) (D.v' i.1) (X i o)))) ⊞₂
    IsMvpolyPolyIdealEqZeroPred12 w.W (fun o i => zmodDef_24 w.m0 (D.M i.1) D.v₁ (sumDef_204 i.1) (X i o))

end ArtinGaloisNs2172

open Classical in
theorem ArtinGaloisNs2172.artin_galois_exists_lem_828 (hH : IsExpGaloisExistsPred L) (hR : IsPrimeCardExistsPred2 L) (h_step_hyp_19436 : IsCardGaloisExistsPred L) :
    ∃ cG : ℕ, ∀ {w : CombinatoricsGraphNs232 L} {c c₁ k : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ] {sumDef_204 : κ → ℕ}
      [∀ α, NeZero (sumDef_204 α)] {matrix_linear_exists_lem_1364 : ℕ} [NeZero matrix_linear_exists_lem_1364] (D : ArtinGaloisNs2172 w c c₁ k κ sumDef_204 matrix_linear_exists_lem_1364), cG ≤ c₁ → 20 * c₁ + 2 ≤ k →
      k * c₁ + 1 ≤ c →
    ∀ X : κ × Fin D.N → towerBound → convexMeasureDef_696 w.D matrix_linear_exists_lem_1364, MatrixLinearNs1134 (fun o i => X i o) →
    ∃ (ŷ MatrixLinearNs1282 : w.W.M.F) (witt_fld : Type) (_ : Fintype witt_fld) (Z : towerBound → witt_fld),
      MatrixLinearNs1134 (fun o => ((fun i => X i o), Z o)) ∧
      ConvexMeasureConeNs14 ŷ ∧ ŷ.integrable_integral_eq_of_tendsto_lem = 0 ∧ ConvexMeasureConeNs2 (fun o i => X i o) ŷ ∧
      dist (D.artinGaloisDef_442 X) ŷ ≤ (D.val_fld_3164.T ^ 5)⁻¹ * Real.sqrt (Fintype.card κ * D.N) ∧
      ConvexMeasureConeNs14 MatrixLinearNs1282 ∧ MatrixLinearNs1282.integrable_integral_eq_of_tendsto_lem = 0 ∧ ConvexMeasureConeNs2 Z MatrixLinearNs1282 ∧
      w.ConvexMeasureNs14 MatrixLinearNs1282 (D.val_fld_3164.T ^ cG) (D.g.β * D.val_fld_3164.T ^ cG) (D.val_fld_3164.T ^ 20)⁻¹ ∧
      (∀ p ∈ D.Ps, (w.norm_iff_lem p).b (ŷ ⊞₂ MatrixLinearNs1282) ((D.ν X).n p) ≤
        ∑ i : κ × Fin D.N, (D.s i.1 p * (Real.log (p.1.P : ℕ) + Real.log (Nat.card (D.CoreArithmeticNs706 i.1)) + 3 * D.g.η) +
          200 * D.sc.n * Real.log (D.g.β * D.val_fld_3164.T) * (D.g.β * Real.exp (D.iA i.1 * D.g.η)) / (p.1.P : ℕ)) +
        D.g.β / D.val_fld_3164.T) ∧
      tensorLiouvilleDef_126 (ŷ ⊞₂ MatrixLinearNs1282) (D.IsCoeffExistsPred14 X) ≤ ∑ i : κ × Fin D.N, Real.log (Nat.card (D.CoreArithmeticNs706 i.1)) +
        Fintype.card κ * D.N / D.val_fld_3164.T ∧
      norm_integral_eq_of_measurable_lem (ŷ ⊞₂ MatrixLinearNs1282) ^ 2 ≤ D.val_fld_3164.T ^ 9 := by
  obtain ⟨mvpoly_poly_coeff_le_lem_92, hC⟩ := ArtinGaloisNs2016.core_arithmetic_exists_lem_218 h_step_hyp_19436
  obtain ⟨cF, hF⟩ := ArtinGaloisNs2016.core_arithmetic_eq_lem_14076 hH hR
  obtain ⟨linearRecurrenceDef_38, matrix_eq_zero_lem_168⟩ := ArtinGaloisNs2016.zmod_eq_lem_188 hH (max (max mvpoly_poly_coeff_le_lem_92 cF) 20)
  refine ⟨max (max linearRecurrenceDef_38 (4 * max (max mvpoly_poly_coeff_le_lem_92 cF) 20 + 4)) (max mvpoly_poly_coeff_le_lem_92 cF), ?_⟩
  intro w c c₁ k κ _ _ sumDef_204 _ matrix_linear_exists_lem_1364 _ D polyCoeffSumDef_2 hk hc X hX
  set a := max (max mvpoly_poly_coeff_le_lem_92 cF) 20 with h_step_hyp_7092
  have h_step_hyp_17692 : linearRecurrenceDef_38 ≤ c₁ := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) polyCoeffSumDef_2
  have ha4 : 4 * a + 4 ≤ c₁ := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) polyCoeffSumDef_2
  have h_eq_zero_hyp_128 : mvpoly_poly_coeff_le_lem_92 ≤ c₁ := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) polyCoeffSumDef_2
  have hcF : cF ≤ c₁ := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) polyCoeffSumDef_2
  have h_le_hyp_10152 : 20 ≤ a := le_max_right _ _
  have matrix_linear_eq_lem_13314 : mvpoly_poly_coeff_le_lem_92 ≤ a := le_trans (le_max_left _ _) (le_max_left _ _)
  have haF : cF ≤ a := le_trans (le_max_right _ _) (le_max_left _ _)
  haveI := ArtinGaloisNs2016.artin_galois_eq_lem_1236 D
  obtain ⟨s, s₁, sU, hs, h₁, hU⟩ := ArtinGaloisNs2016.artin_galois_prop_lem_2554 D a h_le_hyp_10152 ha4 hk
  have hs' := hs
  obtain ⟨-, hsn, -, hsY, h_sum_hyp_338, -, -, artin_galois_eq_lem_7136, h_lt_hyp_96⟩ := hs'
  have hsn' : s.n = D.sc.n := hsn.trans D.val_fld_4912.2.1
  have h_step_hyp_23634 : s.Y = D.sc.Y := hsY.trans D.val_fld_4912.2.2.2.1
  have h_mem_hyp_2146 : sU.e = s.T ^ 2 * s.e := hU.2.2.2.2.2.2.1
  obtain ⟨prop_fld_1008, JB, h_step_hyp_10880, J, h_mem_hyp_3576, hJB⟩ := matrix_eq_zero_lem_168 D h_step_hyp_17692 hk hc s s₁ hs h₁
  have h_step_hyp_49442 := ArtinGaloisNs2016.artin_galois_prop_lem_3128 D h_le_hyp_10152 hs h₁ hU prop_fld_1008 JB h_step_hyp_10880 J
  have h_eq_hyp_3608 := CombinatoricsGraphNs232.artin_galois_prop_lem_2284 (w := w) s s₁ D.g D.σ (fun i : κ × Fin D.N => D.scheme_eq_lem_284 i.1)
    (fun i => D.iA i.1) (fun i => D.artinGaloisDef_970 i.1) (m0 := w.m0) (v₁ := D.v₁) (q := matrix_linear_exists_lem_1364) (M := fun i => D.M i.1)
    (v' := fun i => D.v' i.1) (sumDef_204 := fun i => sumDef_204 i.1)
    (fun i => by rw [D.prop_fld_952 i.1]; simp only [ArtinGaloisNs2172.M, ArtinGaloisNs2172.N₀]; ring) (fun i => D.prop_fld_516 i.1)
    (fun i => prop_fld_1008 i.1) (fun i => JB i.1) (fun i => J i.1) (ρ := 50 * s.e + 50 * sU.e)
    (fun i Y hY => h_step_hyp_49442 i.1 Y hY) X hX
  obtain ⟨witt_fld, h_ne_zero_hyp_1552, Z, MatrixLinearNs1282, hXZ, h_lt_hyp_276, h_step_hyp_26658, h_le_hyp_9800, h_step_hyp_57186, h_mem_hyp_232, hSn, hSA, h_nat_deg_hyp_62⟩ :=
    hC D h_eq_zero_hyp_128 hk hc s hsn' h_step_hyp_23634 h_sum_hyp_338 (CombinatoricsGraphNs232.ArtinGaloisNs1530.mono w matrix_linear_eq_lem_13314 h_lt_hyp_96) J X hX
  have h_eq_hyp_6282 := hF D hcF hk hc s hsn' h_step_hyp_23634 h_sum_hyp_338 (CombinatoricsGraphNs232.ArtinGaloisNs1530.mono w haF h_lt_hyp_96) J X hX
  obtain ⟨h_le_hyp_5110, h_step_hyp_56996, polynomial_rings_eq_lem_5492, h_step_hyp_18182⟩ := ArtinGaloisNs2016.artin_galois_eq_lem_1640 D (by omega) hk h_sum_hyp_338 J X hX
  have hswap := CombinatoricsGraphNs232.artin_galois_eq_lem_154 w (fun i : κ × Fin D.N => J i.1) (ArtinGaloisNs2016.artinGaloisDef_1618 D X)
    (fun i o => D.artinGaloisDef_352 X i o) Z MatrixLinearNs1282 h_lt_hyp_276 h_step_hyp_26658 ⟨h_le_hyp_9800, h_mem_hyp_232⟩
  have h_le_hyp_13692 : (100 : ℝ) ≤ D.val_fld_3164.T := D.val_fld_3164.artin_galois_le_lem_1846
  have hρ : 50 * s.e + 50 * sU.e ≤ (D.val_fld_3164.T ^ 5)⁻¹ := by
    rw [h_mem_hyp_2146, artin_galois_eq_lem_7136, h_sum_hyp_338]
    have h_step_hyp_35408 : 0 < D.val_fld_3164.T ^ a := by positivity
    have deriv_coeff_nat_deg_le_lem_6 : D.val_fld_3164.T ^ 8 ≤ D.val_fld_3164.T ^ a := pow_le_pow_right₀ (by linarith) (by omega)
    have h3 : (50 + 50 * D.val_fld_3164.T ^ 2) * D.val_fld_3164.T ^ 5 ≤ D.val_fld_3164.T ^ 8 := by
      have : 50 + 50 * D.val_fld_3164.T ^ 2 ≤ D.val_fld_3164.T ^ 3 := by nlinarith
      calc (50 + 50 * D.val_fld_3164.T ^ 2) * D.val_fld_3164.T ^ 5 ≤ D.val_fld_3164.T ^ 3 * D.val_fld_3164.T ^ 5 :=
            mul_le_mul_of_nonneg_right this (by positivity)
        _ = D.val_fld_3164.T ^ 8 := by ring
    rw [show 50 * (D.val_fld_3164.T ^ a)⁻¹ + 50 * (D.val_fld_3164.T ^ 2 * (D.val_fld_3164.T ^ a)⁻¹) =
        (50 + 50 * D.val_fld_3164.T ^ 2) / D.val_fld_3164.T ^ a by ring, div_le_iff₀ h_step_hyp_35408, inv_mul_eq_div,
      le_div_iff₀ (by positivity)]
    linarith
  refine ⟨w.artinGaloisDef_958 (fun i : κ × Fin D.N => J i.1) (ArtinGaloisNs2016.artinGaloisDef_1618 D X) ⊞₂
      IsMvpolyPolyIdealEqZeroPred12 w.W (fun o i => D.artinGaloisDef_352 X i o), MatrixLinearNs1282, witt_fld, h_ne_zero_hyp_1552, Z, hXZ, h_le_hyp_5110, h_step_hyp_56996, polynomial_rings_eq_lem_5492, ?_, h_le_hyp_9800, h_step_hyp_57186, h_mem_hyp_232,
      hSA _ (le_trans (le_max_left _ _) (le_max_right _ _)), ?_, ?_, ?_⟩
  · have e1 : D.artinGaloisDef_442 X = (w.IsZmodEqPred2 (fun i : κ × Fin D.N => prop_fld_1008 i.1) (fun i o => IsZmodZmodLePred (sumDef_204 i.1) (X i o)) ⊞₂
          (w.IsZmodEqPred2 (fun i : κ × Fin D.N => JB i.1) X ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.W (fun o i => zmodDef_248 (sumDef_204 i.1) (D.v' i.1) (X i o)))) ⊞₂
        IsMvpolyPolyIdealEqZeroPred12 w.W (fun o i => zmodDef_24 w.m0 (D.M i.1) D.v₁ (sumDef_204 i.1) (X i o)) := by
      simp only [ArtinGaloisNs2172.artinGaloisDef_442, CombinatoricsGraphNs232.IsZmodEqPred2, h_mem_hyp_3576, hJB]
    rw [e1]
    refine h_eq_hyp_3608.trans ?_
    rw [Fintype.card_prod, Fintype.card_fin]
    push_cast
    exact mul_le_mul_of_nonneg_right hρ (Real.sqrt_nonneg _)
  · intro p hp
    rw [hswap]
    exact h_nat_deg_hyp_62 p hp
  · rw [hswap]
    have h := CombinatoricsGraphNs232.log_card_sum_le_lem_66 w (fun i : κ × Fin D.N => J i.1) (ArtinGaloisNs2016.artinGaloisDef_1618 D X)
      (fun i o => D.artinGaloisDef_352 X i o) Z MatrixLinearNs1282 h_lt_hyp_276 h_step_hyp_26658 ⟨h_le_hyp_9800, h_mem_hyp_232⟩ D.N₀ (θ := 1 / s.T) h_eq_hyp_6282
    clear hC hF matrix_eq_zero_lem_168 h_step_hyp_49442 h_eq_hyp_3608
    rw [h_sum_hyp_338] at h
    refine (le_of_eq rfl).trans (h.trans (le_of_eq ?_))
    simp only [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin]
    push_cast
    ring
  · rw [hswap, CombinatoricsGraphNs232.artin_galois_eq_lem_4294 w (fun i : κ × Fin D.N => J i.1) (ArtinGaloisNs2016.artinGaloisDef_1618 D X)
      (fun i o => D.artinGaloisDef_352 X i o) Z MatrixLinearNs1282 h_lt_hyp_276 h_step_hyp_26658 ⟨h_le_hyp_9800, h_mem_hyp_232⟩]
    have h0 := convex_measure_eq_zero_lem_728 MatrixLinearNs1282
    have h_dvd_hyp_98 : norm_integral_eq_of_measurable_lem MatrixLinearNs1282 ^ 2 ≤ D.val_fld_3164.T ^ 8 := by
      calc norm_integral_eq_of_measurable_lem MatrixLinearNs1282 ^ 2 ≤ (D.val_fld_3164.T ^ 4) ^ 2 := pow_le_pow_left₀ h0 hSn 2
        _ = D.val_fld_3164.T ^ 8 := by ring
    linarith

end AnalyticZeroFree.Field.Quantitative
