module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGalois854
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618LogExpGalois
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisLePart59
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisCardPart3
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart30
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisLePart13
public import Proofs.ArtinGalois.CombinatoricsGraphNs618IdealNormIdealPart2
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ExpLe98
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisMemPart5
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart33

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace CombinatoricsGraphNs704

variable {w : CombinatoricsGraphNs232 L} {κ : Type} [Fintype κ] [DecidableEq κ]

abbrev coreArithmeticDef_60 (N : κ → ℕ) (ArtinGaloisMemNs : ℕ) : κ ⊕ Unit → ℕ := Sum.elim N fun _ => ArtinGaloisMemNs

instance h_step_hyp_32534 (N : κ → ℕ) [∀ α, NeZero (N α)] (ArtinGaloisMemNs : ℕ) [NeZero ArtinGaloisMemNs] : ∀ γ, NeZero (coreArithmeticDef_60 N ArtinGaloisMemNs γ)
  | .inl α => inferInstanceAs (NeZero (N α))
  | .inr _ => inferInstanceAs (NeZero ArtinGaloisMemNs)

def core_arithmetic_prop_of_inj_lem_2 {N : κ → ℕ} {ArtinGaloisMemNs : ℕ} (CoreArithmeticNs428 : ∀ α, towerBound → convexMeasureDef_696 w.D (N α)) (Z : towerBound → convexMeasureDef_696 w.D ArtinGaloisMemNs) :
    ∀ γ, towerBound → convexMeasureDef_696 w.D (coreArithmeticDef_60 N ArtinGaloisMemNs γ)
  | .inl α => CoreArithmeticNs428 α
  | .inr _ => Z

def IsArtinGaloisPropPred88 (N : κ → ℕ) (ArtinGaloisMemNs : ℕ) : ((∀ α, convexMeasureDef_696 w.D (N α)) × convexMeasureDef_696 w.D ArtinGaloisMemNs) ≃ ∀ γ, convexMeasureDef_696 w.D (coreArithmeticDef_60 N ArtinGaloisMemNs γ) where
  toFun := fun q γ => match γ with
    | .inl α => q.1 α
    | .inr _ => q.2
  invFun := fun f => (fun α => f (.inl α), f (.inr ()))
  left_inv := fun _ => rfl
  right_inv := fun f => by
    funext γ
    cases γ <;> rfl

theorem artin_galois_eq_lem_7640 {N : κ → ℕ} [∀ α, NeZero (N α)] {ArtinGaloisMemNs : ℕ} [NeZero ArtinGaloisMemNs] {CoreArithmeticNs428 : ∀ α, towerBound → convexMeasureDef_696 w.D (N α)}
    {Z : towerBound → convexMeasureDef_696 w.D ArtinGaloisMemNs} (h : MatrixLinearNs1134 fun o => ((fun α => CoreArithmeticNs428 α o), Z o)) : MatrixLinearNs1134 fun o γ => core_arithmetic_prop_of_inj_lem_2 CoreArithmeticNs428 Z γ o := by
  have h' := CombinatoricsGraphNs104.convex_measure_eq_lem_4042 h (IsArtinGaloisPropPred88 (w := w) N ArtinGaloisMemNs)
  convert h' using 2 with o
  funext γ
  cases γ <;> rfl

end CombinatoricsGraphNs704

theorem artin_galois_ne_lem_164 (hH : IsExpGaloisExistsPred L) : ∃ c₂ : ℕ, ∀ c : ℕ, c₂ ≤ c →
    ∀ (cF : ℕ) (w : CombinatoricsGraphNs232 L) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422) (val_fld_3224 : ℝ) (σ : L ≃ₐ[ℚ] L) (p : CoreArithmeticNs226 L) (κ : Type)
      [Fintype κ] [DecidableEq κ] (K : ArtinGaloisNs1510 w c cF sc g val_fld_3224 σ p κ) (α₀ : κ) (N N' : κ → ℕ) [∀ α, NeZero (N α)]
      [∀ α, NeZero (N' α)] (hN : K.U.ConvexMeasureNs1540 N)
      (hN' : K.U.ConvexMeasureNs1540 N'), (∀ α, K.IsLogCardNeZeroPred2 (N α)) → (∀ α, K.IsLogCardNeZeroPred2 (N' α)) → (∀ α, α ≠ α₀ → N' α = N α) →
    ∀ (CoreArithmeticNs428 : ∀ α, towerBound → convexMeasureDef_696 w.D (N α)) (h_eq_hyp_4136 : ∀ α, towerBound → convexMeasureDef_696 w.D (N' α)),
      (∀ α, α ≠ α₀ → HEq (h_eq_hyp_4136 α) (CoreArithmeticNs428 α)) →
    ∀ (ArtinGaloisMemNs : ℕ) [NeZero ArtinGaloisMemNs] (Z : towerBound → convexMeasureDef_696 w.D ArtinGaloisMemNs), K.IsLogCardNeZeroPred2 ArtinGaloisMemNs → ArtinGaloisMemNs * K.Γ ≤ 2 * N α₀ →
      MatrixLinearNs1134 (fun o => ((fun α => CoreArithmeticNs428 α o), Z o)) → MatrixLinearNs1134 (fun o α => h_eq_hyp_4136 α o) →
    ∀ m : 𝓞 L, p.1.ι (σ • m) = 0 → Real.log (1 + NumberField.house (m : L)) ≤ sc.T ^ 2 →
      card_abs_prod_le_lem (fun o => w.artinGaloisDef_1058 1 (h_eq_hyp_4136 α₀) o ≠ w.artinGaloisDef_1058 1 (CoreArithmeticNs428 α₀) o + m * w.artinGaloisDef_1058 1 Z o) ≤ sc.τ / 4 →
      dist (w.primeDef_126 p (K.U.artinGaloisDef_1594 N' hN' h_eq_hyp_4136)) (w.primeDef_126 p (K.U.artinGaloisDef_1594 N hN CoreArithmeticNs428)) ≤ 2 * (4 * sc.T ^ (-9 : ℤ)) := by
  obtain ⟨c₂, hc₂, hR⟩ := card_le_lem_980 hH
  refine ⟨c₂, fun c hc cF w sc g val_fld_3224 σ p κ _ _ K α₀ N N' _ _ hN hN' hS hS' hNN' CoreArithmeticNs428 h_eq_hyp_4136 h_le_hyp_1048 ArtinGaloisMemNs _ Z h_step_hyp_45532 h_step_hyp_62912 hU hU'
    m hm h_le_hyp_5840 hpr => ?_⟩
  let AlgebraicNumbers : κ ⊕ Unit → ℕ := CombinatoricsGraphNs704.coreArithmeticDef_60 N ArtinGaloisMemNs
  let h_step_hyp_47204 : κ ⊕ Unit → ℕ := CombinatoricsGraphNs704.coreArithmeticDef_60 N' ArtinGaloisMemNs
  let X : ∀ γ, towerBound → convexMeasureDef_696 w.D (AlgebraicNumbers γ) := CombinatoricsGraphNs704.core_arithmetic_prop_of_inj_lem_2 CoreArithmeticNs428 Z
  let X' : ∀ γ, towerBound → convexMeasureDef_696 w.D (h_step_hyp_47204 γ) := CombinatoricsGraphNs704.core_arithmetic_prop_of_inj_lem_2 h_eq_hyp_4136 Z
  let x : κ ⊕ Unit := .inl α₀
  let y : κ ⊕ Unit := .inr ()
  have hxy : x ≠ y := Sum.inl_ne_inr
  have hX : MatrixLinearNs1134 fun o γ => X γ o := CombinatoricsGraphNs704.artin_galois_eq_lem_7640 hU
  have h_step_hyp_10218 : MatrixLinearNs1134 fun o α => CoreArithmeticNs428 α o := CombinatoricsGraphNs104.convex_measure_eq_lem_6298 (E := fun o α => CoreArithmeticNs428 α o) (E' := Z) hU
  have h_det_hyp_82 : ∀ γ, MatrixLinearNs1134 (X γ) := (convex_measure_iff_lem_316.1 hX).1
  have h_step_hyp_15522 : ∀ γ, MatrixLinearNs1134 (X' γ) := by
    rintro (α | _)
    · exact (convex_measure_iff_lem_316.1 hU').1 α
    · exact CombinatoricsGraphNs104.convex_measure_eq_lem_7358 (E := fun o α => CoreArithmeticNs428 α o) (E' := Z) hU
  have h_coeff_sum_eq_hyp : (100 : ℝ) ≤ val_fld_3224 := K.prop_fld_1224
  have val_fld_5822 : 1 ≤ sc.T := by
    rw [K.T_eq]
    exact one_le_pow₀ (by linarith)
  have h_mem_hyp_1064 : sc.T ^ c ≤ g.β := K.exp_eventually_lem_18.1.2.2.2.1
  have h_le_hyp_2972 : 1 ≤ g.β := le_trans (one_le_pow₀ val_fld_5822) h_mem_hyp_1064
  have hτ : 0 ≤ sc.τ / 4 := by
    have := le_trans (inv_pos.2 g.val_fld_5168).le K.exp_eventually_lem_18.1.1.2
    positivity
  have hQ : (AlgebraicNumbers y : ℝ) * sc.T ^ c ≤ AlgebraicNumbers x := by
    show (ArtinGaloisMemNs : ℝ) * sc.T ^ c ≤ N α₀
    have h3 : (100 : ℝ) ^ 3 ≤ val_fld_3224 ^ 3 := pow_le_pow_left₀ (by norm_num) h_coeff_sum_eq_hyp 3
    have hb2 : 1 ≤ g.β ^ 2 := one_le_pow₀ h_le_hyp_2972
    have h2 : (2 : ℝ) ≤ g.β ^ 2 * val_fld_3224 ^ 3 := by nlinarith
    have hΓ : 2 * sc.T ^ c ≤ (K.Γ : ℝ) := by
      have e : (g.β * val_fld_3224) ^ 3 = g.β * (g.β ^ 2 * val_fld_3224 ^ 3) := by ring
      have := K.val_fld_6442
      rw [e] at this
      nlinarith [g.val_fld_5168]
    have h := (Nat.cast_le (α := ℝ)).2 h_step_hyp_62912
    push_cast at h
    nlinarith [Nat.cast_nonneg (α := ℝ) ArtinGaloisMemNs, pow_nonneg (le_trans zero_le_one val_fld_5822) c]
  have hν : (Fintype.card (κ ⊕ Unit) : ℝ) ≤ val_fld_3224 ^ 4 + 2 := by
    rw [Fintype.card_sum, Fintype.card_unit]
    push_cast
    have := K.card
    have : val_fld_3224 ≤ val_fld_3224 ^ 4 := le_self_pow₀ (by linarith) (by norm_num)
    linarith
  have hK : K.IsArtinGaloisPropPred120 AlgebraicNumbers _ := ArtinGaloisNs2862.artin_galois_eq_lem_5600 K AlgebraicNumbers (by rintro (α | _); exacts [hS α, h_step_hyp_45532])
  have hK' : K.IsArtinGaloisPropPred120 h_step_hyp_47204 _ := ArtinGaloisNs2862.artin_galois_eq_lem_5600 K h_step_hyp_47204 (by rintro (α | _); exacts [hS' α, h_step_hyp_45532])
  obtain ⟨lo, hi, hlo, h_exp_hyp_76, hhi, log_height_finrank_le_lem_62, h_mem_hyp_912⟩ := ArtinGaloisNs672.tensor_liouville_eq_lem_190 K α₀
  obtain ⟨MatrixLinearNs2022, h_step_hyp_56438⟩ := ArtinGaloisNs1150.artin_galois_prop_of_card_lem_92 K K.prop_fld_862 (by omega) hK hν hX hxy hQ σ le_rfl
    (le_mul_of_one_le_right g.val_fld_5168.le (one_le_pow₀ val_fld_5822)) (ArtinGaloisNs1150.artin_galois_le_lem_88 h_mem_hyp_912)
    (ArtinGaloisNs1150.convex_measure_ne_zero_lem_26 h_mem_hyp_912 val_fld_5822 hlo le_rfl (Or.inr rfl)) (ArtinGaloisNs1150.artin_galois_ne_lem_112 h_mem_hyp_912)
  have h_le_hyp_860 := ArtinGaloisNs1150.convex_measure_eq_lem_3236 h_step_hyp_56438 h_mem_hyp_912
  obtain ⟨C, hCf, h_eq_hyp_7304, c₀, ul, combinatorics_graph_mem_of_abs_lem_2, hcard, -, h_step_hyp_23234, hinj, hneg, h_step_hyp_7268⟩ := ArtinGaloisNs2858.IdealNormIdealInjStruct K
  obtain ⟨D, hD, hF, -⟩ := hR c hc w sc g K.exp_eventually_lem_18 _ _ _ _ _ MatrixLinearNs2022 {σ • m} (by simp) p lo hi hlo h_exp_hyp_76 hhi h_le_hyp_860 C
    (by rw [← hcard]; exact log_height_finrank_le_lem_62) c₀ ul combinatorics_graph_mem_of_abs_lem_2 hcard h_step_hyp_23234 (by rw [h_step_hyp_56438.1]; exact hinj)
    (by rw [h_step_hyp_56438.1]; exact hneg) h_step_hyp_7268
  subst hD
  obtain ⟨Λ, hΛ, -⟩ := K.good (κ ⊕ Unit) AlgebraicNumbers Sum.inl Sum.inl_injective hN
  obtain ⟨Λ', h_eq_hyp_8132, -⟩ := K.good (κ ⊕ Unit) h_step_hyp_47204 Sum.inl Sum.inl_injective hN'
  have e₀ : Λ.IsConvexMeasureExistsPred2 X = K.U.artinGaloisDef_1594 N hN CoreArithmeticNs428 := hΛ X h_step_hyp_10218
  have e₁ : Λ'.IsConvexMeasureExistsPred2 X' = K.U.artinGaloisDef_1594 N' hN' h_eq_hyp_4136 := h_eq_hyp_8132 X' hU'
  have hx := ArtinGaloisNs1150.artin_galois_eq_lem_5472 K hK hX h_step_hyp_56438 Λ (X x) (h_det_hyp_82 x)
  rw [Function.update_eq_self] at hx
  have hx' := ArtinGaloisNs534.artin_galois_prop_lem_584 K hK hX h_step_hyp_56438 hK'
    (by rintro (α | _) h; exacts [hNN' α (fun e => h (by rw [e])), rfl]) Λ' X' h_step_hyp_15522
    (by rintro (α | _) h; exacts [h_le_hyp_1048 α (fun e => h (by rw [e])), HEq.rfl])
  have hVn : ∀ o, D.MatrixLinearNs2022.V none o = w.artinGaloisDef_1058 1 (CoreArithmeticNs428 α₀) o := fun o => by
    show w.artinGaloisDef_1058 1 D.MatrixLinearNs2022.X o = _
    rw [h_step_hyp_56438.2.2.1]
    rfl
  have h_step_hyp_29564 : ∀ o, D.MatrixLinearNs2022.V (some (.inr ())) o = w.artinGaloisDef_1058 1 Z o := fun o => by
    show w.artinGaloisDef_1058 1 (D.MatrixLinearNs2022.U (.inr ())) o = _
    rw [h_step_hyp_56438.2.2.2.2.2.1]
    rfl
  have key := ArtinGaloisNs128.artin_galois_le_of_prime_lem_32 D m (by rw [h_step_hyp_56438.1, hF]; exact Finset.mem_singleton_self _)
    (by rw [h_step_hyp_56438.1]; exact hm) h_le_hyp_5840 (w.artinGaloisDef_1058 1 (X x)) (w.artinGaloisDef_1058 1 (X' x)) (by exact (h_det_hyp_82 x).1.comp fun q => core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) q)
    (by exact (h_step_hyp_15522 x).1.comp fun q => core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) q)
    (by
      have hA : ∀ o, ¬ (w.artinGaloisDef_1058 1 (X x) o ≠ D.MatrixLinearNs2022.V none o) := fun o h => h (by rw [hVn]; rfl)
      have h0 : card_abs_prod_le_lem (fun o => w.artinGaloisDef_1058 1 (X x) o ≠ D.MatrixLinearNs2022.V none o) = 0 := CombinatoricsGraphNs104.convex_measure_eq_zero_lem_50 hA
      rw [h0]
      exact hτ)
    (by
      refine le_trans (le_of_eq ?_) hpr
      congr 1
      funext o
      rw [hVn, h_step_hyp_29564]
      rfl)
    _ _ hx hx'
  rw [e₀, e₁] at key
  exact key

end AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332
