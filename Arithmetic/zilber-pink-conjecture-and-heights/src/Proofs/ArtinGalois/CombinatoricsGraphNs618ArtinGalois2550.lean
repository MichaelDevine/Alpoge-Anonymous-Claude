module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGalois3058
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisStruct158
public import Proofs.ArtinGalois.CombinatoricsGraphNs618CoreArithmeticLePart4
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureIffPart4
public import Proofs.ConvexMeasure.MatrixLinearNs370DiscrMeasurableEqPart2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleMetricConvexMeasureEqPart2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs1740
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem artin_galois_prop_lem_2550 {w : CombinatoricsGraphNs232 L} {c c₂ cF : ℕ} {sc : CoreArithmeticNs3364} {g : CoreArithmeticNs2422} {σ : L ≃ₐ[ℚ] L} {κ : Type}
    [Fintype κ] [DecidableEq κ] {iA artinGaloisDef_970 : κ → ℕ} {S : κ → WittSubspaceNs8 g} {q : κ → ℕ} [∀ α, NeZero (q α)]
    {J : ∀ α, w.PolynomialRingsNs1196 sc (q α) (fun τ' => (artinGaloisDef_316 σ (g.convexMeasureDef_346 (iA α) (artinGaloisDef_970 α)) (S α) τ').convex_measure_eq_lem_2594)}
    {Θ : κ → Type} [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] {X : ∀ α, towerBound → convexMeasureDef_696 w.D (q α)}
    {V : ∀ α, towerBound → Θ α} {Ps : Finset (CoreArithmeticNs226 L)} (U : ArtinGaloisStruct158 w c c₂ cF sc g σ iA artinGaloisDef_970 S q J X V Ps) (p : CoreArithmeticNs226 L)
    (hp : p ∈ Ps) : artinGaloisDef_310 p ∣ (U.ctx p hp).Γ := by
  set K := U.ctx p hp
  obtain ⟨k, hk⟩ := K.prop_fld_772
  have hT : (100 : ℝ) ≤ sc.T := K.prop_fld_1224
  have hT₂ : (1 : ℝ) ≤ U.sc₂.T := by
    rw [K.T_eq]; exact one_le_pow₀ (by linarith)
  have hβ₁ : g.β⁻¹ ≤ 1 := by
    have h1 := U.inner.2.2.1.2.1
    have h2 := U.inner.2.2.1.2.2
    have h3 : (U.sc₂.T ^ (4 * c₂ + 44))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hT₂)
    linarith
  have hβ : 1 ≤ g.β := by
    have := g.val_fld_5168
    rwa [inv_le_one₀ this] at hβ₁
  have IsSumExistsPred28 : (g.β * sc.T) ^ 3 ≤ (K.Γ : ℝ) := K.val_fld_6442
  rcases Nat.eq_zero_or_pos k with h0 | h0
  · exfalso
    rw [hk, h0, pow_zero] at IsSumExistsPred28
    have : (100 : ℝ) ≤ g.β * sc.T := by nlinarith
    have : (1 : ℝ) < (g.β * sc.T) ^ 3 := one_lt_pow₀ (by linarith) (by norm_num)
    push_cast at IsSumExistsPred28
    linarith
  · rw [hk]; exact dvd_pow_self _ (Nat.pos_iff_ne_zero.1 h0)

open Classical in
theorem artin_galois_le_lem_414 (hH : IsExpGaloisExistsPred L) : ∃ h_le_hyp_2566 : ℕ, 10 ≤ h_le_hyp_2566 ∧ ∀ c₂ : ℕ, h_le_hyp_2566 ≤ c₂ → ∀ cF : ℕ, c₂ ≤ cF →
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (w : CombinatoricsGraphNs232 L) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422) (σ : L ≃ₐ[ℚ] L) (κ : Type) [Fintype κ] [DecidableEq κ]
      (iA artinGaloisDef_970 : κ → ℕ) (S : κ → WittSubspaceNs8 g) (q : κ → ℕ) [∀ α, NeZero (q α)]
      (J : ∀ α, w.PolynomialRingsNs1196 sc (q α) (fun τ' => (artinGaloisDef_316 σ (g.convexMeasureDef_346 (iA α) (artinGaloisDef_970 α)) (S α) τ').convex_measure_eq_lem_2594))
      (Θ : κ → Type) [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] [∀ α, Nonempty (Θ α)]
      (X : ∀ α, towerBound → convexMeasureDef_696 w.D (q α)) (V : ∀ α, towerBound → Θ α) (Ps : Finset (CoreArithmeticNs226 L)) (s : κ → CoreArithmeticNs226 L → ℝ),
      ArtinGaloisNs1908 w c sc g σ iA artinGaloisDef_970 S q X V Ps s → σ = 1 →
    ∀ U : ArtinGaloisStruct158 w c c₂ cF sc g σ iA artinGaloisDef_970 S q J X V Ps, letI := U.lv.prop_fld_1292; ∀ p (hp : p ∈ Ps),
    ∀ t : κ → ℝ≥0, (∀ α, t α ≤ 1) →
      tensorLiouvilleDef_126 (w.primeDef_126 p (U.lv.Λ.IsConvexMeasureExistsPred2 U.lv.prop_fld_274)) (artinGaloisDef_440 w p U.lv.prop_fld_274 Sum.inl t) ≤
        ∑ α, (t α : ℝ) * Real.log (Nat.card (𝓞 L ⧸ RingHom.ker p.1.ι)) +
          sc.T * √(U.sc₂.T ^ (-10 : ℤ)) + U.sc₂.T ^ (-10 : ℤ) := by
  obtain ⟨h_step_hyp_27440, -, hg⟩ := core_arithmetic_exists_of_log_surj_lem (L := L) hH
  refine ⟨max 10 h_step_hyp_27440, le_max_left _ _, fun c₂ hc₂ cF hcF => ?_⟩
  have h_step_hyp_48100 : 10 ≤ c₂ := le_trans (le_max_left _ _) hc₂
  have matrix_linear_mem_lem_2216 : h_step_hyp_27440 ≤ c₂ := le_trans (le_max_right _ _) hc₂
  obtain ⟨c₁, h₁⟩ := artin_galois_le_lem_3142 (L := L) c₂ cF h_step_hyp_48100
  obtain ⟨c₃, h₃⟩ := artin_galois_le_lem_2208 (L := L) c₂ cF h_step_hyp_48100
  obtain ⟨c₄, h₄⟩ := artin_galois_le_lem_90 (L := L) c₂ cF h_step_hyp_48100
  refine ⟨max c₁ (max c₃ c₄), ?_⟩
  intro c hc w sc g σ κ _ _ iA artinGaloisDef_970 S q _ J Θ _ _ _ X V Ps s hC _ U
  letI := U.lv.prop_fld_1292
  intro p hp t ht
  have hc1 : c₁ ≤ c := le_trans (le_max_left _ _) hc
  have hc3 : c₃ ≤ c := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hc
  have h_eq_hyp_1426 : c₄ ≤ c := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hc
  set K := U.ctx p hp with hK
  have sumDef_588 := U.prop_fld_76 p hp
  have hpos : K.U.ConvexMeasureNs1540 fun α => absDef_88 (Ps := Ps) g sc.T sc.n q (Sum.inl α) :=
    K.artin_galois_prop_lem_2710 fun α => sumDef_588.2 (Sum.inl α)
  have h_det_hyp_82 : MatrixLinearNs1134 (fun o γ => U.lv.prop_fld_274 γ o) := (convex_measure_iff_lem_102.1 U.lv.val_fld_5478).1
  haveI : NeZero K.Γ := ⟨by
    obtain ⟨k, hk⟩ := K.prop_fld_772
    rw [hk]; exact pow_ne_zero _ p.1.P.2.ne_zero⟩
  obtain ⟨E, hE, hI⟩ := sum_eq_zero_of_submodule_card_lem (κ → convexMeasureDef_696 w.D K.Γ) h_det_hyp_82.1
  have hW : MatrixLinearNs1134 (fun o => ((fun γ => U.lv.prop_fld_274 γ o), (fun α => E o α))) :=
    convex_measure_iff_lem_102.2 ⟨h_det_hyp_82, hE, hI.symm⟩
  have hdvd : artinGaloisDef_310 p ∣ K.Γ := artin_galois_prop_lem_2550 U p hp
  have hom : ∀ α, (Fintype.card w.D : ℝ) * K.Γ ≤ U.sc₂.τ * absDef_88 (Ps := Ps) g sc.T sc.n q (Sum.inl α) / 4 :=
    fun α => (h₁ c hc1 w sc g σ κ iA artinGaloisDef_970 S q J Θ X V Ps s hC U p hp α).2
  have hcard := h₃ c hc3 w sc g σ κ iA artinGaloisDef_970 S q J Θ X V Ps s hC U
  have h_step_hyp_16176 := h₄ c h_eq_hyp_1426 w sc g σ κ iA artinGaloisDef_970 S q J Θ X V Ps s hC U
  have key := hg c₂ matrix_linear_mem_lem_2216 cF hcF w U.sc₂ (coreArithmeticDef_1476 g sc.T) sc.T σ p κ K (ArtinGaloisStruct538 κ Ps sc.n)
    (absDef_88 (Ps := Ps) g sc.T sc.n q) (absDef_386 g σ sc.n iA artinGaloisDef_970 S) _ U.lv.Λ le_rfl sumDef_588 hcard U.lv.prop_fld_274 h_det_hyp_82 h_step_hyp_16176
    Sum.inl Sum.inl_injective hpos K.Γ (fun α o => E o α) hW hdvd hom 0 (Or.inl rfl) t ht 0 0 le_rfl
    (by simp) (by simp)
  simpa using key

end AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs1740
