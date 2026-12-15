module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisNs750
public import Proofs.ArtinGalois.CombinatoricsGraphNs618LogCardExists
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGalois780
public import Proofs.ArtinGalois.CombinatoricsGraphNs618LogLe688
public import Proofs.ArtinGalois.CombinatoricsGraphNs618MonoPart3
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart29

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ConvexMeasureNs2026 AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace ArtinGaloisNs1260

variable {w : CombinatoricsGraphNs232 L} {sc : CoreArithmeticNs3364} {g : CoreArithmeticNs2422} {c c' : ℕ} {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀]
  [Fintype σ₁] [DecidableEq σ₁] {h_step_hyp_47426 h_step_hyp_44734 : Type} [Fintype h_step_hyp_47426] [DecidableEq h_step_hyp_47426] [Fintype h_step_hyp_44734] [DecidableEq h_step_hyp_44734]
  {N : ℕ} [NeZero N] {AlgebraicNumbers : σ₀ ⊕ σ₁ → ℕ} [∀ γ, NeZero (AlgebraicNumbers γ)]

theorem artin_galois_le_lem_2616 (exp_eventually_lem_18 : w.ArtinGaloisNs1530 c sc g) : 1 ≤ g.β * sc.T := by
  have hT : (1 : ℝ) ≤ sc.T := by linarith [sc.artin_galois_le_lem_1846]
  have hβ : 1 ≤ g.β := (one_le_pow₀ hT).trans exp_eventually_lem_18.2.1.2.2.1
  exact one_le_mul_of_one_le_of_one_le hβ hT

def mono (MatrixLinearNs2022 : ArtinGaloisNs2146 w sc g c σ₀ σ₁ h_step_hyp_47426 h_step_hyp_44734 N AlgebraicNumbers) (h : c' ≤ c) (h_mem_hyp_3552 : 1 ≤ g.β * sc.T) :
    ArtinGaloisNs2146 w sc g c' σ₀ σ₁ h_step_hyp_47426 h_step_hyp_44734 N AlgebraicNumbers :=
  { MatrixLinearNs2022 with
    prop_fld_1736 := fun γ => ⟨by
        have h0 : 0 ≤ (g.β * sc.T) ^ c' := pow_nonneg (zero_le_one.trans h_mem_hyp_3552) _
        have h1 : (g.β * sc.T) ^ c' ≤ (g.β * sc.T) ^ c := pow_le_pow_right₀ h_mem_hyp_3552 h
        have h2 := (MatrixLinearNs2022.prop_fld_1736 γ).1
        rcases le_or_gt 0 (sc.Y ^ sc.n) with hY | hY
        · exact (mul_le_mul_of_nonneg_left h1 hY).trans h2
        · nlinarith [Nat.cast_nonneg (α := ℝ) (AlgebraicNumbers γ)], (MatrixLinearNs2022.prop_fld_1736 γ).2⟩
    val_fld_5894 := ⟨(mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith [sc.artin_galois_le_lem_1846]) h)
        (Nat.cast_nonneg _)).trans MatrixLinearNs2022.val_fld_5894.1, MatrixLinearNs2022.val_fld_5894.2⟩ }

def artinGaloisDef_1450 (MatrixLinearNs2022 : ArtinGaloisNs2146 w sc g c σ₀ σ₁ h_step_hyp_47426 h_step_hyp_44734 N AlgebraicNumbers) (h : c' ≤ c) (h_mem_hyp_3552 : 1 ≤ g.β * sc.T)
    {F : Finset (𝓞 L)} (CurveReduction : ArtinGaloisStruct100 (mono MatrixLinearNs2022 h h_mem_hyp_3552) F) : ArtinGaloisStruct100 MatrixLinearNs2022 F :=
  { CurveReduction with }

end ArtinGaloisNs1260

theorem card_le_lem_980 (hH : IsExpGaloisExistsPred L) : ∃ c₂ : ℕ, 1000 ≤ c₂ ∧ ∀ c : ℕ, c₂ ≤ c →
    ∀ (w : CombinatoricsGraphNs232 L) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422), w.ArtinGaloisNs1530 c sc g →
    ∀ (σ₀ : Type) [Fintype σ₀] [DecidableEq σ₀] (h_step_hyp_47426 h_step_hyp_44734 : Type) [Fintype h_step_hyp_47426] [DecidableEq h_step_hyp_47426] [Fintype h_step_hyp_44734]
      [DecidableEq h_step_hyp_44734] (N : ℕ) [NeZero N] (AlgebraicNumbers : σ₀ ⊕ Unit → ℕ) [∀ γ, NeZero (AlgebraicNumbers γ)]
      (MatrixLinearNs2022 : ArtinGaloisNs2146 w sc g c σ₀ Unit h_step_hyp_47426 h_step_hyp_44734 N AlgebraicNumbers) (F : Finset (𝓞 L)), F.card ≤ 2 →
    ∀ (p : CoreArithmeticNs226 L) (lo hi : ℝ), g.β ≤ lo → lo ≤ hi → hi ≤ g.β * sc.T ^ 2 → MatrixLinearNs2022.ConvexMeasureNs1968 lo hi →
    ∀ (C : Type) [Fintype C] [DecidableEq C], hi / lo ≤ Fintype.card C * (1 - 1 / sc.T) →
    ∀ (c₀ : C) (ul : C → 𝓞 L), ul c₀ = 0 → Nat.card (𝓞 L ⧸ RingHom.ker p.1.ι) = Fintype.card C →
      (Fintype.card C : ℝ) ≤ sc.T → Function.Injective (fun v => p.1.ι (MatrixLinearNs2022.τ • ul v)) →
      (∀ v (m : ℤ), m < 0 → MatrixLinearNs2022.τ • ul v ≠ (m : 𝓞 L)) → (∀ v, NumberField.house (ul v : L) ≤ sc.T ^ 62) →
    ∃ D : ArtinGaloisNs750 w sc g c σ₀ h_step_hyp_47426 h_step_hyp_44734 N AlgebraicNumbers C p,
      D.MatrixLinearNs2022 = MatrixLinearNs2022 ∧ D.F = F ∧ D.lo = lo ∧ D.hi = hi ∧ D.c₀ = c₀ ∧ D.ul = ul := by
  obtain ⟨c₁, hc₁⟩ := artin_galois_prop_lem_780 hH
  obtain ⟨c₃, hc₃⟩ := ArtinGaloisNs1716.artin_galois_le_lem_3126 (L := L)
  refine ⟨max 1000 (max c₁ c₃), le_max_left _ _, ?_⟩
  intro c hc w sc g exp_eventually_lem_18 σ₀ _ _ h_step_hyp_47426 h_step_hyp_44734 _ _ _ _ N _ AlgebraicNumbers _ MatrixLinearNs2022 F hF p lo hi h_le_hyp_10894 hlh hhi h_le_hyp_860 C _ _ h_eq_hyp_4880 c₀ ul combinatorics_graph_mem_of_abs_lem_2
    hcard h_step_hyp_23234 hinj hneg h_step_hyp_7268
  have h_le_hyp_8238 : 1000 ≤ c := le_trans (le_max_left _ _) hc
  have h_le_hyp_4146 : c₁ ≤ c := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hc
  have h_le_hyp_6206 : c₃ ≤ c := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hc
  have h_mem_hyp_3552 : 1 ≤ g.β * sc.T := ArtinGaloisNs1260.artin_galois_le_lem_2616 exp_eventually_lem_18
  let CurveReduction : ArtinGaloisStruct100 MatrixLinearNs2022 F := ArtinGaloisNs1260.artinGaloisDef_1450 MatrixLinearNs2022 h_le_hyp_4146 h_mem_hyp_3552
    (hc₁ w sc g (CombinatoricsGraphNs232.ArtinGaloisNs1530.mono w h_le_hyp_4146 exp_eventually_lem_18) σ₀ Unit h_step_hyp_47426 h_step_hyp_44734 N AlgebraicNumbers (ArtinGaloisNs1260.mono MatrixLinearNs2022 h_le_hyp_4146 h_mem_hyp_3552) F hF).some
  haveI : Nonempty C := ⟨c₀⟩
  have hoff : ∀ v v', MatrixLinearNs2022.τ • ul v ≠ ((CurveReduction.cN v' : ℤ) : 𝓞 L) := fun v v' =>
    hneg v _ (by have := (CurveReduction.prop_fld_1922 v').2; omega)
  have h_eq_hyp_636 := fun v => hc₃ c h_le_hyp_6206 w sc g exp_eventually_lem_18 σ₀ Unit h_step_hyp_47426 h_step_hyp_44734 N AlgebraicNumbers MatrixLinearNs2022 (ul v) (h_step_hyp_7268 v)
  have h_step_hyp_30152 : ∀ v q, (w.res p).CoreArithmeticNs28 CurveReduction.D.matrixLinearDef_38 ((p.1.ι (MatrixLinearNs2022.τ • ul v) : PrimeZmodPrimeStruct p.1.P) : OnePoint (PrimeZmodPrimeStruct p.1.P)) q ≤
      g.β ^ 2 * sc.T ^ 40 := fun v q =>
    artin_galois_prop_of_inj_card_lem_6 CurveReduction h_le_hyp_8238 exp_eventually_lem_18 p h_step_hyp_23234 ul hinj hoff h_step_hyp_7268 h_eq_hyp_636 h_le_hyp_10894 hlh hhi h_le_hyp_860 h_eq_hyp_4880 v q
  exact ⟨⟨MatrixLinearNs2022, exp_eventually_lem_18, h_le_hyp_8238, F, CurveReduction, lo, hi, h_le_hyp_10894, hlh, hhi, h_le_hyp_860, h_eq_hyp_4880, c₀, ul, combinatorics_graph_mem_of_abs_lem_2, hcard, h_step_hyp_23234, hinj, hoff,
    h_step_hyp_7268, h_step_hyp_30152⟩, rfl, rfl, rfl, rfl, rfl, rfl⟩

end AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332
