module

public import Proofs.ConvexMeasure.ConvexMeasureNs1482ArtinGaloisMem
public import Proofs.MatrixLinear.ArtinDedekindLSeriesRelationsMatrix26
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesBasicConvexMeasureEq
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesConvexMeasure214
public import Proofs.ConvexMeasure.ConvexMeasureNs2118ConvexMeasureLe
public import Proofs.ConvexMeasure.ConvexMeasureNs620ConvexMeasureExpPart3
public import Proofs.ConvexMeasure.ConvexMeasureNs232CardEq424
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleMetricConvexMeasureEqPart2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.ConvexMeasureNs1060

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.ConvexMeasureNs1482 ArtinDedekindLSeries.ConvexMeasureNs2118

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232}

open Classical in
private theorem card_eq_lem_186 {Γ Θ : Type} [Fintype Γ] [Fintype Θ] {f : Γ → Θ} (hf : CoreArithmeticNs118 f)
    (P : Θ → Prop) :
    (Finset.univ.filter fun x => P (f x)).card * Fintype.card Θ =
      (Finset.univ.filter P).card * Fintype.card Γ := by
  have h1 : (Finset.univ.filter fun x => P (f x)).card =
      ∑ c ∈ Finset.univ.filter P, (Finset.univ.filter fun x => f x = c).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := f) (t := Finset.univ.filter P)]
    · refine Finset.sum_congr rfl fun c hc => ?_
      congr 1
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
      constructor
      · exact fun h => h.2
      · intro h; exact ⟨h ▸ hc, h⟩
    · intro x hx
      simpa using hx
  have h2 : ∀ c, (Finset.univ.filter fun x => f x = c).card * Fintype.card Θ = Fintype.card Γ := by
    intro c
    have := hf c
    rwa [Nat.card_eq_fintype_card, Fintype.card_subtype] at this
  rw [h1, Finset.sum_mul, Finset.sum_congr rfl fun c _ => h2 c, Finset.sum_const, smul_eq_mul]

private theorem convex_measure_prop_lem_1446 {Γ Δ Θ : Type} [Fintype Γ] [Fintype Δ] [Fintype Θ] {f : Γ → Δ} {g : Δ → Θ}
    (hf : CoreArithmeticNs118 f) (hg : CoreArithmeticNs118 g) : CoreArithmeticNs118 (g ∘ f) := by
  classical
  intro c
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have a1 := card_eq_lem_186 hf (fun d => g d = c)
  have a2 := hg c
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at a2
  rcases Nat.eq_zero_or_pos (Fintype.card Δ) with h0 | hpos
  · have : IsEmpty Δ := Fintype.card_eq_zero_iff.1 h0
    have : IsEmpty Γ := ⟨fun x => isEmptyElim (f x)⟩
    simp [Fintype.card_eq_zero]
  · apply Nat.eq_of_mul_eq_mul_right hpos
    calc (Finset.univ.filter fun x => (g ∘ f) x = c).card * Fintype.card Θ * Fintype.card Δ
        = (Finset.univ.filter fun x => g (f x) = c).card * Fintype.card Δ * Fintype.card Θ := by
          simp only [Function.comp]; ring
      _ = (Finset.univ.filter fun d => g d = c).card * Fintype.card Θ * Fintype.card Γ := by
          rw [a1]; ring
      _ = Fintype.card Γ * Fintype.card Δ := by rw [a2]; ring

private theorem convex_measure_prop_lem_698 {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {act : Γ → Δ → Γ}
    {ξ val_fld_48 : ConvexMeasureNs1988 w Γ} {y y' : ConvexMeasureNs1988 w Δ} {δ : ℝ} (h : Le act ξ y δ)
    (hξ : ∀ A, ξ.Y A = val_fld_48.Y A) (hy : ∀ X, y.Y X = y'.Y X) : Le act val_fld_48 y' δ := by
  refine ⟨h.1, fun A X h_log_hyp_334 => ?_⟩
  rw [← hξ, ← hξ, ← hy]
  exact h.2 A X h_log_hyp_334

private theorem convex_measure_prop_of_inj_lem_10 {Γ Δ Θ witt_fld : Type} [Fintype Γ] [Fintype Δ] [Fintype Θ] [Fintype witt_fld]
    {act : Γ → Δ → Γ} {ξ : ConvexMeasureNs1988 w Γ} {y : ConvexMeasureNs1988 w Δ} {δ : ℝ} (h : Le act ξ y δ) (ρ : ℝ≥0) (φ : Γ → Θ)
    (ψ : Δ → witt_fld) (b : witt_fld → Θ → Θ) (hb : ∀ e, Function.Injective (b e))
    (hφ : ∀ a d, φ (act a d) = b (ψ d) (φ a)) : Le act (convex_measure_prop_lem_130 ρ φ ξ) (convex_measure_prop_lem_130 ρ ψ y) δ := by
  have h' := core_arithmetic_le_lem_86 h (convex_measure_prop_of_inj_bij_lem h.1 ρ φ ψ b hb hφ)
  rw [add_zero] at h'
  refine convex_measure_prop_lem_698 h' (fun A => ?_) (fun X => ?_)
  · show ξ.Y A ⊞₂ ((0 : w.A.M.F) ⊞₂ _) = _
    rw [convex_measure_eq_lem_2438]
    rfl
  · show y.Y X ⊞₂ ((0 : w.A.M.F) ⊞₂ _) = _
    rw [convex_measure_eq_lem_2438]
    rfl

private theorem zmod_eq_of_inj_lem_16 {σ : Type} {Q q : σ → ℕ} (d : ∀ α, ZMod (q α)) :
    Function.Injective fun a : ∀ α, ZMod (Q α) => IsZmodZmodEqPred20 a d := by
  intro a a' h
  funext α
  have h' := congrFun h α
  simp only [IsZmodZmodEqPred20] at h'
  exact add_right_cancel h'

private theorem zmod_eq_of_bij_lem_12 {σ : Type} [Fintype σ] {Q₀ Q q q' : σ → ℕ} [∀ α, NeZero (Q₀ α)]
    [∀ α, NeZero (Q α)] (d : (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) :
    Function.Bijective fun p : (∀ α, ZMod (Q₀ α)) × (∀ α, ZMod (Q α)) =>
      (IsZmodZmodEqPred20 p.1 d.1, IsZmodZmodEqPred20 p.2 d.2) := by
  rw [← Finite.injective_iff_bijective]
  intro p p' h
  simp only [Prod.mk.injEq] at h
  exact Prod.ext (zmod_eq_of_inj_lem_16 d.1 h.1) (zmod_eq_of_inj_lem_16 d.2 h.2)

theorem convex_measure_prop_of_log_card_lem_72 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {σ : Type} [Fintype σ] [DecidableEq σ] (hT : IsTendstoEqPred20 sc)
    (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    {q q' Q₀ Q' : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] [∀ α, NeZero (Q₀ α)] [∀ α, NeZero (Q' α)]
    {a : σ → ℕ → ℝ → ℝ≥0} (h_log_hyp : ∀ α, Real.log (Q₀ α) ≤ sc.T ^ (1 / 1000 : ℝ))
    (hq : ∀ α, (q' α : ℝ) * sc.T ^ 4 ≤ q α) (hQ' : ∀ α, (q' α : ℝ) * sc.T ^ 4 ≤ Q' α)
    (θ : ℝ≥0) (J₀ : ∀ α, w.ConvexMeasureNs1206 sc (Q₀ α) (a α)) (y : ConvexMeasureNs1988 w (∀ α, ZMod (q α))) {δ₁ : ℝ}
    (h : Le IsZmodZmodEqPred20 (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (J₀ α).toArtinGaloisNs814.toConvexMeasureNs1988) y δ₁) :
    Le (fun (b : (∀ α, ZMod (Q₀ α)) × (∀ α, ZMod (Q' α))) (d : (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) =>
        (IsZmodZmodEqPred20 b.1 d.1, IsZmodZmodEqPred20 b.2 d.2))
      (card_prop_lem_8 θ (convex_measure_prop_lem_130 θ Prod.fst (ideal_exists_lem 2 Prod.fst Prod.snd (IsZmodZmodPropPred26 θ Q' (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (J₀ α).toArtinGaloisNs814.toConvexMeasureNs1988)))))
      (card_prop_lem_8 θ (convex_measure_prop_lem_130 θ Prod.fst (ideal_exists_lem 2 Prod.fst Prod.snd (IsZmodZmodPropPred26 θ q' y))))
      (δ₁ + tendstoDef sc 1 * √(Fintype.card σ)) := by
  classical
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 10)) hT.1
  have val_fld_2864 : (0 : ℝ) < sc.T := by linarith
  have h_step_hyp_58010 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
    calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
      _ = sc.T := Real.rpow_one _
  have prop_fld_1538 : (0 : ℝ) ≤ Fintype.card σ := Nat.cast_nonneg _
  have h_le_hyp_8702 : (0 : ℝ) ≤ 2 * Fintype.card σ * (sc.T ^ 4)⁻¹ := by positivity
  have hτ1 : 2 * (Fintype.card σ : ℝ) * (sc.T ^ 4)⁻¹ ≤ 1 := by
    have h2 : (2 : ℝ) ≤ sc.T := le_trans (le_trans (by norm_num : (2 : ℝ) ≤ 10 ^ 1)
      (pow_le_pow_right₀ (by norm_num) (by norm_num : 1 ≤ 5000))) hT.1
    have h3 : (2 : ℝ) ≤ sc.T ^ 3 := le_trans h2 (le_self_pow₀ val_fld_5822 (by norm_num))
    have h4 : 2 * sc.T ≤ sc.T ^ 4 := by
      calc 2 * sc.T ≤ sc.T ^ 3 * sc.T := mul_le_mul_of_nonneg_right h3 val_fld_2864.le
        _ = sc.T ^ 4 := by ring
    have h_step_hyp_29554 : (Fintype.card σ : ℝ) ≤ sc.T := le_trans hσ h_step_hyp_58010
    rw [mul_inv_le_iff₀ (by positivity), one_mul]
    linarith
  have hS0 : 0 ≤ ∑ α, Real.log (Q₀ α) := Finset.sum_nonneg fun α _ =>
    Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne (Q₀ α)))
  have hS : ∑ α, Real.log (Q₀ α) ≤ sc.T := by
    calc ∑ α, Real.log (Q₀ α) ≤ ∑ _α : σ, sc.T ^ (1 / 1000 : ℝ) := Finset.sum_le_sum fun α _ => h_log_hyp α
      _ = Fintype.card σ * sc.T ^ (1 / 1000 : ℝ) := by simp
      _ ≤ sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (1 / 1000 : ℝ) := mul_le_mul_of_nonneg_right hσ (by positivity)
      _ = sc.T ^ (1 / 1000 + 1 / 1000 : ℝ) := (Real.rpow_add val_fld_2864 _ _).symm
      _ ≤ sc.T := by
        calc sc.T ^ (1 / 1000 + 1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
          _ = sc.T := Real.rpow_one _
  have h1 := convex_measure_eq_lem_6596 h (zmod_eq_lem_842 (Q₀ := q) (Q := q'))
  have hj : CoreArithmeticNs118 (fun p : Unit × ((∀ α, ZMod (Q₀ α)) × (∀ α, ZMod (Q' α))) => IsZmodZmodEqPred20 p.2.1 p.2.2) :=
    convex_measure_prop_lem_1446 (matrix_linear_eq_lem_9380 (Φ := Unit)) (zmod_eq_lem_842 (Q₀ := Q₀) (Q := Q'))
  have hn : MatrixLinearExpansionNs (convex_measure_prop_lem_130 1 Prod.fst (tensorLiouvilleDef_10 _ hj (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (J₀ α).toArtinGaloisNs814.toConvexMeasureNs1988)))
      (convex_measure_prop_lem_130 1 Prod.fst (tensorLiouvilleDef_10 Prod.snd matrix_linear_eq_lem_9380
        (tensorLiouvilleDef_10 _ (zmod_eq_lem_842 (Q₀ := Q₀) (Q := Q')) (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (J₀ α).toArtinGaloisNs814.toConvexMeasureNs1988)))) 0 :=
    fun X _ => (dist_self _).le
  have hc := ConvexMeasureNs232.zmod_ne_lem_60 (Q₀ := Q₀) (Q := Q') (q := q) (q' := q') val_fld_5822 hq hQ'
  have h2 := PolynomialRingsNs52.computable_abs_le_lem (act' := fun (p : (∀ α, ZMod (Q₀ α)) × (∀ α, ZMod (Q' α)))
      (d : (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) => (IsZmodZmodEqPred20 p.1 d.1, IsZmodZmodEqPred20 p.2 d.2))
    zmod_eq_of_bij_lem_12 hj 1 hn (card_eq_of_log_lem_4 hT hσ h_log_hyp J₀ (S := ∑ α, Real.log (Q₀ α)) le_rfl) h_le_hyp_8702 hτ1
    (by convert hc using 4) h1
  have h3 := convex_measure_prop_of_inj_lem_10 h2 θ Prod.snd Prod.snd (fun e x => IsZmodZmodEqPred20 x e) (fun e => zmod_eq_of_inj_lem_16 e)
    (fun _ _ => rfl)
  have h_eq_hyp_9622 : Le (fun (b : (∀ α, ZMod (Q₀ α)) × (∀ α, ZMod (Q' α))) (d : (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) =>
        (IsZmodZmodEqPred20 b.1 d.1, IsZmodZmodEqPred20 b.2 d.2))
      (IsZmodZmodPropPred26 θ Q' (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (J₀ α).toArtinGaloisNs814.toConvexMeasureNs1988)) (IsZmodZmodPropPred26 θ q' y) _ :=
    convex_measure_prop_lem_698 h3 (fun A => rfl) (fun X => rfl)
  have h4 := convex_measure_prop_of_inj_lem_10 h_eq_hyp_9622 2 Prod.fst Prod.fst (fun e x => IsZmodZmodEqPred20 x e) (fun e => zmod_eq_of_inj_lem_16 e)
    (fun _ _ => rfl)
  have h5 := convex_measure_prop_of_inj_lem_10 h4 2 Prod.snd Prod.snd (fun e x => IsZmodZmodEqPred20 x e) (fun e => zmod_eq_of_inj_lem_16 e)
    (fun _ _ => rfl)
  have core_arithmetic_eq_lem_23628 := convex_measure_prop_lem_1688 h5 2
  have h7 := convex_measure_prop_of_inj_lem_10 core_arithmetic_eq_lem_23628 θ Prod.fst Prod.fst (fun e x => IsZmodZmodEqPred20 x e) (fun e => zmod_eq_of_inj_lem_16 e)
    (fun _ _ => rfl)
  have h_dvd_hyp_98 := convex_measure_prop_lem_1688 h7 θ
  refine polynomial_rings_prop_lem_1776 h_dvd_hyp_98 ?_
  have hb := sum_le_lem_506 hT prop_fld_1538 hσ h_le_hyp_8702 le_rfl hS0 hS
  have he0 : 0 < sc.e := sc.polynomial_rings_lt_lem_40
  have hf1 : 0 ≤ coreArithmeticDef_620 (2 * (sc.T ^ 10)⁻¹ + 2 * sc.τ) sc.T := Real.sqrt_nonneg _
  have hf2 : 0 ≤ coreArithmeticDef_620 (2 * (sc.T ^ 4)⁻¹ + sc.τ) sc.T := Real.sqrt_nonneg _
  have hx1 : 0 ≤ (Fintype.card σ : ℝ) * (70 * sc.e + 40 * coreArithmeticDef_620 (2 * (sc.T ^ 10)⁻¹ + 2 * sc.τ) sc.T) := by
    positivity
  have hx2 : 0 ≤ (Fintype.card σ : ℝ) * (50 * sc.e + 4 * coreArithmeticDef_620 (2 * (sc.T ^ 4)⁻¹ + sc.τ) sc.T) := by
    positivity
  linarith

end ArtinDedekindLSeries.ConvexMeasureNs1060
