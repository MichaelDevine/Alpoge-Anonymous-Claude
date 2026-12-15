module
public import Proofs.ConvexMeasure.CutOutInWeightConvexMeasureNs326
public import Proofs.ConvexMeasure.CutOutInWeightConvexMeasure686
public import Proofs.CombinatoricsGraph.CutOutInWeightCombinatoricsGraphLe
public import Proofs.ConvexMeasure.ConvexMeasureNs584ConvexMeasureLe
public import Proofs.ConvexMeasure.ConvexMeasureNs584CardZmodLe
public import Proofs.ConvexMeasure.ConvexMeasureNs274ConvexMeasure1744
public import Proofs.ConvexMeasure.ConvexMeasureNs1482ConvexMeasureEqPart4
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesBasicConvexMeasureEq
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesConvexMeasureLe
public import Proofs.ConvexMeasure.ConvexMeasureNs1060LogExpLe
public import Proofs.CoreArithmetic.AnalyticZeroFreeCoreArithmeticMem
public import Proofs.CombinatoricsGraph.AnalyticZeroFreeCombinatoricsGraphEqPart5
public import Proofs.ConvexMeasure.AnalyticZeroFreeConvexMeasureLePart16

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs584

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.CutOutInWeight

def IsConvexMeasureExistsPred28 : Prop :=
  ∃ c : ℕ, ∃ C : ℝ, ∀ {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ]
    {q q₁ q₁' : ℕ} [NeZero q] [NeZero q₁] [NeZero q₁'] {h_step_hyp_58240 : Φ × Fin (r + 1) → AbelianHeightsNs136} {k₀ : ℤ}
    {D R o ν lo U δ δ₁ S Λ e : ℝ} {Θ z h_step_hyp_43606 US zc : ℝ},
    CombinatoricsGraphNs h η β r k₀ →
    ∀ s : CoreArithmeticNs130.CoreArithmeticNs3078 w sc h η β r Φ q q₁ h_step_hyp_58240 k₀ D R o ν lo U δ δ₁ S Λ e,
    ConvexMeasureNs326 c Θ w sc h η β r Φ k₀ z lo U h_step_hyp_43606 US zc δ δ₁ o e Λ →
    Real.log q ≤ z → (q₁' : ℝ) * sc.T ^ c ≤ q₁ → zc ≤ Real.log q₁' →
    Real.log (∏ _x : ArtinGaloisNs1314 Φ β r, (q : ℝ)) ≤ S →
    ∀ h_step_hyp_54638 : ∀ x : ArtinGaloisNs1314 Φ β r, ZmodLogZmodStruct w sc q₁' ((convexMeasureDef_690 (β := β) h η k₀ x).convex_measure_eq_lem_2594 h η), (∀ x, ConvexMeasureNs1482.AbsZmodStruct2 (h_step_hyp_54638 x)) →
      Le IsZmodZmodEqPred20 (artinGaloisDef_42 (β := β) s.y) (ConvexMeasureNs1988.coreArithmeticDef_34 fun x => (h_step_hyp_54638 x).toConvexMeasureNs1988)
        ((2 * δ₁ + C * ConvexMeasureNs1482.tendstoDef sc 8 + C * (convexMeasureDef_68 β r + 1) * (e + Λ * AnalyticZeroFree.artinGaloisDef_72 (sc.T ^ (-3 : ℝ)) S)) *
          Real.sqrt (Fintype.card (ArtinGaloisNs1314 Φ β r)))

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232}

private theorem convex_measure_le_lem_2662 {β : ℝ} {r : ℕ} (l : Fin (convexMeasureDef_68 β r + 1)) : convexMeasureDef_380 β r l ≤ 1 := by
  unfold convexMeasureDef_380 convexMeasureDef_276
  apply div_le_one_of_le₀ _ (by positivity)
  exact Nat.cast_le.mpr (by omega)

private theorem convex_measure_prop_lem_442 {Φ : Type} [Fintype Φ] [DecidableEq Φ] {β : ℝ} {r : ℕ} {Q q : ℕ} [NeZero Q]
    [NeZero q] {ξ : ConvexMeasureNs1988 w (CoreArithmeticNs2200.Box fun _ : Φ × Fin (r + 1) => Q)}
    {y : ConvexMeasureNs1988 w (CoreArithmeticNs2200.Box fun _ : Φ × Fin (r + 1) => q)} {δ : ℝ} (hδ : 0 ≤ δ) (h : Le IsZmodZmodEqPred20 ξ y δ) :
    Le IsZmodZmodEqPred20 (artinGaloisDef_42 (β := β) ξ) (artinGaloisDef_42 (β := β) y) (δ * Real.sqrt (convexMeasureDef_68 β r + 1)) := by
  have hl : ∀ l : Fin (convexMeasureDef_68 β r + 1), Le IsZmodZmodEqPred20 (ξ.smul (convexMeasureDef_380 β r l)) (y.smul (convexMeasureDef_380 β r l)) δ := by
    intro l
    refine PolynomialRingsNs52.polynomial_rings_prop_lem_1776 (PolynomialRingsNs52.convex_measure_eq_lem_1682 h _) ?_
    have h1 : ((convexMeasureDef_380 β r l : ℝ≥0) : ℝ) ≤ 1 := by exact_mod_cast convex_measure_le_lem_2662 l
    have h0 : (0 : ℝ) ≤ convexMeasureDef_380 β r l := (convexMeasureDef_380 β r l).2
    nlinarith
  have hc := PolynomialRingsNs52.convex_measure_eq_lem_4032 (PolynomialRingsNs52.convex_measure_eq_lem_6596 (PolynomialRingsNs52.sqrt_sum_eq_lem hl)
    (PolynomialRingsNs52.convex_measure_eq_lem_4216 (convexMeasureDef_354 (Φ := Φ) (β := β) (r := r) q))) (convexMeasureDef_354 (Φ := Φ) (β := β) (r := r) Q)
  refine PolynomialRingsNs52.polynomial_rings_prop_lem_1776 hc (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Real.sqrt_mul' _ (sq_nonneg δ),
    Real.sqrt_sq hδ, mul_comm]
  push_cast
  ring_nf

private theorem convex_measure_prop_of_zmod_lem_162 {Φ : Type} [Fintype Φ] [DecidableEq Φ] {β : ℝ} {r : ℕ} {Q : ℕ} [NeZero Q]
    (F : Φ × Fin (r + 1) → ConvexMeasureNs1988 w (ZMod Q)) :
    MatrixLinearExpansionNs (artinGaloisDef_42 (β := β) (ConvexMeasureNs1988.coreArithmeticDef_34 F)) (ConvexMeasureNs1988.coreArithmeticDef_34 fun x : ArtinGaloisNs1314 Φ β r => (F x.1).smul (convexMeasureDef_380 β r x.2)) 0 := by
  classical
  intro X hX
  have h_step_hyp_31624 : ∀ x : ArtinGaloisNs1314 Φ β r, MatrixLinearNs1134 fun o => X o x := fun x =>
    convex_measure_prop_of_zmod_lem_206 (q := fun _ => Q) (X := fun x o => X o x) hX x
  have hind : CombinatoricsGraphNs454 fun (x : ArtinGaloisNs1314 Φ β r) (o : towerBound) => X o x := (convex_measure_iff_lem_316.mp hX).2
  obtain ⟨K, hK, hmem, -⟩ := convex_measure_mem_lem_294 hind
    (x := fun x : ArtinGaloisNs1314 Φ β r => convexMeasureDef_380 β r x.2 • (F x.1).Y fun o => X o x) fun x =>
      ⟨convex_measure_eq_lem_3976 (((F x.1).smul (convexMeasureDef_380 β r x.2)).mean _ (h_step_hyp_31624 x)),
        ((F x.1).smul (convexMeasureDef_380 β r x.2)).fix _ (h_step_hyp_31624 x)⟩
  have heq : (artinGaloisDef_42 (β := β) (ConvexMeasureNs1988.coreArithmeticDef_34 F)).Y X =
      (ConvexMeasureNs1988.coreArithmeticDef_34 fun x : ArtinGaloisNs1314 Φ β r => (F x.1).smul (convexMeasureDef_380 β r x.2)).Y X := by
    show core_arithmetic_prop_lem_1546 Finset.univ (fun l => convexMeasureDef_380 β r l • core_arithmetic_prop_lem_1546 Finset.univ fun α => (F α).Y fun o => X o (α, l)) =
      core_arithmetic_prop_lem_1546 Finset.univ fun x : ArtinGaloisNs1314 Φ β r => convexMeasureDef_380 β r x.2 • (F x.1).Y fun o => X o x
    rw [core_arithmetic_eq_lem_7622 hK _ hmem]
    simp only [combinatorics_graph_eq_lem_4698]
  rw [heq, dist_self]

private theorem convex_measure_prop_lem_1044 {Γ : Type} [Fintype Γ] {y y' : ConvexMeasureNs1988 w Γ} {e : ℝ} (h : MatrixLinearExpansionNs y y' e) :
    MatrixLinearExpansionNs y' y e := fun X hX => (dist_comm _ _).trans_le (h X hX)

private theorem convex_measure_eq_lem_4430 (P : AbelianHeightsNs136) (c : ℝ≥0) (h η : ℝ) :
    AbelianHeightsNs136.convex_measure_eq_lem_2594 (fun j k => c * P j k) h η = c • P.convex_measure_eq_lem_2594 h η := by
  funext j μ
  simp only [AbelianHeightsNs136.convex_measure_eq_lem_2594, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> simp

private theorem convex_measure_eq_lem_2710 {P : AbelianHeightsNs136} {m : ℕ} {k₀ k₁ : ℤ} (hP : P.ConvexMeasureSitesNs2 m k₀ k₁) {c : ℝ≥0} (hc : c ≤ 1) :
    AbelianHeightsNs136.ConvexMeasureSitesNs2 (fun j k => c * P j k) m k₀ k₁ := by
  obtain ⟨h1, h2, h3, h4⟩ := hP
  refine ⟨fun k a b hab => ?_, fun j k => ?_, fun j k hj => ?_, fun j k coeff_ne_zero_of_val_lem => ?_⟩
  · exact mul_le_mul_of_nonneg_left (h1 k hab) (by positivity)
  · calc c * P j k ≤ 1 * 1 := mul_le_mul' hc (h2 j k)
      _ = 1 := one_mul 1
  · simp [h3 j k hj]
  · exact h4 j k fun h0 => coeff_ne_zero_of_val_lem (by simp [h0])

private theorem convex_measure_prop_lem_1282 {c₀ : ℕ}
    (hcc : ∀ {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {a b : ℕ → ℝ → ℝ≥0},
      (∀ m μ, a m μ ≤ b m μ) → ∀ {q q' Q : ℕ} [NeZero q] [NeZero q'] [NeZero Q] (_J : w.ConvexMeasureNs1206 sc Q a)
      (_J' : w.ConvexMeasureNs1206 sc Q b) {Q₂ : ℕ} [NeZero Q₂] (h_step_hyp_13320 : w.ConvexMeasureNs1206 sc Q₂ a) {ζ : ZmodLogZmodStruct w sc q a}
      {ζ' : ZmodLogZmodStruct w sc q' b}, ConvexMeasureNs1482.AbsZmodStruct2 ζ → ConvexMeasureNs1482.AbsZmodStruct2 ζ' →
      (q' : ℝ) * sc.T ^ c₀ ≤ q → (q : ℝ) * sc.T ^ 10 ≤ Q → (Q : ℝ) * sc.T ^ 10 ≤ Q₂ →
      Real.log Q₂ ≤ sc.T ^ (1 / 1000 : ℝ) → Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) → ConvexMeasureNs1482.IsTendstoEqPred20 sc →
      Le (ConvexMeasureNs1482.zmodZmodDef_162 q q') ζ.toConvexMeasureNs1988 ζ'.toConvexMeasureNs1988 (ConvexMeasureNs1482.tendstoDef sc 2))
    {sc : CoreArithmeticNs3364} (hT : ConvexMeasureNs1482.IsTendstoEqPred20 sc) {h η lo U zc : ℝ} {m : ℕ} {k₀ k₁ : ℤ}
    (hS : CoreArithmeticNs2200.ConvexMeasureNs848 w sc h η m k₀ k₁ lo U zc) {P PolynomialRingsNs1260 : AbelianHeightsNs136} (hP : P.ConvexMeasureSitesNs2 m k₀ k₁) (hPb : PolynomialRingsNs1260.ConvexMeasureSitesNs2 m k₀ k₁)
    {c : ℝ≥0} (hc : c ≤ 1) (hle : ∀ j k, c * P j k ≤ PolynomialRingsNs1260 j k)
    {q q' Q Q₂ : ℕ} [NeZero q] [NeZero q'] [NeZero Q] [NeZero Q₂]
    (h_step_hyp_57614 : zc ≤ Real.log q) (h_mem_hyp_3974 : Real.log q ≤ U) (hlo : lo ≤ Real.log Q) (h_step_hyp_2524 : Q ≤ Q₂)
    (h_log_le_hyp_10 : Real.log Q₂ ≤ U) (hUT : U ≤ sc.T ^ (1 / 1000 : ℝ))
    (hq' : (q' : ℝ) * sc.T ^ c₀ ≤ q) (h_step_hyp_4534 : (q : ℝ) * sc.T ^ 10 ≤ Q) (hQ₂ : (Q : ℝ) * sc.T ^ 10 ≤ Q₂)
    (h_step_hyp_52278 : ZmodLogZmodStruct w sc q (P.convex_measure_eq_lem_2594 h η)) (h_norm_lt_hyp_52 : ConvexMeasureNs1482.AbsZmodStruct2 h_step_hyp_52278)
    (h_step_hyp_9794 : ZmodLogZmodStruct w sc q' (PolynomialRingsNs1260.convex_measure_eq_lem_2594 h η)) (h_mem_hyp_2364 : ConvexMeasureNs1482.AbsZmodStruct2 h_step_hyp_9794) :
    Le (ConvexMeasureNs1482.zmodZmodDef_162 q q') (h_step_hyp_52278.toConvexMeasureNs1988.smul c) h_step_hyp_9794.toConvexMeasureNs1988 (5 * ConvexMeasureNs1482.tendstoDef sc 2) := by
  have hPc : AbelianHeightsNs136.ConvexMeasureSitesNs2 (fun j k => c * P j k) m k₀ k₁ := convex_measure_eq_lem_2710 hP hc
  have h_step_hyp_1450 : AbelianHeightsNs136.ConvexMeasureSitesNs2 (fun j k => (1 / 2 : ℝ≥0) * (P j k + c * P j k)) m k₀ k₁ := ConvexMeasureNs1060.convex_measure_eq_lem_3092 hP hPc
  have mvpoly_poly_supp_mem_lem_114 : AbelianHeightsNs136.convex_measure_eq_lem_2594 (fun j k => c * P j k) h η = c • P.convex_measure_eq_lem_2594 h η := convex_measure_eq_lem_4430 P c h η
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 : AbelianHeightsNs136.convex_measure_eq_lem_2594 (fun j k => (1 / 2 : ℝ≥0) * (P j k + c * P j k)) h η =
      (1 / 2 : ℝ≥0) • (P.convex_measure_eq_lem_2594 h η + c • P.convex_measure_eq_lem_2594 h η) := by
    rw [ConvexMeasureNs1060.convex_measure_eq_lem_6334 P (fun j k => c * P j k), mvpoly_poly_supp_mem_lem_114]
  have h_lt_hyp_742 : (0 : ℝ) < Q := Nat.cast_pos.2 (NeZero.pos Q)
  have hQQ' : (Q : ℝ) ≤ Q₂ := by exact_mod_cast h_step_hyp_2524
  have h_le_hyp_1918 : Real.log Q ≤ U := (Real.log_le_log h_lt_hyp_742 hQQ').trans h_log_le_hyp_10
  have h_lt_hyp_1814 : lo ≤ Real.log Q₂ := hlo.trans (Real.log_le_log h_lt_hyp_742 hQQ')
  obtain ⟨CoreArithmeticNs896⟩ := (hS P hP).1 Q hlo h_le_hyp_1918
  obtain ⟨IsAnalyticDetDerivLePred⟩ := (hS PolynomialRingsNs1260 hPb).1 Q hlo h_le_hyp_1918
  have h_eq_hyp_5698 := (hS _ hPc).1 Q hlo h_le_hyp_1918
  rw [mvpoly_poly_supp_mem_lem_114] at h_eq_hyp_5698
  obtain ⟨h_step_hyp_4200⟩ := h_eq_hyp_5698
  have h_le_hyp_5118 := (hS _ hPc).1 Q₂ h_lt_hyp_1814 h_log_le_hyp_10
  rw [mvpoly_poly_supp_mem_lem_114] at h_le_hyp_5118
  obtain ⟨J₂⟩ := h_le_hyp_5118
  have h_step_hyp_51740 := (hS _ h_step_hyp_1450).1 Q hlo h_le_hyp_1918
  rw [polynomial_rings_eq_of_mvpoly_poly_lem_560] at h_step_hyp_51740
  obtain ⟨MatrixLinearNs1444⟩ := h_step_hyp_51740
  have h_eq_hyp_4332 := (hS _ hPc).2 q h_step_hyp_57614 h_mem_hyp_3974
  rw [mvpoly_poly_supp_mem_lem_114] at h_eq_hyp_4332
  obtain ⟨h_step_hyp_28448, hca⟩ := h_eq_hyp_4332
  have h_step_hyp_7920 := (hS _ h_step_hyp_1450).2 q h_step_hyp_57614 h_mem_hyp_3974
  rw [polynomial_rings_eq_of_mvpoly_poly_lem_560] at h_step_hyp_7920
  obtain ⟨h_step_hyp_55514, hm⟩ := h_step_hyp_7920
  have h_step_hyp_55370 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) := h_le_hyp_1918.trans hUT
  have h_log_le_hyp_482 : Real.log Q₂ ≤ sc.T ^ (1 / 1000 : ℝ) := h_log_le_hyp_10.trans hUT
  have hn := ConvexMeasureNs1482.convex_measure_prop_of_log_lem_18 c h_step_hyp_4534 h_step_hyp_55370 hT CoreArithmeticNs896 h_step_hyp_4200 MatrixLinearNs1444 hm h_norm_lt_hyp_52 hca
  have hab : ∀ j μ, (c • P.convex_measure_eq_lem_2594 h η) j μ ≤ PolynomialRingsNs1260.convex_measure_eq_lem_2594 h η j μ := by
    intro j μ
    simp only [AbelianHeightsNs136.convex_measure_eq_lem_2594, Pi.smul_apply, smul_eq_mul]
    split_ifs
    · exact hle _ _
    · simp
  have hl := hcc hab h_step_hyp_4200 IsAnalyticDetDerivLePred J₂ hca h_mem_hyp_2364 hq' h_step_hyp_4534 hQ₂ h_log_le_hyp_482 h_step_hyp_55370 hT
  refine PolynomialRingsNs52.polynomial_rings_prop_lem_1776 (PolynomialRingsNs52.convex_measure_prop_lem_472 hl (convex_measure_prop_lem_1044 hn)) ?_
  have h_lt_hyp_1728 : (0 : ℝ) < sc.T := lt_of_lt_of_le (by positivity) hT.1
  have he : 0 ≤ ConvexMeasureNs1482.tendstoDef sc 2 := by unfold ConvexMeasureNs1482.tendstoDef; exact Real.rpow_nonneg h_lt_hyp_1728.le _
  have hc' : ((c : ℝ≥0) : ℝ) ≤ 1 := by exact_mod_cast hc
  have hc0 : (0 : ℝ) ≤ c := c.2
  nlinarith

private theorem convex_measure_le_lem_802 {τ τ' S : ℝ} (h0 : 0 ≤ τ) (h : τ ≤ τ') (hS : 0 ≤ S) :
    AnalyticZeroFree.artinGaloisDef_72 τ S ≤ AnalyticZeroFree.artinGaloisDef_72 τ' S := by
  unfold AnalyticZeroFree.artinGaloisDef_72
  apply Real.sqrt_le_sqrt
  have h1 := Real.rpow_le_rpow h0 h (by norm_num : (0 : ℝ) ≤ 3 / 4)
  have h2 := mul_le_mul_of_nonneg_right h hS
  linarith

private theorem convex_measure_prop_lem_96 {Φ : Type} [Fintype Φ] [DecidableEq Φ] {β : ℝ} {r : ℕ} {q q' : ℕ} [NeZero q] [NeZero q']
    (hE : ¬ Nonempty (ArtinGaloisNs1314 Φ β r)) (ξ : ConvexMeasureNs1988 w (CoreArithmeticNs2200.Box fun _ : ArtinGaloisNs1314 Φ β r => q))
    (y : ConvexMeasureNs1988 w (CoreArithmeticNs2200.Box fun _ : ArtinGaloisNs1314 Φ β r => q')) {δ : ℝ} (hδ : 0 ≤ δ) : Le IsZmodZmodEqPred20 ξ y δ := by
  have coreArithmeticDef_2274 : ∀ (a : CoreArithmeticNs2200.Box fun _ : ArtinGaloisNs1314 Φ β r => q) (d : CoreArithmeticNs2200.Box fun _ : ArtinGaloisNs1314 Φ β r => q'),
      IsZmodZmodEqPred20 a d = a := fun a d => funext fun x => (hE ⟨x⟩).elim
  refine ⟨fun d => ?_, fun A X _ => ?_⟩
  · have hf : (fun a => IsZmodZmodEqPred20 a d) = id := funext fun a => coreArithmeticDef_2274 a d
    rw [hf]; exact Function.bijective_id
  · have hf : (fun o => IsZmodZmodEqPred20 (A o) (X o)) = A := funext fun o => coreArithmeticDef_2274 _ _
    rw [hf, dist_self]
    exact hδ

private theorem zmod_eq_of_bij_lem_22 {σ : Type} {Q q : σ → ℕ} (d : ∀ α, ZMod (q α)) :
    Function.Bijective fun a : (∀ α, ZMod (Q α)) => IsZmodZmodEqPred20 a d := by
  have hf : (fun a : (∀ α, ZMod (Q α)) => IsZmodZmodEqPred20 a d) = fun a => a + fun α => ((d α).val : ZMod (Q α)) :=
    rfl
  rw [hf]; exact (Equiv.addRight _).bijective

private theorem convex_measure_exists_of_log_lem {T lo : ℝ} (hT : 1 ≤ T) (q₁ : ℕ) [NeZero q₁] :
    ∃ Q Q₂ : ℕ, NeZero Q ∧ NeZero Q₂ ∧ Q ≤ Q₂ ∧ (q₁ : ℝ) * T ^ 10 ≤ Q ∧ (Q : ℝ) * T ^ 10 ≤ Q₂ ∧
      lo ≤ Real.log Q ∧ Real.log Q₂ ≤ Real.log q₁ + max 0 lo + 20 * Real.log T + 2 := by
  have h_lt_hyp_1728 : (0 : ℝ) < T := lt_of_lt_of_le one_pos hT
  have h_norm_hyp_30 : 0 ≤ Real.log T := Real.log_nonneg hT
  have hx₁ : 0 ≤ max 0 lo + 10 * Real.log T := add_nonneg (le_max_left _ _) (by positivity)
  obtain ⟨N₁, hN₁, h_step_hyp_59920, h_step_hyp_62334⟩ := ConvexMeasureNs1060.log_exp_le_lem_126 hx₁
  obtain ⟨N₂, hN₂, h_step_hyp_37256, h_step_hyp_41360⟩ := ConvexMeasureNs1060.log_exp_le_lem_126 (x := 10 * Real.log T) (by positivity)
  have hq₁ : (1 : ℝ) ≤ q₁ := Nat.one_le_cast.2 (NeZero.pos q₁)
  have hN₁' : (1 : ℝ) ≤ N₁ := Nat.one_le_cast.2 hN₁
  have hN₂' : (1 : ℝ) ≤ N₂ := Nat.one_le_cast.2 hN₂
  have h_ne_zero_hyp_2010 : Real.exp (10 * Real.log T) = T ^ 10 := by
    rw [show (10 : ℝ) * Real.log T = Real.log (T ^ 10) by rw [Real.log_pow]; norm_num,
      Real.exp_log (by positivity)]
  have h_step_hyp_23638 : T ^ 10 ≤ (N₁ : ℝ) := by
    rw [← h_ne_zero_hyp_2010]
    exact (Real.exp_le_exp.2 (by linarith [le_max_left 0 lo])).trans h_step_hyp_59920
  have h_step_hyp_29610 : T ^ 10 ≤ (N₂ : ℝ) := by rw [← h_ne_zero_hyp_2010]; exact h_step_hyp_37256
  have hl₁ : max 0 lo + 10 * Real.log T ≤ Real.log N₁ := by
    rw [← Real.log_exp (max 0 lo + 10 * Real.log T)]
    exact Real.log_le_log (Real.exp_pos _) h_step_hyp_59920
  refine ⟨q₁ * N₁, q₁ * N₁ * N₂, ⟨Nat.mul_ne_zero (NeZero.ne q₁) (by omega)⟩,
    ⟨Nat.mul_ne_zero (Nat.mul_ne_zero (NeZero.ne q₁) (by omega)) (by omega)⟩,
    Nat.le_mul_of_pos_right _ (by omega), ?_, ?_, ?_, ?_⟩
  · push_cast
    exact mul_le_mul_of_nonneg_left h_step_hyp_23638 (by positivity)
  · push_cast
    exact mul_le_mul_of_nonneg_left h_step_hyp_29610 (by positivity)
  · push_cast
    rw [Real.log_mul (by positivity) (by positivity)]
    have := Real.log_nonneg hq₁
    linarith [le_max_right 0 lo]
  · push_cast
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
    linarith

theorem convex_measure_eq_lem_3094 : IsConvexMeasureExistsPred28 := by
  obtain ⟨c₀, hcc⟩ := ConvexMeasureNs1482.ConvexMeasureNs274.log_le_lem_402
  refine ⟨c₀ + 4, 10, ?_⟩
  intro w sc h η β r Φ _ _ q q₁ q₁' _ _ _ h_step_hyp_58240 k₀ D R o ν lo U δ δ₁ S Λ e Θ z h_step_hyp_43606 US zc hN s hR hqz h_step_hyp_27734 deriv_card_coeff_prop_lem
    hS h_step_hyp_54638 h_mem_hyp_1702
  have hT := hR.env.polynomial_rings_exists_lem_300
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have h_lt_hyp_1728 : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos val_fld_5822
  have h_log_height_hyp_12 : 1 ≤ Real.log sc.T := by
    rw [Real.le_log_iff_exp_le h_lt_hyp_1728]
    have h3 := Real.exp_one_lt_d9
    have h5 : (3 : ℝ) ≤ sc.T :=
      le_trans (le_trans (by norm_num : (3 : ℝ) ≤ 10) (le_self_pow₀ (by norm_num) (by norm_num))) hT.1
    linarith
  have matrix_linear_eq_lem_6442 : 0 ≤ ConvexMeasureNs1482.tendstoDef sc 2 := by unfold ConvexMeasureNs1482.tendstoDef; exact Real.rpow_nonneg h_lt_hyp_1728.le _
  have h_le_hyp_4498 : ConvexMeasureNs1482.tendstoDef sc 2 ≤ ConvexMeasureNs1482.tendstoDef sc 8 := by
    unfold ConvexMeasureNs1482.tendstoDef
    exact Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
  have hS0 : 0 ≤ S := by
    refine le_trans (Real.log_nonneg ?_) hS
    rw [Finset.prod_const]
    exact one_le_pow₀ (Nat.one_le_cast.2 (NeZero.pos q))
  have core_arithmetic_exists_lem_758 : 0 ≤ AnalyticZeroFree.artinGaloisDef_72 (sc.T ^ (-3 : ℝ)) S := by unfold AnalyticZeroFree.artinGaloisDef_72; exact Real.sqrt_nonneg _
  have hbase : 0 ≤ 2 * δ₁ + 10 * ConvexMeasureNs1482.tendstoDef sc 8 +
      10 * (convexMeasureDef_68 β r + 1) * (e + Λ * AnalyticZeroFree.artinGaloisDef_72 (sc.T ^ (-3 : ℝ)) S) := by
    have := hR.prop_fld_2366; have := hR.convex_measure_le_lem_1218; have := hR.prop_fld_1696
    have : 0 ≤ ConvexMeasureNs1482.tendstoDef sc 8 := by unfold ConvexMeasureNs1482.tendstoDef; exact Real.rpow_nonneg h_lt_hyp_1728.le _
    positivity
  by_cases hNe : Nonempty (ArtinGaloisNs1314 Φ β r)
  swap
  · exact convex_measure_prop_lem_96 (w := w) (Φ := Φ) (β := β) (r := r) (q := q) (q' := q₁') hNe (artinGaloisDef_42 (β := β) s.y)
      (ConvexMeasureNs1988.coreArithmeticDef_34 fun x => (h_step_hyp_54638 x).toConvexMeasureNs1988) (mul_nonneg hbase (Real.sqrt_nonneg _))
  have hM1 : (1 : ℝ) ≤ Fintype.card (ArtinGaloisNs1314 Φ β r) := by exact_mod_cast Fintype.card_pos
  have hA1 : 1 ≤ Real.sqrt (Fintype.card (ArtinGaloisNs1314 Φ β r)) := Real.one_le_sqrt.2 hM1
  have h_lt_hyp_1586 : (0 : ℝ) < q₁ := Nat.cast_pos.2 (NeZero.pos q₁)
  have h_lt_hyp_2250 : (0 : ℝ) < q₁' := Nat.cast_pos.2 (NeZero.pos q₁')
  have h_mem_hyp_1064 : (1 : ℝ) ≤ sc.T ^ (c₀ + 4) := one_le_pow₀ val_fld_5822
  have h_le_hyp_5842 : (q₁' : ℝ) ≤ q₁ := le_trans (le_mul_of_one_le_right h_lt_hyp_2250.le h_mem_hyp_1064) h_step_hyp_27734
  have h_le_hyp_2766 : (q₁ : ℝ) ≤ q :=
    le_trans (le_mul_of_one_le_right h_lt_hyp_1586.le (one_le_pow₀ val_fld_5822)) s.val_fld_4388
  have h_log_le_hyp_424 : zc ≤ Real.log q₁ := deriv_card_coeff_prop_lem.trans (Real.log_le_log h_lt_hyp_2250 h_le_hyp_5842)
  have h_log_le_hyp_778 : Real.log q₁ ≤ z := (Real.log_le_log h_lt_hyp_1586 h_le_hyp_2766).trans hqz
  have h_le_hyp_2288 : 0 ≤ sc.T ^ (1 / 2000 : ℝ) := Real.rpow_nonneg h_lt_hyp_1728.le _
  have h_eq_hyp_2054 := hR.combinatorics_graph_le_lem_2790; have h_step_hyp_21816 := hR.log_le_fld_10
  have h_log_le_hyp_1206 : Real.log q₁ ≤ US := by linarith
  have hq₀ : (q₁' : ℝ) * sc.T ^ c₀ ≤ q₁ :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ val_fld_5822 (by omega)) h_lt_hyp_2250.le) h_step_hyp_27734
  obtain ⟨Q, Q₂, h_ne_zero_hyp_604, h_lt_hyp_440, h_step_hyp_2524, h_step_hyp_4534, hQ₂, hlo, h_step_hyp_18266⟩ := convex_measure_exists_of_log_lem (lo := h_step_hyp_43606) val_fld_5822 q₁
  have h_log_le_hyp_10 : Real.log Q₂ ≤ US := by
    have := max_le h_le_hyp_2288 hR.prop_fld_1306
    linarith
  have hcell : ∀ α : Φ × Fin (r + 1), ∃ ζ : ZmodLogZmodStruct w sc q₁ ((CoreArithmeticNs130.primePrimeDef_36 r η k₀ α.2).convex_measure_eq_lem_2594 h η),
      ConvexMeasureNs1482.AbsZmodStruct2 ζ := fun α => (hR.abelian_heights_eq_lem_2442 _ (CombinatoricsGraphNs682.combinatorics_graph_lt_lem_720 hN α.2)).2 q₁ h_log_le_hyp_424 h_log_le_hyp_1206
  choose h_step_hyp_56660 h_step_hyp_40630 using hcell
  have h₁ := convex_measure_prop_lem_442 (β := β) (mul_nonneg hR.prop_fld_2366 (Real.sqrt_nonneg _)) (s.upper h_step_hyp_56660 h_step_hyp_40630)
  have hx : ∀ x : ArtinGaloisNs1314 Φ β r, Le (ConvexMeasureNs1482.zmodZmodDef_162 q₁ q₁') ((h_step_hyp_56660 x.1).toConvexMeasureNs1988.smul (convexMeasureDef_380 β r x.2))
      (h_step_hyp_54638 x).toConvexMeasureNs1988 (5 * ConvexMeasureNs1482.tendstoDef sc 2) := fun x =>
    convex_measure_prop_lem_1282 hcc hT hR.abelian_heights_eq_lem_2442 (CombinatoricsGraphNs682.combinatorics_graph_lt_lem_720 hN x.1.2) (convex_measure_prop_lem_292 hN x.1.2 (Nat.lt_succ_iff.1 x.2.2))
      (convex_measure_le_lem_2662 x.2) (fun j k => convex_measure_le_lem_2332 hN x.1.2 x.2 j k) h_log_le_hyp_424 h_log_le_hyp_1206 hlo h_step_hyp_2524 h_log_le_hyp_10 hR.prop_fld_1702
      hq₀ h_step_hyp_4534 hQ₂ (h_step_hyp_56660 x.1) (h_step_hyp_40630 x.1) (h_step_hyp_54638 x) (h_mem_hyp_1702 x)
  have h₂ := PolynomialRingsNs52.convex_measure_prop_lem_472 (PolynomialRingsNs52.sqrt_sum_eq_lem hx)
    (convex_measure_prop_lem_1044 (convex_measure_prop_of_zmod_lem_162 (β := β) fun α => (h_step_hyp_56660 α).toConvexMeasureNs1988))
  have absDef_164 := convex_measure_prop_lem_1406 (β := β) hR.prop_fld_1696 hR.convex_measure_le_lem_1218 s.mod
  have hτ := card_sum_zmod_ne_lem (σ := ArtinGaloisNs1314 Φ β r) (Q := fun _ => q) (q := fun _ => q₁) (p := fun _ => q₁')
  have h_le_hyp_8702 : (0 : ℝ) ≤ ∑ _x : ArtinGaloisNs1314 Φ β r, (q₁' : ℝ) / q₁ := by positivity
  have hsum : ∑ _x : ArtinGaloisNs1314 Φ β r, (q₁' : ℝ) / q₁ = Fintype.card (ArtinGaloisNs1314 Φ β r) * ((q₁' : ℝ) / q₁) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h_eq_hyp_4880 : (q₁' : ℝ) / q₁ ≤ (sc.T ^ (c₀ + 4))⁻¹ := by
    rw [div_le_iff₀ h_lt_hyp_1586, inv_mul_eq_div, le_div_iff₀ (by positivity)]
    exact h_step_hyp_27734
  have h_finrank_hyp_70 : (Fintype.card (ArtinGaloisNs1314 Φ β r) : ℝ) ≤ sc.T := by
    refine hR.card_le.trans ?_
    calc sc.T ^ (1 / 100000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
      _ = sc.T := Real.rpow_one _
  have deriv_coeff_nat_deg_le_lem_6 : sc.T * sc.T ^ 3 ≤ sc.T ^ (c₀ + 4) := by
    rw [← pow_succ']
    exact pow_le_pow_right₀ val_fld_5822 (by omega)
  have h_eq_hyp_322 : sc.T * (sc.T ^ (c₀ + 4))⁻¹ ≤ (sc.T ^ 3)⁻¹ := by
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ (by positivity)]
    exact deriv_coeff_nat_deg_le_lem_6
  have val_fld_5644 : sc.T ^ (-3 : ℝ) = (sc.T ^ 3)⁻¹ := by
    rw [Real.rpow_neg h_lt_hyp_1728.le]
    norm_cast
  have h_le_hyp_3706 : ∑ _x : ArtinGaloisNs1314 Φ β r, (q₁' : ℝ) / q₁ ≤ sc.T ^ (-3 : ℝ) := by
    rw [hsum, val_fld_5644]
    refine le_trans ?_ h_eq_hyp_322
    exact mul_le_mul h_finrank_hyp_70 h_eq_hyp_4880 (by positivity) h_lt_hyp_1728.le
  have hτ1 : ∑ _x : ArtinGaloisNs1314 Φ β r, (q₁' : ℝ) / q₁ ≤ 1 :=
    h_le_hyp_3706.trans (Real.rpow_le_one_of_one_le_of_nonpos val_fld_5822 (by norm_num))
  refine PolynomialRingsNs52.polynomial_rings_prop_lem_1776 (PolynomialRingsNs52.convex_measure_prop_of_bij_card_lem_2 (h_step_hyp_41292 := IsZmodZmodEqPred20) h₁ h₂ (fun d => zmod_eq_of_bij_lem_22 d) h_le_hyp_8702 hτ1 ?_ absDef_164) ?_
  · convert hτ using 3
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rfl
  · have h_card_hyp_8 : (Fintype.card (ArtinGaloisNs1314 Φ β r) : ℝ) =
        Fintype.card (Φ × Fin (r + 1)) * ((convexMeasureDef_68 β r : ℝ) + 1) := by
      simp only [ArtinGaloisNs1314, Fintype.card_prod, Fintype.card_fin]
      push_cast
      ring
    have h_step_hyp_25826 : Real.sqrt (Fintype.card (Φ × Fin (r + 1))) * Real.sqrt ((convexMeasureDef_68 β r : ℝ) + 1) =
        Real.sqrt (Fintype.card (ArtinGaloisNs1314 Φ β r)) := by
      rw [h_card_hyp_8, Real.sqrt_mul (Nat.cast_nonneg _)]
    have h_le_hyp_10968 : Real.sqrt (∑ _x : ArtinGaloisNs1314 Φ β r, (5 * ConvexMeasureNs1482.tendstoDef sc 2) ^ 2) =
        5 * ConvexMeasureNs1482.tendstoDef sc 2 * Real.sqrt (Fintype.card (ArtinGaloisNs1314 Φ β r)) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg _),
        Real.sqrt_sq (by positivity), mul_comm]
    have h_le_hyp_8318 := convex_measure_le_lem_802 h_le_hyp_8702 h_le_hyp_3706 hS0
    have schemes_curves_mem_lem_272 : 0 ≤ AnalyticZeroFree.artinGaloisDef_72 (∑ _x : ArtinGaloisNs1314 Φ β r, (q₁' : ℝ) / q₁) S := by
      unfold AnalyticZeroFree.artinGaloisDef_72; exact Real.sqrt_nonneg _
    rw [mul_assoc δ₁, h_step_hyp_25826, h_le_hyp_10968]
    set A := Real.sqrt (Fintype.card (ArtinGaloisNs1314 Φ β r))
    set b : ℝ := (convexMeasureDef_68 β r : ℝ) + 1
    have hb : 1 ≤ b := by simp only [b]; linarith [(Nat.cast_nonneg (convexMeasureDef_68 β r) : (0 : ℝ) ≤ convexMeasureDef_68 β r)]
    have he := hR.convex_measure_le_lem_1218; have hΛ := hR.prop_fld_1696
    have h1 : b * e ≤ 10 * b * e * A := by
      have hX : 0 ≤ b * e := by positivity
      calc b * e = (b * e) * 1 := by ring
        _ ≤ (b * e) * (10 * A) := mul_le_mul_of_nonneg_left (by linarith) hX
        _ = 10 * b * e * A := by ring
    have h2 : b * Λ * AnalyticZeroFree.artinGaloisDef_72 (∑ _x : ArtinGaloisNs1314 Φ β r, (q₁' : ℝ) / q₁) S ≤
        10 * b * Λ * AnalyticZeroFree.artinGaloisDef_72 (sc.T ^ (-3 : ℝ)) S * A := by
      have h_step_hyp_60220 : 0 ≤ b * Λ := by positivity
      have hX : 0 ≤ b * Λ * AnalyticZeroFree.artinGaloisDef_72 (sc.T ^ (-3 : ℝ)) S := by positivity
      calc b * Λ * AnalyticZeroFree.artinGaloisDef_72 (∑ _x : ArtinGaloisNs1314 Φ β r, (q₁' : ℝ) / q₁) S
          ≤ b * Λ * AnalyticZeroFree.artinGaloisDef_72 (sc.T ^ (-3 : ℝ)) S := mul_le_mul_of_nonneg_left h_le_hyp_8318 h_step_hyp_60220
        _ = (b * Λ * AnalyticZeroFree.artinGaloisDef_72 (sc.T ^ (-3 : ℝ)) S) * 1 := by ring
        _ ≤ (b * Λ * AnalyticZeroFree.artinGaloisDef_72 (sc.T ^ (-3 : ℝ)) S) * (10 * A) :=
          mul_le_mul_of_nonneg_left (by linarith) hX
        _ = 10 * b * Λ * AnalyticZeroFree.artinGaloisDef_72 (sc.T ^ (-3 : ℝ)) S * A := by ring
    have h3 : 5 * ConvexMeasureNs1482.tendstoDef sc 2 * A ≤ 5 * ConvexMeasureNs1482.tendstoDef sc 8 * A := by
      have := mul_le_mul_of_nonneg_right h_le_hyp_4498 (by positivity : (0 : ℝ) ≤ 5 * A)
      linarith
    have hfin : (2 * δ₁ + 10 * ConvexMeasureNs1482.tendstoDef sc 8 + 10 * b * (e + Λ * AnalyticZeroFree.artinGaloisDef_72 (sc.T ^ (-3 : ℝ)) S)) * A =
        2 * (δ₁ * A) + 2 * (5 * ConvexMeasureNs1482.tendstoDef sc 8 * A) + 10 * b * e * A +
          10 * b * Λ * AnalyticZeroFree.artinGaloisDef_72 (sc.T ^ (-3 : ℝ)) S * A := by ring
    rw [hfin]
    linarith

end ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs584
