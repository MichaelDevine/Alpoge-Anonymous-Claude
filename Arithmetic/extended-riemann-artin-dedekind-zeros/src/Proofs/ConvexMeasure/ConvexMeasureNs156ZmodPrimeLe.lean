module

public import Proofs.ConvexMeasure.ConvexMeasureNs1506ZmodEqPrime
public import Proofs.ConvexMeasure.ConvexMeasureNs1424ConvexMeasureEq
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs368CombinatoricsGraphPrime
public import Proofs.MatrixLinear.MatrixLinearNs1622Matrix306
public import Proofs.ConvexMeasure.ConvexMeasureNs1578ConvexMeasureLe
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs464LogPrimeAbs
public import Proofs.CoreArithmetic.CoreArithmeticNs2372MatrixLinearLe
public import Proofs.CombinatoricsGraph.AnalyticZeroFreeCombinatoricsGraphEq

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.PolynomialRingsNs34.ConvexMeasureNs156

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ConvexMeasureNs2026 AnalyticZeroFree.CombinatoricsGraphNs730 ArtinDedekindLSeries.PolynomialRingsNs34.MatrixLinearNs ArtinDedekindLSeries.CoreArithmeticNs2200 ArtinDedekindLSeries.PolynomialRingsNs34 ArtinDedekindLSeries.PolynomialRingsNs34.ConvexMeasureNs440

open Classical in
def IsZmodPrimeLePred (P : Nat.Primes) {k : ℕ} (ν : Fin k → ℤ) : Finset (OnePoint (ZMod (P : ℕ))) :=
  Finset.univ.image fun v => (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))

open AnalyticZeroFree.Cone in
open Classical in
theorem convex_measure_prop_of_prime_lem_6 (w : AnalyticZeroFree.CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) {Pl h_step_hyp_49496 σ : Type} [Fintype Pl] [Fintype h_step_hyp_49496] [Fintype σ]
    [DecidableEq σ] (e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ) (st : σ → ℕ → ℝ → ℝ≥0)
    (hst : ∀ α, ConvexMeasureNs1910 sc.n (st α)) (hle : ∀ α j μ, st α j μ ≤ 1) (matrix_linear_eq_lem_8968 : IsConvexMeasureLePred78 e st)
    (lo hi : ℝ) (hsupp : ∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi)
    (hs1 : ∀ α j μ, st α j μ ≠ 0 → 1 < μ) (hhi : hi ≤ 19 / 10 * lo) (hlh : lo ≤ hi)
    (σ' : ℝ≥0) (hσ1 : 1 ≤ σ') (h_le_hyp_11510 : (σ' : ℝ) ≤ lo)
    (P : Nat.Primes) (h_step_hyp_8564 : 7 ≤ (P : ℕ)) [Fact (P : ℕ).Prime]
    (E : σ → towerBound → ZMod ((P : ℕ) ^ sc.n)) (hE : MatrixLinearNs1134 fun o α => E α o)
    {k : ℕ} (hk : 3 ≤ k) (ν : Fin k → ℤ) (hinj : Function.Injective fun v => (ν v : ZMod P))
    (s : ℤ) (h_sum_hyp_34 : ∀ v, (ν v : ZMod P) ≠ (s : ZMod P))
    (x : Fin k → w.A.M.F) (IsMvpolyPolyMvpolyLePred2 y : w.A.M.F) {δ₁ η MvpolyPolyStruct30 : ℝ} (hδ₁ : 0 ≤ δ₁)
    (hx : ∀ v : Fin k, ∃ norm_sum_le_lem_4 : (w.core P).W'.M.F, ConvexMeasureNs956 norm_sum_le_lem_4 ∧
      dist (w.A.primeDef_126 P (x v)) ((w.core P).convexMeasureDef_4 (core_arithmetic_prop_lem_1546 Finset.univ (Sum.elim
        (fun π => zmodDef_164 (w.sys P h_step_hyp_8564) sc.n (st (e.up π)) (st (e.lo π)) (E (e.up π)) (E (e.lo π))
          ((((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))))
        (fun i => primeZmodDef_20 (w.sys P h_step_hyp_8564) sc.n (st (e (Sum.inr i))) (E (e (Sum.inr i))))) ⊞₂ norm_sum_le_lem_4)) ≤ δ₁)
    (hxi : ∃ matrixLinearDef_166 : (w.core P).W'.M.F, ConvexMeasureNs956 matrixLinearDef_166 ∧
      dist (w.A.primeDef_126 P IsMvpolyPolyMvpolyLePred2) ((w.core P).convexMeasureDef_4 (core_arithmetic_prop_lem_1546 Finset.univ (Sum.elim
        (fun π => primeZmodDef_20 (w.sys P h_step_hyp_8564) sc.n (IsPrimeZmodLtPred4 sc.n fun _ => 1) (E (e.lo π)))
        (fun i => primeZmodDef_20 (w.sys P h_step_hyp_8564) sc.n (IsPrimeZmodLtPred4 sc.n fun _ => 1) (E (e (Sum.inr i))))) ⊞₂ matrixLinearDef_166)) ≤ δ₁)
    (hy : dist (w.A.primeDef_126 P y) ((w.core P).convexMeasureDef_4 (core_arithmetic_prop_lem_1546 Finset.univ (Sum.elim
        (fun π => zmodDef_164 (w.sys P h_step_hyp_8564) sc.n (st (e.up π)) (st (e.lo π)) (E (e.up π)) (E (e.lo π))
          (((s : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))))
        (fun i => primeZmodDef_20 (w.sys P h_step_hyp_8564) sc.n (st (e (Sum.inr i))) (E (e (Sum.inr i))))))) ≤ δ₁)
    (D : ConvexMeasureNs2026.Data2 w.A.M (k + 1)) (h_le_hyp_776 : ∀ u, norm_integral_eq_of_measurable_lem (D.z u) ≤ MvpolyPolyStruct30)
    (hDz : ∀ u : Fin k, dist (D.z u.castSucc) (σ' • x u) ≤ η)
    (h_le_hyp_12454 : dist (D.z (Fin.last k)) (hi.toNNReal • IsMvpolyPolyMvpolyLePred2) ≤ η)
    (hp : 16 * (sc.n : ℝ) ^ 2 * (k + 2) * hi ≤ (P : ℕ))
    (h_step_hyp_57490 : 8 * √(sc.n : ℝ) * ((k + 1) * (MvpolyPolyStruct30 + η + ((σ' : ℝ) + hi) * δ₁)) ≤ (P : ℕ))
    (z : OnePoint (PrimeZmodPrimeStruct P) → (w.A.res P).M.F) (hz : ∀ v, z (primePrimeDef_10 P ν v) = w.A.primeDef_126 P (D.z v.castSucc))
    (hzi : z OnePoint.infty = w.A.primeDef_126 P (D.z (Fin.last k))) :
    k * σ' * sumDef_196 sc.n st + hi * sumDef_564 e sc.n st - 2 * Fintype.card Pl -
        ((k + 1) * (η + ((σ' : ℝ) + hi) * δ₁) * norm_integral_eq_of_measurable_lem y + δ₁ * ((k + 1) * (MvpolyPolyStruct30 + η + ((σ' : ℝ) + hi) * δ₁))) ≤
      tensorLiouvilleDef_126 (convexMeasureDef_844 (P : ℕ) (insert OnePoint.infty (Finset.univ.image (primePrimeDef_10 P ν))) z
        ((s : PrimeZmodPrimeStruct P) : OnePoint (PrimeZmodPrimeStruct P))) (w.A.primeDef_126 P y) := by
  have h_step_hyp_16530 : (1 : ℝ) ≤ σ' := by exact_mod_cast hσ1
  have h_lt_hyp_202 : (0 : ℝ) ≤ hi := by linarith
  have h_eq_hyp_7754 : ((hi.toNNReal : ℝ≥0) : ℝ) = hi := Real.coe_toNNReal _ h_lt_hyp_202
  have hι : Function.Injective fun u : Fin k => (((ν u : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) :=
    fun a b h => hinj (OnePoint.coe_injective h)
  have hNcard : (IsZmodPrimeLePred P ν).card = k := by
    rw [IsZmodPrimeLePred, Finset.card_image_of_injective _ hι, Finset.card_univ, Fintype.card_fin]
  have h_step_hyp_51838 : OnePoint.infty ∉ IsZmodPrimeLePred P ν := by
    intro h
    rw [IsZmodPrimeLePred, Finset.mem_image] at h
    obtain ⟨v, -, core_arithmetic_eq_lem_15176⟩ := h
    exact OnePoint.coe_ne_infty _ core_arithmetic_eq_lem_15176
  choose norm_sum_le_lem_4 h_submodule_mem_hyp_8 using hx
  obtain ⟨matrixLinearDef_166, coreArithmeticDef_1336⟩ := hxi
  obtain ⟨B, hB⟩ : ∃ B : Fin k → (w.core P).W'.M.F, ∀ u, B u = core_arithmetic_prop_lem_1546 Finset.univ (Sum.elim
      (fun π => zmodDef_164 (w.sys P h_step_hyp_8564) sc.n (st (e.up π)) (st (e.lo π)) (E (e.up π)) (E (e.lo π))
        ((((ν u : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))))
      (fun i => primeZmodDef_20 (w.sys P h_step_hyp_8564) sc.n (st (e (Sum.inr i))) (E (e (Sum.inr i))))) := ⟨_, fun u => rfl⟩
  obtain ⟨CoreArithmeticNs3880, hBi⟩ : ∃ CoreArithmeticNs3880 : (w.core P).W'.M.F, CoreArithmeticNs3880 = core_arithmetic_prop_lem_1546 Finset.univ (Sum.elim
      (fun π => primeZmodDef_20 (w.sys P h_step_hyp_8564) sc.n (IsPrimeZmodLtPred4 sc.n fun _ => 1) (E (e.lo π)))
      (fun i => primeZmodDef_20 (w.sys P h_step_hyp_8564) sc.n (IsPrimeZmodLtPred4 sc.n fun _ => 1) (E (e (Sum.inr i))))) := ⟨_, rfl⟩
  have h_step_hyp_18230 : ∀ u, ConvexMeasureNs956 (norm_sum_le_lem_4 u) ∧ dist (w.A.primeDef_126 P (x u)) ((w.core P).convexMeasureDef_4 (B u ⊞₂ norm_sum_le_lem_4 u)) ≤ δ₁ := fun u => by
    rw [hB u]
    exact h_submodule_mem_hyp_8 u
  have h_step_hyp_53910 : ConvexMeasureNs956 matrixLinearDef_166 ∧ dist (w.A.primeDef_126 P IsMvpolyPolyMvpolyLePred2) ((w.core P).convexMeasureDef_4 (CoreArithmeticNs3880 ⊞₂ matrixLinearDef_166)) ≤ δ₁ := by
    rw [hBi]
    exact coreArithmeticDef_1336
  obtain ⟨zc, deriv_card_coeff_prop_lem, h_step_hyp_61064⟩ : ∃ zc : OnePoint (ZMod (P : ℕ)) → (w.core P).W'.M.F,
      (∀ u, zc ((((ν u : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))) = σ' • (B u ⊞₂ norm_sum_le_lem_4 u)) ∧
        zc OnePoint.infty = hi.toNNReal • (CoreArithmeticNs3880 ⊞₂ matrixLinearDef_166) := by
    refine ⟨fun v => if v = OnePoint.infty then hi.toNNReal • (CoreArithmeticNs3880 ⊞₂ matrixLinearDef_166) else
      Function.extend (fun u : Fin k => (((ν u : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))))
        (fun u => σ' • (B u ⊞₂ norm_sum_le_lem_4 u)) (fun _ => 0) v, fun u => ?_, ?_⟩
    · simp only [if_neg (OnePoint.coe_ne_infty _)]
      exact hι.extend_apply _ _ u
    · exact if_pos rfl
  have h_le_hyp_13008 : ∀ v ∈ IsZmodPrimeLePred P ν, ∃ h_step_hyp_26254 : (w.core P).W'.M.F, ConvexMeasureNs956 h_step_hyp_26254 ∧
      zc v = σ' • (core_arithmetic_prop_lem_1546 Finset.univ (Sum.elim
        (fun π => zmodDef_164 (w.sys P h_step_hyp_8564) sc.n (st (e.up π)) (st (e.lo π)) (E (e.up π)) (E (e.lo π)) v)
        (fun i => primeZmodDef_20 (w.sys P h_step_hyp_8564) sc.n (st (e (Sum.inr i))) (E (e (Sum.inr i))))) ⊞₂ h_step_hyp_26254) := by
    intro v core_arithmetic_eq_lem_15176
    rw [IsZmodPrimeLePred, Finset.mem_image] at core_arithmetic_eq_lem_15176
    obtain ⟨u, -, rfl⟩ := core_arithmetic_eq_lem_15176
    exact ⟨norm_sum_le_lem_4 u, (h_submodule_mem_hyp_8 u).1, by rw [deriv_card_coeff_prop_lem u, hB u]⟩
  have hzI : ∃ ei' : (w.core P).W'.M.F, ConvexMeasureNs956 ei' ∧
      zc OnePoint.infty = hi.toNNReal • (core_arithmetic_prop_lem_1546 Finset.univ (Sum.elim
        (fun π => primeZmodDef_20 (w.sys P h_step_hyp_8564) sc.n (IsPrimeZmodLtPred4 sc.n fun _ => 1) (E (e.lo π)))
        (fun i => primeZmodDef_20 (w.sys P h_step_hyp_8564) sc.n (IsPrimeZmodLtPred4 sc.n fun _ => 1) (E (e (Sum.inr i))))) ⊞₂ ei') :=
    ⟨matrixLinearDef_166, coreArithmeticDef_1336.1, by rw [h_step_hyp_61064, hBi]⟩
  have hs' : (((s : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) ∉ insert OnePoint.infty (IsZmodPrimeLePred P ν) := by
    rw [Finset.mem_insert, not_or]
    refine ⟨OnePoint.coe_ne_infty _, ?_⟩
    rw [IsZmodPrimeLePred, Finset.mem_image]
    rintro ⟨v, -, core_arithmetic_eq_lem_15176⟩
    exact h_sum_hyp_34 v (OnePoint.coe_injective core_arithmetic_eq_lem_15176)
  have h_step_hyp_16176 : ∀ (a : w.A.M.F) (b : (w.core P).W'.M.F), dist (w.A.primeDef_126 P a) ((w.core P).convexMeasureDef_4 b) ≤ δ₁ →
      norm_integral_eq_of_measurable_lem b ≤ norm_integral_eq_of_measurable_lem a + δ₁ := by
    intro a b hab
    rw [← (Core.convex_measure_eq_lem_6734 (w.core P) b b).2, ← PlacedTensorLiouville.MatrixLinearNs110.convex_measure_eq_lem_3584 P a]
    have h2 := dist_triangle ((w.core P).convexMeasureDef_4 b) (w.A.primeDef_126 P a) 0
    rw [dist_comm ((w.core P).convexMeasureDef_4 b) (w.A.primeDef_126 P a)] at h2
    show dist ((w.core P).convexMeasureDef_4 b) 0 ≤ dist (w.A.primeDef_126 P a) 0 + δ₁
    linarith
  have h_le_hyp_7018 : ∀ (a b : w.A.M.F), norm_integral_eq_of_measurable_lem a ≤ norm_integral_eq_of_measurable_lem b + dist b a := by
    intro a b
    show dist a 0 ≤ dist b 0 + dist b a
    linarith [dist_triangle a b 0, dist_comm a b]
  have h_mem_hyp_3762 : ∀ v ∈ insert OnePoint.infty (IsZmodPrimeLePred P ν), norm_integral_eq_of_measurable_lem (zc v) ≤ MvpolyPolyStruct30 + η + ((σ' : ℝ) + hi) * δ₁ := by
    intro v core_arithmetic_eq_lem_15176
    rw [Finset.mem_insert] at core_arithmetic_eq_lem_15176
    rcases core_arithmetic_eq_lem_15176 with rfl | core_arithmetic_eq_lem_15176
    · rw [h_step_hyp_61064, CoreArithmeticNs3666.convex_measure_eq_lem_6884, h_eq_hyp_7754]
      have h1 := h_step_hyp_16176 IsMvpolyPolyMvpolyLePred2 _ h_step_hyp_53910.2
      have h3 := h_le_hyp_7018 (hi.toNNReal • IsMvpolyPolyMvpolyLePred2) (D.z (Fin.last k))
      rw [CoreArithmeticNs3666.convex_measure_eq_lem_6884, h_eq_hyp_7754] at h3
      have h4 := h_le_hyp_776 (Fin.last k)
      have h5 : hi * norm_integral_eq_of_measurable_lem (CoreArithmeticNs3880 ⊞₂ matrixLinearDef_166) ≤ hi * norm_integral_eq_of_measurable_lem IsMvpolyPolyMvpolyLePred2 + hi * δ₁ := by
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left h1 h_lt_hyp_202
      have core_arithmetic_eq_lem_23628 : 0 ≤ (σ' : ℝ) * δ₁ := by positivity
      have h7 : ((σ' : ℝ) + hi) * δ₁ = σ' * δ₁ + hi * δ₁ := by ring
      linarith [h_le_hyp_12454]
    · rw [IsZmodPrimeLePred, Finset.mem_image] at core_arithmetic_eq_lem_15176
      obtain ⟨u, -, rfl⟩ := core_arithmetic_eq_lem_15176
      rw [deriv_card_coeff_prop_lem u, CoreArithmeticNs3666.convex_measure_eq_lem_6884]
      have h1 := h_step_hyp_16176 (x u) _ (h_step_hyp_18230 u).2
      have h3 := h_le_hyp_7018 (σ' • x u) (D.z u.castSucc)
      rw [CoreArithmeticNs3666.convex_measure_eq_lem_6884] at h3
      have h4 := h_le_hyp_776 u.castSucc
      have h5 : (σ' : ℝ) * norm_integral_eq_of_measurable_lem (B u ⊞₂ norm_sum_le_lem_4 u) ≤ σ' * norm_integral_eq_of_measurable_lem (x u) + σ' * δ₁ := by
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left h1 (NNReal.coe_nonneg σ')
      have core_arithmetic_eq_lem_23628 : 0 ≤ hi * δ₁ := by positivity
      have h7 : ((σ' : ℝ) + hi) * δ₁ = σ' * δ₁ + hi * δ₁ := by ring
      linarith [hDz u]
  have hwit := ArtinDedekindLSeries.PolynomialRingsNs34.ConvexMeasureNs1424.norm_abs_le_lem_116 w sc e st hst hle matrix_linear_eq_lem_8968 lo hi hsupp hs1 hhi hlh σ' hσ1 h_le_hyp_11510 P h_step_hyp_8564
    E hE (IsZmodPrimeLePred P ν) h_step_hyp_51838 (by rw [hNcard]; exact hk) zc h_le_hyp_13008 hzI _ hs' h_mem_hyp_3762 (by rw [hNcard]; exact hp)
    (by rw [hNcard]; exact h_step_hyp_57490)
  rw [hNcard] at hwit
  have h_step_hyp_48538 : ∀ v, dist (z (primePrimeDef_10 P ν v))
      ((w.core P).convexMeasureDef_4 (zc ((((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))))) ≤
      η + ((σ' : ℝ) + hi) * δ₁ := by
    intro v
    rw [hz v, deriv_card_coeff_prop_lem v, Core.convex_measure_eq_zero_lem_566]
    have h1 := dist_triangle (w.A.primeDef_126 P (D.z v.castSucc)) (w.A.primeDef_126 P (σ' • x v))
      (σ' • (w.core P).convexMeasureDef_4 (B v ⊞₂ norm_sum_le_lem_4 v))
    rw [PlacedTensorLiouville.MatrixLinearNs110.convex_measure_eq_lem_6320, CoreArithmeticNs3666.convex_measure_eq_zero_lem] at h1
    have h2 := w.core_arithmetic_le_of_prime_lem_46 P (D.z v.castSucc) (σ' • x v)
    rw [PlacedTensorLiouville.MatrixLinearNs110.convex_measure_eq_lem_6320] at h2
    have h3 := mul_le_mul_of_nonneg_left (h_step_hyp_18230 v).2 (NNReal.coe_nonneg σ')
    have h4 : 0 ≤ hi * δ₁ := by positivity
    have h7 : ((σ' : ℝ) + hi) * δ₁ = σ' * δ₁ + hi * δ₁ := by ring
    linarith [hDz v]
  have h_step_hyp_438 : dist (z OnePoint.infty) ((w.core P).convexMeasureDef_4 (zc OnePoint.infty)) ≤ η + ((σ' : ℝ) + hi) * δ₁ := by
    rw [hzi, h_step_hyp_61064, Core.convex_measure_eq_zero_lem_566]
    have h1 := dist_triangle (w.A.primeDef_126 P (D.z (Fin.last k))) (w.A.primeDef_126 P (hi.toNNReal • IsMvpolyPolyMvpolyLePred2))
      (hi.toNNReal • (w.core P).convexMeasureDef_4 (CoreArithmeticNs3880 ⊞₂ matrixLinearDef_166))
    rw [PlacedTensorLiouville.MatrixLinearNs110.convex_measure_eq_lem_6320, CoreArithmeticNs3666.convex_measure_eq_zero_lem, h_eq_hyp_7754] at h1
    have h2 := w.core_arithmetic_le_of_prime_lem_46 P (D.z (Fin.last k)) (hi.toNNReal • IsMvpolyPolyMvpolyLePred2)
    rw [PlacedTensorLiouville.MatrixLinearNs110.convex_measure_eq_lem_6320] at h2
    have h3 := mul_le_mul_of_nonneg_left h_step_hyp_53910.2 h_lt_hyp_202
    have h4 : 0 ≤ (σ' : ℝ) * δ₁ := by positivity
    have h7 : ((σ' : ℝ) + hi) * δ₁ = σ' * δ₁ + hi * δ₁ := by ring
    linarith [h_le_hyp_12454]
  have hfin := ArtinDedekindLSeries.PolynomialRingsNs34.CombinatoricsGraphNs368.combinatorics_graph_prop_of_prime_zmod_lem w P ν s zc _ hwit z h_step_hyp_48538 h_step_hyp_438 (w.A.primeDef_126 P y) hy
  rw [PlacedTensorLiouville.MatrixLinearNs110.convex_measure_eq_lem_3584] at hfin
  have hsum : ∑ v ∈ insert OnePoint.infty (IsZmodPrimeLePred P ν), norm_integral_eq_of_measurable_lem (zc v) ≤
      (k + 1) * (MvpolyPolyStruct30 + η + ((σ' : ℝ) + hi) * δ₁) := by
    calc ∑ v ∈ insert OnePoint.infty (IsZmodPrimeLePred P ν), norm_integral_eq_of_measurable_lem (zc v)
        ≤ ∑ _v ∈ insert OnePoint.infty (IsZmodPrimeLePred P ν), (MvpolyPolyStruct30 + η + ((σ' : ℝ) + hi) * δ₁) :=
          Finset.sum_le_sum h_mem_hyp_3762
      _ = (k + 1) * (MvpolyPolyStruct30 + η + ((σ' : ℝ) + hi) * δ₁) := by
          rw [Finset.sum_const, Finset.card_insert_eq_ite, if_neg h_step_hyp_51838, hNcard, nsmul_eq_mul]
          push_cast
          ring
  have hm := mul_le_mul_of_nonneg_left hsum hδ₁
  unfold IsZmodPrimeLePred at hm
  linarith

open Classical in
theorem convex_measure_le_lem_144 (hS : IsExpGaloisExistsPred) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : AnalyticZeroFree.CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422), ConvexMeasureNs326 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl h_step_hyp_49496 σ : Type} [Fintype Pl] [Fintype h_step_hyp_49496] [Fintype σ] [DecidableEq σ] (e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      ConvexMeasureNs1776 c sc g e st m l L q₀ N Q H →
    ∀ (lo hi : ℝ), (∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) → hi ≤ 19 / 10 * lo → lo ≤ hi →
    ∀ (J : ∀ α, w.ConvexMeasureNs1206 sc (Q α) (st α)) {k : ℕ} (ν : Fin k → ℤ), Function.Injective ν → 3 ≤ k →
      (k : ℝ) ≤ sc.T ^ ((1 : ℝ) / 100) → (∀ u, (|ν u| : ℝ) ≤ H) →
    ∀ (σ' : ℝ≥0), 1 ≤ σ' → (σ' : ℝ) ≤ lo → 4 * hi ≤ k * σ' → ((σ' : ℝ) * sc.G * sc.T) ^ c ≤ sc.ω.Λ →
    ∀ (B' : towerBound → Box Q) (Z : towerBound → Box N), MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 B' Z) → ∀ s : ℤ, (|s| : ℝ) ≤ H → (∀ u, s ≠ ν u) →
    ∀ D : ConvexMeasureNs2026.Data2 w.A.M (k + 1), (∀ u : Fin k, D.g u.castSucc = convexMeasureDef_306 (ν u)) →
      D.g (Fin.last k) = ConvexMeasureNs2026.matrixDef_26 OnePoint.infty →
    ∀ η MvpolyPolyStruct30 : ℝ, 0 ≤ η → η ≤ 5 * ((σ' : ℝ) + hi) → MvpolyPolyStruct30 ≤ 10 * ((σ' : ℝ) + hi) * sc.T → (∀ u, norm_integral_eq_of_measurable_lem (D.z u) ≤ MvpolyPolyStruct30) →
      (∀ u : Fin k, dist (D.z u.castSucc) (σ' • (zmodDef_364 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) (ν u) N).Y (mvpoly_poly_eq_lem_28 B' Z)) ≤ η) →
      dist (D.z (Fin.last k)) (hi.toNNReal • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (IsZmodEqPred16 e Z) ⊞₂ hi.toNNReal • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (IsZmodEqPred16 e B')) ≤ η →
    sc.ω.ConvexMeasureNs2124 (2 * (sc.T ^ c₁)⁻¹) fun P => Function.Injective (fun v => (ν v : ZMod P)) ∧
      (∀ v, (ν v : ZMod P) ≠ (s : ZMod P)) ∧
      ∀ z : OnePoint (PrimeZmodPrimeStruct P) → (w.A.res P).M.F, (∀ v, z (primePrimeDef_10 P ν v) = w.A.primeDef_126 P (D.z v.castSucc)) →
        z OnePoint.infty = w.A.primeDef_126 P (D.z (Fin.last k)) →
        k * σ' * sumDef_196 sc.n st + hi * sumDef_564 e sc.n st - 2 * Fintype.card Pl -
            ((k + 1) * (η + ((σ' : ℝ) + hi) * (sc.T ^ c₁)⁻¹) * norm_integral_eq_of_measurable_lem ((IsZmodZmodEqPred6 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) s).Y (fun o => IsZmodZmodEqPred20 (B' o) (Z o))) +
              (sc.T ^ c₁)⁻¹ * ((k + 1) * (MvpolyPolyStruct30 + η + ((σ' : ℝ) + hi) * (sc.T ^ c₁)⁻¹))) ≤
          tensorLiouvilleDef_126 (convexMeasureDef_844 (P : ℕ) (insert OnePoint.infty (Finset.univ.image (primePrimeDef_10 P ν))) z
            ((s : PrimeZmodPrimeStruct P) : OnePoint (PrimeZmodPrimeStruct P))) (w.A.primeDef_126 P ((IsZmodZmodEqPred6 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) s).Y (fun o => IsZmodZmodEqPred20 (B' o) (Z o)))) := by
  obtain ⟨artinGaloisDef_1328, hL⟩ := ArtinDedekindLSeries.PolynomialRingsNs34.ConvexMeasureNs1506.convex_measure_le_lem_4044 hS c₁
  refine ⟨artinGaloisDef_1328 + c₁ + 8, ?_⟩
  intro c hc w sc g h_step_hyp_6722 hG Pl h_step_hyp_49496 σ _ _ _ _ e st m l L q₀ N Q _ _ H h_closed_hyp_32 lo hi hsupp hhi hlh J k ν h_inj_hyp_180 hk h_mem_hyp_2636
    h_step_hyp_12624 σ' hσ1 h_le_hyp_11510 h_le_hyp_4526 hΛ B' Z h_step_hyp_11636 s h_exp_le_hyp_142 h_sum_hyp_34 D h_eq_hyp_986 h_step_hyp_17800 η MvpolyPolyStruct30 h_lt_hyp_1032 h_le_hyp_12678 h_le_hyp_8064 h_le_hyp_776 hDz h_le_hyp_12454
  have hT := sc.artin_galois_le_lem_1846
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith
  have h_step_hyp_47444 := sc.polynomial_rings_le_lem_1844
  have h_step_hyp_16530 : (1 : ℝ) ≤ σ' := by exact_mod_cast hσ1
  have h_le_hyp_3136 : (1 : ℝ) ≤ lo := h_step_hyp_16530.trans h_le_hyp_11510
  have h_lt_hyp_202 : (0 : ℝ) ≤ hi := by linarith
  have h_le_hyp_6890 : ∀ x : ℝ, x ≤ sc.T ^ ((1 : ℝ) / 100) → x ≤ sc.T := fun x hx => by
    have := Real.rpow_le_rpow_of_exponent_le val_fld_5822 (show (1 : ℝ) / 100 ≤ 1 by norm_num)
    rw [Real.rpow_one] at this
    linarith
  have h_le_hyp_11818 : (k : ℝ) ≤ sc.T := h_le_hyp_6890 _ h_mem_hyp_2636
  have hUX : MatrixLinearNs1134 fun o => IsZmodZmodEqPred20 (B' o) (Z o) := MatrixLinearNs1134.comp h_step_hyp_11636 convex_measure_eq_lem_6780
  have h_le_hyp_4586 : sc.T ≤ (σ' : ℝ) * sc.G * sc.T := by
    have h1 : (1 : ℝ) ≤ (σ' : ℝ) * sc.G := by nlinarith
    nlinarith
  have h_le_hyp_9626 : sc.T ^ (c₁ + 2) ≤ sc.ω.Λ := by
    refine le_trans ?_ hΛ
    calc sc.T ^ (c₁ + 2) ≤ sc.T ^ c := pow_le_pow_right₀ val_fld_5822 (by omega)
      _ ≤ ((σ' : ℝ) * sc.G * sc.T) ^ c := pow_le_pow_left₀ (by linarith) h_le_hyp_4586 c
  have h_step_hyp_61488 := ArtinDedekindLSeries.PolynomialRingsNs34.CombinatoricsGraphNs464.inj_zmod_ne_of_log_lem_2 sc.ω c₁ ν h_inj_hyp_180 s h_sum_hyp_34 hT h_mem_hyp_2636 h_closed_hyp_32.convex_measure_eq_zero_lem_708 h_closed_hyp_32.log_le_fld_70
    h_step_hyp_12624 h_exp_le_hyp_142 h_le_hyp_9626
  have h_step_hyp_22994 := hL c (by omega) w sc g h_step_hyp_6722 hG e st m l L q₀ N Q H h_closed_hyp_32 J ν h_mem_hyp_2636 h_step_hyp_12624 s h_exp_le_hyp_142 B' Z h_step_hyp_11636
  refine ConvexMeasureNs10.ConvexMeasureNs2124.mono sc.ω (ConvexMeasureNs10.ConvexMeasureNs2124.core_arithmetic_eq_lem_264 sc.ω h_step_hyp_22994 h_step_hyp_61488) (two_mul _).symm.le ?_
  rintro P h_step_hyp_36616 ⟨hl, hinj, artin_galois_eq_lem_3870⟩
  refine ⟨hinj, artin_galois_eq_lem_3870, fun z hz hzi => ?_⟩
  haveI : Fact (P : ℕ).Prime := ⟨P.prop⟩
  obtain ⟨-, -, h_step_hyp_61750, h_step_hyp_18050, -, -, -, h_mem_hyp_2592⟩ := id h_step_hyp_6722.2
  have h_le_hyp_2972 : 1 ≤ g.β := (one_le_pow₀ val_fld_5822).trans h_step_hyp_61750
  have h_mem_hyp_3552 : 1 ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le h_le_hyp_2972 val_fld_5822
  have h_eq_hyp_998 := sc.computable_exists_lem_38 P h_step_hyp_36616
  have h_le_hyp_3672 : (100 : ℝ) ≤ sc.lo := by
    have h1 : sc.T ≤ g.β * sc.T := by nlinarith
    have h2 : g.β * sc.T ≤ (g.β * sc.T) ^ c := le_self_pow₀ h_mem_hyp_3552 (by omega)
    linarith
  have h_step_hyp_8564 : 7 ≤ (P : ℕ) := by
    have : (7 : ℝ) ≤ (P : ℕ) := by linarith [h_eq_hyp_998.1]
    exact_mod_cast this
  have h_mem_hyp_2608 : 0 ≤ sc.Y := by linarith [h_eq_hyp_998.2]
  have hδ₁ : (sc.T ^ c₁)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ val_fld_5822)
  have h_le_hyp_2888 : 0 ≤ (sc.T ^ c₁)⁻¹ := by positivity
  obtain ⟨hp, h_step_hyp_57490⟩ := ArtinDedekindLSeries.PolynomialRingsNs34.CoreArithmeticNs2372.matrix_linear_le_lem_1056 (c := c) (n := sc.n) (k := k) (p := ((P : ℕ) : ℝ)) (by omega) hT h_step_hyp_47444
    h_step_hyp_16530 sc.combinatorics_graph_le_lem_3096 h_le_hyp_11818 h_lt_hyp_202 h_le_hyp_4526 h_le_hyp_8064 h_le_hyp_12678 hδ₁ hΛ sc.combinatorics_graph_le_lem_1502 h_mem_hyp_2608 (h_mem_hyp_2592.trans (mul_le_mul_of_nonneg_left h_eq_hyp_998.1 (by norm_num)))
  have hq : ∀ α, (Fintype.card σ : ℝ) * (10 * sc.Y ^ sc.n / Q α) ≤ sc.τ / 4 := by
    intro α
    have hQ := h_closed_hyp_32.prop_fld_720 α
    have norm_le_lem_26 : (g.β * sc.T) ^ 2 ≤ (g.β * sc.T) ^ c := pow_le_pow_right₀ h_mem_hyp_3552 (by omega)
    have h_step_hyp_32994 : 0 ≤ sc.Y ^ sc.n := pow_nonneg h_mem_hyp_2608 _
    have h_lt_hyp_742 : (0 : ℝ) < Q α := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne _))
    have hcard : (Fintype.card σ : ℝ) ≤ sc.T := h_le_hyp_6890 _ h_closed_hyp_32.card_le
    have hτ : g.β⁻¹ ≤ sc.τ := h_step_hyp_6722.1.2
    have h_ne_zero_hyp_1696 : (0 : ℝ) < g.β := by linarith
    have h1 : 10 * sc.Y ^ sc.n / Q α ≤ 10 / (g.β * sc.T) ^ 2 := by
      rw [div_le_div_iff₀ h_lt_hyp_742 (by positivity)]
      have : sc.Y ^ sc.n * (g.β * sc.T) ^ 2 ≤ Q α :=
        le_trans (mul_le_mul_of_nonneg_left norm_le_lem_26 h_step_hyp_32994) hQ
      linarith
    have h2 : sc.T * (10 / (g.β * sc.T) ^ 2) ≤ g.β⁻¹ / 4 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num), inv_mul_eq_div, le_div_iff₀ h_ne_zero_hyp_1696]
      have h_eq_hyp_5498 : 40 ≤ g.β * sc.T := by
        have : sc.T ≤ g.β * sc.T := le_mul_of_one_le_left (by linarith) h_le_hyp_2972
        linarith
      have key : sc.T * 10 * 4 * g.β ≤ (g.β * sc.T) ^ 2 := by
        calc sc.T * 10 * 4 * g.β = 40 * (g.β * sc.T) := by ring
          _ ≤ (g.β * sc.T) * (g.β * sc.T) := mul_le_mul_of_nonneg_right h_eq_hyp_5498 (by positivity)
          _ = (g.β * sc.T) ^ 2 := by ring
      linarith [key]
    calc (Fintype.card σ : ℝ) * (10 * sc.Y ^ sc.n / Q α) ≤ sc.T * (10 / (g.β * sc.T) ^ 2) :=
          mul_le_mul hcard h1 (by positivity) (by linarith)
      _ ≤ g.β⁻¹ / 4 := h2
      _ ≤ sc.τ / 4 := by linarith
  have h_step_hyp_30444 : ∀ α, card_abs_prod_le_lem (fun ω => core_arithmetic_iff_lem_206 (fun o => IsZmodZmodEqPred20 (B' o) (Z o) α) ω ≠
      ∑ β, (1 : Matrix σ σ ℤ) α β * core_arithmetic_iff_lem_206 (fun o => IsZmodZmodEqPred20 (B' o) (Z o) β) ω) ≤ sc.τ / 4 := by
    intro α
    have h0 : card_abs_prod_le_lem (fun ω => core_arithmetic_iff_lem_206 (fun o => IsZmodZmodEqPred20 (B' o) (Z o) α) ω ≠
        ∑ β, (1 : Matrix σ σ ℤ) α β * core_arithmetic_iff_lem_206 (fun o => IsZmodZmodEqPred20 (B' o) (Z o) β) ω) = 0 := by
      first
        | exact PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs72.abs_eq_zero_lem_78 (fun ω h => h (by simp [Matrix.one_apply]))
        | simp [Matrix.one_apply, pr]
    rw [h0]
    exact div_nonneg sc.core_arithmetic_lt_lem_244.le (by norm_num)
  obtain ⟨E, h_step_hyp_57612, val_fld_2826, -⟩ := ArtinDedekindLSeries.PolynomialRingsNs50.ConvexMeasureNs1578.zmod_eq_of_matrix_prime_lem_4 (1 : Matrix σ σ ℤ) h_step_hyp_36616
    (X := fun α o => IsZmodZmodEqPred20 (B' o) (Z o) α) (X' := fun α o => IsZmodZmodEqPred20 (B' o) (Z o) α) hUX h_step_hyp_30444 hq
  have h_step_hyp_41114 : CombinatoricsGraphNs150 sc.τ E (fun α => core_arithmetic_iff_lem_206 fun o => IsZmodZmodEqPred20 (B' o) (Z o) α) :=
    ⟨h_step_hyp_57612, fun α => (val_fld_2826 α).trans (by linarith [sc.core_arithmetic_lt_lem_244])⟩
  obtain ⟨hxl, h_step_hyp_26322, artin_galois_eq_lem_3756⟩ := hl h_step_hyp_8564 E h_step_hyp_41114
  have h_integrable_hyp_80 : dist (D.z (Fin.last k)) (hi.toNNReal • (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (IsZmodEqPred16 e Z) ⊞₂
      IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (IsZmodEqPred16 e B'))) ≤ η := by
    rw [CoreArithmeticNs3666.convex_measure_eq_lem_5054]
    exact h_le_hyp_12454
  exact convex_measure_prop_of_prime_lem_6 w sc e st (fun α => (J α).convex_measure_eq_lem_2594) h_closed_hyp_32.le_one h_closed_hyp_32.CombinatoricsGraphNs350 lo hi hsupp
    (fun α j μ h => ((J α).supp j μ h).1) hhi hlh σ' hσ1 h_le_hyp_11510 P h_step_hyp_8564 E h_step_hyp_57612 hk ν hinj s artin_galois_eq_lem_3870
    (fun u => (zmodDef_364 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) (ν u) N).Y (mvpoly_poly_eq_lem_28 B' Z))
    (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (IsZmodEqPred16 e Z) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (IsZmodEqPred16 e B'))
    ((IsZmodZmodEqPred6 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) s).Y (fun o => IsZmodZmodEqPred20 (B' o) (Z o))) h_le_hyp_2888 hxl h_step_hyp_26322 artin_galois_eq_lem_3756 D h_le_hyp_776 hDz
    h_integrable_hyp_80 hp h_step_hyp_57490 z hz hzi

end ArtinDedekindLSeries.PolynomialRingsNs34.ConvexMeasureNs156
