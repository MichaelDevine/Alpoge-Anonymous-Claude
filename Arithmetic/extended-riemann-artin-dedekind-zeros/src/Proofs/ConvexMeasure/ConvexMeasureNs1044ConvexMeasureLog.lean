module
public import Proofs.ConvexMeasure.ConvexMeasureNs1044AuxIntegrableEqMeasurable
public import Proofs.CombinatoricsGraph.ConvexMeasureNs1044CombinatoricsGraphPrime
public import Proofs.ConvexMeasure.CoreArithmeticNs2430ZmodZmod206
public import Proofs.ConvexMeasure.ConeConvexMeasureEqPart8
public import Proofs.CombinatoricsGraph.AnalyticZeroFreeMatrixLinearEq
public import Proofs.ConvexMeasure.MatrixLinearNs370OrderConvexMeasureLePart2
public import Proofs.ConvexMeasure.Chain2ConeIdealNormIdealPart3

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.ConvexMeasureNs1044

open AnalyticZeroFree AnalyticZeroFree.Cone PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs2026 ArtinDedekindLSeries.PolynomialRingsNs34 ArtinDedekindLSeries.CoreArithmeticNs2200 AnalyticZeroFree.CombinatoricsGraphNs730

variable {Pl h_step_hyp_49496 σ : Type} [Fintype Pl] [Fintype h_step_hyp_49496] [Fintype σ] [DecidableEq σ]

open Classical in
theorem convex_measure_prop_of_log_norm_lem_4 (w : AnalyticZeroFree.CombinatoricsGraphNs232) (e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ) (st : σ → ℕ → ℝ → ℝ≥0) (n : ℕ)
    (hst : ∀ α, ConvexMeasureNs1910 n (st α)) (h_step_hyp_52800 : IsConvexMeasureLePred78 e st) (hle : ∀ α j μ, st α j μ ≤ 1)
    {lo hi Lp : ℝ} (hsupp : ∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) (hlo : 1 ≤ lo) (hlh : lo ≤ hi)
    (hhi : hi ≤ 19 / 10 * lo) (hs1 : ∀ α j μ, st α j μ ≠ 0 → 1 < μ ∧ μ < Lp)
    (P : Nat.Primes) [Fact (P : ℕ).Prime] (h_step_hyp_8564 : 7 ≤ (P : ℕ)) (hLp : Lp ≤ P)
    (E : σ → towerBound → ZMod ((P : ℕ) ^ n)) (hE : MatrixLinearNs1134 fun o α => E α o)
    {k : ℕ} (ν : Fin k → ℤ) (hinj : Function.Injective fun v => ((ν v : ℤ) : ZMod (P : ℕ)))
    (σ' : ℝ≥0) (h_le_hyp_11510 : (σ' : ℝ) ≤ lo)
    (matrixLinearDef_1328 : Fin k → (w.A.res P).M.F) {t δ₁ MatrixLinearNs814 : ℝ} (ht : 0 ≤ t)
    (hxr : ∀ v, ∃ norm_sum_le_lem_4 : (w.core P).W'.M.F, ConvexMeasureNs956 norm_sum_le_lem_4 ∧
      dist (matrixLinearDef_1328 v) ((w.core P).convexMeasureDef_4 (core_arithmetic_prop_lem_1546 Finset.univ (Sum.elim
        (fun π => zmodDef_164 (w.sys P h_step_hyp_8564) n (st (e.up π)) (st (e.lo π)) (E (e.up π)) (E (e.lo π))
          ((((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))))
        (fun i => primeZmodDef_20 (w.sys P h_step_hyp_8564) n (st (e (Sum.inr i))) (E (e (Sum.inr i))))) ⊞₂ norm_sum_le_lem_4)) ≤ t)
    (hnx : ∀ v, norm_integral_eq_of_measurable_lem (matrixLinearDef_1328 v) ≤ MatrixLinearNs814) (s : ℤ) (yr : (w.A.res P).M.F)
    (hyr : dist yr ((w.core P).convexMeasureDef_4 (core_arithmetic_prop_lem_1546 Finset.univ (Sum.elim
        (fun π => zmodDef_164 (w.sys P h_step_hyp_8564) n (st (e.up π)) (st (e.lo π)) (E (e.up π)) (E (e.lo π))
          (((s : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))))
        (fun i => primeZmodDef_20 (w.sys P h_step_hyp_8564) n (st (e (Sum.inr i))) (E (e (Sum.inr i))))))) ≤ t)
    (card_iff_lem_18 : Fin k → (w.A.res P).M.F) (hzr : ∀ v, dist (card_iff_lem_18 v) (σ' • matrixLinearDef_1328 v) ≤ δ₁)
    (hp : 16 * (n : ℝ) ^ 2 * (k + 2) * hi ≤ (P : ℕ))
    (hsize : 8 * √(n : ℝ) * (k * (σ' * (MatrixLinearNs814 + t))) ≤ (P : ℕ)) :
    ∀ z : OnePoint (PrimeZmodPrimeStruct P) → (w.A.res P).M.F, (∀ v, z (primePrimeDef_10 P ν v) = card_iff_lem_18 v) →
      k * σ' * sumDef_196 n st - sumDef_172 e n st - 2 * Fintype.card Pl -
          (k * (δ₁ + σ' * t) * norm_integral_eq_of_measurable_lem yr + t * (k * (σ' * (MatrixLinearNs814 + t)))) ≤
        tensorLiouvilleDef_126 (convexMeasureDef_844 (P : ℕ) (Finset.univ.image (primePrimeDef_10 P ν)) z ((s : PrimeZmodPrimeStruct P) : OnePoint (PrimeZmodPrimeStruct P))) yr := by
  intro z hz
  choose norm_sum_le_lem_4 h_submodule_mem_hyp_8 hd using hxr
  set coreArithmeticDef_2398 : OnePoint (ZMod (P : ℕ)) → (w.core P).W'.M.F := fun x => core_arithmetic_prop_lem_1546 Finset.univ (Sum.elim
    (fun π => zmodDef_164 (w.sys P h_step_hyp_8564) n (st (e.up π)) (st (e.lo π)) (E (e.up π)) (E (e.lo π)) x)
    (fun i => primeZmodDef_20 (w.sys P h_step_hyp_8564) n (st (e (Sum.inr i))) (E (e (Sum.inr i))))) with hBt
  set C : Finset (OnePoint (ZMod (P : ℕ))) :=
    Finset.univ.image fun v => (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) with hC
  let zc : OnePoint (ZMod (P : ℕ)) → (w.core P).W'.M.F := fun x =>
    if h : ∃ v, (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) = x then σ' • (coreArithmeticDef_2398 x ⊞₂ norm_sum_le_lem_4 h.choose) else 0
  have deriv_card_coeff_prop_lem : ∀ v, zc (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) =
      σ' • (coreArithmeticDef_2398 (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) ⊞₂ norm_sum_le_lem_4 v) := by
    intro v
    have h : ∃ v', (((ν v' : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) =
        (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) := ⟨v, rfl⟩
    have core_arithmetic_eq_lem_15176 : h.choose = v := hinj (OnePoint.coe_injective h.choose_spec)
    simp only [zc, dif_pos h, core_arithmetic_eq_lem_15176]
  have h_step_hyp_4644 : ∀ α, MatrixLinearNs1134 (E α) := fun α =>
    hE.comp (convex_measure_prop_of_surj_lem_8 (Pi.evalAddMonoidHom (fun _ : σ => ZMod ((P : ℕ) ^ n)) α) fun x => ⟨fun _ => x, rfl⟩)
  have coeff_ne_zero_of_val_lem : ∀ π, e.up π ≠ e.lo π := by
    intro π h
    have := e.injective h
    simp at this
  have h_step_hyp_21770 : ∀ π, MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (E (e.up π)) (E (e.lo π))) := by
    intro π
    refine hE.comp (convex_measure_prop_of_surj_lem_8 ((Pi.evalAddMonoidHom (fun _ : σ => ZMod ((P : ℕ) ^ n)) (e.up π)).prod
      (Pi.evalAddMonoidHom (fun _ : σ => ZMod ((P : ℕ) ^ n)) (e.lo π))) fun x => ?_)
    refine ⟨fun α => if α = e.up π then x.1 else x.2, ?_⟩
    simp [(coeff_ne_zero_of_val_lem π).symm]
  have h_ne_zero_hyp_748 : ∀ v, zc (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) = core_arithmetic_prop_lem_1546 Finset.univ (Sum.elim
        (fun π => zmodDef_164 (w.sys P h_step_hyp_8564) n (σ' • st (e.up π)) (σ' • st (e.lo π)) (E (e.up π)) (E (e.lo π))
          ((((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))))
        (fun i => primeZmodDef_20 (w.sys P h_step_hyp_8564) n (σ' • st (e (Sum.inr i))) (E (e (Sum.inr i))))) ⊞₂ σ' • norm_sum_le_lem_4 v := by
    intro v
    rw [deriv_card_coeff_prop_lem v, CoreArithmeticNs3666.convex_measure_eq_lem_5054, hBt, PlacedTensorLiouville.MatrixLinearNs370.convex_measure_eq_lem_336]
    congr 2
    funext j
    rcases j with π | i
    · exact (AnalyticZeroFree.Cone.CoreArithmeticNs2430.convex_measure_eq_of_zmod_lem_330 (w.sys P h_step_hyp_8564) (hst _) (hst _) σ' (h_step_hyp_21770 π) _).symm
    · exact (artin_galois_mem_lem_746 (w.sys P h_step_hyp_8564) (hst _) σ' (h_step_hyp_4644 _)).symm
  have hIP : ∀ v, ConvexMeasureNs956 (σ' • norm_sum_le_lem_4 v) := by
    intro v
    obtain ⟨I, hI⟩ := h_submodule_mem_hyp_8 v
    exact ⟨I, ConvexMeasureNs1908.convex_measure_eq_lem_7566 hI σ'⟩
  have coreArithmeticDef_2740 : ∀ v, norm_integral_eq_of_measurable_lem (zc (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))) ≤ σ' * (MatrixLinearNs814 + t) := by
    intro v
    rw [deriv_card_coeff_prop_lem v, CoreArithmeticNs3666.convex_measure_eq_lem_6884]
    have h1 := Chain2.combinatorics_graph_le_lem_1850 ((w.core P).convexMeasureDef_4
      (coreArithmeticDef_2398 (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) ⊞₂ norm_sum_le_lem_4 v)) (matrixLinearDef_1328 v)
    rw [((w.core P).convex_measure_eq_lem_6734 (coreArithmeticDef_2398 (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) ⊞₂ norm_sum_le_lem_4 v)
      (coreArithmeticDef_2398 (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) ⊞₂ norm_sum_le_lem_4 v)).2, dist_comm] at h1
    have h2 : norm_integral_eq_of_measurable_lem (coreArithmeticDef_2398 (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) ⊞₂ norm_sum_le_lem_4 v) ≤ MatrixLinearNs814 + t := by
      have := hd v
      linarith [hnx v]
    exact mul_le_mul_of_nonneg_left h2 σ'.2
  have hsum : ∑ x ∈ C, norm_integral_eq_of_measurable_lem (zc x) ≤ k * (σ' * (MatrixLinearNs814 + t)) := by
    rw [hC, Finset.sum_image (fun a _ b _ h => hinj (OnePoint.coe_injective h))]
    calc ∑ v, norm_integral_eq_of_measurable_lem (zc (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))))
        ≤ ∑ _v : Fin k, (σ' : ℝ) * (MatrixLinearNs814 + t) := Finset.sum_le_sum fun v _ => coreArithmeticDef_2740 v
      _ = k * (σ' * (MatrixLinearNs814 + t)) := by simp
  have h_step_hyp_8682 : 8 * √(n : ℝ) * norm_integral_eq_of_measurable_lem (zmodDef_6 (P : ℕ) C zc (((s : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))) ≤ (P : ℕ) := by
    refine le_trans ?_ hsize
    exact mul_le_mul_of_nonneg_left ((sum_le_of_prime_zmod_lem_8 C zc _).trans hsum) (by positivity)
  have key := convex_measure_prop_of_prime_zmod_lem w e st n hst h_step_hyp_52800 hle hsupp hlo hlh hhi hs1 P h_step_hyp_8564 hLp E hE ν hinj σ' h_le_hyp_11510 zc
    (fun v => ⟨σ' • norm_sum_le_lem_4 v, hIP v, h_ne_zero_hyp_748 v⟩) s hp h_step_hyp_8682
  set δ : ℝ := max (δ₁ + σ' * t) 0 with h_step_hyp_59250
  have prop_fld_1244 : 0 ≤ δ := le_max_right _ _
  have h_diff_hyp_86 : ∀ v, dist (z (primePrimeDef_10 P ν v)) ((w.core P).convexMeasureDef_4 (zc (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))))) ≤ δ := by
    intro v
    rw [hz v, deriv_card_coeff_prop_lem v, Core.convex_measure_eq_zero_lem_566]
    refine le_trans ?_ (le_max_left _ _)
    calc dist (card_iff_lem_18 v) (σ' • (w.core P).convexMeasureDef_4 (coreArithmeticDef_2398 (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) ⊞₂ norm_sum_le_lem_4 v))
        ≤ dist (card_iff_lem_18 v) (σ' • matrixLinearDef_1328 v) + dist (σ' • matrixLinearDef_1328 v)
            (σ' • (w.core P).convexMeasureDef_4 (coreArithmeticDef_2398 (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) ⊞₂ norm_sum_le_lem_4 v)) :=
          dist_triangle _ _ _
      _ ≤ δ₁ + σ' * t := by
          rw [CoreArithmeticNs3666.convex_measure_eq_zero_lem]
          exact add_le_add (hzr v) (mul_le_mul_of_nonneg_left (hd v) σ'.2)
  have h_eq_hyp_1326 := combinatorics_graph_prop_of_prime_zmod_lem_2 w P ν s zc _ key z prop_fld_1244 h_diff_hyp_86 yr hyr
  have h_le_hyp_6022 : (k : ℝ) * δ * norm_integral_eq_of_measurable_lem yr ≤ k * (δ₁ + σ' * t) * norm_integral_eq_of_measurable_lem yr := by
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk; simp
    · have h0 : 0 ≤ δ₁ := dist_nonneg.trans (hzr ⟨0, hk⟩)
      rw [h_step_hyp_59250, max_eq_left (by positivity)]
  have ht' : t * ∑ x ∈ C, norm_integral_eq_of_measurable_lem (zc x) ≤ t * (k * (σ' * (MatrixLinearNs814 + t))) := mul_le_mul_of_nonneg_left hsum ht
  linarith

end ArtinDedekindLSeries.ConvexMeasureNs1044
