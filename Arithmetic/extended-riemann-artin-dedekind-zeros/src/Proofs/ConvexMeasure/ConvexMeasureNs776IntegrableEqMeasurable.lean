module

public import Proofs.ConvexMeasure.ConvexMeasureNs1536ArtinGalois182
public import Proofs.ConvexMeasure.ConvexMeasureNs1044AuxIntegrableEqMeasurable
public import Proofs.ConvexMeasure.AnalyticZeroFreeConvexMeasureEqPart25

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.PolynomialRingsNs34.ConvexMeasureNs776

open AnalyticZeroFree AnalyticZeroFree.Cone PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs2026 ArtinDedekindLSeries.PolynomialRingsNs34 ArtinDedekindLSeries.CoreArithmeticNs2200

theorem integrable_eq_of_measurable_lem_10 {f : ℝ → ℝ≥0} (hf : Measurable f) (h1 : ∀ μ, f μ ≤ 1) {Lp : ℝ}
    (hs : ∀ μ, f μ ≠ 0 → 1 < μ ∧ μ < Lp) :
    IntegrableOn (fun μ => (f μ : ℝ)) (Set.Ioi (0 : ℝ)) := by
  have hI : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Set.Ioo 1 Lp) := integrableOn_const (by simp)
  have hg : Integrable ((Set.Ioo 1 Lp).indicator fun _ : ℝ => (1 : ℝ)) :=
    (integrable_indicator_iff measurableSet_Ioo).2 hI
  refine (hg.mono' (by fun_prop) (Filter.Eventually.of_forall fun μ => ?_)).integrableOn
  by_cases h0 : f μ = 0
  · simp [h0, Set.indicator_nonneg]
  · have hμ := hs μ h0
    rw [Set.indicator_of_mem (Set.mem_Ioo.2 hμ)]
    simpa [abs_of_nonneg (NNReal.coe_nonneg _)] using h1 μ

theorem convex_measure_eq_of_measurable_prime_lem (hW : IsConvexMeasureIffPred8) {p : ℕ} [Fact p.Prime] {n : ℕ} {Lp : ℝ} (hLp : Lp ≤ p)
    {a c : ℕ → ℝ → ℝ≥0} (ham : ∀ m, Measurable (a m)) (abs_eq_lem_1044 : ∀ m, Measurable (c m))
    (polynomial_rings_lt_lem_106 : ∀ m μ, a m μ ≤ 1) (hc1 : ∀ m μ, c m μ ≤ 1)
    (ha : ∀ m μ, a m μ ≠ 0 → 1 < μ ∧ μ < Lp) (hc : ∀ m μ, c m μ ≠ 0 → 1 < μ ∧ μ < Lp) :
    sumIntegralZmodDef_2 p n a c = sumIntegralDef_12 n a - sumIntegralDef_12 n c := by
  unfold sumIntegralZmodDef_2 sumIntegralDef_12
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [hW.1 p, ← integral_indicator measurableSet_Ioo]
  rw [AnalyticZeroFree.integral_eq_of_prime_lem (fun μ hμ => ?_)]
  · rw [← integral_sub (integrable_eq_of_measurable_lem_10 (ham m) (polynomial_rings_lt_lem_106 m) (ha m))
      (integrable_eq_of_measurable_lem_10 (abs_eq_lem_1044 m) (hc1 m) (hc m))]
    refine setIntegral_congr_fun measurableSet_Ioi fun μ hμ => ?_
    have hμ0 : μ ≠ 0 := ne_of_gt hμ
    by_cases core_arithmetic_prop_lem_2620 : μ ∈ Set.Ioo (1 : ℝ) p
    · rw [Set.indicator_of_mem core_arithmetic_prop_lem_2620]
      field_simp
    · rw [Set.indicator_of_notMem core_arithmetic_prop_lem_2620, zero_div]
      have h1 : a m μ = 0 := by
        by_contra h
        obtain ⟨h2, h3⟩ := ha m μ h
        exact core_arithmetic_prop_lem_2620 ⟨h2, lt_of_lt_of_le h3 hLp⟩
      have h2 : c m μ = 0 := by
        by_contra h
        obtain ⟨h4, h5⟩ := hc m μ h
        exact core_arithmetic_prop_lem_2620 ⟨h4, lt_of_lt_of_le h5 hLp⟩
      simp [h1, h2]
  · by_contra hout
    exact hμ (Set.indicator_of_notMem (show μ ∉ Set.Ioo (1 : ℝ) p from hout) _)

variable {Pl h_step_hyp_49496 σ : Type} [Fintype Pl] [Fintype h_step_hyp_49496] [Fintype σ] [DecidableEq σ]

open Classical in
theorem convex_measure_prop_of_prime_zmod_lem_62 (w : AnalyticZeroFree.CombinatoricsGraphNs232) (e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ) (st : σ → ℕ → ℝ → ℝ≥0) (n : ℕ)
    (hst : ∀ α, ConvexMeasureNs1910 n (st α)) (h_step_hyp_52800 : IsConvexMeasureLePred78 e st) (hle : ∀ α j μ, st α j μ ≤ 1)
    {lo hi Lp : ℝ} (hsupp : ∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) (hlo : 1 ≤ lo) (hlh : lo ≤ hi)
    (hhi : hi ≤ 19 / 10 * lo) (hs1 : ∀ α j μ, st α j μ ≠ 0 → 1 < μ ∧ μ < Lp)
    (P : Nat.Primes) [Fact (P : ℕ).Prime] (h_step_hyp_8564 : 7 ≤ (P : ℕ)) (hLp : Lp ≤ P)
    (E : σ → towerBound → ZMod ((P : ℕ) ^ n)) (hE : MatrixLinearNs1134 fun o α => E α o)
    {k : ℕ} (hk : 3 ≤ k) (ν : Fin k → ℤ) (hinj : Function.Injective fun v => ((ν v : ℤ) : ZMod (P : ℕ)))
    (σ' : ℝ≥0) (h_le_hyp_11510 : (σ' : ℝ) ≤ lo)
    (zc : OnePoint (ZMod (P : ℕ)) → (w.core P).W'.M.F)
    (hz : ∀ v, ∃ norm_sum_le_lem_4 : (w.core P).W'.M.F, ConvexMeasureNs956 norm_sum_le_lem_4 ∧
      zc ((((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))) = core_arithmetic_prop_lem_1546 Finset.univ (Sum.elim
        (fun π => zmodDef_164 (w.sys P h_step_hyp_8564) n (σ' • st (e.up π)) (σ' • st (e.lo π)) (E (e.up π)) (E (e.lo π))
          ((((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))))
        (fun i => primeZmodDef_20 (w.sys P h_step_hyp_8564) n (σ' • st (e (Sum.inr i))) (E (e (Sum.inr i))))) ⊞₂ norm_sum_le_lem_4)
    (v₀ : ℤ) (hv₀ : ∀ u, ((v₀ : ℤ) : ZMod (P : ℕ)) ≠ ((ν u : ℤ) : ZMod (P : ℕ)))
    (hz₀ : ∃ e₀ : (w.core P).W'.M.F, ConvexMeasureNs956 e₀ ∧
      zc (((v₀ : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) = core_arithmetic_prop_lem_1546 Finset.univ
        (fun π => zmodDef_164 (w.sys P h_step_hyp_8564) n (IsPrimeZmodLtPred4 n fun _ => lo.toNNReal) 0 (E (e.up π)) (E (e.lo π))
          (((v₀ : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))) ⊞₂ e₀)
    (s : ℤ) (artin_galois_eq_lem_4258 : ((s : ℤ) : ZMod (P : ℕ)) ≠ ((v₀ : ℤ) : ZMod (P : ℕ)))
    (h_sum_hyp_34 : ∀ u, ((s : ℤ) : ZMod (P : ℕ)) ≠ ((ν u : ℤ) : ZMod (P : ℕ)))
    (hp : 16 * (n : ℝ) ^ 2 * (k + 2) * hi ≤ (P : ℕ))
    (h_step_hyp_8682 : 8 * √(n : ℝ) * norm_integral_eq_of_measurable_lem (zmodDef_6 (P : ℕ) (insert (((v₀ : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))
        (Finset.univ.image fun v => (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))))) zc
        (((s : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))) ≤ (P : ℕ)) :
    k * σ' * sumDef_196 n st - sumDef_172 e n st + lo * sumDef_504 e n st - 2 * Fintype.card Pl ≤
      tensorLiouvilleDef_126 (zmodDef_6 (P : ℕ) (insert (((v₀ : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))
               (Finset.univ.image fun v => (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))))) zc
               (((s : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))))
        (core_arithmetic_prop_lem_1546 Finset.univ (Sum.elim
          (fun π => zmodDef_164 (w.sys P h_step_hyp_8564) n (st (e.up π)) (st (e.lo π)) (E (e.up π)) (E (e.lo π))
            (((s : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))))
          (fun i => primeZmodDef_20 (w.sys P h_step_hyp_8564) n (st (e (Sum.inr i))) (E (e (Sum.inr i)))))) := by
  set N : Finset (OnePoint (ZMod (P : ℕ))) :=
    Finset.univ.image fun v => (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) with hN
  have hcard : N.card = k := by
    rw [hN, Finset.card_image_of_injective _ (fun a b h => hinj (OnePoint.coe_injective h))]
    simp
  have h_le_hyp_15048 : 0 ≤ lo := by linarith
  have h_lt_hyp_202 : 0 ≤ hi := by linarith
  have h_eq_hyp_3760 : ((lo.toNNReal : ℝ≥0) : ℝ) = lo := Real.coe_toNNReal _ h_le_hyp_15048
  have h_eq_hyp_7754 : ((hi.toNNReal : ℝ≥0) : ℝ) = hi := Real.coe_toNNReal _ h_lt_hyp_202
  have h_step_hyp_51838 : OnePoint.infty ∉ N := by
    rw [hN, Finset.mem_image]
    rintro ⟨u, -, hu⟩
    exact OnePoint.coe_ne_infty _ hu
  have h_zmod_eq_hyp_52 : (((v₀ : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) ∉ N := by
    rw [hN, Finset.mem_image]
    rintro ⟨u, -, hu⟩
    exact hv₀ u (OnePoint.coe_injective hu).symm
  have hsN : (((s : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) ∉
      insert (((v₀ : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) N := by
    rw [Finset.mem_insert, hN, Finset.mem_image]
    rintro (h | ⟨u, -, hu⟩)
    · exact artin_galois_eq_lem_4258 (OnePoint.coe_injective h)
    · exact h_sum_hyp_34 u (OnePoint.coe_injective hu).symm
  let f : (σ → ZMod ((P : ℕ) ^ n)) →
      (Pl → ZMod ((P : ℕ) ^ n)) × (Pl → ZMod ((P : ℕ) ^ n)) × (h_step_hyp_49496 → ZMod ((P : ℕ) ^ n)) :=
    fun x => (fun π => x (e.up π), fun π => x (e.lo π), fun i => x (e (Sum.inr i)))
  have hfb : Function.Bijective f := by
    constructor
    · intro x y hxy
      simp only [f, Prod.mk.injEq] at hxy
      obtain ⟨h1, h2, h3⟩ := hxy
      funext α
      obtain ⟨t, rfl⟩ := e.surjective α
      rcases t with ⟨π, i⟩ | j
      · fin_cases i
        · exact congrFun h1 π
        · exact congrFun h2 π
      · exact congrFun h3 j
    · rintro ⟨A, B, C⟩
      refine ⟨fun α => match e.symm α with
        | Sum.inl (π, i) => if i = 0 then A π else B π
        | Sum.inr j => C j, ?_⟩
      simp [f, CombinatoricsGraphPairNs.up, CombinatoricsGraphPairNs.lo]
  have val_fld_2138 : MatrixLinearNs1134 fun o => ((fun π => E (e.up π) o), (fun π => E (e.lo π) o), (fun i => E (e (Sum.inr i)) o)) :=
    hE.comp (convex_measure_eq_lem_4216 (Equiv.ofBijective f hfb))
  have key := ConvexMeasureNs1536.convex_measure_prop_lem_1368 (w.sys P h_step_hyp_8564) w.matrix_linear_mem_lem_64 (n := n) (a := fun π => st (e.up π))
    (c := fun π => st (e.lo π)) (d := fun i => st (e (Sum.inr i))) (fun π => hst _) (fun π => hst _)
    (fun i => hst _) (fun π m μ _ => ⟨(h_step_hyp_52800 π m μ).1, (h_step_hyp_52800 π m μ).2.1⟩) (fun π m μ => (h_step_hyp_52800 π m μ).2.2.1)
    (fun i m μ => hle _ m μ)
    (lo := lo.toNNReal) (hi := hi.toNNReal) (by rw [← NNReal.coe_le_coe, h_eq_hyp_3760]; simpa using hlo)
    (Real.toNNReal_le_toNNReal hlh) (by rw [h_eq_hyp_3760, h_eq_hyp_7754]; exact hhi)
    (fun π m μ h => by rw [h_eq_hyp_3760, h_eq_hyp_7754]; exact hsupp _ m μ h)
    (fun i m μ h => by rw [h_eq_hyp_3760, h_eq_hyp_7754]; exact hsupp _ m μ h)
    (fun π => E (e.up π)) (fun π => E (e.lo π)) (fun i => E (e (Sum.inr i))) val_fld_2138 N h_step_hyp_51838 (by rw [hcard]; exact hk)
    (σ := σ') (by rw [← NNReal.coe_le_coe, h_eq_hyp_3760]; exact h_le_hyp_11510) (by rw [hcard, h_eq_hyp_7754]; exact_mod_cast hp) zc
    (fun v core_arithmetic_eq_lem_15176 => by
      rw [hN, Finset.mem_image] at core_arithmetic_eq_lem_15176
      obtain ⟨u, -, rfl⟩ := core_arithmetic_eq_lem_15176
      exact hz u) _ h_zmod_eq_hyp_52 hz₀ _ hsN h_step_hyp_8682
  have hg : ∀ α, matrixMatrixDef_4 (P : ℕ) n (st α) (st α) = sumIntegralDef n (st α) (st α) :=
    fun α => artin_galois_eq_of_prime_lem_82 w.matrix_linear_mem_lem_64 hLp (hs1 α) (hs1 α)
  have h_step_hyp_9926 : ∑ π, primePrimeDef_20 (P : ℕ) n (st (e.up π)) (st (e.lo π)) +
      ∑ i, matrixMatrixDef_4 (P : ℕ) n (st (e (Sum.inr i))) (st (e (Sum.inr i))) = sumDef_196 n st := by
    unfold sumDef_196 primePrimeDef_20
    simp only [hg]
    rw [← e.sum_comp, Fintype.sum_sum_type, Fintype.sum_prod_type]
    simp [Fin.sum_univ_two, CombinatoricsGraphPairNs.up, CombinatoricsGraphPairNs.lo]
  have matrix_linear_eq_lem_5466 : ∑ π, sumIntegralZmodDef_2 (P : ℕ) n (st (e.up π)) (st (e.lo π)) = sumDef_172 e n st := by
    unfold sumDef_172
    refine Finset.sum_congr rfl fun π _ => ?_
    exact convex_measure_eq_of_measurable_prime_lem w.matrix_linear_mem_lem_64 hLp (hst _).1 (hst _).1 (hle _) (hle _) (hs1 _) (hs1 _)
  have hms : ∑ π, AnalyticZeroFree.Cone.mass_2 (P : ℕ) n (st (e.up π)) = sumDef_504 e n st := by
    unfold sumDef_504
    refine Finset.sum_congr rfl fun π _ => ?_
    exact convex_measure_eq_of_measurable_prime_lem_4 w.matrix_linear_mem_lem_64 P (hst _).1 (hs1 _) hLp
  rw [hcard, h_step_hyp_9926, matrix_linear_eq_lem_5466, hms, h_eq_hyp_3760] at key
  exact key

end ArtinDedekindLSeries.PolynomialRingsNs34.ConvexMeasureNs776
