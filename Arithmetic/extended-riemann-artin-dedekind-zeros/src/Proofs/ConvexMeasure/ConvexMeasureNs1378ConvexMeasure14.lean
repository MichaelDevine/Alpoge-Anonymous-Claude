module

public import Proofs.ConvexMeasure.ConvexMeasureNs776IntegrableEqMeasurable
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

namespace ArtinDedekindLSeries.PolynomialRingsNs34.ConvexMeasureNs1378

open AnalyticZeroFree AnalyticZeroFree.Cone PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs2026 ArtinDedekindLSeries.PolynomialRingsNs34 ArtinDedekindLSeries.CoreArithmeticNs2200 AnalyticZeroFree.CombinatoricsGraphNs730

variable {Pl h_step_hyp_49496 σ : Type} [Fintype Pl] [Fintype h_step_hyp_49496] [Fintype σ] [DecidableEq σ]

def convexMeasureDef_14 {k : ℕ} (ν : Fin k → ℤ) (v₀ : ℤ) : Fin (k + 1) → ℤ := Fin.snoc (α := fun _ => ℤ) ν v₀

@[simp] theorem convex_measure_eq_lem_4172 {k : ℕ} (ν : Fin k → ℤ) (v₀ : ℤ) (u : Fin k) : convexMeasureDef_14 ν v₀ u.castSucc = ν u := by
  simp [convexMeasureDef_14]

@[simp] theorem prime_zmod_le_lem_2 {k : ℕ} (ν : Fin k → ℤ) (v₀ : ℤ) : convexMeasureDef_14 ν v₀ (Fin.last k) = v₀ := by
  simp [convexMeasureDef_14]

open Classical in
theorem convex_measure_prop_of_prime_zmod_lem_60 (w : AnalyticZeroFree.CombinatoricsGraphNs232) (P : Nat.Primes) [Fact (P : ℕ).Prime] {k : ℕ} (ν : Fin k → ℤ) (s : ℤ)
    (zc : OnePoint (ZMod (P : ℕ)) → (w.core P).W'.M.F) (absDef_186 : (w.core P).W'.M.F) {b : ℝ}
    (hwit : b ≤ tensorLiouvilleDef_126 (zmodDef_6 (P : ℕ)
        (Finset.univ.image fun v => (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))) zc
        (((s : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))) absDef_186)
    (z : OnePoint (PrimeZmodPrimeStruct P) → (w.A.res P).M.F) (d : Fin k → ℝ) {δ' : ℝ}
    (hz : ∀ v, dist (z (primePrimeDef_10 P ν v)) ((w.core P).convexMeasureDef_4 (zc (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))))) ≤ d v)
    (y : (w.A.res P).M.F) (hy : dist y ((w.core P).convexMeasureDef_4 absDef_186) ≤ δ') :
    b - ((∑ v, d v) * norm_integral_eq_of_measurable_lem y + δ' * ∑ v ∈ (Finset.univ.image fun v =>
        (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))), norm_integral_eq_of_measurable_lem (zc v)) ≤
      tensorLiouvilleDef_126 (convexMeasureDef_844 (P : ℕ) (Finset.univ.image (primePrimeDef_10 P ν)) z ((s : PrimeZmodPrimeStruct P) : OnePoint (PrimeZmodPrimeStruct P))) y := by
  set C : Finset (OnePoint (ZMod (P : ℕ))) :=
    Finset.univ.image fun v => (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) with h_step_hyp_33144
  set CoreArithmeticNs3984 : Finset (OnePoint (PrimeZmodPrimeStruct P)) := Finset.univ.image (primePrimeDef_10 P ν) with h_le_hyp_9864
  set r := PlacedTensorLiouville.MatrixLinearNs370.linear_recurrence_le_lem (P : ℕ) (K := PrimeZmodPrimeStruct P) with hr
  have hinj : Function.Injective r := r.injective
  have hinv : ∀ x, Function.invFun r (r x) = x := fun x => Function.leftInverse_invFun hinj x
  have h_lt_hyp_2136 : ∀ v, r (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) = primePrimeDef_10 P ν v := fun v => by
    rw [hr, combinatorics_graph_prop_of_prime_lem]; rfl
  have hC : C.map r = CoreArithmeticNs3984 := by
    rw [h_step_hyp_33144, h_le_hyp_9864, Finset.map_eq_image, Finset.image_image]
    congr 1
  set z' : OnePoint (PrimeZmodPrimeStruct P) → (w.A.res P).M.F := fun t => (w.core P).convexMeasureDef_4 (zc (Function.invFun r t)) with hz'
  have hs : r (((s : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) = ((s : PrimeZmodPrimeStruct P) : OnePoint (PrimeZmodPrimeStruct P)) := by
    rw [hr, combinatorics_graph_prop_of_prime_lem]
  have e1 : tensorLiouvilleDef_126 (zmodDef_6 (P : ℕ) C zc (((s : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))) absDef_186 =
      tensorLiouvilleDef_126 (convexMeasureDef_844 (P : ℕ) CoreArithmeticNs3984 z' ((s : PrimeZmodPrimeStruct P) : OnePoint (PrimeZmodPrimeStruct P))) ((w.core P).convexMeasureDef_4 absDef_186) := by
    rw [ArtinDedekindLSeries.PolynomialRingsNs34.MatrixLinearNs.matrix_linear_eq_of_prime_zmod_lem_2 w P C zc _ absDef_186, hC, hs]
  have val_fld_4130 : 0 ≤ δ' := dist_nonneg.trans hy
  have coreArithmeticDef_2740 : ∀ v, dist (z (primePrimeDef_10 P ν v)) (z' (primePrimeDef_10 P ν v)) ≤ d v := by
    intro v
    have : z' (primePrimeDef_10 P ν v) = (w.core P).convexMeasureDef_4 (zc (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))) := by
      rw [← h_lt_hyp_2136 v]
      exact congrArg (fun x => (w.core P).convexMeasureDef_4 (zc x)) (hinv _)
    rw [this]; exact hz v
  have hlip : dist (convexMeasureDef_844 (P : ℕ) CoreArithmeticNs3984 z ((s : PrimeZmodPrimeStruct P) : OnePoint (PrimeZmodPrimeStruct P)))
      (convexMeasureDef_844 (P : ℕ) CoreArithmeticNs3984 z' ((s : PrimeZmodPrimeStruct P) : OnePoint (PrimeZmodPrimeStruct P))) ≤ ∑ v, d v := by
    refine (sum_eq_zero_lem_60 _ _ _ _ _).trans ?_
    rw [h_le_hyp_9864]
    refine (Finset.sum_image_le_of_nonneg fun t _ => dist_nonneg).trans ?_
    exact Finset.sum_le_sum fun v _ => coreArithmeticDef_2740 v
  have hn' : norm_integral_eq_of_measurable_lem (convexMeasureDef_844 (P : ℕ) CoreArithmeticNs3984 z' ((s : PrimeZmodPrimeStruct P) : OnePoint (PrimeZmodPrimeStruct P))) ≤ ∑ v ∈ C, norm_integral_eq_of_measurable_lem (zc v) := by
    refine (sum_le_lem_898 _ _ _ _).trans (le_of_eq ?_)
    rw [← hC, Finset.sum_map]
    refine Finset.sum_congr rfl fun v _ => ?_
    show norm_integral_eq_of_measurable_lem ((w.core P).convexMeasureDef_4 (zc (Function.invFun r (r v)))) = norm_integral_eq_of_measurable_lem (zc v)
    rw [hinv]
    exact (Core.convex_measure_eq_lem_6734 (w.core P) (zc v) (zc v)).2
  have m1 := abs_le_lem_896 y (convexMeasureDef_844 (P : ℕ) CoreArithmeticNs3984 z ((s : PrimeZmodPrimeStruct P) : OnePoint (PrimeZmodPrimeStruct P)))
    (convexMeasureDef_844 (P : ℕ) CoreArithmeticNs3984 z' ((s : PrimeZmodPrimeStruct P) : OnePoint (PrimeZmodPrimeStruct P)))
  have log_sum_prod_exists_lem := abs_le_lem_896 (convexMeasureDef_844 (P : ℕ) CoreArithmeticNs3984 z' ((s : PrimeZmodPrimeStruct P) : OnePoint (PrimeZmodPrimeStruct P))) y ((w.core P).convexMeasureDef_4 absDef_186)
  rw [convex_measure_eq_lem_500 y, convex_measure_eq_lem_500 y] at m1
  have a1 := neg_abs_le (tensorLiouvilleDef_126 (convexMeasureDef_844 (P : ℕ) CoreArithmeticNs3984 z ((s : PrimeZmodPrimeStruct P) : OnePoint (PrimeZmodPrimeStruct P))) y -
    tensorLiouvilleDef_126 (convexMeasureDef_844 (P : ℕ) CoreArithmeticNs3984 z' ((s : PrimeZmodPrimeStruct P) : OnePoint (PrimeZmodPrimeStruct P))) y)
  have a2 := neg_abs_le (tensorLiouvilleDef_126 (convexMeasureDef_844 (P : ℕ) CoreArithmeticNs3984 z' ((s : PrimeZmodPrimeStruct P) : OnePoint (PrimeZmodPrimeStruct P))) y -
    tensorLiouvilleDef_126 (convexMeasureDef_844 (P : ℕ) CoreArithmeticNs3984 z' ((s : PrimeZmodPrimeStruct P) : OnePoint (PrimeZmodPrimeStruct P))) ((w.core P).convexMeasureDef_4 absDef_186))
  have hny := convex_measure_eq_zero_lem_728 y
  have mvpoly_poly_eq_lem_1986 : norm_integral_eq_of_measurable_lem y * dist (convexMeasureDef_844 (P : ℕ) CoreArithmeticNs3984 z ((s : PrimeZmodPrimeStruct P) : OnePoint (PrimeZmodPrimeStruct P)))
      (convexMeasureDef_844 (P : ℕ) CoreArithmeticNs3984 z' ((s : PrimeZmodPrimeStruct P) : OnePoint (PrimeZmodPrimeStruct P))) ≤ norm_integral_eq_of_measurable_lem y * (∑ v, d v) :=
    mul_le_mul_of_nonneg_left hlip hny
  have polynomial_rings_eq_lem_4406 : norm_integral_eq_of_measurable_lem (convexMeasureDef_844 (P : ℕ) CoreArithmeticNs3984 z' ((s : PrimeZmodPrimeStruct P) : OnePoint (PrimeZmodPrimeStruct P))) * dist y ((w.core P).convexMeasureDef_4 absDef_186) ≤
      (∑ v ∈ C, norm_integral_eq_of_measurable_lem (zc v)) * δ' :=
    mul_le_mul hn' hy dist_nonneg ((convex_measure_eq_zero_lem_728 _).trans hn')
  rw [e1] at hwit
  nlinarith

open Classical in
theorem matrix_linear_prop_lem_148 (w : AnalyticZeroFree.CombinatoricsGraphNs232) (e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ) (st : σ → ℕ → ℝ → ℝ≥0) (n : ℕ)
    (hst : ∀ α, ConvexMeasureNs1910 n (st α)) (h_step_hyp_52800 : IsConvexMeasureLePred78 e st) (hle : ∀ α j μ, st α j μ ≤ 1)
    {lo hi Lp : ℝ} (hsupp : ∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) (hlo : 1 ≤ lo) (hlh : lo ≤ hi)
    (hhi : hi ≤ 19 / 10 * lo) (hs1 : ∀ α j μ, st α j μ ≠ 0 → 1 < μ ∧ μ < Lp)
    (P : Nat.Primes) [Fact (P : ℕ).Prime] (h_step_hyp_8564 : 7 ≤ (P : ℕ)) (hLp : Lp ≤ P)
    (E : σ → towerBound → ZMod ((P : ℕ) ^ n)) (hE : MatrixLinearNs1134 fun o α => E α o)
    {k : ℕ} (hk : 3 ≤ k) (ν : Fin k → ℤ) (v₀ : ℤ)
    (hinj : Function.Injective fun u : Fin (k + 1) => ((convexMeasureDef_14 ν v₀ u : ℤ) : ZMod (P : ℕ)))
    (s : ℤ) (hs : ∀ u : Fin (k + 1), ((s : ℤ) : ZMod (P : ℕ)) ≠ ((convexMeasureDef_14 ν v₀ u : ℤ) : ZMod (P : ℕ)))
    (σ' : ℝ≥0) (hσ1 : 1 ≤ σ') (h_le_hyp_11510 : (σ' : ℝ) ≤ lo)
    (x : Fin k → (w.A.res P).M.F) (x₀ y : (w.A.res P).M.F) {δ₁ δ₂ δ₃ δ : ℝ}
    (hx : ∀ u, ∃ norm_sum_le_lem_4 : (w.core P).W'.M.F, ConvexMeasureNs956 norm_sum_le_lem_4 ∧
      dist (x u) ((w.core P).convexMeasureDef_4 (core_arithmetic_prop_lem_1546 Finset.univ (Sum.elim
        (fun π => zmodDef_164 (w.sys P h_step_hyp_8564) n (st (e.up π)) (st (e.lo π)) (E (e.up π)) (E (e.lo π))
          ((((ν u : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))))
        (fun i => primeZmodDef_20 (w.sys P h_step_hyp_8564) n (st (e (Sum.inr i))) (E (e (Sum.inr i))))) ⊞₂ norm_sum_le_lem_4)) ≤ δ₁)
    (hx₀ : ∃ ev : (w.core P).W'.M.F, ConvexMeasureNs956 ev ∧
      dist x₀ ((w.core P).convexMeasureDef_4 (core_arithmetic_prop_lem_1546 Finset.univ
        (fun π => zmodDef_164 (w.sys P h_step_hyp_8564) n (IsPrimeZmodLtPred4 n fun _ => 1) 0 (E (e.up π)) (E (e.lo π))
          ((((v₀ : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))))) ⊞₂ ev)) ≤ δ₂)
    (hy : dist y ((w.core P).convexMeasureDef_4 (core_arithmetic_prop_lem_1546 Finset.univ (Sum.elim
        (fun π => zmodDef_164 (w.sys P h_step_hyp_8564) n (st (e.up π)) (st (e.lo π)) (E (e.up π)) (E (e.lo π))
          (((s : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))))
        (fun i => primeZmodDef_20 (w.sys P h_step_hyp_8564) n (st (e (Sum.inr i))) (E (e (Sum.inr i))))))) ≤ δ₃)
    (z : OnePoint (PrimeZmodPrimeStruct P) → (w.A.res P).M.F)
    (hz : ∀ u : Fin k, dist (z (primePrimeDef_10 P (convexMeasureDef_14 ν v₀) u.castSucc)) (σ' • x u) ≤ δ)
    (hz₀ : dist (z (primePrimeDef_10 P (convexMeasureDef_14 ν v₀) (Fin.last k))) (lo.toNNReal • x₀) ≤ δ)
    (hp : 16 * (n : ℝ) ^ 2 * (k + 2) * hi ≤ (P : ℕ))
    (h_eq_hyp_6070 : 8 * √(n : ℝ) * (σ' * ∑ u, (norm_integral_eq_of_measurable_lem (x u) + δ₁) + lo * (norm_integral_eq_of_measurable_lem x₀ + δ₂)) ≤ (P : ℕ)) :
    k * σ' * sumDef_196 n st - sumDef_172 e n st + lo * sumDef_504 e n st - 2 * Fintype.card Pl -
        (((k + 1) * δ + k * σ' * δ₁ + lo * δ₂) * norm_integral_eq_of_measurable_lem y + δ₃ * (σ' * ∑ u, (norm_integral_eq_of_measurable_lem (x u) + δ₁) + lo * (norm_integral_eq_of_measurable_lem x₀ + δ₂))) ≤
      tensorLiouvilleDef_126 (convexMeasureDef_844 (P : ℕ) (Finset.univ.image (primePrimeDef_10 P (convexMeasureDef_14 ν v₀))) z ((s : PrimeZmodPrimeStruct P) : OnePoint (PrimeZmodPrimeStruct P))) y := by
  classical
  have h_le_hyp_15048 : 0 ≤ lo := by linarith
  have h_eq_hyp_3760 : ((lo.toNNReal : ℝ≥0) : ℝ) = lo := Real.coe_toNNReal _ h_le_hyp_15048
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
  have hB1 : ConvexMeasureNs1910 n (IsPrimeZmodLtPred4 n fun _ => (1 : ℝ≥0)) := by
    refine ⟨fun j => ?_, ⟨1, fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
    · unfold AnalyticZeroFree.Cone.IsPrimeZmodLtPred4; split_ifs <;> exact measurable_const
    · unfold AnalyticZeroFree.Cone.IsPrimeZmodLtPred4; split_ifs <;> simp
    · unfold AnalyticZeroFree.Cone.IsPrimeZmodLtPred4; split_ifs <;> first | exact le_rfl | (exfalso; omega) | simp
    · unfold AnalyticZeroFree.Cone.IsPrimeZmodLtPred4; rw [if_neg (by omega)]
  have h_diff_hyp : ConvexMeasureNs1910 n (0 : ℕ → ℝ → ℝ≥0) :=
    ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩
  have prod_prop_lem : ∀ (t : ℝ≥0) (v : OnePoint (ZMod (P : ℕ))),
      t • core_arithmetic_prop_lem_1546 Finset.univ (Sum.elim
        (fun π => zmodDef_164 (w.sys P h_step_hyp_8564) n (st (e.up π)) (st (e.lo π)) (E (e.up π)) (E (e.lo π)) v)
        (fun i => primeZmodDef_20 (w.sys P h_step_hyp_8564) n (st (e (Sum.inr i))) (E (e (Sum.inr i))))) = core_arithmetic_prop_lem_1546 Finset.univ (Sum.elim
        (fun π => zmodDef_164 (w.sys P h_step_hyp_8564) n (t • st (e.up π)) (t • st (e.lo π)) (E (e.up π)) (E (e.lo π)) v)
        (fun i => primeZmodDef_20 (w.sys P h_step_hyp_8564) n (t • st (e (Sum.inr i))) (E (e (Sum.inr i))))) := by
    intro t v
    rw [PlacedTensorLiouville.MatrixLinearNs370.convex_measure_eq_lem_336]
    congr 1
    funext j
    rcases j with π | i
    · exact (AnalyticZeroFree.Cone.CoreArithmeticNs2430.convex_measure_eq_of_zmod_lem_330 (w.sys P h_step_hyp_8564) (hst _) (hst _) t (h_step_hyp_21770 π) _).symm
    · exact (artin_galois_mem_lem_746 (w.sys P h_step_hyp_8564) (hst _) t (h_step_hyp_4644 _)).symm
  have h_eq_hyp_4536 : ∀ v : OnePoint (ZMod (P : ℕ)),
      lo.toNNReal • core_arithmetic_prop_lem_1546 Finset.univ
        (fun π => zmodDef_164 (w.sys P h_step_hyp_8564) n (IsPrimeZmodLtPred4 n fun _ => (1 : ℝ≥0)) 0 (E (e.up π)) (E (e.lo π)) v) = core_arithmetic_prop_lem_1546 Finset.univ
        (fun π => zmodDef_164 (w.sys P h_step_hyp_8564) n (IsPrimeZmodLtPred4 n fun _ => lo.toNNReal) 0 (E (e.up π)) (E (e.lo π)) v) := by
    intro v
    rw [PlacedTensorLiouville.MatrixLinearNs370.convex_measure_eq_lem_336]
    congr 1
    funext π
    have h := AnalyticZeroFree.Cone.CoreArithmeticNs2430.convex_measure_eq_of_zmod_lem_330 (w.sys P h_step_hyp_8564) hB1 h_diff_hyp lo.toNNReal (h_step_hyp_21770 π) v
    have h1 : lo.toNNReal • (IsPrimeZmodLtPred4 n fun _ => (1 : ℝ≥0)) = IsPrimeZmodLtPred4 n fun _ => lo.toNNReal := by
      funext j μ
      simp only [AnalyticZeroFree.Cone.IsPrimeZmodLtPred4, Pi.smul_apply]
      split_ifs <;> simp
    rw [h1, _root_.smul_zero] at h
    exact h.symm
  choose norm_sum_le_lem_4 h_submodule_mem_hyp_8 hxu using hx
  obtain ⟨ev, matrix_linear_eq_of_mvpoly_poly_lem_12, hxv⟩ := hx₀
  obtain ⟨g, matrix_linear_mem_lem_2216, hgl⟩ : ∃ g : Fin (k + 1) → (w.core P).W'.M.F,
      (∀ u : Fin k, g u.castSucc = σ' • (core_arithmetic_prop_lem_1546 Finset.univ (Sum.elim
        (fun π => zmodDef_164 (w.sys P h_step_hyp_8564) n (st (e.up π)) (st (e.lo π)) (E (e.up π)) (E (e.lo π)) (((ν u : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))))
        (fun i => primeZmodDef_20 (w.sys P h_step_hyp_8564) n (st (e (Sum.inr i))) (E (e (Sum.inr i))))) ⊞₂ norm_sum_le_lem_4 u)) ∧
      g (Fin.last k) = lo.toNNReal • (core_arithmetic_prop_lem_1546 Finset.univ
        (fun π => zmodDef_164 (w.sys P h_step_hyp_8564) n (IsPrimeZmodLtPred4 n fun _ => 1) 0 (E (e.up π)) (E (e.lo π)) (((v₀ : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))) ⊞₂ ev) :=
    ⟨Fin.snoc (α := fun _ => (w.core P).W'.M.F) (fun u => σ' • (core_arithmetic_prop_lem_1546 Finset.univ (Sum.elim
        (fun π => zmodDef_164 (w.sys P h_step_hyp_8564) n (st (e.up π)) (st (e.lo π)) (E (e.up π)) (E (e.lo π)) (((ν u : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))))
        (fun i => primeZmodDef_20 (w.sys P h_step_hyp_8564) n (st (e (Sum.inr i))) (E (e (Sum.inr i))))) ⊞₂ norm_sum_le_lem_4 u))
      (lo.toNNReal • (core_arithmetic_prop_lem_1546 Finset.univ
        (fun π => zmodDef_164 (w.sys P h_step_hyp_8564) n (IsPrimeZmodLtPred4 n fun _ => 1) 0 (E (e.up π)) (E (e.lo π)) (((v₀ : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))) ⊞₂ ev)), fun u => by simp, by simp⟩
  obtain ⟨zc, deriv_card_coeff_prop_lem⟩ : ∃ zc : OnePoint (ZMod (P : ℕ)) → (w.core P).W'.M.F,
      ∀ u, zc (((convexMeasureDef_14 ν v₀ u : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) = g u := by
    refine ⟨fun t => if h : ∃ u, t = (((convexMeasureDef_14 ν v₀ u : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) then g h.choose else 0, fun u => ?_⟩
    have h : ∃ u', (((convexMeasureDef_14 ν v₀ u : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) = (((convexMeasureDef_14 ν v₀ u' : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) := ⟨u, rfl⟩
    have hu : h.choose = u := (hinj (OnePoint.coe_injective h.choose_spec)).symm
    simp only [dif_pos h, hu]
  have h_inj_hyp_180 : Function.Injective fun v : Fin k => ((ν v : ℤ) : ZMod (P : ℕ)) := by
    intro a b h
    have : a.castSucc = b.castSucc := hinj (by simpa using h)
    exact Fin.castSucc_injective _ this
  have hv₀ : ∀ u, ((v₀ : ℤ) : ZMod (P : ℕ)) ≠ ((ν u : ℤ) : ZMod (P : ℕ)) := by
    intro u h
    have := hinj (a₁ := Fin.last k) (a₂ := u.castSucc) (by simpa using h)
    exact (Fin.castSucc_lt_last u).ne' this
  have artin_galois_eq_lem_4258 : ((s : ℤ) : ZMod (P : ℕ)) ≠ ((v₀ : ℤ) : ZMod (P : ℕ)) := by simpa using hs (Fin.last k)
  have h_sum_hyp_34 : ∀ u, ((s : ℤ) : ZMod (P : ℕ)) ≠ ((ν u : ℤ) : ZMod (P : ℕ)) := fun u => by simpa using hs u.castSucc
  have hC : (Finset.univ.image fun u : Fin (k + 1) => (((convexMeasureDef_14 ν v₀ u : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))) =
      insert (((v₀ : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) (Finset.univ.image fun v => (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))) := by
    ext t
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Fin.exists_fin_succ',
      convex_measure_eq_lem_4172, prime_zmod_le_lem_2, @eq_comm _ t]
    tauto
  have h_step_hyp_21124 : ∀ u : Fin k, ∃ h_step_hyp_26254 : (w.core P).W'.M.F, ConvexMeasureNs956 h_step_hyp_26254 ∧
      zc (((ν u : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) = core_arithmetic_prop_lem_1546 Finset.univ (Sum.elim
        (fun π => zmodDef_164 (w.sys P h_step_hyp_8564) n (σ' • st (e.up π)) (σ' • st (e.lo π)) (E (e.up π)) (E (e.lo π)) (((ν u : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))))
        (fun i => primeZmodDef_20 (w.sys P h_step_hyp_8564) n (σ' • st (e (Sum.inr i))) (E (e (Sum.inr i))))) ⊞₂ h_step_hyp_26254 := by
    intro u
    refine ⟨σ' • norm_sum_le_lem_4 u, ?_, ?_⟩
    · obtain ⟨I, hI⟩ := h_submodule_mem_hyp_8 u
      exact ⟨I, ConvexMeasureNs1908.convex_measure_eq_lem_7566 hI σ'⟩
    · have h1 := deriv_card_coeff_prop_lem u.castSucc
      rw [convex_measure_eq_lem_4172, matrix_linear_mem_lem_2216, CoreArithmeticNs3666.convex_measure_eq_lem_5054, prod_prop_lem] at h1
      exact h1
  have h_exists_hyp_304 : ∃ e₀ : (w.core P).W'.M.F, ConvexMeasureNs956 e₀ ∧
      zc (((v₀ : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) = core_arithmetic_prop_lem_1546 Finset.univ
        (fun π => zmodDef_164 (w.sys P h_step_hyp_8564) n (IsPrimeZmodLtPred4 n fun _ => lo.toNNReal) 0 (E (e.up π)) (E (e.lo π)) (((v₀ : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))) ⊞₂ e₀ := by
    refine ⟨lo.toNNReal • ev, ?_, ?_⟩
    · obtain ⟨I, hI⟩ := matrix_linear_eq_of_mvpoly_poly_lem_12
      exact ⟨I, ConvexMeasureNs1908.convex_measure_eq_lem_7566 hI lo.toNNReal⟩
    · have h1 := deriv_card_coeff_prop_lem (Fin.last k)
      rw [prime_zmod_le_lem_2, hgl, CoreArithmeticNs3666.convex_measure_eq_lem_5054, h_eq_hyp_4536] at h1
      exact h1
  have hsum : ∑ t ∈ insert (((v₀ : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) (Finset.univ.image fun v => (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))), norm_integral_eq_of_measurable_lem (zc t) ≤
      σ' * ∑ u, (norm_integral_eq_of_measurable_lem (x u) + δ₁) + lo * (norm_integral_eq_of_measurable_lem x₀ + δ₂) := by
    rw [← hC]
    refine (Finset.sum_image_le_of_nonneg fun t _ => convex_measure_eq_zero_lem_728 _).trans ?_
    simp only [deriv_card_coeff_prop_lem]
    rw [Fin.sum_univ_castSucc, Finset.mul_sum]
    refine add_le_add (Finset.sum_le_sum fun u _ => ?_) ?_
    · rw [matrix_linear_mem_lem_2216, CoreArithmeticNs3666.convex_measure_eq_lem_6884]
      refine mul_le_mul_of_nonneg_left ?_ σ'.2
      have h1 := Chain2.combinatorics_graph_le_lem_1850 ((w.core P).convexMeasureDef_4 (core_arithmetic_prop_lem_1546 Finset.univ (Sum.elim
        (fun π => zmodDef_164 (w.sys P h_step_hyp_8564) n (st (e.up π)) (st (e.lo π)) (E (e.up π)) (E (e.lo π)) (((ν u : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))))
        (fun i => primeZmodDef_20 (w.sys P h_step_hyp_8564) n (st (e (Sum.inr i))) (E (e (Sum.inr i))))) ⊞₂ norm_sum_le_lem_4 u)) (x u)
      rw [((w.core P).convex_measure_eq_lem_6734 _ (norm_sum_le_lem_4 u)).2, dist_comm] at h1
      linarith [hxu u]
    · rw [hgl, CoreArithmeticNs3666.convex_measure_eq_lem_6884, h_eq_hyp_3760]
      refine mul_le_mul_of_nonneg_left ?_ h_le_hyp_15048
      have h1 := Chain2.combinatorics_graph_le_lem_1850 ((w.core P).convexMeasureDef_4 (core_arithmetic_prop_lem_1546 Finset.univ
        (fun π => zmodDef_164 (w.sys P h_step_hyp_8564) n (IsPrimeZmodLtPred4 n fun _ => 1) 0 (E (e.up π)) (E (e.lo π)) (((v₀ : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))) ⊞₂ ev)) x₀
      rw [((w.core P).convex_measure_eq_lem_6734 _ ev).2, dist_comm] at h1
      linarith [hxv]
  have h_step_hyp_8682 : 8 * √(n : ℝ) * norm_integral_eq_of_measurable_lem (zmodDef_6 (P : ℕ) (insert (((v₀ : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) (Finset.univ.image fun v => (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))))
      zc (((s : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))) ≤ (P : ℕ) := by
    refine le_trans ?_ h_eq_hyp_6070
    exact mul_le_mul_of_nonneg_left ((sum_le_of_prime_zmod_lem_8 _ zc _).trans hsum) (by positivity)
  have key := ConvexMeasureNs776.convex_measure_prop_of_prime_zmod_lem_62 w e st n hst h_step_hyp_52800 hle hsupp hlo hlh hhi hs1 P h_step_hyp_8564 hLp E hE hk ν
    h_inj_hyp_180 σ' h_le_hyp_11510 zc h_step_hyp_21124 v₀ hv₀ h_exists_hyp_304 s artin_galois_eq_lem_4258 h_sum_hyp_34 hp h_step_hyp_8682
  rw [← hC] at key
  obtain ⟨d, hdc, hdl⟩ : ∃ d : Fin (k + 1) → ℝ, (∀ u : Fin k, d u.castSucc = δ + σ' * δ₁) ∧
      d (Fin.last k) = δ + lo * δ₂ :=
    ⟨Fin.snoc (α := fun _ => ℝ) (fun _ => δ + σ' * δ₁) (δ + lo * δ₂), fun u => by simp, by simp⟩
  have hd : ∀ v, dist (z (primePrimeDef_10 P (convexMeasureDef_14 ν v₀) v)) ((w.core P).convexMeasureDef_4 (zc (((convexMeasureDef_14 ν v₀ v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))))) ≤ d v := by
    intro v
    induction v using Fin.lastCases with
    | last =>
      rw [deriv_card_coeff_prop_lem, hgl, Core.convex_measure_eq_zero_lem_566, hdl]
      refine (dist_triangle _ (lo.toNNReal • x₀) _).trans ?_
      rw [CoreArithmeticNs3666.convex_measure_eq_zero_lem, h_eq_hyp_3760]
      exact add_le_add hz₀ (mul_le_mul_of_nonneg_left hxv h_le_hyp_15048)
    | cast u =>
      rw [deriv_card_coeff_prop_lem, matrix_linear_mem_lem_2216, Core.convex_measure_eq_zero_lem_566, hdc]
      refine (dist_triangle _ (σ' • x u) _).trans ?_
      rw [CoreArithmeticNs3666.convex_measure_eq_zero_lem]
      exact add_le_add (hz u) (mul_le_mul_of_nonneg_left (hxu u) σ'.2)
  have h_eq_hyp_1326 := convex_measure_prop_of_prime_zmod_lem_60 w P (convexMeasureDef_14 ν v₀) s zc _ key z d hd y hy
  have h_sum_hyp_12 : ∑ v, d v = (k + 1) * δ + k * σ' * δ₁ + lo * δ₂ := by
    rw [Fin.sum_univ_castSucc, hdl]
    have h1 : ∑ u : Fin k, d u.castSucc = ∑ _u : Fin k, (δ + σ' * δ₁) := Finset.sum_congr rfl fun u _ => hdc u
    rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [h_sum_hyp_12, hC] at h_eq_hyp_1326
  have h_le_hyp_10154 : 0 ≤ δ₃ := dist_nonneg.trans hy
  have hm := mul_le_mul_of_nonneg_left hsum h_le_hyp_10154
  linarith

end ArtinDedekindLSeries.PolynomialRingsNs34.ConvexMeasureNs1378
