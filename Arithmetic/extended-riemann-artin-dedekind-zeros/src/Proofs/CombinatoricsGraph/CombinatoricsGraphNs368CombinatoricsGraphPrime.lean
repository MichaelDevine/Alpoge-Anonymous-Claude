module

public import Proofs.MatrixLinear.MatrixLinearNsConvexMeasureEq

@[expose] public section

noncomputable section

namespace ArtinDedekindLSeries.PolynomialRingsNs34.CombinatoricsGraphNs368

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ConvexMeasureNs2026 AnalyticZeroFree.CombinatoricsGraphNs730

open Classical in
theorem combinatorics_graph_prop_of_prime_zmod_lem (w : AnalyticZeroFree.CombinatoricsGraphNs232) (P : Nat.Primes) [Fact (P : ℕ).Prime] {k : ℕ} (ν : Fin k → ℤ) (s : ℤ)
    (zc : OnePoint (ZMod (P : ℕ)) → (w.core P).W'.M.F) (absDef_186 : (w.core P).W'.M.F) {b : ℝ}
    (hwit : b ≤ tensorLiouvilleDef_126 (zmodDef_6 (P : ℕ) (insert OnePoint.infty
        (Finset.univ.image fun v => (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))))) zc
        (((s : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))) absDef_186)
    (z : OnePoint (PrimeZmodPrimeStruct P) → (w.A.res P).M.F) {δ δ' : ℝ}
    (hz : ∀ v, dist (z (primePrimeDef_10 P ν v)) ((w.core P).convexMeasureDef_4 (zc (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))))) ≤ δ)
    (hzi : dist (z OnePoint.infty) ((w.core P).convexMeasureDef_4 (zc OnePoint.infty)) ≤ δ)
    (y : (w.A.res P).M.F) (hy : dist y ((w.core P).convexMeasureDef_4 absDef_186) ≤ δ') :
    b - ((k + 1) * δ * norm_integral_eq_of_measurable_lem y + δ' * ∑ v ∈ insert OnePoint.infty
        (Finset.univ.image fun v => (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))), norm_integral_eq_of_measurable_lem (zc v)) ≤
      tensorLiouvilleDef_126 (convexMeasureDef_844 (P : ℕ) (insert OnePoint.infty (Finset.univ.image (primePrimeDef_10 P ν))) z
        ((s : PrimeZmodPrimeStruct P) : OnePoint (PrimeZmodPrimeStruct P))) y := by
  set C : Finset (OnePoint (ZMod (P : ℕ))) := insert OnePoint.infty
    (Finset.univ.image fun v => (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))) with h_step_hyp_33144
  set CoreArithmeticNs3984 : Finset (OnePoint (PrimeZmodPrimeStruct P)) := insert OnePoint.infty (Finset.univ.image (primePrimeDef_10 P ν)) with h_le_hyp_9864
  set r := PlacedTensorLiouville.MatrixLinearNs370.linear_recurrence_le_lem (P : ℕ) (K := PrimeZmodPrimeStruct P) with hr
  have hinj : Function.Injective r := r.injective
  have hinv : ∀ x, Function.invFun r (r x) = x := fun x => Function.leftInverse_invFun hinj x
  have h_lt_hyp_2136 : ∀ v, r (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) = primePrimeDef_10 P ν v := fun v => by
    rw [hr, combinatorics_graph_prop_of_prime_lem]; rfl
  have h_step_hyp_50972 : r OnePoint.infty = OnePoint.infty := by rw [hr]; simp [PlacedTensorLiouville.MatrixLinearNs370.linear_recurrence_le_lem]
  have hC : C.map r = CoreArithmeticNs3984 := by
    rw [h_step_hyp_33144, h_le_hyp_9864, Finset.map_insert, h_step_hyp_50972, Finset.map_eq_image, Finset.image_image]
    congr 1
  set z' : OnePoint (PrimeZmodPrimeStruct P) → (w.A.res P).M.F := fun t => (w.core P).convexMeasureDef_4 (zc (Function.invFun r t)) with hz'
  have hs : r (((s : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) = ((s : PrimeZmodPrimeStruct P) : OnePoint (PrimeZmodPrimeStruct P)) := by
    rw [hr, combinatorics_graph_prop_of_prime_lem]
  have e1 : tensorLiouvilleDef_126 (zmodDef_6 (P : ℕ) C zc (((s : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))) absDef_186 =
      tensorLiouvilleDef_126 (convexMeasureDef_844 (P : ℕ) CoreArithmeticNs3984 z' ((s : PrimeZmodPrimeStruct P) : OnePoint (PrimeZmodPrimeStruct P))) ((w.core P).convexMeasureDef_4 absDef_186) := by
    rw [MatrixLinearNs.matrix_linear_eq_of_prime_zmod_lem_2 w P C zc _ absDef_186, hC, hs]
  have prop_fld_1244 : 0 ≤ δ := dist_nonneg.trans hzi
  have val_fld_4130 : 0 ≤ δ' := dist_nonneg.trans hy
  have coreArithmeticDef_2740 : ∀ t ∈ CoreArithmeticNs3984, dist (z t) (z' t) ≤ δ := by
    intro t ht
    rw [h_le_hyp_9864, Finset.mem_insert, Finset.mem_image] at ht
    rcases ht with rfl | ⟨v, -, rfl⟩
    · have : z' OnePoint.infty = (w.core P).convexMeasureDef_4 (zc OnePoint.infty) := by
        rw [hz', ← h_step_hyp_50972]; beta_reduce; rw [hinv]
      rw [this]; exact hzi
    · have : z' (primePrimeDef_10 P ν v) = (w.core P).convexMeasureDef_4 (zc (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))) := by
        rw [hz', ← h_lt_hyp_2136 v]; beta_reduce; rw [hinv]
      rw [this]; exact hz v
  have hcard : (CoreArithmeticNs3984.card : ℝ) ≤ k + 1 := by
    have h1 : CoreArithmeticNs3984.card ≤ (Finset.univ.image (primePrimeDef_10 P ν)).card + 1 := Finset.card_insert_le _ _
    have h2 : (Finset.univ.image (primePrimeDef_10 P ν)).card ≤ k := by
      simpa using Finset.card_image_le (s := (Finset.univ : Finset (Fin k))) (f := primePrimeDef_10 P ν)
    exact_mod_cast (h1.trans (by omega))
  have hlip : dist (convexMeasureDef_844 (P : ℕ) CoreArithmeticNs3984 z ((s : PrimeZmodPrimeStruct P) : OnePoint (PrimeZmodPrimeStruct P)))
      (convexMeasureDef_844 (P : ℕ) CoreArithmeticNs3984 z' ((s : PrimeZmodPrimeStruct P) : OnePoint (PrimeZmodPrimeStruct P))) ≤ (k + 1) * δ := by
    refine (sum_eq_zero_lem_60 _ _ _ _ _).trans ?_
    calc ∑ t ∈ CoreArithmeticNs3984, dist (z t) (z' t) ≤ ∑ _t ∈ CoreArithmeticNs3984, δ := Finset.sum_le_sum coreArithmeticDef_2740
      _ = CoreArithmeticNs3984.card * δ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (k + 1) * δ := mul_le_mul_of_nonneg_right hcard prop_fld_1244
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
      (convexMeasureDef_844 (P : ℕ) CoreArithmeticNs3984 z' ((s : PrimeZmodPrimeStruct P) : OnePoint (PrimeZmodPrimeStruct P))) ≤ norm_integral_eq_of_measurable_lem y * ((k + 1) * δ) :=
    mul_le_mul_of_nonneg_left hlip hny
  have polynomial_rings_eq_lem_4406 : norm_integral_eq_of_measurable_lem (convexMeasureDef_844 (P : ℕ) CoreArithmeticNs3984 z' ((s : PrimeZmodPrimeStruct P) : OnePoint (PrimeZmodPrimeStruct P))) * dist y ((w.core P).convexMeasureDef_4 absDef_186) ≤
      (∑ v ∈ C, norm_integral_eq_of_measurable_lem (zc v)) * δ' :=
    mul_le_mul hn' hy dist_nonneg ((convex_measure_eq_zero_lem_728 _).trans hn')
  rw [e1] at hwit
  nlinarith

end ArtinDedekindLSeries.PolynomialRingsNs34.CombinatoricsGraphNs368
