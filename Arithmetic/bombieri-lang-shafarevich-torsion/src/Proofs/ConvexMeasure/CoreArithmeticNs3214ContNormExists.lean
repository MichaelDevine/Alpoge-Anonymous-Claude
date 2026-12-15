import Proofs.ConvexMeasure.CoreArithmeticNs3214DiffSumEventually
import Proofs.CoreArithmetic.CoreArithmeticNs1290ContTendstoDeriv

set_option autoImplicit false

noncomputable section

open Filter Topology Metric Complex MeasureTheory UniformSpace Asymptotics
open Matrix hiding vec
open scoped ContDiff ComplexOrder InnerProductSpace
open SmoothHypersurfaces SmoothHypersurfaces.CoreArithmeticNs3214

namespace ProjectiveVarieties.CoreArithmeticNs3214

namespace AbelianHeightsNs94

variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] (G : ConvexMeasureNs1070 n V)

theorem cont_norm_exists_lem_4 (X Y : E n →L[ℝ] E n) : G.deriv_sum_eq_of_coeff_lem (X - Y) = G.deriv_sum_eq_of_coeff_lem X - G.deriv_sum_eq_of_coeff_lem Y := by
  unfold ConvexMeasureNs1070.deriv_sum_eq_of_coeff_lem
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [ContinuousLinearMap.comp_sub, ContinuousLinearMap.comp_sub, map_sub, map_sub, sub_mul, sub_mul]
  abel

theorem norm_exists_lem_128 : ∃ C > (0 : ℝ), ∀ X : E n →L[ℝ] E n, ‖G.deriv_sum_eq_of_coeff_lem X‖ ≤ C * ‖X‖ := by
  obtain ⟨c, hc, he⟩ : ∃ c, 0 < c ∧ ∀ ξ : E n →L[ℝ] ℂ, ‖G.e ξ‖ ≤ c * ‖ξ‖ := G.e.bound
  refine ⟨∑ j, (c * ‖mvpoly_poly_tot_deg_le_lem_236 j‖ * ‖G.a' j‖ + c * ‖val_lt_lem_128 (mvpoly_poly_tot_deg_le_lem_236 j)‖ * ‖G.b' j‖) + 1, by positivity, fun X => ?_⟩
  have key : ∀ (ξ : E n →L[ℝ] ℂ) (T : V →L[ℂ] V), ‖G.e (ξ ∘L X) * T‖ ≤ c * ‖ξ‖ * ‖T‖ * ‖X‖ := by
    intro ξ T
    calc ‖G.e (ξ ∘L X) * T‖ ≤ ‖G.e (ξ ∘L X)‖ * ‖T‖ := norm_mul_le _ _
      _ ≤ c * (‖ξ‖ * ‖X‖) * ‖T‖ := mul_le_mul_of_nonneg_right ((he _).trans
        (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le ξ X) hc.le)) (norm_nonneg _)
      _ = c * ‖ξ‖ * ‖T‖ * ‖X‖ := by ring
  calc ‖G.deriv_sum_eq_of_coeff_lem X‖ ≤ ∑ j, (c * ‖mvpoly_poly_tot_deg_le_lem_236 j‖ * ‖G.a' j‖ + c * ‖val_lt_lem_128 (mvpoly_poly_tot_deg_le_lem_236 j)‖ * ‖G.b' j‖) * ‖X‖ := by
        unfold ConvexMeasureNs1070.deriv_sum_eq_of_coeff_lem
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => (norm_add_le _ _).trans ?_)
        rw [add_mul]
        exact add_le_add (key _ _) (key _ _)
    _ ≤ _ := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)

theorem convex_measure_eq_lem_5546 {Z₀ Z : MatrixLinearNs2890 n} (K₀ : ArtinGaloisNs80 G Z₀) (K : ArtinGaloisNs80 G Z) (X₁ X₂ : K₀.S →L[ℂ] K₀.S) (e : K.S →L[ℂ] K₀.S)
    (e' : K₀.S →L[ℂ] K.S) (Y₁ Y₂ : K.S →L[ℂ] K.S) (u : K₀.S) (c : ComplexAnalyticNs64 n Z₀.M) (y : E n) :
    G.rep (K₀.ι ((X₁ - X₂ - (2 : ℂ) • sumDef_32 e e' (Y₁ + Y₂)) u)) c y = G.rep (K₀.ι (X₁ u)) c y - G.rep (K₀.ι (X₂ u)) c y -
      (2 : ℂ) • (G.rep (K₀.ι (sumDef_32 e e' Y₁ u)) c y + G.rep (K₀.ι (sumDef_32 e e' Y₂ u)) c y) := by
  simp only [ConvexMeasureNs1070.rep, sumDef_32, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.add_apply, map_sub, map_add, map_smul, Pi.sub_apply,
    Pi.add_apply, Pi.smul_apply]

variable [FiniteDimensional ℂ V]

theorem conj (h2 : IsContDetNormEqPred) (h3 : IsSumEqZeroPred20) {A P : E n →L[ℝ] E n} (hl : P * A = 1) (hr : A * P = 1)
    (X : E n →L[ℝ] E n) : G.Γ A * G.deriv_sum_eq_of_coeff_lem X * G.Γ P = G.deriv_sum_eq_of_coeff_lem (P * X * A) := by
  have h0 : X * A = A * (P * X * A) := by rw [← mul_assoc, ← mul_assoc, hr, one_mul]
  have h1 : G.Γ A * G.deriv_sum_eq_of_coeff_lem X = G.deriv_sum_eq_of_coeff_lem (P * X * A) * G.Γ A := ((h3 n V G).2.2.2.1 A X (P * X * A) h0).1
  have h4 : G.Γ (P * A) = G.Γ A * G.Γ P := (h2 n V G).2.1 P A
  have h5 : G.Γ 1 = 1 := (h2 n V G).1
  rw [h1, mul_assoc, ← h4, hl, h5, mul_one]

theorem core_arithmetic_nonempty_lem (h2 : IsContDetNormEqPred) (h3 : IsSumEqZeroPred20) {A P A' P' X M : E n →L[ℝ] E n} (hl : P * A = 1) (hr : A * P = 1)
    (hl' : P' * A' = 1) (hr' : A' * P' = 1) (hX : norm_sum_le_lem X = norm_sum_le_lem M) (w : V) :
    (G.Γ A * G.N * G.Γ P) w - (G.Γ A' * G.N * G.Γ P') w -
      (2 : ℂ) • ((G.Γ A' * G.sumDef_80 M * G.Γ P') w + (G.Γ A' * G.sumDef_116 M * G.Γ P') w) =
      (-I) • G.deriv_sum_eq_of_coeff_lem (P * MatrixLinearNs1444 n * A - P' * MatrixLinearNs1444 n * A' - P' * (MatrixLinearNs1444 n * X - X * MatrixLinearNs1444 n) * A') w := by
  have hN : G.N = (-I) • G.deriv_sum_eq_of_coeff_lem (MatrixLinearNs1444 n) := (h3 n V G).2.2.2.2.1
  have hk : G.sumDef_80 M = G.sumDef_80 X := by unfold ConvexMeasureNs1070.sumDef_80; rw [hX]
  have hk' : G.sumDef_116 M = G.sumDef_116 X := by unfold ConvexMeasureNs1070.sumDef_116; rw [hX]
  have h5 : (-I) • G.deriv_sum_eq_of_coeff_lem (MatrixLinearNs1444 n * X - X * MatrixLinearNs1444 n) = (2 : ℂ) • (G.sumDef_80 X + G.sumDef_116 X) :=
    ((h3 n V G).2.2.2.2.2.2.2.2.2.2.2.2 X).2.2
  have matrix_linear_le_lem_2040 : G.Γ A * G.N * G.Γ P = (-I) • G.deriv_sum_eq_of_coeff_lem (P * MatrixLinearNs1444 n * A) := by
    rw [hN, mul_smul_comm, smul_mul_assoc, conj G h2 h3 hl hr]
  have polynomial_rings_le_lem_1078 : G.Γ A' * G.N * G.Γ P' = (-I) • G.deriv_sum_eq_of_coeff_lem (P' * MatrixLinearNs1444 n * A') := by
    rw [hN, mul_smul_comm, smul_mul_assoc, conj G h2 h3 hl' hr']
  have core_arithmetic_le_lem_1400 : (2 : ℂ) • (G.Γ A' * G.sumDef_80 X * G.Γ P' + G.Γ A' * G.sumDef_116 X * G.Γ P') =
      (-I) • G.deriv_sum_eq_of_coeff_lem (P' * (MatrixLinearNs1444 n * X - X * MatrixLinearNs1444 n) * A') := by
    rw [← conj G h2 h3 hl' hr', ← smul_mul_assoc (-I), ← mul_smul_comm (-I), h5, mul_smul_comm, smul_mul_assoc, mul_add,
      add_mul]
  have core_arithmetic_le_lem_2942 : (2 : ℂ) • ((G.Γ A' * G.sumDef_80 X * G.Γ P') w + (G.Γ A' * G.sumDef_116 X * G.Γ P') w) =
      (-I) • G.deriv_sum_eq_of_coeff_lem (P' * (MatrixLinearNs1444 n * X - X * MatrixLinearNs1444 n) * A') w := congrArg (fun T : V →L[ℂ] V => T w) core_arithmetic_le_lem_1400
  rw [hk, hk', core_arithmetic_le_lem_2942, matrix_linear_le_lem_2040, polynomial_rings_le_lem_1078, cont_norm_exists_lem_4, cont_norm_exists_lem_4]
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, smul_sub]

variable {G}

theorem convex_measure_prop_lem_200 (h : CoreArithmeticNs2628) {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B] {O : Set B}
    {Z : B → MatrixLinearNs2890 n} {Z₀ : MatrixLinearNs2890 n} {Φ : ∀ t : O, Z₀.M ≃ₜ (Z t).M} {μ : ∀ t, B → (Z t).M → E n →L[ℝ] E n}
    {𝓢 : Set (∀ t, (Z t).M → ℂ)} {D : Set (E n × B)} {c₀ : ComplexAnalyticNs64 n Z₀.M} {c : ∀ t : O, ComplexAnalyticNs64 n (Z t).M}
    {φ : E n × B → E n} (hm : ConvexMeasureStruct24 O Z Z₀ Φ μ 𝓢) (hl : MatrixLinearNs82 O Z Z₀ Φ μ 𝓢 D c₀ c φ) {K₀ : ArtinGaloisNs80 G Z₀}
    {K : ∀ t, ArtinGaloisNs80 G (Z t)} {e : ∀ t, (K t).S →L[ℂ] K₀.S} {e' : ∀ t, K₀.S →L[ℂ] (K t).S}
    (hp : ∀ t : O, IsConvexMeasureMemPred8 K₀ (K t) (Φ t) (e t) ∧ IsConvexMeasureMemPred8 (K t) K₀ (Φ t).symm (e' t)) (t : B) (ht : t ∈ O) (y : E n)
    (hy : (y, t) ∈ D) : ∃ P : E n →L[ℝ] E n, P * fderiv ℝ (fun y' => φ (y', t)) y = 1 ∧
      fderiv ℝ (fun y' => φ (y', t)) y * P = 1 ∧ φ (y, t) ∈ (c ⟨t, ht⟩).target ∧
      ∀ X a, (K t).IsCoreArithmeticPropPred12 X a → ∀ u, G.rep (K₀.ι (sumDef_32 (e t) (e' t) X u)) c₀ y =
        (G.Γ (fderiv ℝ (fun y' => φ (y', t)) y) * G.convexMeasureDef_672 a (c ⟨t, ht⟩) (φ (y, t)) * G.Γ P) (G.rep (K₀.ι u) c₀ y) := by
  have polynomial_rings_le_lem_1006 : y ∈ c₀.target := (hl.sub hy).1
  have hx : c₀.symm y ∈ c₀.source := c₀.map_target polynomial_rings_le_lem_1006
  have hxy : c₀ (c₀.symm y) = y := c₀.right_inv polynomial_rings_le_lem_1006
  have hs : Φ ⟨t, ht⟩ (c₀.symm y) ∈ (c ⟨t, ht⟩).source := (hl.eq ⟨t, ht⟩ y hy).1
  have hφ : c ⟨t, ht⟩ (Φ ⟨t, ht⟩ (c₀.symm y)) = φ (y, t) := (hl.eq ⟨t, ht⟩ y hy).2
  have hd : IsConvexMeasureEqPred210 (Φ ⟨t, ht⟩) := (h.PolynomialRingsNs1990 n Z₀ B O Z Φ μ 𝓢 hm ⟨t, ht⟩).1
  have s0 : IsDetLtPred c₀ := ((h.D1 n Z₀).1 c₀ hl.val_fld_474).1
  have st : IsDetLtPred (c ⟨t, ht⟩) := ((h.D1 n (Z t)).1 (c ⟨t, ht⟩) (hl.artin_galois_prop_lem_1672 ⟨t, ht⟩)).1
  have artin_galois_le_lem_2234 : IsDetLtPred (abs_le_of_sum_lem (Φ ⟨t, ht⟩) (c ⟨t, ht⟩)) := ((h.PolynomialRingsNs244 n Z₀ (Z t) (Φ ⟨t, ht⟩)).1 hd).2 _ st
  have hxb : c₀.symm y ∈ (abs_le_of_sum_lem (Φ ⟨t, ht⟩) (c ⟨t, ht⟩)).source := by
    unfold abs_le_of_sum_lem
    rw [OpenPartialHomeomorph.trans_source]
    exact ⟨Set.mem_univ _, hs⟩
  have hb : abs_le_of_sum_lem (Φ ⟨t, ht⟩) (c ⟨t, ht⟩) (c₀.symm y) = φ (y, t) := hφ
  have hA : mvpoly_poly_eq_lem_4 c₀ (abs_le_of_sum_lem (Φ ⟨t, ht⟩) (c ⟨t, ht⟩)) y = fderiv ℝ (fun y' => φ (y', t)) y := by
    unfold mvpoly_poly_eq_lem_4
    apply Filter.EventuallyEq.fderiv_eq
    have h1 : ∀ᶠ y' in 𝓝 y, (y', t) ∈ D :=
      (Continuous.prodMk_left t).continuousAt.eventually (hl.isOpen.mem_nhds hy)
    filter_upwards [h1] with y' hy'
    exact (hl.eq ⟨t, ht⟩ y' hy').2
  have l1 := ((h.D1 n Z₀).2.2.2.1 c₀ _ s0 artin_galois_le_lem_2234 _ ⟨hx, hxb⟩).2.2.2.2.1
  have sqrtNormIntegralDef := ((h.D1 n Z₀).2.2.2.1 _ c₀ artin_galois_le_lem_2234 s0 _ ⟨hxb, hx⟩).2.2.2.2.1
  rw [hxy, hA, hb] at l1 sqrtNormIntegralDef
  refine ⟨mvpoly_poly_eq_lem_4 (abs_le_of_sum_lem (Φ ⟨t, ht⟩) (c ⟨t, ht⟩)) c₀ (φ (y, t)), l1, sqrtNormIntegralDef, hφ ▸ (c ⟨t, ht⟩).map_source hs, fun X a ha u => ?_⟩
  have h1 := (h.MatrixLinearNs1854 n V G (Z (⟨t, ht⟩ : O)) (K (⟨t, ht⟩ : O)) Z₀ K₀ (Φ ⟨t, ht⟩) hd (e t) (e' t) (hp ⟨t, ht⟩).1
    (hp ⟨t, ht⟩).2).2 X a ha (c ⟨t, ht⟩) c₀ st s0 _ hx hs u
  rw [hxy, hA, hφ] at h1
  exact h1

end AbelianHeightsNs94

theorem norm_eq_lem_90 : CoreArithmeticNs2628 → IsConvexMeasureMemPred6 := by
  intro h n V _ _ _ G Z₀ K₀ B _ _ _ O Z K Φ μ 𝓢 e e' hm hp s hs
  refine isLittleO_norm_right.1 ?_
  refine ((h.ConvexMeasureNs358 n V G Z₀ K₀).2.2.2.2 B (𝓝 s) (fun t => ‖t - s‖) (fun _ => norm_nonneg _)).1 _ fun x => ?_
  obtain ⟨D, c₀, c, φ, hl, hx, hD⟩ := hm.loc x s hs
  refine ⟨c₀, ((h.D1 n Z₀).1 c₀ hl.val_fld_474).1, hx, fun ε hε => ?_⟩
  obtain ⟨C, hC, diff_deriv_eq_lem_12⟩ := AbelianHeightsNs94.norm_exists_lem_128 G
  obtain ⟨hA, hA'⟩ := h.matrix_linear_eq_zero_lem_172 n B D φ hl.isOpen hl.smooth hl.holo
  have hu : ∀ q ∈ D, IsUnit ((fun q : E n × B => fderiv ℝ (fun y => φ (y, q.2)) q.1) q) := by
    intro q hq
    obtain ⟨P, h1, h2, -⟩ := AbelianHeightsNs94.convex_measure_prop_lem_200 h hm hl hp q.2 (hl.sub hq).2 q.1 hq
    exact ⟨⟨_, P, h2, h1⟩, rfl⟩
  filter_upwards [CoreArithmeticNs1290.deriv_norm_le_lem_12 hl.isOpen hA hu (MatrixLinearNs1444 n) hD (div_pos hε hC)] with q hq u
  obtain ⟨y, t⟩ := q
  obtain ⟨polynomial_rings_eq_lem_774, norm_le_lem_540, hq3⟩ := hq
  have ht : t ∈ O := (hl.sub polynomial_rings_eq_lem_774).2
  obtain ⟨P, p1, p2, h_step_hyp_29500, hP⟩ := AbelianHeightsNs94.convex_measure_prop_lem_200 h hm hl hp t ht y polynomial_rings_eq_lem_774
  obtain ⟨P', p1', p2', hPs, hP'⟩ := AbelianHeightsNs94.convex_measure_prop_lem_200 h hm hl hp s hs y norm_le_lem_540
  obtain ⟨X, hX1, hX2⟩ := hl.derivCoeffSumDef ⟨s, hs⟩ y (t - s) norm_le_lem_540
  have hb : ‖P * MatrixLinearNs1444 n * fderiv ℝ (fun y' => φ (y', t)) y - P' * MatrixLinearNs1444 n * fderiv ℝ (fun y' => φ (y', s)) y -
      P' * (MatrixLinearNs1444 n * X - X * MatrixLinearNs1444 n) * fderiv ℝ (fun y' => φ (y', s)) y‖ ≤ ε / C * ‖t - s‖ :=
    hq3 P P' X p1 p1' (hX2.trans ((hA' (y, s) norm_le_lem_540).2 (t - s)).2.symm)
  have coreArithmeticDef_1432 : ∀ r, (K r).IsCoreArithmeticPropPred12 (K r).P.N fun _ => G.N := fun r =>
    (h.CoreArithmeticNs2762 n V G (Z r) (K r)).1 _ ((h.MatrixLinearNs238 n V G (Z r)).2.2.2.1 _ List.mem_cons_self)
  have IsCoreArithmeticLePred110 := h.K1 n V G (Z s) (K s) (μ s (t - s)) ((h.PolynomialRingsNs1990 n Z₀ B O Z Φ μ 𝓢 hm ⟨s, hs⟩).2.1 _)
  have d1 := (h.MatrixLinearNs238 n V G (Z t)).2.2.1 _ (hl.artin_galois_prop_lem_1672 ⟨t, ht⟩) _ h_step_hyp_29500
  have d2 := (h.MatrixLinearNs238 n V G (Z s)).2.2.1 _ (hl.artin_galois_prop_lem_1672 ⟨s, hs⟩) _ hPs
  have e1 := hP _ _ (coreArithmeticDef_1432 t) u
  have e2 := hP' _ _ (coreArithmeticDef_1432 s) u
  have matrix_linear_eq_lem_9940 := hP' _ _ IsCoreArithmeticLePred110.1 u
  have matrix_linear_eq_lem_662 := hP' _ _ IsCoreArithmeticLePred110.2.1 u
  rw [d1.2.2.1] at e1
  rw [d2.2.2.1] at e2
  rw [(d2.2.2.2.2.2.2.1 _).1] at matrix_linear_eq_lem_9940
  rw [(d2.2.2.2.2.2.2.1 _).2] at matrix_linear_eq_lem_662
  have key := AbelianHeightsNs94.convex_measure_eq_lem_5546 G K₀ (K s) (sumDef_32 (e t) (e' t) (K t).P.N) (sumDef_32 (e s) (e' s) (K s).P.N) (e s) (e' s)
    ((K s).sumDef_80 (μ s (t - s))) ((K s).sumDef_116 (μ s (t - s))) u c₀ y
  rw [e1, e2, matrix_linear_eq_lem_9940, matrix_linear_eq_lem_662] at key
  have artin_galois_eq_lem_4406 := key.trans (AbelianHeightsNs94.core_arithmetic_nonempty_lem G h.G2 h.ArtinGaloisNs2546 p1 p2 p1' p2' hX1 _)
  refine (congrArg norm artin_galois_eq_lem_4406).le.trans ?_
  rw [norm_smul, norm_neg, norm_I, one_mul]
  refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right ((diff_deriv_eq_lem_12 _).trans ?_) (norm_nonneg _))
  calc C * _ ≤ C * (ε / C * ‖t - s‖) := mul_le_mul_of_nonneg_left hb hC.le
    _ = ε * ‖t - s‖ := by field_simp

end ProjectiveVarieties.CoreArithmeticNs3214
