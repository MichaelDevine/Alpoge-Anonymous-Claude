import Proofs.ConvexMeasure.CoreArithmeticNs3214DiffSumEventually
noncomputable section
open MeasureTheory Complex
open scoped InnerProductSpace ComplexOrder
open SmoothHypersurfaces SmoothHypersurfaces.CoreArithmeticNs3214
namespace ProjectiveVarieties.CoreArithmeticNs3214.MatrixLinearNs992
theorem core_arithmetic_eq_lem_6 {S S₀ : Type} [NormedAddCommGroup S] [InnerProductSpace ℂ S] [NormedAddCommGroup S₀] [InnerProductSpace ℂ S₀] {P : MatrixLinearNs696 S} {P₀ : MatrixLinearNs696 S₀}
    (a : P.SchemesCurvesNs918) (a₀ : P₀.SchemesCurvesNs918) {e : S →L[ℂ] S₀} {e' : S₀ →L[ℂ] S} (i : P.MatrixLinearStruct14 P₀ e e') (matrixLinearDef_216 : MatrixLinearNs696.ArtinGaloisNs1422 P₀.d (sumDef_32 e e' P.L - P₀.L))
    {v : S} (core_arithmetic_eq_lem_15176 : P.d v = 0) (k : ℕ) : P.Q v ((P.L ^ k) v) = P₀.Q (e v) ((P₀.L ^ k) (e v)) := by
  obtain ⟨w, hw⟩ := matrixLinearDef_216
  have h : P.d ((P.L ^ k) v) = 0 ∧ ∃ u, e ((P.L ^ k) v) = (P₀.L ^ k) (e v) + P₀.d u := by
    induction k with
    | zero => exact ⟨core_arithmetic_eq_lem_15176, 0, by simp⟩
    | succ k ih =>
      obtain ⟨c, u, hu⟩ := ih
      have h1 : P.L (P.d ((P.L ^ k) v)) = P.d (P.L ((P.L ^ k) v)) := LinearMap.congr_fun a.ArtinGaloisNs1516.eq _
      have h2 : P₀.L (P₀.d u) = P₀.d (P₀.L u) := LinearMap.congr_fun a₀.ArtinGaloisNs1516.eq _
      have h3 : e (P.L (e' (e ((P.L ^ k) v)))) - P₀.L (e ((P.L ^ k) v)) = P₀.d (w (e ((P.L ^ k) v))) + w (P₀.d (e ((P.L ^ k) v))) :=
        LinearMap.congr_fun hw _
      rw [i.left, ← i.d, c, map_zero, map_zero, add_zero, sub_eq_iff_eq_add'] at h3
      rw [pow_succ', pow_succ', ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply]
      refine ⟨by rw [← h1, c, map_zero], P₀.L u + w (e ((P.L ^ k) v)), ?_⟩
      rw [h3, map_add P₀.d, ← h2, ← add_assoc, ← map_add, ← hu]
  obtain ⟨-, u, hu⟩ := h
  have s := a₀.prop_fld_1966 (e v) u
  rw [← i.d, core_arithmetic_eq_lem_15176, map_zero, MatrixLinearNs696.Q, inner_zero_left, zero_eq_neg, MatrixLinearNs696.Q] at s
  rw [← i.Q, hu, MatrixLinearNs696.Q, MatrixLinearNs696.Q, map_add, inner_add_right, s, add_zero]

variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V] {G : ConvexMeasureNs1070 n V}
theorem nz (H : PolynomialRingsNs260) (G : ConvexMeasureNs1070 n V) : ∃ k, G.q G.deg_prod_eq_lem ((G.L 1 ^ k) G.deg_prod_eq_lem) ≠ 0 := by
  by_contra! z
  obtain ⟨-, -, d0, -, hN, hh, -⟩ := H.ArtinGaloisNs2546 n V G
  obtain ⟨sl, matrixLinearDef_216, -⟩ := H.ArtinGaloisNs678 n V G 1 Matrix.PosDef.one
  have v0 : G.deg_prod_eq_lem ≠ 0 := fun e => by simpa [e] using G.convex_measure_eq_lem_2000
  let W := Submodule.span ℂ (Set.range fun k => (G.L 1 ^ k) G.deg_prod_eq_lem)
  have st : ∀ X : V →L[ℂ] V, (∀ k, X ((G.L 1 ^ k) G.deg_prod_eq_lem) ∈ W) → ∀ u ∈ W, X u ∈ W := fun X h =>
    (Submodule.span_le (p := W.comap X.toLinearMap)).2 (Set.range_subset_iff.2 h)
  have m : ∀ k, (G.L 1 ^ k) G.deg_prod_eq_lem ∈ W := fun k => Submodule.subset_span ⟨k, rfl⟩
  have mvpolyPolyIdealDef_138 : ∀ k, (G.L 1 ^ (k + 1)) G.deg_prod_eq_lem = G.L 1 ((G.L 1 ^ k) G.deg_prod_eq_lem) := fun k => by rw [pow_succ']; rfl
  have polynomialRingsDef_94 := st (G.L 1) fun k => mvpolyPolyIdealDef_138 k ▸ m (k + 1)
  have convexMeasureDef_132 := st G.N fun k => by
    have : G.N ((G.L 1 ^ k) G.deg_prod_eq_lem) = (G.L 1 ^ k) (G.N G.deg_prod_eq_lem) := ContinuousLinearMap.ext_iff.1 (matrixLinearDef_216.pow_right k).eq _
    rw [this, hN, ContinuousLinearMap.smul_apply, d0, smul_zero, map_zero]
    exact zero_mem _
  have sh := st G.h fun k => by
    induction k with
    | zero =>
      rw [hh, ContinuousLinearMap.sub_apply]
      exact sub_mem ((d0 _).symm ▸ zero_mem _ : G.deriv_sum_eq_of_coeff_lem _ G.deg_prod_eq_lem ∈ W) (W.smul_mem _ (m 0))
    | succ k ih =>
      have : G.h (G.L 1 ((G.L 1 ^ k) G.deg_prod_eq_lem)) - G.L 1 (G.h ((G.L 1 ^ k) G.deg_prod_eq_lem)) = (2 : ℂ) • G.L 1 ((G.L 1 ^ k) G.deg_prod_eq_lem) :=
        ContinuousLinearMap.ext_iff.1 sl.hL _
      rw [mvpolyPolyIdealDef_138, sub_eq_iff_eq_add.1 this]
      exact add_mem (W.smul_mem _ (polynomialRingsDef_94 _ (m k))) (polynomialRingsDef_94 _ ih)
  have h_eq_hyp_970 := st (G.Λ 1) fun k => by
    induction k with
    | zero => simp [ConvexMeasureNs1070.Λ, ConvexMeasureNs1070.a', ConvexMeasureNs1070.core_arithmetic_iff_lem_206, G.prop_fld_1552]
    | succ k ih =>
      have : G.L 1 (G.Λ 1 ((G.L 1 ^ k) G.deg_prod_eq_lem)) - G.Λ 1 (G.L 1 ((G.L 1 ^ k) G.deg_prod_eq_lem)) = G.h ((G.L 1 ^ k) G.deg_prod_eq_lem) :=
        ContinuousLinearMap.ext_iff.1 sl.prop_fld_2216 _
      rw [mvpolyPolyIdealDef_138, ← sub_eq_iff_comm.1 this]
      exact sub_mem (polynomialRingsDef_94 _ ih) (sh _ (m k))
  have h_step_hyp_38604 : ∀ j, (G.T 1 ^ j) G.deg_prod_eq_lem ∈ W := fun j => by
    induction j with
    | zero => exact m 0
    | succ j ih =>
      rw [pow_succ']
      exact add_mem (convexMeasureDef_132 _ ih) (W.smul_mem _ (sub_mem (polynomialRingsDef_94 _ ih) (h_eq_hyp_970 _ ih)))
  have sp : ∀ p : Polynomial ℂ, Polynomial.aeval (G.T 1) p G.deg_prod_eq_lem ∈ W := fun p => by
    rw [Polynomial.aeval_eq_sum_range, ContinuousLinearMap.sum_apply]
    exact sum_mem fun j _ => W.smul_mem _ (h_step_hyp_38604 j)
  have sσ : G.σ 1 G.deg_prod_eq_lem ∈ W := by
    rw [ConvexMeasureNs1070.σ, sumDef_8, ContinuousLinearMap.sum_apply]
    exact sum_mem fun j _ => W.smul_mem _ (sp _)
  have : G.q G.deg_prod_eq_lem (G.σ 1 G.deg_prod_eq_lem) = 0 := (Submodule.span_le (p := LinearMap.ker (G.q G.deg_prod_eq_lem).toLinearMap)).2 (Set.range_subset_iff.2 z) sσ
  simpa [this] using (H.CoreArithmeticNs2394 n V G 1 Matrix.PosDef.one).2.2.1 _ v0
theorem IsConvexMeasureExistsPred2 (H : PolynomialRingsNs260) {g : CoreArithmeticNs1920 n} (hg : g.PosDef) (k : ℕ) : G.q G.deg_prod_eq_lem ((G.L g ^ k) G.deg_prod_eq_lem) / g.det = G.q G.deg_prod_eq_lem ((G.L 1 ^ k) G.deg_prod_eq_lem) := by
  obtain ⟨-, -, A, -, abelianHeightsDef_64, -, -, -, dA, rfl⟩ := (H.MatrixLinearNs1222 n).2.1 g hg
  obtain ⟨-, d, l, -⟩ := (H.ArtinGaloisNs678 n V G 1 Matrix.PosDef.one).2.2.2.2.2.2.2 A abelianHeightsDef_64 dA.ne'
  have e : G.Γ A ((G.L 1 ^ k) G.deg_prod_eq_lem) = (G.L (pull A 1) ^ k) (G.Γ A G.deg_prod_eq_lem) := ContinuousLinearMap.ext_iff.1 (SemiconjBy.pow_right l k) _
  have q := (H.G2 n V G).2.2.2.2.1 A G.deg_prod_eq_lem ((G.L 1 ^ k) G.deg_prod_eq_lem)
  rw [e, G.prop_fld_1386] at q
  rw [q, d, Matrix.det_one, mul_one, mul_div_cancel_left₀ _ (ofReal_ne_zero.2 dA.ne')]
theorem tensor_liouville_prop_lem_2 (H : PolynomialRingsNs32) {Z : MatrixLinearNs2890 n} (K : ArtinGaloisNs80 G Z) : ∃ v : K.S, (K.ι v = fun _ => G.deg_prod_eq_lem) ∧ K.P.d v = 0 ∧
    ∀ k, K.P.Q v ((K.P.L ^ k) v) = K.μ.real Set.univ • G.q G.deg_prod_eq_lem ((G.L 1 ^ k) G.deg_prod_eq_lem) := by
  have r : ∀ c : ComplexAnalyticNs64 n Z.M, G.rep (fun _ => G.deg_prod_eq_lem) c = fun _ => G.deg_prod_eq_lem := fun c => funext fun y => G.prop_fld_1386 _
  obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := (K.range fun _ => G.deg_prod_eq_lem).2 fun x => ⟨_, Z.artin_galois_prop_lem_1672 x, mem_chart_source _ x, .of_forall fun y => r _ ▸ contDiffAt_const⟩
  obtain ⟨matrix_linear_le_lem_2040, -, -, -, -, -, -, polynomial_rings_le_lem_1078, -⟩ := H.CoreArithmeticNs2762 n V G Z K
  have galoisPrimeDef_2 : K.IsCoreArithmeticPropPred12 K.P.L fun x => G.L (Z.g x) := matrix_linear_le_lem_2040 _ ((H.MatrixLinearNs238 n V G Z).2.2.2.1 _ (.tail _ (.tail _ (.head _))))
  refine ⟨v, core_arithmetic_eq_lem_15176, K.inj ((K.d_eq v).trans (funext fun x => ?_)), fun k => ?_⟩
  · simp [core_arithmetic_eq_lem_15176, ConvexMeasureNs1070.convexMeasureDef_96, r, ConvexMeasureNs1070.IsConvexMeasureEqPred148, ConvexMeasureNs1070.sumDef_238, ConvexMeasureNs1070.matrixLinearDef_544, core_arithmetic_eq_zero_lem_70, polynomialRingsDef_2]
  · have a : ∀ x, K.ι ((K.P.L ^ k) v) x = (G.L (Z.g x) ^ k) G.deg_prod_eq_lem := fun x => by
      induction k with
      | zero => exact congrFun core_arithmetic_eq_lem_15176 x
      | succ k ih => rw [pow_succ', pow_succ', ContinuousLinearMap.mul_apply, galoisPrimeDef_2, ih, ContinuousLinearMap.mul_apply]
    simp only [polynomial_rings_le_lem_1078, a, core_arithmetic_eq_lem_15176, IsConvexMeasureExistsPred2 H.toPolynomialRingsNs260 (Z.pos _), integral_const]
theorem ideal_exists_of_prime_lem (H : CoreArithmeticNs2628) {Z₀ Z : MatrixLinearNs2890 n} (K₀ : ArtinGaloisNs80 G Z₀) (K : ArtinGaloisNs80 G Z) (Φ : Z₀.M ≃ₜ Z.M) (d : IsConvexMeasureEqPred210 Φ) (c : IsMatrixLinearDvdPred2 Φ) :
    K₀.μ.real Set.univ = K.μ.real Set.univ := by
  obtain ⟨e, he, -⟩ := H.BinaryPolynomial n V G Z K Z₀ K₀ Φ d
  obtain ⟨e', matrix_linear_eq_zero_lem_1192, -⟩ := H.BinaryPolynomial n V G Z₀ K₀ Z K Φ.symm ((H.PolynomialRingsNs244 n Z₀ Z Φ).1 d).1
  obtain ⟨v, v1, v2, v3⟩ := tensor_liouville_prop_lem_2 H.toPolynomialRingsNs32 K
  obtain ⟨v₀, abelianHeightsDef_260, -, complexAnalyticDef_128⟩ := tensor_liouville_prop_lem_2 H.toPolynomialRingsNs32 K₀
  obtain ⟨k, hk⟩ := nz H.toPolynomialRingsNs32.toPolynomialRingsNs260 G
  have ev : e v = v₀ := K₀.inj (funext fun x => by
    have := he _ ((H.D1 n Z).1 _ (Z.artin_galois_prop_lem_1672 (Φ x))).1 v (abs_le_of_sum_lem Φ (chartAt (E n) (Φ x)) x) (mem_chart_target _ (Φ x))
    rw [(((H.D2 n V G Z₀).1 (K₀.ι (e v)) x).2 _ (d (Φ x)) ⟨trivial, mem_chart_source _ (Φ x)⟩).1, this, v1, abelianHeightsDef_260, ConvexMeasureNs1070.rep, G.prop_fld_1386, G.prop_fld_1386])
  have := core_arithmetic_eq_lem_6 ((H.IsMvpolyPolyIdealExistsPred44 n V G Z).2 K).1.1 ((H.IsMvpolyPolyIdealExistsPred44 n V G Z₀).2 K₀).1.1 (H.MatrixLinearNs1854 n V G Z K Z₀ K₀ Φ d e e' he matrix_linear_eq_zero_lem_1192).1
    (H.CoreArithmeticNs1156 n V G Z K Z₀ K₀ Φ d e e' he matrix_linear_eq_zero_lem_1192 c) v2 k
  rw [ev, v3, complexAnalyticDef_128] at this
  exact (smul_left_injective ℝ hk this).symm
end ProjectiveVarieties.CoreArithmeticNs3214.MatrixLinearNs992
