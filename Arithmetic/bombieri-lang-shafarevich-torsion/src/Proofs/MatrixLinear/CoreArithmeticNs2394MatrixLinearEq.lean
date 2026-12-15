import Proofs.CombinatoricsGraph.CoreArithmeticNs2394AlgPolyAbsEq

noncomputable section

open Complex
open scoped ComplexOrder

namespace ProjectiveVarieties.CoreArithmeticNs3214.CoreArithmeticNs2394

variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] (G : ConvexMeasureNs1070 n V)

theorem matrix_linear_eq_lem_3564 (w : E n) : G.core_arithmetic_iff_lem_206 w = (1 / 2 : ℂ) • (G.i w + (-I) • G.i (I • w)) := by
  rw [ConvexMeasureNs1070.core_arithmetic_iff_lem_206, neg_smul, ← sub_eq_add_neg]

theorem matrix_linear_eq_lem_2906 (j : Fin n) (w : E n) : mvpoly_poly_tot_deg_le_lem_236 j w = w j := rfl
theorem matrix_linear_eq_lem_2560 (ξ : E n →L[ℝ] ℂ) (w : E n) : val_lt_lem_128 ξ w = starRingEnd ℂ (ξ w) := rfl
theorem artin_galois_mem_lem_802 (ξ : E n →L[ℝ] ℂ) : val_lt_lem_128 (val_lt_lem_128 ξ) = ξ := by
  apply ContinuousLinearMap.ext
  intro w
  rw [matrix_linear_eq_lem_2560, matrix_linear_eq_lem_2560, Complex.conj_conj]

theorem matrix_linear_eq_lem_13448 (j k : Fin n) : (Pi.single k 1 : E n) j = matrixDef_2 j k := by
  rw [Pi.single_apply, matrixDef_2]

theorem matrix_linear_lt_lem_246 (j k : Fin n) : starRingEnd ℂ (matrixDef_2 j k) = matrixDef_2 j k := by
  unfold matrixDef_2
  split_ifs <;> simp

theorem matrix_linear_le_lem_378 [FiniteDimensional ℂ V] (hD : IsSumEqZeroPred20) : CombinatoricsGraphAlgNs G.a G.b G.a' G.b' := by
  have h := (hD n V G).1
  have hI : I * I = -1 := I_mul_I
  refine ⟨fun j k => G.complexAnalyticDef_42 _ _, fun j k => G.complexAnalyticDef_42 _ _, fun j k => G.complexAnalyticDef_42 _ _, fun j k => ?_, fun j k => ?_, fun j k => ?_,
    fun j k => ?_, fun j k => ?_, fun j k => ?_, fun j k => ?_⟩
  · rw [ConvexMeasureNs1070.a', ConvexMeasureNs1070.a', matrix_linear_eq_lem_3564, matrix_linear_eq_lem_3564]
    exact combinatorics_graph_eq_zero_lem_520 (G.ii _ _) (G.ii _ _) (G.ii _ _) (G.ii _ _) _ _ _
  · rw [ConvexMeasureNs1070.a', ConvexMeasureNs1070.b', matrix_linear_eq_lem_3564, ConvexMeasureNs1070.convexMeasureDef_82]
    exact combinatorics_graph_eq_zero_lem_520 (G.ii _ _) (G.ii _ _) (G.ii _ _) (G.ii _ _) _ _ _
  · rw [ConvexMeasureNs1070.b', ConvexMeasureNs1070.b', ConvexMeasureNs1070.convexMeasureDef_82, ConvexMeasureNs1070.convexMeasureDef_82]
    exact combinatorics_graph_eq_zero_lem_520 (G.ii _ _) (G.ii _ _) (G.ii _ _) (G.ii _ _) _ _ _
  · refine (h (mvpoly_poly_tot_deg_le_lem_236 j) (Pi.single k 1)).1.trans ?_
    congr 1
    rw [matrix_linear_eq_lem_2906, matrix_linear_eq_lem_2906, Pi.smul_apply, matrix_linear_eq_lem_13448, smul_eq_mul]
    linear_combination (-(1 / 2 : ℂ) * matrixDef_2 j k) * hI
  · refine (h (mvpoly_poly_tot_deg_le_lem_236 j) (Pi.single k 1)).2.1.trans ?_
    rw [← zero_smul ℂ (1 : V →L[ℂ] V)]
    congr 1
    rw [matrix_linear_eq_lem_2906, matrix_linear_eq_lem_2906, Pi.smul_apply, matrix_linear_eq_lem_13448, smul_eq_mul]
    linear_combination ((1 / 2 : ℂ) * matrixDef_2 j k) * hI
  · refine (h (val_lt_lem_128 (mvpoly_poly_tot_deg_le_lem_236 j)) (Pi.single k 1)).1.trans ?_
    rw [← zero_smul ℂ (1 : V →L[ℂ] V)]
    congr 1
    rw [matrix_linear_eq_lem_2560, matrix_linear_eq_lem_2560, matrix_linear_eq_lem_2906, matrix_linear_eq_lem_2906, Pi.smul_apply, matrix_linear_eq_lem_13448, smul_eq_mul, map_mul, matrix_linear_lt_lem_246, conj_I]
    linear_combination ((1 / 2 : ℂ) * matrixDef_2 j k) * hI
  · refine (h (val_lt_lem_128 (mvpoly_poly_tot_deg_le_lem_236 j)) (Pi.single k 1)).2.1.trans ?_
    congr 1
    rw [matrix_linear_eq_lem_2560, matrix_linear_eq_lem_2560, matrix_linear_eq_lem_2906, matrix_linear_eq_lem_2906, Pi.smul_apply, matrix_linear_eq_lem_13448, smul_eq_mul, map_mul, matrix_linear_lt_lem_246, conj_I]
    linear_combination (-(1 / 2 : ℂ) * matrixDef_2 j k) * hI

theorem matrix_sum_eq_lem_16 : G.L 1 = I • ∑ j, G.a j * G.b j := by
  simp [ConvexMeasureNs1070.L, Matrix.one_apply]

theorem matrix_sum_eq_lem_98 : G.Λ 1 = (-I) • ∑ j, G.b' j * G.a' j := by
  simp [ConvexMeasureNs1070.Λ, Matrix.one_apply]

theorem sum_eq_lem_8 (h : CombinatoricsGraphAlgNs G.a G.b G.a' G.b') : G.T 1 = ∑ k, coeff_abs_eq_zero_lem G.a G.b G.a' G.b' k := by
  rw [ConvexMeasureNs1070.T, matrix_sum_eq_lem_16, matrix_sum_eq_lem_98, smul_sub, smul_smul, smul_smul, mul_neg, I_mul_I, neg_neg, one_smul, neg_smul, one_smul,
    ConvexMeasureNs1070.N, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  have e := h.prop_fld_1236 k k
  rw [matrixDef_2, if_pos rfl, one_smul] at e
  unfold coeff_abs_eq_zero_lem
  linear_combination (norm := noncomm_ring) - e

theorem matrix_linear_eq_lem_11288 {X Y : V →L[ℂ] V} (h : G.IsConvexMeasureEqPred38 X Y) : G.IsConvexMeasureEqPred38 Y X := fun u v => by
  rw [← G.prop_fld_504, ← h, G.prop_fld_504]

theorem matrix_linear_eq_lem_3318 [FiniteDimensional ℂ V] (hP : TensorLiouvilleStruct28) (hD : IsSumEqZeroPred20) (j : Fin n) : G.σ 1 * G.a j = G.b' j * G.σ 1 ∧
    G.σ 1 * G.b' j = G.a j * G.σ 1 ∧ G.σ 1 * G.a' j = G.b j * G.σ 1 ∧ G.σ 1 * G.b j = G.a' j * G.σ 1 :=
  (matrix_linear_le_lem_378 G hD).TensorLiouvilleStruct26 hP j _ (by rw [ConvexMeasureNs1070.σ, sum_eq_lem_8 G (matrix_linear_le_lem_378 G hD)])

theorem matrix_linear_eq_lem_2144 [FiniteDimensional ℂ V] (hP : TensorLiouvilleStruct28) (hD : IsSumEqZeroPred20) (j : Fin n) (u v : V) :
    G.q (G.a j u) (G.σ 1 v) = G.q u (G.σ 1 (G.a' j v)) ∧ G.q (G.a' j u) (G.σ 1 v) = G.q u (G.σ 1 (G.a j v)) ∧
    G.q (G.b j u) (G.σ 1 v) = G.q u (G.σ 1 (G.b' j v)) ∧ G.q (G.b' j u) (G.σ 1 v) = G.q u (G.σ 1 (G.b j v)) := by
  obtain ⟨s1, s2, witt_subspace_eq_lem_2272, witt_subspace_eq_lem_3180⟩ := matrix_linear_eq_lem_3318 G hP hD j
  have witt_subspace_eq_lem_336 : G.IsConvexMeasureEqPred38 (G.a j) (G.b j) := fun u v => G.polynomial_rings_eq_lem_5644 _ u v
  have core_arithmetic_exists_lem_182 : G.IsConvexMeasureEqPred38 (G.a' j) (G.b' j) := ((hD n V G).1 0 (Pi.single j 1)).2.2.1
  refine ⟨(witt_subspace_eq_lem_336 _ _).trans ?_, (core_arithmetic_exists_lem_182 _ _).trans ?_, (matrix_linear_eq_lem_11288 G witt_subspace_eq_lem_336 _ _).trans ?_, (matrix_linear_eq_lem_11288 G core_arithmetic_exists_lem_182 _ _).trans ?_⟩
  · exact congrArg (fun f : V →L[ℂ] V => G.q u (f v)) witt_subspace_eq_lem_2272.symm
  · exact congrArg (fun f : V →L[ℂ] V => G.q u (f v)) s1.symm
  · exact congrArg (fun f : V →L[ℂ] V => G.q u (f v)) s2.symm
  · exact congrArg (fun f : V →L[ℂ] V => G.q u (f v)) witt_subspace_eq_lem_3180.symm

theorem matrix_linear_eq_lem_8486 [FiniteDimensional ℂ V] (hP : TensorLiouvilleStruct28) (hL : IsDetNeZeroPred2) {g : CoreArithmeticNs1920 n} (hg : g.PosDef) : G.σ g G.top = G.top := by
  have h := (hL n V G g hg).2.2.2.2.2.2.1
  have := ((hP (V →L[ℂ] V) n (G.T g)).2.2.2 V
    (AlgHom.ofLinearMap (ContinuousLinearMap.coeLM ℂ) rfl fun _ _ => rfl) 0 G.top (Nat.zero_le n)
      (h.trans (by simp [coreArithmeticDef_22]))).2
  rw [pow_zero, one_smul] at this
  exact this

theorem matrix_linear_lt_lem_104 [FiniteDimensional ℂ V] (hP : TensorLiouvilleStruct28) (hD : IsSumEqZeroPred20) (hL : IsDetNeZeroPred2) (u : V) (hu : u ≠ 0) :
    0 < (G.q u (G.σ 1 u)).re := by
  have c := matrix_linear_le_lem_378 G hD
  have ad := matrix_linear_eq_lem_2144 G hP hD
  refine combinatorics_graph_lt_lem_374 (Sum.elim G.a G.b') (Sum.elim G.a' G.b) (fun u => G.q u ∘L G.σ 1) ?_ ?_ ?_ ?_ ?_ ?_ u hu
  · rintro (i | i) (k | k)
    · exact c.matrix_linear_eq_lem_2192 i k
    · exact c.sum_ne_zero_lem_32 i k
    · exact (add_comm _ _).trans (c.sum_ne_zero_lem_32 k i)
    · exact c.prop_fld_1384 i k
  · rintro (i | i)
    · exact (c.aa' i i).trans (by rw [matrixDef_2, if_pos rfl, one_smul])
    · exact ((add_comm _ _).trans (c.prop_fld_1236 i i)).trans (by rw [matrixDef_2, if_pos rfl, one_smul])
  · rintro (i | i) (k | k) hik
    · exact (c.aa' i k).trans (by rw [matrixDef_2, if_neg fun e => hik (congrArg _ e), zero_smul])
    · exact c.matrixLinearDef_184 i k
    · exact (add_comm _ _).trans (c.prop_fld_1874 k i)
    · exact ((add_comm _ _).trans (c.prop_fld_1236 k i)).trans (by rw [matrixDef_2, if_neg fun e => hik (congrArg _ e.symm), zero_smul])
  · rintro (i | i) u v
    · exact (ad i u v).1
    · exact (ad i u v).2.2.2
  · rintro (i | i) u v
    · exact (ad i u v).2.1
    · exact (ad i u v).2.2.1
  · intro u hu h
    obtain ⟨s, rfl⟩ := (hD n V G).2.2.2.2.2.2.2.2.2.2.2.1 u fun j => ⟨h (.inl j), h (.inr j)⟩
    have hs : s ≠ 0 := fun e => hu (by rw [e, zero_smul])
    have core_arithmetic_eq_lem_856 : G.q G.top G.top = 1 := G.convex_measure_eq_lem_2000
    show 0 < (G.q (s • G.top) (G.σ 1 (s • G.top))).re
    rw [map_smul (G.σ 1), matrix_linear_eq_lem_8486 G hP hL Matrix.PosDef.one, map_smul (G.q (s • G.top)), map_smulₛₗ G.q, ContinuousLinearMap.smul_apply, core_arithmetic_eq_lem_856,
      smul_eq_mul, smul_eq_mul, mul_one, Complex.mul_conj, ofReal_re]
    exact normSq_pos.2 hs

end ProjectiveVarieties.CoreArithmeticNs3214.CoreArithmeticNs2394

namespace ProjectiveVarieties.CoreArithmeticNs3214
open CoreArithmeticNs2394

theorem matrix_linear_eq_lem_7836 : TensorLiouvilleStruct28 → IsDetNormNeZeroPred → IsContDetNormEqPred → IsSumEqZeroPred20 → IsDetNeZeroPred2 → IsConvexMeasureNeZeroPred8 := by
  intro hP h_step_hyp_9506 hΓ hD hL n V _ _ _ G g hg
  obtain ⟨sl, c1, c2, -, matrixLinearDef_828, h_step_hyp_50188, -, -⟩ := hL n V G g hg
  obtain ⟨-, -, A, A', abelianHeightsDef_64, -, core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850, dA, eg⟩ := (h_step_hyp_9506 n).2.1 g hg
  obtain ⟨h_mem_hyp_2934, h_step_hyp_49720, -, -, h_step_hyp_58834, -⟩ := hΓ n V G
  obtain ⟨-, -, -, deriv_norm_integral_le_lem_2, coreArithmeticDef_782, -, -, h_step_hyp_17726, -⟩ := hD n V G
  obtain ⟨-, -, idealDef_218, h_step_hyp_50788, h_ne_hyp_80⟩ := (hL n V G 1 Matrix.PosDef.one).2.2.2.2.2.2.2 A abelianHeightsDef_64 dA.ne'
  rw [← eg] at idealDef_218 h_step_hyp_50788 h_ne_hyp_80
  have inv : G.Γ A * G.Γ A' = 1 := by rw [← h_step_hyp_49720, core_arithmetic_le_lem_2850, h_mem_hyp_2934]
  have nN : G.Γ A * G.N = G.N * G.Γ A := by
    have : MatrixLinearNs1444 n ∘L A = A ∘L MatrixLinearNs1444 n := ContinuousLinearMap.ext fun y => (abelianHeightsDef_64 y).symm
    rw [coreArithmeticDef_782, mul_smul_comm, smul_mul_assoc, (deriv_norm_integral_le_lem_2 A _ _ this).1]
  have matrix_linear_mem_lem_2576 : G.T g * G.Γ A = G.Γ A * G.T 1 := by
    simp only [ConvexMeasureNs1070.T, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, nN, idealDef_218, h_step_hyp_50788]
  have g1 : IsTensorLiouvilleEqZeroPred2 n (G.T 1) := by
    rw [sum_eq_lem_8 G (matrix_linear_le_lem_378 G hD)]
    exact (matrix_linear_le_lem_378 G hD).matrixLinearDef_1292
  have matrixLinearDef_1292 : IsTensorLiouvilleEqZeroPred2 n (G.T g) := by
    unfold IsTensorLiouvilleEqZeroPred2 at g1 ⊢
    have := poly_abs_eq_lem_2 matrix_linear_mem_lem_2576 (Lagrange.nodal (Finset.range (n + 1)) (coreArithmeticDef_22 n))
    rw [g1, mul_zero] at this
    rw [← mul_one (Polynomial.aeval (G.T g) _), ← inv, ← mul_assoc, this, zero_mul]
  refine ⟨matrixLinearDef_1292, ?_, fun u hu => ?_, combinatorics_graph_eq_lem_2206 hP sl c1 c2 matrixLinearDef_1292, ?_⟩
  · refine ((hP _ n (G.T g)).2.1 G.IsConvexMeasureEqPred38 (G.T g) (fun u v => rfl) (fun u v => ?_) (fun x x' y y' hx hy => ⟨fun u v => ?_, fun u v => ?_⟩)
      fun c x x' hx u v => ?_).2
    · have e1 := h_step_hyp_17726 u v
      have e2 : G.q (G.L g u) v = -G.q u (G.L g v) := (matrixLinearDef_828 u v).trans (map_neg (G.q u) (G.L g v))
      have matrix_linear_eq_lem_9940 : G.q (G.Λ g u) v = -G.q u (G.Λ g v) := (h_step_hyp_50188 u v).trans (map_neg (G.q u) (G.Λ g v))
      show G.q (G.N u + I • (G.L g u - G.Λ g u)) v = G.q u (G.N v + I • (G.L g v - G.Λ g v))
      rw [map_add G.q, map_smulₛₗ G.q, map_sub G.q, map_add (G.q u), map_smul (G.q u), map_sub (G.q u), conj_I,
        ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply, e1, e2, matrix_linear_eq_lem_9940,
        smul_eq_mul, smul_eq_mul]
      ring
    · show G.q (x u + y u) v = G.q u (x' v + y' v)
      rw [map_add G.q, map_add (G.q u), ContinuousLinearMap.add_apply, hx, hy]
    · exact (hx (y u) v).trans (hy u (x' v))
    · show G.q ((c : ℂ) • x u) v = G.q u ((c : ℂ) • x' v)
      rw [map_smulₛₗ G.q, map_smul (G.q u), ContinuousLinearMap.smul_apply, conj_ofReal, hx]
  · have norm_sum_le_lem_4 : G.Γ A (G.Γ A' u) = u := congrArg (fun f : V →L[ℂ] V => f u) inv
    have hu' : G.Γ A' u ≠ 0 := fun e => hu (by rw [← norm_sum_le_lem_4, e, map_zero])
    have sum_eq_lem_1098 : G.Γ A (G.σ 1 (G.Γ A' u)) = G.σ g (G.Γ A (G.Γ A' u)) := congrArg (fun f : V →L[ℂ] V => f (G.Γ A' u)) h_ne_hyp_80
    have := h_step_hyp_58834 A (G.Γ A' u) (G.σ 1 (G.Γ A' u))
    rw [sum_eq_lem_1098, norm_sum_le_lem_4] at this
    rw [this, re_ofReal_mul]
    exact mul_pos dA (matrix_linear_lt_lem_104 G hP hD hL _ hu')
  · have : G.T g * G.N = G.N * G.T g := ((Commute.refl G.N).add_right ((c1.sub_right c2).smul_right I)).symm.eq
    exact ((hP _ n (G.T g)).1 _ _ this).2.symm

end ProjectiveVarieties.CoreArithmeticNs3214
