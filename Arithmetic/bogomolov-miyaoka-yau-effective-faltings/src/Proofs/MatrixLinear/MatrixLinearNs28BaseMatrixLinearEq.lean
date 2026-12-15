import Proofs.MatrixLinear.MatrixLinearNs28SumEq2202
import Proofs.CoreArithmetic.LinearRecurrenceNs8CoreArithmeticEqPart3
import Proofs.MatrixLinear.CoreArithmeticNs3662LocalMatrixLinearEqPart2
import Proofs.CoreArithmetic.CoreArithmeticNs3662CoreArithmeticNePart4

noncomputable section

namespace Arithmetic2.Parshin.AbelianHeightsNs112.MatrixLinearNs28

open Module CoreArithmeticNs3662 LinearRecurrenceNs8 CoreArithmeticNs48 Data2 DynamicalSetting Filter

variable {g s M N : ℕ}

theorem AbelianHeightsNs136.matrix_linear_eq_lem_56 (core_arithmetic_eq_lem_17194 : LinearRecurrenceNs8.CoreArithmeticNs134) (matrix_linear_le_lem_368 : ArtinGaloisStruct340) {K : Type} [Field K] (z : AbelianHeightsNs136 K g s M) :
    MatrixLinearRingNs2 ⊤ (fun τ => (z.map τ.φ).logDef_28 τ.v) ∧ MatrixLinearRingNs2 ⊤ (fun τ => (z.map τ.φ).logDef_44 τ.v) ∧
      MatrixLinearRingNs2 ⊤ fun τ => (z.map τ.φ).IsArtinGaloisLtPred2 τ.v := by
  have al := core_arithmetic_eq_lem_17194.alg K ⊤
  have mvpolyPolyDef_182 := core_arithmetic_eq_lem_17194.mon K ⊤
  have tr := core_arithmetic_eq_lem_17194.trop K ⊤
  have hw (w) := (matrix_linear_le_lem_368 K ⊤).1 s M w z.b z.ξ (fun _ => trivial) fun _ => trivial
  have hc {r : ℕ} (A A' : Matrix (Fin r) (Fin M) K) (x j) : WittSubspaceNs1056 ⊤ fun τ => sumDef (A.map τ.φ) (A'.map τ.φ) x j :=
    al.det _ _ (CoreArithmeticNs3292.core_arithmetic_eq_of_matrix_lem_858 _ _ _ (fun _ _ => al.atom _ trivial) fun _ => al.atom _ trivial)
  have hu {r : ℕ} (A : Matrix (Fin r) (Fin M) K) (w x) :
      CombinatoricsGraphNs4 ⊤ fun τ => subsetEqualIndicator τ.v (A.map τ.φ) (wt τ.v (z.map τ.φ).b (z.map τ.φ).ξ w) x :=
    mvpolyPolyDef_182.inv _ (mvpolyPolyDef_182.sup _ _ fun j => mvpolyPolyDef_182.mul _ _ (mvpolyPolyDef_182.atom _ (hc A A x j)) (hw w j))
  exact ⟨tr.neg _ (tr.log _ (core_arithmetic_eq_lem_17194.mat K _ ⊤ _ (fun τ => z.V₁.map τ.φ) _ (fun _ _ => al.atom _ trivial) (hw 1)).1),
    tr.neg _ (tr.log _ (core_arithmetic_eq_lem_17194.mat K _ ⊤ _ (fun τ => z.V₂.map τ.φ) _ (fun _ _ => al.atom _ trivial) (hw 2)).1),
    tr.max _ _ tr.zero (tr.neg _ (tr.log _ (mvpolyPolyDef_182.sup _ _ fun a => mvpolyPolyDef_182.mul _ _
      (core_arithmetic_eq_lem_17194.mat K _ ⊤ _ (fun τ => (z.map τ.φ).row.submatrix a id) _ (fun _ _ => al.mul _ _ (al.sub _ _
        (al.mul _ _ (hc _ _ _ _) (hc _ _ _ _)) (al.mul _ _ (hc _ _ _ _) (hc _ _ _ _))) (hc _ _ _ _)) (hw 32)).1
      (mvpolyPolyDef_182.prod _ _ _ fun _ _ => mvpolyPolyDef_182.mul _ _ (mvpolyPolyDef_182.mul _ _ (hu _ _ _) (hu _ _ _)) (hu _ _ _)))))⟩

section Base

variable (k : ArtinGaloisNs206) (h_step_hyp_60096 : IsArtinGaloisLtPred68) (core_arithmetic_eq_lem_17194 : LinearRecurrenceNs8.CoreArithmeticNs134) (sp : CoreArithmeticNs48.CoreArithmeticNs134) (re : Regular2) (core_arithmetic_eq_lem_16174 : PointBounds) (primeDef_258 : WittSubspaceNs16)
  {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [MatrixLinearNs232 Ω F] {t : Ω} (hB : CoreArithmeticValuesNs L t)
  {D : ArtinGaloisNs2840 Ω F g s M} (h : D.MatrixLinearNs1792 N)
include k h_step_hyp_60096 core_arithmetic_eq_lem_17194 sp re core_arithmetic_eq_lem_16174 primeDef_258 hB h

theorem core_arithmetic_le_lem_1162 (β : ArtinGaloisDefsNs6 L t) : D.tensor_liouville_eq_lem_910.IsArtinGaloisLtPred2 (IsIntegralExistsPred β.1) ≤ delta L D.X β.1 := by
  have hg : 2 ≤ genus Ω F := h.genus ▸ h.two
  obtain ⟨C, hC⟩ := k.family L Ω F t hB D.X
  refine max_le (Real.sInf_nonneg ?_) (le_of_forall_pos_le_add fun η hη => ?_)
  · rintro _ ⟨S, M', hm, -, rfl⟩
    exact div_nonneg (Finset.sum_nonneg fun γ hγ =>
      ((k.model.coord L Ω F t hB D.X β S M' hm.pre γ).2.2.2 hγ).1.le) zero_le_two
  have := hB.char
  have hu : IsIntegralExistsPred β.1 (N.factorial : Ω) = 1 := by
    have := β.2.1 (N.factorial : L) (Nat.cast_ne_zero.mpr N.factorial_ne_zero)
    rw [map_natCast] at this
    simp [core_arithmetic_eq_lem_17096, this]
  have norm_sum_eq_lem_28 {w r : ℕ} (h0 : 0 < w) (h1 : w ≤ 32) (f : Fin r → F) (hf : ∀ i, f i ∈ D.X.R w 0) (a : Fin r → Ω) :
      norm_integral_eq_of_measurable_lem (IsIntegralExistsPred β.1) (val_prod_le_lem D.Q f) (wt (IsIntegralExistsPred β.1) D.tensor_liouville_eq_lem_910.b D.tensor_liouville_eq_lem_910.ξ w) a = IsAbsExistsPred188 D.X w β.1 (∑ i, a i • f i) :=
    (((core_arithmetic_eq_lem_16174 Ω F D.X s D.b h.branch N w M D.Q r f h0 (h.coreArithmeticDef_826.mono h1) h.measurableDef_6 hf).2.2 (IsIntegralExistsPred β.1)).2 (core_arithmetic_eq_lem_6932 _) hu a).symm.trans
      (h_step_hyp_60096 L Ω F t hB D.X β hg s D.b h.branch w h0 _ (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hf i)))
  obtain ⟨r, e, he, hon⟩ := (k.combinatoricsGraphDef_454 L Ω F t hB hg C 32 (by omega)).1.1 β
  obtain rfl : r = dim g 32 := by
    rw [← AbelianHeightsNs22.finrank_matrix_eq_lem hon he, ← h.genus, hC]
    exact (sp.dim Ω F D.X 32 hg).2.2 (by omega)
  obtain ⟨γ, h0, h1, h2⟩ := primeDef_258 L Ω F t hB hg C β _ e η hη he hon
  rw [AbelianHeightsStateNs.ν] at hon
  rw [hC] at he hon h1 h2
  have hmem (i) : e i ∈ D.X.R (32 : ℕ) 0 := he.le (Submodule.subset_span ⟨i, rfl⟩)
  have h3 : detProdDef (IsIntegralExistsPred β.1) (val_prod_le_lem D.Q e) (wt (IsIntegralExistsPred β.1) D.tensor_liouville_eq_lem_910.b D.tensor_liouville_eq_lem_910.ξ 32) = 1 := by
    refine ((core_arithmetic_eq_lem_17194.defect Ω _ _ (IsIntegralExistsPred β.1) _ _ (core_arithmetic_eq_lem_6932 _) fun j =>
      (h.matrix_linear_exists_lem_1278 _ core_arithmetic_eq_lem_16174 (by omega) le_rfl j).imp fun _ h => h.2).2 fun a => ?_).1
    rw [norm_sum_eq_lem_28 (by omega) le_rfl e hmem]
    exact (congrArg _ (hon a)).trans (by rw [Finset.sup_univ_eq_ciSup, NNReal.coe_iSup]; rfl)
  have h4 := h.sum_le_of_prime_lem_14 (IsIntegralExistsPred β.1) k.polynomial_rings_mem_of_has_deriv_deriv_lem re core_arithmetic_eq_lem_16174 core_arithmetic_eq_lem_17194.polynomial_rings_eq_lem_4394 (core_arithmetic_eq_lem_6932 _) (fun i => ∑ j, γ i j • e j) fun i => by
    obtain ⟨n, c, q, h5, core_arithmetic_eq_lem_23628⟩ := h2 i
    refine ⟨n, c, q, fun l => ⟨?_, (h5 l).2⟩, core_arithmetic_eq_lem_23628⟩
    obtain ⟨_, ⟨a, ha, a', ha', rfl⟩, c, hc, e⟩ := (h5 l).1
    obtain ⟨a, rfl⟩ := sum_eq_lem_2152 h.p ha.1
    obtain ⟨a', rfl⟩ := sum_eq_lem_2152 h.p ha'.1
    obtain ⟨c, rfl⟩ := sum_eq_lem_2152 h.q hc.1
    exact ⟨a, a', c, (norm_sum_eq_lem_28 (by omega) (by omega) _ (LinearRecurrenceNs4.convex_measure_mem_lem_12 h.p) a).trans_le ha.2,
      (norm_sum_eq_lem_28 (by omega) (by omega) _ (LinearRecurrenceNs4.convex_measure_mem_lem_12 h.p) a').trans_le ha'.2,
      (norm_sum_eq_lem_28 (by omega) (by omega) _ (LinearRecurrenceNs4.convex_measure_mem_lem_12 h.q) c).trans_le hc.2, e⟩
  rw [((core_arithmetic_eq_lem_16174 Ω F D.X s D.b h.branch N 32 M D.Q _ e (by omega) h.coreArithmeticDef_826 h.measurableDef_6 hmem).2.1 _ γ).1,
    ((core_arithmetic_eq_lem_17194.polynomial_rings_eq_lem_4394 Ω _ _ (val_prod_le_lem D.Q e)).2 (IsIntegralExistsPred β.1) _ fun j => (h.matrix_linear_lt_lem_62 _ core_arithmetic_eq_lem_16174 (by omega) le_rfl j).le).1, h3, mul_one] at h4
  exact (neg_le_neg (Real.log_le_log ((IsIntegralExistsPred β.1).pos h0) h4)).trans h1

theorem polynomial_rings_eq_lem_2166 (no : IsCoreArithmeticEqPred2592) (polynomial_rings_exists_lem_180 : CoreArithmeticNs56) (IsMvpolyPolyMvpolyLePred2 : IsMatrixLinearLePred128) (hs : ConvexMeasureNs18 fun β : ArtinGaloisDefsNs6 L t => D.tensor_liouville_eq_lem_910.IsArtinGaloisLtPred2 (IsIntegralExistsPred β.1)) :
    0 ≤ (4 - 5 * g : ℤ) * integrable_integral_eq_of_tendsto_lem (fun β : ArtinGaloisDefsNs6 L t => D.tensor_liouville_eq_lem_910.logDef_28 (IsIntegralExistsPred β.1)) +
      (g : ℤ) * integrable_integral_eq_of_tendsto_lem (fun β : ArtinGaloisDefsNs6 L t => D.tensor_liouville_eq_lem_910.logDef_44 (IsIntegralExistsPred β.1)) +
      (0 : ℤ) * integrable_integral_eq_of_tendsto_lem (fun β : ArtinGaloisDefsNs6 L t => D.tensor_liouville_eq_lem_910.IsArtinGaloisLtPred2 (IsIntegralExistsPred β.1)) ∧
    0 ≤ (-(2 * g + 1) : ℤ) * integrable_integral_eq_of_tendsto_lem (fun β : ArtinGaloisDefsNs6 L t => D.tensor_liouville_eq_lem_910.logDef_28 (IsIntegralExistsPred β.1)) +
      (2 * g + 1 : ℤ) * integrable_integral_eq_of_tendsto_lem (fun β : ArtinGaloisDefsNs6 L t => D.tensor_liouville_eq_lem_910.logDef_44 (IsIntegralExistsPred β.1)) +
      (1 - g : ℤ) * integrable_integral_eq_of_tendsto_lem (fun β : ArtinGaloisDefsNs6 L t => D.tensor_liouville_eq_lem_910.IsArtinGaloisLtPred2 (IsIntegralExistsPred β.1)) := by
  have hg : 2 ≤ genus Ω F := h.genus ▸ h.two
  obtain ⟨C, hC⟩ := k.family L Ω F t hB D.X
  have artin_galois_le_lem_818 := k.val_fld_1726.mean L Ω t hB
  have neg (ψ : ArtinGaloisDefsNs6 L t → ℝ) (hψ : ConvexMeasureNs18 ψ) : integrable_integral_eq_of_tendsto_lem (fun β => -ψ β) = -integrable_integral_eq_of_tendsto_lem ψ :=
    show integrable_integral_eq_of_tendsto_lem (-ψ) = _ by simpa using artin_galois_le_lem_818.val_fld_2324.smul (-1) ψ hψ
  obtain ⟨n1, polynomial_rings_not_lem_24, -⟩ := no L Ω F t hB hg C
  obtain ⟨m1, -, log_sum_prod_exists_lem⟩ := k.val_fld_3044 L Ω F t hB hg C
  obtain ⟨v1, v2⟩ := polynomial_rings_exists_lem_180 L Ω F t hB hg C s N 1 M _ D.b D.Q D.f₁ (hC ▸ h.branch) one_pos (hC ▸ h.coreArithmeticDef_826.mono (by omega))
    (hC ▸ h.measurableDef_6) (hC ▸ h.one) n1 _ fun _ => rfl
  obtain ⟨abelianHeightsDef_260, complexAnalyticDef_38⟩ := polynomial_rings_exists_lem_180 L Ω F t hB hg C s N 2 M _ D.b D.Q D.f₂ (hC ▸ h.branch) two_pos (hC ▸ h.coreArithmeticDef_826.mono (by omega))
    (hC ▸ h.measurableDef_6) (hC ▸ h.convexMeasureDef_116) (k.combinatoricsGraphDef_454 L Ω F t hB hg C 2 le_rfl).1 _ fun _ => rfl
  have e1 : integrable_integral_eq_of_tendsto_lem (fun β : ArtinGaloisDefsNs6 L t => D.tensor_liouville_eq_lem_910.logDef_28 (IsIntegralExistsPred β.1)) = C.la := by
    have := neg _ v1
    rw [v2, neg_neg, Nat.cast_one, polynomial_rings_not_lem_24, hC] at this
    exact this
  have e2 : integrable_integral_eq_of_tendsto_lem (fun β : ArtinGaloisDefsNs6 L t => D.tensor_liouville_eq_lem_910.logDef_44 (IsIntegralExistsPred β.1)) = C.la + C.matrixLinearDef_800 := by
    have := neg _ abelianHeightsDef_260
    rw [complexAnalyticDef_38, neg_neg, Nat.cast_ofNat, log_sum_prod_exists_lem 2 le_rfl, hC] at this
    exact this.trans (by push_cast; ring)
  have matrix_linear_eq_lem_9940 : integrable_integral_eq_of_tendsto_lem (fun β : ArtinGaloisDefsNs6 L t => D.tensor_liouville_eq_lem_910.IsArtinGaloisLtPred2 (IsIntegralExistsPred β.1)) ≤ C.deriv_eq_zero_lem := by
    have s1 : ConvexMeasureNs18 fun β : ArtinGaloisDefsNs6 L t => -D.tensor_liouville_eq_lem_910.IsArtinGaloisLtPred2 (IsIntegralExistsPred β.1) := artin_galois_le_lem_818.map₂ (fun a _ => -a) _ _ (by simp) hs hs
    have := artin_galois_le_lem_818.val_fld_2324.nonneg _ (artin_galois_le_lem_818.map₂ (fun a b => a + b) _ _ (by simp) m1 s1) fun β => by
      have := core_arithmetic_le_lem_1162 k h_step_hyp_60096 core_arithmetic_eq_lem_17194 sp re core_arithmetic_eq_lem_16174 primeDef_258 hB h β
      rw [← hC] at this
      exact sub_nonneg.mpr this
    have h2 := artin_galois_le_lem_818.val_fld_2324.add _ _ m1 s1
    rw [neg _ hs] at h2
    exact sub_nonneg.mp (this.trans_eq h2)
  have x := IsMvpolyPolyMvpolyLePred2 L Ω F t hB hg C
  have hg' : (2 : ℝ) ≤ g := by exact_mod_cast h.two
  have hk : C.deriv_eq_zero_lem = 12 * C.la - C.matrixLinearDef_800 := by rw [AbelianHeightsStateNs.matrixLinearDef_800]; ring
  simp only [h.genus] at x
  rw [hk] at matrix_linear_eq_lem_9940
  rw [e1, e2]
  push_cast
  exact ⟨by linarith, by nlinarith⟩

end Base

theorem matrix_linear_le_lem_1796 (cl : LinearRecurrenceNs64) (re : Regular2) (core_arithmetic_eq_lem_16174 : PointBounds) (convexMeasureDef_652 : ConvexMeasureNs1754) (matrixLinearDef_1624 : IsArtinGaloisEqPred412) (sp : CoreArithmeticNs48.CoreArithmeticNs134) (core_arithmetic_eq_lem_20546 : MatrixLinearNs758)
    {K : Type} [Field K] [Algebra ArtinGaloisStruct462 K] [MatrixLinearNs232 ArtinGaloisStruct462 K] {D : ArtinGaloisNs2840 ArtinGaloisStruct462 K g s M} (h : D.MatrixLinearNs1792 N)
    (v : AbsoluteValue ArtinGaloisStruct462 ℝ) (core_arithmetic_eq_lem_15176 : IsNonarchimedean v) {y : ℝ} (hy : CoreArithmeticNs198 g v D.X D.b N y) : y ≤ D.tensor_liouville_eq_lem_910.IsArtinGaloisLtPred2 v := by
  have pt {w r : ℕ} (h0 : 0 < w) (h1 : w ≤ 32) {f : Fin r → K} (hf : LinearRecurrenceNs4 D.X w f) (x : MatrixLinearNs1254 r M) : ∃ c,
      subsetEqualIndicator v (val_prod_le_lem D.Q f) (wt v D.tensor_liouville_eq_lem_910.b D.tensor_liouville_eq_lem_910.ξ w) x = v c ∧ ∑ i, (c • matrix_linear_eventually_lem_2 (val_prod_le_lem D.Q f) x) i • f i ∈ D.X.R w 0 ∧
        WittSubspaceLawsNs2.ArtinGaloisNs1088 v D.X D.b N w (∑ i, (c • matrix_linear_eventually_lem_2 (val_prod_le_lem D.Q f) x) i • f i) := by
    obtain ⟨c, c1, c2⟩ := poly_deriv_coeff_eq_zero_lem_2 v (val_prod_le_lem D.Q f) (h.matrix_linear_exists_lem_1278 v core_arithmetic_eq_lem_16174 h0 h1) x
    refine ⟨c, c1, core_arithmetic_mem_lem_46 hf _, fun Q hQ => ?_⟩
    by_cases hb : Q.val D.X.x ∈ Set.range D.b
    · obtain ⟨l, hl⟩ := hb
      have : ⨅ l, v (Q.val D.X.x - D.b l) = 0 := le_antisymm
        ((ciInf_le (Set.finite_range _).bddBelow l).trans (by simp [hl])) (Real.iInf_nonneg fun _ => v.nonneg _)
      simp [this, h0.ne']
    · obtain ⟨j, rfl⟩ : Q ∈ Set.range D.Q := h.measurableDef_6 ▸ ⟨hQ.1, hb, hQ.2⟩
      rw [(h.sum_eq_lem_402 cl re hf _ j).1.2]
      exact c2 j
  choose c c1 c2 using pt (by omega) (by omega) h.p
  choose c' matrix_linear_eq_lem_12938 combinatoricsGraphDef_634 using pt (by omega) (by omega) h.q
  have h1 : D.tensor_liouville_eq_lem_910.matrix_linear_mem_of_mvpoly_poly_lem_134 v ≤ (Real.exp y)⁻¹ := by
    refine Real.iSup_le (fun a => ?_) (by positivity)
    have h2 := hy (fun i => (_, _, _)) fun i => ⟨c2 (a i).1, c2 (a i).2.1, combinatoricsGraphDef_634 (a i).2.2⟩
    have h3 : (val_prod_le_lem D.Q fun i => D.deriv_dvd_lem (c (a i).1 • matrix_linear_eventually_lem_2 D.tensor_liouville_eq_lem_910.B (a i).1) (c (a i).2.1 • matrix_linear_eventually_lem_2 D.tensor_liouville_eq_lem_910.B (a i).2.1)
        (c' (a i).2.2 • matrix_linear_eventually_lem_2 D.tensor_liouville_eq_lem_910.C (a i).2.2)) =
        Matrix.diagonal (fun i => c (a i).1 * c (a i).2.1 * c' (a i).2.2) * D.tensor_liouville_eq_lem_910.row.submatrix a id := by
      ext i j
      rw [Matrix.diagonal_mul, val_prod_le_lem, Matrix.of_apply, ArtinGaloisNs2840.combinatorics_graph_eq_lem_6054]
      exact ((h.matrix_le_lem_24 cl re (a i) j).smul cl _).2
    have h4 := matrixLinearDef_1624 ArtinGaloisStruct462 K D.X s D.b h.branch N 32 M D.Q _ _ (by omega) h.coreArithmeticDef_826 h.measurableDef_6 (fun i => h.sum_mem_lem_884 re
      (c (a i).1 • matrix_linear_eventually_lem_2 D.tensor_liouville_eq_lem_910.B (a i).1) (c (a i).2.1 • matrix_linear_eventually_lem_2 D.tensor_liouville_eq_lem_910.B (a i).2.1) (c' (a i).2.2 • matrix_linear_eventually_lem_2 D.tensor_liouville_eq_lem_910.C (a i).2.2)) v
    rw [h3] at h4
    replace h4 := h4.trans (((convexMeasureDef_652 ArtinGaloisStruct462 _ _ _).2 v _ fun j => (h.matrix_linear_lt_lem_62 v core_arithmetic_eq_lem_16174 (by omega) le_rfl j).le).1 _)
    rw [← one_div, le_div_iff₀' (Real.exp_pos y)]
    refine le_of_eq_of_le (congrArg _ (Eq.trans ?_ h4.symm)) h2
    rw [Matrix.det_diagonal, map_prod, mul_comm]
    refine congrArg (· * _) (Finset.prod_congr rfl fun i _ => ?_)
    rw [map_mul, map_mul, ← c1, ← c1, ← matrix_linear_eq_lem_12938]
    rfl
  have h5 := Real.log_le_log (h.matrix_linear_lt_lem_30 v cl re core_arithmetic_eq_lem_16174 convexMeasureDef_652 sp core_arithmetic_eq_lem_20546 core_arithmetic_eq_lem_15176) h1
  rw [Real.log_inv, Real.log_exp] at h5
  exact le_max_of_le_right (by linarith)

end Arithmetic2.Parshin.AbelianHeightsNs112.MatrixLinearNs28
