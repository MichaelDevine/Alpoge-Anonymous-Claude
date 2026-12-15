import Proofs.ComplexAnalytic.ComplexAnalyticNs34CoeffTotDeg
import Proofs.ArtinGalois.MatrixLinearNs1842SumStruct60
import Proofs.ArtinGalois.RArtinGaloisLe

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.ComplexAnalyticNs34
open Filter Topology Matrix Complex MatrixLinearNs2372 OptimalSubvarieties.MatrixLinearNs1842
open MatrixLinearNs2372.MatrixLinearNs1428 (complexAnalyticDef_90 sym mvpolyPolySuppDef_10 complexAnalyticDef_36 ArtinGaloisNs2080)
open MatrixLinearNs2372.ComplexAnalyticNs108 (IsCardExistsPred94 AbelianHeightsNs314)
open MatrixLinearNs2372.ComplexAnalyticNs108.R (matrix_eq_lem_2478)
variable {g r M m G : ℕ}

def matrixLinearDef_920 (G : ℕ) : complexAnalyticDef_90 G →L[ℂ] Fin G → Fin G → ℂ := LinearMap.toContinuousLinearMap
  { toFun := fun v i j => sym v i j
    map_add' := fun v w => funext₂ fun i j => by
      simp only [sym, of_apply, Pi.add_apply]; split_ifs <;> rfl
    map_smul' := fun c v => funext₂ fun i j => by
      simp only [sym, of_apply, Pi.smul_apply]; split_ifs <;> rfl }

theorem matrix_linear_le_lem_2186 (v : complexAnalyticDef_90 G) (i j) : AnalyticAt ℂ (fun v => sym v i j) v :=
  analyticAt_pi_iff.1 (analyticAt_pi_iff.1 ((matrixLinearDef_920 G).analyticAt v) i) j

theorem det_exists_of_cont_lem {G' : ℕ} (f : Fin G' → Fin G) : Continuous fun v : complexAnalyticDef_90 G => mvpolyPolySuppDef_10 ((sym v).submatrix f f) :=
  continuous_pi fun _ => continuous_iff_continuousAt.2 fun v => (matrix_linear_le_lem_2186 v _ _).continuousAt

theorem polynomial_rings_mem_lem_434 (sqrtNormIntegralDef : ArtinGaloisNs94) (log_sum_prod_exists_lem : IsMatrixLinearIffPred122) (abelian_heights_eq_lem_2914 : IsMatrixLinearIffPred138) {γ : IsMultiplicativeSpectrumPoint (g + r)} (hγ : MatrixLinearNs1276 γ) {T} (h : T ∈ absDef_574 g r) :
    (den γ.1 T).det ≠ 0 ∧ arithmeticAction γ.1 T ∈ absDef_574 g r ∧ (∃ γ₀ : IsMultiplicativeSpectrumPoint g, tau_2 (arithmeticAction γ.1 T) = arithmeticAction γ₀.1 (tau_2 T)) ∧
      ∀ i j, (matrixLinearDef_1370 (arithmeticAction γ.1 T) i j).im = (matrixLinearDef_1370 T i j).im := by
  obtain ⟨a1, -, a2, -⟩ := log_sum_prod_exists_lem g r
  obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, -⟩ := abelian_heights_eq_lem_2914 g r
  obtain ⟨p, γ₀, -, -, e, -⟩ := a2 γ hγ
  obtain ⟨α, hα, b, c, hc, e'⟩ := ((a1 ℚ).1 _).1 p
  obtain rfl : combinatoricsGraphDef_32 γ₀.1 = α := by rw [← ((a1 ℚ).2.2 α hα b c).1, ← e', e]; rfl
  have k := (polynomial_rings_eq_lem_4406 _ h.2 (polynomial_rings_eq_lem_2610 T) _ (mvpoly_poly_eq_lem_1986 T h).2.1).2.2.2.2 _ hα b c hc
  rw [show IsConvexMeasureExistsPred2 (submatrix T _ _) _ _ = T from (mvpoly_poly_eq_lem_1986 T h).1, ← e', ← (sqrtNormIntegralDef _).1, ← (sqrtNormIntegralDef _).1] at k
  obtain ⟨c1, c2, -, matrix_linear_eq_lem_12938, -⟩ := polynomial_rings_eq_lem_4406 _ (CoreArithmeticNs4000.core_arithmetic_mem_lem_172 sqrtNormIntegralDef γ₀ h.2).1 (toR (combinatoricsGraphDef_32 γ₀.1) * polynomial_rings_eq_lem_2610 T + submoduleMatrixMatrixDef_2 b) (matrixLinearDef_1370 T + matrixMatrixDef_14 (submoduleMatrixMatrixDef_2 c +
    (2 : ℝ)⁻¹ • matrixLinearDef_962 (submoduleMatrixMatrixDef_2 b) (toR (combinatoricsGraphDef_32 γ₀.1) * polynomial_rings_eq_lem_2610 T))) ((mvpoly_poly_eq_lem_1986 T h).2.1.add (((hc.map _).add (IsSymm.smul (by
      simp [IsSymm, matrixLinearDef_962, transpose_sub, transpose_mul, Matrix.mul_assoc, neg_add_eq_sub]) _)).map _))
  rw [← k] at c1 c2 matrix_linear_eq_lem_12938
  exact ⟨by rw [polynomial_rings_eq_lem_3516 γ hγ, ← e]; exact (((sqrtNormIntegralDef g).2.1 γ₀).2 _ h.2).1, c1, ⟨γ₀, c2⟩, fun i j => by simp [matrix_linear_eq_lem_12938, matrixMatrixDef_14]⟩

theorem threeSiteGhzOrWittVar (sqrtNormIntegralDef : ArtinGaloisNs94) (core_arithmetic_eq_lem_9840 : MatrixLinearNs1428.CoreArithmeticNs820) (prop_fld_68 : MatrixLinearNs1428.CoreArithmeticNs2978) (log_sum_prod_exists_lem : IsMatrixLinearIffPred122) (abelian_heights_eq_lem_2914 : IsMatrixLinearIffPred138) (mvpoly_poly_eq_lem_1986 : WittSubspaceNs1172) {𝒯} (b : DetStruct g r M 𝒯) :
    CoreArithmeticNs466 (artin_galois_eq_lem_4852 g r M) {v | sym v ∈ absDef_574 g r} fun v => OptimalSubvarieties.co M (sym v) := by
  have matrix_linear_eq_lem_6810 : AnalyticOnNhd ℂ (fun v => OptimalSubvarieties.co M (sym v)) {v : complexAnalyticDef_90 (g + r) | sym v ∈ absDef_574 g r} := fun v core_arithmetic_eq_lem_15176 =>
    analyticAt_pi_iff.2 fun k => (((mvpoly_poly_eq_lem_1986 g r).1 _ core_arithmetic_eq_lem_15176).2.2.1 _).comp_of_eq ((matrixLinearDef_920 _).analyticAt v) rfl
  have cs := fun v => ((core_arithmetic_eq_lem_9840 (g + r)).2.1 v).1
  have IsMatrixSumEqPred2 := fun v => ((core_arithmetic_eq_lem_9840 (g + r)).2.1 v).2
  refine ⟨?_, matrix_linear_eq_lem_6810, fun v core_arithmetic_eq_lem_15176 h => ((b.off _ core_arithmetic_eq_lem_15176).2 none).elim fun c hc => hc (congrFun h _), fun γ hγ v core_arithmetic_eq_lem_15176 => ?_,
    fun v core_arithmetic_eq_lem_15176 v' hv' p => (b.sep _ core_arithmetic_eq_lem_15176 _ hv' p).imp fun γ h => ⟨h.1, (cs v').symm.trans (congrArg mvpolyPolySuppDef_10 h.2)⟩,
    fun v core_arithmetic_eq_lem_15176 w s e => (cs w).symm.trans (congrArg mvpolyPolySuppDef_10 (b.core_arithmetic_eq_lem_19028 _ core_arithmetic_eq_lem_15176 _ s (IsMatrixSumEqPred2 w) fun k => ?_)), ?_⟩
  · convert (prop_fld_68 g).1.preimage (det_exists_of_cont_lem (Fin.castAdd r)) using 1
    ext v
    simp only [Set.mem_preimage, ArtinGaloisNs2080, absDef_574, Set.mem_ofPred_eq, IsMatrixSumEqPred2, true_and, matrix_eq_lem_2478 ((IsMatrixSumEqPred2 v).submatrix _)]
  · obtain ⟨p, q⟩ := (b.mem γ).1 hγ
    obtain ⟨a1, a2, -⟩ := polynomial_rings_mem_lem_434 sqrtNormIntegralDef log_sum_prod_exists_lem abelian_heights_eq_lem_2914 p core_arithmetic_eq_lem_15176
    simp only [Set.mem_ofPred_eq, complexAnalyticDef_36, matrix_eq_lem_2478 a2.1]
    exact ⟨a1, a2, q _ core_arithmetic_eq_lem_15176⟩
  · have := (hasDerivAt_pi.1 ((matrix_linear_eq_lem_6810 v core_arithmetic_eq_lem_15176).differentiableAt.hasFDerivAt.hasLineDerivAt w) k).deriv
    simp only [show ∀ t : ℂ, sym (v + t • w) = sym v + t • sym w from fun t =>
      ((matrixLinearDef_920 _).map_add _ _).trans (congrArg _ ((matrixLinearDef_920 _).map_smul t w)), e] at this
    exact this
  · rintro v core_arithmetic_eq_lem_15176 _ ⟨s, s0, rfl⟩
    obtain ⟨⟨U, hU, h1⟩, h2⟩ := b.off _ core_arithmetic_eq_lem_15176
    choose c hc using h2
    obtain ⟨K, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320⟩ := local_compact_nhds (eventually_all.2 fun k : {k // OptimalSubvarieties.co M (sym v) k ≠ 0} =>
      (continuousAt_apply k.1 (s • OptimalSubvarieties.co M (sym v))).eventually_ne (mul_ne_zero s0 k.2))
    obtain ⟨K', a1, a2, a3⟩ := b.proper K linear_recurrence_eq_lem_320 fun x hx => ⟨⟨U, hU, Finset.prod_ne_zero_iff.2 fun c hc =>
      linear_recurrence_eq_lem_500 hx ⟨_, Finset.prod_ne_zero_iff.1 h1 c hc⟩⟩, fun o => ⟨c o, linear_recurrence_eq_lem_500 hx ⟨_, hc o⟩⟩⟩
    refine ⟨mvpolyPolySuppDef_10 '' K', Set.forall_mem_image.2 fun T hT => show sym (mvpolyPolySuppDef_10 T) ∈ _ from (matrix_eq_lem_2478 (a1 hT).1).symm ▸ a1 hT,
      a2.image (continuous_pi fun p => by unfold mvpolyPolySuppDef_10; fun_prop), mem_of_superset linear_recurrence_eq_lem_486 ?_⟩
    rintro _ hy v' hv' ⟨t, -, rfl⟩
    obtain ⟨γ, hγ, T, hT, e⟩ := a3 _ hv' t hy
    exact ⟨γ, hγ, _, ⟨T, hT, rfl⟩, by rw [complexAnalyticDef_36, matrix_eq_lem_2478 (a1 hT).1, ← e, cs]⟩

def matrixLinearDef_28 (v : Bool → complexAnalyticDef_90 (g + r)) : complexAnalyticDef_90 (SchemesCurvesNs400 g r) := mvpolyPolySuppDef_10 (zmodDef_96 (sym (v false)) (sym (v true)))

theorem complex_analytic_eq_lem_512 (core_arithmetic_eq_lem_9840 : MatrixLinearNs1428.CoreArithmeticNs820) (v : Bool → complexAnalyticDef_90 (g + r)) : sym (matrixLinearDef_28 v) = zmodDef_96 (sym (v false)) (sym (v true)) :=
  matrix_eq_lem_2478 ((IsSymm.fromBlocks ((core_arithmetic_eq_lem_9840 _).2.1 _).2 transpose_zero ((core_arithmetic_eq_lem_9840 _).2.1 _).2).submatrix _)

theorem complex_analytic_lt_lem_22 (core_arithmetic_eq_lem_9840 : MatrixLinearNs1428.CoreArithmeticNs820) (v : Bool → complexAnalyticDef_90 (g + r)) (j) : norm_abs_exists_lem_4 j (matrixLinearDef_28 v) = sym (v j) := by
  rw [norm_abs_exists_lem_4, complex_analytic_eq_lem_512 core_arithmetic_eq_lem_9840]
  ext a b
  cases j <;> simp [primeDef_258, zmodDef_96]

theorem complex_analytic_eq_lem_558 (v : Bool → complexAnalyticDef_90 (g + r)) : AnalyticAt ℂ matrixLinearDef_28 v := analyticAt_pi_iff.2 fun p => by
  have := fun j a b => (matrix_linear_le_lem_2186 (v j) a b).comp_of_eq (analyticAt_pi_iff.1 (analyticAt_id (z := v)) j) rfl
  change AnalyticAt ℂ (fun v : Bool → complexAnalyticDef_90 (g + r) => fromBlocks (sym (v false)) 0 0 (sym (v true))
    ((convex_measure_eq_lem_4402 g r g r).symm p.1.1) ((convex_measure_eq_lem_4402 g r g r).symm p.1.2)) v
  generalize (convex_measure_eq_lem_4402 g r g r).symm p.1.1 = a, (convex_measure_eq_lem_4402 g r g r).symm p.1.2 = b
  cases a <;> cases b
  exacts [this _ _ _, analyticAt_const, analyticAt_const, this _ _ _]

theorem complex_analytic_prop_lem_70 {N : ℕ} {A B : AbelianHeightsNs14 (g + r) ℤ} (h : TensorLiouvilleNs68 N (matrixLinearDef_806 A B) 1) :
    TensorLiouvilleNs68 N (artin_galois_mem_lem_1100 A) 1 ∧ TensorLiouvilleNs68 N (artin_galois_mem_lem_1100 B) 1 := by
  let e : artinGaloisDef_1040 (g + r) ⊕ artinGaloisDef_1040 (g + r) ≃ artinGaloisDef_1040 (SchemesCurvesNs400 g r) :=
    (Equiv.sumSumSumComm _ _ _ _).trans ((convex_measure_eq_lem_4402 g r g r).sumCongr (convex_measure_eq_lem_4402 g r g r))
  have k : ∀ i j, (N : ℤ) ∣ fromBlocks A 0 0 B i j - fromBlocks 1 0 0 1 i j := fun i j => by
    have : (N : ℤ) ∣ fromBlocks A 0 0 B (e.symm (e i)) (e.symm (e j)) - (1 : AbelianHeightsNs14 _ ℤ).submatrix e e i j := h _ _
    rwa [e.symm_apply_apply, e.symm_apply_apply, submatrix_one_equiv, ← fromBlocks_one] at this
  rw [← submatrix_one (α := ℤ) _ (Sum.map_injective.2 ⟨Fin.castAdd_injective g r, Fin.castAdd_injective g r⟩)]
  exact ⟨fun i j => k (.inl _) (.inl _), fun i j => k (.inr _) (.inr _)⟩

theorem matrixDef_316 (sqrtNormIntegralDef : ArtinGaloisNs94) (core_arithmetic_eq_lem_9840 : MatrixLinearNs1428.CoreArithmeticNs820) (log_sum_prod_exists_lem : IsMatrixLinearIffPred122) (abelian_heights_eq_lem_2914 : IsMatrixLinearIffPred138) (val_fld_146 : IsMatrixLinearIffPred48) {Γ : Subgroup (IsMultiplicativeSpectrumPoint (g + r))}
    (h : ∀ γ ∈ Γ, MatrixLinearNs1276 γ) : ∃ φ : (Bool → Γ) →* IsMultiplicativeSpectrumPoint (SchemesCurvesNs400 g r), Function.Injective φ ∧
      (∀ γ, (φ γ).1 = matrixLinearDef_806 (γ false).1.1 (γ true).1.1) ∧ ∀ γ (v : Bool → complexAnalyticDef_90 (g + r)), (∀ j, sym (v j) ∈ absDef_574 g r) →
        (den (φ γ).1 (sym (matrixLinearDef_28 v))).det ≠ 0 ∧ complexAnalyticDef_36 (φ γ) (matrixLinearDef_28 v) = matrixLinearDef_28 fun j => complexAnalyticDef_36 (γ j) (v j) := by
  choose δ d1 d2 d3 using fun γ : Bool → Γ => (val_fld_146 g r g r).2.1 _ _ (h _ (γ false).2) (h _ (γ true).2)
  refine ⟨MonoidHom.mk' δ fun a b => Subtype.ext ?_, fun a b e => ?_, d2, fun γ v core_arithmetic_eq_lem_15176 => ⟨?_, ?_⟩⟩
  · change _ = (δ a).1 * (δ b).1
    simp only [d2, matrixLinearDef_806, reindex_apply, submatrix_mul_equiv, fromBlocks_multiply, Matrix.mul_zero,
      Matrix.zero_mul, add_zero, zero_add]
    rfl
  · have := fromBlocks_inj.1 ((reindex _ _).injective ((d2 a).symm.trans ((congrArg Subtype.val e).trans (d2 b))))
    exact funext fun j => Subtype.ext (Subtype.ext (j.rec this.1 this.2.2.2))
  · rw [complex_analytic_eq_lem_512 core_arithmetic_eq_lem_9840]
    exact (polynomial_rings_mem_lem_434 sqrtNormIntegralDef log_sum_prod_exists_lem abelian_heights_eq_lem_2914 (d1 γ) (((val_fld_146 g r g r).1 _ _).1.2 ⟨core_arithmetic_eq_lem_15176 _, core_arithmetic_eq_lem_15176 _⟩)).1
  · have := fun j => matrix_eq_lem_2478 (polynomial_rings_mem_lem_434 sqrtNormIntegralDef log_sum_prod_exists_lem abelian_heights_eq_lem_2914 (h _ (γ j).2) (core_arithmetic_eq_lem_15176 j)).2.1.1
    simp only [complexAnalyticDef_36, complex_analytic_eq_lem_512 core_arithmetic_eq_lem_9840, MonoidHom.mk'_apply, d3 γ _ (core_arithmetic_eq_lem_15176 _) _ (core_arithmetic_eq_lem_15176 _)]
    simp only [matrixLinearDef_28, this]

theorem submodule_mem_lem_284 {𝒯} (b : DetStruct g r M 𝒯) (hT : ∀ U ∈ 𝒯, U.card = 4 ^ g) : ∃ C : ℕ, ∀ T ∈ absDef_574 g r,
    ∀ (P : tensorLiouvilleDef_74 g r M → Prop) (β : ℝ), 1 ≤ β → (∃ U ∈ 𝒯, ∀ c ∈ U, P (none, c)) → (∀ o, ∃ c, P (o, c)) →
    (∀ c, P c → ∀ c', ‖OptimalSubvarieties.co M T c'‖ ≤ Real.exp β * ‖OptimalSubvarieties.co M T c‖) → ∀ i j, |(matrixLinearDef_1370 T i j).im| ≤ C * β := by
  obtain ⟨C, H⟩ := b.submodule_mem_lem_284
  obtain ⟨k, hk⟩ := exists_nat_ge C
  refine ⟨k * 4 ^ g, fun T h P β hβ ⟨U, hU, h1⟩ h2 h3 i j => ?_⟩
  replace h3 := fun c hc => (pi_norm_le_iff_of_nonneg (by positivity)).2 (h3 c hc)
  have e := le_self_pow₀ (Real.one_le_exp (zero_le_one.trans hβ)) (show 4 ^ g ≠ 0 by positivity)
  refine (H T h U hU (Real.exp β ^ 4 ^ g) (le_trans (by linarith [Real.add_one_le_exp β]) e) ?_
    (fun o => (h2 o).elim fun c hc => (h3 _ hc).trans (mul_le_mul e (norm_le_pi_norm (fun c => OptimalSubvarieties.co M T (o, c)) c)
      (norm_nonneg _) (by positivity))) i j).trans ?_
  · rw [← hT U hU, norm_prod, ← Finset.prod_const, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun c hc => h3 _ (h1 c hc)
  · rw [Real.log_pow, Real.log_exp, Nat.cast_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_right hk (by positivity)

theorem nat_deg_exists_lem_2 {A : Matrix (Fin r) (Fin r) ℝ} (h : A.IsSymm) {b t : ℝ} (hb : ∀ i j, |A i j| ≤ b) (ht : r * b < t) :
    (A + t • (1 : Matrix (Fin r) (Fin r) ℝ)).PosDef := by
  refine .of_dotProduct_mulVec_pos (h.add (isSymm_one.smul t)) fun x hx => ?_
  have h1 : 0 < x ⬝ᵥ x := dotProduct_star_self_pos_iff.2 hx
  have h2 : -(r * b * (x ⬝ᵥ x)) ≤ x ⬝ᵥ A *ᵥ x := by
    have : -(r * b * (x ⬝ᵥ x)) = ∑ i, ∑ j, (-(b / 2) * (x i * x i) + -(b / 2) * (x j * x j)) := by
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← Finset.mul_sum, dotProduct]
      ring
    rw [this]
    simp only [dotProduct, mulVec, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    obtain ⟨a1, a2⟩ := abs_le.1 (hb i j)
    nlinarith [mul_nonneg (sub_nonneg.2 a1) (sq_nonneg (x i + x j)), mul_nonneg (sub_nonneg.2 a2) (sq_nonneg (x i - x j))]
  rw [star_trivial, add_mulVec, dotProduct_add, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]
  nlinarith [mul_pos (sub_pos.2 ht) h1]

theorem combinatoricsGraphDef {I : MatrixLinearNs1768 g r M m} {C X : ℕ} {t} {s : Fin m → ℂ} (h : Is I C X s t) (hC : 0 < C) (hz : s I.z ≠ 0) {β : ℝ}
    (hβ : 0 ≤ β) (hs : ∀ i, ‖s i‖ ≤ Real.exp β) (j : Bool) : ∃ (U : Finset (tensorLiouvilleDef_74 g r M)) (μ : ℝ), IsAbsProdExistsPred U ∧ 0 ≤ μ ∧
      (∀ c ∈ U, s (cond j I.u' I.u c) ≠ 0 ∧ -((Fintype.card (tensorLiouvilleDef_74 g r M) + 1) * β + μ / C) ≤
        Real.log ‖s (cond j I.u' I.u c)‖ + μ * (suppCoeffDef c.1 ⬝ᵥ suppCoeffDef c.1 : ℚ) ∧ -((Fintype.card (tensorLiouvilleDef_74 g r M) + 1) * β +
          X * |Real.log ‖s I.z‖|) ≤ Real.log ‖s (cond j I.u' I.u c)‖) ∧ ∀ c, s (cond j I.u' I.u c) ≠ 0 →
      Real.log ‖s (cond j I.u' I.u c)‖ + μ * (suppCoeffDef c.1 ⬝ᵥ suppCoeffDef c.1 : ℚ) ≤ (Fintype.card (tensorLiouvilleDef_74 g r M) + 1) * β + μ / C := by
  classical
  have l : ∀ i, s i ≠ 0 → Real.log ‖s i‖ ≤ β := fun i h => (Real.log_le_iff_le_exp (norm_pos_iff.2 h)).2 (hs i)
  have lm : ∀ {a b : ℂ}, a ≠ 0 → b ≠ 0 → Real.log ‖a * b‖ = Real.log ‖a‖ + Real.log ‖b‖ := fun a b => by
    rw [norm_mul, Real.log_mul (norm_ne_zero_iff.2 a) (norm_ne_zero_iff.2 b)]
  have K := mul_nonneg (Fintype.card (tensorLiouvilleDef_74 g r M)).cast_nonneg hβ
  have K' := mul_nonneg X.cast_nonneg (abs_nonneg (Real.log ‖s I.z‖))
  obtain ⟨U, c₁⟩ | ⟨Z, a, c₁⟩ := t
  · obtain ⟨i, e⟩ : ∃ i, s i * ∏ c ∈ U, s (cond j I.u' I.u c) = 1 := j.rec ⟨_, h.2.1⟩ ⟨_, h.2.2.1⟩
    have n := Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul_eq_one e)
    refine ⟨U, 0, h.1, le_rfl, fun c hc => ⟨n c hc, ?_⟩, fun c hc => by linarith [l _ hc, zero_div (C : ℝ)]⟩
    have e1 := lm (left_ne_zero_of_mul_eq_one e) (right_ne_zero_of_mul_eq_one e)
    rw [e, norm_one, Real.log_one, norm_prod, Real.log_prod fun c hc => norm_ne_zero_iff.2 (n c hc),
      ← Finset.add_sum_erase _ _ hc] at e1
    have e2 := ((Finset.sum_le_card_nsmul (U.erase c) _ _ fun c hc => l _ (n c (Finset.mem_of_mem_erase hc))).trans
      (nsmul_le_nsmul_left hβ (Finset.card_le_univ _))).trans_eq (nsmul_eq_mul _ _)
    constructor <;> linarith [l _ (left_ne_zero_of_mul_eq_one e), zero_div (C : ℝ)]
  · obtain ⟨-, h1, hX, -, h2, h3, h4, ⟨U, h5, core_arithmetic_eq_lem_23628⟩, -, N, h7⟩ := h
    simp only [show ∀ c, s (cond j I.u' I.u c) = s (I.u c) from fun c => j.rec rfl (h2 c)]
    have a1 : (1 : ℝ) ≤ a (none, c₁) := Nat.one_le_cast.2 h1
    have k : ∀ c ∉ Z, s (I.u c) ≠ 0 ∧ |a (none, c₁) * Real.log ‖s (I.u c)‖ - a c * Real.log ‖s I.z‖| ≤ β :=
      fun c hc => by
        obtain ⟨e1, e2⟩ := h4 c hc
        have n1 := left_ne_zero_of_mul_eq_one e2
        have polynomial_rings_not_lem_24 := right_ne_zero_of_mul_eq_one e2
        have matrix_linear_eq_lem_9940 := lm (pow_ne_zero (a c) hz) n1
        have matrix_linear_eq_lem_662 := lm n1 polynomial_rings_not_lem_24
        rw [← e1, norm_pow, norm_pow, Real.log_pow, Real.log_pow] at matrix_linear_eq_lem_9940
        rw [e2, norm_one, Real.log_one] at matrix_linear_eq_lem_662
        exact ⟨ne_zero_pow h1.ne' (e1 ▸ mul_ne_zero (pow_ne_zero _ hz) n1),
          abs_le.2 ⟨by linarith [l _ polynomial_rings_not_lem_24], by linarith [l _ n1]⟩⟩
    have d := fun c (hc : c ∈ U) => Finset.disjoint_left.1 core_arithmetic_eq_lem_23628 hc
    obtain z | z := le_total 0 (Real.log ‖s I.z‖)
    · refine ⟨U, 0, h5, le_rfl, fun c hc => ⟨(k c (d c hc)).1, ?_⟩, fun c hc => by linarith [l _ hc, zero_div (C : ℝ)]⟩
      have := le_of_mul_le_mul_left (a := (a (none, c₁) : ℝ)) (b := -β) (c := Real.log ‖s (I.u c)‖) (by
        nlinarith [(abs_le.1 (k c (d c hc)).2).1, mul_nonneg (a c).cast_nonneg z]) (by linarith)
      constructor <;> linarith [zero_div (C : ℝ)]
    · have C0 : (0 : ℝ) < C := Nat.cast_pos.2 hC
      have k' : ∀ c ∉ Z, |Real.log ‖s (I.u c)‖ + N * -Real.log ‖s I.z‖ * (suppCoeffDef c.1 ⬝ᵥ suppCoeffDef c.1 : ℚ)| ≤
          β + N * -Real.log ‖s I.z‖ / C := fun c hc => by
        have e : |(a c : ℝ) - N * a (none, c₁) * (suppCoeffDef c.1 ⬝ᵥ suppCoeffDef c.1 : ℚ)| ≤ N / C :=
          (le_div_iff₀' C0).2 (by exact_mod_cast h7 c hc)
        refine (le_mul_of_one_le_left (abs_nonneg _) (a1.trans (le_abs_self _))).trans ?_
        refine le_trans (le_of_eq ?_) ((abs_add_le _ _).trans (add_le_add (k c hc).2 (((abs_mul _ _).trans_le
          (mul_le_mul_of_nonneg_right e (abs_nonneg _))).trans_eq (by rw [abs_of_nonpos z, div_mul_eq_mul_div]))))
        rw [← abs_mul]
        congr 1
        ring
      exact ⟨U, _, h5, mul_nonneg N.cast_nonneg (neg_nonneg.2 z), fun c hc => ⟨(k c (d c hc)).1, by
        linarith [(abs_le.1 (k' c (d c hc))).1], le_trans (by linarith) (le_of_mul_le_mul_left
          (a := (a (none, c₁) : ℝ)) (b := -(β + X * |Real.log ‖s I.z‖|)) (by
            have := mul_le_mul_of_nonpos_right (Nat.cast_le.2 (hX c)) z
            have := mul_nonneg (sub_nonneg.2 a1) (add_nonneg hβ K')
            rw [abs_of_nonpos z] at this ⊢
            linarith [(abs_le.1 (k c (d c hc)).2).1]) (by linarith))⟩, fun c hc => by linarith [(abs_le.1 (k' c fun h => hc (h3 c h))).2]⟩

theorem IsPolynomialRingsLePred (abelian_heights_eq_lem_2914 : IsMatrixLinearIffPred138) (mvpoly_poly_eq_lem_1986 : WittSubspaceNs1172) {𝒯} (b : DetStruct g r M 𝒯) (hT : ∀ U, U ∈ 𝒯 ↔ IsCardExistsPred94 U) : ∃ C C' : ℕ, 0 < C ∧
    ∀ (I : MatrixLinearNs1768 g r M m) X t (s : Fin m → ℂ) (β t' : ℝ) (j : Bool) c₀, ∀ T ∈ absDef_574 g r, Is I C X s t → s I.z ≠ 0 → 1 ≤ β →
      (∀ i, ‖s i‖ ≤ Real.exp β) → OptimalSubvarieties.co M T c₀ ≠ 0 → F.linear_recurrence_le_lem (OptimalSubvarieties.co M) c₀ T = s ∘ cond j I.u' I.u → C' * β ≤ t' →
      ((matrixLinearDef_1370 T).map im + t' • (1 : Matrix (Fin r) (Fin r) ℝ)).PosDef := by
  obtain ⟨C, H⟩ := submodule_mem_lem_284 b fun U hU => ((hT U).1 hU).1
  refine ⟨8 * (r * C) + 1, 2 * (r * C) * (Fintype.card (tensorLiouvilleDef_74 g r M) + 1) + 1, Nat.succ_pos _,
    fun I X t s β t' j c₀ T h hI hz hβ hs h0 e ht => ?_⟩
  obtain ⟨U, μ, ⟨⟨U₀, u1, core_arithmetic_eq_lem_20322⟩, wittMvpolyPolyDef_84⟩, hμ, u4, h_lt_hyp_1872⟩ := combinatoricsGraphDef hI (Nat.succ_pos _) hz (zero_le_one.trans hβ) hs j
  have IsMatrixSumEqPred2 := ((abelian_heights_eq_lem_2914 g r).1 T h).2.1.add (isSymm_one.smul (-(Complex.I * (μ / Real.pi : ℝ))))
  obtain ⟨a1, a2, a3, polynomial_rings_le_lem_1128, -⟩ := (abelian_heights_eq_lem_2914 g r).2.1 (tau_2 T) h.2 (polynomial_rings_eq_lem_2610 T) _ IsMatrixSumEqPred2
  generalize IsConvexMeasureExistsPred2 _ _ _ = T' at a1 a2 a3 polynomial_rings_le_lem_1128
  have n : ∀ c, ‖OptimalSubvarieties.co M T' c‖ = ‖OptimalSubvarieties.co M T c₀‖ * (‖s (cond j I.u' I.u c)‖ *
      Real.exp (μ * (suppCoeffDef c.1 ⬝ᵥ suppCoeffDef c.1 : ℚ))) := fun c => by
    rw [← mul_assoc, ← norm_mul, ← show _ = s (cond j I.u' I.u c) from congrFun e c, F.linear_recurrence_le_lem, mul_div_cancel₀ _ h0,
      (((mvpoly_poly_eq_lem_1986 g r).1 T h).2.2.2 M c).1, (((mvpoly_poly_eq_lem_1986 g r).1 T' a1).2.2.2 M c).1, a2, a3, polynomial_rings_le_lem_1128, add_mulVec, dotProduct_add,
      add_div, CoreArithmeticNs4000.artin_galois_eq_lem_10166, ← mul_assoc, norm_mul, CoreArithmeticNs4000.exp_norm_eq_lem_4, smul_mulVec, one_mulVec, dotProduct_smul,
      show (fun j => (suppCoeffDef c.1 j : ℂ)) ⬝ᵥ (fun j => (suppCoeffDef c.1 j : ℂ)) = (((suppCoeffDef c.1 ⬝ᵥ suppCoeffDef c.1 : ℚ) : ℝ) : ℂ) by
        simp [dotProduct]]
    congr 2
    simp only [smul_eq_mul, neg_mul, mul_assoc, ← ofReal_mul, div_ofNat_im, neg_im, I_mul_im, ofReal_re]
    field_simp
  obtain ⟨γ, hγ⟩ : ∃ γ, (Fintype.card (tensorLiouvilleDef_74 g r M) + 1) * β + μ / (8 * (r * C) + 1 : ℕ) = γ := ⟨_, rfl⟩
  have q : 0 ≤ μ / (8 * (r * C) + 1 : ℕ) := by positivity
  have K := mul_nonneg (Fintype.card (tensorLiouvilleDef_74 g r M)).cast_nonneg (zero_le_one.trans hβ)
  have := nat_deg_exists_lem_2 (IsMatrixSumEqPred2.map im) (t := μ / Real.pi + t') (polynomial_rings_le_lem_1128 ▸ H T' a1 (· ∈ U) (γ + γ) (by linarith) ⟨U₀, (hT _).2 u1, core_arithmetic_eq_lem_20322⟩ wittMvpolyPolyDef_84
    fun c hc c' => by
      rw [n, n, mul_left_comm (Real.exp _)]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      by_cases h' : s (cond j I.u' I.u c') = 0
      · rw [h', norm_zero, zero_mul]; positivity
      rw [← Real.exp_log (norm_pos_iff.2 h'), ← Real.exp_log (norm_pos_iff.2 (u4 c hc).1)]
      simp only [← Real.exp_add, Real.exp_le_exp]
      linarith [(u4 c hc).2.1, h_lt_hyp_1872 c' h']) (by
      have witt_subspace_eq_lem_336 : μ / 4 ≤ μ / Real.pi := div_le_div_of_nonneg_left hμ Real.pi_pos Real.pi_le_four
      have core_arithmetic_exists_lem_182 := mul_div_cancel₀ μ (show ((8 * (r * C) + 1 : ℕ) : ℝ) ≠ 0 by positivity)
      rw [← hγ]
      generalize μ / (8 * (r * C) + 1 : ℕ) = y at q core_arithmetic_exists_lem_182
      push_cast at ht core_arithmetic_exists_lem_182
      linarith)
  convert this using 1
  ext a b
  simp only [Matrix.add_apply, map_apply, Matrix.smul_apply, one_apply, add_im]
  split_ifs <;> simp [-ofReal_div]

theorem both {𝒯} (b : DetStruct g r M 𝒯) (hT : ∀ U, U ∈ 𝒯 ↔ IsCardExistsPred94 U) : ∃ C' : ℝ,
    ∀ (I : MatrixLinearNs1768 g r M m) C X t (s : Fin m → ℂ) (β β' : ℝ) (j : Bool) c₀, ∀ T ∈ absDef_574 g r, Is I C X s t → 0 < C →
      s I.z ≠ 0 → 1 ≤ β → (∀ i, ‖s i‖ ≤ Real.exp β) → OptimalSubvarieties.co M T c₀ ≠ 0 →
      F.linear_recurrence_le_lem (OptimalSubvarieties.co M) c₀ T = s ∘ cond j I.u' I.u → |Real.log ‖s I.z‖| ≤ β' →
      ∀ i i', |(matrixLinearDef_1370 T i i').im| ≤ C' * (β + X * β') := by
  obtain ⟨C', H⟩ := submodule_mem_lem_284 b fun U hU => ((hT U).1 hU).1
  refine ⟨C' * (Fintype.card (tensorLiouvilleDef_74 g r M) + 2), fun I C X t s β β' j c₀ T h hI hC hz hβ hs h0 e hl => ?_⟩
  obtain ⟨U, μ, ⟨⟨U₀, u1, core_arithmetic_eq_lem_20322⟩, wittMvpolyPolyDef_84⟩, -, u4, -⟩ := combinatoricsGraphDef hI hC hz (zero_le_one.trans hβ) hs j
  have n : ∀ c, ‖OptimalSubvarieties.co M T c‖ = ‖OptimalSubvarieties.co M T c₀‖ * ‖s (cond j I.u' I.u c)‖ := fun c => by
    rw [← norm_mul, ← show _ = s (cond j I.u' I.u c) from congrFun e c, F.linear_recurrence_le_lem, mul_div_cancel₀ _ h0]
  have K := mul_nonneg (Fintype.card (tensorLiouvilleDef_74 g r M)).cast_nonneg (zero_le_one.trans hβ)
  have K1 := mul_le_mul_of_nonneg_left hl X.cast_nonneg
  have K2 := mul_nonneg X.cast_nonneg ((abs_nonneg _).trans hl)
  have PolynomialRingsNs1298 := mul_nonneg (Fintype.card (tensorLiouvilleDef_74 g r M)).cast_nonneg K2
  rw [mul_assoc]
  refine H T h (· ∈ U) _ (by linarith) ⟨U₀, (hT _).2 u1, core_arithmetic_eq_lem_20322⟩ wittMvpolyPolyDef_84 fun c hc c' => ?_
  rw [n c, n c', mul_left_comm (Real.exp _), ← Real.exp_log (norm_pos_iff.2 (u4 c hc).1), ← Real.exp_add]
  exact mul_le_mul_of_nonneg_left ((hs _).trans (Real.exp_le_exp.2 (by linarith [(u4 c hc).2.2])))
    (norm_nonneg _)

end OptimalSubvarieties.ComplexAnalyticNs34
