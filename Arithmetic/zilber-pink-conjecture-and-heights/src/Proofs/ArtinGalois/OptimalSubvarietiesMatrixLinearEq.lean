import Proofs.TensorLiouville.OptimalSubvarietiesPolynomialRingsMem

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties
open Matrix Complex MatrixLinearNs2372 Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MvPolynomial

namespace N
theorem matrix_linear_eq_lem_3008 {κ : Type} {x y : κ → ℂ} (h : ConvexMeasureNs1122 x y) : ConvexMeasureNs1122 y x :=
  let ⟨s, a, b⟩ := h
  ⟨s⁻¹, inv_ne_zero a, by rw [b, inv_smul_smul₀ a]⟩
theorem artin_galois_subset_lem_16 {A : Type} {X W : Set A} {𝓕 : Set (A → ℂ)} (h : F.Closed2 X 𝓕 W) : W ⊆ X :=
  let ⟨_, _, e⟩ := h
  e ▸ Set.sep_subset _ _
theorem witt_subspace_mem_lem_272 {A κ : Type} {X W : Set A} {θ : A → κ → ℂ} {K : Set ℂ} (h : F.Closed2 X (F.IsMvpolyPolyCoeffExistsPred32 θ K) W) {a b : A}
    (ha : a ∈ W) (hb : b ∈ X) (e : ConvexMeasureNs1122 (θ a) (θ b)) : b ∈ W := by
  obtain ⟨T, hT, rfl⟩ := h
  exact ⟨hb, fun f hf => (convex_measure_eq_zero_lem_1000 (hT hf) e).2 (ha.2 f hf)⟩

theorem analytic_exists_lem_6 {κ : Type} {f : ℂ → κ → ℂ} (h : ComplexAnalyticNs154 f) (i : κ) : AnalyticOnNhd ℂ (f · i) (ball 0 1) :=
  (h i).analyticOnNhd isOpen_ball
theorem mvpoly_poly_tot_deg_exists_lem_30 {κ : Type} {f : ℂ → κ → ℂ} (h : ComplexAnalyticNs154 f) (P : MvPolynomial κ ℂ) :
    AnalyticOnNhd ℂ (fun t => eval (f t) P) (ball 0 1) := fun t ht => AnalyticAt.aeval_mvPolynomial (analytic_exists_lem_6 h · t ht) P
theorem submoduleSubmoduleDef {P : ℂ → Prop} (h : ∀ᶠ t in 𝓝 0, P t) : ∃ ρ : ℂ, (∀ t ∈ ball (0 : ℂ) 1, P (ρ * t) ∧ ρ * t ∈ ball (0 : ℂ) 1) ∧
    ∀ Q : ℂ → Prop, (∀ t ∈ ball (0 : ℂ) 1, Q (ρ * t)) → ∀ᶠ t in 𝓝 0, Q t := by
  obtain ⟨ε, e0, he⟩ := Metric.eventually_nhds_iff_ball.1 (h.and (ball_mem_nhds 0 one_pos))
  refine ⟨ε, fun t ht => he _ (by simpa [abs_of_pos e0, e0] using ht), fun Q hQ => Metric.eventually_nhds_iff_ball.2
    ⟨ε, e0, fun t ht => ?_⟩⟩
  rw [← mul_div_cancel₀ t (ofReal_ne_zero.2 e0.ne')]
  exact hQ _ (by simpa [abs_of_pos e0, div_lt_one e0] using ht)
theorem matrix_linear_prop_lem_2336 {κ : Type} {f : ℂ → κ → ℂ} (h : ComplexAnalyticNs154 f) {ρ : ℂ} (hρ : ∀ t ∈ ball (0 : ℂ) 1, ρ * t ∈ ball (0 : ℂ) 1) :
    ComplexAnalyticNs154 fun t => f (ρ * t) := fun i => (h i).comp (by fun_prop) hρ
theorem analytic_eq_lem_24 {T : ℂ → ArtinGaloisNs1088 (g + r)} (h : IsTensorLiouvilleMemPred8 T) :
    AnalyticOnNhd ℂ (fun t i j => T t i j) (ball 0 1) := fun t ht =>
  analyticAt_pi_iff.2 fun i => analyticAt_pi_iff.2 fun j => analytic_exists_lem_6 h.1 (i, j) t ht
theorem artin_galois_eq_lem_3802 (b : IsFinrankExistsPred178) {T : ℂ → ArtinGaloisNs1088 (g + r)} (h : IsTensorLiouvilleMemPred8 T) (M : ℕ) : ComplexAnalyticNs154 fun t => co M (T t) := fun _ t ht =>
  ((((b.hB1 g r).1 _ (h.2 t ht)).2.2.1 _).comp_of_eq (analytic_eq_lem_24 h t ht) rfl).differentiableAt.differentiableWithinAt
theorem artin_galois_iff_lem_696 {κ κ' : Type} {f : ℂ → κ → ℂ} (h : ComplexAnalyticNs154 f) (α : κ' → κ →₀ ℕ) : ComplexAnalyticNs154 fun t => prod_eq_lem_2 α (f t) := fun i => by
  simpa [eval_monomial, prod_eq_lem_2] using (mvpoly_poly_tot_deg_exists_lem_30 h (monomial (α i) 1)).differentiableOn
theorem analytic_iff_lem {w : Unit → ℂ} : w ∈ ball (0 : Unit → ℂ) 1 ↔ w () ∈ ball (0 : ℂ) 1 := by
  simp [pi_norm_lt_iff, Unique.forall_iff]
theorem analytic_eventually_lem_2 {f : ℂ → ℂ} (h : AnalyticOnNhd ℂ f (ball 0 1)) : AnalyticOnNhd ℂ (fun w : Unit → ℂ => f (w ())) (ball 0 1) :=
  fun _ hw => (h _ (analytic_iff_lem.1 hw)).comp_of_eq (analyticAt_pi_iff.1 analyticAt_id ()) rfl
theorem artin_galois_exists_lem_994 (l : coreArithmeticDef_1042) {T : ℂ → ArtinGaloisNs1088 (g + r)} (h : IsTensorLiouvilleMemPred8 T) {𝒳 : Set (Set (ArtinGaloisNs1088 (g + r)))} (h1 : 𝒳.Countable)
    (h2 : ∀ X ∈ 𝒳, ∃ 𝔩 T, ArtinGaloisNs1668 𝔩 T ∧ X = submoduleAbsDef 𝔩 T) (h3 : ∀ᶠ t in 𝓝 0, T t ∈ ⋃₀ 𝒳) : ∃ X ∈ 𝒳, ∀ t ∈ ball (0 : ℂ) 1, T t ∈ X :=
  (l.val_fld_6568 g r Unit (ball 0 1) (fun w => T (w ())) 𝒳 isOpen_ball ((convex_ball _ _).isConnected (nonempty_ball.2 one_pos))
    (fun i j => analytic_eventually_lem_2 (analytic_exists_lem_6 h.1 (i, j))) h1 h2 (Set.image_subset_iff.2 fun _ hw => h.2 _ (analytic_iff_lem.1 hw))
    ⟨0, mem_ball_self one_pos, ((continuous_apply ()).tendsto (0 : Unit → ℂ)).eventually h3⟩).imp fun _ a =>
      ⟨a.1, fun t ht => a.2 ⟨fun _ => t, analytic_iff_lem.2 ht, rfl⟩⟩
theorem artin_galois_mem_lem_362 (l : coreArithmeticDef_1042) {T : ℂ → ArtinGaloisNs1088 (g + r)} (h : IsTensorLiouvilleMemPred8 T) {𝔩 : Lie (g + r)} {p : ArtinGaloisNs1088 (g + r)} (h2 : ArtinGaloisNs1668 𝔩 p)
    (h3 : ∀ᶠ t in 𝓝 0, T t ∈ submoduleAbsDef 𝔩 p) : ∀ t ∈ ball (0 : ℂ) 1, T t ∈ submoduleAbsDef 𝔩 p := by
  obtain ⟨_, rfl, a⟩ := artin_galois_exists_lem_994 l h (Set.countable_singleton _) (fun _ e => ⟨𝔩, p, h2, e⟩) (by simpa using h3)
  exact a

def polynomialRingsDef_620 {κ : Type} {n : ℕ} (w : ℂ → κ → ℂ) (T : ℂ → ArtinGaloisNs1088 n) (Δ : ArtinGaloisNs1088 n) : Prop := ∀ P : MvPolynomial (κ ⊕ EuclideanPlaneR2 n) ℂ,
  (∀ t ∈ ball (0 : ℂ) 1, eval (Sum.elim (w t) (matrix_linear_eq_lem_166 (T t))) P = 0) →
    deriv (fun e : ℂ => eval (Sum.elim (w 0) (matrix_linear_eq_lem_166 (T 0 + e • Δ))) P) 0 = 0
theorem finrank_prop_of_submodule_lem_4 (G : PolynomialRingsStruct232) {κ : Type} [Fintype κ] {n a : ℕ} {w : ℂ → κ → ℂ} {T : ℂ → ArtinGaloisNs1088 n} (h1 : ComplexAnalyticNs154 w) (h2 : ComplexAnalyticNs154 (artinGaloisDef_934 T))
    (h3 : IsMvpolyPolyMatrixExistsPred142 a w) {U : Submodule ℂ (ArtinGaloisNs1088 n)} (h4 : ∀ Δ, polynomialRingsDef_620 w T Δ → Δ ∈ U) : IsMvpolyPolyMatrixExistsPred142 (a + Module.finrank ℂ U) (artinGaloisDef_934 T) := by
  let e := Fintype.equivFin (EuclideanPlaneR2 n)
  let φ : (Fin (Fintype.card (EuclideanPlaneR2 n)) → ℂ) ≃ₗ[ℂ] ArtinGaloisNs1088 n :=
    ((LinearEquiv.funCongrLeft ℂ ℂ e).trans (LinearEquiv.curry ℂ ℂ _ _)).trans (Matrix.ofLinearEquiv ℂ)
  have := G.f.val_fld_2238 κ {P // ∀ t ∈ ball (0 : ℂ) 1, eval (Sum.elim (w t) (matrix_linear_eq_lem_166 (T t))) P = 0} _ a w (fun t => matrix_linear_eq_lem_166 (T t) ∘ e.symm)
    (fun P => rename (Sum.map id e) P.1) (U.map φ.symm.toLinearMap) h1 (fun i => h2 (e.symm i)) h3
    (fun P t ht => by simpa [eval_rename, Sum.elim_comp_map, Function.comp_assoc] using P.2 t ht)
    fun y hy => ⟨φ y, h4 _ fun P hP => by
      refine Eq.trans (congrArg (deriv · 0) (funext fun t => ?_)) (hy ⟨P, hP⟩)
      rw [eval_rename, Sum.elim_comp_map]
      exact congrArg (fun x => eval (Sum.elim (w 0) x) P) (funext fun p => by simp [φ, matrix_linear_eq_lem_166]), φ.symm_apply_apply y⟩
  rw [LinearEquiv.finrank_map_eq] at this
  exact fun j => (this (e ∘ j)).imp fun P a => ⟨a.1, fun t ht => by simpa [matrix_linear_eq_lem_166, artinGaloisDef_934] using a.2 t ht⟩
theorem artin_galois_mem_lem_614 (l : coreArithmeticDef_1042) {κ : Type} {w : ℂ → κ → ℂ} {T : ℂ → ArtinGaloisNs1088 (g + r)} {Δ : ArtinGaloisNs1088 (g + r)} (h : polynomialRingsDef_620 w T Δ) {𝔩 : Lie (g + r)}
    (h1 : ArtinGaloisNs1668 𝔩 (T 0)) (h2 : ∀ t ∈ ball (0 : ℂ) 1, T t ∈ submoduleAbsDef 𝔩 (T 0)) : Δ ∈ submodule_abs_mem_lem_20 𝔩 (T 0) := by
  obtain ⟨𝒬, a, b⟩ := l.val_fld_1842 g r 𝔩 _ h1
  exact b Δ fun P hP => by
    simpa [eval_rename] using h (rename .inr P) fun t ht => by simpa [eval_rename] using a P hP _ (h2 t ht)
theorem artin_galois_mem_of_submodule_lem_22 {n : ℕ} {T T' : ℂ → ArtinGaloisNs1088 n} {Δ : ArtinGaloisNs1088 n} (h : polynomialRingsDef_620 (artinGaloisDef_934 T) T' Δ) {U : Submodule ℂ (ArtinGaloisNs1088 n)}
    (h1 : ∀ t ∈ ball (0 : ℂ) 1, T' t - T t ∈ U) : Δ ∈ U := by
  refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff U Δ).1 fun φ hφ => ?_
  have e : ∀ A B : ArtinGaloisNs1088 n, eval (Sum.elim (matrix_linear_eq_lem_166 A) (matrix_linear_eq_lem_166 B)) (∑ p : EuclideanPlaneR2 n, (X (.inr p) - X (.inl p)) * C (φ (single p.1 p.2 1))) =
      φ (B - A) := fun A B => by
    conv_rhs => rw [matrix_eq_sum_single (B - A)]
    simp only [map_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [← mul_one ((B - A) i j), ← smul_eq_mul _ (1 : ℂ), ← smul_single, map_smul]
    simp [matrix_linear_eq_lem_166]
  have := h _ fun t ht => (e _ _).trans ((Submodule.mem_dualAnnihilator φ).1 hφ _ (h1 t ht))
  rw [show artinGaloisDef_934 T 0 = matrix_linear_eq_lem_166 (T 0) from rfl] at this
  simpa [e, add_sub_right_comm] using this
theorem artin_galois_le_lem_684 (l : coreArithmeticDef_1042) (𝔲 : Sub r) {𝔩 : Lie (g + r)} (h : ∀ A ∈ 𝔩, IsTensorLiouvilleExistsPred10 A) : 𝔩 ≤ (subsetEqualIndicator g 𝔲).normalizer := fun A hA => by
  obtain ⟨a1, a2, a3, -⟩ := l.val_fld_388 g r
  obtain ⟨b, c, hc⟩ := h A hA
  obtain ⟨a, v, S, mvpoly_poly_eq_lem_1986, -, rfl⟩ := (a2 ℚ A (-c)).1 ⟨b, by simpa using hc⟩
  refine (LieSubalgebra.mem_normalizer_iff _ _).2 fun B hB => ?_
  obtain ⟨S', polynomial_rings_eq_lem_4406, rfl⟩ := (a3 𝔲 B).1 hB
  exact (a3 𝔲 _).2 ⟨_, 𝔲.smul_mem (2 * c) polynomial_rings_eq_lem_4406, ((a1 ℚ (-c) 0 0 a 0 v 0 S S').2.2.2.2 mvpoly_poly_eq_lem_1986 (by simp [PolynomialRingsNs660])).trans (by simp [matrixLinearDef_962])⟩
theorem mvpoly_poly_submodule_exists_lem_26 {n : ℕ} {𝔩 h_step_hyp_27536 : Lie n} (h : 𝔩 ≤ h_step_hyp_27536) (T : ArtinGaloisNs1088 n) : submodule_abs_mem_lem_20 𝔩 T ≤ submodule_abs_mem_lem_20 h_step_hyp_27536 T := Submodule.span_mono (Set.image_mono h)

theorem mvpoly_poly_exists_lem_68 (k : CoreArithmeticStruct312) {κ : Type} [Fintype κ] {s : ℂ → κ → ℂ} {f : ℂ → ℂ} (hs : ComplexAnalyticNs154 s) (hf : ComplexAnalyticNs154 fun t (_ : Unit) => f t)
    (h : ∀ t ∈ ball (0 : ℂ) 1, IsAlgebraic (Algebra.adjoin ℚ (Set.range (s t))) (f t)) : ∃ P : Polynomial (MvPolynomial κ ℂ),
      (∃ t ∈ ball (0 : ℂ) 1, P.map (eval (s t)) ≠ 0) ∧ ∀ t ∈ ball (0 : ℂ) 1, (P.map (eval (s t))).eval (f t) = 0 := by
  have : Countable (MvPolynomial κ ℚ) := Cardinal.mk_le_aleph0_iff.1 (MvPolynomial.cardinalMk_le_max.trans (by simp))
  have : Countable (Polynomial (MvPolynomial κ ℚ)) :=
    Cardinal.mk_le_aleph0_iff.1 (Polynomial.cardinalMk_le_max.trans (by simp))
  obtain ⟨w, abelianHeightsDef_260, complexAnalyticDef_38⟩ := k.val_fld_6564 Unit (ball 0 1) (Set.range fun (Q : Polynomial (MvPolynomial κ ℚ)) w =>
    ((Q.map (map (algebraMap ℚ ℂ))).map (eval (s (w ())))).eval (f (w ()))) isOpen_ball
    ((convex_ball _ _).isConnected (nonempty_ball.2 one_pos)) (Set.countable_range _) (Set.forall_mem_range.2 fun Q => by
      generalize Q.map (map (algebraMap ℚ ℂ)) = P
      simp only [Polynomial.eval_map, Polynomial.eval₂_eq_sum_range]
      exact analytic_eventually_lem_2 (f := fun t => ∑ i ∈ Finset.range (P.natDegree + 1), eval (s t) (P.coeff i) * f t ^ i) fun t ht =>
        Finset.analyticAt_fun_sum _ fun i _ => (mvpoly_poly_tot_deg_exists_lem_30 hs _ t ht).fun_mul ((analytic_exists_lem_6 hf () t ht).fun_pow i))
  have := h _ (analytic_iff_lem.1 abelianHeightsDef_260)
  rw [Algebra.adjoin_range_eq_range_aeval] at this
  obtain ⟨p, p0, p1⟩ := this
  obtain ⟨Q, rfl⟩ := Polynomial.map_surjective (aeval (R := ℚ) (s (w ()))).rangeRestrict.toRingHom
    (AlgHom.rangeRestrict_surjective _) p
  have e : (Q.map (map (algebraMap ℚ ℂ))).map (eval (s (w ()))) =
      (Q.map (aeval (R := ℚ) (s (w ()))).rangeRestrict.toRingHom).map (algebraMap _ ℂ) := by
    rw [Polynomial.map_map, Polynomial.map_map]
    exact congrArg (Q.map ·) (RingHom.ext fun q => eval_map _ _ q)
  exact ⟨_, ⟨_, analytic_iff_lem.1 abelianHeightsDef_260, e ▸ (Polynomial.map_ne_zero_iff Subtype.val_injective).2 p0⟩, fun t ht => complexAnalyticDef_38 _ ⟨Q, rfl⟩
    (by rwa [← Polynomial.eval_map_algebraMap, ← e] at p1) (fun _ => t) (analytic_iff_lem.2 ht)⟩
theorem artin_galois_eq_lem_3316 {κ : Type} {x : κ → ℂ} {c₀ : κ} (h0 : x c₀ ≠ 0) {y : ℂ} (h : IsAlgebraic (polynomialRingsDef_528 ⊥ x) y) :
    IsAlgebraic (Algebra.adjoin ℚ (Set.range fun c => x c / x c₀)) y := by
  have le : polynomialRingsDef_528 ⊥ x ≤ (IntermediateField.adjoin ℚ (Set.range fun c => x c / x c₀)).toSubfield :=
    sup_le bot_le (Subfield.closure_le.2 fun _ ⟨a, b, e⟩ => by
      rw [e, ← div_div_div_cancel_right₀ h0]
      exact div_mem (IntermediateField.subset_adjoin ℚ _ ⟨b, rfl⟩) (IntermediateField.subset_adjoin ℚ _ ⟨a, rfl⟩))
  exact IntermediateField.isAlgebraic_adjoin_iff.1 (h.ringHom_of_comp_eq (Subfield.inclusion le) (RingHom.id ℂ)
    (RingHom.injective _) rfl)

theorem artin_galois_eq_lem_6510 (G : PolynomialRingsStruct232) (b : IsFinrankExistsPred178) {M : ℕ} {c : ℝ} {𝒯 : Finset (Finset (MatrixLinearNs1568 g M))} (hg : CoreArithmeticNs3170 g M c 𝒯) {𝔲 : Sub r}
    (D : TensorLiouvilleNs16 g r M 𝔲) {γ : IsMultiplicativeSpectrumPoint (g + r)} (hγ : MatrixLinearNs1276 γ) {W : Set (ArtinGaloisNs1088 (g + r))} (hW : F.Closed2 (absDef_574 g r) D.polynomial_rings_iff_lem_218 W) :
    F.Closed2 (absDef_574 g r) D.polynomial_rings_iff_lem_218 (arithmeticAction γ.1 '' W) ∧ (F.Subvariety (absDef_574 g r) D.polynomial_rings_iff_lem_218 W →
      F.Subvariety (absDef_574 g r) D.polynomial_rings_iff_lem_218 (arithmeticAction γ.1 '' W)) ∧ D.matrixLinearDef_510 (arithmeticAction γ.1 '' W) = D.matrixLinearDef_510 W := by
  obtain ⟨a1, -, -, a2, a3⟩ := (G.f.val_fld_874 _ _ _ _ ((b.val_fld_6416 g r M c 𝒯 hg 𝔲 D).2.2 γ hγ)).2 W hW
  rw [show F.IsAbsExistsPred156 (fun T T' => T ∈ absDef_574 g r ∧ T' = arithmeticAction γ.1 T) W = arithmeticAction γ.1 '' W from Set.ext fun T' => exists_congr
    fun T => and_congr_right fun h => (and_iff_right (artin_galois_subset_lem_16 hW h)).trans eq_comm] at a1 a2 a3
  exact ⟨a1, a2, congrArg sSup a3⟩
def artin_galois_exists_lem_268 (K : Type) [Field K] (g r : ℕ) : MatrixLinearNs1734 r K →ₗ[K] MatrixLinearNs1734 (g + r) K where
  toFun S := reindex finSumFinEquiv finSumFinEquiv (fromBlocks 0 0 0 S)
  map_add' S S' := by
    ext i j
    simp only [reindex_apply, submatrix_apply, Matrix.add_apply]
    rcases finSumFinEquiv.symm i with i | i <;> rcases finSumFinEquiv.symm j with j | j <;> simp
  map_smul' c S := by
    ext i j
    simp only [reindex_apply, submatrix_apply, Matrix.smul_apply]
    rcases finSumFinEquiv.symm i with i | i <;> rcases finSumFinEquiv.symm j with j | j <;> simp
end N

end OptimalSubvarieties
