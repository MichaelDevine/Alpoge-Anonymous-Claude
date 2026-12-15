import Proofs.AbelianHeights.CoreArithmeticNs2522ArtinGaloisNs422
import Proofs.MatrixLinear.CoreArithmeticNs2522MatrixExistsPred152
import Proofs.CoreArithmetic.CoreArithmeticNs2522MatrixIff8
import Proofs.AbelianHeights.CoreArithmeticNs2522SumProdNe
import Proofs.MatrixLinear.CoreArithmeticNs2522MatrixLinearNe

namespace CoreArithmeticNs2522

open CategoryTheory AlgebraicGeometry MvPolynomial Matrix CoreArithmeticNs1168.K

section
open PolynomialRingsNs410 ArtinGaloisNs790 SchemesCurvesNs36

private theorem schemes_curves_exists_lem_290 {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [Fintype ι] {e : AlgebraicNumbers →+* ℂ} {Λ : AddSubgroup E} {f : E → ι → ℂ} (h : WittSubspaceNs24 e Λ f) (y : ι → AlgebraicNumbers) :
    ∃ (K : AlgClosureLoc10) (_ : NumberField K) (A : SchemesCurvesNs602 K) (c u : _), (∀ i, y i ∈ K) ∧ SchemesCurvesNs866 e A c Λ f u := by
  classical
  obtain ⟨s, hs⟩ := matrix_linear_exists_lem_280 (prod_eq_lem_202 h)
  let S : Set AlgebraicNumbers := (s ∪ Finset.univ.image y : Finset AlgebraicNumbers)
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ S) :=
    IntermediateField.finiteDimensional_adjoin fun x _ => ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic x).isIntegral
  obtain ⟨A, c, u, hu⟩ := h.witt_subspace_exists_lem_108 (IntermediateField.adjoin ℚ S) fun σ hσ => by
    have key : ∀ z z', ∃ w w', IsSchemesCurvesExistsPred122 f σ z w ∧ IsSchemesCurvesExistsPred122 f σ z' w' ∧ IsSchemesCurvesExistsPred122 f σ (z + z') (w + w') := fun z z' => by
      obtain ⟨w, c, k⟩ := hs σ (fun x hx => hσ x (IntermediateField.subset_adjoin _ _ (by simp [S, hx]))) (z, z')
      simp only [map_prod] at k
      have := (core_arithmetic_eq_of_prod_lem (a := fun j i => σ (f (![z, z', z + z'] j) i)) fun j k =>
        h.ne _ (funext fun i => σ.injective ((congrFun k i).trans (map_zero σ).symm))).1 ⟨c, k⟩
      exact ⟨_, _, this 0, this 1, this 2⟩
    refine schemes_curves_prop_lem_856 h (Q := IsSchemesCurvesExistsPred122 f σ) (fun z => (key z 0).imp fun _ ⟨_, k, _⟩ => k) (fun z w z' w' a b => ?_)
      fun _ _ => id
    obtain ⟨v, v', a', b', k⟩ := key z z'
    rw [schemes_curves_iff_lem_46 h k, add_sub_add_comm]
    exact add_mem ((schemes_curves_iff_lem_46 h a').1 a) ((schemes_curves_iff_lem_46 h b').1 b)
  exact ⟨_, {}, A, c, u, fun i => IntermediateField.subset_adjoin _ _ (by simp [S]), hu⟩

private theorem schemes_curves_exists_of_mvpoly_poly_lem {K E ι : Type} [Field K] {Y : Over (Spec (.of K))} [LocallyOfFiniteType Y.hom]
    (c : SchemesCurvesNs6 Y ι) {σ : K →+* ℂ} {u : E → (spec σ ⟶ Y)} (combinatorics_graph_eq_lem_462 : Function.Surjective u) {f : E → ι → ℂ}
    (co : ∀ w, c.ArtinGaloisNs1958 (u w).left (f w)) {z : ℕ → E} (dense : ∀ (Q : MvPolynomial ι ℂ) n, Q.IsHomogeneous n →
      (∀ j, eval (f (z j)) Q = 0) → ∀ w, eval (f w) Q = 0) {O : Y.left.Opens} (h_step_hyp_54108 : (O : Set Y.left).Nonempty) :
    ∃ j, ⊤ ≤ (u (z j)).left ⁻¹ᵁ O := by
  obtain ⟨_, ⟨P, rfl⟩, hP⟩ := ideal_mem_of_mvpoly_poly_lem σ Y Set.univ O isClosed_univ O.2 (by simpa using h_step_hyp_54108)
  obtain ⟨w, rfl⟩ := combinatorics_graph_eq_lem_462 P
  obtain ⟨b, hb, unit, -⟩ := co w
  obtain ⟨s, le, hs⟩ := (c.mvpolyPolyIdealDef_66 b).exists_basicOpen_le ⟨_, (hP ⟨default, rfl⟩).2⟩ (hb (Set.mem_univ default))
  obtain ⟨p, hp⟩ := c.gen b s
  let d := (map σ p).totalDegree
  let Q : MvPolynomial ι ℂ := X b * ∑ i ∈ Finset.range (d + 1), X b ^ (d - i) * homogeneousComponent i (map σ p)
  have hQ : Q.IsHomogeneous (1 + d) := (isHomogeneous_X _ b).mul (.sum _ _ _ fun i hi => by
    have := (isHomogeneous_X_pow (R := ℂ) b (d - i)).mul (homogeneousComponent_isHomogeneous i (map σ p))
    rwa [Nat.sub_add_cancel (Finset.mem_range_succ_iff.1 hi)] at this)
  have value (v) (k : f v b ≠ 0) : ⊤ ≤ (u v).left ⁻¹ᵁ c.U b ∧
      eval (f v) Q = f v b ^ (1 + d) * ev (u v).left (c.U b) s := by
    obtain ⟨k₁, k₂⟩ := SchemesCurvesNs6.ArtinGaloisNs1958.artin_galois_eq_lem_7100 c (co v) b
    refine ⟨k₁.2 k.isUnit, ?_⟩
    have one := (mul_eq_left₀ k).1 (k₂ k.isUnit b).symm
    rw [hp ℂ σ _ (k₁.2 k.isUnit), ← MvPolynomial.eval_map]
    refine (congrArg (eval · Q) (funext (k₂ k.isUnit))).trans ((mvpoly_poly_eq_lem_864 hQ _ _).trans ?_)
    conv_rhs => rw [← sum_homogeneousComponent (map σ p)]
    simp only [Q, d, map_mul, map_sum, map_pow, eval_X, one, one_pow, one_mul]
  by_contra! none
  have zero := dense Q _ hQ (fun j => by
    by_cases k : f (z j) b = 0
    · simp [Q, k]
    · rw [(value _ k).2, of_not_not (mt (ArtinGaloisNs82.abelian_heights_eventually_lem_10 (value _ k).1 s).2 fun m => none j fun y t => le (m t)), mul_zero]) w
  rw [(value w unit.ne_zero).2] at zero
  exact mul_ne_zero (pow_ne_zero _ unit.ne_zero) ((ArtinGaloisNs82.abelian_heights_eventually_lem_10 hb s).1 fun y _ => Subsingleton.elim default y ▸ hs) zero

end

open SchemesCurvesGaloisNs4

variable {g N : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

private theorem schemes_curves_exists_lem_168 (h : MatrixLinearNs1282 Ω) {a : V (Fin g)} (k : convex_measure_exists_lem_240 Ω a ∈ matrixMatrixDef_12 Ω) : ∃ l, a = polynomial_rings_ne_zero_of_matrix_abs_lem l := by
  obtain ⟨P, hP⟩ := h.polynomial_rings_prop_lem_1754
  obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := k
  refine ⟨(v ∘ Sum.inl, v ∘ Sum.inr), P.injective ?_⟩
  rw [hP, ← core_arithmetic_eq_lem_15176]
  funext i
  change (fromCols Ω (1 : Matrix (Fin g) (Fin g) ℂ) *ᵥ fun i => (v i : ℂ)) i = _
  simp [convex_measure_exists_lem_240, polynomial_rings_ne_zero_of_matrix_abs_lem, artinGaloisDef_132, mulVec, dotProduct, one_apply]

private theorem schemes_curves_ne_zero_lem_178 (h : MatrixLinearNs1282 Ω) (a : V (Fin g)) : suppCoeffDef N Ω a = core_arithmetic_nonempty_lem N Ω ((N : ℝ) • a) :=
  funext fun b => (witt_subspace_ne_zero_lem_248 h _ b).symm

private theorem schemes_curves_prop_lem_240 (h : MatrixLinearNs1282 Ω) (N₀ : N ≠ 0) (hN : 8 ∣ N) (e : AlgebraicNumbers →+* ℂ) {L : Type} [Field L] [NumberField L]
    {i : L →+* ℂ} {y : MatrixLinearNs1568 (Fin g) N → L} (hy : PolynomialRingsRepresentsNs i y (core_arithmetic_nonempty_lem N Ω 0)) : PolynomialRingsNs410.WittSubspaceNs24 e (matrixMatrixDef_12 Ω) (abelianHeightsDef_556 N Ω) := by
  have two : 2 ∣ N := .trans (by decide) hN
  have E := core_arithmetic_eq_lem_1250 h (even_iff_two_dvd.2 two) N₀
  obtain ⟨P, hP⟩ := h.polynomial_rings_prop_lem_1754
  obtain ⟨κ, inf_place_fld_8, hκ⟩ := hy
  refine ⟨E.1, E.2, E.4, E.3, E.5, fun z n n₀ k => ?_⟩
  obtain ⟨a, rfl⟩ := P.surjective z
  rw [← map_nsmul, hP] at k
  obtain ⟨l, hl⟩ := schemes_curves_exists_lem_168 h k
  have alg (b : MatrixLinearNs1568 (Fin g) 8) : IsAlgebraic ℚ (matrixMatrixDef_44 8 Ω b / κ) := by
    obtain ⟨m, rfl⟩ := hN
    have m₀ : 0 < m := Nat.pos_of_ne_zero (right_ne_zero_of_mul N₀)
    let b' : MatrixLinearNs1568 (Fin g) (8 * m) := (fun i => ⟨b.1 i * m, Nat.mul_lt_mul_of_pos_right (b.1 i).2 m₀⟩,
      fun i => ⟨b.2 i * m, Nat.mul_lt_mul_of_pos_right (b.2 i).2 m₀⟩)
    have e₁ : IsConvexMeasureExistsPred2 b' = IsConvexMeasureExistsPred2 b := by
      ext i <;> simp only [b', IsConvexMeasureExistsPred2, Nat.cast_mul, mul_div_mul_right _ _ (Nat.cast_ne_zero.2 m₀.ne' : (m : ℝ) ≠ 0)]
    have e₂ : matrixMatrixDef_44 8 Ω b = κ * i (y b') :=
      Eq.trans (by simp [witt_subspace_ne_zero_lem_248 h, matrixMatrixDef_44, mvpoly_poly_eq_lem_4, sym, ex, e₁]) (congrFun hκ b')
    rw [e₂, mul_div_cancel_left₀ _ inf_place_fld_8]
    exact (Algebra.IsAlgebraic.isAlgebraic (y b')).algHom i.toRatAlgHom
  choose x hx using fun b => matrix_linear_exists_lem_1038 e (matrix_linear_prop_lem_1432 h inf_place_fld_8 alg (mul_ne_zero N₀ n₀)
    (two.mul_right n) (dvd_mul_right N n) ((N ^ 2 : ℤ) • l) b)
  have e₁ : core_arithmetic_eq_lem_118 (N * n) ((N ^ 2 : ℤ) • l) = (N : ℝ) • a := by
    have : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 n₀
    have : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 N₀
    rw [core_arithmetic_eq_lem_118, PolynomialRingsNs1402.matrix_linear_eq_zero_lem_1018, ← hl, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, smul_smul]
    congr 1
    push_cast
    field_simp
  refine ⟨(ex (N ^ 2 * (artinGaloisDef_132 a.1 ⬝ᵥ convex_measure_exists_lem_240 Ω a)))⁻¹ * κ, x, ?_⟩
  rw [mul_smul, eq_inv_smul_iff₀ (PolynomialRingsNs1402.torus_fourier_ne_zero_lem_4 _), hP, ← h.complex_analytic_eq_lem_190, schemes_curves_ne_zero_lem_178 h, ← e₁]
  exact funext fun b => by rw [Pi.smul_apply, hx, smul_eq_mul, mul_div_cancel₀ _ inf_place_fld_8]

private theorem ArtinGaloisNs2794.schemes_curves_eq_lem_1968 {L : Type} [Field L] [NumberField L] (o : ArtinGaloisNs2794 g N L) (N₀ : N ≠ 0)
    (hN : 8 ∣ N) : ∃ (K : AlgClosureLoc10) (_ : NumberField K) (A : SchemesCurvesNs602 K) (σ : _) (m : ℕ)
      (_ : ArtinGaloisNs422 A σ g 1 N m) (P : ArtinGaloisNs1088 A (RingHom.id K)), IsAbelianHeightsExistsPred38 P := by
  have h := o.absDef_314
  have even : Even N := even_iff_two_dvd.2 (.trans (by decide) hN)
  have N₁ : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 N₀
  have := AlgebraicClosure.isAlgebraic ℚ
  let e : AlgebraicNumbers →+* ℂ := (IsAlgClosed.lift : AlgebraicNumbers →ₐ[ℚ] ℂ)
  have tor := schemes_curves_prop_lem_240 h N₀ hN e (by simpa using o.core_arithmetic_prop_of_matrix_lem_110 0)
  choose y hy using fun b => matrix_linear_exists_lem_1038 e
    ((Algebra.IsAlgebraic.isAlgebraic (R := ℚ) (o.y 1 b)).algHom o.i.toRatAlgHom)
  obtain ⟨K, _, A, c, u, mem, hu⟩ := schemes_curves_exists_lem_290 tor y
  obtain rfl : dim ⟨A.X, A.grp, A.proper, A.integral⟩ = g := (hu.dim tor).trans (by simp)
  obtain ⟨U, t, w, hw⟩ := core_arithmetic_exists_lem_1310 ⟨A.X, A.grp, A.proper, A.integral⟩ (e.comp (algebraMap K _))
  obtain ⟨T, hT⟩ := hu.exp tor (w := w) ⟨hw.1, hw.2, hw.3, hw.4⟩
  obtain ⟨P, hP⟩ := h.polynomial_rings_prop_lem_1754
  have rep (v) : w (LinearMap.toMatrix' T.symm.toLinearMap *ᵥ v) = u v := (hT _).trans (congrArg u (by
    rw [LinearMap.toMatrix'_mulVec]
    exact T.apply_symm_apply _))
  have ker (v) : u v = 0 ↔ v ∈ matrixMatrixDef_12 o.Ω := SetLike.ext_iff.1 hu.ker v
  have co (x) : c.ArtinGaloisNs1958 (u (convex_measure_exists_lem_240 o.Ω x)).artinGaloisDef_16 (suppCoeffDef N o.Ω x) :=
    (hu.co _).smul.2 ⟨Units.mk0 _ (PolynomialRingsNs1402.torus_fourier_ne_zero_lem_4 _), h.complex_analytic_eq_lem_190 N x⟩
  have IsComplexAnalyticExistsPred20 (j : ℕ) : suppCoeffDef N o.Ω (j • (N : ℝ)⁻¹ • o.a) = core_arithmetic_nonempty_lem N o.Ω (j • o.a) := by
    rw [schemes_curves_ne_zero_lem_178 h, smul_comm, smul_inv_smul₀ N₁]
  obtain ⟨κ, inf_place_fld_8, hκ⟩ := o.core_arithmetic_prop_of_matrix_lem_110 1
  obtain ⟨Q, -, hQ⟩ := PolynomialRingsNs410.SchemesCurvesNs6.ArtinGaloisNs1958.core_arithmetic_prop_lem_28 c (RingHom.id K) (e.comp (algebraMap K AlgebraicNumbers))
    (P := (u (convex_measure_exists_lem_240 o.Ω ((N : ℝ)⁻¹ • o.a))).hom) (x := fun b => ⟨y b, mem b⟩) ((co _).smul.2 ⟨(Units.mk0 κ inf_place_fld_8)⁻¹, by
      rw [eq_inv_smul_iff, ← one_nsmul ((N : ℝ)⁻¹ • o.a), IsComplexAnalyticExistsPred20, hκ]
      exact congrArg (κ • ·) (funext hy)⟩)
  let r := (Fintype.equivFin (MatrixLinearNs1568 (Fin (dim ⟨A.X, A.grp, A.proper, A.integral⟩)) N)).symm
  refine ⟨K, ‹_›, ⟨A.X, A.grp, A.proper, A.integral⟩, _, _, ⟨U, t, w, o.Ω, LinearMap.toMatrix' T.symm.toLinearMap,
    ⟨fun j => c.U (r j), fun j i => c.t (r j) (r i), fun j => c.mvpolyPolyIdealDef_66 _, r.iSup_comp.trans c.cover, fun j => c.one _,
      fun i j => c.inf _ _, fun R _ P i j k => c.mul R P _ _ _, fun j s => ?_⟩, fun l x => suppCoeffDef N o.Ω x (r l), rfl, hw, h,
    ?_, one_ne_zero, fun v k => (ker v).1 ((rep v).symm.trans k),
    fun v k => (one_nsmul _).trans ((rep v).trans ((ker v).2 k)), fun l => ?_, fun l x k => ?_, fun b => ?_,
    fun x => ?_⟩, Q, fun O h_step_hyp_54108 => ?_⟩
  · obtain ⟨p, hp⟩ := c.gen (r j) s
    refine ⟨rename r.symm p, fun R _ e P k => (hp R e P k).trans ?_⟩
    rw [eval₂_rename]
    exact congrArg (eval₂ e · p) (funext fun i => by rw [Function.comp_apply, r.apply_symm_apply]; rfl)
  · rw [LinearMap.det_toMatrix']
    exact T.symm.toLinearEquiv.isUnit_det'.ne_zero
  · exact ⟨_, differentiable_pi.1 tor.diff (r l), fun a => by
      rw [Nat.cast_pow, Complex.ofReal_pow, Complex.ofReal_natCast]
      exact congrFun (h.complex_analytic_eq_lem_190 N a) _⟩
  · obtain ⟨n, rfl⟩ := schemes_curves_exists_lem_168 h ((ker _).1 ((rep _).symm.trans k))
    funext a
    rw [mvpoly_poly_eq_lem_4, h.complex_analytic_eq_lem_546 even, Pi.smul_apply, smul_eq_mul, ← mul_assoc, ← PolynomialRingsNs1402.artin_galois_eq_lem_10166, PolynomialRingsNs1402.matrix_linear_eq_zero_lem_214]
    convert one_mul _
    convert PolynomialRingsNs1402.torus_fourier_ne_zero_lem
    push_cast
    ring
  · exact Submodule.subset_span ⟨r.symm b, funext fun x => by simp only [r.apply_symm_apply, schemes_curves_ne_zero_lem_178 h]⟩
  · obtain ⟨j, k₁, k₂, k₃⟩ := co x
    obtain ⟨j, rfl⟩ := r.surjective j
    rw [rep]
    exact ⟨j, k₁, k₂, fun i => k₃ _⟩
  obtain ⟨j, hj⟩ := schemes_curves_exists_of_mvpoly_poly_lem c (u := fun x => (u (convex_measure_exists_lem_240 o.Ω x)).hom) (fun S => by
      obtain ⟨z, hz⟩ := hu.surj S
      obtain ⟨x, rfl⟩ := P.surjective z
      exact ⟨x, hP ▸ hz⟩) co (z := fun j => j • (N : ℝ)⁻¹ • o.a)
    (fun G n hG k x => schemes_curves_ne_zero_lem_178 h x ▸ o.dense G n hG (fun j => IsComplexAnalyticExistsPred20 j ▸ k j) _) h_step_hyp_54108
  have e₁ : SchemesCurvesNs36.ArtinGaloisNs1088.map A (e.comp (algebraMap K AlgebraicNumbers)) (RingHom.comp_id _) Q = u (convex_measure_exists_lem_240 o.Ω ((N : ℝ)⁻¹ • o.a)) :=
    SchemesCurvesNs36.ArtinGaloisNs1088.ext hQ
  rw [← hP, map_nsmul, map_nsmul, hP, ← e₁, ← (SchemesCurvesNs36.ArtinGaloisNs1088.map A _ (RingHom.comp_id _)).map_nsmul j Q] at hj
  exact ⟨j, fun x _ => Subsingleton.elim (specMap (e.comp (algebraMap K AlgebraicNumbers)) default) x ▸
    hj (Set.mem_univ (default : Spec (.of ℂ)))⟩

theorem schemes_curves_dvd_lem_18 : IsAbelianHeightsExistsPred280 := by
  intro N N₀ hN
  have h_dvd_hyp_98 : 8 ∣ N := .trans (by decide) hN
  obtain ⟨L, _, _, ⟨o⟩⟩ := AbelianHeightsStruct42 N₀ h_dvd_hyp_98
  exact o.schemes_curves_eq_lem_1968 N₀ h_dvd_hyp_98

end CoreArithmeticNs2522
