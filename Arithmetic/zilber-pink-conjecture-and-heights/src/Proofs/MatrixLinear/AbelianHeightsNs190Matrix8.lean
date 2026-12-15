import Proofs.ArtinGalois.MatrixLinearNs1292ArtinGaloisLe
import Proofs.PolynomialRings.KCoreArithmeticExists
import Proofs.MatrixLinear.KMatrixLinearEqPart6
import Proofs.CoreArithmetic.CoreArithmeticNs3368MatrixLinearNs1586

set_option autoImplicit false
set_option linter.all false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace PureShimuraBounds.MatrixLinearNs1292.AbelianHeightsNs190
open PureShimura PureShimura.L Matrix Filter Topology
open LinearMap (ker range)
theorem matrixDef_8 {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (a : E →ₗ[ℝ] E →ₗ[ℝ] E)
    (cm : ∀ v w u, a v w = 0 → a v (a w u) = a w (a v u)) {N : Set E} (o : IsOpen N) (ne : N.Nonempty)
    (sk : ∀ v ∈ N, ∀ u, a v (a v u) = 0 → a v u = 0) : ∃ v₀ ∈ N, ∀ᶠ v in 𝓝 v₀, ∀ w w', a v w = 0 → a v w' = 0 → a w w' = 0 := by
  have mvpolyPolyAbsDef_78 : ∀ v ∈ N, ∀ᶠ v' in 𝓝 v, v' ∈ N ∧ ∀ u, a v' (a v u) = 0 → a v u = 0 := fun v m => by
    let φ : E →ₗ[ℝ] (range (a v) →L[ℝ] E) := LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ a.domRestrict₂ (range (a v))
    have e : ∀ v', Function.Injective (φ v') ↔ ∀ u, a v' (a v u) = 0 → a v u = 0 := fun v' => (injective_iff_map_eq_zero _).trans
      ⟨fun h u e => congrArg Subtype.val (h ⟨_, u, rfl⟩ e), by rintro h ⟨_, u, rfl⟩ e; exact Subtype.ext (h u e)⟩
    exact (o.eventually_mem m).and ((φ.continuous_of_finiteDimensional.continuousAt.eventually
      (ContinuousLinearMap.isOpen_injective.eventually_mem ((e v).2 (sk v m)))).mono fun v' => (e v').1)
  obtain ⟨v₀, m, mvpolyPolySumDef_62⟩ := (InvImage.wf (fun v => Module.finrank ℝ (ker (a v))) wellFounded_lt).has_min N ne
  refine ⟨v₀, m, (mvpolyPolyAbsDef_78 v₀ m).mono fun v ⟨m, h⟩ w w' e e' => ?_⟩
  have d := Submodule.finrank_add_finrank_le_of_disjoint (s := range (a v₀)) (t := ker (a v))
    (Submodule.disjoint_def.2 (by rintro _ ⟨u, rfl⟩; exact h u))
  rw [← (a v₀).finrank_range_add_finrank_ker, add_le_add_iff_left] at d
  obtain ⟨ε, ⟨m', h'⟩, e0⟩ := ((((Continuous.tendsto' (f := fun ε : ℝ => v + ε • w) (by fun_prop) 0 v (by simp)).eventually
    (mvpolyPolyAbsDef_78 v m)).filter_mono (nhdsWithin_le_nhds (s := {0}ᶜ))).and self_mem_nhdsWithin).exists
  have x : ∀ u, a (v + ε • w) u = a v u + ε • a w u := fun u => by rw [map_add, map_smul]; rfl
  have : a (v + ε • w) w' = 0 := (Submodule.eq_of_le_of_finrank_le (S₁ := ker (a (v + ε • w))) (S₂ := ker (a v)) (fun u k => h' u (by
    rw [x, ← cm v w u e, ← map_smul, ← map_add, ← x, show a (v + ε • w) u = 0 from k, map_zero])) (d.trans (not_lt.1 (mvpolyPolySumDef_62 _ m')))).ge e'
  rw [x, e', zero_add] at this
  exact (smul_eq_zero.1 this).resolve_left e0
theorem low {n : ℕ} {M : CoreArithmeticNs1920 n ℝ} (h : M.PosDef) : ∃ a > 0, ∀ u, ‖u‖ * ‖u‖ * a ≤ u ⬝ᵥ M *ᵥ u := by
  obtain ⟨a, p, k⟩ := (isCompact_sphere (0 : IsPolynomialRingsEqPred490 n ℝ) 1).exists_forall_le' (f := fun u => u ⬝ᵥ M *ᵥ u) (a := 0) (by fun_prop)
    fun u m => h.dotProduct_mulVec_pos (Metric.ne_of_mem_sphere m one_ne_zero)
  refine ⟨a, p, fun u => (norm_nonneg u).eq_or_lt.elim (fun e => by simp [norm_eq_zero.1 e.symm]) fun l => ?_⟩
  have := k (‖u‖⁻¹ • u) (by simp [norm_smul, l.ne'])
  rwa [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← mul_inv, le_inv_mul_iff₀ (mul_pos l l)] at this
theorem sum_ne_zero_of_abs_lem {D : PolynomialRingsNs280} {O : Set (IsPolynomialRingsEqPred490 D.n ℝ)} (o : IsOpen O) (ne : (O ∩ D.X).Nonempty) : (interior {v | (∃ x, x ∈ O ∧ x ∈ D.X ∧ ad D.L ℝ v *ᵥ x = 0) ∧
    ∀ w w', ad D.L ℝ v *ᵥ w = 0 → ad D.L ℝ v *ᵥ w' = 0 → ad D.L ℝ w *ᵥ w' = 0}).Nonempty := by
  obtain ⟨y, yo, hy⟩ := ne
  obtain ⟨c, -, Z⟩ := CoreArithmeticNs3368.polynomial_rings_eq_lem_776 D.n
  obtain ⟨a, p, l⟩ := low (connectedComponentIn_subset _ _ hy).2
  obtain ⟨r, abelianHeightsDef_526, b⟩ := Metric.isOpen_iff.1 o y yo
  have h_step_hyp_30786 : IsOpen {v | c * CoreArithmeticNs3740.derivDef_10 D y v < min 1 (r * r * a)} := isOpen_lt (by unfold CoreArithmeticNs3740.derivDef_10 CoreArithmeticNs3740.euclid_norm_eq_lem_8; fun_prop) continuous_const
  obtain ⟨v, m, k⟩ := matrixDef_8 (toLin'.toLinearMap ∘ₗ matrixDef_478 D.L ℝ) (fun v w u (e : ad D.L ℝ v *ᵥ w = 0) => (matrix_linear_eq_lem_128 v w u).trans (by
    rw [e, sum_eq_zero_lem_176, zero_mulVec, zero_add]; rfl)) h_step_hyp_30786 ⟨y, by simp [CoreArithmeticNs3740.derivDef_10, CoreArithmeticNs3740.euclid_norm_eq_lem_8, abelianHeightsDef_526, p]⟩ fun v m u (e : ad D.L ℝ v *ᵥ ad D.L ℝ v *ᵥ u = 0) => by
      obtain ⟨x, hx, -, -, k⟩ := Z D le_rfl y hy v (lt_min_iff.1 m).1.le
      refine by_contra fun (c : ad D.L ℝ v *ᵥ u ≠ 0) => ?_
      have := (connectedComponentIn_subset _ _ hx).2.dotProduct_mulVec_pos c
      rw [star_trivial, neg_mulVec, ← mulVec_mulVec, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, k _ e, mulVec_zero,
        smul_zero, add_zero, dotProduct_neg, matrix_eq_lem_1636, e, mulVec_zero, dotProduct_zero, neg_neg] at this
      exact this.false
  refine ⟨v, mem_interior_iff_mem_nhds.2 (((h_step_hyp_30786.eventually_mem m).mono fun v m => ?_).and k)⟩
  obtain ⟨x, hx, d, e, -⟩ := Z D le_rfl y hy v (lt_min_iff.1 m).1.le
  exact ⟨x, b (mem_ball_iff_norm.2 (lt_of_mul_self_lt_mul_self₀ abelianHeightsDef_526.le (lt_of_mul_lt_mul_right
    (((l _).trans d).trans_lt (lt_min_iff.1 m).2) p.le))), hx, (e x hx).2 rfl⟩
variable {F G : Sc}
theorem matrix_linear_prop_of_mvpoly_poly_lem_2 (h : ArtinGaloisNs3068 F G) : MatrixLinearNs1186 G := fun D R s =>
  have : K.complexAnalyticDef_62 (K.witt_subspace_le_lem_560 s.1) D 0 := ⟨s⟩
  K.P.matrix_linear_eq_lem_5486 (K.polynomial_rings_prop_of_abs_lem_6 s.1 (h := K.matrix_linear_exists_lem_900)) ((artin_galois_le_lem_1810 h.1 R).trans (h.mvpoly_poly_tot_deg_ne_zero_lem R 1))
theorem tor (h : ArtinGaloisNs3068 F G) (matrixLinearDef_1370 : CoreArithmeticNs3092 F) : IsFinrankNcardAbsLePred8 G := by
  intro D R O s o d ne
  have : K.complexAnalyticDef_62 (K.witt_subspace_le_lem_560 s.1) D 0 := ⟨s⟩
  have : ∀ (α : Type) [MatrixLinearNs44 ℝ α] (f : α → IsPolynomialRingsEqPred490 D.n ℝ) (i : ℕ) [K.IsCoeffExistsPred14 IsArtinGaloisLePred46 (K.witt_subspace_le_lem_560 s.1) f i], K.CoreArithmeticNs2824 IsArtinGaloisLePred46 (K.witt_subspace_le_lem_560 s.1) (fun _ a => f a ∈ O) (max 5 i + 2) :=
    K.CoreArithmeticNs2824.coeff_eq_lem_6 (S := fun _ y => y ∈ O) ⟨K.absDef _ _ 5, K.P.matrix_linear_eq_lem_5486 d (K.absDef _ R 5)⟩
  obtain ⟨q, a, k⟩ := K.CoreArithmeticNs186.val_lt_lem_294 (Fin D.n) (A 1 R) _ (s.1.trans (PolynomialRingsNs274.matrix_linear_le_lem_576 1 R)) (K.polynomial_rings_le_of_abs_lem_2 s.1 _)
    (K.P.matrix_linear_eq_lem_5486 (K.matrix_linear_prop_lem_1002 (K.witt_subspace_le_lem_560 s.1) 99) (K.polynomial_rings_le_lem_248 s.1 99)) (sum_ne_zero_of_abs_lem o ne)
  obtain ⟨⟨x, wittSubspaceDef_382, hx, e⟩, k⟩ := k (matrix_linear_prop_of_prime_lem_26 q) ((dist_self _).trans_le (by positivity))
  have m : ∀ {z}, z ∈ D.cen (ℚ ∙ q) ↔ ad D.L ℚ q *ᵥ z = 0 := matrix_linear_iff_lem_1120.trans ⟨fun h => h q (Submodule.mem_span_singleton_self q), fun h x hx => by
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx
    rw [matrix_linear_eq_zero_lem_1314, smul_mulVec, h, smul_zero]⟩
  have c0 : ∀ z ∈ D.cen (ℚ ∙ q), ad D.L ℝ (matrix_linear_prop_of_prime_lem_26 q) *ᵥ matrix_linear_prop_of_prime_lem_26 z = 0 := fun z h =>
    (matrix_linear_eq_lem_6016 _ _).trans ((congrArg matrix_linear_prop_of_prime_lem_26 (m.1 h)).trans (funext fun _ => Rat.cast_zero))
  have matrixLinearDef_184 : ∀ x ∈ D.cen (ℚ ∙ q), ∀ z ∈ D.cen (ℚ ∙ q), ad D.L ℚ x *ᵥ z = 0 := fun x a z b =>
    funext fun i => Rat.cast_eq_zero.1 (congrFun ((matrix_linear_eq_lem_6016 x z).symm.trans (k _ _ (c0 x a) (c0 z b))) i)
  have adm : D.ConvexMeasureNs1540 (D.cen (ℚ ∙ q)) x := ⟨hx, fun x a z b => (matrixLinearDef_184 x a z b).symm ▸ zero_mem _, matrix_linear_iff_lem_1258.2 fun φ => m.2 (by
    rw [← matrix_iff_lem_134, ← matrix_eq_lem_2154, e]; exact funext fun _ => φ.map_zero)⟩
  have ce : D.cen (D.cen (ℚ ∙ q)) = D.cen (ℚ ∙ q) :=
    le_antisymm (fun z k => m.2 (matrix_linear_iff_lem_1120.1 k q (m.2 (matrix_linear_eq_zero_lem_986 q)))) fun z k => matrix_linear_iff_lem_1120.2 fun x a => matrixLinearDef_184 x a z k
  have sl := (artin_galois_iff_lem_370.1 s).1.mono (witt_subspace_le_of_fin_place_ideal_lem_2 h.1 R)
  have s1 := ((matrixLinearDef_1370 D _ (ℚ ∙ q) ⊥ sl).2.2.2 (Submodule.span_mono (Set.singleton_subset_iff.2 ⟨Submodule.mem_span_singleton_self q,
    fun i => PolynomialRingsNs274.polynomial_rings_le_lem_1476 (a i) ((Function.iterate_add_apply _ 5 1 R).ge.trans (artin_galois_le_lem_1810 h.1 R (k := 6)))⟩))).2.1
  exact ⟨x, wittSubspaceDef_382, _, adm, ce, s1.mono (h.mvpoly_poly_tot_deg_ne_zero_lem R 2), (((matrixLinearDef_1370 D _ _ ⊥ (sl.mono (witt_subspace_le_of_fin_place_ideal_lem_2 h.1 _))).2.2.2 s1).2.2.2.2.1 x adm ce.ge).mono (h.mvpoly_poly_tot_deg_ne_zero_lem R 3)⟩
end PureShimuraBounds.MatrixLinearNs1292.AbelianHeightsNs190
