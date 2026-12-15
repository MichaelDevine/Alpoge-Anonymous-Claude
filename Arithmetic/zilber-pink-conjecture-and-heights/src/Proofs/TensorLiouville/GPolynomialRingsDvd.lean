import Proofs.MatrixLinear.GMatrixLinearEqPart2
import Proofs.TensorLiouville.BTensorPower
import Proofs.TensorLiouville.CombinatoricsGraphNs1064AbsPred2
import Proofs.MatrixLinear.LMatrixLinearMemPart2
import Proofs.CoreArithmetic.HMatrixLinearNs130
set_option autoImplicit false
noncomputable section
namespace PureShimura.CombinatoricsGraphNs1064.G
open Matrix Filter Topology PureShimura.L NormedSpace
variable {n : ℕ} {L : MatrixMatrixSumStruct n} {x h v X : Fin n → ℝ} {a : ℝ}
def polynomial_rings_dvd_of_mvpoly_poly_lem (i : Fin 5) : ℚ := (i.val - 2) / 2
theorem core_arithmetic_eq_lem_19316 : Function.Injective polynomial_rings_dvd_of_mvpoly_poly_lem := fun i j e => Fin.ext (Nat.cast_injective (R := ℚ) (by
  unfold polynomial_rings_dvd_of_mvpoly_poly_lem at e
  linarith))
theorem CoreArithmeticNs1322.coreArithmeticDef_22 (t : CoreArithmeticNs1322 L x h) (core_arithmetic_eq_lem_15176 : v ∈ ConvexMeasureNs1494 L h a) (h0 : v ≠ 0) : ∃ i, a = polynomial_rings_dvd_of_mvpoly_poly_lem i := by
  unfold polynomial_rings_dvd_of_mvpoly_poly_lem
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · rcases t.up (matrix_linear_mem_lem_532 t.mem t.p core_arithmetic_eq_lem_15176) (neg_pos.2 ha) with e | e | e
    · exact absurd (by rw [← matrix_linear_mem_lem_1232 t.mem v, e, mulVec_zero]) h0
    · exact ⟨⟨0, by omega⟩, by push_cast; linarith⟩
    · exact ⟨⟨1, by omega⟩, by push_cast; linarith⟩
  · exact ⟨⟨2, by omega⟩, by norm_num⟩
  · rcases t.up core_arithmetic_eq_lem_15176 ha with e | rfl | rfl
    exacts [absurd e h0, ⟨⟨4, by omega⟩, by norm_num⟩, ⟨⟨3, by omega⟩, by norm_num⟩]
theorem CoreArithmeticNs1322.val_lt_lem_128 (t : CoreArithmeticNs1322 L x h) (hX : X ∈ submoduleDef_176 L h) (e : ∀ u ∈ ConvexMeasureNs1494 L h 1, ad L ℝ X *ᵥ u = u) :
    ∃ g g', MatrixLinearNs2814 L g ∧ g * g' = 1 ∧ X = g *ᵥ h := by
  obtain ⟨c⟩ := matrix_linear_eq_lem_3580 t.mem.2 (matrix_linear_eq_lem_4694 t.mem t.p)
  have h0 : h ∈ submoduleDef_176 L h := by
    obtain ⟨p, hp, m, -, -, e1⟩ := t.core_arithmetic_le_lem_14
    exact Submodule.subset_span ⟨p, hp, _, e1.trans (mulVec_smul _ _ _).symm⟩
  have h1 : submoduleDef_176 L h ≤ (ConvexMeasureNs1494 L h 0 ⊓ (submoduleDef_176 L h).comap (matrixDef_210 L x).mulVecLin) ⊔ (ConvexMeasureNs1494 L h 1 ⊔ ConvexMeasureNs1494 L h 2⁻¹) := Submodule.span_le.2 (by
    rintro _ ⟨u, hu, z, rfl⟩
    rw [SetLike.mem_coe, ← c.sum_mem_lem_230 z, mulVec_sum]
    refine sum_mem fun s _ => ?_
    have h2 := coeff_iff_lem_68.2 (c.matrix_linear_lt_lem_158 s z)
    have h3 := matrix_linear_mem_lem_532 t.mem t.p h2
    rcases lt_trichotomy s (-1) with hs | rfl | hs
    · rw [← matrix_linear_mem_lem_1232 t.mem (c.E s *ᵥ z), t.matrix_linear_mem_of_mvpoly_poly_lem_134 h3 (by linarith), mulVec_zero, mulVec_zero]
      exact zero_mem _
    · refine Submodule.mem_sup_left ⟨add_neg_cancel (1 : ℝ) ▸ matrix_linear_ne_zero_lem_444 hu h2, ?_⟩
      show matrixDef_210 L x *ᵥ _ ∈ submoduleDef_176 L h
      rw [neg_neg] at h3
      rw [(matrix_linear_eq_lem_8440 t.mem.1).matrix_linear_le_of_matrix_lem_2, matrix_eq_lem_1910]
      exact neg_mem (Submodule.subset_span ⟨_, h3, _, rfl⟩)
    · exact Submodule.mem_sup_right (t.submodule_abs_mem_lem_42 (matrix_linear_ne_zero_lem_444 hu h2) (by linarith)))
  obtain ⟨d, ⟨d0, d1⟩, _, hw, e0⟩ := Submodule.mem_sup.1 (h1 (sub_mem h0 hX))
  obtain ⟨b, hb, a, ha, rfl⟩ := Submodule.mem_sup.1 hw
  have h2 : ∀ w ∈ submoduleDef_176 L h, w ⬝ᵥ matrix_linear_mem_lem_2370 L ℝ *ᵥ (h - X) = 0 := fun w hw => by
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨u, hu, z, rfl⟩ := hw
      rw [matrix_eq_lem_1636, matrix_eq_lem_1910 u, matrix_linear_eq_lem_7996, sub_mulVec, coeff_iff_lem_68.1 hu, e u hu]
      simp
    | zero => exact zero_dotProduct _
    | add _ _ _ _ h1 h2 => rw [add_dotProduct, h1, h2, add_zero]
    | smul _ _ _ h1 => rw [smul_dotProduct, h1, smul_zero]
  have h3 : d = 0 := matrix_linear_eq_zero_lem_662 t.mem (by
    have h4 := h2 (matrixDef_210 L x *ᵥ d) d1
    have h5 := matrix_linear_mem_lem_532 t.mem t.p (a := 0) d0
    rwa [← e0, mulVec_add, mulVec_add, dotProduct_add, dotProduct_add, matrix_linear_eq_zero_lem_716 h5 hb (by norm_num),
      matrix_linear_eq_zero_lem_716 h5 ha (by norm_num), add_zero, add_zero, matrix_linear_eq_lem_2948] at h4)
  have e1 : ad L ℝ ((2 : ℝ) • a) *ᵥ h = -a := by rw [matrix_eq_lem_1910, mulVec_smul, coeff_iff_lem_68.1 ha]; module
  have e2 : ad L ℝ b *ᵥ (h + -a) = -b := by
    rw [mulVec_add, mulVec_neg, t.matrix_linear_mem_of_mvpoly_poly_lem_134 (matrix_linear_ne_zero_lem_444 hb ha) (by norm_num), matrix_eq_lem_1910, coeff_iff_lem_68.1 hb]; module
  refine ⟨_, exp (-ad L ℝ ((2 : ℝ) • a)) * exp (-ad L ℝ b), (core_arithmetic_mem_lem_320 b).mul (core_arithmetic_mem_lem_320 ((2 : ℝ) • a)), by
    rw [mul_assoc, ← mul_assoc (exp (ad L ℝ ((2 : ℝ) • a))), core_arithmetic_eq_lem_19690, one_mul, core_arithmetic_eq_lem_19690], ?_⟩
  rw [← mulVec_mulVec, sum_eq_lem_1124 (v := h) (by rw [e1, mulVec_neg, matrix_linear_eq_zero_lem_1314, smul_mulVec, matrix_linear_eq_zero_lem_986]; simp), e1,
    sum_eq_lem_1124 (by rw [e2, mulVec_neg, matrix_linear_eq_zero_lem_986, neg_zero]), e2]
  linear_combination (norm := module) e0 - h3

theorem convexMeasureDef_422 {D : PolynomialRingsNs280} {b : D.MatrixLinearNs1498} {x h : IsPolynomialRingsEqPred490 D.n ℝ} (hP : SubmoduleStruct68 b x h) (a : D.MatrixLinearNs1498)
    (ha : ∀ j, ad D.L ℝ h *ᵥ matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 (a.N j)) = matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 (a.N j))) : H.MatrixLinearNs130 a := by
  have hx : x ∈ matrix_linear_nonempty_lem_12 D.L := connectedComponentIn_subset _ _ hP.mem.1
  have t : CoreArithmeticNs1322 D.L x h := ⟨hx, by
    obtain ⟨v, rfl⟩ := hP.mem.2
    rw [mulVecLin_apply, mulVec_mulVec, matrix_linear_eq_lem_8808 hx.1, neg_mulVec], hP.det_eq_lem_342, hP.IsConvexMeasureLtPred44⟩
  obtain ⟨φ, e⟩ := (Algebra.linearMap ℚ ℝ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 Rat.cast_injective)
  have h1 : ∀ u, ad D.L ℝ h *ᵥ u = u → ad D.L ℝ (matrix_linear_prop_of_prime_lem_26 (φ ∘ h)) *ᵥ u = u ∧ ∀ z, matrix_linear_prop_of_prime_lem_26 (φ ∘ (ad D.L ℝ u *ᵥ z)) ∈ submoduleDef_176 D.L h :=
    fun u hu => by
      induction (hP.top u).1 hu using Submodule.span_induction with
      | mem w hw =>
        obtain ⟨j, rfl⟩ := hw
        refine ⟨?_, fun z => Submodule.subset_span ⟨_, coeff_iff_lem_68.2 (hu.trans (one_smul _ _).symm), matrix_linear_prop_of_prime_lem_26 (φ ∘ z), by
          rw [matrix_linear_eq_lem_6016, matrix_eq_lem_2154, matrix_iff_lem_134]⟩⟩
        rw [matrix_linear_eq_lem_6016, ← submodule_mem_lem_92, hu]
        exact congrArg matrix_linear_prop_of_prime_lem_26 (funext fun i => LinearMap.congr_fun e _)
      | zero => exact ⟨mulVec_zero _, fun z => by
          rw [show matrix_linear_prop_of_prime_lem_26 (φ ∘ _) = 0 from funext fun i => by simp [matrix_linear_prop_of_prime_lem_26, sum_eq_zero_lem_176]]
          exact zero_mem _⟩
      | add u v m m' h1 h2 =>
        obtain ⟨⟨a1, a2⟩, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := And.intro (h1 ((hP.top _).2 m)) (h2 ((hP.top _).2 m'))
        refine ⟨by rw [mulVec_add, a1, mvpoly_poly_eq_lem_1986], fun z => ?_⟩
        convert add_mem (a2 z) (polynomial_rings_eq_lem_4406 z) using 1
        funext i
        simp [matrix_linear_prop_of_prime_lem_26, matrix_linear_eq_lem_7480, add_mulVec]
      | smul s u m h1 =>
        obtain ⟨a1, a2⟩ := h1 ((hP.top _).2 m)
        exact ⟨by rw [mulVec_smul, a1], fun z => by rw [matrix_linear_eq_zero_lem_1314, smul_mulVec, ← mulVec_smul]; exact a2 _⟩
  obtain ⟨g, g', hg, eg, zmodDef_180⟩ := t.val_lt_lem_128 (X := matrix_linear_prop_of_prime_lem_26 (φ ∘ h)) (by
    obtain ⟨p, hp, m, -, -, e1⟩ := t.core_arithmetic_le_lem_14
    have := (h1 p ((coeff_iff_lem_68.1 hp).trans (one_smul _ _))).2 ((2 : ℝ) • m)
    rwa [mulVec_smul, ← e1] at this) fun u hu => (h1 u ((coeff_iff_lem_68.1 hu).trans (one_smul _ _))).1
  replace ha := fun j => (h1 _ (ha j)).1
  generalize φ ∘ h = X at zmodDef_180 ha
  have h_step_hyp_1498 := mul_eq_one_comm.1 eg
  obtain ⟨c⟩ := matrix_linear_eq_lem_3580 (hg.matrix_linear_nonempty_lem_12 eg hx).2 (matrix_linear_eq_lem_4694 (h := matrix_linear_prop_of_prime_lem_26 X) (hg.matrix_linear_nonempty_lem_12 eg hx) (by
    rw [zmodDef_180, hg.matrixDef_210 eg, mulVec_mulVec, mul_assoc, h_step_hyp_1498, mul_one, ← mulVec_mulVec, t.p, mulVec_neg]))
  have hs : ∀ s ∈ c.s, ∃ i, s = polynomial_rings_dvd_of_mvpoly_poly_lem i := fun s m => by
    obtain ⟨v, v0, core_arithmetic_eq_lem_15176⟩ := c.norm_le_of_matrix_abs_lem_2 s m
    have h2 := (hg.core_arithmetic_eq_lem_90 eg).matrix_linear_le_of_matrix_lem_2 (matrix_linear_prop_of_prime_lem_26 X) v
    rw [core_arithmetic_eq_lem_15176, mulVec_smul, zmodDef_180, mulVec_mulVec h, h_step_hyp_1498, one_mulVec] at h2
    exact t.coreArithmeticDef_22 (coeff_iff_lem_68.2 h2.symm) fun e => v0 (by rw [← one_mulVec v, ← eg, ← mulVec_mulVec, e, mulVec_zero])
  have hF : ∀ f, c.F f = ∑ i, f (polynomial_rings_dvd_of_mvpoly_poly_lem i) • c.E (polynomial_rings_dvd_of_mvpoly_poly_lem i) := fun f =>
    (c.ext f (∑ i, f (polynomial_rings_dvd_of_mvpoly_poly_lem i) • fun x : ℝ => if x = polynomial_rings_dvd_of_mvpoly_poly_lem i then (1 : ℝ) else 0) fun s m => by
      obtain ⟨i, rfl⟩ := hs s m
      simp [core_arithmetic_eq_lem_19316.eq_iff]).trans (by simp only [map_sum, map_smul, MatrixLinearNs1762.E])
  let ι : CoreArithmeticNs1920 D.n ℚ →+* CoreArithmeticNs1920 D.n ℝ := (Rat.castHom ℝ).mapMatrix
  have inj : Function.Injective ι := Matrix.map_injective Rat.cast_injective
  have matrix_linear_le_lem_2338 : ∀ (q : ℚ) M, ι (q • M) = (q : ℝ) • ι M := fun q M => Matrix.ext fun _ _ => Rat.cast_mul _ _
  have h2 : ∀ i, ∃ π, ι π = c.E (polynomial_rings_dvd_of_mvpoly_poly_lem i) := fun i => by
    have := prod_mem (S := ι.range.comap c.F.toRingHom) (t := Finset.univ.erase i)
      (f := fun j => (((polynomial_rings_dvd_of_mvpoly_poly_lem i - polynomial_rings_dvd_of_mvpoly_poly_lem j)⁻¹ : ℚ) : ℝ) • (id - (polynomial_rings_dvd_of_mvpoly_poly_lem j : ℝ) • 1)) fun j _ =>
        ⟨(polynomial_rings_dvd_of_mvpoly_poly_lem i - polynomial_rings_dvd_of_mvpoly_poly_lem j)⁻¹ • (ad D.L ℚ X - polynomial_rings_dvd_of_mvpoly_poly_lem j • 1), by
          show _ = c.F _
          rw [matrix_linear_le_lem_2338, map_sub, matrix_linear_le_lem_2338, map_one, map_smul, map_sub, map_smul, map_one, c.id, matrix_eq_lem_2154]
          rfl⟩
    refine this.imp fun π e => e.trans (c.ext _ _ fun s m => ?_)
    obtain ⟨k, rfl⟩ := hs s m
    rw [Finset.prod_apply]
    by_cases e : k = i
    · rw [e, if_pos rfl]
      refine Finset.prod_eq_one fun j m => ?_
      have : (polynomial_rings_dvd_of_mvpoly_poly_lem i : ℝ) - polynomial_rings_dvd_of_mvpoly_poly_lem j ≠ 0 := sub_ne_zero.2 (Rat.cast_injective.ne (core_arithmetic_eq_lem_19316.ne (Finset.ne_of_mem_erase m).symm))
      simp [this]
    · rw [if_neg (Rat.cast_injective.ne (core_arithmetic_eq_lem_19316.ne e))]
      exact Finset.prod_eq_zero (Finset.mem_erase.2 ⟨e, Finset.mem_univ k⟩) (by simp)
  choose π hπ using h2
  refine ⟨π, fun j => ?_, inj ?_, fun i j => inj ?_, fun s s0 => ?_⟩
  · have := c.matrix_linear_eq_zero_lem_1474 (a := polynomial_rings_dvd_of_mvpoly_poly_lem 4) ((ha j).trans (by rw [show polynomial_rings_dvd_of_mvpoly_poly_lem 4 = 1 by norm_num [polynomial_rings_dvd_of_mvpoly_poly_lem], Rat.cast_one, one_smul]))
    rw [← hπ, show ι (π 4) *ᵥ _ = _ from matrix_eq_lem_1592 _ _] at this
    exact funext fun i => Rat.cast_injective (congrFun this i)
  · rw [map_sum, map_one, ← map_one c.F, hF]
    simp [hπ]
  · rw [map_mul, apply_ite ι, map_zero, hπ, hπ, MatrixLinearNs1762.E, MatrixLinearNs1762.E, ← map_mul, ← map_zero c.F, ← apply_ite c.F]
    refine c.ext _ _ fun s m => ?_
    obtain ⟨k, rfl⟩ := hs s m
    by_cases e : i = j
    · simp [e]
    · simpa [e, core_arithmetic_eq_lem_19316.eq_iff] using fun (a : k = j) (b : k = i) => e (b.symm.trans a)
  have h3 := det_mem_lem_16 D ((-2 * Real.log s) • matrix_linear_prop_of_prime_lem_26 X)
  rw [matrix_linear_eq_zero_lem_1314, show (-2 * Real.log s) • ad D.L ℝ (matrix_linear_prop_of_prime_lem_26 X) = c.F ((-2 * Real.log s) • id) by rw [map_smul, c.id], c.exp,
    show c.F _ = ι (∑ a : Fin 5, s ^ (2 - (a.val : ℤ)) • π a) by
      rw [hF, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [matrix_linear_le_lem_2338, hπ, Rat.cast_zpow, ← Real.exp_log (zpow_pos (Rat.cast_pos.2 s0) _), Real.log_zpow]
      refine congrArg (Real.exp · • _) ?_
      simp only [polynomial_rings_dvd_of_mvpoly_poly_lem, Pi.smul_apply, id, smul_eq_mul]
      push_cast
      ring] at h3
  generalize ∑ a : Fin 5, s ^ (2 - (a.val : ℤ)) • π a = α at h3
  refine ⟨(rank_of_isUnit α ((isUnit_iff_isUnit_det _).2 (Ne.isUnit fun e => h3.1.1.ne_zero ?_))).trans (Fintype.card_fin _),
    rfl, fun z => inj ?_, h3.2⟩
  · rw [← RingHom.map_det, e, map_zero]
  · have := h3.1.2 (matrix_linear_prop_of_prime_lem_26 z)
    rw [show ι α *ᵥ _ = _ from matrix_eq_lem_1592 _ _, matrix_eq_lem_2154, matrix_eq_lem_2154] at this
    rw [map_mul, map_mul]
    exact this

theorem tensor_liouville_eq_lem_38 (red : IsArtinGaloisExistsPred504) (sq : IsTensorLiouvilleEventuallyPred12) : H.IsCoreArithmeticExistsPred310 := fun D => by
  obtain ⟨c, PP, c0, h⟩ := red D
  obtain ⟨𝒞, h1, h2, h3⟩ := B.SurjStruct4 {y | ∃ P ∈ (PP : Set (matrixLinearDef_768 D.n)), D.PolynomialRingsNs6 P c y} {a | H.MatrixLinearNs130 a} PolynomialRingsNs280.MatrixLinearNs1498.set fun 𝒰 hS => by
    obtain ⟨P, -, hP⟩ := (Ultrafilter.eventually_exists_mem_iff PP.finite_toSet).1 hS
    obtain ⟨a, b, x₀, h, p, q, -, -, -, ev⟩ := sq D P c ⊤ D.y₀ 𝒰 c0
      ⟨mem_connectedComponentIn D.mem, fun _ _ _ _ => trivial, fun _ _ => matrix_linear_mem_lem_2534⟩ (hP.mono fun y h => ⟨⟨h.1, matrix_linear_mem_lem_2534⟩, h⟩)
    exact ⟨a, convexMeasureDef_422 p a fun j => (q j).2, mem_of_superset (ev 0 _ univ_mem) fun y ⟨x, m, t, ht, tr⟩ => ⟨t, ht, x, m.2, tr⟩⟩
  exact ⟨𝒞, h2, h1, fun y hy => (h y hy).imp fun γ k => ⟨k.1, h3 _ k.2⟩⟩

end PureShimura.CombinatoricsGraphNs1064.G
