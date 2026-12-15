import Proofs.ComplexAnalytic.MatrixLinearNs826AnalyticTendstoNorm
import Proofs.CoreArithmetic.AbCoreArithmeticEventually
import Proofs.CoreArithmetic.KCoreArithmeticEqPart12
import Proofs.CoreArithmetic.CoreArithmeticNs1408MatrixLinearEq

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs826.CoreArithmeticNs3436
open Matrix Complex Filter Topology PureShimura.MatrixLinearNs826.Ab
open CombinatoricsGraphNs1064 (IsAbsPropPred2)
open CombinatoricsGraphNs1064.P (polynomial_rings_mem_lem_578)
open ComplexAnalyticNs6.WittSubspaceNs1056 (combinatorics_graph_le_lem_676)

structure PolynomialRingsNs2228 : Prop where
  cn : CombinatoricsGraphNs1064.IsDiffAbsExistsPred
  artinGaloisDef_132 : IsArtinGaloisEqPred1432
  det_deriv_eq_lem_6 : IsBijIffPred
  tensor_liouville_eq_lem : IsPolynomialRingsEventuallyPred8
  it : IsDiffAnalyticSubmoduleNeZeroPred
  rk : IsMvpolyPolyExistsPred36
  un : MatrixStruct100
  mvpoly_poly_le_of_submodule_lem : IsPolynomialRingsExistsPred372
  matrixLinearDef_486 : IsMatrixLinearExistsPred546
  el : IsAbsExistsPred82
variable {D : PolynomialRingsNs280} (K : CoreArithmeticNs812 D) (H : PolynomialRingsNs2228) {k w r : ℕ} {f f' g g' : IsMatrixDetPrimeExistsPred2 D} {x y y' : IsPolynomialRingsEqPred490 D.n ℝ} {c d : CoreArithmeticNs3204 D} {a : CoreArithmeticNs1920 D.n ℚ}
  {β γ : matrixLinearDef_768 D.n} {e : CoreArithmeticNs1920 D.n ℝ} {θ η : IsPolynomialRingsEqPred490 D.n ℝ → Fin r → ℂ} {h h' : CoreArithmeticNs1920 D.n ℂ}

theorem witt_subspace_eq_lem_6 (σ : ℂ ≃+* ℂ) (A B : CoreArithmeticNs1920 D.n ℂ) : (A * B).map σ = A.map σ * B.map σ := Matrix.map_mul
theorem matrix_eq_lem_792 (σ : ℂ ≃+* ℂ) : (coeff_deg_sum_mem_lem D a).map σ = coeff_deg_sum_mem_lem D a := Matrix.ext fun i j => by simp [coeff_deg_sum_mem_lem, submoduleMatrixMatrixDef_2]
theorem matrix_eq_lem_2252 (a b : CoreArithmeticNs1920 D.n ℚ) : coeff_deg_sum_mem_lem D (a * b) = coeff_deg_sum_mem_lem D a * coeff_deg_sum_mem_lem D b :=
  (congrArg (·.map ofReal) (L.matrix_eq_lem_2850 a b)).trans (Matrix.map_mul (f := ofRealHom))
theorem matrix_eq_lem_850 (γ : matrixLinearDef_768 D.n) : submoduleMatrixMatrixDef_2 (submoduleDef_162 γ) = L.artinGaloisDef_1108 ℝ γ := Matrix.ext fun _ _ => Rat.cast_intCast _
theorem matrix_eq_lem_1614 (γ : matrixLinearDef_768 D.n) : coeff_deg_sum_mem_lem D (submoduleDef_162 γ) = IsAbsPropPred2 D γ := Matrix.ext fun i j => by simp [coeff_deg_sum_mem_lem, submoduleMatrixMatrixDef_2, submoduleDef_162, IsAbsPropPred2]
theorem matrix_exists_lem_174 : idealIdealDef D (submoduleMatrixMatrixDef_2 (submoduleDef_162 γ)) k f = CombinatoricsGraphNs1064.idealIdealDef D γ k f := by rw [matrix_eq_lem_850, MatrixLinearNs826.K.matrix_eq_lem_332]
theorem polynomial_rings_ne_zero_lem_456 : CoreArithmeticNs112 D D.X := fun _ h => ⟨h, self_mem_nhdsWithin⟩
theorem det_eq_lem_158 (e : ∀ x ∈ D.X, f x = g x) (m : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3) (hx : x ∈ D.X) : CombinatoricsGraphNs1064.idealIdealDef D γ k f x = CombinatoricsGraphNs1064.idealIdealDef D γ k g x :=
  congrArg (· / _) (e _ (polynomial_rings_mem_lem_578 (combinatorics_graph_le_lem_676 m) hx))
theorem zeta_lseries_eq_lem_74 {A B Z E : CoreArithmeticNs1920 D.n ℂ} (u : IsUnit A.det) (v : IsUnit B.det) (q : A * E = E * A) (h : A⁻¹ * E = B⁻¹ * Z * E) :
    B * E = Z * A * E := calc
  _ = B * (A⁻¹ * E) * A := by rw [mul_assoc, mul_assoc, ← q, nonsing_inv_mul_cancel_left _ _ u]
  _ = _ := by rw [h, mul_assoc B⁻¹, mul_nonsing_inv_cancel_left _ _ v, mul_assoc, ← q, mul_assoc]
theorem mvpoly_poly_eq_zero_lem_302 (σ : ℂ →+* ℂ) {R : Polynomial (MvPolynomial (Fin r) ℂ)} {v : Fin r → ℂ} {z : ℂ}
    (h : (R.map (MvPolynomial.eval v)).eval z = 0) :
    ((R.map (MvPolynomial.map σ)).map (MvPolynomial.eval (σ ∘ v))).eval (σ z) = 0 := by
  have := congrArg σ h
  rwa [Polynomial.eval_map, Polynomial.hom_eval₂, map_zero, show σ.comp (MvPolynomial.eval v) =
    (MvPolynomial.eval (σ ∘ v)).comp (MvPolynomial.map σ) from MvPolynomial.ringHom_ext (by simp) (by simp),
    ← Polynomial.eval_map, ← Polynomial.map_map] at this

include H
theorem polynomial_rings_eq_lem_7220 (m : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3) : PolynomialRingsNs2040 D (submoduleDef_162 γ) := (H.el D).2.2.1 γ m
theorem mvpoly_poly_tot_deg_exists_lem_18 (q : PolynomialRingsNs2040 D a) : CombinatoricsGraphNs1064.CoreArithmeticNs1730 D (submoduleMatrixMatrixDef_2 a) := ((H.el D).2.1 a q).2.1
theorem artin_galois_prop_lem_1672 (m : f ∈ D.IsNormAbsExistsPred8) (hx : x ∈ D.X) : IsMatrixLinearEventuallyPred26 D f x := (H.it D f).1.1 m.1 x hx
theorem polynomial_rings_exists_lem_332 (m : f ∈ D.IsNormAbsExistsPred8) (m' : g ∈ D.IsNormAbsExistsPred8) (hy : y ∈ D.X) (e : f =ᶠ[𝓝[D.X] y] g) : ∀ x ∈ D.X, f x = g x :=
  (H.it D f).2.2 g _ polynomial_rings_ne_zero_lem_456 isPreconnected_connectedComponentIn (fun _ h => ⟨artin_galois_prop_lem_1672 H m h, artin_galois_prop_lem_1672 H m' h⟩) y hy e
theorem artin_galois_exists_of_submodule_lem {ι : Type} [Finite ι] {f : ι → IsMatrixDetPrimeExistsPred2 D} (h : ∀ i, PolynomialRingsNs2058 D k (f i)) : ∃ Γ : Subgroup (matrixLinearDef_768 D.n),
    Γ.relIndex (D.core_arithmetic_eq_of_matrix_lem_476 3) ≠ 0 ∧ ∀ γ ∈ Γ, ∀ i, ∀ x ∈ D.X, CombinatoricsGraphNs1064.idealIdealDef D γ k (f i) x = f i x := by
  let Γ : Subgroup (matrixLinearDef_768 D.n) :=
    { carrier := {γ | γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3 ∧ ∀ i, ∀ x ∈ D.X, CombinatoricsGraphNs1064.idealIdealDef D γ k (f i) x = f i x}
      one_mem' := ⟨one_mem _, fun i x hx => by rw [MatrixLinearNs826.K.matrix_eq_lem_332, L.matrix_eq_lem_1670, MatrixLinearNs826.K.ideal_iff_lem_122 H.cn hx]⟩
      mul_mem' := fun a b => ⟨mul_mem a.1 b.1, fun i x hx =>
        (matrix_eq_lem_2122 H.cn b.1 hx).symm.trans ((det_eq_lem_158 (a.2 i) b.1 hx).trans (b.2 i x hx))⟩
      inv_mem' := fun a => ⟨inv_mem a.1, fun i x hx => (det_eq_lem_158 (a.2 i) (inv_mem a.1) hx).symm.trans (core_arithmetic_eq_lem_22528 H.cn a.1 hx)⟩ }
  have := fun i => (h i).2.to_subtype
  have : Finite (D.core_arithmetic_eq_of_matrix_lem_476 3 ⧸ Γ.subgroupOf (D.core_arithmetic_eq_of_matrix_lem_476 3)) := Finite.of_injective (fun q i => (⟨_, q.out⁻¹.1, q.out⁻¹.2, rfl⟩ :
      (fun γ (y : D.X) => CombinatoricsGraphNs1064.idealIdealDef D γ k (f i) y) '' D.core_arithmetic_eq_of_matrix_lem_476 3)) fun q q' e => by
    rw [← q.out_eq', ← q'.out_eq']
    refine QuotientGroup.eq.2 ⟨(q.out⁻¹ * q'.out).2, fun i x hx => (matrix_eq_lem_2122 H.cn q'.out.2 hx).symm.trans ((det_eq_lem_158 (g := CombinatoricsGraphNs1064.idealIdealDef D q'.out.1⁻¹ k (f i)) (fun y hy =>
      congrFun (congrArg Subtype.val (congrFun e i)) ⟨y, hy⟩) q'.out.2 hx).trans ?_)⟩
    simpa using core_arithmetic_eq_lem_22528 H.cn q'.out⁻¹.2 hx
  exact ⟨Γ, Subgroup.index_ne_zero_of_finite, fun γ m => m.2⟩

variable {K}
theorem artinGaloisDef_1574 (j : K.J c k f f') : IsMatrixLinearEventuallyPred26 D f c.y ∧ IsMatrixLinearEventuallyPred26 D f' c.y' ∧ c.σ (f c.y) = c.s ^ k * f' c.y' ∧
    ∀ g, K.J c k f g ↔ f' =ᶠ[𝓝[D.X] c.y'] g :=
  let ⟨a, b, c, d, _⟩ := (H.det_deriv_eq_lem_6 D K c).2.2.2.1 k f f' j
  ⟨a, b, c, d⟩
theorem matrix_linear_eq_lem_4650 (j : K.J c k f f') (a : ∀ x ∈ D.X, f x = g x) (b : ∀ x ∈ D.X, f' x = g' x) : K.J c k g g' :=
  (core_arithmetic_iff_lem_472 K H.det_deriv_eq_lem_6 (((artinGaloisDef_1574 H j).2.2.2 g').2 (eventually_mem_nhdsWithin.mono b))).2 (eventually_mem_nhdsWithin.mono a)
variable (K)
theorem comp (c d : CoreArithmeticNs3204 D) (h : d.y = c.y') : ∃ u : CoreArithmeticNs3204 D, u.σ = c.σ.trans d.σ ∧ u.y = c.y ∧ u.y' = d.y' ∧
    u.h = d.h * c.h.map d.σ ∧ K.lam u = d.σ (K.lam c) * K.lam d ∧
    ∀ k f f' f'', K.J d k f' f'' → (K.J u k f f'' ↔ K.J c k f f') := by
  obtain ⟨u, u1, core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84, u4, -, h_lt_hyp_1872, h_eq_hyp_2792⟩ := (H.det_deriv_eq_lem_6 D K c).2.2.2.2.2.2.2.1 d h
  obtain ⟨d', mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690, core_arithmetic_le_lem_4402, val_fld_2500⟩ := (H.det_deriv_eq_lem_6 D K d).2.2.2.2.2.2.1
  obtain ⟨v, v1, v2, v3, matrix_linear_le_lem_1238, -, primeSpectrumIdealPrimeDef_4, v6⟩ := (H.det_deriv_eq_lem_6 D K u).2.2.2.2.2.2.2.1 d' (polynomial_rings_eq_lem_4406.trans wittMvpolyPolyDef_84.symm)
  have ev : v = c := core_arithmetic_eq_lem_25812 K (by rw [v1, u1, mvpoly_poly_eq_lem_1986]; ext z; simp) (v2.trans core_arithmetic_eq_lem_20322) (v3.trans (polynomial_rings_eq_lem_3516.trans h)) (by
    rw [matrix_linear_le_lem_1238, polynomial_rings_exists_lem_690, mvpoly_poly_eq_lem_1986, u4, ← witt_subspace_eq_lem_6, nonsing_inv_mul_cancel_left _ _ d.ok.2.2.1.1]
    exact Matrix.ext fun _ _ => d.σ.symm_apply_apply _) (H.det_deriv_eq_lem_6 D K c).1 (d.σ.injective (by
      rw [primeSpectrumIdealPrimeDef_4, mvpoly_poly_eq_lem_1986, map_mul, RingEquiv.apply_symm_apply, h_lt_hyp_1872, mul_assoc, mul_comm (K.lam d), core_arithmetic_le_lem_4402, mul_one]))
  exact ⟨u, u1, core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84, u4, h_lt_hyp_1872, fun k f f' f'' j => ⟨fun i => ev ▸ v6 _ _ _ _ i ((val_fld_2500 _ _ _).1 j), fun i => h_eq_hyp_2792 _ _ _ _ i j⟩⟩
theorem mk (c : CoreArithmeticNs3204 D) (a : N.MatrixLinearNs34 D h) (hy : y ∈ D.X) (t : N.IsTensorLiouvilleMemPred2 D h y y') {l : ℂ} (convexMeasureDef_642 : l ≠ 0) : ∃ d : CoreArithmeticNs3204 D, d.σ = .refl ℂ ∧
    d.y = y ∧ d.y' = y' ∧ d.h = h ∧ K.lam d = l ∧ ∀ k f f', IsMatrixLinearEventuallyPred26 D f' y' → f =ᶠ[𝓝[D.X] y] l ^ k • diff_on_diff_eq_lem_22 D h k f' → K.J d k f f' := by
  obtain ⟨d, d1, rfl, rfl, rfl, combinatorics_graph_eq_lem_3330⟩ := (H.det_deriv_eq_lem_6 D K c).2.2.2.2.2.2.2.2.2 h a y hy y' t
  let d' : CoreArithmeticNs3204 D := ⟨d.σ, d.y, d.y', d.h, d.s * l, d.ok.1, d.ok.2.1, a, mul_ne_zero d.ok.2.2.2.1 convexMeasureDef_642, d.ok.2.2.2.2⟩
  have e : K.lam d' = l := (mul_right_comm _ _ _).trans ((congrArg (· * l) combinatorics_graph_eq_lem_3330).trans (one_mul l))
  exact ⟨d', d1, rfl, rfl, rfl, e, fun k f f' p q => (((H.det_deriv_eq_lem_6 D K d').2.2.2.2.2.2.2.2.1 d1).2 k f f').2 ⟨p, e.symm ▸ q⟩⟩
include K in
theorem polynomial_rings_exists_lem_766 (q : PolynomialRingsNs2040 D a) (hx : x ∈ D.X) : diff_on_diff_eq_lem_22 D (coeff_deg_sum_mem_lem D a) k f x = idealIdealDef D (submoduleMatrixMatrixDef_2 a) k f x :=
  congrArg (f · / _) (H.artinGaloisDef_132 D K _ (CoreArithmeticNs1408.core_arithmetic_mem_lem_1164 (mvpoly_poly_tot_deg_exists_lem_18 H q).1) x hx _ (CoreArithmeticNs1408.core_arithmetic_eq_lem_1526 ((mvpoly_poly_tot_deg_exists_lem_18 H q).2 x hx))).1
theorem polynomial_rings_eq_lem_5700 (c : CoreArithmeticNs3204 D) (q : PolynomialRingsNs2040 D a) (hy : y ∈ D.X) : ∃ m : CoreArithmeticNs3204 D, m.σ = .refl ℂ ∧ m.y = y ∧ m.y' = submoduleMatrixMatrixDef_2 a *ᵥ y ∧ m.h = coeff_deg_sum_mem_lem D a ∧
    K.lam m = 1 ∧ ∀ k f, IsMatrixLinearEventuallyPred26 D f (submoduleMatrixMatrixDef_2 a *ᵥ y) → K.J m k (idealIdealDef D (submoduleMatrixMatrixDef_2 a) k f) f :=
  let ⟨m, a, b, c, d, e, p⟩ := mk K H c (CoreArithmeticNs1408.core_arithmetic_mem_lem_1164 (mvpoly_poly_tot_deg_exists_lem_18 H q).1) hy (CoreArithmeticNs1408.core_arithmetic_eq_lem_1526 ((mvpoly_poly_tot_deg_exists_lem_18 H q).2 y hy)) one_ne_zero
  ⟨m, a, b, c, d, e, fun k f h => p k _ f h (eventually_mem_nhdsWithin.mono fun x hx => by
    rw [one_pow, one_smul]; exact (polynomial_rings_exists_lem_766 K H q hx).symm)⟩
omit K in
theorem combinatoricsGraphDef_12 (matrix_linear_eq_lem_2184 : IsSubmoduleEqZeroPred6 D e) (s : c.σ = .refl ℂ) : c.h * e.map ofReal = e.map ofReal * c.h :=
  (H.tensor_liouville_eq_lem D e matrix_linear_eq_lem_2184).2.2.1 c fun _ _ => by rw [s]; rfl
include K in
theorem polynomial_rings_eq_lem_5644 (c : CoreArithmeticNs3204 D) (matrix_linear_eq_lem_2184 : IsSubmoduleEqZeroPred6 D e) (q : PolynomialRingsNs2040 D a) : coeff_deg_sum_mem_lem D a * e.map ofReal = e.map ofReal * coeff_deg_sum_mem_lem D a :=
  let ⟨_, a, _, _, d, _⟩ := polynomial_rings_eq_lem_5700 K H c q c.ok.1
  d ▸ combinatoricsGraphDef_12 H matrix_linear_eq_lem_2184 a
theorem pre (q : PolynomialRingsNs2040 D a) (hy : y ∈ D.X) (e : d.y = submoduleMatrixMatrixDef_2 a *ᵥ y) : ∃ u : CoreArithmeticNs3204 D, u.σ = d.σ ∧ u.y = y ∧ u.y' = d.y' ∧
    u.h = d.h * coeff_deg_sum_mem_lem D a ∧ K.lam u = K.lam d ∧ ∀ k f f', K.J d k f f' → K.J u k (idealIdealDef D (submoduleMatrixMatrixDef_2 a) k f) f' := by
  obtain ⟨m, m1, log_sum_prod_exists_lem, abelian_heights_eq_lem_2914, val_fld_1812, val_fld_5106, val_fld_2816⟩ := polynomial_rings_eq_lem_5700 K H d q hy
  obtain ⟨u, u1, core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84, u4, h_lt_hyp_1872, h_eq_hyp_2792⟩ := comp K H m d (e.trans abelian_heights_eq_lem_2914.symm)
  exact ⟨u, by rw [u1, m1]; rfl, core_arithmetic_eq_lem_20322.trans log_sum_prod_exists_lem, wittMvpolyPolyDef_84, by rw [u4, val_fld_1812, matrix_eq_lem_792], by rw [h_lt_hyp_1872, val_fld_5106, map_one, one_mul],
    fun k f f' j => (h_eq_hyp_2792 _ _ _ _ j).2 (val_fld_2816 k f (e ▸ (artinGaloisDef_1574 H j).1))⟩
theorem post (c : CoreArithmeticNs3204 D) (q : PolynomialRingsNs2040 D a) : ∃ u : CoreArithmeticNs3204 D, u.σ = c.σ ∧ u.y = c.y ∧ u.y' = submoduleMatrixMatrixDef_2 a *ᵥ c.y' ∧ u.h = coeff_deg_sum_mem_lem D a * c.h ∧
    ∀ k f, ∀ f' ∈ D.IsNormAbsExistsPred8, K.J u k f f' ↔ K.J c k f (idealIdealDef D (submoduleMatrixMatrixDef_2 a) k f') := by
  obtain ⟨m, m1, log_sum_prod_exists_lem, abelian_heights_eq_lem_2914, val_fld_1812, -, val_fld_2816⟩ := polynomial_rings_eq_lem_5700 K H c q c.ok.2.1
  obtain ⟨u, u1, core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84, u4, -, h_eq_hyp_2792⟩ := comp K H c m log_sum_prod_exists_lem
  exact ⟨u, by rw [u1, m1]; rfl, core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84.trans abelian_heights_eq_lem_2914, by rw [u4, val_fld_1812, m1]; rfl,
    fun k f f' p => h_eq_hyp_2792 _ _ _ _ (val_fld_2816 k f' (artin_galois_prop_lem_1672 H p (abelian_heights_eq_lem_2914 ▸ m.ok.2.1)))⟩
theorem polynomial_rings_iff_lem_512 (q : PolynomialRingsNs2040 D a) (s : d.σ = c.σ) (e : d.y = submoduleMatrixMatrixDef_2 a *ᵥ c.y) : ∃ T : CoreArithmeticNs3204 D, T.σ = .refl ℂ ∧ T.y = c.y' ∧ T.y' = d.y' ∧
    T.h * c.h = d.h * coeff_deg_sum_mem_lem D a ∧ K.lam T * K.lam c = K.lam d ∧
    ∀ k f f' f'', K.J d k f f' → (K.J T k f'' f' ↔ K.J c k (idealIdealDef D (submoduleMatrixMatrixDef_2 a) k f) f'') := by
  obtain ⟨u, u1, core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84, u4, h_lt_hyp_1872, h_eq_hyp_2792⟩ := pre K H q c.ok.1 e
  obtain ⟨c', a1, a2, a3, polynomial_rings_le_lem_1128, polynomial_rings_le_lem_1056, polynomial_rings_exists_lem_148⟩ := (H.det_deriv_eq_lem_6 D K c).2.2.2.2.2.2.1
  obtain ⟨T, t1, t2, matrix_linear_le_lem_2088, matrix_linear_lt_lem_352, matrix_linear_eq_lem_12402, matrix_linear_prop_lem_1706⟩ := comp K H c' u (core_arithmetic_eq_lem_20322.trans a3.symm)
  refine ⟨T, by rw [t1, a1, u1, s]; ext z; simp, t2.trans a2, matrix_linear_le_lem_2088.trans wittMvpolyPolyDef_84, ?_, by
    rw [matrix_linear_eq_lem_12402, u1, s, h_lt_hyp_1872, mul_right_comm, polynomial_rings_le_lem_1056, one_mul], fun k f f' f'' j => (matrix_linear_prop_lem_1706 _ _ _ _ (h_eq_hyp_2792 _ _ _ j)).trans (polynomial_rings_exists_lem_148 _ _ _).symm⟩
  rw [matrix_linear_lt_lem_352, u4, polynomial_rings_le_lem_1128, u1, s, show (c.h⁻¹.map c.σ.symm).map c.σ = c.h⁻¹ from Matrix.ext fun _ _ => c.σ.apply_symm_apply _,
    nonsing_inv_mul_cancel_right _ _ c.ok.2.2.1.1]

variable {K} (B : ComplexAnalyticNs18 3 k θ)
include B
theorem polynomial_rings_iff_lem_176 (matrix_linear_eq_lem_2184 : IsSubmoduleEqZeroPred6 D e) (IsDerivExistsPred14 : K.CombinatoricsGraphNs80 c k η θ) (s : d.σ = c.σ) (p : d.y = c.y) (diff_matrix_det_eq_lem : K.CombinatoricsGraphNs80 d k η θ) : ∃ β ∈ D.core_arithmetic_eq_of_matrix_lem_476 3,
    d.y' = arithmeticAction β c.y' ∧ (c.σ = .refl ℂ → d.h * e.map ofReal = IsAbsPropPred2 D β * c.h * e.map ofReal) ∧
    ∀ w f f', k ∣ w → (K.J d w f f' ↔ K.J c w f (CombinatoricsGraphNs1064.idealIdealDef D β w f')) := by
  obtain ⟨c', a1, a2, a3, polynomial_rings_le_lem_1128, -, polynomial_rings_exists_lem_148⟩ := (H.det_deriv_eq_lem_6 D K c).2.2.2.2.2.2.1
  obtain ⟨d', mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690, -, val_fld_2500⟩ := (H.det_deriv_eq_lem_6 D K d).2.2.2.2.2.2.1
  obtain ⟨-, β, m, p1, p2, core_arithmetic_ne_zero_lem_70⟩ := H.un D K k r θ B e c' d' η matrix_linear_eq_lem_2184 (fun i => (polynomial_rings_exists_lem_148 _ _ _).1 (IsDerivExistsPred14 i)) (by rw [a1, mvpoly_poly_eq_lem_1986, s])
    (by rw [a3, polynomial_rings_eq_lem_3516, p]) fun i => (val_fld_2500 _ _ _).1 (diff_matrix_det_eq_lem i)
  refine ⟨β, m, by rw [← a2, ← polynomial_rings_eq_lem_4406, p1], fun z => zeta_lseries_eq_lem_74 c.ok.2.2.1.1 d.ok.2.2.1.1 (combinatoricsGraphDef_12 H matrix_linear_eq_lem_2184 z) ?_, ?_⟩
  · rw [polynomial_rings_le_lem_1128, polynomial_rings_exists_lem_690, a1, s, z] at p2
    exact p2
  · rintro _ f f' ⟨j, rfl⟩
    rw [polynomial_rings_exists_lem_148, val_fld_2500, core_arithmetic_ne_zero_lem_70]
include K in
theorem combinatorics_graph_eq_lem_1170 (v : k ∣ w) (m : PolynomialRingsNs2058 D w f) (q : PolynomialRingsNs2040 D a) : PolynomialRingsNs2058 D w (idealIdealDef D (submoduleMatrixMatrixDef_2 a) w f) := by
  obtain ⟨j, rfl⟩ := v
  exact ((H.rk D K k r θ B).1 j f).1 m a q
theorem polynomial_rings_exists_lem_108 (i : Fin r) : PolynomialRingsNs2058 D k (θ · i) := ⟨(B.2.2.1 i).1, (Set.finite_singleton fun y : D.X => θ y i).subset (by
  rintro _ ⟨γ, m, rfl⟩
  exact funext fun y => core_arithmetic_mem_lem_912 H.cn (B.2.2.1 i) m y.2)⟩
theorem up (IsDerivExistsPred14 : K.CombinatoricsGraphNs80 c k θ θ) (t : ∀ x ∈ D.X, ∃ d, ArtinGaloisNs1958 K k θ θ c.σ x d) {ι : Type} [Fintype ι] {w : ι → ℕ} {f : ι → IsMatrixDetPrimeExistsPred2 D}
    (v : ∀ i, k ∣ w i) (m : ∀ i, PolynomialRingsNs2058 D (w i) (f i)) : ∃ f' : ι → IsMatrixDetPrimeExistsPred2 D, (∀ i, PolynomialRingsNs2058 D (w i) (f' i) ∧ K.J c (w i) (f i) (f' i)) ∧
      ∀ x ∈ D.X, ∃ d, ArtinGaloisNs1958 K k θ θ c.σ x d ∧ ∀ i, K.J d (w i) (f i) (f' i) := by
  choose j hj using v
  obtain rfl : w = fun i => k * j i := funext hj
  obtain ⟨f', p, q⟩ := H.mvpoly_poly_le_of_submodule_lem D K k r θ B c θ D.X ι j f polynomial_rings_ne_zero_lem_456 (H.matrixLinearDef_486 D _ c.ok.1).2.1 t c.ok.2.1 IsDerivExistsPred14 m
  obtain ⟨_, _, _, _, _, R, -, -, -, -, -, mvpolyPolyDef_182, z⟩ := (H.rk D K k r θ B).2 ι j f m _ c.ok.1
  refine ⟨f', fun i => ⟨((H.rk D K k r θ B).1 _ _).2 _ ((mvpolyPolyDef_182 i).map (MvPolynomial.map (c.σ : ℂ →+* ℂ))) ((H.it D _).1.2 fun x hx =>
    (q x hx).elim fun d h => h.1.2.1 ▸ (artinGaloisDef_1574 H (h.2 i)).2.1) fun s x hx => ?_, p i⟩, q⟩
  obtain ⟨d, ⟨d1, rfl, d3⟩, core_arithmetic_le_lem_3474⟩ := q x hx
  have s0 := pow_ne_zero k d.ok.2.2.2.1
  convert mvpoly_poly_eq_zero_lem_302 (c.σ : ℂ →+* ℂ) ((z (c.σ.symm (s / d.s ^ k)) _ d.ok.1).2 i).1 using 2
  · rw [RingHom.coe_coe, map_mul, map_pow, RingEquiv.apply_symm_apply, ← d1, (artinGaloisDef_1574 H (core_arithmetic_le_lem_3474 i)).2.2.1, pow_mul, ← mul_assoc,
      ← mul_pow, div_mul_cancel₀ _ s0]
  · refine congrArg (Polynomial.map · _) (congrArg _ (funext fun l => (map_mul c.σ _ _).trans ?_).symm)
    rw [RingEquiv.apply_symm_apply, ← d1, (artinGaloisDef_1574 H (d3 l)).2.2.1, ← mul_assoc, div_mul_cancel₀ _ s0]
    rfl
theorem ideal_prime_eq_zero_lem (IsDerivExistsPred14 : K.CombinatoricsGraphNs80 c k θ θ) (t : WittSubspaceNs134 c.σ (K.CombinatoricsGraphNs80 · k θ θ)) {ι : Type} [Fintype ι] {w : ι → ℕ} {f' : ι → IsMatrixDetPrimeExistsPred2 D}
    (v : ∀ i, k ∣ w i) (m : ∀ i, PolynomialRingsNs2058 D (w i) (f' i)) : ∃ f : ι → IsMatrixDetPrimeExistsPred2 D, (∀ i, PolynomialRingsNs2058 D (w i) (f i) ∧ K.J c (w i) (f i) (f' i)) ∧
      ∀ x ∈ D.X, ∃ d : CoreArithmeticNs3204 D, d.σ = c.σ ∧ d.y = x ∧ K.CombinatoricsGraphNs80 d k θ θ ∧ ∀ i, K.J d (w i) (f i) (f' i) := by
  obtain ⟨c', a1, -, -, -, -, polynomial_rings_exists_lem_148⟩ := (H.det_deriv_eq_lem_6 D K c).2.2.2.2.2.2.1
  obtain ⟨f, p, q⟩ := up H B (c := c') (fun i => (polynomial_rings_exists_lem_148 _ _ _).1 (IsDerivExistsPred14 i)) (fun x hx => by
    obtain ⟨d, d1, d2, d3⟩ := (t x hx).1
    obtain ⟨d', mvpoly_poly_eq_lem_1986, -, polynomial_rings_eq_lem_3516, -, -, val_fld_2500⟩ := (H.det_deriv_eq_lem_6 D K d).2.2.2.2.2.2.1
    exact ⟨d', by rw [mvpoly_poly_eq_lem_1986, a1, d1], polynomial_rings_eq_lem_3516.trans d2, fun i => (val_fld_2500 _ _ _).1 (d3 i)⟩) v m
  refine ⟨f, fun i => (p i).imp_right (polynomial_rings_exists_lem_148 _ _ _).2, fun x hx => ?_⟩
  obtain ⟨d, ⟨d1, d2, d3⟩, core_arithmetic_le_lem_3474⟩ := q x hx
  obtain ⟨d', mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, -, -, -, val_fld_2500⟩ := (H.det_deriv_eq_lem_6 D K d).2.2.2.2.2.2.1
  exact ⟨d', by rw [mvpoly_poly_eq_lem_1986, d1, a1]; rfl, polynomial_rings_eq_lem_4406.trans d2, fun i => (val_fld_2500 _ _ _).1 (d3 i), fun i => (val_fld_2500 _ _ _).1 (core_arithmetic_le_lem_3474 i)⟩

end PureShimura.MatrixLinearNs826.CoreArithmeticNs3436
