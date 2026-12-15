import Proofs.CoreArithmetic.CoreArithmeticNs322PolynomialRingsRing

set_option autoImplicit false
noncomputable section
namespace PureShimura.N.MatrixLinearNs2780
open Matrix Complex Filter Topology PureShimura.PolynomialRingsNs280 MatrixLinearNs642.B PureShimura.N.CoreArithmeticNs322
variable {D : PolynomialRingsNs280} (a : D.MatrixLinearNs1498)

section
variable (R : Type) [CommRing R]
def matrixMatrixDef_34 : (Fin a.m → R) →ₗ[R] IsPolynomialRingsEqPred490 D.n R := Fintype.linearCombination R fun j i => (a.N j i : R)
variable {R}
theorem matrix_sum_eq_lem_182 (z : Fin a.m → R) : matrixMatrixDef_34 a R z = ∑ j, z j • fun i => (a.N j i : R) := Fintype.linearCombination_apply _ _ _
theorem linear_recurrence_eq_lem_84 (y : IsPolynomialRingsEqPred490 D.n ℤ) : (ad D.L R fun i => y i) = (Int.castRingHom R).mapMatrix (ad D.L ℤ y) := by
  ext p q
  simp only [ad, Matrix.sum_apply, Matrix.smul_apply, RingHom.mapMatrix_apply, map_apply, smul_eq_mul, eq_intCast,
    Int.cast_sum, Int.cast_mul, Int.cast_id]
theorem matrix_sum_eq_zero_lem_2 (z : Fin a.m → R) : ad D.L R (matrixMatrixDef_34 a R z) = ∑ j, z j • (Int.castRingHom R).mapMatrix (ad D.L ℤ (a.N j)) := by
  rw [matrix_sum_eq_lem_182, matrix_linear_eq_lem_13338, map_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [map_smul, ← matrix_linear_eq_lem_13338, linear_recurrence_eq_lem_84]
theorem witt_subspace_exists_lem_2 (z : Fin a.m → R) : ad D.L R (matrixMatrixDef_34 a R z) ^ 3 = 0 := by
  simp only [pow_three', matrix_sum_eq_zero_lem_2, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, ← map_mul,
    fun i j k => (a.polynomialRingsDef_124 i j k).2, map_zero, smul_zero, Finset.sum_const_zero]
theorem polynomialRingsDef_124 (z z' : Fin a.m → R) : ad D.L R (matrixMatrixDef_34 a R z) *ᵥ matrixMatrixDef_34 a R z' = 0 := by
  have : ∀ i j, (Int.castRingHom R).mapMatrix (ad D.L ℤ (a.N i)) *ᵥ (fun k => (a.N j k : R)) = 0 := fun i j => funext fun k =>
    ((Int.castRingHom R).map_mulVec _ _ k).symm.trans (by rw [(a.polynomialRingsDef_124 i j i).1]; exact map_zero _)
  rw [matrix_sum_eq_zero_lem_2, matrix_sum_eq_lem_182]
  simp only [sum_mulVec, mulVec_sum, smul_mulVec, mulVec_smul, this, smul_zero, Finset.sum_const_zero]
end
theorem matrix_linear_eq_zero_lem_604 (z : Fin a.m → ℂ) : a.sumDef_266 z = matrixMatrixDef_34 a ℂ z := (matrix_sum_eq_lem_182 a z).symm

theorem propIndicator {t : Fin a.m → ℝ} (e : matrixMatrixDef_34 a ℝ t = 0) : t = 0 := by
  have i0 : LinearIndependent ℤ fun j i => (a.N j i : ℚ) := Fintype.linearIndependent_iff.2 fun x h =>
    Fintype.linearIndependent_iff.1 a.ind x (funext fun i => Int.cast_injective (α := ℚ) (by simpa using congrFun h i))
  refine funext (Fintype.linearIndependent_iff.1 ((linearIndependent_algebraMap_comp_iff (S := ℝ)).2
    ((LinearIndependent.iff_fractionRing ℤ ℚ).1 i0)) t (funext fun i => ?_))
  simpa [matrix_sum_eq_lem_182] using congrFun e i

theorem matrix_linear_eq_zero_lem_404 {y : IsPolynomialRingsEqPred490 D.n ℝ} (h : y ∈ D.X) {s t : Fin a.m → ℝ}
    (e : ad D.L ℝ y *ᵥ matrixMatrixDef_34 a ℝ s = ad D.L ℝ y ^ 2 *ᵥ matrixMatrixDef_34 a ℝ t) : t = 0 := by
  refine propIndicator a (by_contra fun n => ?_)
  have p := (convex_measure_iff_lem_96 h).2.dotProduct_mulVec_pos n
  have t0 : (ad D.L ℝ (matrixMatrixDef_34 a ℝ t) * ad D.L ℝ (matrixMatrixDef_34 a ℝ t)).trace = 0 :=
    (isNilpotent_trace_of_isNilpotent ((Commute.refl _).isNilpotent_mul_left ⟨3, witt_subspace_exists_lem_2 a t⟩)).eq_zero
  rw [star_trivial, neg_mulVec, ← mulVec_mulVec, add_mulVec, one_mulVec, smul_mulVec, ← e, mulVec_add, dotProduct_neg,
    dotProduct_add, matrix_linear_eq_lem_12614, t0, matrix_eq_lem_1910 y, mulVec_smul, mulVec_neg, mulVec_mulVec, eq_neg_of_add_eq_zero_right (matrix_eq_zero_lem_202 (L := D.L) (matrixMatrixDef_34 a ℝ s)),
    neg_mulVec, neg_neg, ← mulVec_mulVec, dotProduct_smul, dotProduct_mulVec, vecMul_transpose, polynomialRingsDef_124] at p
  simp at p

theorem matrix_linear_eq_lem_12538 (A : CoreArithmeticNs1920 D.n ℝ) (v : IsPolynomialRingsEqPred490 D.n ℝ) : A.map ofReal *ᵥ mvpoly_poly_eq_lem_10 v = mvpoly_poly_eq_lem_10 (A *ᵥ v) :=
  funext fun i => (ofRealHom.map_mulVec A v i).symm
theorem matrix_linear_eq_zero_lem_70 (z : Fin a.m → ℂ) : matrixMatrixDef_34 a ℂ z = mvpoly_poly_eq_lem_10 (matrixMatrixDef_34 a ℝ fun j => (z j).re) + I • mvpoly_poly_eq_lem_10 (matrixMatrixDef_34 a ℝ fun j => (z j).im) :=
  funext fun i => by
    simp only [matrix_sum_eq_lem_182, mvpoly_poly_eq_lem_10, Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ofReal_sum, ofReal_mul, ofReal_intCast,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by linear_combination (-(a.N j i : ℂ)) * re_add_im (z j)

theorem inj {y : IsPolynomialRingsEqPred490 D.n ℝ} (h : y ∈ D.X) {z : Fin a.m → ℂ} (e : D.pm y *ᵥ matrixMatrixDef_34 a ℂ z = 0) : z = 0 := by
  rw [pm, smul_mulVec, smul_eq_zero_iff_right (inv_ne_zero two_ne_zero), sub_mulVec, sub_eq_zero, smul_mulVec, pow_two,
    ← mulVec_mulVec, matrix_linear_eq_zero_lem_70, matrix_eq_lem_994] at e
  simp only [mulVec_add, mulVec_smul, matrix_linear_eq_lem_12538, mulVec_mulVec, ← pow_two] at e
  have e1 := matrix_linear_eq_zero_lem_404 a h (s := fun j => (z j).re) (t := fun j => (z j).im) (funext fun i => by
    simpa [mvpoly_poly_eq_lem_10] using congrArg im (congrFun e i))
  have e2 := matrix_linear_eq_zero_lem_404 a h (s := -fun j => (z j).im) (t := fun j => (z j).re) (funext fun i => by
    rw [map_neg, mulVec_neg]
    simpa [mvpoly_poly_eq_lem_10] using congrArg re (congrFun e i))
  exact funext fun j => Complex.ext (congrFun e2 j) (congrFun e1 j)

theorem convex_measure_eq_of_measurable_lem_2 {x : IsPolynomialRingsEqPred490 D.n ℝ} (h : x ∈ D.X) : ∃ (k : ℕ) (ξ : Fin k → IsPolynomialRingsEqPred490 D.n ℂ) (l : IsPolynomialRingsEqPred490 D.n ℂ →ₗ[ℂ] (Fin a.m → ℂ) × (Fin k → ℂ)),
    (∀ i, D.pm x *ᵥ ξ i = ξ i) ∧ (∀ p : (Fin a.m → ℂ) × (Fin k → ℂ), l (D.pm x *ᵥ matrixMatrixDef_34 a ℂ p.1 + ∑ i, p.2 i • ξ i) = p) ∧
      Set.InjOn l {w | D.pm x *ᵥ w = w} := by
  have s : D.pm x * D.pm x = D.pm x := core_arithmetic_eq_zero_lem_696 (convexMeasureDef_696 h)
  let f := (D.pm x).mulVecLin ∘ₗ matrixMatrixDef_34 a ℂ
  obtain ⟨W, hW⟩ := f.range.exists_isCompl
  let W' := W ⊓ LinearMap.eqLocus (D.pm x).mulVecLin LinearMap.id
  let b := Module.finBasis ℂ W'
  let T := f.coprod (W'.subtype ∘ₗ b.equivFun.symm.toLinearMap)
  have hT : ∀ p, T p = D.pm x *ᵥ matrixMatrixDef_34 a ℂ p.1 + ∑ i, p.2 i • (b i).1 := fun p => by simp [T, f]
  obtain ⟨l, hl⟩ := T.exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 fun p e => by
    have e' : f p.1 + (b.equivFun.symm p.2).1 = 0 := e
    have z : f p.1 = 0 := Submodule.disjoint_def.1 hW.disjoint _ ⟨_, rfl⟩ (by
      rw [eq_neg_of_add_eq_zero_left e']
      exact neg_mem (b.equivFun.symm p.2).2.1)
    rw [z, zero_add] at e'
    exact Prod.ext (inj a h z) (b.equivFun.symm.map_eq_zero_iff.1 (Subtype.ext e')))
  have mvpoly_poly_ideal_mem_lem_34 : ∀ w, D.pm x *ᵥ w = w → ∃ p, T p = w := fun w e => by
    obtain ⟨_, ⟨z, rfl⟩, w', m, rfl⟩ := Submodule.mem_sup.1 (hW.sup_eq_top.ge (Submodule.mem_top (x := w)))
    rw [mulVec_add, show D.pm x *ᵥ f z = f z from (mulVec_mulVec _ _ _).trans (congrArg (· *ᵥ _) s)] at e
    exact ⟨(z, b.equivFun ⟨w', m, add_left_cancel e⟩), congrArg (f z + ·.1) (b.equivFun.symm_apply_apply _)⟩
  refine ⟨_, fun i => (b i).1, l, fun i => (b i).2.2, fun p => hT p ▸ LinearMap.congr_fun hl p, fun w m w' m' e => ?_⟩
  obtain ⟨p, rfl⟩ := mvpoly_poly_ideal_mem_lem_34 w m
  obtain ⟨p', rfl⟩ := mvpoly_poly_ideal_mem_lem_34 w' m'
  exact congrArg T ((LinearMap.congr_fun hl p).symm.trans (e.trans (LinearMap.congr_fun hl p')))

variable {k : ℕ} (ξ : Fin k → IsPolynomialRingsEqPred490 D.n ℂ)
def G (p : (Fin a.m → ℂ) × (Fin k → ℂ)) : CoreArithmeticNs1920 D.n ℂ := D.e2 (a.sumDef_266 p.1) * D.e2 (∑ i, p.2 i • ξ i)
theorem matrix_linear_eq_lem_1728 : D.e2 0 = 1 := by rw [e2, matrix_linear_eq_lem_13338, map_zero]; simp
theorem convex_measure_eq_zero_lem_32 : G a ξ 0 = 1 := by simp [G, MatrixLinearNs1498.sumDef_266, matrix_linear_eq_lem_1728]
theorem matrix_linear_eq_lem_14042 {X : Type} {𝓡 : Subalgebra ℂ (X → ℂ)} {p : X → (Fin a.m → ℂ) × (Fin k → ℂ)} (h : MatrixLinearNs2564 𝓡 fun x => (p x).1)
    (h' : MatrixLinearNs2564 𝓡 fun x => (p x).2) : PolynomialRingsRingNs 𝓡 fun x => G a ξ (p x) := (h.artin_galois_eq_lem_88 _).e2.mul (h'.artin_galois_eq_lem_88 _).e2
theorem discr_eq_zero_lem (p : (Fin a.m → ℂ) × (Fin k → ℂ)) : AnalyticAt ℂ (F := CoreArithmeticNs2252 D.n) (G a ξ) p :=
  (matrix_linear_eq_lem_14042 a ξ (core_arithmetic_iff_lem_476.2 analyticAt_fst) (core_arithmetic_iff_lem_476.2 analyticAt_snd)).matrix_linear_eq_lem_6810
theorem tendsto_sum_eq_lem : Tendsto (G a ξ) (𝓝 0) (𝓝 1) := by
  rw [← convex_measure_eq_zero_lem_32 a ξ]
  exact (discr_eq_zero_lem a ξ 0).continuousAt
variable {ξ}
theorem sum_eq_lem_76 {x : IsPolynomialRingsEqPred490 D.n ℝ} (hξ : ∀ i, D.pm x *ᵥ ξ i = ξ i) (u : Fin k → ℂ) : D.pm x *ᵥ ∑ i, u i • ξ i = ∑ i, u i • ξ i := by
  simp only [mulVec_sum, mulVec_smul, hξ]
theorem matrix_linear_mem_lem_592 (artinGaloisDef_260 : IsArtinGaloisExistsPred448) (z : Fin a.m → ℂ) : MatrixLinearNs34 D (D.e2 (a.sumDef_266 z)) := (artinGaloisDef_260 D).1 _ (matrix_linear_eq_zero_lem_604 a z ▸ witt_subspace_exists_lem_2 a z)
theorem matrix_linear_prop_lem_1686 (artinGaloisDef_260 : IsArtinGaloisExistsPred448) {x : IsPolynomialRingsEqPred490 D.n ℝ} (h : x ∈ D.X) (hξ : ∀ i, D.pm x *ᵥ ξ i = ξ i) (p : (Fin a.m → ℂ) × (Fin k → ℂ)) :
    MatrixLinearNs34 D (G a ξ p) := matrix_linear_eq_lem_2506 (matrix_linear_mem_lem_592 a artinGaloisDef_260 _) ((artinGaloisDef_260 D).1 _ (((artinGaloisDef_260 D).2.2 x h).2.1 _ (sum_eq_lem_76 hξ _)))
theorem deriv_prop_lem_14 (p : (Fin a.m → ℂ) × (Fin k → ℂ)) :
    fderiv ℂ (F := CoreArithmeticNs2252 D.n) (G a ξ) 0 p = ad D.L ℂ (matrixMatrixDef_34 a ℂ p.1 + ∑ i, p.2 i • ξ i) := by
  have e : ∀ (t : ℂ) Z, D.e2 (t • Z) = 1 + t • (ad D.L ℂ Z + t • (2 : ℂ)⁻¹ • ad D.L ℂ Z ^ 2) := fun t Z => by
    rw [e2, matrix_linear_eq_lem_13338, map_smul, ← matrix_linear_eq_lem_13338, _root_.smul_pow]
    module
  have i : (fun t : ℂ => t) ∈ coreArithmeticDef_1116 (0 : ℂ) := analyticAt_id
  have n : ∀ Z, PolynomialRingsRingNs (coreArithmeticDef_1116 (0 : ℂ)) fun t => ad D.L ℂ Z + t • (2 : ℂ)⁻¹ • ad D.L ℂ Z ^ 2 := fun Z =>
    (PolynomialRingsRingNs.const _).add (PolynomialRingsRingNs.smul i (PolynomialRingsRingNs.const _))
  refine (deriv_eq_lem_6 (F := CoreArithmeticNs2252 D.n) (c := (1 : CoreArithmeticNs1920 D.n ℂ)) (discr_eq_zero_lem a ξ 0).differentiableAt (((n (matrixMatrixDef_34 a ℂ p.1)).add (n (∑ i, p.2 i • ξ i))).add
    (PolynomialRingsRingNs.smul i ((n (matrixMatrixDef_34 a ℂ p.1)).mul (n (∑ i, p.2 i • ξ i))))).matrix_linear_eq_lem_6810.differentiableAt fun t => ?_).trans ?_
  · have : ∀ A B : CoreArithmeticNs1920 D.n ℂ, (1 + t • A) * (1 + t • B) = 1 + t • (A + B + t • (A * B)) := fun A B => by
      simp only [mul_add, add_mul, one_mul, mul_one, smul_mul_assoc, mul_smul_comm]
      module
    refine Eq.trans ?_ (this _ _)
    rw [zero_add, ← e, ← e, G, matrix_linear_eq_zero_lem_604, Prod.smul_fst, map_smul, Finset.smul_sum]
    simp only [Prod.smul_snd, Pi.smul_apply, smul_assoc]
    rfl
  · rw [matrix_linear_eq_lem_13338 (_ + _), map_add]
    simp only [zero_smul, add_zero]
    rfl

theorem slice : IsTensorLiouvilleEqPred38 := fun ch artinGaloisDef_260 abelian_heights_le_lem_94 D a x₀ h => by
  obtain ⟨k, ξ, l, hξ, hl, absDef_184⟩ := convex_measure_eq_of_measurable_lem_2 a h
  obtain ⟨Φ, core_arithmetic_mem_of_det_lem, det_deriv_ne_zero_lem, val_fld_2292⟩ := abelian_heights_le_lem_94 D x₀ h x₀ h
  obtain ⟨c1, c2⟩ := (ch D).1 x₀ h
  obtain ⟨-, n, -, c⟩ := (artinGaloisDef_260 D).2.2 x₀ h
  have ev : ∀ᶠ p in 𝓝 0, ∃ y, IsTensorLiouvilleMemPred2 D (G a ξ p) x₀ y ∧ D.co x₀ y = Φ (G a ξ p) :=
    ((tendsto_sum_eq_lem a ξ).eventually (val_fld_2292 _ univ_mem)).mono fun p e =>
      let ⟨y, _, e'⟩ := e (matrix_linear_prop_lem_1686 a artinGaloisDef_260 h hξ p)
      ⟨y, e'⟩
  rw [← convex_measure_eq_zero_lem_32 a ξ] at core_arithmetic_mem_of_det_lem det_deriv_ne_zero_lem
  have S : HasStrictFDerivAt (fun p => l (Φ (G a ξ p))) 
      (ContinuousLinearEquiv.refl ℂ ((Fin a.m → ℂ) × (Fin k → ℂ))).toContinuousLinearMap 0 := by
    refine (l.toContinuousLinearMap.hasStrictFDerivAt.comp 0
      (core_arithmetic_mem_of_det_lem.hasStrictFDerivAt.comp 0 (discr_eq_zero_lem a ξ 0).hasStrictFDerivAt)).congr_fderiv (ContinuousLinearMap.ext fun p => ?_)
    change l (fderiv ℂ Φ (G a ξ 0) (fderiv ℂ (F := CoreArithmeticNs2252 D.n) (G a ξ) 0 p)) = p
    rw [deriv_prop_lem_14, det_deriv_ne_zero_lem _ rfl, mulVec_add, sum_eq_lem_76 hξ, hl]
  refine ⟨k, ξ, hξ, fun O hO => ?_, _, ev.and S.eventually_left_inverse, fun p ⟨⟨y, t, e⟩, i⟩ p' ⟨⟨y', t', e'⟩, i'⟩ x u u' => ?_⟩
  · obtain ⟨y, t, e⟩ := ev.self_of_nhds
    rw [convex_measure_eq_zero_lem_32] at t
    rw [(c _ _ matrix_linear_eq_zero_lem_90 (det_ne_zero_lem_2 h)).1 y t] at e
    have m := image_mem_map (m := fun p => l (Φ (G a ξ p))) (inter_mem hO ev)
    rw [S.map_nhds_eq_of_equiv, ← e] at m
    filter_upwards [(l.continuous_of_finiteDimensional.continuousAt.comp_continuousWithinAt (c1 x₀ h)) m,
      self_mem_nhdsWithin] with x ⟨p, ⟨o, y, t, e⟩, f⟩ hx
    have := absDef_184 (c2 y t.1).1 (c2 x hx).1 ((congrArg l e).trans f)
    exact ⟨p, o, (c _ _ ((artinGaloisDef_260 D).1 _ (n _ (c2 x hx).1)) (c2 x hx).2.1).1 y (this ▸ (c2 y t.1).2.1) ▸ t⟩
  · rw [← i, ← i', ← e, ← e', ← (c _ _ (matrix_linear_prop_lem_1686 a artinGaloisDef_260 h hξ p) t).1 x u, ← (c _ _ (matrix_linear_prop_lem_1686 a artinGaloisDef_260 h hξ p') t').1 x u']

end PureShimura.N.MatrixLinearNs2780
