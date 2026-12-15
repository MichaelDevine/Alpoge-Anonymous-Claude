import Proofs.TorusFourier.CoreArithmeticNs2522DetNeZero
import Proofs.PolynomialRings.CoreArithmeticNs2522PolynomialRingsExistsPart5
import Proofs.WittSubspace.CoreArithmeticNs2522MatrixMatrix44Part2

section

open ExplicitBounds.TorusFourierNs22
namespace CoreArithmeticNs2522

open Matrix

variable {h : ℕ} (W : Matrix (Fin h) (Fin h) ℂ)

noncomputable def coreArithmeticDef_1590 (κ : ℂ) (k : ℕ) (z : MatrixStruct42 (Fin h)) (l : (Fin h →
    ℤ) × (Fin h → ℤ)) : ℂ :=
  κ * complex_analytic_prop_lem_48 1 (core_arithmetic_eq_lem_118 k l) (matrixDef_518 W) z

structure CoreArithmeticNs1914 (v : MatrixStruct42 (Fin h) →ₗ[ℝ] MatrixStruct42 (Fin h)) : Prop where
  complex : ∃ M : Matrix _ _ ℂ, ∀ a, matrixDef_640 W (v a) = M *ᵥ matrixDef_640 W a
  integral : ∀ l, ∃ m, v (wittSubspaceDef_170 l) = wittSubspaceDef_170 m

structure CoreArithmeticNs596 (R : Subring ℂ) (r t : ℕ) (B : MatrixStruct42 (Fin h) → MatrixStruct42 (Fin h) →
    ℝ) (F : MatrixStruct42 (Fin h) → ℂ) : Prop where
  artin_galois_prop_lem_1672 : ∃ (v : MatrixStruct42 (Fin h) → Fin h → ℂ) (f : (Fin h → ℂ) → ℂ), Differentiable ℂ f ∧
    (∀ a, F a = wittSubspaceDef_304 (v a ⬝ᵥ matrixDef_640 W a) * f (matrixDef_640 W a)) ∧ ∀ a b,
      v a ⬝ᵥ matrixDef_640 W b = v b ⬝ᵥ matrixDef_640 W a + B a b
  period : ∀ l x, wittSubspaceDef_304 (B (r ^ 2 • wittSubspaceDef_170 l) x) * F (x + r ^ 2 • wittSubspaceDef_170 l) =
    ((-1) ^ (l.1 ⬝ᵥ l.2)) ^ t * F x
  value : ∀ (i : ℕ) l, F (core_arithmetic_eq_lem_118 (r ^ i) l) ∈ R

end CoreArithmeticNs2522

end

section

open ExplicitBounds.TorusFourierNs22
namespace CoreArithmeticNs2522

open Matrix

variable {g h k j n : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {W : Matrix (Fin h) (Fin h) ℂ} {κ ν ν' : ℂ}
    {R : Subring ℂ}
  {x z : MatrixStruct42 (Fin h)} {B B' : MatrixStruct42 (Fin h) → MatrixStruct42 (Fin h) →
    ℝ} {F G : MatrixStruct42 (Fin h) → ℂ} {v w : MatrixStruct42 (Fin h) →ₗ[ℝ] MatrixStruct42 (Fin h)}
  {Γ : Subgroup (RingAut ℂ)} {X : PolynomialRingsNs1366 g k Γ} {N Q' : MatrixStruct42 (Fin g) →ₗ[ℝ] MatrixStruct42
    (Fin h)} {Q : MatrixStruct42 (Fin h) →ₗ[ℝ] MatrixStruct42 (Fin g)}
  {q : ℕ}

private theorem core_arithmetic_exists_lem_1272 (φ : MatrixStruct42 (Fin h) →ₗ[ℝ] ℝ) :
    ∃ x, ∀ c, wittSubspaceDef_82 x c = φ c := by
  refine ⟨(fun i => φ (0, Pi.single i 1), fun i => -φ (Pi.single i 1, 0)), fun c => ?_⟩
  have e : c = ∑ i, c.2 i • ((0, Pi.single i 1) : MatrixStruct42 (Fin h)) + ∑ i, c.1 i • (Pi.single i 1,
    0) := by
    ext i <;> simp [Prod.fst_sum, Prod.snd_sum, Pi.single_apply]
  conv_rhs => rw [e]
  simp only [map_add, map_sum, map_smul]
  simp [wittSubspaceDef_82, dotProduct, mul_comm]

private theorem core_arithmetic_eq_zero_lem_398 (hW : ComplexAnalyticNs12 W) :
    ∃ J : MatrixStruct42 (Fin h) → MatrixStruct42 (Fin h),
    (∀ a, matrixDef_640 W (J a) = Complex.I • matrixDef_640 W a) ∧
      (∀ a b, wittSubspaceDef_82 (J a) b = wittSubspaceDef_82 (J b) a) ∧
      ∀ a, wittSubspaceDef_82 (J a) a = 0 → a = 0 := by
  obtain ⟨P, hP⟩ := hW.complex_analytic_eq_lem_676
  obtain ⟨J, matrix_eq_zero_lem_168⟩ : ∃ J : MatrixStruct42 (Fin h) → MatrixStruct42 (Fin h), ∀ a,
    matrixDef_640 W (J a) = Complex.I • matrixDef_640 W a :=
    ⟨fun a => P.symm (Complex.I • P a), fun a => by rw [← hP, P.apply_symm_apply]⟩
  have im : ∀ a, (fun i => (matrixDef_640 W a i).im) = W.map Complex.im *ᵥ a.1 := fun a => by
    rw [← matrix_linear_eq_lem_6370]
    funext i
    simp [matrixDef_640, matrixDef_856]
  have re : ∀ a, (fun i => (matrixDef_640 W a i).re) = W.map Complex.im *ᵥ (J a).1 := fun a => by
    rw [← im, matrix_eq_zero_lem_168]
    funext i
    simp
  have val_exists_of_sum_lem_8 : ∀ a, J (J a) = -a := fun a => P.injective (by
    rw [map_neg, hP, matrix_eq_zero_lem_168, matrix_eq_zero_lem_168, smul_smul, Complex.I_mul_I, neg_one_smul])
  have form : ∀ a b, wittSubspaceDef_82 a b = a.1 ⬝ᵥ W.map Complex.im *ᵥ
    (J b).1 - b.1 ⬝ᵥ W.map Complex.im *ᵥ (J a).1 := by
    intro a b
    have e := congrArg Complex.re (matrix_linear_eq_of_matrix_lem_204 hW.1 (matrixDef_856 a.1)
      (matrixDef_856 b.1))
    rw [← re, ← re]
    simp only [matrixDef_640, matrixDef_856, dotProduct, Complex.re_sum, Complex.re_ofReal_mul,
      Pi.add_apply, Complex.add_re,
      Complex.ofReal_re, mul_add, Finset.sum_add_distrib, wittSubspaceDef_82] at e ⊢
    rw [e, Finset.sum_congr rfl fun i _ => mul_comm (a.2 i) (b.1 i)]
    ring
  have swap : ∀ x y : Fin h → ℝ, x ⬝ᵥ W.map Complex.im *ᵥ y = y ⬝ᵥ W.map Complex.im *ᵥ x :=
    fun x y => by
    rw [dotProduct_mulVec, ← mulVec_transpose, (hW.1.map _).eq, dotProduct_comm]
  have value : ∀ a b, wittSubspaceDef_82 (J a) b =
      (J a).1 ⬝ᵥ W.map Complex.im *ᵥ (J b).1 + b.1 ⬝ᵥ W.map Complex.im *ᵥ a.1 := fun a b => by
    rw [form, val_exists_of_sum_lem_8, Prod.fst_neg, mulVec_neg, dotProduct_neg, sub_neg_eq_add]
  refine ⟨J, matrix_eq_zero_lem_168, fun a b => by rw [value, value, swap, swap b.1], fun a e => ?_⟩
  rw [value, add_eq_zero_iff_of_nonneg (by
    simpa using hW.2.posSemidef.dotProduct_mulVec_nonneg (J a).1)
    (by simpa using hW.2.posSemidef.dotProduct_mulVec_nonneg a.1)] at e
  have zero : ∀ x : Fin h → ℝ, x ⬝ᵥ W.map Complex.im *ᵥ x = 0 → x = 0 := fun x k => by
    by_contra ne
    exact (hW.2.dotProduct_mulVec_pos ne).ne' (by simpa using k)
  refine P.map_eq_zero_iff.1 (funext fun i => Complex.ext ?_ ?_)
  · simpa [hP, zero _ e.1] using congrFun (re a) i
  · simpa [hP, zero _ e.2] using congrFun (im a) i

private theorem core_arithmetic_eq_of_matrix_lem_826 (hW : ComplexAnalyticNs12 W) {J : MatrixStruct42 (Fin g) →
    MatrixStruct42 (Fin g)} {J' : MatrixStruct42 (Fin h) → MatrixStruct42 (Fin h)}
    (matrix_eq_zero_lem_168 : ∀ a, matrixDef_640 Ω (J a) = Complex.I • matrixDef_640 Ω a) (hJ' : ∀ a,
      matrixDef_640 W (J' a) = Complex.I • matrixDef_640 W a)
    (hN : ∃ M : Matrix _ _ ℂ, ∀ a, matrixDef_640 W (N a) = M *ᵥ matrixDef_640 Ω a)
      (a : MatrixStruct42 (Fin g)) : N (J a) = J' (N a) := by
  obtain ⟨P, hP⟩ := hW.complex_analytic_eq_lem_676
  obtain ⟨M, hM⟩ := hN
  exact P.injective (by rw [hP, hM, matrix_eq_zero_lem_168, hJ', hM, mulVec_smul])

theorem core_arithmetic_eq_lem_22420 (e : ∀ a, wittSubspaceDef_82 x a = wittSubspaceDef_82 z a) : x = z := by
  ext i
  · simpa [wittSubspaceDef_82, dotProduct, Pi.single_apply] using e (0, Pi.single i 1)
  · simpa [wittSubspaceDef_82, dotProduct, Pi.single_apply] using e (Pi.single i 1, 0)

theorem core_arithmetic_eq_lem_4966 : CoreArithmeticNs1914 W 0 := by
  refine ⟨⟨0, fun a => ?_⟩, fun _ => ⟨0, core_arithmetic_eq_zero_lem_726.symm⟩⟩
  funext i
  simp [matrixDef_640, matrixDef_856, mulVec, dotProduct]

theorem CoreArithmeticNs1914.comp (core_arithmetic_eq_lem_15176 : CoreArithmeticNs1914 W v) (hw : CoreArithmeticNs1914 W w) :
    CoreArithmeticNs1914 W (v ∘ₗ w) := by
  obtain ⟨M, hM⟩ := core_arithmetic_eq_lem_15176.complex
  obtain ⟨M', hM'⟩ := hw.complex
  refine ⟨⟨M * M', fun a => by rw [LinearMap.comp_apply, hM, hM', mulVec_mulVec]⟩, fun l => ?_⟩
  obtain ⟨m, e⟩ := hw.integral l
  rw [LinearMap.comp_apply, e]
  exact core_arithmetic_eq_lem_15176.integral m

theorem CoreArithmeticNs1914.tensor_liouville_exists_of_matrix_lem (core_arithmetic_eq_lem_15176 : CoreArithmeticNs1914 W v) (hW : ComplexAnalyticNs12 W) :
    ∃ w, CoreArithmeticNs1914 W w ∧ ∀ a c, wittSubspaceDef_82 (w a) c = wittSubspaceDef_82 a (v c) := by
  choose u hu using fun a : MatrixStruct42 (Fin h) => core_arithmetic_exists_lem_1272
    { toFun c := wittSubspaceDef_82 a (v c)
      map_add' c d := by rw [map_add, core_arithmetic_eq_lem_17964]
      map_smul' t c := by rw [map_smul, core_arithmetic_eq_lem_21946]; rfl }
  replace hu : ∀ a c, wittSubspaceDef_82 (u a) c = wittSubspaceDef_82 a (v c) := hu
  let w : MatrixStruct42 (Fin h) →ₗ[ℝ] MatrixStruct42 (Fin h) :=
    { toFun := u
      map_add' a b := core_arithmetic_eq_lem_22420 fun c => by
        rw [core_arithmetic_eq_lem_16490, hu, hu, hu, core_arithmetic_eq_lem_16490]
      map_smul' t a := core_arithmetic_eq_lem_22420 fun c => by
        rw [core_arithmetic_eq_lem_12668, hu, hu, core_arithmetic_eq_lem_12668]; rfl }
  refine ⟨w, ⟨?_, fun l => torus_fourier_exists_lem fun m => ?_⟩, hu⟩
  · obtain ⟨J, matrix_eq_zero_lem_168, symm, -⟩ := core_arithmetic_eq_zero_lem_398 hW
    obtain ⟨P, hP⟩ := hW.complex_analytic_eq_lem_676
    have comm : ∀ a, w (J a) = J (w a) := fun a => core_arithmetic_eq_lem_22420 fun c => by
      change wittSubspaceDef_82 (u _) _ = wittSubspaceDef_82 (J (u a)) c
      rw [hu, symm, ← core_arithmetic_eq_of_matrix_lem_826 hW matrix_eq_zero_lem_168 matrix_eq_zero_lem_168 core_arithmetic_eq_lem_15176.complex, core_arithmetic_eq_zero_lem_1002, ← hu,
        ← core_arithmetic_eq_zero_lem_1002, symm]
    have unit : ∀ y, P (w (P.symm (Complex.I • y))) = Complex.I • P (w (P.symm y)) := fun y => by
      have : P.symm (Complex.I • y) = J (P.symm y) := P.injective (by
        rw [P.apply_symm_apply, hP, matrix_eq_zero_lem_168, ← hP, P.apply_symm_apply])
      rw [this, comm, hP, matrix_eq_zero_lem_168]
    let T : (Fin h → ℂ) →ₗ[ℂ] (Fin h → ℂ) :=
      { toFun y := P (w (P.symm y))
        map_add' y y' := by simp only [map_add]
        map_smul' t y := by
          have e : ∀ y : Fin h → ℂ, t • y = t.re • y + t.im • Complex.I • y := fun y => by
            rw [← Complex.coe_smul, ← Complex.coe_smul, smul_smul, ← add_smul, Complex.re_add_im]
          simp only [RingHom.id_apply, e, map_add, map_smul, unit] }
    refine ⟨LinearMap.toMatrix' T, fun a => ?_⟩
    rw [LinearMap.toMatrix'_mulVec, ← hP]
    simp [T]
  · obtain ⟨m', e⟩ := core_arithmetic_eq_lem_15176.integral m
    exact ⟨_, by rw [core_arithmetic_eq_zero_lem_1002]; change -wittSubspaceDef_82 (u _) _ = _; rw [hu, e,
      ← core_arithmetic_eq_zero_lem_1002,  core_arithmetic_eq_lem_18276]⟩

theorem PolynomialRingsNs1366.CoreArithmeticNs1690.tensor_liouville_exists_of_matrix_lem (r : X.CoreArithmeticNs1690 W N Q' Q q n) :
    CoreArithmeticNs1914 W (N ∘ₗ Q) ∧
    ∃ w, CoreArithmeticNs1914 W w ∧ (∀ a c, wittSubspaceDef_82 (w a) c = wittSubspaceDef_82 a (N (Q c))) ∧
      ∃ m : ℕ, m ≠ 0 ∧ ∀ a, N (Q (w (N a))) = m • N a := by
  have matrixDef_710 : CoreArithmeticNs1914 W (N ∘ₗ Q) := by
    obtain ⟨M, hM⟩ := r.nat_deg_ne_zero_of_coeff_lem.1.1
    obtain ⟨M', hM'⟩ := r.nat_deg_ne_zero_of_coeff_lem.2.2.1
    refine ⟨⟨M * M', fun a => by rw [LinearMap.comp_apply, hM, hM', mulVec_mulVec]⟩, fun l => ?_⟩
    obtain ⟨m, hm, e⟩ := r.combinatorics_graph_eq_lem_462 l
    rw [LinearMap.comp_apply, e]
    exact r.matrix_linear_mem_lem_2820 m hm
  obtain ⟨w, hw, adj⟩ := matrixDef_710.tensor_liouville_exists_of_matrix_lem r.absDef_314
  have e : ∀ a, w (N a) = Q' a := fun a => core_arithmetic_eq_lem_22420 fun c => by
    rw [adj, LinearMap.comp_apply, r.pullback, r.adjoint]
  refine ⟨matrixDef_710, w, hw, adj, ?_⟩
  obtain rfl | n₀ := eq_or_ne n 0
  · obtain ⟨J, matrix_eq_zero_lem_168, -⟩ := core_arithmetic_eq_zero_lem_398 X.absDef_314
    obtain ⟨J', hJ', -, pos⟩ := core_arithmetic_eq_zero_lem_398 r.absDef_314
    have zero : ∀ a, Q' a = 0 := fun a => pos _ (by
      rw [← core_arithmetic_eq_of_matrix_lem_826 r.absDef_314 matrix_eq_zero_lem_168 hJ' r.nat_deg_ne_zero_of_coeff_lem.2.1.1, r.adjoint, r.square]
      simp [wittSubspaceDef_82])
    refine ⟨1, one_ne_zero, fun a => ?_⟩
    obtain rfl : a = 0 := core_arithmetic_eq_lem_22420 fun c => by
      have := r.adjoint a (N c)
      rw [zero, r.retract] at this
      simpa [wittSubspaceDef_82, r.ne_zero] using this.symm
    simp
  · exact ⟨n, n₀, fun a => by rw [e, r.square, map_nsmul]⟩

end CoreArithmeticNs2522

end
