import Proofs.CoreArithmetic.CoreArithmeticNs2522CoreArithmetic1590
import Proofs.TorusFourier.CoreArithmeticNs2522TorusFourierNs6

namespace CoreArithmeticNs2522

open CoreArithmeticNs1168.K CoreArithmeticNs1168.K.PolynomialRingsNs1402 PolynomialRingsNs410 Matrix

variable {g h k j n : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {W : Matrix (Fin h) (Fin h) ℂ} {κ ν ν' : ℂ} {R : Subring ℂ}
  {x z : V (Fin h)} {B B' : V (Fin h) → V (Fin h) → ℝ} {F G : V (Fin h) → ℂ} {v w : V (Fin h) →ₗ[ℝ] V (Fin h)}
  {Γ : Subgroup (RingAut ℂ)} {X : PolynomialRingsNs1366 g k Γ} {N Q' : V (Fin g) →ₗ[ℝ] V (Fin h)} {Q : V (Fin h) →ₗ[ℝ] V (Fin g)}
  {q : ℕ}

private theorem core_arithmetic_eq_lem_5014 (φ : V (Fin h) →ₗ[ℝ] ℝ) : ∃ x, ∀ c, sym x c = φ c := by
  refine ⟨(fun i => φ (0, Pi.single i 1), fun i => -φ (Pi.single i 1, 0)), fun c => ?_⟩
  have e : c = ∑ i, c.2 i • ((0, Pi.single i 1) : V (Fin h)) + ∑ i, c.1 i • (Pi.single i 1, 0) := by
    ext i <;> simp [Prod.fst_sum, Prod.snd_sum, Pi.single_apply]
  conv_rhs => rw [e]
  simp only [map_add, map_sum, map_smul]
  simp [sym, dotProduct, mul_comm]

private theorem core_arithmetic_eq_zero_lem_398 (hW : MatrixLinearNs1282 W) : ∃ J : V (Fin h) → V (Fin h),
    (∀ a, convex_measure_exists_lem_240 W (J a) = Complex.I • convex_measure_exists_lem_240 W a) ∧ (∀ a b, sym (J a) b = sym (J b) a) ∧
      ∀ a, sym (J a) a = 0 → a = 0 := by
  obtain ⟨P, hP⟩ := hW.polynomial_rings_prop_lem_1754
  obtain ⟨J, matrix_eq_zero_lem_168⟩ : ∃ J : V (Fin h) → V (Fin h), ∀ a, convex_measure_exists_lem_240 W (J a) = Complex.I • convex_measure_exists_lem_240 W a :=
    ⟨fun a => P.symm (Complex.I • P a), fun a => by rw [← hP, P.apply_symm_apply]⟩
  have im : ∀ a, (fun i => (convex_measure_exists_lem_240 W a i).im) = W.map Complex.im *ᵥ a.1 := fun a => by
    rw [← matrix_linear_eq_lem_12622]
    funext i
    simp [convex_measure_exists_lem_240, artinGaloisDef_132]
  have re : ∀ a, (fun i => (convex_measure_exists_lem_240 W a i).re) = W.map Complex.im *ᵥ (J a).1 := fun a => by
    rw [← im, matrix_eq_zero_lem_168]
    funext i
    simp
  have val_exists_of_sum_lem_8 : ∀ a, J (J a) = -a := fun a => P.injective (by
    rw [map_neg, hP, matrix_eq_zero_lem_168, matrix_eq_zero_lem_168, smul_smul, Complex.I_mul_I, neg_one_smul])
  have form : ∀ a b, sym a b = a.1 ⬝ᵥ W.map Complex.im *ᵥ (J b).1 - b.1 ⬝ᵥ W.map Complex.im *ᵥ (J a).1 := by
    intro a b
    have e := congrArg Complex.re (matrix_linear_eq_lem_12170 hW.1 (artinGaloisDef_132 a.1) (artinGaloisDef_132 b.1))
    rw [← re, ← re]
    simp only [convex_measure_exists_lem_240, artinGaloisDef_132, dotProduct, Complex.re_sum, Complex.re_ofReal_mul, Pi.add_apply, Complex.add_re,
      Complex.ofReal_re, mul_add, Finset.sum_add_distrib, sym] at e ⊢
    rw [e, Finset.sum_congr rfl fun i _ => mul_comm (a.2 i) (b.1 i)]
    ring
  have swap : ∀ x y : Fin h → ℝ, x ⬝ᵥ W.map Complex.im *ᵥ y = y ⬝ᵥ W.map Complex.im *ᵥ x := fun x y => by
    rw [dotProduct_mulVec, ← mulVec_transpose, (hW.1.map _).eq, dotProduct_comm]
  have value : ∀ a b, sym (J a) b =
      (J a).1 ⬝ᵥ W.map Complex.im *ᵥ (J b).1 + b.1 ⬝ᵥ W.map Complex.im *ᵥ a.1 := fun a b => by
    rw [form, val_exists_of_sum_lem_8, Prod.fst_neg, mulVec_neg, dotProduct_neg, sub_neg_eq_add]
  refine ⟨J, matrix_eq_zero_lem_168, fun a b => by rw [value, value, swap, swap b.1], fun a e => ?_⟩
  rw [value, add_eq_zero_iff_of_nonneg (by simpa using hW.2.posSemidef.dotProduct_mulVec_nonneg (J a).1)
    (by simpa using hW.2.posSemidef.dotProduct_mulVec_nonneg a.1)] at e
  have zero : ∀ x : Fin h → ℝ, x ⬝ᵥ W.map Complex.im *ᵥ x = 0 → x = 0 := fun x k => by
    by_contra ne
    exact (hW.2.dotProduct_mulVec_pos ne).ne' (by simpa using k)
  refine P.map_eq_zero_iff.1 (funext fun i => Complex.ext ?_ ?_)
  · simpa [hP, zero _ e.1] using congrFun (re a) i
  · simpa [hP, zero _ e.2] using congrFun (im a) i

private theorem core_arithmetic_eq_of_matrix_lem_826 (hW : MatrixLinearNs1282 W) {J : V (Fin g) → V (Fin g)} {J' : V (Fin h) → V (Fin h)}
    (matrix_eq_zero_lem_168 : ∀ a, convex_measure_exists_lem_240 Ω (J a) = Complex.I • convex_measure_exists_lem_240 Ω a) (hJ' : ∀ a, convex_measure_exists_lem_240 W (J' a) = Complex.I • convex_measure_exists_lem_240 W a)
    (hN : ∃ M : Matrix _ _ ℂ, ∀ a, convex_measure_exists_lem_240 W (N a) = M *ᵥ convex_measure_exists_lem_240 Ω a) (a : V (Fin g)) : N (J a) = J' (N a) := by
  obtain ⟨P, hP⟩ := hW.polynomial_rings_prop_lem_1754
  obtain ⟨M, hM⟩ := hN
  exact P.injective (by rw [hP, hM, matrix_eq_zero_lem_168, hJ', hM, mulVec_smul])

theorem core_arithmetic_eq_lem_1220 (e : ∀ a, sym x a = sym z a) : x = z := by
  ext i
  · simpa [sym, dotProduct, Pi.single_apply] using e (0, Pi.single i 1)
  · simpa [sym, dotProduct, Pi.single_apply] using e (Pi.single i 1, 0)

theorem core_arithmetic_eq_lem_4966 : CoreArithmeticNs1914 W 0 := by
  refine ⟨⟨0, fun a => ?_⟩, fun _ => ⟨0, matrix_linear_eq_zero_lem_854.symm⟩⟩
  funext i
  simp [convex_measure_exists_lem_240, artinGaloisDef_132, mulVec, dotProduct]

theorem CoreArithmeticNs1914.comp (core_arithmetic_eq_lem_15176 : CoreArithmeticNs1914 W v) (hw : CoreArithmeticNs1914 W w) : CoreArithmeticNs1914 W (v ∘ₗ w) := by
  obtain ⟨M, hM⟩ := core_arithmetic_eq_lem_15176.complex
  obtain ⟨M', hM'⟩ := hw.complex
  refine ⟨⟨M * M', fun a => by rw [LinearMap.comp_apply, hM, hM', mulVec_mulVec]⟩, fun l => ?_⟩
  obtain ⟨m, e⟩ := hw.integral l
  rw [LinearMap.comp_apply, e]
  exact core_arithmetic_eq_lem_15176.integral m

theorem CoreArithmeticNs1914.tensor_liouville_exists_of_matrix_lem (core_arithmetic_eq_lem_15176 : CoreArithmeticNs1914 W v) (hW : MatrixLinearNs1282 W) :
    ∃ w, CoreArithmeticNs1914 W w ∧ ∀ a c, sym (w a) c = sym a (v c) := by
  choose u hu using fun a : V (Fin h) => core_arithmetic_eq_lem_5014
    { toFun c := sym a (v c)
      map_add' c d := by rw [map_add, matrix_linear_eq_lem_9632]
      map_smul' t c := by rw [map_smul, matrix_linear_eq_lem_7888]; rfl }
  replace hu : ∀ a c, sym (u a) c = sym a (v c) := hu
  let w : V (Fin h) →ₗ[ℝ] V (Fin h) :=
    { toFun := u
      map_add' a b := core_arithmetic_eq_lem_1220 fun c => by rw [matrix_linear_eq_lem_10454, hu, hu, hu, matrix_linear_eq_lem_10454]
      map_smul' t a := core_arithmetic_eq_lem_1220 fun c => by rw [matrix_linear_eq_lem_5380, hu, hu, matrix_linear_eq_lem_5380]; rfl }
  refine ⟨w, ⟨?_, fun l => torus_fourier_exists_lem_2 fun m => ?_⟩, hu⟩
  · obtain ⟨J, matrix_eq_zero_lem_168, symm, -⟩ := core_arithmetic_eq_zero_lem_398 hW
    obtain ⟨P, hP⟩ := hW.polynomial_rings_prop_lem_1754
    have comm : ∀ a, w (J a) = J (w a) := fun a => core_arithmetic_eq_lem_1220 fun c => by
      change sym (u _) _ = sym (J (u a)) c
      rw [hu, symm, ← core_arithmetic_eq_of_matrix_lem_826 hW matrix_eq_zero_lem_168 matrix_eq_zero_lem_168 core_arithmetic_eq_lem_15176.complex, matrix_linear_eq_zero_lem_214, ← hu, ← matrix_linear_eq_zero_lem_214, symm]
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
    exact ⟨_, by rw [matrix_linear_eq_zero_lem_214]; change -sym (u _) _ = _; rw [hu, e, ← matrix_linear_eq_zero_lem_214, matrix_linear_eq_lem_4696]⟩

theorem PolynomialRingsNs1366.CoreArithmeticNs1690.tensor_liouville_exists_of_matrix_lem (r : X.CoreArithmeticNs1690 W N Q' Q q n) : CoreArithmeticNs1914 W (N ∘ₗ Q) ∧
    ∃ w, CoreArithmeticNs1914 W w ∧ (∀ a c, sym (w a) c = sym a (N (Q c))) ∧ ∃ m : ℕ, m ≠ 0 ∧ ∀ a, N (Q (w (N a))) = m • N a := by
  have matrixDef_710 : CoreArithmeticNs1914 W (N ∘ₗ Q) := by
    obtain ⟨M, hM⟩ := r.nat_deg_ne_zero_of_coeff_lem.1.1
    obtain ⟨M', hM'⟩ := r.nat_deg_ne_zero_of_coeff_lem.2.2.1
    refine ⟨⟨M * M', fun a => by rw [LinearMap.comp_apply, hM, hM', mulVec_mulVec]⟩, fun l => ?_⟩
    obtain ⟨m, hm, e⟩ := r.combinatorics_graph_eq_lem_462 l
    rw [LinearMap.comp_apply, e]
    exact r.matrix_linear_mem_lem_2820 m hm
  obtain ⟨w, hw, adj⟩ := matrixDef_710.tensor_liouville_exists_of_matrix_lem r.absDef_314
  have e : ∀ a, w (N a) = Q' a := fun a => core_arithmetic_eq_lem_1220 fun c => by
    rw [adj, LinearMap.comp_apply, r.pullback, r.adjoint]
  refine ⟨matrixDef_710, w, hw, adj, ?_⟩
  obtain rfl | n₀ := eq_or_ne n 0
  · obtain ⟨J, matrix_eq_zero_lem_168, -⟩ := core_arithmetic_eq_zero_lem_398 X.absDef_314
    obtain ⟨J', hJ', -, pos⟩ := core_arithmetic_eq_zero_lem_398 r.absDef_314
    have zero : ∀ a, Q' a = 0 := fun a => pos _ (by
      rw [← core_arithmetic_eq_of_matrix_lem_826 r.absDef_314 matrix_eq_zero_lem_168 hJ' r.nat_deg_ne_zero_of_coeff_lem.2.1.1, r.adjoint, r.square]
      simp [sym])
    refine ⟨1, one_ne_zero, fun a => ?_⟩
    obtain rfl : a = 0 := core_arithmetic_eq_lem_1220 fun c => by
      have := r.adjoint a (N c)
      rw [zero, r.retract] at this
      simpa [sym, r.ne_zero] using this.symm
    simp
  · exact ⟨n, n₀, fun a => by rw [e, r.square, map_nsmul]⟩

end CoreArithmeticNs2522
