import Proofs.MatrixLinear.CoreArithmeticNs2522MatrixLinearEqPart18
import Proofs.MatrixLinear.CoreArithmeticNs2522MatrixLinearEqPart15
import Proofs.CoreArithmetic.CoreArithmeticNs2522CoreArithmetic1590Part2

section

open ExplicitBounds.TorusFourierNs22
namespace CoreArithmeticNs2522

open Matrix

variable {g h k j n r s t t' : ℕ} {W : Matrix (Fin h) (Fin h) ℂ} {κ ν ν' : ℂ} {R : Subring ℂ}
    {x z : MatrixStruct42 (Fin h)}
  {B B' : MatrixStruct42 (Fin h) → MatrixStruct42 (Fin h) → ℝ} {F G : MatrixStruct42 (Fin h) →
    ℂ} {v w : MatrixStruct42 (Fin h) →ₗ[ℝ] MatrixStruct42 (Fin h)}

namespace CoreArithmeticNs76

theorem mono {R' : Subring ℂ} (b : CoreArithmeticNs76 r W κ R) (le : R ≤ R') : CoreArithmeticNs76 r W κ R' :=
  ⟨le b.1, fun t => le (b.2.1 t), fun a => have ⟨h₀, h₁, j, h₂, h₃⟩ := b.2.2 a
    ⟨h₀, fun i => le (h₁ i), j, h₂, le h₃⟩⟩

theorem core_arithmetic_mem_lem_1094 (b : CoreArithmeticNs76 r W κ R) (hx : IsMatrixExistsPred50 x)
    (hz : IsMatrixExistsPred50 z) (t : ℤ) : wittSubspaceDef_304 (t * wittSubspaceDef_82 x z) ∈ R := by
  obtain ⟨q, e⟩ := matrix_linear_eq_lem_6108 hx hz
  simpa [e] using b.2.1 (t * q)

theorem core_arithmetic_mem_lem_138 (b : CoreArithmeticNs76 r W κ R) (hx : IsMatrixExistsPred50 x) : κ * matrixDef_518 W x ∈ R := by
  obtain ⟨a, rfl⟩ := matrix_linear_exists_lem_1302 hx
  obtain ⟨-, -, c, -⟩ := b.2.2 a
  simpa using (b.2.2 (a - wittSubspaceDef_624 c)).2.1 c

theorem artin_galois_ne_zero_lem (b : CoreArithmeticNs76 r W κ R) (hx : IsMatrixExistsPred50 x) :
    ∃ l, ∃ u ∈ R, u * (κ * matrixDef_518 W (x + core_arithmetic_eq_lem_118 r l)) = 1 := by
  obtain ⟨a, rfl⟩ := matrix_linear_exists_lem_1302 hx
  obtain ⟨-, -, c, h₀, h₁⟩ := b.2.2 a
  refine ⟨coreArithmeticDef_2590 c, _, h₁, ?_⟩
  rw [core_arithmetic_eq_lem_118, ← core_arithmetic_eq_lem_22874, ← matrix_linear_eq_lem_6674,
    ← matrix_linear_eq_zero_lem_906]
  exact div_mul_cancel₀ _ h₀

theorem core_arithmetic_mem_lem_1186 (b : CoreArithmeticNs76 r W κ R) (k₀ : k ≠ 0) (hx : IsMatrixExistsPred50 x) (l) :
    coreArithmeticDef_1590 W κ k x l ∈ R := by
  have u : IsMatrixExistsPred50 (core_arithmetic_eq_lem_118 k l) := matrix_linear_eq_lem_12716 (core_arithmetic_prop_lem_2208 l) k₀
  rw [coreArithmeticDef_1590, complex_analytic_prop_lem_48, mul_left_comm]
  exact R.mul_mem (by
    simpa using b.core_arithmetic_mem_lem_1094 u hx 1) (b.core_arithmetic_mem_lem_138 (core_arithmetic_prop_lem_3338 hx u))

theorem core_arithmetic_eq_lem_278 (b : CoreArithmeticNs76 r W κ R) (hW : ComplexAnalyticNs12 W) (k₀ : k ≠ 0) (l) :
    ∃ u ∈ R, ∃ c : CoreArithmeticStruct10 (Fin h) k,
    ∀ z, coreArithmeticDef_1590 W κ k z l = u * coreArithmeticDef_1590 W κ k z (coreArithmeticDef_2590 c) := by
  have := NeZero.mk k₀
  obtain ⟨c, hc⟩ := core_arithmetic_exists_lem_252 (m := k) l
  obtain ⟨m, hm⟩ := hc 0
  rw [show coreArithmeticDef_2590 (0 : CoreArithmeticStruct10 (Fin h) k) = 0 by
    ext <;> simp [coreArithmeticDef_2590], zero_add, zero_add] at hm
  have e₁ : core_arithmetic_eq_lem_118 k l = matrixDef_680 c + wittSubspaceDef_170 m := by
    rw [core_arithmetic_eq_lem_118, hm, core_arithmetic_lt_lem_298, core_arithmetic_eq_zero_lem_986, smul_add,
      core_arithmetic_eq_lem_22874, Int.cast_natCast,
      inv_smul_smul₀ (Nat.cast_ne_zero.2 k₀)]
  have e₂ := complex_analytic_eq_lem_106 1 (matrixDef_680 c) (wittSubspaceDef_170 m) (matrixDef_518 W)
  rw [hW.complex_analytic_eq_lem_76, core_arithmetic_eq_lem_356, ← core_arithmetic_eq_lem_17550,
    ← inv_smul_eq_iff₀ (matrix_linear_ne_zero_lem_250 _)] at e₂
  refine ⟨_, R.mul_mem (b.core_arithmetic_mem_lem_1094 (core_arithmetic_prop_lem_2208 m)
    (core_arithmetic_prop_lem_3350 c) (-1)) (b.2.1 (m.1 ⬝ᵥ m.2 : ℤ)), c, fun z => ?_⟩
  rw [coreArithmeticDef_1590, coreArithmeticDef_1590, e₁, ← e₂, core_arithmetic_eq_lem_118,
    ← core_arithmetic_eq_lem_22874]
  simp only [Pi.smul_apply, smul_eq_mul, wittSubspaceDef_304, ← Complex.exp_neg]
  push_cast
  ring_nf

end CoreArithmeticNs76

end CoreArithmeticNs2522

end

section

open ExplicitBounds.TorusFourierNs22
namespace CoreArithmeticNs2522

open Matrix

variable {g h k j n r s t t' : ℕ} {W : Matrix (Fin h) (Fin h) ℂ} {κ ν ν' : ℂ} {R : Subring ℂ}
    {x z : MatrixStruct42 (Fin h)}
  {B B' : MatrixStruct42 (Fin h) → MatrixStruct42 (Fin h) → ℝ} {F G : MatrixStruct42 (Fin h) →
    ℂ} {v w : MatrixStruct42 (Fin h) →ₗ[ℝ] MatrixStruct42 (Fin h)}
  {Γ : Subgroup (RingAut ℂ)} {X : PolynomialRingsNs1366 g k Γ} {N Q' : MatrixStruct42 (Fin g) →ₗ[ℝ] MatrixStruct42
    (Fin h)} {Q : MatrixStruct42 (Fin h) →ₗ[ℝ] MatrixStruct42 (Fin g)}
  {q : ℕ}

private theorem core_arithmetic_eq_lem_3950 (n : ℕ) (s : ℂ) : wittSubspaceDef_304 (n * s) = wittSubspaceDef_304 s ^ n := by
  rw [wittSubspaceDef_304, mul_left_comm, Complex.exp_nat_mul, wittSubspaceDef_304]

private theorem core_arithmetic_eq_lem_2596 (k : ℕ) (m : (Fin h → ℤ) × (Fin h → ℤ)) :
    wittSubspaceDef_170 (k • m) = k • wittSubspaceDef_170 m := by
  ext <;> simp [wittSubspaceDef_170]

private theorem schemes_curves_prop_of_matrix_lem_10 {d d' : ℝ} (hF : ComplexAnalyticNs112 W d F)
    (hG : ComplexAnalyticNs112 W d' G) : ComplexAnalyticNs112 W (d + d') (F * G) := by
  obtain ⟨f, hf, e⟩ := hF
  obtain ⟨f', hf', e'⟩ := hG
  refine ⟨f * f', hf.mul hf', fun a => ?_⟩
  rw [Pi.mul_apply, Pi.mul_apply, e, e', Complex.ofReal_add, add_mul, matrix_linear_eq_lem_13108]
  ring

private theorem core_arithmetic_eq_lem_24576 (hF : ComplexAnalyticNs112 W 1 F) (n : ℕ) :
    ComplexAnalyticNs112 W n (F ^ n) := by
  obtain ⟨f, hf, e⟩ := hF
  refine ⟨f ^ n, hf.pow n, fun a => ?_⟩
  rw [Pi.pow_apply, Pi.pow_apply, e, mul_pow, Complex.ofReal_natCast, core_arithmetic_eq_lem_3950,
    Complex.ofReal_one, one_mul]

private theorem diff_matrix_exists_lem (hW : ComplexAnalyticNs12 W) (κ : ℂ) (k : ℕ) (l) :
    ComplexAnalyticNs112 W 1 (coreArithmeticDef_1590 W κ k · l) :=
  (hW.complex_analytic_prop_lem_72.complex_analytic_prop_lem_48 hW _).smul κ

private theorem diff_exists_of_matrix_lem {Ω : Matrix (Fin g) (Fin g) ℂ} (h_step_hyp_61992 : ComplexAnalyticNs12 Ω) {d : ℝ}
    {H : MatrixStruct42 (Fin g) → ℂ} (hH : ComplexAnalyticNs112 Ω d H)
    {T : MatrixStruct42 (Fin h) → MatrixStruct42 (Fin g)} {M : Matrix (Fin g) (Fin h) ℂ} (hM : ∀ a,
      matrixDef_640 Ω (T a) = M *ᵥ matrixDef_640 W a)
    (hB : ∀ a b, B a b = d * wittSubspaceDef_82 (T a) (T b)) :
      ∃ (v : MatrixStruct42 (Fin h) → Fin h → ℂ) (f : (Fin h → ℂ) → ℂ),
      Differentiable ℂ f ∧ (∀ a, H (T a) = wittSubspaceDef_304 (v a ⬝ᵥ matrixDef_640 W a) * f (matrixDef_640 W a)) ∧
        ∀ a b, v a ⬝ᵥ matrixDef_640 W b = v b ⬝ᵥ matrixDef_640 W a + B a b := by
  obtain ⟨f, hf, e⟩ := hH
  refine ⟨fun a => (d : ℂ) • (matrixDef_856 (T a).1 ᵥ* M), fun z => f (M *ᵥ z),
    hf.comp (differentiable_pi.2 fun j => ?_),
    fun a => ?_, fun a b => ?_⟩
  · simp only [mulVec, dotProduct]
    fun_prop
  · simp only [e, smul_dotProduct, ← dotProduct_mulVec, ← hM, smul_eq_mul]
  · simp only [smul_dotProduct, ← dotProduct_mulVec, ← hM, smul_eq_mul, hB]
    rw [matrix_linear_eq_lem_1098 h_step_hyp_61992.1 (T a), Complex.ofReal_mul, mul_add]

private theorem core_arithmetic_eq_lem_3454 (hW : ComplexAnalyticNs12 W) (k₀ : k ≠ 0) (z : MatrixStruct42 (Fin h))
    (l m) :
    wittSubspaceDef_304 (wittSubspaceDef_82 (k • wittSubspaceDef_170 m) z) * coreArithmeticDef_1590 W κ k
      (z + k • wittSubspaceDef_170 m) l =
      (-1) ^ (k ^ 2 * (m.1 ⬝ᵥ m.2) : ℤ) * coreArithmeticDef_1590 W κ k z l := by
  have e₁ : wittSubspaceDef_304 ((2 * wittSubspaceDef_82 (core_arithmetic_eq_lem_118 k l) (wittSubspaceDef_170 (k • m)) : ℝ) : ℂ) = 1 := by
    rw [core_arithmetic_eq_lem_118, core_arithmetic_eq_lem_2596, ← Nat.cast_smul_eq_nsmul ℝ, core_arithmetic_eq_lem_12668,
      core_arithmetic_eq_lem_21946,
      inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 k₀), core_arithmetic_eq_lem_18276,
        ← sum_prod_mem_lem_124 (l.1 ⬝ᵥ m.2 - l.2 ⬝ᵥ m.1)]
    norm_cast
  have e₂ : (k • m).1 ⬝ᵥ (k • m).2 = k ^ 2 * (m.1 ⬝ᵥ m.2) := by
    rw [Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul, nsmul_eq_mul, nsmul_eq_mul,
      sq, mul_assoc]
  have e₃ : wittSubspaceDef_304 (wittSubspaceDef_82 (wittSubspaceDef_170 (k • m)) z) * wittSubspaceDef_304
    (-(wittSubspaceDef_82 (wittSubspaceDef_170 (k • m)) z : ℝ)) = 1 := by
      rw [← matrix_linear_eq_lem_13108, add_neg_cancel, matrix_linear_ne_zero_lem_794]
  rw [← core_arithmetic_eq_lem_2596, coreArithmeticDef_1590, coreArithmeticDef_1590, complex_analytic_eq_lem_72 hW,
    e₁, e₂]
  linear_combination (κ * (-1) ^ (k ^ 2 * (m.1 ⬝ᵥ m.2) : ℤ) * complex_analytic_prop_lem_48 1 (core_arithmetic_eq_lem_118 k l)
    (matrixDef_518 W) z) * e₃

private theorem CoreArithmeticNs1914.core_arithmetic_eq_lem_80 (core_arithmetic_eq_lem_15176 : CoreArithmeticNs1914 W v) (k₀ : k ≠ 0) (l) :
    IsMatrixExistsPred50 (v (core_arithmetic_eq_lem_118 k l)) := by
  obtain ⟨m, hm⟩ := core_arithmetic_eq_lem_15176.integral l
  exact ⟨k, m, k₀, by rw [← map_smul, core_arithmetic_eq_lem_118, smul_inv_smul₀ (Nat.cast_ne_zero.2 k₀), hm]⟩

theorem CoreArithmeticNs596.mul (hF : CoreArithmeticNs596 W R r t B F) (hG : CoreArithmeticNs596 W R r t' B' G) :
    CoreArithmeticNs596 W R r (t + t') (B + B') (F * G) := by
  obtain ⟨v, f, hf, e, s⟩ := hF.artin_galois_prop_lem_1672
  obtain ⟨v', f', hf', e', s'⟩ := hG.artin_galois_prop_lem_1672
  refine ⟨⟨v + v', f * f', hf.mul hf', fun a => ?_, fun a b => ?_⟩, fun l x => ?_,
    fun i l => R.mul_mem (hF.value i l) (hG.value i l)⟩
  · rw [Pi.mul_apply, Pi.mul_apply, Pi.add_apply, add_dotProduct, matrix_linear_eq_lem_13108, e, e']
    ring
  · simp only [Pi.add_apply, add_dotProduct, s a b, s' a b, Complex.ofReal_add]
    ring
  · simp only [Pi.add_apply, Pi.mul_apply, Complex.ofReal_add, matrix_linear_eq_lem_13108, pow_add]
    rw [mul_mul_mul_comm, hF.period, hG.period, mul_mul_mul_comm]

theorem CoreArithmeticNs596.pow (hF : CoreArithmeticNs596 W R r t B F) (n : ℕ) : CoreArithmeticNs596 W R r (n * t) (n • B) (F ^ n) := by
  induction n with
  | zero =>
    exact ⟨⟨0, 1, differentiable_const _, by simp [matrix_linear_ne_zero_lem_794], by simp⟩, by
      simp [matrix_linear_ne_zero_lem_794], by simp⟩
  | succ n ih =>
    rw [Nat.succ_mul, succ_nsmul, pow_succ]
    exact ih.mul hF

theorem CoreArithmeticNs596.core_arithmetic_eq_lem_12678 (hF : CoreArithmeticNs596 W R r t B F) (hW : ComplexAnalyticNs12 W) (hB : ∀ a b,
    B a b = n * wittSubspaceDef_82 a b) : ComplexAnalyticNs112 W n F := by
  obtain ⟨v, f, hf, e, s⟩ := hF.artin_galois_prop_lem_1672
  obtain ⟨P, hP⟩ := hW.complex_analytic_eq_lem_676
  let u : MatrixStruct42 (Fin h) → Fin h → ℂ := fun a => v a - (n : ℂ) • matrixDef_856 a.1
  have symm (a b) : u a ⬝ᵥ matrixDef_640 W b = u b ⬝ᵥ matrixDef_640 W a := by
    simp only [u, sub_dotProduct, smul_dotProduct, smul_eq_mul]
    rw [s a b, hB, matrix_linear_eq_lem_1098 hW.1 a b]
    push_cast
    ring
  let c : (Fin h → ℂ) → ℂ := fun z => ∑ j, (u (P.symm (Pi.single j 1)) ⬝ᵥ z) * z j
  have hc (a) : c (matrixDef_640 W a) = u a ⬝ᵥ matrixDef_640 W a := Finset.sum_congr rfl fun j _ => by
    rw [← symm, ← hP, P.apply_symm_apply, dotProduct_single, mul_one]
  refine ⟨fun z => wittSubspaceDef_304 (c z) * f z, (diff_eq_lem_22.comp ?_).mul hf, fun a => ?_⟩
  · simp only [c, dotProduct]
    fun_prop
  · rw [e, ← mul_assoc, ← matrix_linear_eq_lem_13108, hc, sub_dotProduct, smul_dotProduct, smul_eq_mul,
      Complex.ofReal_natCast,
      add_sub_cancel]

theorem CoreArithmeticNs1914.core_arithmetic_eq_lem_19454 (core_arithmetic_eq_lem_15176 : CoreArithmeticNs1914 W v) (hW : ComplexAnalyticNs12 W)
    (b : CoreArithmeticNs76 r W κ R) (r₀ : r ≠ 0) (n : ℕ)
    (l) : CoreArithmeticNs596 W R r (r * n) (fun a c => wittSubspaceDef_82 (n • a - 2 • v a) (n • c - 2 • v c))
      fun a => coreArithmeticDef_1590 W κ (r ^ 2) (n • a - 2 • v a) l := by
  obtain ⟨M, hM⟩ := core_arithmetic_eq_lem_15176.complex
  let u : MatrixStruct42 (Fin h) →ₗ[ℝ] MatrixStruct42 (Fin h) := n • LinearMap.id - 2 • v
  have lin (m m') (e : v (wittSubspaceDef_170 m) = wittSubspaceDef_170 m') :
    u (wittSubspaceDef_170 m) = wittSubspaceDef_170 (n • m - 2 • m') := by
    rw [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.smul_apply, e]
    ext <;> simp [wittSubspaceDef_170]
  have hu : CoreArithmeticNs1914 W u := by
    refine ⟨⟨n • 1 - 2 • M, fun a => ?_⟩, fun m => (core_arithmetic_eq_lem_15176.integral m).elim fun m' e => ⟨_, lin m m' e⟩⟩
    rw [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.smul_apply, sub_mulVec, smul_mulVec,
      smul_mulVec,
      one_mulVec, ← hM, sub_eq_add_neg, matrix_linear_eq_lem_7166, matrix_linear_eq_lem_2030, ← Nat.cast_smul_eq_nsmul ℝ,
      ← Nat.cast_smul_eq_nsmul ℝ, matrix_linear_eq_lem_10492, matrix_linear_eq_lem_10492, Complex.ofReal_natCast,
        Complex.ofReal_natCast,
      Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul, ← sub_eq_add_neg, LinearMap.id_apply]
  change CoreArithmeticNs596 W R r (r * n) (fun a c => wittSubspaceDef_82 (u a) (u c)) fun a =>
    coreArithmeticDef_1590 W κ (r ^ 2) (u a) l
  clear_value u
  obtain ⟨M', hM'⟩ := hu.complex
  refine ⟨diff_exists_of_matrix_lem hW (diff_matrix_exists_lem hW κ _ l) hM' fun a c => (one_mul _).symm,
    fun m x => ?_,
    fun i m => b.core_arithmetic_mem_lem_1186 (pow_ne_zero 2 r₀) (hu.core_arithmetic_eq_lem_80 (pow_ne_zero i r₀) m) l⟩
  obtain ⟨m', e⟩ := core_arithmetic_eq_lem_15176.integral m
  obtain ⟨c, hc⟩ : Even ((r : ℤ) ^ 4 * n ^ 2 - r * n) := by
    simp only [Int.even_sub, Int.even_mul, Int.even_pow]
    tauto
  rw [map_add, map_nsmul, lin m m' e, core_arithmetic_eq_lem_3454 hW (pow_ne_zero 2 r₀), ← zpow_natCast,
    ← _root_.zpow_mul,
    ← core_arithmetic_eq_lem_17550, ← core_arithmetic_eq_lem_17550]
  congr 1
  refine core_arithmetic_eq_lem_5658 (c * (m.1 ⬝ᵥ m.2) + r ^ 4 * (2 * (m'.1 ⬝ᵥ m'.2) - n *
    (m.1 ⬝ᵥ m'.2 + m'.1 ⬝ᵥ m.2))) ?_
  norm_cast
  simp only [Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, sub_dotProduct,
    dotProduct_sub,
    smul_dotProduct, dotProduct_smul]
  simp only [nsmul_eq_mul]
  push_cast
  linear_combination (m.1 ⬝ᵥ m.2) * hc

theorem CoreArithmeticNs1914.core_arithmetic_eq_lem_19130 (core_arithmetic_eq_lem_15176 : CoreArithmeticNs1914 W v) (hW : ComplexAnalyticNs12 W)
    (b : CoreArithmeticNs76 r W κ R) (r₀ : r ≠ 0) (l) :
    CoreArithmeticNs596 W R r 0 (fun a c => 2 * wittSubspaceDef_82 (v a) (v c)) fun a =>
      coreArithmeticDef_1590 W κ (r ^ 2) (v a) l ^ 2 := by
  obtain ⟨M, hM⟩ := core_arithmetic_eq_lem_15176.complex
  refine ⟨diff_exists_of_matrix_lem hW (core_arithmetic_eq_lem_24576 (diff_matrix_exists_lem hW κ _ l) 2) hM fun a c => by
    norm_num, fun m x => ?_,
    fun i m => R.pow_mem (b.core_arithmetic_mem_lem_1186 (pow_ne_zero 2 r₀) (core_arithmetic_eq_lem_15176.core_arithmetic_eq_lem_80 (pow_ne_zero i r₀) m)
      l) 2⟩
  obtain ⟨m', e⟩ := core_arithmetic_eq_lem_15176.integral m
  rw [map_add, map_nsmul, e, Complex.ofReal_mul, Complex.ofReal_ofNat, ← Nat.cast_ofNat (R := ℂ),
    core_arithmetic_eq_lem_3950, ← mul_pow,
    core_arithmetic_eq_lem_3454 hW (pow_ne_zero 2 r₀), mul_pow, ← zpow_natCast, ← _root_.zpow_mul,
      mul_comm _ ((2 : ℕ) : ℤ),
    _root_.zpow_mul]
  simp

theorem PolynomialRingsNs1366.CoreArithmeticNs1690.core_arithmetic_eq_lem_8854 (e : X.CoreArithmeticNs1690 W N Q' Q q n) (r₀ : r ≠ 0) {d : ℕ}
    {F : MatrixStruct42 (Fin g) → ℂ}
    (hF : MatrixLinearNs1424 X.Ω X.lattice (r ^ 4 * q * d) F) (int : X.IntegralAt r R F) :
    CoreArithmeticNs596 W R r 0 (fun a c => d * wittSubspaceDef_82 (N (Q a)) (N (Q c))) fun a =>
      F (((r ^ 2 : ℕ) : ℝ)⁻¹ • Q a) := by
  obtain ⟨M, hM⟩ := e.nat_deg_ne_zero_of_coeff_lem.2.2.1
  have r₁ : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.2 r₀
  refine ⟨diff_exists_of_matrix_lem X.absDef_314 hF.1 (M := (((r ^ 2 : ℕ) : ℝ)⁻¹ : ℝ) • M) (fun a =>
    ?_) fun a c => ?_,
    fun m x => ?_, fun i m => ?_⟩
  · rw [matrix_linear_eq_lem_10492, hM, smul_mulVec, Complex.coe_smul]
  · rw [e.pullback, core_arithmetic_eq_lem_12668, core_arithmetic_eq_lem_21946]
    push_cast
    field_simp
  · obtain ⟨l, hl, el⟩ := e.combinatorics_graph_eq_lem_462 m
    rw [pow_zero, one_mul, ← congrFun (hF.2 l hl) (_ • Q x), complex_analytic_prop_lem_48, e.pullback, map_add,
      map_nsmul, el, smul_add,
      ← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀ (Nat.cast_ne_zero.2 (pow_ne_zero 2 r₀)),
        core_arithmetic_eq_lem_12668,
      core_arithmetic_eq_lem_21946]
    congr 2
    norm_cast
    push_cast
    field_simp
  · obtain ⟨l, hl, el⟩ := e.combinatorics_graph_eq_lem_462 m
    have r₂ : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.2 r₀
    have := int (2 + i) (((r ^ (2 + i) : ℕ) : ℚ)⁻¹ • l) (by
      rwa [← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ (Nat.cast_ne_zero.2 (pow_ne_zero _ r₀))])
    rw [core_arithmetic_lt_lem_550, ← el, pow_add, Rat.cast_inv, Rat.cast_natCast, Nat.cast_mul, mul_inv,
      mul_smul] at this
    rwa [core_arithmetic_eq_lem_118, map_smul]

theorem PolynomialRingsNs1366.CoreArithmeticNs1690.matrix_linear_eq_lem_3130 (e : X.CoreArithmeticNs1690 W N Q' Q q n) (b : CoreArithmeticNs76 r W κ R)
    (r₀ : r ≠ 0) (l l')
    {d : ℕ} (odd : Odd d) {F : MatrixStruct42 (Fin g) → ℂ} (hF : F = fun a =>
      coreArithmeticDef_1590 W κ (r ^ 2) (N (r ^ 2 • a)) l * coreArithmeticDef_1590 W κ (r ^ 2)
        (N (r ^ 2 • a)) l' ^ d) :
    MatrixLinearNs1424 X.Ω X.lattice (r ^ 4 * q * (d + 1)) F ∧ X.IntegralAt r R F := by
  obtain ⟨M, hM⟩ := e.nat_deg_ne_zero_of_coeff_lem.1.1
  have k₀ := pow_ne_zero 2 r₀
  have form (a c) :
    wittSubspaceDef_82 (r ^ 2 • N a) (N (r ^ 2 • c)) = (r ^ 4 * q : ℕ) * wittSubspaceDef_82 a c := by
    rw [map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, ← Nat.cast_smul_eq_nsmul ℝ, core_arithmetic_eq_lem_12668,
      core_arithmetic_eq_lem_21946, e.pullback]
    push_cast
    ring
  subst hF
  refine ⟨⟨?_, fun m hm => funext fun a => ?_⟩, fun i a ha => ?_⟩
  · have := ComplexAnalyticNs112.sum_prod_mem_of_mvpoly_poly_lem (k := (r ^ 4 * q * (d + 1) : ℕ)) X.absDef_314 (α := Unit)
      (fun _ => e.absDef_314)
      (fun _ => schemes_curves_prop_of_matrix_lem_10 (diff_matrix_exists_lem e.absDef_314 κ (r ^ 2) l)
        (core_arithmetic_eq_lem_24576 (diff_matrix_exists_lem e.absDef_314 κ (r ^ 2) l') d))
      (fun _ => r ^ 2 • N) (fun _ => r ^ 2 • M) (fun _ a => by
        rw [LinearMap.smul_apply, ← Nat.cast_smul_eq_nsmul ℝ, matrix_linear_eq_lem_10492, hM,
          Complex.ofReal_natCast,
          Nat.cast_smul_eq_nsmul, smul_mulVec]) fun a c => by
        rw [Fintype.sum_unique, LinearMap.smul_apply, LinearMap.smul_apply, ← map_nsmul N _ c, form]
        push_cast
        ring
    simpa only [Fintype.prod_unique, Pi.mul_apply, Pi.pow_apply, LinearMap.smul_apply,
      map_nsmul] using this
  · obtain ⟨u, hu⟩ := e.matrix_linear_mem_lem_2820 m hm
    have s : ((r ^ 4 * q * (d + 1) : ℕ) : ℝ) * (wittSubspaceDef_82 (wittSubspaceDef_998 m) a : ℂ) =
        wittSubspaceDef_82 (r ^ 2 • wittSubspaceDef_170 u) (N (r ^ 2 • a)) + d * wittSubspaceDef_82
          (r ^ 2 • wittSubspaceDef_170 u) (N (r ^ 2 • a)) := by
      rw [← hu, form]
      push_cast
      ring
    have sign : ((-1 : ℂ) ^ ((r ^ 2 : ℕ) ^ 2 * (u.1 ⬝ᵥ u.2) : ℤ)) ^ (d + 1) = 1 := by
      rw [← zpow_natCast, ← _root_.zpow_mul, mul_comm, _root_.zpow_mul, zpow_natCast,
        odd.add_one.neg_one_pow,
        _root_.one_zpow]
    rw [complex_analytic_prop_lem_48, s, matrix_linear_eq_lem_13108, core_arithmetic_eq_lem_3950, smul_add, map_add,
      map_nsmul N _ (wittSubspaceDef_998 m), hu, mul_mul_mul_comm, ← mul_pow,
      core_arithmetic_eq_lem_3454 e.absDef_314 k₀, core_arithmetic_eq_lem_3454 e.absDef_314 k₀, mul_pow, mul_mul_mul_comm,
        ← pow_succ', sign,
      one_mul]
  · obtain ⟨u, hu⟩ := e.matrix_linear_mem_lem_2820 _ ha
    have rat : IsMatrixExistsPred50 (N (r ^ 2 • wittSubspaceDef_998 a)) :=
      ⟨r ^ i, r ^ 2 • u, pow_ne_zero i r₀, by
      rw [core_arithmetic_eq_lem_2596, ← hu, ← Nat.cast_smul_eq_nsmul ℚ _ a, core_arithmetic_lt_lem_550, Rat.cast_natCast,
        map_nsmul, map_smul, smul_comm]⟩
    exact R.mul_mem (b.core_arithmetic_mem_lem_1186 k₀ rat l) (R.pow_mem (b.core_arithmetic_mem_lem_1186 k₀ rat l') d)

end CoreArithmeticNs2522

end
