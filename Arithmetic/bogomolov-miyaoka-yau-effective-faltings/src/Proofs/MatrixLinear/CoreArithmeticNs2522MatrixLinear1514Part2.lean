import Proofs.ArtinGalois.CoreArithmeticNs2522WittSubspaceEq
import Proofs.MatrixLinear.CoreArithmeticNs2522MatrixSurj

section

open ExplicitBounds.TorusFourierNs22
namespace CoreArithmeticNs2522

open Matrix MvPolynomial

variable {g q m : ℕ} {C : Type} [AddCommGroup C] {X : CombinatoricsGraphNs30 g q C ⊥} {ψ : Fin m →
    MatrixStruct42 (Fin g) → ℂ}

section
variable {Ω : Matrix (Fin g) (Fin g) ℂ}

private noncomputable def matrixLinearDef_1514 (F G : MatrixStruct42 (Fin g) → ℂ) (x : MatrixStruct42 (Fin g)) : ℂ :=
  F ((2 : ℝ)⁻¹ • x) * G ((2 : ℝ)⁻¹ • x) ^ 3

private theorem matrix_linear_eq_lem_6906 (F G : MatrixStruct42 (Fin g) → ℂ) (w : MatrixStruct42 (Fin g)) :
    complex_analytic_prop_lem_48 1 ((2 : ℝ) • w) (matrixLinearDef_1514 F G) = matrixLinearDef_1514 (complex_analytic_prop_lem_48 1 w F)
      (complex_analytic_prop_lem_48 1 w G) := by
  funext x
  have e : wittSubspaceDef_304 ((1 : ℝ) * wittSubspaceDef_82 ((2 : ℝ) • w) x) = wittSubspaceDef_304 ((1 : ℝ) * wittSubspaceDef_82 w
    ((2 : ℝ)⁻¹ • x)) ^ 4 := by
    rw [wittSubspaceDef_304, wittSubspaceDef_304, ← Complex.exp_nat_mul, core_arithmetic_eq_lem_12668, core_arithmetic_eq_lem_21946]
    congr 1
    push_cast
    ring
  simp only [complex_analytic_prop_lem_48, matrixLinearDef_1514, e, smul_add, inv_smul_smul₀ (two_ne_zero' ℝ)]
  ring

private theorem matrix_linear_eq_lem_5046 (a b : ℂ) (F G : MatrixStruct42 (Fin g) → ℂ) :
    matrixLinearDef_1514 (a • F) (b • G) = (a * b ^ 3) • matrixLinearDef_1514 F G := by
  funext x
  simp only [matrixLinearDef_1514, Pi.smul_apply, smul_eq_mul]
  ring

private theorem matrix_linear_eq_lem_9060 {F : MatrixStruct42 (Fin g) → ℂ} (hF : ComplexAnalyticNs112 Ω 1 F) :
    ComplexAnalyticNs112 Ω (1 / 4) fun x => F ((2 : ℝ)⁻¹ • x) := by
  obtain ⟨f, hf, val⟩ := hF
  refine ⟨fun z => f ((((2 : ℝ)⁻¹ : ℝ) : ℂ) • z), by fun_prop, fun x => ?_⟩
  simp only [val, Prod.smul_fst, matrix_linear_eq_lem_13950, matrix_linear_eq_lem_10492, smul_dotProduct,
    dotProduct_smul, smul_eq_mul]
  congr 2
  push_cast
  ring

private theorem schemes_curves_prop_of_matrix_lem_10 {k k' : ℝ} {F G : MatrixStruct42 (Fin g) → ℂ} (hF : ComplexAnalyticNs112 Ω k F)
    (hG : ComplexAnalyticNs112 Ω k' G) :
    ComplexAnalyticNs112 Ω (k + k') (F * G) := by
  obtain ⟨f, hf, e⟩ := hF
  obtain ⟨f', hf', e'⟩ := hG
  refine ⟨f * f', hf.mul hf', fun a => ?_⟩
  rw [Pi.mul_apply, Pi.mul_apply, e, e', Complex.ofReal_add, add_mul, matrix_linear_eq_lem_13108]
  ring

private theorem matrix_linear_ne_zero_lem_598 (h : ComplexAnalyticNs12 Ω) (p u : MatrixStruct42 (Fin g)) :
    ComplexAnalyticNs112 Ω 1 (matrixLinearDef_1514 (complex_analytic_prop_lem_48 1 p (matrixDef_518 Ω))
    (complex_analytic_prop_lem_48 1 u (matrixDef_518 Ω))) ∧
    matrixLinearDef_1514 (complex_analytic_prop_lem_48 1 p (matrixDef_518 Ω)) (complex_analytic_prop_lem_48 1 u (matrixDef_518 Ω)) ≠ 0 := by
  have artin_galois_prop_lem_1672 (t) := matrix_linear_eq_lem_9060 (h.complex_analytic_prop_lem_72.complex_analytic_prop_lem_48 h t)
  have ne (t) : (fun x => complex_analytic_prop_lem_48 1 t (matrixDef_518 Ω) ((2 : ℝ)⁻¹ • x)) ≠ 0 :=
    fun z => h.complex_analytic_ne_zero_lem_10 (funext fun y => by
    have := congrFun z ((2 : ℝ) • (y - t))
    rw [inv_smul_smul₀ two_ne_zero, complex_analytic_prop_lem_48, sub_add_cancel] at this
    exact (mul_eq_zero.1 this).resolve_left (matrix_linear_ne_zero_lem_250 _))
  have h₂ := schemes_curves_prop_of_matrix_lem_10 (artin_galois_prop_lem_1672 u) (artin_galois_prop_lem_1672 u)
  have h₃ := schemes_curves_prop_of_matrix_lem_10 h₂ (artin_galois_prop_lem_1672 u)
  have e : matrixLinearDef_1514 (complex_analytic_prop_lem_48 1 p (matrixDef_518 Ω)) (complex_analytic_prop_lem_48 1 u (matrixDef_518 Ω)) = _ *
    (_ * _ * _) := funext fun x =>
    congrArg (complex_analytic_prop_lem_48 1 p (matrixDef_518 Ω) ((2 : ℝ)⁻¹ • x) * ·)
      (pow_three' (complex_analytic_prop_lem_48 1 u (matrixDef_518 Ω) ((2 : ℝ)⁻¹ • x)))
  rw [e]
  exact ⟨by
    simpa only [show (1 / 4 : ℝ) + (1 / 4 + 1 / 4 + 1 / 4) = 1 by norm_num]
      using schemes_curves_prop_of_matrix_lem_10 (artin_galois_prop_lem_1672 p) h₃,
    (artin_galois_prop_lem_1672 p).core_arithmetic_ne_zero_lem_12 h h₃ (ne p) (h₂.core_arithmetic_ne_zero_lem_12 h (artin_galois_prop_lem_1672 u) ((artin_galois_prop_lem_1672 u).core_arithmetic_ne_zero_lem_12 h (artin_galois_prop_lem_1672 u) (ne u)
      (ne u)) (ne u))⟩

private theorem matrix_linear_eq_lem_12548 (h : ComplexAnalyticNs12 Ω) (l)
    (p : MatrixStruct42 (Fin g)) :
    complex_analytic_prop_lem_48 1 (wittSubspaceDef_170 l) (complex_analytic_prop_lem_48 1 p (matrixDef_518 Ω)) =
    (wittSubspaceDef_304 (2 * wittSubspaceDef_82 p (wittSubspaceDef_170 l)) * wittSubspaceDef_304 (l.1 ⬝ᵥ l.2 : ℤ)) • complex_analytic_prop_lem_48 1 p
      (matrixDef_518 Ω) := by
  have e := complex_analytic_eq_lem_106 1 p (wittSubspaceDef_170 l) (matrixDef_518 Ω)
  rw [h.complex_analytic_eq_lem_76, core_arithmetic_eq_lem_356,
    ← core_arithmetic_eq_lem_17550] at e
  rw [mul_smul, e, complex_analytic_eq_lem_106, add_comm p, smul_smul, ← matrix_linear_eq_lem_13108,
    core_arithmetic_eq_zero_lem_1002 (wittSubspaceDef_170 l)]
  congr 2
  push_cast
  ring

private theorem submodule_mem_lem_368 (h : ComplexAnalyticNs12 Ω) (t : MatrixStruct42 (Fin g)) :
    complex_analytic_prop_lem_48 1 t (matrixDef_518 Ω) ∈ Submodule.span ℂ (Set.range fun l =>
    matrixLinearDef_1514 (complex_analytic_prop_lem_48 1 ((2 : ℝ) • t + (4 : ℝ)⁻¹ • wittSubspaceDef_170 l) (matrixDef_518 Ω))
      (complex_analytic_prop_lem_48 1 ((4 : ℝ)⁻¹ • wittSubspaceDef_170 l) (matrixDef_518 Ω))) := by
  obtain ⟨artin_galois_prop_lem_1672, ne⟩ := matrix_linear_ne_zero_lem_598 h ((3 / 2 : ℝ) • t) ((-1 / 2 : ℝ) • t)
  choose c hc using core_arithmetic_eq_lem_20392 (m := 2) h even_two artin_galois_prop_lem_1672 fun l => by
    rw [Nat.cast_ofNat, matrix_linear_eq_lem_6906, matrix_linear_eq_lem_12548 h,
      matrix_linear_eq_lem_12548 h, matrix_linear_eq_lem_5046, pow_three',
      core_arithmetic_eq_lem_12668,
      core_arithmetic_eq_lem_12668]
    simp only [← matrix_linear_eq_lem_13108]
    rw [core_arithmetic_eq_lem_5658 (t := 0) (2 * (l.1 ⬝ᵥ l.2)) (by push_cast; ring), matrix_linear_ne_zero_lem_794, one_smul]
  obtain ⟨b, -, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    ((card_eq_of_sum_lem_8 (m := 2)).trans_ne (smul_ne_zero (Nat.cast_ne_zero.2 Fintype.card_ne_zero) ne))
  have c₀ : c b ≠ 0 := fun z => hb (by rw [hc, z, zero_smul])
  have e := congrArg (complex_analytic_prop_lem_48 1 (t - matrixDef_680 b)) (hc b)
  rw [core_arithmetic_eq_lem_356, complex_analytic_eq_lem_106, sub_add_cancel, smul_smul,
    ← inv_smul_eq_iff₀ (mul_ne_zero c₀ (matrix_linear_ne_zero_lem_250 _)), IsSubmoduleIffPred22, sum_mem_lem_1808] at e
  rw [← e]
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun d _ => ?_)
  have w : t - matrixDef_680 b + wittSubspaceDef_170 (coreArithmeticDef_2590 d) = (2 : ℝ) • ((2 : ℝ)⁻¹ • t +
    (4 : ℝ)⁻¹ • wittSubspaceDef_170 ((2 : ℤ) • coreArithmeticDef_2590 d + (-1 : ℤ) • coreArithmeticDef_2590 b)) := by
    rw [core_arithmetic_lt_lem_298, core_arithmetic_eq_zero_lem_986, core_arithmetic_eq_zero_lem_986,
      core_arithmetic_eq_lem_22874]
    push_cast
    module
  rw [coreArithmeticDef_124, core_arithmetic_eq_lem_356, core_arithmetic_eq_lem_356,
    complex_analytic_eq_lem_106, w, matrix_linear_eq_lem_6906, complex_analytic_eq_lem_106,
    complex_analytic_eq_lem_106, matrix_linear_eq_lem_5046]
  iterate 4 refine Submodule.smul_mem _ _ ?_
  refine Submodule.subset_span ⟨(2 : ℤ) • coreArithmeticDef_2590 d + (-1 : ℤ) • coreArithmeticDef_2590 b, ?_⟩
  beta_reduce
  congr 2 <;> module

end

private theorem mvpoly_poly_eq_lem_1842 (Q : MvPolynomial (Fin m) ℂ) (x : MatrixStruct42 (Fin g)) :
    aeval ψ Q x = eval (fun i => ψ i x) Q := by
  induction Q using MvPolynomial.induction_on <;> simp [*]

private theorem CombinatoricsGraphNs30.SchemesCurvesNs554.submodule_mem_lem_408 (s : X.SchemesCurvesNs554 ψ) (j : ℕ)
    {t : MatrixStruct42 (Fin g)}
    (ht : TorusFourierNs6 X.map.ker ((16 : ℝ) • (2 : ℝ) ^ j • t)) :
      (fun x => complex_analytic_prop_lem_48 1 t (matrixDef_518 X.Ω) ((2 : ℝ) ^ j • x)) ∈
      (homogeneousSubmodule (Fin m) ℂ (4 ^ j)).map (aeval ψ).toLinearMap := by
  induction j generalizing t with
  | zero =>
    simp only [pow_zero, one_smul] at ht ⊢
    obtain ⟨c, hc⟩ := s.matrix_linear_eq_lem_10606 ht
    have : (fun x => complex_analytic_prop_lem_48 1 t (matrixDef_518 X.Ω) x) = ∑ i, c i • ψ i := funext fun x => by
      rw [hc, Finset.sum_apply]
      rfl
    rw [this]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ⟨MvPolynomial.X i,
      isHomogeneous_X _ _, aeval_X _ _⟩
  | succ j ih =>
    refine (Submodule.span_le (p := Submodule.comap (LinearMap.funLeft ℂ ℂ fun x =>
      (2 : ℝ) ^ (j + 1) • x)
      ((homogeneousSubmodule (Fin m) ℂ (4 ^ (j + 1))).map (aeval ψ).toLinearMap))).2 ?_
        (submodule_mem_lem_368 X.absDef_314 t)
    rintro _ ⟨l, rfl⟩
    have dual : TorusFourierNs6 X.map.ker ((16 : ℝ) • (2 : ℝ) ^ j • (4 : ℝ)⁻¹ • wittSubspaceDef_170 l) :=
      fun y hy => by
      obtain ⟨l', rfl⟩ := X.integral y hy
      rw [core_arithmetic_eq_lem_12668, core_arithmetic_eq_lem_12668, core_arithmetic_eq_lem_12668,
        core_arithmetic_eq_lem_18276]
      generalize l.1 ⬝ᵥ l'.2 - l.2 ⬝ᵥ l'.1 = z
      exact ⟨4 * 2 ^ j * z, by push_cast; ring⟩
    obtain ⟨Q, hQ, e⟩ := ih (t := (2 : ℝ) • t + (4 : ℝ)⁻¹ • wittSubspaceDef_170 l) (by
      rw [smul_add, smul_add, smul_smul _ 2, ← pow_succ]
      exact ht.add dual)
    obtain ⟨R, hR, e'⟩ := ih dual
    refine ⟨Q * R ^ 3, ?_, funext fun x => ?_⟩
    · rw [show 4 ^ (j + 1) = 4 ^ j + 4 ^ j * 3 by ring]
      exact IsHomogeneous.mul hQ (IsHomogeneous.pow hR 3)
    · rw [AlgHom.toLinearMap_apply] at e e' ⊢
      rw [map_mul, map_pow, e, e', LinearMap.funLeft_apply]
      simp only [matrixLinearDef_1514, smul_smul, pow_succ' (2 : ℝ), inv_mul_cancel_left₀ (two_ne_zero' ℝ)]
      rfl

theorem CombinatoricsGraphNs30.SchemesCurvesNs554.mvpoly_poly_eq_lem_1528 (s : X.SchemesCurvesNs554 ψ) (j : ℕ) {F : MatrixStruct42 (Fin g) →
    ℂ} (artin_galois_prop_lem_1672 : ComplexAnalyticNs112 X.Ω 1 F)
    (period : ∀ l, X.map l = 0 → complex_analytic_prop_lem_48 1 ((16 * 2 ^ j) • l) F = F) :
      ∃ Q : MvPolynomial (Fin m) ℂ,
      Q.IsHomogeneous (4 ^ j) ∧ ∀ x, F (2 ^ j • x) = eval (fun i => ψ i x) Q := by
  have cast (x : MatrixStruct42 (Fin g)) : 2 ^ j • x = (2 : ℝ) ^ j • x := by
    rw [← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_pow, Nat.cast_ofNat]
  have r₀ : (2 : ℝ) ^ j ≠ 0 := by positivity
  obtain ⟨Y, h_step_hyp_61992, -, hY⟩ := X.artin_galois_eq_lem_7086 (n := 2 ^ j) (by positivity)
  rw [Nat.cast_pow, Nat.cast_ofNat] at hY
  have mem := submodule_sum_ne_zero_lem _ _ _ _ Y F ⟨h_step_hyp_61992 ▸ artin_galois_prop_lem_1672, fun l hl => by
    have := period _ ((hY l).symm.trans hl)
    rwa [mul_smul, cast, smul_inv_smul₀ r₀] at this⟩
  obtain ⟨Q, hQ, e⟩ :=
    (Submodule.span_le (p := Submodule.comap (LinearMap.funLeft ℂ ℂ fun x => (2 : ℝ) ^ j • x)
    ((homogeneousSubmodule (Fin m) ℂ (4 ^ j)).map (aeval ψ).toLinearMap))).2 (by
      rintro _ ⟨b, rfl⟩
      unfold CombinatoricsGraphNs30.matrix_linear_prop_lem_16
      split_ifs with d
      · rw [h_step_hyp_61992]
        refine s.submodule_mem_lem_408 j fun y hy => ?_
        obtain ⟨n, hn⟩ := d ((2 : ℝ) ^ j • y) ((hY _).trans (by rwa [inv_smul_smul₀ r₀]))
        exact ⟨n, by rw [← hn, smul_comm, core_arithmetic_eq_lem_12668, core_arithmetic_eq_lem_21946]⟩
      · exact Submodule.zero_mem _) mem
  exact ⟨Q, hQ, fun x => by rw [cast, ← mvpoly_poly_eq_lem_1842]; exact (congrFun e x).symm⟩

theorem CombinatoricsGraphNs30.SchemesCurvesNs554.polynomial_rings_exists_lem_406 (s : X.SchemesCurvesNs554 ψ) : ∃ D : Fin m → MvPolynomial (Fin m) ℂ,
    ∀ i, (D i).IsHomogeneous 4 ∧ ∀ x, ψ i (2 • x) = eval (fun i => ψ i x) (D i) := by
  choose D hD using fun i => s.mvpoly_poly_eq_lem_1528 1 (s.isTheta i).1 fun l hl => by
    rw [mul_smul]
    exact (s.isTheta i).2 _ (by rw [map_nsmul, hl, smul_zero])
  exact ⟨D, hD⟩

end CoreArithmeticNs2522

end

section

open ExplicitBounds ExplicitBounds.TorusFourierNs22
namespace CoreArithmeticNs2522

open Matrix MvPolynomial

variable {g q k m m' d : ℕ} {C C' : Type} [AddCommGroup C] [AddCommGroup C']
    {Γ : Subgroup (RingAut ℂ)}
  {Y : PolynomialRingsNs254 g q m C Γ} {Y' : PolynomialRingsNs254 g q m' C' Γ}

private theorem matrix_linear_eq_of_matrix_lem_726 {Ω : Matrix (Fin g) (Fin g) ℂ} (h_step_hyp_61992 : ComplexAnalyticNs12 Ω)
    (β : CoreArithmeticStruct10 (Fin g) 2) (l) :
    complex_analytic_prop_lem_48 1 (16 • wittSubspaceDef_170 l) (complex_analytic_prop_lem_48 1 (matrixDef_680 β)
      (matrixDef_518 Ω)) = complex_analytic_prop_lem_48 1 (matrixDef_680 β) (matrixDef_518 Ω) := by
  funext x
  obtain ⟨w, hw⟩ := core_arithmetic_exists_lem_294 β
  have e : 16 • wittSubspaceDef_170 l = wittSubspaceDef_170 ((16 : ℤ) • l) := by
    rw [core_arithmetic_eq_zero_lem_986, ← Nat.cast_smul_eq_nsmul ℝ]
    norm_num
  rw [complex_analytic_prop_lem_48, e, complex_analytic_eq_lem_72 h_step_hyp_61992, ← core_arithmetic_eq_lem_17550,
    ← matrix_linear_eq_lem_13108, ← matrix_linear_eq_lem_13108, ← mul_assoc, ← matrix_linear_eq_lem_13108, ← core_arithmetic_eq_lem_12668,
    show (2 : ℝ) • matrixDef_680 β = wittSubspaceDef_170 w from hw,
      core_arithmetic_eq_lem_18276]
  refine (congrArg (· * _)
    ((core_arithmetic_eq_lem_5658 (128 * (l.1 ⬝ᵥ l.2) + 8 * (w.1 ⬝ᵥ l.2 - w.2 ⬝ᵥ l.1)) ?_).trans
    matrix_linear_ne_zero_lem_794)).trans
    (one_mul _)
  simp only [Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  push_cast
  ring

theorem PolynomialRingsNs254.PolynomialRingsNs2152.polynomial_rings_exists_of_matrix_lem_2 {U W : MatrixStruct42 (Fin g) →ₗ[ℝ] MatrixStruct42 (Fin g)}
    (h : Y.PolynomialRingsNs2152 Y' U)
    {Ω T : Matrix (Fin g) (Fin g) ℂ} (h_step_hyp_61992 : ComplexAnalyticNs12 Ω) (linear : ∀ a,
      matrixDef_640 Ω (W a) = T *ᵥ matrixDef_640 Y.cover.Ω a)
    (integral : ∀ a, Y.cover.map a = 0 → ∃ l, W a = wittSubspaceDef_170 l) {j : ℕ}
    (form : ∀ a b, wittSubspaceDef_82 (U a) (U b) + wittSubspaceDef_82 (W a) (W b) = 4 ^ j * wittSubspaceDef_82
      a b) :
    ∃ G, Y.IsArtinGaloisExistsPred326 Y' (4 ^ j) (Y.matrix_linear_prop_lem_2 Y' U) G := by
  obtain ⟨β, hβ⟩ := Function.ne_iff.1 (abs_ne_zero_lem_314 h_step_hyp_61992 even_two two_ne_zero 0)
  rw [witt_subspace_eq_lem_3402 h_step_hyp_61992] at hβ
  replace hβ : complex_analytic_prop_lem_48 1 (matrixDef_680 β) (matrixDef_518 Ω) 0 ≠ 0 := by simpa using hβ
  obtain ⟨T', linear'⟩ := h.linear
  have two : (2 : ℝ) ^ j ≠ 0 := by positivity
  let r : ℝ := ((2 : ℝ) ^ j)⁻¹
  have sum_eq_lem_1672 (a b) :
    wittSubspaceDef_82 (r • U a) (r • U b) + wittSubspaceDef_82 (r • W a)
    (r • W b) = wittSubspaceDef_82 a b := by
    simp only [core_arithmetic_eq_lem_12668, core_arithmetic_eq_lem_21946, ← mul_add, form, r]
    rw [show (4 : ℝ) ^ j = 2 ^ j * 2 ^ j by rw [← mul_pow]; norm_num]
    field_simp
  have scale (n : ℕ) (x : MatrixStruct42 (Fin g)) : r • ((n * 2 ^ j) • x) = n • x := by
    rw [← Nat.cast_smul_eq_nsmul ℝ, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    congr 1
    simp only [r]
    push_cast
    field_simp
  have key (i) : ∃ Q : MvPolynomial (Fin m) ℂ, Q.IsHomogeneous (4 ^ j) ∧ ∀ x,
      Y'.ψ i (r • U (2 ^ j • x)) * complex_analytic_prop_lem_48 1 (matrixDef_680 β) (matrixDef_518 Ω)
        (r • W (2 ^ j • x)) = eval (fun i => Y.ψ i x) Q := by
    refine Y.matrix_linear_eq_of_submodule_lem_32.mvpoly_poly_eq_lem_1528 j (F := fun x =>
      Y'.ψ i (r • U x) * complex_analytic_prop_lem_48 1 (matrixDef_680 β) (matrixDef_518 Ω)
        (r • W x)) ?_ fun l hl => ?_
    · have artin_galois_prop_lem_1672 := ComplexAnalyticNs112.sum_prod_mem_of_mvpoly_poly_lem (k := 1) Y.cover.absDef_314 (W := ![Y'.cover.Ω,
        Ω]) (l := fun _ => 1)
        (G := ![Y'.ψ i, complex_analytic_prop_lem_48 1 (matrixDef_680 β) (matrixDef_518 Ω)])
          (Fin.forall_fin_two.2 ⟨Y'.cover.absDef_314, h_step_hyp_61992⟩)
        (Fin.forall_fin_two.2 ⟨(Y'.matrix_linear_eq_of_submodule_lem_32.isTheta i).1,
          h_step_hyp_61992.complex_analytic_prop_lem_72.complex_analytic_prop_lem_48 h_step_hyp_61992 _⟩) ![r • U, r • W] ![r • T', r • T]
        (Fin.forall_fin_two.2 ⟨fun a => by simp [matrix_linear_eq_lem_10492, linear', smul_mulVec],
          fun a => by simp [matrix_linear_eq_lem_10492, linear, smul_mulVec]⟩)
        fun a b => by simpa using sum_eq_lem_1672 a b
      simpa using artin_galois_prop_lem_1672
    · funext x
      obtain ⟨l', e⟩ := integral l hl
      have p := congrFun ((Y'.matrix_linear_eq_of_submodule_lem_32.isTheta i).2 _ (h.kernel l hl)) (r • U x)
      have p' := congrFun (matrix_linear_eq_of_matrix_lem_726 h_step_hyp_61992 β l') (r • W x)
      rw [← p, ← p', complex_analytic_prop_lem_48, TorusFourierNs22.complex_analytic_prop_lem_48.eq_1 1 (16 • U l),
        TorusFourierNs22.complex_analytic_prop_lem_48.eq_1 1 (16 • wittSubspaceDef_170 l'), ← sum_eq_lem_1672, map_add, map_add,
        smul_add, smul_add, map_nsmul, map_nsmul,
        scale, scale, e, Complex.ofReal_add, mul_add, matrix_linear_eq_lem_13108]
      ring
  choose Q hQ value using key
  have value' (a i) :
    eval (Y.mvpolyPolyDef_1202 a) (Q i) = complex_analytic_prop_lem_48 1 (matrixDef_680 β) (matrixDef_518 Ω)
    (W (16 • a)) * Y'.mvpolyPolyDef_1202 (U a) i := by
    have := value i (16 • a)
    rw [map_nsmul U, map_nsmul W, ← one_mul (2 ^ j), scale, scale, one_smul, one_smul, map_nsmul U,
      mul_comm] at this
    exact this.symm
  refine ⟨Q, hQ, ?_, ?_⟩
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 (Y'.polynomial_rings_ne_zero_lem_448 (U 0))
    exact ⟨i, by rw [value', smul_zero, map_zero W]; exact mul_ne_zero hβ hi⟩
  · rintro a a' ⟨b, hb⟩
    obtain ⟨c, hc⟩ := polynomial_rings_eq_lem_648.1 (congrArg Prod.fst hb).symm
    obtain ⟨c', hc'⟩ := polynomial_rings_eq_lem_648.1 (congrArg Prod.snd hb)
    refine ⟨c ^ 4 ^ j * (complex_analytic_prop_lem_48 1 (matrixDef_680 β) (matrixDef_518 Ω) (W (16 • b)) * c'),
      fun i => ?_⟩
    rw [show Y.mvpolyPolyDef_1202 a = fun i => c * Y.mvpolyPolyDef_1202 b i from funext hc,
      mvpoly_poly_eq_lem_336 (hQ i),
      value', hc']
    ring

end CoreArithmeticNs2522

end
