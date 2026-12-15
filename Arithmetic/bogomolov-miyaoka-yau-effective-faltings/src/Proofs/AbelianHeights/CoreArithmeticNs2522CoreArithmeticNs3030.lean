import Proofs.ArtinGalois.CoreArithmeticNs2522ArtinGaloisEqPart5
import Proofs.MatrixLinear.CoreArithmeticNs2522MatrixMatrix220Part2

section

open ExplicitBounds.SchemesCurvesGaloisNs ExplicitBounds.TorusFourierNs22
namespace CoreArithmeticNs2522

open Matrix

variable {g h : ℕ}

def CoreArithmeticNs3030 (Ω : Matrix (Fin g) (Fin g) ℂ) (W : Matrix (Fin h) (Fin h) ℂ) (k : ℕ) : Prop :=
  ∃ r ≤ k, ∃ (A : Fin r → Matrix (Fin h) (Fin g) ℂ) (Φ : Fin r →
    Matrix (Fin h ⊕ Fin h) (Fin g ⊕ Fin g) ℤ),
    (∀ i, A i * matrixMatrixDef_136 Ω = matrixMatrixDef_136 W * (Φ i).map ((↑) : ℤ → ℂ)) ∧
      ∑ i, (Φ i)ᵀ * J (Fin h) ℤ * Φ i = k ^ 2 • J (Fin g) ℤ

end CoreArithmeticNs2522

end

section

open ExplicitBounds ExplicitBounds.TorusFourierNs22
namespace CoreArithmeticNs2522

open Matrix

variable {g h k M : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {W : Matrix (Fin h) (Fin h) ℂ}

noncomputable def matrixMatrixDef_100 (Φ : Matrix (Fin h ⊕ Fin h) (Fin g ⊕ Fin g) ℤ) :
    MatrixStruct42 (Fin g) →ₗ[ℝ] MatrixStruct42 (Fin h) :=
  (LinearEquiv.sumArrowLequivProdArrow _ _ ℝ ℝ).toLinearMap ∘ₗ (Φ.map ((↑) : ℤ → ℝ)).mulVecLin ∘ₗ
    (LinearEquiv.sumArrowLequivProdArrow _ _ ℝ ℝ).symm.toLinearMap

variable (Φ : Matrix (Fin h ⊕ Fin h) (Fin g ⊕ Fin g) ℤ)

private theorem core_arithmetic_eq_lem_13472 (a : MatrixStruct42 (Fin g)) :
    Sum.elim (matrixMatrixDef_100 Φ a).1 (matrixMatrixDef_100 Φ a).2 = Φ.map ((↑) : ℤ → ℝ) *ᵥ Sum.elim a.1 a.2 := by
  ext (i | i) <;> rfl

private theorem abelian_heights_exists_lem_162 (l : (Fin g → ℤ) × (Fin g → ℤ)) :
    ∃ l', matrixMatrixDef_100 Φ (wittSubspaceDef_170 l) = wittSubspaceDef_170 l' := by
  refine ⟨(fun i => (Φ *ᵥ Sum.elim l.1 l.2) (.inl i), fun i => (Φ *ᵥ Sum.elim l.1 l.2) (.inr i)),
    ?_⟩
  ext i
  · exact (congrFun (core_arithmetic_eq_lem_13472 Φ _) (.inl i)).trans (by simp [wittSubspaceDef_170, mulVec, dotProduct])
  · exact (congrFun (core_arithmetic_eq_lem_13472 Φ _) (.inr i)).trans (by simp [wittSubspaceDef_170, mulVec, dotProduct])

private theorem abelian_heights_eq_of_matrix_lem_10 {A : Matrix (Fin h) (Fin g) ℂ}
    (e : A * matrixMatrixDef_136 Ω = matrixMatrixDef_136 W * Φ.map ((↑) : ℤ → ℂ))
    (a : MatrixStruct42 (Fin g)) : matrixDef_640 W (matrixMatrixDef_100 Φ a) = A *ᵥ matrixDef_640 Ω a := by
  have p {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ) (a : MatrixStruct42 (Fin n)) :
      matrixDef_640 X a = matrixMatrixDef_136 X *ᵥ matrixDef_856 (Sum.elim a.1 a.2) := by
    rw [fromCols_mulVec, one_mulVec]
    rfl
  rw [p, p, mulVec_mulVec, e, core_arithmetic_eq_lem_13472, ← mulVec_mulVec]
  congr 1
  ext i
  simp [matrixDef_856, mulVec, dotProduct, -Fintype.sum_sum_type]

theorem abelian_heights_eq_lem_2686 (a b : MatrixStruct42 (Fin g)) :
    wittSubspaceDef_82 a b = -(Sum.elim a.1 a.2 ⬝ᵥ (J (Fin g) ℤ).map ((↑) : ℤ →
      ℝ) *ᵥ Sum.elim b.1 b.2) := by
  have : (J (Fin g) ℤ).map ((↑) : ℤ → ℝ) = J (Fin g) ℝ := by
    ext (i | i) (j | j) <;> simp [J, one_apply]
  rw [this, J, fromBlocks_mulVec]
  simp [wittSubspaceDef_82, neg_mulVec, sub_eq_neg_add]

private theorem sum_eq_of_matrix_lem_90 {r : ℕ} {Φ : Fin r →
    Matrix (Fin h ⊕ Fin h) (Fin g ⊕ Fin g) ℤ}
    (e : ∑ i, (Φ i)ᵀ * J (Fin h) ℤ * Φ i = k ^ 2 • J (Fin g) ℤ) (a b : MatrixStruct42 (Fin g)) :
    ∑ i, wittSubspaceDef_82 (matrixMatrixDef_100 (Φ i) a) (matrixMatrixDef_100 (Φ i) b) = k ^ 2 * wittSubspaceDef_82 a b := by
  have m {α β γ : Type} [Fintype β] (X : Matrix α β ℤ) (Y : Matrix β γ ℤ) :
      (X * Y).map ((↑) : ℤ → ℝ) = X.map ((↑) : ℤ → ℝ) * Y.map ((↑) : ℤ → ℝ) :=
    Matrix.map_mul (f := Int.castRingHom ℝ)
  have e' := congrArg (Int.castRingHom ℝ).mapMatrix e
  rw [map_sum, map_nsmul] at e'
  replace e' : ∑ i, ((Φ i)ᵀ * J (Fin h) ℤ * Φ i).map ((↑) : ℤ → ℝ) = k ^ 2 • (J (Fin g) ℤ).map
    ((↑) : ℤ → ℝ) := e'
  rw [abelian_heights_eq_lem_2686, mul_neg, ← Nat.cast_pow, ← nsmul_eq_mul, ← dotProduct_smul, ← smul_mulVec,
    ← e', sum_mulVec,
    dotProduct_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [abelian_heights_eq_lem_2686, core_arithmetic_eq_lem_13472, core_arithmetic_eq_lem_13472, m, m, ← mulVec_mulVec, ← mulVec_mulVec,
    dotProduct_mulVec _ ((Φ i)ᵀ.map _),
    transpose_map, vecMul_transpose]

theorem CoreArithmeticNs3030.sum_prod_exists_lem_2 (s : CoreArithmeticNs3030 Ω W k) (k₀ : k ≠ 0) (M₀ : M ≠ 0)
    (h_step_hyp_61992 : ComplexAnalyticNs12 Ω) (hW : ComplexAnalyticNs12 W) :
    ∃ r ≤ k, ∃ c : ℂ, c ≠ 0 ∧ ∀ b, ∃ (u : CoreArithmeticStruct10 (Fin g) (2 * k) → ℂ) (s : _ → Fin r →
      CoreArithmeticStruct10 (Fin h) (2 * M * k * k)),
      (∀ d, IsOfFinOrder (u d)) ∧ c * matrixMatrixDef_44 M Ω b = ∑ d, u d * ∏ i,
        matrixMatrixDef_44 (2 * M * k * k) W (s d i) := by
  obtain ⟨r, hr, A, Φ, hA, hΦ⟩ := s
  have k₁ : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 k₀
  have M₁ : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 M₀
  have := NeZero.mk (mul_ne_zero two_ne_zero k₀)
  obtain ⟨β, hβ⟩ := Function.ne_iff.1 (abs_ne_zero_lem_314 hW even_two two_ne_zero 0)
  rw [witt_subspace_eq_lem_3402 hW] at hβ
  let T (i) := (k : ℝ)⁻¹ • matrixMatrixDef_100 (Φ i)
  have form (a b) : ∑ i, 1 * wittSubspaceDef_82 (T i a) (T i b) = 1 * wittSubspaceDef_82 a b := by
    simp only [T, LinearMap.smul_apply, core_arithmetic_eq_lem_12668, core_arithmetic_eq_lem_21946,
      ← Finset.mul_sum, sum_eq_of_matrix_lem_90 hΦ]
    field_simp
  have artin_galois_prop_lem_1672 := ComplexAnalyticNs112.sum_prod_mem_of_mvpoly_poly_lem h_step_hyp_61992 (fun _ => hW) (fun _ =>
    hW.complex_analytic_prop_lem_72.complex_analytic_prop_lem_48 hW (matrixDef_680 β)) T (fun i =>
      ((k : ℝ)⁻¹ : ℝ) • A i)
    (fun i a => by
      rw [LinearMap.smul_apply, matrix_linear_eq_lem_10492, abelian_heights_eq_of_matrix_lem_10 _ (hA i),
        smul_mulVec]; rfl) form
  choose c hc using core_arithmetic_eq_lem_20392 (m := 2 * k) h_step_hyp_61992 (even_two_mul k) artin_galois_prop_lem_1672 fun l =>
    funext fun x => by
    obtain ⟨w, hw⟩ := core_arithmetic_exists_lem_294 β
    have shift (i) :
      complex_analytic_prop_lem_48 1 (matrixDef_680 β) (matrixDef_518 W)
      (T i (x + ((2 * k : ℕ) : ℝ) • wittSubspaceDef_170 l)) =
        wittSubspaceDef_304 (-(1 * wittSubspaceDef_82 (T i (((2 * k : ℕ) : ℝ) • wittSubspaceDef_170 l)) (T i x) : ℝ)) *
          complex_analytic_prop_lem_48 1 (matrixDef_680 β) (matrixDef_518 W) (T i x) := by
      obtain ⟨l', e⟩ := abelian_heights_exists_lem_162 (Φ i) l
      have : T i (((2 * k : ℕ) : ℝ) • wittSubspaceDef_170 l) = wittSubspaceDef_170 ((2 : ℤ) • l') := by
        rw [map_smul, LinearMap.smul_apply, e, smul_smul, core_arithmetic_eq_zero_lem_986]
        congr 1
        push_cast
        field_simp
      rw [map_add, this, complex_analytic_eq_lem_72 hW, ← core_arithmetic_eq_lem_17550,
        ← matrix_linear_eq_lem_13108, ← matrix_linear_eq_lem_13108, ← core_arithmetic_eq_lem_12668,
        show (2 : ℝ) • matrixDef_680 β = wittSubspaceDef_170 w from hw,
          core_arithmetic_eq_lem_18276, one_mul]
      congr 1
      refine core_arithmetic_eq_lem_5658 (2 * (l'.1 ⬝ᵥ l'.2) + (w.1 ⬝ᵥ l'.2 - w.2 ⬝ᵥ l'.1)) ?_
      simp only [Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul, smul_eq_mul]
      push_cast
      ring
    rw [complex_analytic_prop_lem_48, Finset.prod_congr rfl fun i _ => shift i, Finset.prod_mul_distrib,
      ← sum_prod_mem_lem_238, ← mul_assoc, ← matrix_linear_eq_lem_13108,
      Finset.sum_neg_distrib, ← Complex.ofReal_sum, form, Complex.ofReal_mul, add_neg_cancel,
        matrix_linear_ne_zero_lem_794, one_mul]
  obtain ⟨e, he⟩ : ∃ e, c e ≠ 0 := by
    by_contra! z
    have := congrFun (card_eq_of_sum_lem_8 (m := 2 * k) (F := fun a => ∏ i,
      complex_analytic_prop_lem_48 1 (matrixDef_680 β) (matrixDef_518 W) (T i a))) 0
    simp only [hc, z, zero_smul, Finset.sum_const_zero, Pi.zero_apply, Pi.smul_apply, map_zero,
      smul_eq_mul] at this
    exact mul_ne_zero (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
      (Finset.prod_ne_zero_iff.2 fun _ _ => hβ) this.symm
  refine ⟨r, hr, c e, he, fun b => ?_⟩
  have value (d : CoreArithmeticStruct10 (Fin g) (2 * k)) (i) :
    ∃ (u : ℂ) (s : CoreArithmeticStruct10 (Fin h) (2 * M * k * k)), IsOfFinOrder u ∧
      complex_analytic_prop_lem_48 1 (matrixDef_680 β) (matrixDef_518 W)
        (T i (matrixDef_680 b - matrixDef_680 e + wittSubspaceDef_170 (coreArithmeticDef_2590 d))) = u *
        matrixMatrixDef_44 (2 * M * k * k) W s := by
    obtain ⟨l, q⟩ :=
      abelian_heights_exists_lem_162 (Φ i) ((2 * k : ℤ) • coreArithmeticDef_2590 b + (-M : ℤ) • coreArithmeticDef_2590 e +
      (2 * M * k : ℤ) • coreArithmeticDef_2590 d)
    convert matrix_linear_eq_lem_10606 hW (M := 2 * M * k * k) (by positivity) ⟨M * k * k, by
      ring⟩ l β
    rw [core_arithmetic_eq_lem_118, ← q, LinearMap.smul_apply, ← map_smul, ← map_smul, core_arithmetic_lt_lem_298,
      core_arithmetic_lt_lem_298, core_arithmetic_eq_zero_lem_986, core_arithmetic_eq_zero_lem_986, core_arithmetic_eq_zero_lem_986,
      core_arithmetic_eq_lem_22874, core_arithmetic_eq_lem_22874]
    congr 1
    push_cast
    match_scalars <;> field_simp
  choose u s hu value using value
  have rat : IsMatrixExistsPred50 (matrixDef_680 b - matrixDef_680 e) := by
    simpa [sub_eq_add_neg] using core_arithmetic_prop_lem_3338 (core_arithmetic_prop_lem_3350 b)
      (core_arithmetic_prop_lem_2516 (core_arithmetic_prop_lem_3350 e) (-1))
  refine ⟨_, s, fun d =>
    (artin_galois_prop_lem_2372 (core_arithmetic_prop_lem_3350 e) rat (-1)).mul
    ((artin_galois_prop_lem_2372 (core_arithmetic_prop_lem_3350 e)
      (core_arithmetic_prop_lem_2208 (coreArithmeticDef_2590 d)) (-2)).mul
      ((artin_galois_eq_lem_4372 ((coreArithmeticDef_2590 d).1 ⬝ᵥ (coreArithmeticDef_2590 d).2 : ℤ)).mul
      ((artin_galois_prop_lem_2372 (core_arithmetic_prop_lem_2208 (coreArithmeticDef_2590 d)) rat 1).mul
        (Finset.prod_induction (s := Finset.univ) (u d) _ (fun _ _ => .mul) .one fun i _ =>
          hu d i)))), ?_⟩
  have q := congrFun (hc e) (matrixDef_680 b - matrixDef_680 e)
  simp only [IsSubmoduleIffPred22, coreArithmeticDef_124, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    TorusFourierNs22.complex_analytic_prop_lem_48.eq_1 1 (wittSubspaceDef_170 _),
    TorusFourierNs22.complex_analytic_prop_lem_48.eq_1 1 (matrixDef_680 e), value,
    sub_add_cancel, Finset.prod_mul_distrib] at q
  simp only [mul_assoc, ← Finset.mul_sum]
  push_cast at q ⊢
  rw [q, mul_left_comm, ← mul_assoc (wittSubspaceDef_304 _), ← matrix_linear_eq_lem_13108, neg_mul, neg_add_cancel, matrix_linear_ne_zero_lem_794,
    one_mul, matrixMatrixDef_44]

end CoreArithmeticNs2522

end

section

open ExplicitBounds.TorusFourierNs22
namespace CoreArithmeticNs2522

open Matrix Module Height

theorem abelian_heights_ne_zero_of_matrix_lem_6 {g M : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} (h : ComplexAnalyticNs12 Ω) (hM : Even M)
    (M₀ : M ≠ 0) :
    matrixMatrixDef_44 M Ω ≠ 0 := fun e => abs_ne_zero_lem_314 h hM M₀ 0 (funext fun b => by
  rw [witt_subspace_eq_lem_3402 h, complex_analytic_prop_lem_48, zero_add, show matrixDef_518 _ _ = 0 from congrFun e b,
    mul_zero, Pi.zero_apply])

theorem log_height_finrank_matrix_ne_zero_lem :
    ∃ H : ℕ → ℕ, Computable H ∧ ∀ (g h k M n : ℕ) (L : Type) [Field L] [NumberField L]
    (z : WittSubspaceNs800 g M L) (W : Matrix (Fin h) (Fin h) ℂ), g + h + k + M ≤ n → k ≠ 0 → M ≠ 0 →
      finrank ℚ L ≤ n → ComplexAnalyticNs12 W →
      AbelianHeightsNs294 n W → CoreArithmeticNs3030 z.Ω W k → logHeight z.y ≤ H n := by
  refine ⟨fun n => n * ((2 * n) ^ n * (2 * n) ^ n + n * (2 ^ n * 2 ^ n + n)), by fun_prop, ?_⟩
  rintro g h k M n L _ _ z W hn k₀ hM hL hW ⟨L', _, i', w, κ, e, -, hw⟩ s
  obtain ⟨r, hr, c, c₀, hc⟩ := s.sum_prod_exists_lem_2 k₀ hM z.absDef_314 hW
  obtain ⟨μ, μ₀, hμ⟩ := z.core_arithmetic_prop_of_matrix_lem_110
  have M₀ : 2 * M * k * k ≠ 0 := by positivity
  have two : 2 ∣ 2 * M * k * k := ⟨M * k * k, by ring⟩
  have ne : κ • (i' ∘ w) ≠ 0 := fun q => abelian_heights_ne_zero_of_matrix_lem_6 hW (M := 8) (by decide) (by
    decide) (funext fun b => by
    rw [sum_eq_lem_86 hW, e, q, Pi.zero_apply, mul_zero])
  have inf_place_fld_8 := left_ne_zero_of_smul ne
  have := NeZero.mk (mul_ne_zero two_ne_zero k₀)
  have key := log_height_finrank_le_of_sum_prod_lem (δ := CoreArithmeticStruct10 (Fin h) 2) (ε := CoreArithmeticStruct10 (Fin g)
    (2 * k)) z.i i' (y := z.y) (w := w)
    (fun q => ne (by ext; simp [q])) (θ := κ⁻¹ • matrixMatrixDef_44 (2 * M * k * k) W)
    (smul_ne_zero (inv_ne_zero inf_place_fld_8) (abelian_heights_ne_zero_of_matrix_lem_6 hW (even_iff_two_dvd.2 two) M₀)) (m := 2 ^ h)
      (n := r)
    (by positivity) (c := κ⁻¹ ^ r * (c * μ)) (by positivity) (fun b => by
      obtain ⟨u, s, t, hu, q⟩ := sum_exists_lem_96 hW M₀ two b
      refine ⟨u, s, t, hu, ?_⟩
      simp only [Pi.smul_apply, smul_eq_mul, e, Function.comp_apply] at q ⊢
      rw [mul_pow, mul_left_comm, q, Finset.mul_sum]
      exact Finset.sum_congr rfl fun d _ => by field_simp) fun b => by
      obtain ⟨u, s, hu, q⟩ := hc b
      refine ⟨u, s, hu, ?_⟩
      simp only [Pi.smul_apply, smul_eq_mul, hμ, Function.comp_apply, Finset.prod_mul_distrib,
        Finset.prod_const,
        Finset.card_univ, Fintype.card_fin] at q ⊢
      rw [mul_assoc, mul_assoc, q, Finset.mul_sum]
      exact Finset.sum_congr rfl fun d _ => mul_left_comm ..
  have low : logHeight w / finrank ℚ L' ≤ n :=
    (div_le_self (logHeight_nonneg w) (Nat.one_le_cast.2 finrank_pos)).trans
      ((Real.log_le_self (mulHeight_pos w).le).trans hw)
  have card (a m b : ℕ) (ha : a ≤ n) (hm : m ≤ b) (hb : 0 < b) :
    Fintype.card (CoreArithmeticStruct10 (Fin a) m) ≤ b ^ n * b ^ n := by
    have := (Nat.pow_le_pow_left hm a).trans (Nat.pow_le_pow_right hb ha)
    simpa using Nat.mul_le_mul this this
  have := logHeight_nonneg w
  rw [div_le_iff₀' (Nat.cast_pos.2 finrank_pos)] at key
  rw [Nat.cast_mul, Nat.cast_add, Nat.cast_mul n, Nat.cast_add]
  refine key.trans ?_
  gcongr
  exacts [card _ _ _ (by omega) (by omega) (by omega), by
    omega, card _ _ _ (by omega) le_rfl two_pos]

end CoreArithmeticNs2522

end
