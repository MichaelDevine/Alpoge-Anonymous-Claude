import Proofs.CoreArithmetic.CoreArithmeticNs2522SurjExists24Part2
import Proofs.AbelianHeights.CombinatoricsGraphNs334CombinatoricsGraphNs98

section

open ExplicitBounds.TorusFourierNs22
namespace CoreArithmeticNs2522

open Height Module

def LogHeightFinrankMatrixStruct (g N c : ℕ) : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (Ω : Matrix (Fin g) (Fin g) ℂ)
  (a : MatrixStruct42 (Fin g)) y x w, ComplexAnalyticNs12 Ω → PolynomialRingsRepresentsNs i y (matrixMatrixDef_44 N Ω) →
    PolynomialRingsRepresentsNs i x (core_arithmetic_nonempty_lem N Ω a) →
    PolynomialRingsRepresentsNs i w (tangent_2 N Ω a) →
      (g + 1) * logHeight x + logHeight y ≤ logHeight w + c * finrank ℚ L

def MatrixLinearAlgebraNs2 : Prop := ∃ c : ℕ → ℕ → ℕ, Computable₂ c ∧ ∀ g N : ℕ, 2 * coreArithmeticDef_1530 g ≤ N → 4 ∣ N →
    LogHeightFinrankMatrixStruct g N (c g N)

end CoreArithmeticNs2522

end

section

open ExplicitBounds.TorusFourierNs22
namespace CoreArithmeticNs2522

open Matrix Complex Arithmetic2.AbelianHeights

variable {g N : ℕ}

private theorem matrix_linear_eq_lem_7446 {Ω : Matrix (Fin g) (Fin g) ℂ} (h : ComplexAnalyticNs12 Ω)
    (a b : MatrixStruct42 (Fin g)) (l : Fin g → ℤ) :
    wittSubspaceDef_304 (2 * (IsIdealCardAbsExistsPred b l ⬝ᵥ matrixDef_640 Ω a)) * term Ω b l =
      wittSubspaceDef_304 (-(matrixDef_856 a.1 ⬝ᵥ matrixDef_640 Ω a)) * wittSubspaceDef_304 (wittSubspaceDef_82 b a) * term Ω
        (a + b) l := by
  rw [mul_assoc, matrix_linear_eq_lem_12612 h.1, ← mul_assoc, ← matrix_linear_eq_lem_13108, neg_add_cancel, matrix_linear_ne_zero_lem_794, one_mul]

private theorem core_arithmetic_eq_of_matrix_lem_444 {Ω : Matrix (Fin g) (Fin g) ℂ} (h : ComplexAnalyticNs12 Ω)
    (a : MatrixStruct42 (Fin g)) (b : CoreArithmeticStruct10 (Fin g) N) :
    derivAbsDef_20 N (Ω, matrixDef_640 Ω a) (.inr b) (.inl (.inl true)) =
      wittSubspaceDef_304 (-(matrixDef_856 a.1 ⬝ᵥ matrixDef_640 Ω a)) * coreArithmeticDef_2526 b * matrixDef_10 N Ω a b none := by
  simp only [matrix_linear_eq_lem_2634 (P := (Ω, matrixDef_640 Ω a)) h, Pi.smul_apply, smul_eq_mul, matrixDef_430,
    matrixAbsDef_4, matrix_linear_eq_lem_7446 h, matrixDef_10,
    of_apply, sum_eq_lem_1990, Option.elim_none, ite_true, one_mul, tsum_mul_left]
  ring

private theorem core_arithmetic_eq_of_matrix_lem_238 {Ω : Matrix (Fin g) (Fin g) ℂ} (h : ComplexAnalyticNs12 Ω)
    (a : MatrixStruct42 (Fin g)) (b : CoreArithmeticStruct10 (Fin g) N)
    (j : Fin g) : derivAbsDef_20 N (Ω, matrixDef_640 Ω a) (.inr b) (.inl (.inr j)) =
      wittSubspaceDef_304 (-(matrixDef_856 a.1 ⬝ᵥ matrixDef_640 Ω a)) * coreArithmeticDef_2526 b *
        (matrixDef_10 N Ω a b (some j) - a.1 j * matrixDef_10 N Ω a b none) := by
  have e : ∑' l, IsIdealCardAbsExistsPred (matrixDef_680 b) l j * term Ω (a + matrixDef_680 b) l =
      matrixSumMatrixDef_26 Ω (a + matrixDef_680 b) (some j) - a.1 j * matrixSumMatrixDef_26 Ω
        (a + matrixDef_680 b) none := by
    rw [sum_eq_lem_1990, sum_eq_lem_1990, ← tsum_mul_left,
      ← (norm_eq_lem_266 h.2 _ _).of_norm.tsum_sub
      ((norm_eq_lem_266 h.2 _ _).of_norm.mul_left _)]
    refine tsum_congr fun l => ?_
    simp only [IsIdealCardAbsExistsPred, Option.elim, Prod.fst_add, Pi.add_apply, ofReal_add]
    ring
  simp only [matrix_linear_eq_lem_2634 (P := (Ω, matrixDef_640 Ω a)) h, Pi.smul_apply, smul_eq_mul, matrixDef_430,
    matrixAbsDef_4, matrix_linear_eq_lem_7446 h, matrixDef_10,
    of_apply, ite_true, mul_left_comm (IsIdealCardAbsExistsPred _ _ _), tsum_mul_left, e]
  ring

theorem norm_prod_le_of_matrix_lem {Ω : Matrix (Fin g) (Fin g) ℂ} (h : ComplexAnalyticNs12 Ω)
    (a : MatrixStruct42 (Fin g)) : ∃ d : ℂ, 1 ≤ ‖d‖ ∧
    (∀ b : CoreArithmeticStruct10 (Fin g) N,
      matrixDef_362 N Ω (matrixDef_640 Ω a) b = d * coreArithmeticDef_2526 b * core_arithmetic_nonempty_lem N Ω a b) ∧
      ∀ f, detDef_32 N f (Ω, matrixDef_640 Ω a) = d ^ (g + 1) * (∏ i,
        coreArithmeticDef_2526 (f i)) * tangent_2 N Ω a f := by
  refine ⟨wittSubspaceDef_304 (-(matrixDef_856 a.1 ⬝ᵥ matrixDef_640 Ω a)), ?_, fun b => ?_, fun f => ?_⟩
  · rw [diff_exp_norm_eq_lem, matrixDef_640, dotProduct_add, matrix_linear_eq_lem_8152, neg_im, add_im,
      ofReal_im, add_zero, matrix_linear_eq_lem_6356,
      matrix_linear_eq_lem_6370, mul_neg, neg_neg, Real.one_le_exp_iff]
    exact mul_nonneg Real.pi_pos.le (by simpa using h.2.posSemidef.dotProduct_mulVec_nonneg a.1)
  · exact core_arithmetic_eq_of_matrix_lem_444 h a b
  · rw [detDef_32, tangent_2,
      show wittSubspaceDef_304 (-(matrixDef_856 a.1 ⬝ᵥ matrixDef_640 Ω a)) ^ (g + 1) * ∏ i, coreArithmeticDef_2526 (f i) =
      ∏ i, wittSubspaceDef_304 (-(matrixDef_856 a.1 ⬝ᵥ matrixDef_640 Ω a)) * coreArithmeticDef_2526 (f i) by
        simp [Finset.prod_mul_distrib], ← det_mul_column,
      ← det_transpose, ← det_transpose (of _)]
    refine det_eq_of_forall_row_eq_smul_add_const (fun t => t.elim 0 fun j =>
      -(a.1 j : ℂ)) none rfl fun t i => ?_
    cases t with
    | none => simpa [core_arithmetic_nonempty_lem] using core_arithmetic_eq_of_matrix_lem_444 h a (f i)
    | some j =>
      simp only [transpose_apply, of_apply, submatrix_apply, Option.elim_some, id, core_arithmetic_eq_of_matrix_lem_238 h]
      ring

theorem exp_norm_exists_lem_12 (hN : 2 * coreArithmeticDef_1530 g ≤ N) : ∃ r c : ℝ, 0 < c ∧
    4 ^ g * r < Real.pi / (32 * (g + 1).factorial) ∧ ∀ P : MatrixStruct36 g, CombinatoricsGraphNs10 P.1 →
      ∃ f, c * Real.exp (-(r * matrixSumMatrixDef_2 P.1)) ≤ ‖detDef_32 N f P‖ ^ 4 := by
  have L₀ : (0 : ℝ) < coreArithmeticDef_1530 g := by
    unfold coreArithmeticDef_1530
    positivity
  have hN' : 2 * (coreArithmeticDef_1530 g : ℝ) ≤ N := by exact_mod_cast hN
  have N₀ : (0 : ℝ) < N := by linarith
  refine ⟨4 * (4 * Real.pi * (g + 1) * g ^ 2 / N ^ 2), (1 / (2 * N ^ g)) ^ 4, by positivity,
    lt_of_le_of_lt ?_ (card_lt_lem_10 g), fun P hP => ?_⟩
  · rw [Fintype.card_fin]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity), mul_comm 4, mul_assoc]
    exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
  obtain ⟨E, hE⟩ := hP.absDef_314.complex_analytic_eq_lem_676
  obtain ⟨a, ha⟩ := E.surjective P.2
  obtain ⟨d, d₁, -, hd⟩ := norm_prod_le_of_matrix_lem (N := N) hP.absDef_314 a
  obtain ⟨f, hf⟩ := hP.exp_norm_le_lem_8 (N := N) (by omega) a
  refine ⟨f, ?_⟩
  have e : ‖detDef_32 N f P‖ = ‖d‖ ^ (g + 1) * ‖detMatrixDef P.1 fun i =>
    a + matrixDef_680 (f i)‖ := by
    have e₁ : tangent_2 N P.1 a f = (∏ i, wittSubspaceDef_304 (wittSubspaceDef_82 (matrixDef_680 (f i)) a)) *
      detMatrixDef P.1 fun i => a + matrixDef_680 (f i) :=
      det_mul_column _ _
    rw [show P = (P.1, matrixDef_640 P.1 a) by rw [← hE, ha], hd, e₁]
    simp [coreArithmeticDef_2526, matrix_linear_eq_lem_8152, diff_exp_norm_eq_lem]
  rw [mul_assoc 4, ← mul_neg, show (4 : ℝ) * _ = (4 : ℕ) * _ from rfl, Real.exp_nat_mul, ← mul_pow,
    e]
  refine pow_le_pow_left₀ (by positivity) ?_ _
  rw [one_div, inv_mul_le_iff₀ (by positivity)]
  exact hf.trans (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ d₁))
    (by positivity))

end CoreArithmeticNs2522

end

section

open ExplicitBounds.TorusFourierNs22
namespace CoreArithmeticNs2522

open Matrix Complex Arithmetic2.AbelianHeights CombinatoricsGraphNs334

variable {g N : ℕ}

private theorem card_le_lem_518 (hN : N ≠ 0) (p : CoreArithmeticNs1942 g N → Prop) :
    Finite {s // p s} ∧ Nat.card {s // p s} ≤ (N ^ (2 * g) * (4 * N ^ 2)) ^ (2 * N ^ (2 * g)) := by
  have h : 0 < 4 * N ^ 2 := by positivity
  let f : {s // p s} → PolynomialRingsStruct48 g N → CoreArithmeticStruct10 (Fin g) N × Polynomial.nthRootsFinset (4 * N ^ 2)
    (1 : ℂ) := fun s b =>
    (b.elim s.1.left s.1.right,
      ⟨s.1.phase b, (Polynomial.mem_nthRootsFinset h 1).2 (s.1.combinatorics_graph_eq_lem_258 b)⟩)
  have inj : Function.Injective f := fun s t e => Subtype.ext <| CoreArithmeticNs1942.ext
    (funext fun b => congrArg Prod.fst (congrFun e (.inl b))) (funext fun b =>
      congrArg Prod.fst (congrFun e (.inr b)))
    (funext fun b => congrArg (·.2.1) (congrFun e b))
  refine ⟨.of_injective f inj, (Nat.card_le_card_of_injective f inj).trans ?_⟩
  have e : Nat.card (CoreArithmeticStruct10 (Fin g) N) = N ^ (2 * g) := by simp [two_mul, pow_add]
  rw [Nat.card_fun, Nat.card_prod, Nat.card_sum, e, Nat.card_eq_finsetCard, ← two_mul]
  gcongr
  exact (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots _ _)

private theorem norm_eq_lem_50 (hM : N ≠ 0) (s : CoreArithmeticNs1942 g N) (P : MatrixStruct36 g)
    (r : PolynomialRingsStruct48 g N)
    (t : PolynomialRingsStruct196 g) : ‖s.polynomial_rings_eq_lem_4394 P r t‖ = ‖derivAbsDef_20 N P (r.map s.left s.right) t‖ := by
  rw [CoreArithmeticNs1942.polynomial_rings_eq_lem_4394, Pi.smul_apply, norm_smul,
    norm_eq_one_of_pow_eq_one (s.combinatorics_graph_eq_lem_258 r) (by positivity),
    one_mul]

private theorem norm_eq_of_matrix_lem_18 (hM : N ≠ 0) {Ω : Matrix (Fin g) (Fin g) ℂ}
    (h : ComplexAnalyticNs12 Ω) (b : CoreArithmeticStruct10 (Fin g) N) :
    ‖matrixDef_668 N Ω b‖ = ‖matrixDef_518 Ω (matrixDef_680 b)‖ := by
  rw [core_arithmetic_eq_lem_9660 h.1, norm_mul, norm_eq_one_of_pow_eq_one (abs_ne_zero_lem_282 b) (by
    positivity),
    one_mul]

private theorem norm_eq_lem_244 (hM : N ≠ 0) (s : CoreArithmeticNs1942 g N) {P : MatrixStruct36 g}
    (h : ComplexAnalyticNs12 P.1)
    (a : CoreArithmeticStruct10 (Fin g) N) :
      ‖s.polynomial_rings_eq_lem_4394 P (.inl a) (.inl (.inl false))‖ = ‖matrixDef_518 P.1 (matrixDef_680 (s.left a))‖ :=
  (norm_eq_lem_50 hM s P (.inl a) (.inl (.inl false))).trans (norm_eq_of_matrix_lem_18 hM h (s.left a))

private theorem has_deriv_deriv_prop_of_diff_lem_2 {F : ℂ → ℂ} {η c x : ℂ} {n : ℕ} (hn : n ≠ 0) (hη : η ^ n = 1)
    (h : HasDerivAt (fun t => η * F t) (c * (η * x)) 0) : HasDerivAt F (c * x) 0 := by
  have h0 : η ≠ 0 := fun e => by simp [e, hn] at hη
  simpa only [mul_left_comm c, inv_mul_cancel_left₀ h0] using h.const_mul η⁻¹

theorem combinatorics_graph_exists_lem_464 (hN : 2 * coreArithmeticDef_1530 g ≤ N) (h₂ : Even N) :
    ∃ (S : Type) (_ : Fintype S)
    (X : CombinatoricsGraphNs98 (Sym2 (Fin g) ⊕ Fin g) (CoreArithmeticStruct10 (Fin g) N) (CoreArithmeticStruct10 (Fin g) N)
      (Option (Fin g) → CoreArithmeticStruct10 (Fin g) N) S 8
      (4 * (g + 1))) (r t : ℝ), X.Sized2 (core_arithmetic_eq_lem_14880 g N) ∧ 4 ^ g * r < t ∧
      (∀ χ, PolynomialRingsNs452 χ → X.IsExpNormExistsPred4 χ t) ∧ X.ConvexMeasureConeNs24 r ∧
      ∃ (s : S) (n : ℂ), ∀ P : MatrixStruct36 g, ComplexAnalyticNs12 P.1 → ∃ ξ ∈ X.domain,
        X.base s ξ = matrixDef_668 N P.1 ∧
        X.fibre s ξ = matrixDef_362 N P.1 P.2 ∧ X.form s ξ = fun f =>
          n * detDef_32 N f P ^ 4 := by
  have hL : coreArithmeticDef_1530 g ≤ N := by omega
  have hM : N ≠ 0 := (lt_of_lt_of_le (by unfold coreArithmeticDef_1530; positivity) hL).ne'
  obtain ⟨fin, card⟩ := card_le_lem_518 (g := g) hM CoreArithmeticNs1942.CoreArithmeticNs44
  let := Fintype.ofFinite {s : CoreArithmeticNs1942 g N // s.CoreArithmeticNs44}
  obtain ⟨o, o₁, o₂⟩ := CoreArithmeticNs1942.core_arithmetic_eq_lem_7642 (g := g) (M := N)
  obtain ⟨MatrixLinearNs1918, hR⟩ := combinatorics_graph_prop_lem_648 g
  have hC := norm_le_lem_1174 g hM (mul_ne_zero two_ne_zero MatrixLinearNs1918)
  obtain ⟨n, hn⟩ : ∃ n, n = N ^ (8 * Fintype.card (Option (Fin g))) := ⟨_, rfl⟩
  let W (s : CoreArithmeticNs1942 g N) (P : MatrixStruct36 g) (f : Option (Fin g) →
    CoreArithmeticStruct10 (Fin g) N) : ℂ :=
    (of fun i t : Option (Fin g) => s.polynomial_rings_eq_lem_4394 P (.inr (f i)) (.inl (t.elim (.inl true) .inr))).det
  have c₁ : Fintype.card (Sym2 (Fin g) ⊕ Fin g) ≤ (g + 2) ^ 2 := by
    have := Fintype.card_le_of_surjective _ (Sym2.mk_surjective (α := Fin g))
    rw [Fintype.card_prod, Fintype.card_fin] at this
    rw [Fintype.card_sum, Fintype.card_fin]
    nlinarith
  have c₂ : Fintype.card (CoreArithmeticStruct10 (Fin g) N) = N ^ (2 * g) := by simp [two_mul, pow_add]
  have c₃ : N ^ (2 * g) ≤ N ^ (2 * g * (g + 1)) := Nat.pow_le_pow_right hM.bot_lt (by nlinarith)
  have ex : ∀ (s : CoreArithmeticNs1942 g N) f, CombinatoricsGraphNs868 {ξ | ComplexAnalyticNs12 (coreArithmeticDef_1602 N ξ).1}
    (core_arithmetic_eq_lem_14880 g N) fun ξ =>
      sumDef_510 (coreArithmeticDef_618 g N) ξ ^ (4 * (g + 1)) * (n * W s (coreArithmeticDef_1602 N ξ) f ^ 4) :=
        fun s f => by
    have k := s.card_abs_eq_lem_20 hM (fun i => .inr (f i)) fun t => .inl (t.elim (.inl true) .inr)
    rw [← hn] at k
    simp only [Sum.isRight_inr, Finset.filter_true, Finset.card_univ, Fintype.card_option,
      Fintype.card_fin] at k
    refine k.mono (le_trans ?_ (show 4 * ((g + 2) * (N ^ 2 + N + 2 + 2 * g + (g + 2) ^ 2) +
      (g + 1).factorial) ≤ _ by
      unfold core_arithmetic_eq_lem_14880; omega))
    nlinarith [Nat.mul_le_mul_left (g + 1) c₁]
  have up : ∀ (s : CoreArithmeticNs1942 g N) ξ, MatrixLinearNs1794 N (2 * IsCombinatoricsGraphNeZeroPred8 g) (coreArithmeticDef_1602 N ξ) →
      (∀ r t, ‖s.polynomial_rings_eq_lem_4394 (coreArithmeticDef_1602 N ξ) r t‖ ≤ core_arithmetic_eq_lem_14880 g N) ∧
        ∀ f, ‖n * W s (coreArithmeticDef_1602 N ξ) f ^ 4‖ ≤ core_arithmetic_eq_lem_14880 g N := fun s ξ hξ => by
    have k := fun r t =>
      (norm_eq_lem_50 hM s _ r t).trans_le (hC _ (MatrixLinearNs1794.sumDef_8 (mul_ne_zero two_ne_zero MatrixLinearNs1918) hξ) hξ _ _)
    have le : n * ((g + 1).factorial * (3 ^ ((g + 4) * (2 * IsCombinatoricsGraphNeZeroPred8 g)) * 4 ^ g) ^ (g +
      1)) ^ 4 ≤ core_arithmetic_eq_lem_14880 g N := by
      rw [hn, Fintype.card_option, Fintype.card_fin]
      exact Nat.le_add_left _ _
    generalize 3 ^ ((g + 4) * (2 * IsCombinatoricsGraphNeZeroPred8 g)) * 4 ^ g = C at k le
    refine ⟨fun r t => (k r t).trans (Nat.cast_le.2 (le_trans ?_ le)), fun f =>
      le_trans ?_ (Nat.cast_le.2 le)⟩
    · exact (((Nat.le_self_pow g.succ_ne_zero C).trans (Nat.le_mul_of_pos_left _
        (g + 1).factorial_pos)).trans
        (Nat.le_self_pow four_ne_zero _)).trans (Nat.le_mul_of_pos_left _
          (hn ▸ pow_pos hM.bot_lt _))
    · rw [norm_mul, norm_pow, Complex.norm_natCast]
      push_cast
      gcongr
      exact (det_le (abv := NormedField.toAbsoluteValue ℂ) fun i j => k _ _).trans_eq (by simp)
  have both : ∀ {s t : CoreArithmeticNs1942 g N} {P Q Z}, s.CoreArithmeticNs3616 P Q → t.CoreArithmeticNs3616 P Z → ∃ c d : ℂ,
    c ≠ 0 ∧ d ≠ 0 ∧
      (fun a => s.polynomial_rings_eq_lem_4394 Q (.inl a) (.inl (.inl false))) = c • (fun a =>
        t.polynomial_rings_eq_lem_4394 Z (.inl a) (.inl (.inl false))) ∧
      (fun b => s.polynomial_rings_eq_lem_4394 Q (.inr b) (.inl (.inl true))) = d • (fun b =>
        t.polynomial_rings_eq_lem_4394 Z (.inr b) (.inl (.inl true))) ∧
      (fun f => n * W s Q f ^ 4) = (c ^ 8 * d ^ (4 * (g + 1))) • fun f => n * W t Z f ^ 4 := by
    rintro s t P Q Z ⟨c, d, hc, hd, h₁⟩ ⟨c', d', hc', hd', h₃⟩
    refine ⟨c' / c, d' / d, div_ne_zero hc' hc, div_ne_zero hd' hd, funext fun a => ?_,
      funext fun b => ?_,
      funext fun f => ?_⟩
    · have e : c * _ = c' * _ := (h₁.value_2 (.inl a) false).symm.trans (h₃.value_2 (.inl a) false)
      rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, ← e, mul_div_cancel_left₀ _ hc]
    · have e : d * _ = d' * _ := (h₁.value_2 (.inr b) true).symm.trans (h₃.value_2 (.inr b) true)
      rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, ← e, mul_div_cancel_left₀ _ hd]
    · rw [Pi.smul_apply, smul_eq_mul, mul_left_comm, div_pow, div_pow, div_mul_div_comm,
        div_mul_eq_mul_div,
        ← h₃.abs_le_lem_6 f, h₁.abs_le_lem_6 f,
          mul_div_cancel_left₀ _ (mul_ne_zero (pow_ne_zero _ hc) (pow_ne_zero _ hd))]
  let X : CombinatoricsGraphNs98 (Sym2 (Fin g) ⊕ Fin g) (CoreArithmeticStruct10 (Fin g) N) (CoreArithmeticStruct10 (Fin g) N)
    (Option (Fin g) → CoreArithmeticStruct10 (Fin g) N)
      {s : CoreArithmeticNs1942 g N // s.CoreArithmeticNs44} 8 (4 * (g + 1)) :=
    { domain := {ξ | ComplexAnalyticNs12 (coreArithmeticDef_1602 N ξ).1}
      reduced := {ξ | CoreArithmeticNs3140 N (coreArithmeticDef_1602 N ξ)}
      base := fun s ξ a => s.1.polynomial_rings_eq_lem_4394 (coreArithmeticDef_1602 N ξ) (.inl a) (.inl (.inl false))
      fibre := fun s ξ b => s.1.polynomial_rings_eq_lem_4394 (coreArithmeticDef_1602 N ξ) (.inr b) (.inl (.inl true))
      form := fun s ξ f => n * W s.1 (coreArithmeticDef_1602 N ξ) f ^ 4
      denominator := coreArithmeticDef_618 g N
      size := fun ξ => matrixSumMatrixDef_2 (coreArithmeticDef_1602 N ξ).1
      isOpen := cont_abs_eq_lem_10
      isPreconnected := convex_abs_eq_lem
      val_fld_4358 := fun ξ hξ => (CoreArithmeticNs3140.reduced hξ).absDef_314
      abelian_heights_mem_lem_42 := fun ξ hξ t ht => matrix_linear_eq_lem_12110 hξ ht
      prop_fld_250 := fun s a => ⟨_, by simpa using s.1.abs_eq_lem_94 hM (.inl a) false⟩
      prop_fld_386 := fun s b => ⟨_, by simpa using s.1.abs_eq_lem_94 hM (.inr b) true⟩
      card_abs_exists_lem_10 := fun s f => ⟨_, ex s.1 f⟩
      conjugate := fun s s' ξ hξ => by
        obtain ⟨P, h₁, h₃⟩ := s.2.2 _ hξ
        obtain ⟨Q, k₁, k₃⟩ := s'.2.1 P h₁
        obtain ⟨val_fld_48, rfl⟩ := matrix_linear_exists_lem_762 hM k₁.1
        exact ⟨val_fld_48, k₁, both h₃ k₃⟩
      reduce := fun s ξ hξ => by
        obtain ⟨P, h₁, h₃⟩ := s.2.2 _ hξ
        obtain ⟨t, Q, k₁, k₂, k₃⟩ := core_arithmetic_exists_lem_1136 hM h₂ h₁
        obtain ⟨val_fld_48, rfl⟩ := matrix_linear_exists_lem_762 hM k₂.reduced.symm
        exact ⟨⟨t, k₁⟩, val_fld_48, k₂, both h₃ k₃⟩
      upper := ⟨N ^ 2 * (4 * g + 8) * IsCombinatoricsGraphNeZeroPred8 g, core_arithmetic_eq_lem_14880 g N,
        {ξ | MatrixLinearNs1794 N (2 * IsCombinatoricsGraphNeZeroPred8 g) (coreArithmeticDef_1602 N ξ)}, fun ξ hξ =>
          (hR N hM _ hξ).convex_measure_eventually_lem_2 MatrixLinearNs1918,
        fun ξ hξ => MatrixLinearNs1794.sumDef_8 (mul_ne_zero two_ne_zero MatrixLinearNs1918) hξ, fun ξ hξ B hB t ht =>
          (hR N hM _ hξ).shift MatrixLinearNs1918 hB ht,
        fun s ξ hξ => ⟨fun _ => (up s.1 ξ hξ).1 _ _, fun _ => (up s.1 ξ hξ).1 _ _, (up s.1 ξ hξ).2⟩⟩
      lower := fun s ξ hξ => by
        obtain ⟨a, ha⟩ := (CoreArithmeticNs3140.reduced hξ).norm_exists_lem_194 hL
        obtain ⟨b, hb⟩ := CoreArithmeticNs3140.norm_exists_lem_194 hξ hL
        obtain ⟨a, rfl⟩ := s.1.surj_fld a
        obtain ⟨b, rfl⟩ := s.1.surj_fld_2 b
        exact ⟨⟨a, ha.trans_eq (norm_eq_lem_244 hM _ (CoreArithmeticNs3140.reduced hξ).absDef_314 a).symm⟩, b,
          hb.trans_eq (norm_eq_lem_50 hM s.1 (coreArithmeticDef_1602 N ξ) (.inr b) (.inl (.inl true))).symm⟩
      compact := fun t => by
        obtain ⟨K, k₁, k₂, k₃⟩ := compact_le_lem (g := g) hM t
        exact ⟨_, compact_abs_mem_lem hM k₁, fun ξ hξ => k₂ _ hξ, fun ξ hξ h =>
          k₃ _ hξ h⟩
      prop_fld_526 := fun s ξ hξ c d v hc hd => by
        have h4 : 4 * N ^ 2 ≠ 0 := by positivity
        simp only [matrix_linear_eq_lem_13794] at hc hd
        refine matrix_linear_eq_zero_lem_52 hM
          ((CoreArithmeticNs3140.reduced hξ).core_arithmetic_eq_zero_of_has_deriv_lem hL
          (matrix_linear_eq_lem_6302 v) (c := c) (d := d) (fun b => ?_) fun b => ?_)
        · obtain ⟨a, rfl⟩ := s.1.surj_fld b
          exact has_deriv_deriv_prop_of_diff_lem_2 h4 (s.1.combinatorics_graph_eq_lem_258 (.inl a)) (hc a)
        · obtain ⟨a, rfl⟩ := s.1.surj_fld_2 b
          exact has_deriv_deriv_prop_of_diff_lem_2 h4 (s.1.combinatorics_graph_eq_lem_258 (.inr a)) (hd a) }
  obtain ⟨r, c, hc, hr, low⟩ := exp_norm_exists_lem_12 hN
  have two : (g + 2) ^ 2 + 2 * g ≤ core_arithmetic_eq_lem_14880 g N := le_trans (by nlinarith [Nat.zero_le (N ^ 2 + N)])
    (show 4 * ((g + 2) * (N ^ 2 + N + 2 + 2 * g + (g + 2) ^ 2)) ≤ _ by unfold core_arithmetic_eq_lem_14880; omega)
  have sized : X.Sized2 (core_arithmetic_eq_lem_14880 g N) :=
    { card := ⟨by omega, by unfold core_arithmetic_eq_lem_14880; omega, by unfold core_arithmetic_eq_lem_14880; omega, by
        rw [Fintype.card_fun, c₂, Fintype.card_option, Fintype.card_fin, ← pow_mul,
          core_arithmetic_eq_lem_14880]; omega, by
        rw [← Nat.card_eq_fintype_card, core_arithmetic_eq_lem_14880]; omega⟩
      degree := le_trans (b := g * N ^ 2) (by simp [X, coreArithmeticDef_618, Finsupp.degree_eq_sum])
        (by unfold core_arithmetic_eq_lem_14880; omega)
      base := fun s a => by
        simpa using (s.1.abs_eq_lem_94 hM (.inl a) false).mono (B := core_arithmetic_eq_lem_14880 g N) (by omega)
      fibre := fun s b => by
        simpa using (s.1.abs_eq_lem_94 hM (.inr b) true).mono (B := core_arithmetic_eq_lem_14880 g N) (by omega)
      form := fun s f => ex s.1 f
      upper := fun ξ hξ B hB t ht => by
        have k := (hR N hM _ hξ).shift MatrixLinearNs1918 (le_trans (by unfold core_arithmetic_eq_lem_14880; omega) hB) ht
        exact ⟨MatrixLinearNs1794.sumDef_8 (mul_ne_zero two_ne_zero MatrixLinearNs1918) k, fun s =>
          ⟨fun _ => (up s.1 _ k).1 _ _, fun _ => (up s.1 _ k).1 _ _, (up s.1 _ k).2⟩⟩ }
  refine ⟨_, _, X, r, _, sized, hr, fun χ hχ => ⟨12 ^ (2 * (g + 1).factorial * g), fun s ξ hξ =>
    ?_⟩,
    ⟨c, hc, fun s ξ hξ => ?_⟩, ⟨o, o₁⟩, n, fun P hP => ?_⟩
  · obtain ⟨a, ha⟩ := s.1.IsAbsExistsPred210 χ hχ (core_arithmetic_eq_lem_118 4 (1, 0)) ⟨_, sub_zero _⟩
    exact ⟨a, (norm_eq_lem_244 hM _ (CoreArithmeticNs3140.reduced hξ).absDef_314 _).trans_le
      ((CoreArithmeticNs3140.reduced hξ).exp_norm_le_lem_14 ha)⟩
  · obtain ⟨f, hf⟩ := low _ (CoreArithmeticNs3140.reduced hξ)
    obtain ⟨f, rfl⟩ := s.1.surj_fld_2.comp_left f
    refine ⟨f, hf.trans ?_⟩
    have e : W s.1 (coreArithmeticDef_1602 N ξ) f =
        (∏ i, s.1.phase (.inr (f i))) * detDef_32 N (s.1.right ∘ f) (coreArithmeticDef_1602 N ξ) :=
          det_mul_column _ _
    change _ ≤ ‖n * W s.1 (coreArithmeticDef_1602 N ξ) f ^ 4‖
    rw [e, norm_mul, norm_pow, norm_mul, norm_prod, Complex.norm_natCast,
      Finset.prod_eq_one fun i _ => norm_eq_one_of_pow_eq_one (s.1.combinatorics_graph_eq_lem_258 _) (by
        positivity), one_mul]
    exact le_mul_of_one_le_left (by
      positivity) (Nat.one_le_cast.2 (hn ▸ Nat.pos_of_ne_zero (pow_ne_zero _ hM)))
  · obtain ⟨ξ, rfl⟩ := matrix_linear_exists_lem_762 hM hP.1
    refine ⟨ξ, hP, ?_, ?_, ?_⟩ <;> simp only [X, W, o₂] <;> rfl

end CoreArithmeticNs2522

end
