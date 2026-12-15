import Proofs.ComplexAnalytic.CombinatoricsGraphNs334ComplexAnalytic46
import Proofs.CoreArithmetic.CoreArithmeticNs2522DegLePred2

namespace CoreArithmeticNs2522

open CoreArithmeticNs1168.K Matrix Complex Arithmetic2.AbelianHeights CombinatoricsGraphNs334

open private IsDegLePred2 deg_le_lem_72 core_arithmetic_eq_lem_7554 from Proofs.CoreArithmetic.CoreArithmeticNs2522DegLePred2

variable {g M : ℕ} {O : Subring ℂ}

private theorem sum_mem_lem_500 {σ Λ : Type} [Fintype σ] {H : Set (σ → ℂ)} {c : Λ → ℂ} {n : Λ → σ →₀ ℕ}
    (hc : ∀ l, c l ∈ O) (hn : ∀ d, ∃ s : Finset Λ, ∀ l, n l = d → l ∈ s)
    (hs : ∀ ξ ∈ H, Summable fun l => c l * sumDef_510 (n l) ξ) :
    (fun ξ => ∑' l, c l * sumDef_510 (n l) ξ) ∈ complexAnalyticDef_110 O H := by
  choose s hmem using hn
  have hi : ∀ d, Function.Injective fun x : {l // n l = d} => (⟨x.1, hmem d x.1 x.2⟩ : s d) :=
    fun d x y h => Subtype.ext (congrArg (fun z : s d => z.1) h)
  have : ∀ d, Fintype {l // n l = d} := fun d => @Fintype.ofFinite _ (Finite.of_injective _ (hi d))
  refine ⟨fun d => ∑ x : {l // n l = d}, c x, fun d => sum_mem fun x _ => hc x.1, fun ξ hξ => ?_⟩
  refine ((Equiv.sigmaFiberEquiv n).hasSum_iff.2 (hs ξ hξ).hasSum).sigma fun d => ?_
  convert hasSum_fintype _ using 1
  change (∑ x : {l // n l = d}, c x) * _ = _
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun x _ => by simp [x.2]

private theorem combinatorics_graph_eq_lem_258 (b : MatrixLinearNs1568 (Fin g) M) (l : Fin g → ℤ) :
    ex ((fun i => 2 * (l i : ℂ) + (IsConvexMeasureExistsPred2 b).1 i) ⬝ᵥ artinGaloisDef_132 (IsConvexMeasureExistsPred2 b).2) ^ (4 * M ^ 2) = 1 := by
  rw [ex, dotProduct, Finset.mul_sum, Complex.exp_sum, ← Finset.prod_pow]
  refine Finset.prod_eq_one fun i _ => ?_
  have hM : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (b.1 i).pos.ne'
  rw [← Complex.exp_nat_mul, ← Complex.exp_int_mul_two_pi_mul_I (2 * ((2 * l i * M + (b.1 i : ℕ)) * (b.2 i : ℕ)))]
  congr 1
  simp only [IsConvexMeasureExistsPred2, artinGaloisDef_132]
  push_cast
  field_simp
  ring

variable (hO : ∀ z : ℂ, z ^ (4 * M ^ 2) = 1 → z ∈ O)

include hO

private theorem abs_mem_lem_216 (e : Bool) (b : MatrixLinearNs1568 (Fin g) M) (t : PolynomialRingsStruct196 g) {c : ℂ}
    (hw : ∀ x : Fin g → ℂ, (∀ i, M * x i ∈ O) → c * matrixAbsDef_4 e x t ∈ O) :
    (fun ξ => (if e then sumDef_510 (coreArithmeticDef_618 g M) ξ else 1) *
        (c * matrixDef_430 e (coreArithmeticDef_1602 M ξ).1 (if e then (coreArithmeticDef_1602 M ξ).2 else 0) (IsConvexMeasureExistsPred2 b) t)) ∈
      complexAnalyticDef_110 O {ξ | MatrixLinearNs1282 (coreArithmeticDef_1602 M ξ).1} := by
  let v : (Fin g → ℤ) → Fin g → ℤ := fun l i => M * l i + (b.1 i : ℕ)
  have core_arithmetic_eq_lem_15176 : ∀ l i, (M : ℂ) * IsIdealCardAbsExistsPred (IsConvexMeasureExistsPred2 b) l i = v l i := fun l i => by
    have : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (b.1 i).pos.ne'
    simp only [IsIdealCardAbsExistsPred, IsConvexMeasureExistsPred2, v]
    push_cast
    field_simp
  have h_abs_hyp_36 : ∀ ξ l, c * matrixAbsDef_4 e (IsIdealCardAbsExistsPred (IsConvexMeasureExistsPred2 b) l) t *
      ex ((fun i => 2 * (l i : ℂ) + (IsConvexMeasureExistsPred2 b).1 i) ⬝ᵥ artinGaloisDef_132 (IsConvexMeasureExistsPred2 b).2) *
        sumDef_510 (IsDegLePred2 (if e then M else 0) (v l)) ξ =
      (if e then sumDef_510 (coreArithmeticDef_618 g M) ξ else 1) * (c * (matrixAbsDef_4 e (IsIdealCardAbsExistsPred (IsConvexMeasureExistsPred2 b) l) t *
        (ex (2 * (IsIdealCardAbsExistsPred (IsConvexMeasureExistsPred2 b) l ⬝ᵥ if e then (coreArithmeticDef_1602 M ξ).2 else 0)) *
          term (coreArithmeticDef_1602 M ξ).1 (IsConvexMeasureExistsPred2 b) l))) := fun ξ l => by
    rw [mul_assoc, ← core_arithmetic_eq_lem_7554 e b (core_arithmetic_eq_lem_15176 l)]
    ring
  simp only [matrixDef_430, ← tsum_mul_left, ← h_abs_hyp_36]
  refine sum_mem_lem_500 (fun l => ?_) (fun d => ?_) fun ξ hξ => ?_
  · exact mul_mem (hw _ fun i => core_arithmetic_eq_lem_15176 l i ▸ intCast_mem O _) (hO _ (combinatorics_graph_eq_lem_258 b l))
  · obtain ⟨s, -, hl⟩ := card_le_lem_1106 b d.degree
    exact ⟨s, fun l e => hl l fun i => e ▸ deg_le_lem_72 _ (v l) i⟩
  · simp only [h_abs_hyp_36]
    exact ((norm_eq_lem_302 hξ.2 e _ (IsConvexMeasureExistsPred2 b) t).of_norm.mul_left _).mul_left _

private theorem CoreArithmeticNs1942.abs_mem_lem_78 (s : CoreArithmeticNs1942 g M) (r : PolynomialRingsStruct48 g M) (t : PolynomialRingsStruct196 g) {c : ℂ}
    (hw : ∀ x : Fin g → ℂ, (∀ i, M * x i ∈ O) → c * matrixAbsDef_4 r.isRight x t ∈ O) :
    (fun ξ => (if r.isRight then sumDef_510 (coreArithmeticDef_618 g M) ξ else 1) * (c * s.polynomial_rings_eq_lem_4394 (coreArithmeticDef_1602 M ξ) r t)) ∈
      complexAnalyticDef_110 O {ξ | MatrixLinearNs1282 (coreArithmeticDef_1602 M ξ).1} := by
  have h (b : MatrixLinearNs1568 (Fin g) M) : s.phase r * coreArithmeticDef_2526 b ∈ O := mul_mem (hO _ (s.combinatorics_graph_eq_lem_258 r))
    (hO _ (by rw [show 4 * M ^ 2 = 2 * M ^ 2 * 2 by ring, pow_mul, abs_ne_zero_lem_282, one_pow]))
  cases r with
  | inl b =>
    refine complex_analytic_mem_lem_86 (mul_mem (coeff_sum_exists_lem_10 (h (s.left b)))
      (abs_mem_lem_216 hO false (s.left b) t hw)) fun ξ hξ => ?_
    simp only [polynomial_rings_eq_lem_4394, Sum.map_inl, matrix_linear_eq_lem_1226 hξ, Pi.smul_apply, smul_eq_mul, Sum.isRight_inl, Bool.false_eq_true,
      ite_false, Pi.mul_apply]
    ring
  | inr b =>
    refine complex_analytic_mem_lem_86 (mul_mem (coeff_sum_exists_lem_10 (h (s.right b)))
      (abs_mem_lem_216 hO true (s.right b) t hw)) fun ξ hξ => ?_
    simp only [polynomial_rings_eq_lem_4394, Sum.map_inr, matrix_linear_eq_lem_2634 hξ, Pi.smul_apply, smul_eq_mul, Sum.isRight_inr, ite_true,
      Pi.mul_apply]
    ring

theorem CoreArithmeticNs1942.core_arithmetic_mem_lem_138 (s : CoreArithmeticNs1942 g M) (r : PolynomialRingsStruct48 g M) (e : Bool) :
    (fun ξ => (if r.isRight then sumDef_510 (coreArithmeticDef_618 g M) ξ else 1) *
      s.polynomial_rings_eq_lem_4394 (coreArithmeticDef_1602 M ξ) r (.inl (.inl e))) ∈ complexAnalyticDef_110 O {ξ | MatrixLinearNs1282 (coreArithmeticDef_1602 M ξ).1} := by
  have key := s.abs_mem_lem_78 hO r (.inl (.inl e)) (c := 1) fun _ _ => by
    simp only [matrixAbsDef_4, one_mul]
    split_ifs
    exacts [one_mem _, zero_mem _]
  simpa only [one_mul] using key

private theorem CoreArithmeticNs1942.abs_eq_lem_1374 (s : CoreArithmeticNs1942 g M) (r : PolynomialRingsStruct48 g M) (t : PolynomialRingsStruct196 g) :
    (fun ξ => (if r.isRight then sumDef_510 (coreArithmeticDef_618 g M) ξ else 1) *
      (M ^ 2 * s.polynomial_rings_eq_lem_4394 (coreArithmeticDef_1602 M ξ) r t)) ∈ complexAnalyticDef_110 O {ξ | MatrixLinearNs1282 (coreArithmeticDef_1602 M ξ).1} := by
  refine s.abs_mem_lem_78 hO r t fun x h => ?_
  rcases t with (e | j) | q <;> simp only [matrixAbsDef_4]
  · refine mul_mem (pow_mem (natCast_mem O M) 2) ?_
    split_ifs
    exacts [one_mem _, zero_mem _]
  · split_ifs
    · rw [sq, mul_assoc]
      exact mul_mem (natCast_mem O M) (h j)
    · exact mul_mem (pow_mem (natCast_mem O M) 2) (zero_mem _)
  · rw [sq, mul_mul_mul_comm]
    exact mul_mem (h _) (h _)

theorem CoreArithmeticNs1942.det_card_mem_of_submodule_matrix_lem (s : CoreArithmeticNs1942 g M) {ι : Type} [Fintype ι] [DecidableEq ι]
    (f : ι → PolynomialRingsStruct48 g M) (u : ι → PolynomialRingsStruct196 g) :
    (fun ξ => sumDef_510 (coreArithmeticDef_618 g M) ξ ^ (4 * (Finset.univ.filter fun i => (f i).isRight).card) *
      ((M ^ (8 * Fintype.card ι) : ℕ) * (of fun i j => s.polynomial_rings_eq_lem_4394 (coreArithmeticDef_1602 M ξ) (f i) (u j)).det ^ 4)) ∈
        complexAnalyticDef_110 O {ξ | MatrixLinearNs1282 (coreArithmeticDef_1602 M ξ).1} := by
  have diff_det_eq_of_matrix_lem_6 : (fun ξ => (of fun i j => (if (f i).isRight then sumDef_510 (coreArithmeticDef_618 g M) ξ else 1) *
      (M ^ 2 * s.polynomial_rings_eq_lem_4394 (coreArithmeticDef_1602 M ξ) (f i) (u j))).det) ∈ complexAnalyticDef_110 O {ξ | MatrixLinearNs1282 (coreArithmeticDef_1602 M ξ).1} :=
    complex_analytic_mem_lem_86 (sum_mem (t := Finset.univ) fun (p : Equiv.Perm ι) _ => mul_mem
      (coeff_sum_exists_lem_10 (intCast_mem O (Equiv.Perm.sign p)))
      (prod_mem (t := Finset.univ) fun i _ => s.abs_eq_lem_1374 hO (f (p i)) (u i))) fun ξ _ => by
        simp only [det_apply', Finset.sum_apply, Pi.mul_apply, Finset.prod_apply, of_apply]
  refine complex_analytic_mem_lem_86 (pow_mem diff_det_eq_of_matrix_lem_6 4) fun ξ _ => ?_
  have e : (of fun i j => (M : ℂ) ^ 2 * s.polynomial_rings_eq_lem_4394 (coreArithmeticDef_1602 M ξ) (f i) (u j)) =
      (M : ℂ) ^ 2 • of fun i j => s.polynomial_rings_eq_lem_4394 (coreArithmeticDef_1602 M ξ) (f i) (u j) := rfl
  refine (congrArg (· ^ 4) (det_mul_column _ (of fun i j => (M : ℂ) ^ 2 * s.polynomial_rings_eq_lem_4394 (coreArithmeticDef_1602 M ξ) (f i) (u j)))).trans ?_
  rw [e, det_smul, Finset.prod_ite, Finset.prod_const_one, Finset.prod_const]
  push_cast
  ring

end CoreArithmeticNs2522
