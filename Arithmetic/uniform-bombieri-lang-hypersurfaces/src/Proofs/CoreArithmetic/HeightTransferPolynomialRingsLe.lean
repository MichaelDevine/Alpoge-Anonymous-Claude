import Proofs.CoreArithmetic.ConeWittSubspaceSystem

noncomputable section

open Set

namespace Arithmetic2.HeightTransfer

open MilnorWood MilnorWood.Cone MilnorWood.MatrixLinearNs110
open Hyperbolic (matrixNormSumDef Dominates)

theorem polynomial_rings_le_lem_1180 {ι : Type} [Fintype ι] (v : ι → ℂ) : 0 ≤ matrixNormSumDef v := Finset.sum_nonneg fun _ _ => by positivity

theorem norm_sum_le_lem_72 {ι : Type} [Fintype ι] (v : ι → ℂ) (i : ι) : ‖v i‖ ^ 2 ≤ matrixNormSumDef v :=
  Finset.single_le_sum (f := fun i => ‖v i‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ i)

theorem norm_sum_le_lem_18 {ι : Type} [Fintype ι] (v : ι → ℂ) {b : ℝ} (h : ∀ i, ‖v i‖ ^ 2 ≤ b) : matrixNormSumDef v ≤ Fintype.card ι * b :=
  (Finset.sum_le_card_nsmul _ _ b fun i _ => h i).trans_eq (by simp)

theorem matrix_linear_exists_of_compact_lem {ι : Type} [Fintype ι] [Nonempty ι] (v : ι → ℂ) : ∃ i, matrixNormSumDef v ≤ Fintype.card ι * ‖v i‖ ^ 2 :=
  (Finite.exists_max fun i => ‖v i‖ ^ 2).imp fun _ h => norm_sum_le_lem_18 v h

variable {k K : Type} [Field k] [Field K] [Algebra k K] [Algebra k ℂ] {R : Subalgebra k K} {n : ℕ}

theorem artin_galois_mem_lem_24 (φ : PolynomialRingsNs1702 R) {a b : K} (ha : a ∈ R) (hb : b ∈ R) : φ.val (a * b) = φ.val a * φ.val b := by
  simp only [PolynomialRingsNs1702.val, R.mul_mem ha hb, ha, hb, ↓reduceDIte]
  exact map_mul (show R →ₐ[k] ℂ from φ) ⟨a, ha⟩ ⟨b, hb⟩

theorem artin_galois_eq_zero_lem_8 (φ : PolynomialRingsNs1702 R) {a : K} (ha : a ∈ R) (e : ℕ) : φ.val (a ^ e) = φ.val a ^ e := by
  simp only [PolynomialRingsNs1702.val, R.pow_mem ha e, ha, ↓reduceDIte]
  exact map_pow (show R →ₐ[k] ℂ from φ) ⟨a, ha⟩ e

theorem tensor_liouville_eq_zero_lem_2 (φ : PolynomialRingsNs1702 R) : φ.val (1 : K) = 1 := by
  simp only [PolynomialRingsNs1702.val, R.one_mem, ↓reduceDIte]
  exact map_one (show R →ₐ[k] ℂ from φ)

theorem polynomial_rings_ne_zero_lem_4 (φ : PolynomialRingsNs1702 R) {s : K} (hs : s ∈ R) (hs' : s⁻¹ ∈ R) (h₀ : s ≠ 0) : φ.val s ≠ 0 :=
  left_ne_zero_of_mul (by rw [← artin_galois_mem_lem_24 φ hs hs', mul_inv_cancel₀ h₀, tensor_liouville_eq_zero_lem_2]; exact one_ne_zero)

theorem tensor_liouville_lt_lem_26 {ι : Type} [Fintype ι] (φ : PolynomialRingsNs1702 R) {w : ι → K} (i : ι) (hs : w i ∈ R) (hs' : (w i)⁻¹ ∈ R)
    (h₀ : w i ≠ 0) : 0 < matrixNormSumDef (φ.suppCoeffDef w) :=
  (pow_pos (norm_pos_iff.2 (polynomial_rings_ne_zero_lem_4 φ hs hs' h₀)) 2).trans_le (norm_sum_le_lem_72 (φ.suppCoeffDef w) i)

theorem convex_measure_exists_of_cont_lem_6 (A : WittSubspaceSystemNs k K n) (P : ConvexMeasureNs12 K) (a : Fin A.N → Fin n → ℕ) {U : MatrixLinearNs626 (PolynomialRingsNs1702 R) n}
    (c M s r : ℕ) (real : PolynomialRingsStruct86 U A.polynomialRingsDef_44 A.D) (hA : ∀ i, A.w i ∈ R) (hw : ∀ i l, P.w i l ∈ R ∧ (P.w i l)⁻¹ ∈ R)
    (hω : ∀ b, A.σ b ^ c * coreArithmeticDef_1754 A a b ∈ R) (b₀ : Fin A.N) (inv : (A.σ b₀ ^ c * coreArithmeticDef_1754 A a b₀)⁻¹ ∈ R)
    (h_step_hyp_41136 : A.σ b₀ ^ c * coreArithmeticDef_1754 A a b₀ ≠ 0) {l₀ : Fin P.len} (w₀ : P.w 0 l₀ ≠ 0) (one : P.w 1 l₀ = 1) {q : K}
    (hq : q ∈ R) (hq' : q⁻¹ ∈ R) (q₀ : q ≠ 0)
    (dom : ∀ z : Fin P.len × Fin (n + 1), Dominates k (fun y : Fin A.N × Fin P.len =>
      (A.σ y.1 ^ c * coreArithmeticDef_1754 A a y.1) ^ M * P.w 4 y.2 ^ r) (P.w 0 z.1 ^ s * q * A.w (A.o z.2) ^ (c * M))) :
    ∃ h ∈ U.core_arithmetic_eq_lem_244 (target A P a U c M s 0 r), h ≠ 0 := by
  classical
  choose B hB using fun z : Fin P.len × Fin (n + 1) => real.polynomial_rings_prop_of_finrank_lem _ _ _
    (fun y => by exact R.mul_mem (R.pow_mem (hω y.1) M) (R.pow_mem (hw 4 y.2).1 r))
    (by exact R.mul_mem (R.mul_mem (R.pow_mem (hw 0 z.1).1 s) hq) (R.pow_mem (hA _) _)) (dom z)
  refine ⟨U.Ω.indicator (PolynomialRingsNs1702.val q), ⟨fun O σ hσ => ((real.matrix_linear_prop_of_norm_lem_16 q hq).1 O σ hσ).congr fun ζ hζ => by
    simp [Function.comp, indicator_of_mem (hσ.2.2 ζ hζ).1], fun x hx => indicator_of_notMem hx _,
    (P.len : ℝ) ^ s * (n + 1) ^ (c * M) * ((∑ z, |B z|) * (A.N * P.len)), fun φ hφ => ?_⟩, fun h => ?_⟩
  swap
  · obtain ⟨x, hx⟩ := real.core_arithmetic_prop_lem_162.2.nonempty
    exact polynomial_rings_ne_zero_lem_4 x hq hq' q₀ ((indicator_of_mem hx _).symm.trans (congrFun h x))
  have : Nonempty (Fin P.len) := ⟨l₀⟩
  have N₀ := tensor_liouville_lt_lem_26 φ l₀ (hw 0 l₀).1 (hw 0 l₀).2 w₀
  have N₁ : 1 ≤ matrixNormSumDef (φ.suppCoeffDef (P.w 1)) := by simpa [PolynomialRingsNs1702.suppCoeffDef, one, tensor_liouville_eq_zero_lem_2] using norm_sum_le_lem_72 (φ.suppCoeffDef (P.w 1)) l₀
  have h_eq_hyp_8430 := tensor_liouville_lt_lem_26 φ (w := fun b => A.σ b ^ c * coreArithmeticDef_1754 A a b) b₀ (hω b₀) inv h_step_hyp_41136
  have N₄ := polynomial_rings_le_lem_1180 (φ.suppCoeffDef (P.w 4))
  have h_eq_hyp_7210 := polynomial_rings_le_lem_1180 (φ.suppCoeffDef A.polynomialRingsDef_44)
  have sum : matrixNormSumDef (φ.suppCoeffDef (A.w ∘ A.o)) = 1 + matrixNormSumDef (φ.suppCoeffDef A.polynomialRingsDef_44) := by
    simp only [matrixNormSumDef, PolynomialRingsNs1702.suppCoeffDef, Fin.sum_univ_succ, Function.comp, A.one, tensor_liouville_eq_zero_lem_2, norm_one, one_pow]
    rfl
  obtain ⟨l, hl⟩ := matrix_linear_exists_of_compact_lem (φ.suppCoeffDef (P.w 0))
  obtain ⟨i, hi⟩ := matrix_linear_exists_of_compact_lem (φ.suppCoeffDef (A.w ∘ A.o))
  rw [sum] at hi
  have lin_indep_exists_lem := norm_sum_le_lem_18 (φ.suppCoeffDef fun y : Fin A.N × Fin P.len => (A.σ y.1 ^ c * coreArithmeticDef_1754 A a y.1) ^ M * P.w 4 y.2 ^ r)
    (b := matrixNormSumDef (φ.suppCoeffDef fun b => A.σ b ^ c * coreArithmeticDef_1754 A a b) ^ M * (1 + matrixNormSumDef (φ.suppCoeffDef (P.w 4))) ^ r) fun y => by
      rw [PolynomialRingsNs1702.suppCoeffDef, artin_galois_mem_lem_24 φ (R.pow_mem (hω _) _) (R.pow_mem (hw 4 _).1 _), artin_galois_eq_zero_lem_8 φ (hω _), artin_galois_eq_zero_lem_8 φ (hw 4 _).1,
        norm_mul, norm_pow, norm_pow, mul_pow, pow_right_comm _ M, pow_right_comm _ r]
      exact mul_le_mul (pow_le_pow_left₀ (by positivity) (norm_sum_le_lem_72 (φ.suppCoeffDef fun b => A.σ b ^ c * coreArithmeticDef_1754 A a b) y.1) M)
        (pow_le_pow_left₀ (by positivity) ((norm_sum_le_lem_72 (φ.suppCoeffDef (P.w 4)) y.2).trans (by linarith)) r) (by positivity)
        (by positivity)
  have key := (hB (l, i) φ).trans (mul_le_mul ((le_abs_self _).trans (Finset.single_le_sum (f := fun z => |B z|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ _))) lin_indep_exists_lem (polynomial_rings_le_lem_1180 _) (by positivity))
  rw [artin_galois_mem_lem_24 φ (R.mul_mem (R.pow_mem (hw 0 _).1 _) hq) (R.pow_mem (hA _) _), artin_galois_mem_lem_24 φ (R.pow_mem (hw 0 _).1 _) hq,
    artin_galois_eq_zero_lem_8 φ (hw 0 _).1, artin_galois_eq_zero_lem_8 φ (hA _), norm_mul, norm_mul, norm_pow, norm_pow, mul_pow, mul_pow,
    pow_right_comm _ s, pow_right_comm _ (c * M)] at key
  have value : Real.exp (target A P a U c M s 0 r φ) = matrixNormSumDef (φ.suppCoeffDef fun b => A.σ b ^ c * coreArithmeticDef_1754 A a b) ^ M *
      (1 + matrixNormSumDef (φ.suppCoeffDef (P.w 4))) ^ r * matrixNormSumDef (φ.suppCoeffDef (P.w 1)) ^ s /
        (matrixNormSumDef (φ.suppCoeffDef (P.w 0)) ^ s * (1 + matrixNormSumDef (φ.suppCoeffDef A.polynomialRingsDef_44)) ^ (c * M)) := by
    refine (congrArg Real.exp ?_).trans (Real.exp_log (by positivity))
    rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
    simp only [Real.log_pow, target, logDef, ConvexMeasureNs12.ncard_supp_eq_zero_of_lin_indep_lem, ConvexMeasureNs12.matrix_linear_mem_of_mvpoly_poly_lem_134, MatrixLinearNs626.α, real.proj, Pi.add_apply, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul]
    push_cast
    ring
  rw [indicator_of_mem hφ, value, mul_div_assoc', le_div_iff₀ (by positivity)]
  simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at key hl hi
  calc _ ≤ ‖φ.val q‖ ^ 2 * ((P.len * ‖φ.val (P.w 0 l)‖ ^ 2) ^ s * ((n + 1) * ‖φ.val (A.w (A.o i))‖ ^ 2) ^ (c * M)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul (pow_le_pow_left₀ N₀.le hl s) (pow_le_pow_left₀ (by positivity) hi _)
          (by positivity) (by positivity)) (by positivity)
    _ = (P.len : ℝ) ^ s * (n + 1) ^ (c * M) * ((‖φ.val (P.w 0 l)‖ ^ 2) ^ s * ‖φ.val q‖ ^ 2 *
          (‖φ.val (A.w (A.o i))‖ ^ 2) ^ (c * M)) * 1 := by rw [mul_pow, mul_pow]; ring
    _ ≤ _ := (mul_le_mul (mul_le_mul_of_nonneg_left key (by positivity)) (one_le_pow₀ (n := s) N₁) zero_le_one
          (by positivity)).trans_eq (by ring)

end Arithmetic2.HeightTransfer
