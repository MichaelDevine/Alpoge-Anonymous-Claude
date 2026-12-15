import Proofs.CoreArithmetic.ConeWittSubspaceSystem
import Proofs.ArtinGalois.ConeSymm

noncomputable section

open Set Arithmetic2.V.SchemeSetting

namespace Arithmetic2.MilnorWood.Cone
open MatrixLinearNs110
open Hyperbolic (matrixNormSumDef Dominates)

variable {k K : Type} [Field k] [Field K] [Algebra k K]

private theorem artin_galois_nonempty_lem_14 {d : ℕ} (y : Fin d → K)
    [FiniteDimensional (IntermediateField.adjoin k (range y)) K] : Nonempty (ArtinGaloisNs80 k K) := by
  classical
  set L := IntermediateField.adjoin k (range y)
  let B := Module.finBasis L K
  let g : Fin (d + Module.finrank L K) → K := Sum.elim y (fun i => (B i : K)) ∘ finSumFinEquiv.symm
  let x : Fin (d + Module.finrank L K + 1) → K := Fin.cons 1 fun i => if g i = 0 then 1 else g i
  refine ⟨⟨_, x, rfl, fun b => ?_, ?_⟩⟩
  · refine Fin.cases one_ne_zero (fun i => ?_) b
    simp only [x, Fin.cons_succ]
    split_ifs with h
    exacts [one_ne_zero, h]
  set F := IntermediateField.adjoin k (range x)
  have hg : ∀ i, g i ∈ F := by
    intro i
    by_cases h : g i = 0
    · rw [h]; exact zero_mem _
    · exact IntermediateField.subset_adjoin _ _ ⟨i.succ, by simp [x, h]⟩
  have hy : ∀ a, y a ∈ F := fun a => by simpa [g] using hg (finSumFinEquiv (Sum.inl a))
  have hB : ∀ i, (B i : K) ∈ F := fun i => by simpa [g] using hg (finSumFinEquiv (Sum.inr i))
  have hL : L ≤ F := IntermediateField.adjoin_le_iff.2 (by rintro _ ⟨a, rfl⟩; exact hy a)
  refine eq_top_iff.2 fun z _ => ?_
  rw [← B.sum_repr z]
  exact sum_mem fun i _ => by rw [Algebra.smul_def]; exact mul_mem (hL (B.repr z i).2) (hB i)

private theorem artin_galois_eq_lem_10374 {d : ℕ} (w : Fin d → K) :
    IntermediateField.adjoin k (range (Fin.cons 0 (Fin.cons 1 w) : Fin (d + 2) → K)) =
      IntermediateField.adjoin k (range w) := by
  refine le_antisymm (IntermediateField.adjoin_le_iff.2 ?_) (IntermediateField.adjoin_le_iff.2 ?_)
  · rintro _ ⟨a, rfl⟩
    refine Fin.cases ?_ (fun a => Fin.cases ?_ (fun p => ?_) a) a
    · simp
    · simp
    · simpa using IntermediateField.subset_adjoin k (range w) ⟨p, rfl⟩
  · rintro _ ⟨p, rfl⟩
    exact IntermediateField.subset_adjoin _ _ ⟨p.succ.succ, by simp⟩

private def absDef_408 {d n : ℕ} {y : Fin d → K} {ι : Type} (A : MatrixLinearNs52 k y n) (t : ι → K) :
    Fin A.M ⊕ Fin d ⊕ (Fin d × Fin d) ⊕ Fin A.N ⊕ Fin A.N ⊕ Fin A.N ⊕ (Fin A.N × Fin n) ⊕ ι → K
  | .inl i => A.w i
  | .inr (.inl i) => y i
  | .inr (.inr (.inl p)) => (y p.1 - y p.2)⁻¹
  | .inr (.inr (.inr (.inl b))) => (A.σ b)⁻¹
  | .inr (.inr (.inr (.inr (.inl b)))) => A.convex_measure_eq_lem_7024 b
  | .inr (.inr (.inr (.inr (.inr (.inl b))))) => (A.convex_measure_eq_lem_7024 b)⁻¹
  | .inr (.inr (.inr (.inr (.inr (.inr (.inl p)))))) => (A.z p.1 p.2)⁻¹
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr i)))))) => t i

private theorem artin_galois_mem_lem_606 {d n : ℕ} {y : Fin d → K} {ι : Type} (A : MatrixLinearNs52 k y n) (t : ι → K)
    (R : Subalgebra k K) (h : ∀ i, absDef_408 A t i ∈ R) : A.MatrixLinearNs364 R ∧ ∀ i, t i ∈ R :=
  ⟨⟨fun i => h (.inl i), fun i => ⟨h (.inr (.inl i)), fun j => h (.inr (.inr (.inl (i, j))))⟩,
    fun b => ⟨h (.inr (.inr (.inr (.inl b)))), h (.inr (.inr (.inr (.inr (.inl b))))),
      h (.inr (.inr (.inr (.inr (.inr (.inl b)))))), fun i => h (.inr (.inr (.inr (.inr (.inr (.inr (.inl (b, i))))))))⟩⟩,
    fun i => h (.inr (.inr (.inr (.inr (.inr (.inr (.inr i)))))))⟩

section Points
variable [Algebra k ℂ] {R : Subalgebra k K}

private theorem artin_galois_mem_lem_24 (φ : PolynomialRingsNs1702 R) {a b : K} (ha : a ∈ R) (hb : b ∈ R) : φ.val (a * b) = φ.val a * φ.val b := by
  simp only [PolynomialRingsNs1702.val, R.mul_mem ha hb, ha, hb, ↓reduceDIte]
  exact map_mul (show R →ₐ[k] ℂ from φ) ⟨a, ha⟩ ⟨b, hb⟩

private theorem artin_galois_eq_zero_lem_8 (φ : PolynomialRingsNs1702 R) {a : K} (ha : a ∈ R) (e : ℕ) : φ.val (a ^ e) = φ.val a ^ e := by
  simp only [PolynomialRingsNs1702.val, R.pow_mem ha e, ha, ↓reduceDIte]
  exact map_pow (show R →ₐ[k] ℂ from φ) ⟨a, ha⟩ e

private theorem tensor_liouville_eq_zero_lem_2 (φ : PolynomialRingsNs1702 R) : φ.val (1 : K) = 1 := by
  simp only [PolynomialRingsNs1702.val, R.one_mem, ↓reduceDIte]
  exact map_one (show R →ₐ[k] ℂ from φ)

private theorem artin_galois_eq_zero_lem_6 (φ : PolynomialRingsNs1702 R) : φ.val (0 : K) = 0 := by
  simp only [PolynomialRingsNs1702.val, R.zero_mem, ↓reduceDIte]
  exact map_zero (show R →ₐ[k] ℂ from φ)

private theorem polynomial_rings_ne_zero_lem_4 (φ : PolynomialRingsNs1702 R) {s : K} (hs : s ∈ R) (hs' : s⁻¹ ∈ R) (h0 : s ≠ 0) : φ.val s ≠ 0 := by
  intro h
  have := artin_galois_mem_lem_24 φ hs hs'
  rw [mul_inv_cancel₀ h0, tensor_liouville_eq_zero_lem_2, h, zero_mul] at this
  exact one_ne_zero this

private theorem artin_galois_eq_lem_7996 {d : ℕ} (w : Fin d → K) (φ : PolynomialRingsNs1702 R) :
    matrixNormSumDef (φ.suppCoeffDef (Fin.cons 0 (Fin.cons 1 w) : Fin (d + 2) → K)) = 1 + matrixNormSumDef (φ.suppCoeffDef w) := by
  simp only [matrixNormSumDef, PolynomialRingsNs1702.suppCoeffDef, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, artin_galois_eq_zero_lem_6, tensor_liouville_eq_zero_lem_2]
  simp

end Points

private theorem norm_le_lem_1150 [Algebra k ℂ] {n d d' : ℕ} {y' : Fin d' → K} {y : Fin (d + 2) → K}
    (A : MatrixLinearNs52 k y' n) {R : Subalgebra k K} (hR : CoreArithmeticNs190 R) (hy : ∀ a, y a ∈ R) (hw : ∀ i, A.w i ∈ R) {s : K}
    {e : ℕ} (hs : s ∈ R) (hdom : ∀ i, Dominates k (fun a => y a ^ e) (s * (A.w ∘ A.o) i)) :
    ∃ C : ℝ, ∀ φ : PolynomialRingsNs1702 R, ‖φ.val s‖ ^ 2 * (1 + matrixNormSumDef (φ.suppCoeffDef A.polynomialRingsDef_44)) ≤ C * matrixNormSumDef (φ.suppCoeffDef y) ^ e := by
  choose B hB using fun i : Fin (n + 1) => hR (Fin (d + 2)) (fun a => y a ^ e) (s * A.w (A.o i))
    (fun a => R.pow_mem (hy a) e) (R.mul_mem hs (hw _)) (hdom i)
  refine ⟨(∑ i, |B i|) * (d + 2), fun φ => ?_⟩
  have abelianHeightsDef_556 : matrixNormSumDef (φ.suppCoeffDef fun a => y a ^ e) ≤ (d + 2) * matrixNormSumDef (φ.suppCoeffDef y) ^ e := by
    calc matrixNormSumDef (φ.suppCoeffDef fun a => y a ^ e) = ∑ a, (‖φ.val (y a)‖ ^ 2) ^ e := by
          simp only [matrixNormSumDef, PolynomialRingsNs1702.suppCoeffDef, artin_galois_eq_zero_lem_8 φ (hy _), norm_pow, ← pow_mul, mul_comm]
      _ ≤ ∑ _a : Fin (d + 2), matrixNormSumDef (φ.suppCoeffDef y) ^ e := Finset.sum_le_sum fun a _ =>
          pow_le_pow_left₀ (by positivity) (Finset.single_le_sum (f := fun a => ‖φ.suppCoeffDef y a‖ ^ 2)
            (fun a _ => by positivity) (Finset.mem_univ a)) e
      _ = (d + 2) * matrixNormSumDef (φ.suppCoeffDef y) ^ e := by simp
  have hN : 0 ≤ matrixNormSumDef (φ.suppCoeffDef fun a => y a ^ e) := Finset.sum_nonneg fun _ _ => by positivity
  have hsum : ‖φ.val s‖ ^ 2 * (1 + matrixNormSumDef (φ.suppCoeffDef A.polynomialRingsDef_44)) = ∑ i, ‖φ.val (s * A.w (A.o i))‖ ^ 2 := by
    simp only [artin_galois_mem_lem_24 φ hs (hw _), norm_mul, mul_pow, ← Finset.mul_sum]
    rw [Fin.sum_univ_succ, A.one, tensor_liouville_eq_zero_lem_2, norm_one, one_pow]
    rfl
  rw [hsum]
  calc ∑ i, ‖φ.val (s * A.w (A.o i))‖ ^ 2 ≤ ∑ i, |B i| * matrixNormSumDef (φ.suppCoeffDef fun a => y a ^ e) :=
        Finset.sum_le_sum fun i _ => (hB i φ).trans (mul_le_mul_of_nonneg_right (le_abs_self _) hN)
    _ = (∑ i, |B i|) * matrixNormSumDef (φ.suppCoeffDef fun a => y a ^ e) := by rw [Finset.sum_mul]
    _ ≤ (∑ i, |B i|) * ((d + 2) * matrixNormSumDef (φ.suppCoeffDef y) ^ e) :=
        mul_le_mul_of_nonneg_left abelianHeightsDef_556 (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    _ = (∑ i, |B i|) * (d + 2) * matrixNormSumDef (φ.suppCoeffDef y) ^ e := by ring

private theorem artin_galois_prop_of_norm_lem_6 [Algebra k ℂ] {n d : ℕ} {R : Subalgebra k K} (U : MatrixLinearNs626 (PolynomialRingsNs1702 R) n) (ξ : Fin n → K)
    (y : Fin (d + 2) → K) {s : K} {e : ℕ} {C : ℝ} (hp : U.p = PolynomialRingsNs1702.suppCoeffDef ξ) (absDef_164 : U.MatrixLinearNs1264 (PolynomialRingsNs1702.val s))
    (coeff_ne_zero_of_val_lem : U.Ω.Nonempty) (hs : ∀ φ : PolynomialRingsNs1702 R, φ.val s ≠ 0) (hy : ∀ φ : PolynomialRingsNs1702 R, 1 ≤ matrixNormSumDef (φ.suppCoeffDef y))
    (hC : ∀ φ : PolynomialRingsNs1702 R, ‖φ.val s‖ ^ 2 * (1 + matrixNormSumDef (φ.suppCoeffDef ξ)) ≤ C * matrixNormSumDef (φ.suppCoeffDef y) ^ e) :
    U.EffectiveForm ((e : ℝ) • IsSuppAbsLePred (PolynomialRingsNs1702.suppCoeffDef y) - U.α) := by
  classical
  refine ⟨1, one_pos, U.Ω.indicator (PolynomialRingsNs1702.val s), ⟨fun O σ hσ => ?_, fun x hx => indicator_of_notMem hx _, C,
    fun x hx => ?_⟩, ?_⟩
  · exact (absDef_164.1 O σ hσ).congr fun ζ hζ => by simp [Function.comp, indicator_of_mem (hσ.2.2 ζ hζ).1]
  · rw [indicator_of_mem hx]
    have hN : 0 < matrixNormSumDef (PolynomialRingsNs1702.suppCoeffDef y x) := lt_of_lt_of_le one_pos (hy x)
    have hP : 0 < 1 + matrixNormSumDef (U.p x) := by
      have : 0 ≤ matrixNormSumDef (U.p x) := Finset.sum_nonneg fun _ _ => by positivity
      linarith
    have matrix_linear_eq_lem_5150 : Real.exp ((((1 : ℕ) : ℝ) • ((e : ℝ) • IsSuppAbsLePred (PolynomialRingsNs1702.suppCoeffDef y) - U.α) : PolynomialRingsNs1702 R → ℝ) x) =
        matrixNormSumDef (PolynomialRingsNs1702.suppCoeffDef y x) ^ e / (1 + matrixNormSumDef (U.p x)) := by
      simp only [Nat.cast_one, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, IsSuppAbsLePred, MatrixLinearNs626.α, one_mul]
      rw [Real.exp_sub, Real.exp_log hP, Real.exp_nat_mul, Real.exp_log hN]
    rw [matrix_linear_eq_lem_5150, mul_div_assoc', le_div_iff₀ hP, hp]
    exact hC x
  · obtain ⟨x, hx⟩ := coeff_ne_zero_of_val_lem
    intro h0
    have := congr_fun h0 x
    rw [indicator_of_mem hx] at this
    exact hs x this

private theorem val_le_lem_288 (O : ValuationSubring K) {r r' : ℕ} (w₂ : Fin r → K) (w₃ : Fin r' → K)
    (l₂ : Fin r) (l₃ : Fin r') (Z : K) (h₂ : w₂ l₂ ≠ 0) (h₃ : w₃ l₃ ≠ 0) (IsConvexMeasureExistsPred82 : Z ≠ 0)
    (h_mem_hyp_4390 : ∀ j, w₃ j / w₃ l₃ ∈ O) (hq : w₃ l₃ / w₂ l₂ / Z ∈ O)
    (hdom : ∃ l', ∀ l, O.valuation (w₂ l) ≤ O.valuation (w₃ l')) : 1 ≤ O.valuation Z := by
  obtain ⟨l', hl'⟩ := hdom
  have h₁ : O.valuation (w₂ l₂) ≤ O.valuation (w₃ l₃) := by
    refine (hl' l₂).trans ?_
    calc O.valuation (w₃ l') = O.valuation (w₃ l' / w₃ l₃) * O.valuation (w₃ l₃) := by
          rw [← map_mul, div_mul_cancel₀ _ h₃]
      _ ≤ 1 * O.valuation (w₃ l₃) := mul_le_mul_left ((O.valuation_le_one_iff _).2 (h_mem_hyp_4390 l')) _
      _ = O.valuation (w₃ l₃) := one_mul _
  have h₂ : O.valuation (w₃ l₃) ≤ O.valuation (w₃ l₃) * O.valuation Z := by
    calc O.valuation (w₃ l₃) = O.valuation (w₃ l₃ / w₂ l₂ / Z) * (O.valuation (w₂ l₂) * O.valuation Z) := by
          rw [← map_mul, ← map_mul]; congr 1; field_simp
      _ ≤ 1 * (O.valuation (w₃ l₃) * O.valuation Z) :=
          mul_le_mul' ((O.valuation_le_one_iff _).2 hq) (mul_le_mul_left h₁ _)
      _ = O.valuation (w₃ l₃) * O.valuation Z := one_mul _
  exact (le_mul_iff_one_le_right (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 h₃))).1 h₂

theorem artin_galois_eq_lem_4520 : IsCoreArithmeticEqPred2438 := by
  intro hG h_mem_hyp_3406 h_step_hyp_35048 h_step_hyp_48474 h_step_hyp_6654 h_step_hyp_47036 h_step_hyp_44922 formHeight k K _ _ _ _ n E j e P D hn hfin hP
  have : CharZero k := (algebraMap k ℂ).charZero
  have := hfin
  have halg : Algebra.IsAlgebraic (IntermediateField.adjoin k (range (P.w 4))) K :=
    Algebra.IsAlgebraic.of_finite _ _
  obtain ⟨hm, coeff_ne_zero_of_val_lem, hdom, h_step_hyp_6498⟩ := hP
  obtain ⟨polynomial_rings_exists_lem_690, h_step_hyp_38566⟩ := ((hG.deriv_sum_eq_of_coeff_lem k K n).2 D).1 P.len (P.w 4) halg
  have matrix_linear_mem_lem_1702 : HasTrdeg k K n := ⟨_, h_step_hyp_38566⟩
  have h_step_hyp_7706 : Nonempty (ArtinGaloisNs80 k K) := artin_galois_nonempty_lem_14 (P.w 4)
  obtain ⟨A, a, l, h_eq_hyp_5914⟩ := h_mem_hyp_3406 k K n P h_step_hyp_7706 matrix_linear_mem_lem_1702 coeff_ne_zero_of_val_lem hdom
  obtain ⟨c, h_step_hyp_4224, h_step_hyp_15748, h_step_hyp_44202⟩ := h_step_hyp_35048 k K n P A a l h_eq_hyp_5914
  have h_step_hyp_5298 : matrix_linear_eq_lem_128 A.D (P.w 4 ∘ polynomial_rings_exists_lem_690) ≠ 0 := (((hG.deriv_sum_eq_of_coeff_lem k K n).2 A.D).2.1 matrix_linear_mem_lem_1702 _).1 h_step_hyp_38566
  let y : Fin (P.len + 2) → K := Fin.cons 0 (Fin.cons 1 (P.w 4))
  have h_step_hyp_4280 : Algebra.IsAlgebraic (IntermediateField.adjoin k (range y)) K := by
    rw [artin_galois_eq_lem_10374]; exact halg
  obtain ⟨s, e', hs, h_step_hyp_14836⟩ := hG.matrix_linear_mem_of_mvpoly_poly_lem_134 k K P.len (n + 1) y (A.w ∘ A.o) (by simp [y]) h_step_hyp_4280
  obtain ⟨T, hT⟩ := h_step_hyp_6498 n A.polynomialRingsDef_44
  let t : (Fin 5 × Fin P.len) ⊕ (Fin 5 × Fin P.len) ⊕ T ⊕ Fin 3 → K :=
    Sum.elim (fun p => P.w p.1 p.2) (Sum.elim (fun p => (P.w p.1 p.2)⁻¹)
      (Sum.elim (fun x => (x : K)) ![s, s⁻¹, (matrix_linear_eq_lem_128 A.D (P.w 4 ∘ polynomial_rings_exists_lem_690))⁻¹]))
  obtain ⟨R, U, hU, hu⟩ := hG.core_arithmetic_eq_lem_5708 k K _ n A.polynomialRingsDef_44 A.D (absDef_408 A t) h_step_hyp_7706 A.basis A.dual
  obtain ⟨h_step_hyp_20162, ht⟩ := artin_galois_mem_lem_606 A t R hu
  have h_step_hyp_28538 : ∀ i l, P.w i l ∈ R ∧ (P.w i l)⁻¹ ∈ R := fun i l => ⟨ht (.inl (i, l)), ht (.inr (.inl (i, l)))⟩
  have h_lt_hyp_96 : s ∈ R := ht (.inr (.inr (.inr 0)))
  have h_mem_hyp_418 : s⁻¹ ∈ R := ht (.inr (.inr (.inr 1)))
  have h_lt_hyp_1456 : (matrix_linear_eq_lem_128 A.D (P.w 4 ∘ polynomial_rings_exists_lem_690))⁻¹ ∈ R := ht (.inr (.inr (.inr 2)))
  obtain ⟨⟨B, h_step_hyp_53306, diff_det_eq_of_matrix_lem_6⟩, h_step_hyp_19934, h_eq_hyp_3604⟩ :=
    hT A.D R U hU A.basis (fun x hx => ht (.inr (.inr (.inl ⟨x, hx⟩)))) h_step_hyp_28538
  have h_eq_hyp_550 := h_step_hyp_44922 k K n c P A a l R U h_eq_hyp_5914 h_step_hyp_4224 h_step_hyp_15748 h_step_hyp_44202 h_step_hyp_20162 h_step_hyp_28538 hU hm B hn h_step_hyp_53306 diff_det_eq_of_matrix_lem_6 h_step_hyp_19934
  have hyR : ∀ i, y i ∈ R := fun i => Fin.cases (by simp [y]) (fun i => Fin.cases (by simp [y])
    (fun p => by simpa [y] using (h_step_hyp_28538 4 p).1) i) i
  obtain ⟨C, hC⟩ := norm_le_lem_1150 A hU.polynomial_rings_prop_of_finrank_lem hyR h_step_hyp_20162.1 h_lt_hyp_96 h_step_hyp_14836
  have h_step_hyp_41780 : ∀ φ : PolynomialRingsNs1702 R, 0 ≤ matrixNormSumDef (φ.suppCoeffDef (P.w 4)) := fun φ => Finset.sum_nonneg fun _ _ => by positivity
  have h_step_hyp_3866 : IsSuppAbsLePred (PolynomialRingsNs1702.suppCoeffDef (R := R) y) = P.matrix_linear_mem_of_mvpoly_poly_lem_134 := funext fun φ => by
    exact congrArg Real.log (artin_galois_eq_lem_7996 (P.w 4) φ)
  have h_eq_hyp_6070 : U.EffectiveForm ((e' : ℝ) • P.matrix_linear_mem_of_mvpoly_poly_lem_134 - U.α) := h_step_hyp_3866 ▸ artin_galois_prop_of_norm_lem_6 U A.polynomialRingsDef_44 y hU.proj (hU.matrix_linear_prop_of_norm_lem_16 s h_lt_hyp_96)
    hU.core_arithmetic_prop_lem_162.2.nonempty (fun φ => polynomial_rings_ne_zero_lem_4 φ h_lt_hyp_96 h_mem_hyp_418 hs)
    (fun φ => by rw [artin_galois_eq_lem_7996 (P.w 4) φ]; linarith [h_step_hyp_41780 φ]) hC
  have h_step_hyp_41426 : U.Le 0 P.matrix_linear_mem_of_mvpoly_poly_lem_134 := ⟨0, fun φ _ => by
    simp only [Pi.zero_apply, add_zero, ConvexMeasureNs12.matrix_linear_mem_of_mvpoly_poly_lem_134]; exact Real.log_nonneg (by linarith [h_step_hyp_41780 φ])⟩
  set M := j * P.m + e * E with hM
  have hm' : (P.m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have htarget : target A P a U c M j e 1 =
      (M : ℝ) • (logDef A U c (coreArithmeticDef_1754 A a) - P.ψ) + (e : ℝ) • ((E : ℝ) • P.ψ - P.ncard_supp_eq_zero_of_lin_indep_lem 4) + P.matrix_linear_mem_of_mvpoly_poly_lem_134 := by
    funext φ
    simp only [target, ConvexMeasureNs12.ψ, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hM]
    push_cast
    field_simp
    ring
  have h_step_hyp_29762 : U.EffectiveForm (target A P a U c M j e 1) := by
    rw [htarget]; exact h_step_hyp_6654 n e' M e (PolynomialRingsNs1702 R) U _ _ _ hU.core_arithmetic_prop_lem_162 h_eq_hyp_550.1 h_eq_hyp_3604 h_step_hyp_41426 h_eq_hyp_6070
  have hind := (hG.projection k K n R U A.polynomialRingsDef_44 (P.w 4 ∘ polynomial_rings_exists_lem_690) A.D hU (fun i => (h_step_hyp_28538 4 _).1) h_step_hyp_5298 h_lt_hyp_1456).1
  obtain ⟨g, hg, hg0⟩ := h_step_hyp_47036 n P.len (PolynomialRingsNs1702 R) U (fun i => PolynomialRingsNs1702.val (P.w 4 i)) polynomial_rings_exists_lem_690 _ hU.core_arithmetic_prop_lem_162
    (fun i => hU.matrix_linear_prop_of_norm_lem_16 _ (h_step_hyp_28538 4 i).1) hind (h_eq_hyp_550.2 M j e 1).1 h_step_hyp_29762
  have h_step_hyp_31796 : target A P a U c M j e 1 + ((n : ℝ) + 1) •
      (fun φ => Real.log (1 + cont_measurable_norm_eq_lem (fun i => PolynomialRingsNs1702.val (P.w 4 i)) φ)) = target A P a U c M j e (n + 2) := by
    funext φ
    have core_arithmetic_eq_lem_15176 : (fun i => PolynomialRingsNs1702.val (P.w 4 i) φ) = PolynomialRingsNs1702.suppCoeffDef (P.w 4) φ := rfl
    simp only [target, ConvexMeasureNs12.matrix_linear_mem_of_mvpoly_poly_lem_134, cont_measurable_norm_eq_lem, core_arithmetic_eq_lem_15176, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    push_cast
    ring
  rw [h_step_hyp_31796] at hg
  obtain ⟨f, hf, sumDef_264⟩ := formHeight k K n c P A a l R U h_eq_hyp_5914 h_step_hyp_4224 h_step_hyp_15748 h_step_hyp_44202 h_step_hyp_20162 h_step_hyp_28538 hU hm (M + 1) j e (n + 2)
    ⟨g, (h_eq_hyp_550.2 M j e (n + 2)).2 hg, hg0⟩
  obtain ⟨cc, hcc, hlv⟩ := ((hG.deriv_sum_eq_of_coeff_lem k K n).2 A.D).2.2 D
  refine ⟨f * cc ^ (M + 1), mul_ne_zero hf (pow_ne_zero _ hcc), fun O hO => ?_⟩
  obtain ⟨matrix_linear_eq_lem_4104, polynomial_rings_eq_lem_496⟩ := h_step_hyp_4224.1 O hO
  have hz := fun i => (A.artin_galois_eq_lem_7100 matrix_linear_eq_lem_4104).2.mem i
  obtain ⟨u, hu1, hu2⟩ := h_step_hyp_48474 k K n (A.z matrix_linear_eq_lem_4104) (a matrix_linear_eq_lem_4104) A.D O (fun i => ⟨polynomial_rings_eq_lem_496 _ (hz i).1, (hz i).2⟩)
  refine ⟨u, fun hd => hu1 ?_, fun IsPolynomialRingsNeZeroPred10 hB1 h_step_hyp_31994 convexMeasureDef_642 p => ?_⟩
  · obtain ⟨hl, -, hq, -⟩ := h_eq_hyp_5914 matrix_linear_eq_lem_4104
    exact val_le_lem_288 O (P.w 2) (P.w 3) (l matrix_linear_eq_lem_4104 2) (l matrix_linear_eq_lem_4104 3) _ (hl 2).1 (hl 3).1
      (Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (hz i).2) (fun j => polynomial_rings_eq_lem_496 _ ((hl 3).2 j)) (polynomial_rings_eq_lem_496 _ hq) hd
  · obtain ⟨l', hl'⟩ := sumDef_264 O matrix_linear_eq_lem_4104 polynomial_rings_eq_lem_496 IsPolynomialRingsNeZeroPred10 hB1 h_step_hyp_31994 convexMeasureDef_642 p
    refine ⟨l', ?_⟩
    have core_arithmetic_eq_lem_15176 : O.valuation (coreArithmeticDef_1754 A a matrix_linear_eq_lem_4104) = O.valuation (matrixLinearDef_1496 A.D u) := hu2.symm
    calc O.valuation (P.w 0 convexMeasureDef_642 ^ j * P.w 4 p ^ e * (f * cc ^ (M + 1)))
        = O.valuation (P.w 0 convexMeasureDef_642 ^ j * P.w 4 p ^ e * f) * O.valuation cc ^ (M + 1) := by
          rw [← mul_assoc, map_mul, map_pow]
      _ ≤ O.valuation (P.w 1 l') ^ j * IsPolynomialRingsNeZeroPred10 ^ (n + 2) * O.valuation (coreArithmeticDef_1754 A a matrix_linear_eq_lem_4104) ^ (M + 1) *
          O.valuation cc ^ (M + 1) := mul_le_mul_left hl' _
      _ = O.valuation (P.w 1 l') ^ j * IsPolynomialRingsNeZeroPred10 ^ (n + 2) * O.valuation (matrixLinearDef_1496 D u) ^ (M + 1) := by
          rw [hlv u, core_arithmetic_eq_lem_15176, map_mul, mul_pow, mul_assoc, mul_comm (O.valuation cc ^ (M + 1))]

end Arithmetic2.MilnorWood.Cone
