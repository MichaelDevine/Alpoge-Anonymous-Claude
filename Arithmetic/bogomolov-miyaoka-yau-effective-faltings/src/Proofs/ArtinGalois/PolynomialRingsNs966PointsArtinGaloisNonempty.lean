import Proofs.CoreArithmetic.PolynomialRingsNs966ContExistsPred2

noncomputable section

open Set Arithmetic2.V.SchemeSetting

namespace Arithmetic2.MilnorWood.PolynomialRingsNs966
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

private theorem artin_galois_mem_lem_1300 (O : ValuationSubring K) (hO : ∀ c : k, algebraMap k K c ∈ O) {x : K}
    (hx : IsIntegral k x) : x ∈ O := by
  let _ : Algebra k O := ((algebraMap k K).codRestrict O hO).toAlgebra
  have : IsScalarTower k O K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.1 (hx.tower_top (A := O))
  rw [← hz]
  exact z.2

private def matrix_card_exists_of_norm_lem {d n : ℕ} {y : Fin d → K} (A : MatrixLinearNs52 k y n) (t : Fin 3 → K) :
    Fin A.M ⊕ Fin d ⊕ (Fin d × Fin d) ⊕ Fin A.N ⊕ Fin A.N ⊕ Fin A.N ⊕ (Fin A.N × Fin n) ⊕ Fin 3 → K
  | .inl i => A.w i
  | .inr (.inl i) => y i
  | .inr (.inr (.inl p)) => (y p.1 - y p.2)⁻¹
  | .inr (.inr (.inr (.inl b))) => (A.σ b)⁻¹
  | .inr (.inr (.inr (.inr (.inl b)))) => A.convex_measure_eq_lem_7024 b
  | .inr (.inr (.inr (.inr (.inr (.inl b))))) => (A.convex_measure_eq_lem_7024 b)⁻¹
  | .inr (.inr (.inr (.inr (.inr (.inr (.inl p)))))) => (A.z p.1 p.2)⁻¹
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr i)))))) => t i

private theorem artin_galois_mem_lem_1176 {d n : ℕ} {y : Fin d → K} (A : MatrixLinearNs52 k y n) (t : Fin 3 → K) (R : Subalgebra k K)
    (h : ∀ i, matrix_card_exists_of_norm_lem A t i ∈ R) : A.MatrixLinearNs364 R ∧ ∀ i, t i ∈ R :=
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

private theorem polynomial_rings_ne_zero_lem_4 (φ : PolynomialRingsNs1702 R) {s : K} (hs : s ∈ R) (hs' : s⁻¹ ∈ R) (h0 : s ≠ 0) : φ.val s ≠ 0 := by
  intro h
  have := artin_galois_mem_lem_24 φ hs hs'
  rw [mul_inv_cancel₀ h0, tensor_liouville_eq_zero_lem_2, h, zero_mul] at this
  exact one_ne_zero this

private theorem core_arithmetic_le_lem_4646 {d : ℕ} {y : Fin (d + 2) → K} (hy1 : y 1 = 1) (φ : PolynomialRingsNs1702 R) : 1 ≤ matrixNormSumDef (φ.suppCoeffDef y) := by
  have h := Finset.single_le_sum (f := fun a => ‖φ.suppCoeffDef y a‖ ^ 2) (fun a _ => by positivity) (Finset.mem_univ 1)
  show 1 ≤ ∑ a, ‖φ.suppCoeffDef y a‖ ^ 2
  simpa [PolynomialRingsNs1702.suppCoeffDef, hy1, tensor_liouville_eq_zero_lem_2] using h

end Points

private theorem norm_le_lem_1150 [Algebra k ℂ] {n d : ℕ} {y : Fin (d + 2) → K} (A : MatrixLinearNs52 k y (n + 1))
    {R : Subalgebra k K} (hR : CoreArithmeticNs190 R) (hy : ∀ a, y a ∈ R) (hw : ∀ i, A.w i ∈ R) {s : K} {e : ℕ} (hs : s ∈ R)
    (hdom : ∀ i, Dominates k (fun a => y a ^ e) (s * (A.w ∘ A.o) i)) :
    ∃ C : ℝ, ∀ φ : PolynomialRingsNs1702 R, ‖φ.val s‖ ^ 2 * (1 + matrixNormSumDef (φ.suppCoeffDef A.polynomialRingsDef_44)) ≤ C * matrixNormSumDef (φ.suppCoeffDef y) ^ e := by
  choose B hB using fun i : Fin (n + 2) => hR (Fin (d + 2)) (fun a => y a ^ e) (s * A.w (A.o i))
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

theorem artin_galois_eq_lem_652 : IsCoreArithmeticEqPred350 := by
  intro h_step_hyp_12012 h_eq_hyp_7470 h_step_hyp_46506 val_fld_6034 h_step_hyp_48474 h_step_hyp_5940 h_step_hyp_43142 h_step_hyp_15884 h_step_hyp_11222 formHeight h_eq_hyp_9564 h_step_hyp_58228 hPos k K _ _ _ _ n d D y hinj hy0
    hy1 hfin j
  have : CharZero k := (algebraMap k ℂ).charZero
  have halg : Algebra.IsAlgebraic (IntermediateField.adjoin k (range y)) K := Algebra.IsAlgebraic.of_finite _ _
  obtain ⟨b, hb⟩ := ((h_step_hyp_12012 k K n).2 D).1 (d + 2) y halg
  cases n with
  | zero =>
    have hk : Algebra.IsAlgebraic k K := hb.isEmpty_iff_isAlgebraic.mp inferInstance
    refine ⟨1, one_ne_zero, fun O hO => ⟨Fin.elim0, fun _ i => i.elim0, fun a => ?_⟩⟩
    have hy : y a ∈ O := artin_galois_mem_lem_1300 O hO (hk.isAlgebraic (y a)).isIntegral
    simpa [matrixLinearDef_1496, Matrix.det_isEmpty] using pow_le_one' (O.valuation_le_one ⟨y a, hy⟩) j
  | succ n =>
    have matrix_linear_mem_lem_1702 : HasTrdeg k K (n + 1) := ⟨_, hb⟩
    have h_step_hyp_7706 : Nonempty (ArtinGaloisNs80 k K) := artin_galois_nonempty_lem_14 y
    obtain ⟨A⟩ := h_eq_hyp_7470 k K (n + 1) d y h_step_hyp_7706 matrix_linear_mem_lem_1702 hinj hy0 hy1
    obtain ⟨mvpoly_poly_card_le_lem_30, h_mvpoly_poly_mem_hyp_4⟩ := ((h_step_hyp_12012 k K (n + 1)).2 A.D).1 (d + 2) y halg
    have h_step_hyp_5298 : matrix_linear_eq_lem_128 A.D (y ∘ mvpoly_poly_card_le_lem_30) ≠ 0 := (((h_step_hyp_12012 k K (n + 1)).2 A.D).2.1 matrix_linear_mem_lem_1702 _).1 h_mvpoly_poly_mem_hyp_4
    obtain ⟨c, hc⟩ := h_step_hyp_46506 k K (n + 1) (d + 2) y A hinj
    obtain ⟨s, e, hs, hdom⟩ := val_fld_6034 k K d (n + 1 + 1) y (A.w ∘ A.o) hy1 halg
    obtain ⟨R, U, hU, hu⟩ := h_step_hyp_5940 k K _ (n + 1) A.polynomialRingsDef_44 A.D (matrix_card_exists_of_norm_lem A ![(matrix_linear_eq_lem_128 A.D (y ∘ mvpoly_poly_card_le_lem_30))⁻¹, s, s⁻¹]) h_step_hyp_7706
      A.basis A.dual
    obtain ⟨h_step_hyp_20162, ht⟩ := artin_galois_mem_lem_1176 A _ R hu
    have hyR : ∀ a, y a ∈ R := fun a => (h_step_hyp_20162.2.1 a).1
    have h_step_hyp_41566 := h_step_hyp_11222 k K (n + 1) d c y A R U hinj hy0 hy1 hc h_step_hyp_20162 hU
    obtain ⟨N, matrix_det_ne_zero_of_lin_indep_lem_4, T, hcov, hdisc⟩ := h_step_hyp_15884 k K (n + 1) d c y A R U hinj hy0 hy1 hc h_step_hyp_20162 hU
    have h_eq_hyp_9272 := h_step_hyp_58228 (n + 1) d N c (PolynomialRingsNs1702 R) U (PolynomialRingsNs1702.suppCoeffDef y) (A.mvpolyPolyIdealDef U c) T _ _ hU.core_arithmetic_prop_lem_162 h_step_hyp_41566.1
      (h_step_hyp_41566.2 N matrix_det_ne_zero_of_lin_indep_lem_4 T hcov hdisc)
    have hindep := (h_step_hyp_43142 k K (n + 1) R U A.polynomialRingsDef_44 (y ∘ mvpoly_poly_card_le_lem_30) A.D hU (fun i => hyR _) h_step_hyp_5298 (ht 0)).1
    have hpos := hPos n d (PolynomialRingsNs1702 R) U (PolynomialRingsNs1702.suppCoeffDef y) (A.mvpolyPolyIdealDef U c) mvpoly_poly_card_le_lem_30 hU.core_arithmetic_prop_lem_162 hU.combinatorics_graph_ne_zero_of_cont_card_lem.isOpen h_step_hyp_41566.1 hindep h_eq_hyp_9272
    obtain ⟨C, hC⟩ := norm_le_lem_1150 A hU.polynomial_rings_prop_of_finrank_lem hyR h_step_hyp_20162.1 (ht 1) hdom
    have h_eq_hyp_6070 : U.EffectiveForm ((e : ℝ) • IsSuppAbsLePred (PolynomialRingsNs1702.suppCoeffDef y) - U.α) :=
      artin_galois_prop_of_norm_lem_6 U A.polynomialRingsDef_44 y hU.proj (hU.matrix_linear_prop_of_norm_lem_16 s (ht 1)) hU.core_arithmetic_prop_lem_162.2.nonempty
        (fun φ => polynomial_rings_ne_zero_lem_4 φ (ht 1) (ht 2) hs) (core_arithmetic_le_lem_4646 hy1) hC
    obtain ⟨h, hh, coeff_ne_zero_of_val_lem⟩ := h_eq_hyp_9564 (n + 1) d e (PolynomialRingsNs1702 R) U (PolynomialRingsNs1702.suppCoeffDef y) (A.mvpolyPolyIdealDef U c) mvpoly_poly_card_le_lem_30 hU.core_arithmetic_prop_lem_162 h_step_hyp_41566.1 hindep h_eq_hyp_9272
      hpos h_eq_hyp_6070 j
    have hcast : ((j + (n + 1) + 3 : ℕ) : ℝ) = (j : ℝ) + ((n + 1 : ℕ) : ℝ) + 3 := by push_cast; ring
    obtain ⟨f, hf, sumDef_264⟩ := formHeight k K (n + 1) d c y A R U hinj hy0 hy1 hc h_step_hyp_20162 hU (j + (n + 1) + 3) j
      ⟨h, by rw [hcast]; exact hh, coeff_ne_zero_of_val_lem⟩
    obtain ⟨cc, hcc, hlv⟩ := ((h_step_hyp_12012 k K (n + 1)).2 A.D).2.2 D
    refine ⟨f * cc ^ (j + (n + 1) + 3), mul_ne_zero hf (pow_ne_zero _ hcc), fun O hO => ?_⟩
    obtain ⟨matrix_linear_eq_lem_4104, polynomial_rings_eq_lem_496⟩ := hc.1 O hO
    obtain ⟨u, hu1, hu2⟩ := h_step_hyp_48474 k K (n + 1) d y (A.ring matrix_linear_eq_lem_4104 : Set K) (A.z matrix_linear_eq_lem_4104) (A.a matrix_linear_eq_lem_4104) A.D O hy0 (A.artin_galois_eq_lem_7100 matrix_linear_eq_lem_4104).2
      (fun x hx => polynomial_rings_eq_lem_496 x hx)
    refine ⟨u, hu1, fun a => ?_⟩
    have core_arithmetic_eq_lem_15176 : O.valuation (A.coreArithmeticDef_1754 matrix_linear_eq_lem_4104) = O.valuation (matrixLinearDef_1496 A.D u) := hu2.symm
    calc O.valuation (y a ^ j * (f * cc ^ (j + (n + 1) + 3)))
        = O.valuation (y a ^ j * f) * O.valuation cc ^ (j + (n + 1) + 3) := by rw [← mul_assoc, map_mul, map_pow]
      _ ≤ O.valuation (A.coreArithmeticDef_1754 matrix_linear_eq_lem_4104) ^ (j + (n + 1) + 3) * O.valuation cc ^ (j + (n + 1) + 3) :=
        mul_le_mul_left (sumDef_264 O matrix_linear_eq_lem_4104 polynomial_rings_eq_lem_496 a) _
      _ = O.valuation (matrixLinearDef_1496 D u) ^ (j + (n + 1) + 3) := by rw [hlv u, core_arithmetic_eq_lem_15176, map_mul, mul_pow, mul_comm]

end Arithmetic2.MilnorWood.PolynomialRingsNs966
