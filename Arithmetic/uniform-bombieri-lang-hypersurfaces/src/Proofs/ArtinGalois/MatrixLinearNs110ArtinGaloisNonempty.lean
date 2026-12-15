import Proofs.CoreArithmetic.MatrixLinearNs110CoreArithmeticEqPart3

noncomputable section

open Set Arithmetic2.V.SchemeSetting

namespace Arithmetic2.MilnorWood.MatrixLinearNs110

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

private def matrix_card_exists_of_norm_lem {d n : ℕ} {y : Fin d → K} (A : MatrixLinearNs52 k y n) (t : K) :
    Fin A.M ⊕ Fin d ⊕ (Fin d × Fin d) ⊕ Fin A.N ⊕ Fin A.N ⊕ Fin A.N ⊕ (Fin A.N × Fin n) ⊕ Unit → K
  | .inl i => A.w i
  | .inr (.inl i) => y i
  | .inr (.inr (.inl p)) => (y p.1 - y p.2)⁻¹
  | .inr (.inr (.inr (.inl b))) => (A.σ b)⁻¹
  | .inr (.inr (.inr (.inr (.inl b)))) => A.convex_measure_eq_lem_7024 b
  | .inr (.inr (.inr (.inr (.inr (.inl b))))) => (A.convex_measure_eq_lem_7024 b)⁻¹
  | .inr (.inr (.inr (.inr (.inr (.inr (.inl p)))))) => (A.z p.1 p.2)⁻¹
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr _)))))) => t

private theorem artin_galois_mem_lem_1176 {d n : ℕ} {y : Fin d → K} (A : MatrixLinearNs52 k y n) (t : K) (R : Subalgebra k K)
    (h : ∀ i, matrix_card_exists_of_norm_lem A t i ∈ R) : A.MatrixLinearNs364 R ∧ t ∈ R :=
  ⟨⟨fun i => h (.inl i), fun i => ⟨h (.inr (.inl i)), fun j => h (.inr (.inr (.inl (i, j))))⟩,
    fun b => ⟨h (.inr (.inr (.inr (.inl b)))), h (.inr (.inr (.inr (.inr (.inl b))))),
      h (.inr (.inr (.inr (.inr (.inr (.inl b)))))), fun i => h (.inr (.inr (.inr (.inr (.inr (.inr (.inl (b, i))))))))⟩⟩,
    h (.inr (.inr (.inr (.inr (.inr (.inr (.inr ())))))))⟩

private theorem artin_galois_le_lem_1424 {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] {Y Y' V W L f s c : Γ} {e e' q : ℕ}
    (hY : 1 ≤ Y) (hq : e' ≤ q) (sumDef_264 : Y ^ (e * q) * f ≤ L ^ (e * q) * W ^ e) (hdom : s * W ≤ Y' ^ e')
    (hY' : Y' ≤ Y) (hV : V ≤ Y) : V ^ (e * (q - e')) * (f * s ^ e * c ^ (e * q)) ≤ (c * L) ^ (e * q) := by
  have h_mem_hyp_2608 : Y ^ (e * e') ≠ 0 := pow_ne_zero _ (ne_of_gt (lt_of_lt_of_le zero_lt_one hY))
  have hsplit : Y ^ (e * q) = Y ^ (e * (q - e')) * Y ^ (e * e') := by
    rw [← pow_add, ← Nat.mul_add, Nat.sub_add_cancel hq]
  have h1 : Y ^ (e * (q - e')) * (f * s ^ e) * Y ^ (e * e') ≤ L ^ (e * q) * Y ^ (e * e') := by
    calc Y ^ (e * (q - e')) * (f * s ^ e) * Y ^ (e * e') = Y ^ (e * q) * f * s ^ e := by
          rw [hsplit]; simp only [mul_comm, mul_left_comm, mul_assoc]
      _ ≤ L ^ (e * q) * W ^ e * s ^ e := mul_le_mul_left sumDef_264 _
      _ = L ^ (e * q) * (s * W) ^ e := by rw [mul_pow, mul_assoc, mul_comm (W ^ e)]
      _ ≤ L ^ (e * q) * (Y ^ e') ^ e := mul_le_mul_right (pow_le_pow_left' (hdom.trans (pow_le_pow_left' hY' _)) _) _
      _ = L ^ (e * q) * Y ^ (e * e') := by rw [← pow_mul, mul_comm e' e]
  have h2 : Y ^ (e * (q - e')) * (f * s ^ e) ≤ L ^ (e * q) := by
    simpa only [mul_inv_cancel_right₀ h_mem_hyp_2608] using mul_le_mul_left h1 (Y ^ (e * e'))⁻¹
  calc V ^ (e * (q - e')) * (f * s ^ e * c ^ (e * q)) ≤ Y ^ (e * (q - e')) * (f * s ^ e) * c ^ (e * q) := by
        rw [← mul_assoc]; exact mul_le_mul_left (mul_le_mul_left (pow_le_pow_left' hV _) _) _
    _ ≤ L ^ (e * q) * c ^ (e * q) := mul_le_mul_left h2 _
    _ = (c * L) ^ (e * q) := by rw [mul_pow, mul_comm]

private theorem artin_galois_le_lem_2584 (ε : ℝ) (hε : 0 < ε) (e e' : ℕ) :
    (1 - ε) * ((e * (e' * (⌈ε⁻¹⌉₊ + 1) + 1) : ℕ) : ℝ) ≤ ((e * (e' * (⌈ε⁻¹⌉₊ + 1) + 1 - e')) : ℕ) := by
  have hle : e' ≤ e' * (⌈ε⁻¹⌉₊ + 1) + 1 := by nlinarith
  have hceil : 1 ≤ ε * ⌈ε⁻¹⌉₊ := by
    calc (1 : ℝ) = ε * ε⁻¹ := (mul_inv_cancel₀ hε.ne').symm
      _ ≤ ε * ⌈ε⁻¹⌉₊ := mul_le_mul_of_nonneg_left (Nat.le_ceil _) hε.le
  push_cast [Nat.cast_sub hle]
  have he : (0 : ℝ) ≤ e := Nat.cast_nonneg e
  have matrix_linear_eq_zero_lem_1192 : (0 : ℝ) ≤ e' := Nat.cast_nonneg e'
  nlinarith [mul_nonneg he matrix_linear_eq_zero_lem_1192, mul_nonneg (mul_nonneg he matrix_linear_eq_zero_lem_1192) (sub_nonneg.2 hceil), mul_nonneg he hε.le]

theorem artin_galois_eq_lem_7636 : IsCoreArithmeticEqPred220 := by
  intro h_step_hyp_12012 h_eq_hyp_7470 h_step_hyp_46506 val_fld_6034 h_step_hyp_48474 h_step_hyp_5940 h_step_hyp_43142 h_step_hyp_15884 h_step_hyp_11222 formHeight h_step_hyp_58228 hPos k K _ _ _ _ n d D y hinj hy0 hy1 hfin ε hε
  have : CharZero k := (algebraMap k ℂ).charZero
  have halg : Algebra.IsAlgebraic (IntermediateField.adjoin k (range y)) K := Algebra.IsAlgebraic.of_finite _ _
  obtain ⟨b, hb⟩ := ((h_step_hyp_12012 k K n).2 D).1 (d + 2) y halg
  cases n with
  | zero =>
    have hk : Algebra.IsAlgebraic k K := hb.isEmpty_iff_isAlgebraic.mp inferInstance
    refine ⟨1, 1, 1, one_pos, by push_cast; linarith, one_ne_zero, fun O hO => ⟨Fin.elim0, fun _ i => i.elim0,
      fun a => ?_⟩⟩
    have hy : y a ∈ O := artin_galois_mem_lem_1300 O hO (hk.isAlgebraic (y a)).isIntegral
    simpa [matrixLinearDef_1496, Matrix.det_isEmpty] using O.valuation_le_one ⟨y a, hy⟩
  | succ n =>
    have matrix_linear_mem_lem_1702 : HasTrdeg k K (n + 1) := ⟨_, hb⟩
    have h_step_hyp_7706 : Nonempty (ArtinGaloisNs80 k K) := artin_galois_nonempty_lem_14 y
    obtain ⟨A⟩ := h_eq_hyp_7470 k K (n + 1) d y h_step_hyp_7706 matrix_linear_mem_lem_1702 hinj hy0 hy1
    obtain ⟨mvpoly_poly_card_le_lem_30, h_mvpoly_poly_mem_hyp_4⟩ := ((h_step_hyp_12012 k K (n + 1)).2 A.D).1 (d + 2) y halg
    have h_step_hyp_5298 : matrix_linear_eq_lem_128 A.D (y ∘ mvpoly_poly_card_le_lem_30) ≠ 0 := (((h_step_hyp_12012 k K (n + 1)).2 A.D).2.1 matrix_linear_mem_lem_1702 _).1 h_mvpoly_poly_mem_hyp_4
    obtain ⟨c, hc⟩ := h_step_hyp_46506 k K (n + 1) (d + 2) y A hinj
    obtain ⟨R, U, hU, hu⟩ := h_step_hyp_5940 k K _ (n + 1) A.polynomialRingsDef_44 A.D (matrix_card_exists_of_norm_lem A (matrix_linear_eq_lem_128 A.D (y ∘ mvpoly_poly_card_le_lem_30))⁻¹) h_step_hyp_7706 A.basis A.dual
    obtain ⟨h_step_hyp_20162, ht⟩ := artin_galois_mem_lem_1176 A _ R hu
    have h_step_hyp_41566 := h_step_hyp_11222 k K (n + 1) d c y A R U hinj hy0 hy1 hc h_step_hyp_20162 hU
    obtain ⟨N, matrix_det_ne_zero_of_lin_indep_lem_4, T, hcov, hdisc⟩ := h_step_hyp_15884 k K (n + 1) d c y A R U hinj hy0 hy1 hc h_step_hyp_20162 hU
    have h_eq_hyp_9272 := h_step_hyp_58228 (n + 1) d N c (PolynomialRingsNs1702 R) U (PolynomialRingsNs1702.suppCoeffDef y) (A.mvpolyPolyIdealDef U c) T _ _ hU.core_arithmetic_prop_lem_162 h_step_hyp_41566.1
      (h_step_hyp_41566.2 N matrix_det_ne_zero_of_lin_indep_lem_4 T hcov hdisc)
    have hindep := (h_step_hyp_43142 k K (n + 1) R U A.polynomialRingsDef_44 (y ∘ mvpoly_poly_card_le_lem_30) A.D hU (fun i => (h_step_hyp_20162.2.1 _).1) h_step_hyp_5298 ht).1
    obtain ⟨s, e', hs, hdom⟩ := val_fld_6034 k K d (n + 1 + 1) y (A.w ∘ A.o) hy1 halg
    have polynomial_rings_eq_lem_1442 : 0 < e' * (⌈ε⁻¹⌉₊ + 1) + 1 := Nat.succ_pos _
    have h_step_hyp_14030 : e' ≤ e' * (⌈ε⁻¹⌉₊ + 1) + 1 := by nlinarith
    have h_eq_hyp_3604 := hPos n d (PolynomialRingsNs1702 R) U (PolynomialRingsNs1702.suppCoeffDef y) (A.mvpolyPolyIdealDef U c) mvpoly_poly_card_le_lem_30 hU.core_arithmetic_prop_lem_162 hU.combinatorics_graph_ne_zero_of_cont_card_lem.isOpen h_step_hyp_41566.1 hindep
      h_eq_hyp_9272 ((e' * (⌈ε⁻¹⌉₊ + 1) + 1 : ℕ) : ℝ)⁻¹ (by positivity)
    obtain ⟨e, f, he, hf, sumDef_264⟩ := formHeight k K (n + 1) d c y A R U hinj hy0 hy1 hc h_step_hyp_20162 hU _ polynomial_rings_eq_lem_1442 h_eq_hyp_3604
    obtain ⟨cc, hcc, hlv⟩ := ((h_step_hyp_12012 k K (n + 1)).2 A.D).2.2 D
    refine ⟨e * (e' * (⌈ε⁻¹⌉₊ + 1) + 1), e * (e' * (⌈ε⁻¹⌉₊ + 1) + 1 - e'),
      f * s ^ e * cc ^ (e * (e' * (⌈ε⁻¹⌉₊ + 1) + 1)), Nat.mul_pos he polynomial_rings_eq_lem_1442, artin_galois_le_lem_2584 ε hε e e',
      mul_ne_zero (mul_ne_zero hf (pow_ne_zero _ hs)) (pow_ne_zero _ hcc), fun O hO => ?_⟩
    obtain ⟨matrix_linear_eq_lem_4104, polynomial_rings_eq_lem_496⟩ := hc.1 O hO
    obtain ⟨u, hu1, hu2⟩ := h_step_hyp_48474 k K (n + 1) d y (A.ring matrix_linear_eq_lem_4104 : Set K) (A.z matrix_linear_eq_lem_4104) (A.a matrix_linear_eq_lem_4104) A.D O hy0 (A.artin_galois_eq_lem_7100 matrix_linear_eq_lem_4104).2
      (fun x hx => polynomial_rings_eq_lem_496 x hx)
    refine ⟨u, hu1, fun a => ?_⟩
    obtain ⟨h_step_hyp_57842, -, hamax⟩ := Finset.exists_max_image Finset.univ (fun a => O.valuation (y a)) Finset.univ_nonempty
    obtain ⟨i, hi⟩ := sumDef_264 O matrix_linear_eq_lem_4104 polynomial_rings_eq_lem_496 h_step_hyp_57842
    obtain ⟨a', ha'⟩ := hdom i O hO
    have hY : 1 ≤ O.valuation (y h_step_hyp_57842) := by simpa [hy1] using hamax 1 (Finset.mem_univ _)
    rw [hlv u, map_mul, map_pow, map_mul, map_mul, map_pow, map_pow, map_mul]
    simp only [map_mul, map_pow] at hi ha'
    exact artin_galois_le_lem_1424 hY h_step_hyp_14030 (by rw [hu2]; exact hi) ha' (hamax a' (Finset.mem_univ _)) (hamax a (Finset.mem_univ _))

end Arithmetic2.MilnorWood.MatrixLinearNs110
