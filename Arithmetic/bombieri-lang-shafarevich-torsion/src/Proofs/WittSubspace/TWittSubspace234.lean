import Proofs.CoreArithmetic.CoreArithmeticNs2794MatrixLinearEq
import Proofs.PolynomialRings.PolynomialRingsNs410PolynomialRings94
import Proofs.ComplexAnalytic.PolynomialRingsNs410AbelianHeightsNs112
import Proofs.PolynomialRings.PolynomialRingsNs410SumProdEq
import Proofs.PolynomialRings.TMatrixLinearNs1270
import Proofs.WittSubspace.TAbelianHeightsNs22

namespace SchemesCurvesNs286.T

open CategoryTheory AlgebraicGeometry Matrix ArtinGaloisNs790 CoreArithmeticNs1168.K PolynomialRingsNs410 Filter Topology
variable {g : ℕ} {I : Type} [Fintype I] {Λ : AddSubgroup (Fin g → ℂ)}
  {R : Set (Fin g → ℂ) → ((Fin g → ℂ) → I → ℂ) → Prop} {Ω H N : Matrix (Fin g) (Fin g) ℂ}
  {s : Matrix (Fin g) (Fin g) ℤ} {M : AlgClosureLoc10} {e : AlgebraicNumbers →+* ℂ} {B : SchemesCurvesNs602 M} {w : B.X ⟶ B.X}
  {j : V (Fin g) →+ SchemesCurvesNs36.ArtinGaloisNs1088 B (e.comp (algebraMap M AlgebraicNumbers))} {σ : RingAut ℂ}
namespace SchemesCurvesNs448

section
open MvPolynomial PolynomialRingsNs458

theorem witt_subspace_prop_lem_234 {k : Type} [Field k] {r : ℕ} {e : ℚ → k} {θ : PolynomialRingsStruct384 (Fin g) → k} (h : PolynomialRingsNs1700 r e θ)
    (hr : 2 ≤ r) (h₀ : (r : k) ≠ 0) (hs : CombinatoricsGraphNs422 r θ) : MvpolyPolyWeightedHomogStruct8 r (polynomialRingsDef_1212 (r ^ 2) e θ) := by
  have abelianHeightsDef_526 : r ≠ 0 := by omega
  have m0 : r ^ 2 ≠ 0 := pow_ne_zero 2 abelianHeightsDef_526
  have h_mem_hyp_2272 : ∀ a (b : MatrixLinearNs1568 (Fin g) (r ^ 2)), polynomialRingsDef_1212 (r ^ 2) e θ a b = T e θ (r ^ 2 • a) (polynomialRingsDef_1072 b) :=
    fun _ _ => rfl
  have : NeZero (r ^ 2) := ⟨m0⟩
  have val_iff_lem_160 : ∀ x : Fin (r ^ 2), ((r ^ 2 : ℕ) : ℤ) ∣ ((-x : Fin _) : ℕ) + (x : ℕ) := fun x => by
    rw [Fin.val_neg]
    split_ifs with q
    · simp [q]
    · rw [Nat.cast_sub x.2.le, sub_add_cancel]
  have matrix_linear_eq_lem_8260 : ∀ b : MatrixLinearNs1568 (Fin g) (r ^ 2), -polynomialRingsDef_1072 (-b) - polynomialRingsDef_1072 b ∈ MatrixLinearNs2444 (Fin g) := fun b => by
    choose f hf using val_iff_lem_160
    have m1 : ((r ^ 2 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 m0
    have k : ∀ x : Fin (r ^ 2), -(((-x : Fin _) : ℕ) / ((r ^ 2 : ℕ) : ℚ)) - (x : ℕ) / (r ^ 2 : ℕ) =
        ((-f x : ℤ) : ℚ) := fun x => by
      have := congrArg (Int.cast : ℤ → ℚ) (hf x)
      rw [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_natCast, Int.cast_natCast] at this
      rw [Int.cast_neg]
      field_simp
      linear_combination -this
    exact polynomial_rings_iff_lem_140.2 ⟨(fun i => -f (b.1 i), fun i => -f (b.2 i)),
      Prod.ext (funext fun i => k _) (funext fun i => k _)⟩
  choose u u0 hu using fun b => polynomial_rings_exists_lem_826 h (matrix_linear_eq_lem_8260 b)
  have finrank_log_ne_zero_of_inf_place_lem : ∀ a (b : MatrixLinearNs1568 (Fin g) (r ^ 2)), T e θ (-(r ^ 2 • a)) (polynomialRingsDef_1072 b) =
      u (-b) * polynomialRingsDef_1212 (r ^ 2) e θ a (-b) := fun a b => by
    rw [h_mem_hyp_2272, ← hu, neg_neg, ← polynomial_rings_eq_lem_4930 h, neg_neg]
  obtain ⟨c, c1, c2⟩ := hs 0
  rw [zero_add] at c2
  have cd : Fintype.card (Unit ⊕ Unit ⊕ Fin r ⊕ Fin (r - 2)) = 2 * r := by simp; omega
  have matrixLinearDef_666 : ∀ B : PolynomialRingsStruct384 (Fin g), (r - 2) • B = r • B - 2 • B := fun B => by
    rw [eq_sub_iff_add_eq, ← add_smul, Nat.sub_add_cancel hr]
  refine ⟨fun a q => ?_, fun i j l => ?_⟩
  · obtain ⟨b, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := hs (r ^ 2 • a)
    obtain ⟨z, hz⟩ := polynomial_rings_iff_lem_140.1 (polynomial_rings_exists_lem_588 mvpoly_poly_eq_lem_1986)
    obtain ⟨i, h1, -⟩ := polynomial_rings_mem_lem_600 m0 hz
    obtain ⟨v, -, core_arithmetic_eq_lem_15176⟩ := polynomial_rings_exists_lem_826 h h1
    have := core_arithmetic_eq_lem_15176 (r ^ 2 • a)
    rw [← h_mem_hyp_2272, q, Pi.zero_apply, mul_zero] at this
    exact mul_ne_zero (convex_measure_ne_zero_lem_100 h _) polynomial_rings_eq_lem_4406 this
  · obtain ⟨b, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := hs (polynomialRingsDef_1072 i - polynomialRingsDef_1072 j + ∑ s, polynomialRingsDef_1072 (l s))
    let o : Fin r := ⟨0, by omega⟩
    let γ : Fin r → PolynomialRingsStruct384 (Fin g) := Function.update (fun _ => c) o (polynomialRingsDef_1072 i - polynomialRingsDef_1072 j + ∑ s, polynomialRingsDef_1072 (l s) + b)
    have g1 : ∏ s, θ (γ s) ≠ 0 := Finset.prod_ne_zero_iff.2 fun s _ => by
      rcases eq_or_ne s o with rfl | q
      · simpa [γ] using polynomial_rings_eq_lem_4406
      · simpa [γ, q] using c2
    obtain ⟨κ, ι, H⟩ := core_arithmetic_prop_of_sum_lem_62 h abelianHeightsDef_526 h₀ cd
      (Sum.elim (fun _ => polynomialRingsDef_1072 j) (Sum.elim (fun _ => -polynomialRingsDef_1072 i) (Sum.elim γ fun s => -polynomialRingsDef_1072 (l s))))
      (by
        rintro (_ | _ | s | s)
        · exact polynomial_rings_ne_zero_lem_242 m0 j
        · exact smul_neg (r ^ 2) (polynomialRingsDef_1072 i) ▸ neg_mem (polynomial_rings_ne_zero_lem_242 m0 i)
        · rcases eq_or_ne s o with rfl | q
          · change r ^ 2 • γ o ∈ _
            rw [show γ o = _ from Function.update_self .., smul_add, smul_add, smul_sub,
              Finset.smul_sum]
            exact add_mem (add_mem (sub_mem (polynomial_rings_ne_zero_lem_242 m0 i) (polynomial_rings_ne_zero_lem_242 m0 j))
              (sum_mem fun s _ => polynomial_rings_ne_zero_lem_242 m0 _)) (polynomial_rings_exists_lem_588 mvpoly_poly_eq_lem_1986)
          · change r ^ 2 • γ s ∈ _
            rw [show γ s = c from Function.update_of_ne q ..]
            exact polynomial_rings_exists_lem_588 c1
        · exact smul_neg (r ^ 2) (polynomialRingsDef_1072 (l s)) ▸ neg_mem (polynomial_rings_ne_zero_lem_242 m0 _))
      (by
        convert add_mem mvpoly_poly_eq_lem_1986 (nsmul_mem c1 (Finset.univ \ {o}).card) using 1
        simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, γ,
          Finset.sum_update_of_mem (Finset.mem_univ o), Finset.sum_const, Finset.sum_neg_distrib,
          Finset.card_univ, Fintype.card_unit]
        module)
    refine ⟨∑ b, C ((∏ s, θ (γ s))⁻¹ * κ b * u (-ι b (.inr (.inl ()))) *
      ∏ s, θ (polynomialRingsDef_1072 (ι b (.inr (.inr (.inr s)))))) * (X (.inl (ι b (.inl ()))) *
      X (.inl (-ι b (.inr (.inl ())))) * ∏ s, X (.inr (ι b (.inr (.inr (.inl s)))))), ?_,
      fun a b => ?_⟩
    · refine IsWeightedHomogeneous.sum _ _ _ fun b _ => IsWeightedHomogeneous.C_mul ?_ _
      rw [show ((2, r) : ℕ × ℕ) = (1, 0) + (1, 0) + ∑ _ : Fin r, (0, 1) by simp]
      exact ((isWeightedHomogeneous_X k _ _).mul (isWeightedHomogeneous_X k _ _)).mul
        (IsWeightedHomogeneous.prod _ _ (fun _ => ((0, 1) : ℕ × ℕ))
          fun s _ => isWeightedHomogeneous_X k _ _)
    · have := H (Sum.elim (fun _ => r ^ 2 • (a - b)) (Sum.elim (fun _ => -(r ^ 2 • (a + b)))
        (Sum.elim 0 fun _ => -(r ^ 2 • b)))) (-(r ^ 2 • b)) (by
          simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Finset.sum_const,
          Finset.card_univ, Fintype.card_unit, Fintype.card_fin, Pi.zero_apply, matrixLinearDef_666]
          module)
      simp only [Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, Fintype.prod_unique, polynomial_rings_eq_lem_4930 h,
        Pi.zero_apply, core_arithmetic_eq_lem_32 h, sub_self, zero_sub, neg_neg,
        show r ^ 2 • (a - b) - -(r ^ 2 • b) = r ^ 2 • a by module,
        show -(r ^ 2 • (a + b)) - -(r ^ 2 • b) = -(r ^ 2 • a) by module, finrank_log_ne_zero_of_inf_place_lem, ← h_mem_hyp_2272] at this
      simp only [map_sum, map_mul, map_prod, eval_C, eval_X, Sum.elim_inl, Sum.elim_inr]
      refine mul_left_cancel₀ g1 (Eq.trans ?_ (this.symm.trans (by ring)))
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      field_simp

end

open PolynomialRingsNs1402

theorem witt_subspace_eq_lem_2528 (m : ℕ) (a : PolynomialRingsStruct384 (Fin g)) :
    polynomialRingsDef_1212 m (fun t => ex t) (fun a => CoreArithmeticNs1748 Ω (linear_recurrence_eq_of_computable_lem a)) a = suppCoeffDef m Ω (linear_recurrence_eq_of_computable_lem a) := by
  funext b
  simp only [polynomialRingsDef_1212, CoreArithmeticNs1168.K.suppCoeffDef, mvpoly_poly_eq_lem_4]
  congr 2
  · simp [IsMatrixSumEqPred2, sym, polynomialRingsDef_1072, IsConvexMeasureExistsPred2, linear_recurrence_eq_of_computable_lem, dotProduct]
  · ext <;> simp [linear_recurrence_eq_of_computable_lem, polynomialRingsDef_1072, IsConvexMeasureExistsPred2]

theorem schemes_curves_iff_lem_202 {a : V (Fin g)} : a ∈ CoreArithmeticNs1946 g ↔ ∃ l, a = polynomial_rings_ne_zero_of_matrix_abs_lem l := by
  refine ⟨fun h => ?_, fun ⟨l, e⟩ => AddSubgroup.subset_closure ⟨l, e.symm⟩⟩
  induction h using AddSubgroup.closure_induction with
  | mem x hx => exact hx.imp fun _ => Eq.symm
  | zero => exact ⟨0, matrix_linear_eq_zero_lem_854.symm⟩
  | add x y _ _ p q =>
    obtain ⟨l, rfl⟩ := p
    obtain ⟨l', rfl⟩ := q
    exact ⟨_, (matrix_linear_lt_lem_124 l l').symm⟩
  | neg x _ p =>
    obtain ⟨l, rfl⟩ := p
    exact ⟨-l, by ext <;> simp [polynomial_rings_ne_zero_of_matrix_abs_lem]⟩

theorem inj (h : MatrixLinearNs1282 Ω) {a a' : V (Fin g)} {c : ℂ} (k : suppCoeffDef 4 Ω a = c • suppCoeffDef 4 Ω a') :
    ∃ l, a = a' + polynomial_rings_ne_zero_of_matrix_abs_lem l := by
  have k₁ : ∀ x, mvpoly_poly_eq_lem_4 1 ((4 : ℝ)⁻¹ • polynomial_rings_ne_zero_of_matrix_abs_lem x) (CoreArithmeticNs1748 Ω) ((4 : ℝ) • a) =
      c * mvpoly_poly_eq_lem_4 1 ((4 : ℝ)⁻¹ • polynomial_rings_ne_zero_of_matrix_abs_lem x) (CoreArithmeticNs1748 Ω) ((4 : ℝ) • a') := fun x => by
    obtain ⟨r, hr⟩ := zmodZmodDef (m := 4) x
    obtain ⟨l, hl⟩ := hr 0
    rw [show PolynomialRingsNs1402.up (0 : MatrixLinearNs1568 (Fin g) 4) = 0 from rfl, zero_add, zero_add] at hl
    have e := core_arithmetic_eq_of_matrix_lem_796 1 (IsConvexMeasureExistsPred2 r) (polynomial_rings_ne_zero_of_matrix_abs_lem l) (CoreArithmeticNs1748 Ω)
    rw [h.complex_analytic_eq_lem_544, sum_mem_lem_46, show IsConvexMeasureExistsPred2 r + polynomial_rings_ne_zero_of_matrix_abs_lem l = (4 : ℝ)⁻¹ • polynomial_rings_ne_zero_of_matrix_abs_lem x by
      rw [hl, matrix_linear_lt_lem_124, matrix_linear_eq_zero_lem_1018, smul_add, Int.cast_natCast, witt_eq_of_prime_lem_20]; simp [smul_smul]] at e
    have e1 := congrFun e ((4 : ℝ) • a)
    have e2 := congrFun e ((4 : ℝ) • a')
    have matrix_linear_eq_lem_9940 : mvpoly_poly_eq_lem_4 1 (IsConvexMeasureExistsPred2 r) (CoreArithmeticNs1748 Ω) ((4 : ℝ) • a) = c * mvpoly_poly_eq_lem_4 1 (IsConvexMeasureExistsPred2 r) (CoreArithmeticNs1748 Ω) ((4 : ℝ) • a') := congrFun k r
    simp only [Pi.smul_apply, smul_eq_mul] at e1 e2
    refine mul_left_cancel₀ (torus_fourier_ne_zero_lem_4 _) (e1.symm.trans ?_)
    rw [mul_left_comm, ← e2, matrix_linear_eq_lem_9940, mul_left_comm]
  have k₂ : ∀ x a i, suppCoeffDef 2 Ω ((2 : ℝ) • a + (8 : ℝ)⁻¹ • polynomial_rings_ne_zero_of_matrix_abs_lem x) i =
      ex (sym (IsConvexMeasureExistsPred2 i) ((4 : ℝ)⁻¹ • polynomial_rings_ne_zero_of_matrix_abs_lem x) : ℝ) * ex (-sym (polynomial_rings_ne_zero_of_matrix_abs_lem x) a : ℝ) *
        mvpoly_poly_eq_lem_4 1 ((4 : ℝ)⁻¹ • polynomial_rings_ne_zero_of_matrix_abs_lem (x + (2 : ℤ) • PolynomialRingsNs1402.up i)) (CoreArithmeticNs1748 Ω) ((4 : ℝ) • a) := fun x a i => by
    rw [CoreArithmeticNs1168.K.suppCoeffDef, mvpoly_poly_eq_lem_4, mvpoly_poly_eq_lem_4, witt_eq_of_prime_lem_20, matrix_linear_lt_lem_124, matrix_linear_eq_zero_lem_1018, ← mul_assoc, ← artin_galois_eq_lem_10166, ← artin_galois_eq_lem_10166]
    congr 2
    · simp only [smul_add, smul_smul, matrix_linear_eq_lem_10454, matrix_linear_eq_lem_9632, matrix_linear_eq_lem_5380, matrix_linear_eq_lem_7888]
      push_cast
      ring
    · push_cast
      module
  have k₃ : ∀ x, ex (sym (polynomial_rings_ne_zero_of_matrix_abs_lem x) a : ℝ) • suppCoeffDef 2 Ω ((2 : ℝ) • a + (8 : ℝ)⁻¹ • polynomial_rings_ne_zero_of_matrix_abs_lem x) =
      (c * ex (sym (polynomial_rings_ne_zero_of_matrix_abs_lem x) a' : ℝ)) • suppCoeffDef 2 Ω ((2 : ℝ) • a' + (8 : ℝ)⁻¹ • polynomial_rings_ne_zero_of_matrix_abs_lem x) := fun x => by
    have z : ∀ t : ℝ, ex t * ex (-t : ℝ) = 1 := fun t => by rw [← artin_galois_eq_lem_10166]; simp [torus_fourier_ne_zero_lem]
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, k₂, k₁]
    linear_combination (ex (sym (IsConvexMeasureExistsPred2 i) ((4 : ℝ)⁻¹ • polynomial_rings_ne_zero_of_matrix_abs_lem x) : ℝ) * c *
      mvpoly_poly_eq_lem_4 1 ((4 : ℝ)⁻¹ • polynomial_rings_ne_zero_of_matrix_abs_lem (x + (2 : ℤ) • PolynomialRingsNs1402.up i)) (CoreArithmeticNs1748 Ω) ((4 : ℝ) • a')) *
        (z (sym (polynomial_rings_ne_zero_of_matrix_abs_lem x) a) - z (sym (polynomial_rings_ne_zero_of_matrix_abs_lem x) a'))
  obtain ⟨l, hl⟩ := h.complex_analytic_exists_lem ((eq_inv_smul_iff₀ (torus_fourier_ne_zero_lem_4 _)).2 (k₃ 0) |>.trans (smul_smul _ _ _))
  rw [matrix_linear_eq_zero_lem_854, smul_zero, add_zero, add_zero] at hl
  obtain rfl : a = a' + (2 : ℝ)⁻¹ • polynomial_rings_ne_zero_of_matrix_abs_lem l := by
    rw [← inv_smul_smul₀ (two_ne_zero (α := ℝ)) a, hl]
    module
  have k₄ : ∀ x, ex (sym (polynomial_rings_ne_zero_of_matrix_abs_lem x) a' : ℝ) * ex (8 * sym a' (polynomial_rings_ne_zero_of_matrix_abs_lem l) : ℝ) *
      ex (sym (polynomial_rings_ne_zero_of_matrix_abs_lem x) (polynomial_rings_ne_zero_of_matrix_abs_lem l) : ℝ) = c * ex (sym (polynomial_rings_ne_zero_of_matrix_abs_lem x) a' : ℝ) := fun x => by
    have := k₃ x
    rw [hl, add_right_comm, h.complex_analytic_eq_lem_546 even_two, smul_smul] at this
    refine Eq.trans ?_ (smul_left_injective ℂ (h.abelian_heights_ne_zero_lem_360 even_two two_ne_zero _) this)
    simp only [← artin_galois_eq_lem_10166, matrix_linear_eq_lem_10454, matrix_linear_eq_lem_9632, matrix_linear_eq_lem_5380, matrix_linear_eq_lem_7888]
    congr 1
    push_cast
    ring
  have h_le_hyp_6352 : ∀ x : (Fin g → ℤ) × (Fin g → ℤ), ∃ z : ℤ, x.1 ⬝ᵥ l.2 - x.2 ⬝ᵥ l.1 = 2 * z := fun x => by
    have e0 := k₄ 0
    have e1 := k₄ x
    simp only [matrix_linear_eq_zero_lem_854, show ∀ y : V (Fin g), sym 0 y = 0 by simp [sym], Complex.ofReal_zero, torus_fourier_ne_zero_lem,
      mul_one, one_mul] at e0
    rw [← e0, mul_comm (ex _), mul_eq_left₀ (mul_ne_zero (torus_fourier_ne_zero_lem_4 _) (torus_fourier_ne_zero_lem_4 _))] at e1
    obtain ⟨z, hz⟩ := complex_analytic_eq_lem_458 (r := sym (polynomial_rings_ne_zero_of_matrix_abs_lem x) (polynomial_rings_ne_zero_of_matrix_abs_lem l) / 2) (by rw [mul_div_cancel₀ _ two_ne_zero, e1])
    rw [matrix_linear_eq_lem_4696, div_eq_iff two_ne_zero, mul_comm] at hz
    exact ⟨z, by exact_mod_cast hz⟩
  choose p hp using fun i => h_le_hyp_6352 (0, -Pi.single i 1)
  choose q hq using fun i => h_le_hyp_6352 (Pi.single i 1, 0)
  refine ⟨(p, q), congrArg _ ?_⟩
  simp only [zero_dotProduct, neg_dotProduct, single_dotProduct, one_mul, zero_sub, neg_neg,
    sub_zero] at hp hq
  ext i <;> simp [polynomial_rings_ne_zero_of_matrix_abs_lem, hp, hq]

end SchemesCurvesNs448

open SchemesCurvesNs448

theorem witt_subspace_eq_lem_3548 (h : MatrixLinearNs1282 Ω) : MvpolyPolyWeightedHomogStruct8 2 (suppCoeffDef 4 Ω) := by
  refine ⟨h.abelian_heights_ne_zero_lem_360 (by decide) four_ne_zero, fun i i' l => ?_⟩
  obtain ⟨P, p1, p2⟩ := (witt_subspace_prop_lem_234 (polynomial_rings_eq_lem_4538 h two_ne_zero) le_rfl two_ne_zero fun a => by
    obtain ⟨b, hb⟩ := Function.ne_iff.1 (h.abelian_heights_ne_zero_lem_360 even_two two_ne_zero (linear_recurrence_eq_of_computable_lem ((2 : ℚ)⁻¹ • a)))
    rw [← witt_subspace_eq_lem_2528, polynomialRingsDef_1212, ← Nat.cast_smul_eq_nsmul ℚ, Nat.cast_ofNat, smul_inv_smul₀ two_ne_zero] at hb
    exact ⟨_, PolynomialRingsNs458.polynomial_rings_ne_zero_lem_242 two_ne_zero b, right_ne_zero_of_mul hb⟩).law i i' l
  have c : ∀ b, Continuous fun a => suppCoeffDef 4 Ω a b := fun b =>
    (h.artin_galois_prop_lem_1672.mvpoly_poly_eq_lem_4 h _).cont_eq_lem_16.comp (continuous_const_smul _)
  refine ⟨P, p1, fun a b => (abs_eq_lem_938.prod abs_eq_lem_938).induction (P := fun x : V _ × V _ =>
    MvPolynomial.eval (Sum.elim (suppCoeffDef 4 Ω x.1) (suppCoeffDef 4 Ω x.2)) P =
      suppCoeffDef 4 Ω (x.1 + x.2) i * suppCoeffDef 4 Ω (x.1 - x.2) i' * ∏ t, suppCoeffDef 4 Ω x.2 (l t)) ?_
    (isClosed_eq ((MvPolynomial.continuous_eval P).comp (continuous_pi ?_)) ?_) (a, b)⟩
  · rintro ⟨x, y⟩ ⟨hx, hy⟩
    obtain ⟨x, rfl⟩ := CoreArithmeticNs2794.core_arithmetic_exists_lem_1158 hx
    obtain ⟨y, rfl⟩ := CoreArithmeticNs2794.core_arithmetic_exists_lem_1158 hy
    have := p2 x y
    simp only [witt_subspace_eq_lem_2528] at this
    rwa [show linear_recurrence_eq_of_computable_lem (x + y) = linear_recurrence_eq_of_computable_lem x + linear_recurrence_eq_of_computable_lem y by ext <;> simp [linear_recurrence_eq_of_computable_lem],
      show linear_recurrence_eq_of_computable_lem (x - y) = linear_recurrence_eq_of_computable_lem x - linear_recurrence_eq_of_computable_lem y by ext <;> simp [linear_recurrence_eq_of_computable_lem]] at this
  · rintro (s | s)
    exacts [(c s).comp continuous_fst, (c s).comp continuous_snd]
  · exact (((c i).comp (continuous_fst.add continuous_snd)).mul ((c i').comp
      (continuous_fst.sub continuous_snd))).mul (continuous_finsetProd _ fun t _ =>
        (c _).comp continuous_snd)

theorem witt_subspace_iff_lem_84 (h : MatrixLinearNs1282 Ω) : ∃ Λ, (∀ a, convex_measure_exists_lem_240 Ω a ∈ Λ ↔ a ∈ CoreArithmeticNs1946 g) ∧
    WittSubspaceNs580 (RingHom.id ℂ) Λ (abelianHeightsDef_556 4 Ω) := by
  obtain ⟨P, hP⟩ := h.polynomial_rings_prop_lem_1754
  obtain ⟨K, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := compact_norm_exists_lem_6 (n := Fin g)
  have polynomial_rings_prop_lem_664 : ∀ m, Differentiable ℂ (abelianHeightsDef_556 m Ω) := fun m => differentiableOn_univ.1
    (analytic_eq_of_diff_on_diff_lem_10 (Ω := fun _ => Ω) (z := fun z => z) isOpen_univ (fun _ _ => differentiableOn_const _)
      differentiableOn_id (fun _ _ => h) m).differentiableOn
  have mem : ∀ a, P a ∈ (CoreArithmeticNs1946 g).map (P : V (Fin g) →+ Fin g → ℂ) ↔ a ∈ CoreArithmeticNs1946 g := fun a =>
    AddSubgroup.mem_map_iff_mem (f := (P : V (Fin g) →+ Fin g → ℂ)) P.injective
  refine ⟨_, fun a => hP ▸ mem a, polynomial_rings_prop_lem_664 4, fun z => ?_, fun z w => ?_, fun z t c k => ?_,
    ⟨P '' K, linear_recurrence_eq_lem_486.image P.continuous, fun z => ?_⟩, fun z _ _ _ => ⟨1, _, (one_smul _ _).symm⟩⟩
  · obtain ⟨a, rfl⟩ := P.surjective z
    rw [hP, complex_analytic_eq_lem_820 h]
    exact smul_ne_zero (inv_ne_zero (matrix_linear_ne_zero_lem_362 _)) (h.abelian_heights_ne_zero_lem_360 (by decide) four_ne_zero a)
  · obtain ⟨a, rfl⟩ := P.surjective z
    obtain ⟨b, rfl⟩ := P.surjective w
    rw [← map_sub, mem, schemes_curves_iff_lem_202, hP]
    refine ⟨fun ⟨c, k⟩ => ?_, fun ⟨l, k⟩ => ?_⟩
    · obtain ⟨l, rfl⟩ := inj h (a := a) (a' := b) (by
        rw [h.complex_analytic_eq_lem_190, k, complex_analytic_eq_lem_820 h, smul_smul, smul_smul])
      exact ⟨l, add_sub_cancel_left _ _⟩
    · exact ⟨_, by rw [eq_add_of_sub_eq' k, complex_analytic_eq_lem_820 h, h.complex_analytic_eq_lem_546 (by decide), h.complex_analytic_eq_lem_190, smul_smul,
        smul_smul]⟩
  · let d : Fin 2 → Fin 4 := ![0, 2]
    let D : MatrixLinearNs1568 (Fin g) 2 → MatrixLinearNs1568 (Fin g) 4 := fun b => (fun i => d (b.1 i), fun i => d (b.2 i))
    have e0 : ∀ x, ((d x : ℕ) : ℝ) / (4 : ℕ) = (x : ℕ) / (2 : ℕ) := fun x => by
      fin_cases x <;> norm_num [d]
    have e1 : ∀ b, IsConvexMeasureExistsPred2 (D b) = IsConvexMeasureExistsPred2 b := fun b => Prod.ext (funext fun i => e0 _) (funext fun i => e0 _)
    have e2 : ∀ z, abelianHeightsDef_556 2 Ω ((2 : ℂ) • z) = fun b => abelianHeightsDef_556 4 Ω z (D b) := fun z => funext fun b => by
      simp only [abelianHeightsDef_556, e1, smul_smul]
      norm_num
    have d1 := ((polynomial_rings_prop_lem_664 2 ((2 : ℂ) • z)).hasFDerivAt.comp z ((hasFDerivAt_id z).const_smul (2 : ℂ))).unique
      (funext e2 ▸ hasFDerivAt_pi.2 fun b => hasFDerivAt_pi'.1 (polynomial_rings_prop_lem_664 4 z).hasFDerivAt (D b) :
        HasFDerivAt (fun z => abelianHeightsDef_556 2 Ω ((2 : ℂ) • z)) _ z)
    refine (smul_eq_zero.1 (h.complex_analytic_eq_zero_of_deriv_lem (z := (2 : ℂ) • z) (t := (2 : ℂ) • t) (c := c)
      ((DFunLike.congr_fun d1 t).trans ?_))).resolve_left two_ne_zero
    rw [e2]
    exact funext fun b => congrFun k (D b)
  · obtain ⟨a, rfl⟩ := P.surjective z
    obtain ⟨x, hx, l, rfl⟩ := linear_recurrence_eq_lem_500 a
    exact ⟨_, ⟨x, hx, rfl⟩, by rw [← map_sub, mem, add_sub_cancel_left]; exact schemes_curves_iff_lem_202.2 ⟨l, rfl⟩⟩

end SchemesCurvesNs286.T
