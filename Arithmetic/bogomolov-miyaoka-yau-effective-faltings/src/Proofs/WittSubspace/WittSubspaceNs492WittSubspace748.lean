import Proofs.WittSubspace.WittSubspaceNs492SubmoduleEqPred10
import Proofs.SchemesCurves.ArtinGaloisNs2366SchemesCurvesEventually
import Proofs.ComplexAnalytic.TorusFourierNs22MvpolyPolyNorm
import Proofs.SchemesCurves.TorusFourierNs22SumProdEq

section
open ExplicitBounds.AbelianVariety ExplicitBounds.PolynomialRingsNs24 ExplicitBounds.ArtinGaloisNs2366 ExplicitBounds.TorusFourierNs22
namespace ExplicitBounds.WittSubspaceNs492

open CategoryTheory AlgebraicGeometry Matrix Filter Topology
variable {g : ℕ} {I : Type} [Fintype I] {Λ : AddSubgroup (Fin g → ℂ)}
  {R : Set (Fin g → ℂ) → ((Fin g → ℂ) → I → ℂ) → Prop} {Ω H N : Matrix (Fin g) (Fin g) ℂ}
  {s : Matrix (Fin g) (Fin g) ℤ} {M : artinGaloisDef_1604} {e : artinGaloisDef_782 →+* ℂ} {B : SchemesCurvesPointsNs M}
    {w : B.X ⟶ B.X}
  {j : MatrixStruct42 (Fin g) →+ SchemesCurvesPointsNs2 B (e.comp (algebraMap M artinGaloisDef_782))} {σ : RingAut ℂ}
section
section
open MvPolynomial

theorem witt_subspace_prop_lem_748 {k : Type} [Field k] {r : ℕ} {e : ℚ → k} {θ : WittSubspaceStruct296 (Fin g) →
    k} (h : ArtinGaloisNs1016 r e θ)
    (hr : 2 ≤ r) (h₀ : (r : k) ≠ 0) (hs : IsWittSubspaceExistsPred124 r θ) :
      WittSubspaceStruct80 r (wittSubspaceDef_944 (r ^ 2) e θ) := by
  have abelianHeightsDef_526 : r ≠ 0 := by omega
  have m0 : r ^ 2 ≠ 0 := pow_ne_zero 2 abelianHeightsDef_526
  have h_mem_hyp_2272 : ∀ a (b : CoreArithmeticStruct10 (Fin g) (r ^ 2)), wittSubspaceDef_944 (r ^ 2) e θ a b = matrixLinearDef_910 e θ
    (r ^ 2 • a) (wittSubspaceDef_624 b) :=
    fun _ _ => rfl
  have : NeZero (r ^ 2) := ⟨m0⟩
  have val_iff_lem_160 : ∀ x : Fin (r ^ 2), ((r ^ 2 : ℕ) : ℤ) ∣ ((-x : Fin _) : ℕ) + (x : ℕ) := fun x => by
    rw [Fin.val_neg]
    split_ifs with q
    · simp [q]
    · rw [Nat.cast_sub x.2.le, sub_add_cancel]
  have matrix_linear_eq_lem_8260 : ∀ b : CoreArithmeticStruct10 (Fin g) (r ^ 2),
    -wittSubspaceDef_624 (-b) - wittSubspaceDef_624 b ∈ submoduleMatrixPrimeDef (Fin g) := fun b => by
    choose f hf using val_iff_lem_160
    have m1 : ((r ^ 2 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 m0
    have k : ∀ x : Fin (r ^ 2), -(((-x : Fin _) : ℕ) / ((r ^ 2 : ℕ) : ℚ)) - (x : ℕ) / (r ^ 2 : ℕ) =
        ((-f x : ℤ) : ℚ) := fun x => by
      have := congrArg (Int.cast : ℤ → ℚ) (hf x)
      rw [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_natCast, Int.cast_natCast] at this
      rw [Int.cast_neg]
      field_simp
      linear_combination -this
    exact matrix_linear_iff_lem_1168.2 ⟨(fun i => -f (b.1 i), fun i => -f (b.2 i)),
      Prod.ext (funext fun i => k _) (funext fun i => k _)⟩
  choose u u0 hu using fun b => matrix_linear_exists_lem_1304 h (matrix_linear_eq_lem_8260 b)
  have finrank_log_ne_zero_of_inf_place_lem : ∀ a (b : CoreArithmeticStruct10 (Fin g) (r ^ 2)),
    matrixLinearDef_910 e θ (-(r ^ 2 • a)) (wittSubspaceDef_624 b) =
      u (-b) * wittSubspaceDef_944 (r ^ 2) e θ a (-b) := fun a b => by
    rw [h_mem_hyp_2272, ← hu, neg_neg, ← matrix_linear_eq_lem_4636 h, neg_neg]
  obtain ⟨c, c1, c2⟩ := hs 0
  rw [zero_add] at c2
  have cd : Fintype.card (Unit ⊕ Unit ⊕ Fin r ⊕ Fin (r - 2)) = 2 * r := by simp; omega
  have matrixLinearDef_666 : ∀ B : WittSubspaceStruct296 (Fin g), (r - 2) • B = r • B - 2 • B := fun B => by
    rw [eq_sub_iff_add_eq, ← add_smul, Nat.sub_add_cancel hr]
  refine ⟨fun a q => ?_, fun i j l => ?_⟩
  · obtain ⟨b, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := hs (r ^ 2 • a)
    obtain ⟨z, hz⟩ := matrix_linear_iff_lem_1168.1 (matrix_linear_mem_lem_1838 mvpoly_poly_eq_lem_1986)
    obtain ⟨i, h1, -⟩ := matrix_linear_mem_lem_2218 m0 hz
    obtain ⟨v, -, core_arithmetic_eq_lem_15176⟩ := matrix_linear_exists_lem_1304 h h1
    have := core_arithmetic_eq_lem_15176 (r ^ 2 • a)
    rw [← h_mem_hyp_2272, q, Pi.zero_apply, mul_zero] at this
    exact mul_ne_zero (sum_prod_ne_zero_lem_4 h _) polynomial_rings_eq_lem_4406 this
  · obtain ⟨b, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ :=
      hs (wittSubspaceDef_624 i - wittSubspaceDef_624 j + ∑ s, wittSubspaceDef_624 (l s))
    let o : Fin r := ⟨0, by omega⟩
    let γ : Fin r → WittSubspaceStruct296 (Fin g) :=
      Function.update (fun _ => c) o (wittSubspaceDef_624 i - wittSubspaceDef_624 j + ∑ s,
      wittSubspaceDef_624 (l s) + b)
    have g1 : ∏ s, θ (γ s) ≠ 0 := Finset.prod_ne_zero_iff.2 fun s _ => by
      rcases eq_or_ne s o with rfl | q
      · simpa [γ] using polynomial_rings_eq_lem_4406
      · simpa [γ, q] using c2
    obtain ⟨κ, ι, H⟩ := sum_prod_exists_of_card_lem h abelianHeightsDef_526 h₀ cd
      (Sum.elim (fun _ => wittSubspaceDef_624 j) (Sum.elim (fun _ =>
        -wittSubspaceDef_624 i) (Sum.elim γ fun s => -wittSubspaceDef_624 (l s))))
      (by
        rintro (_ | _ | s | s)
        · exact matrix_linear_mem_lem_1900 m0 j
        · exact smul_neg (r ^ 2) (wittSubspaceDef_624 i) ▸ neg_mem
            (matrix_linear_mem_lem_1900 m0 i)
        · rcases eq_or_ne s o with rfl | q
          · change r ^ 2 • γ o ∈ _
            rw [show γ o = _ from Function.update_self .., smul_add, smul_add, smul_sub,
              Finset.smul_sum]
            exact add_mem (add_mem (sub_mem (matrix_linear_mem_lem_1900 m0 i)
              (matrix_linear_mem_lem_1900 m0 j))
              (sum_mem fun s _ => matrix_linear_mem_lem_1900 m0 _))
                (matrix_linear_mem_lem_1838 mvpoly_poly_eq_lem_1986)
          · change r ^ 2 • γ s ∈ _
            rw [show γ s = c from Function.update_of_ne q ..]
            exact matrix_linear_mem_lem_1838 c1
        · exact smul_neg (r ^ 2) (wittSubspaceDef_624 (l s)) ▸ neg_mem
            (matrix_linear_mem_lem_1900 m0 _))
      (by
        convert add_mem mvpoly_poly_eq_lem_1986 (nsmul_mem c1 (Finset.univ \ {o}).card) using 1
        simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, γ,
          Finset.sum_update_of_mem (Finset.mem_univ o), Finset.sum_const, Finset.sum_neg_distrib,
          Finset.card_univ, Fintype.card_unit]
        module)
    refine ⟨∑ b, C ((∏ s, θ (γ s))⁻¹ * κ b * u (-ι b (.inr (.inl ()))) *
      ∏ s, θ (wittSubspaceDef_624 (ι b (.inr (.inr (.inr s)))))) * (X (.inl (ι b (.inl ()))) *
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
      simp only [Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, Fintype.prod_unique,
        matrix_linear_eq_lem_4636 h,
        Pi.zero_apply, matrix_linear_exists_lem_340 h, sub_self, zero_sub, neg_neg,
        show r ^ 2 • (a - b) - -(r ^ 2 • b) = r ^ 2 • a by module,
        show -(r ^ 2 • (a + b)) - -(r ^ 2 • b) = -(r ^ 2 • a) by module, finrank_log_ne_zero_of_inf_place_lem, ← h_mem_hyp_2272] at this
      simp only [map_sum, map_mul, map_prod, eval_C, eval_X, Sum.elim_inl, Sum.elim_inr]
      refine mul_left_cancel₀ g1 (Eq.trans ?_ (this.symm.trans (by ring)))
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      field_simp

end

theorem witt_subspace_eq_lem_1398 (m : ℕ) (a : WittSubspaceStruct296 (Fin g)) :
    wittSubspaceDef_944 m (fun t => wittSubspaceDef_304 t) (fun a =>
      matrixDef_518 Ω (wittSubspaceDef_998 a)) a = combinatoricsGraphDef_348 m Ω (wittSubspaceDef_998 a) := by
  funext b
  simp only [wittSubspaceDef_944, combinatoricsGraphDef_348, complex_analytic_prop_lem_48]
  congr 2
  · simp [wittSubspaceDef_194, wittSubspaceDef_82, wittSubspaceDef_624, matrixDef_680, wittSubspaceDef_998,
      dotProduct]
  · ext <;> simp [wittSubspaceDef_998, wittSubspaceDef_624, matrixDef_680]

theorem witt_subspace_iff_lem_134 {a : MatrixStruct42 (Fin g)} :
    a ∈ wittSubspaceDef_940 g ↔ ∃ l, a = wittSubspaceDef_170 l := by
  refine ⟨fun h => ?_, fun ⟨l, e⟩ => AddSubgroup.subset_closure ⟨l, e.symm⟩⟩
  induction h using AddSubgroup.closure_induction with
  | mem x hx => exact hx.imp fun _ => Eq.symm
  | zero => exact ⟨0, core_arithmetic_eq_zero_lem_726.symm⟩
  | add x y _ _ p q =>
    obtain ⟨l, rfl⟩ := p
    obtain ⟨l', rfl⟩ := q
    exact ⟨_, (core_arithmetic_lt_lem_298 l l').symm⟩
  | neg x _ p =>
    obtain ⟨l, rfl⟩ := p
    exact ⟨-l, by ext <;> simp [wittSubspaceDef_170]⟩

private theorem witt_subspace_exists_lem_52 (h : ComplexAnalyticNs12 Ω)
    {a a' : MatrixStruct42 (Fin g)} {c : ℂ} (k : combinatoricsGraphDef_348 4 Ω a = c • combinatoricsGraphDef_348 4 Ω a') :
    ∃ l, a = a' + wittSubspaceDef_170 l := by
  have k₁ : ∀ x, complex_analytic_prop_lem_48 1 ((4 : ℝ)⁻¹ • wittSubspaceDef_170 x) (matrixDef_518 Ω) ((4 : ℝ) • a) =
      c * complex_analytic_prop_lem_48 1 ((4 : ℝ)⁻¹ • wittSubspaceDef_170 x) (matrixDef_518 Ω) ((4 : ℝ) • a') := fun x => by
    obtain ⟨r, hr⟩ := core_arithmetic_exists_lem_252 (m := 4) x
    obtain ⟨l, hl⟩ := hr 0
    rw [show coreArithmeticDef_2590 (0 : CoreArithmeticStruct10 (Fin g) 4) = 0 from rfl, zero_add, zero_add] at hl
    have e := complex_analytic_eq_lem_106 1 (matrixDef_680 r) (wittSubspaceDef_170 l) (matrixDef_518 Ω)
    rw [h.complex_analytic_eq_lem_76, core_arithmetic_eq_lem_356,
      show matrixDef_680 r + wittSubspaceDef_170 l = (4 : ℝ)⁻¹ • wittSubspaceDef_170 x by
      rw [hl, core_arithmetic_lt_lem_298, core_arithmetic_eq_zero_lem_986, smul_add, Int.cast_natCast,
        core_arithmetic_eq_lem_22874]; simp [smul_smul]] at e
    have e1 := congrFun e ((4 : ℝ) • a)
    have e2 := congrFun e ((4 : ℝ) • a')
    have matrix_linear_eq_lem_9940 : complex_analytic_prop_lem_48 1 (matrixDef_680 r) (matrixDef_518 Ω)
      ((4 : ℝ) • a) = c * complex_analytic_prop_lem_48 1 (matrixDef_680 r) (matrixDef_518 Ω) ((4 : ℝ) • a') :=
      congrFun k r
    simp only [Pi.smul_apply, smul_eq_mul] at e1 e2
    refine mul_left_cancel₀ (matrix_linear_ne_zero_lem_250 _) (e1.symm.trans ?_)
    rw [mul_left_comm, ← e2, matrix_linear_eq_lem_9940, mul_left_comm]
  have k₂ : ∀ x a i, combinatoricsGraphDef_348 2 Ω ((2 : ℝ) • a + (8 : ℝ)⁻¹ • wittSubspaceDef_170 x) i =
      wittSubspaceDef_304 (wittSubspaceDef_82 (matrixDef_680 i) ((4 : ℝ)⁻¹ • wittSubspaceDef_170 x) : ℝ) * wittSubspaceDef_304
        (-wittSubspaceDef_82 (wittSubspaceDef_170 x) a : ℝ) *
        complex_analytic_prop_lem_48 1 ((4 : ℝ)⁻¹ • wittSubspaceDef_170 (x + (2 : ℤ) • coreArithmeticDef_2590 i)) (matrixDef_518 Ω)
          ((4 : ℝ) • a) := fun x a i => by
    rw [combinatoricsGraphDef_348, complex_analytic_prop_lem_48, complex_analytic_prop_lem_48, core_arithmetic_eq_lem_22874,
      core_arithmetic_lt_lem_298, core_arithmetic_eq_zero_lem_986, ← mul_assoc, ← matrix_linear_eq_lem_13108, ← matrix_linear_eq_lem_13108]
    congr 2
    · simp only [smul_add, smul_smul, core_arithmetic_eq_lem_16490, core_arithmetic_eq_lem_17964,
        core_arithmetic_eq_lem_12668, core_arithmetic_eq_lem_21946]
      push_cast
      ring
    · push_cast
      module
  have k₃ : ∀ x, wittSubspaceDef_304 (wittSubspaceDef_82 (wittSubspaceDef_170 x) a : ℝ) • combinatoricsGraphDef_348 2 Ω
    ((2 : ℝ) • a + (8 : ℝ)⁻¹ • wittSubspaceDef_170 x) =
      (c * wittSubspaceDef_304 (wittSubspaceDef_82 (wittSubspaceDef_170 x) a' : ℝ)) • combinatoricsGraphDef_348 2 Ω
        ((2 : ℝ) • a' + (8 : ℝ)⁻¹ • wittSubspaceDef_170 x) := fun x => by
    have z : ∀ t : ℝ, wittSubspaceDef_304 t * wittSubspaceDef_304 (-t : ℝ) = 1 :=
      fun t => by rw [← matrix_linear_eq_lem_13108]; simp [matrix_linear_ne_zero_lem_794]
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, k₂, k₁]
    linear_combination (wittSubspaceDef_304 (wittSubspaceDef_82 (matrixDef_680 i)
      ((4 : ℝ)⁻¹ • wittSubspaceDef_170 x) : ℝ) * c *
      complex_analytic_prop_lem_48 1 ((4 : ℝ)⁻¹ • wittSubspaceDef_170 (x + (2 : ℤ) • coreArithmeticDef_2590 i)) (matrixDef_518 Ω)
        ((4 : ℝ) • a')) *
        (z (wittSubspaceDef_82 (wittSubspaceDef_170 x) a) - z (wittSubspaceDef_82 (wittSubspaceDef_170 x) a'))
  obtain ⟨l, hl⟩ :=
    h.complex_analytic_exists_lem_4 ((eq_inv_smul_iff₀ (matrix_linear_ne_zero_lem_250 _)).2 (k₃ 0) |>.trans
    (smul_smul _ _ _))
  rw [core_arithmetic_eq_zero_lem_726, smul_zero, add_zero, add_zero] at hl
  obtain rfl : a = a' + (2 : ℝ)⁻¹ • wittSubspaceDef_170 l := by
    rw [← inv_smul_smul₀ (two_ne_zero (α := ℝ)) a, hl]
    module
  have k₄ : ∀ x, wittSubspaceDef_304 (wittSubspaceDef_82 (wittSubspaceDef_170 x) a' : ℝ) * wittSubspaceDef_304 (8 * wittSubspaceDef_82 a'
    (wittSubspaceDef_170 l) : ℝ) *
      wittSubspaceDef_304 (wittSubspaceDef_82 (wittSubspaceDef_170 x) (wittSubspaceDef_170 l) : ℝ) = c * wittSubspaceDef_304
        (wittSubspaceDef_82 (wittSubspaceDef_170 x) a' : ℝ) := fun x => by
    have := k₃ x
    rw [hl, add_right_comm, h.complex_analytic_eq_lem_894 even_two, smul_smul] at this
    refine Eq.trans ?_ (smul_left_injective ℂ (h.complex_analytic_ne_zero_lem_2 even_two two_ne_zero _) this)
    simp only [← matrix_linear_eq_lem_13108, core_arithmetic_eq_lem_16490, core_arithmetic_eq_lem_17964,
      core_arithmetic_eq_lem_12668, core_arithmetic_eq_lem_21946]
    congr 1
    push_cast
    ring
  have h_le_hyp_6352 : ∀ x : (Fin g → ℤ) × (Fin g → ℤ), ∃ z : ℤ, x.1 ⬝ᵥ l.2 - x.2 ⬝ᵥ l.1 = 2 * z := fun x => by
    have e0 := k₄ 0
    have e1 := k₄ x
    simp only [core_arithmetic_eq_zero_lem_726, show ∀ y : MatrixStruct42 (Fin g), wittSubspaceDef_82 0 y = 0 by
      simp [wittSubspaceDef_82], Complex.ofReal_zero, matrix_linear_ne_zero_lem_794,
      mul_one, one_mul] at e0
    rw [← e0, mul_comm (wittSubspaceDef_304 _),
      mul_eq_left₀ (mul_ne_zero (matrix_linear_ne_zero_lem_250 _) (matrix_linear_ne_zero_lem_250 _))] at e1
    obtain ⟨z, hz⟩ :=
      complex_analytic_eq_lem_766 (r := wittSubspaceDef_82 (wittSubspaceDef_170 x)
      (wittSubspaceDef_170 l) / 2) (by rw [mul_div_cancel₀ _ two_ne_zero, e1])
    rw [core_arithmetic_eq_lem_18276, div_eq_iff two_ne_zero, mul_comm] at hz
    exact ⟨z, by exact_mod_cast hz⟩
  choose p hp using fun i => h_le_hyp_6352 (0, -Pi.single i 1)
  choose q hq using fun i => h_le_hyp_6352 (Pi.single i 1, 0)
  refine ⟨(p, q), congrArg _ ?_⟩
  simp only [zero_dotProduct, neg_dotProduct, single_dotProduct, one_mul, zero_sub, neg_neg,
    sub_zero] at hp hq
  ext i <;> simp [wittSubspaceDef_170, hp, hq]

end

theorem witt_subspace_prop_lem_164 (h : ComplexAnalyticNs12 Ω) :
    WittSubspaceStruct80 2 (combinatoricsGraphDef_348 4 Ω) := by
  refine ⟨h.complex_analytic_ne_zero_lem_2 (by decide) four_ne_zero, fun i i' l => ?_⟩
  obtain ⟨P, p1, p2⟩ :=
    (witt_subspace_prop_lem_748 (schemes_curves_eq_lem_1198 h two_ne_zero) le_rfl two_ne_zero fun a => by
    obtain ⟨b, hb⟩ :=
      Function.ne_iff.1 (h.complex_analytic_ne_zero_lem_2 even_two two_ne_zero (wittSubspaceDef_998 ((2 : ℚ)⁻¹ • a)))
    rw [← witt_subspace_eq_lem_1398, wittSubspaceDef_944, ← Nat.cast_smul_eq_nsmul ℚ, Nat.cast_ofNat,
      smul_inv_smul₀ two_ne_zero] at hb
    exact ⟨_, matrix_linear_mem_lem_1900 two_ne_zero b, right_ne_zero_of_mul hb⟩).law i i' l
  have c : ∀ b, Continuous fun a => combinatoricsGraphDef_348 4 Ω a b := fun b =>
    (h.complex_analytic_prop_lem_72.complex_analytic_prop_lem_48 h _).cont_eq_lem_16.comp (continuous_const_smul _)
  refine ⟨P, p1, fun a b => (abs_eq_lem_900.prod abs_eq_lem_900).induction
    (P := fun x : MatrixStruct42 _ × MatrixStruct42 _ =>
    MvPolynomial.eval (Sum.elim (combinatoricsGraphDef_348 4 Ω x.1) (combinatoricsGraphDef_348 4 Ω x.2)) P =
      combinatoricsGraphDef_348 4 Ω (x.1 + x.2) i * combinatoricsGraphDef_348 4 Ω (x.1 - x.2) i' * ∏ t,
        combinatoricsGraphDef_348 4 Ω x.2 (l t)) ?_
    (isClosed_eq ((MvPolynomial.continuous_eval P).comp (continuous_pi ?_)) ?_) (a, b)⟩
  · rintro ⟨x, y⟩ ⟨hx, hy⟩
    obtain ⟨x, rfl⟩ := complex_analytic_exists_lem_112 hx
    obtain ⟨y, rfl⟩ := complex_analytic_exists_lem_112 hy
    have := p2 x y
    simp only [witt_subspace_eq_lem_1398] at this
    rwa [show wittSubspaceDef_998 (x + y) = wittSubspaceDef_998 x + wittSubspaceDef_998 y by ext <;> simp [wittSubspaceDef_998],
      show wittSubspaceDef_998 (x - y) = wittSubspaceDef_998 x - wittSubspaceDef_998 y by
        ext <;> simp [wittSubspaceDef_998]] at this
  · rintro (s | s)
    exacts [(c s).comp continuous_fst, (c s).comp continuous_snd]
  · exact (((c i).comp (continuous_fst.add continuous_snd)).mul ((c i').comp
      (continuous_fst.sub continuous_snd))).mul (continuous_finsetProd _ fun t _ =>
        (c _).comp continuous_snd)

theorem witt_subspace_iff_lem_132 (h : ComplexAnalyticNs12 Ω) :
    ∃ Λ, (∀ a, matrixDef_640 Ω a ∈ Λ ↔ a ∈ wittSubspaceDef_940 g) ∧
    ArtinGaloisNs2972 (RingHom.id ℂ) Λ (matrixDef_642 4 Ω) := by
  obtain ⟨P, hP⟩ := h.complex_analytic_eq_lem_676
  obtain ⟨K, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := compact_exists_lem_4 (n := Fin g)
  have polynomial_rings_prop_lem_664 : ∀ m, Differentiable ℂ (matrixDef_642 m Ω) := fun m => differentiableOn_univ.1
    (analytic_eq_of_diff_on_diff_lem_4 (Ω := fun _ => Ω) (z := fun z => z) isOpen_univ (fun _ _ =>
      differentiableOn_const _)
      differentiableOn_id (fun _ _ => h) m).differentiableOn
  have mem : ∀ a, P a ∈ (wittSubspaceDef_940 g).map (P : MatrixStruct42 (Fin g) →+ Fin g → ℂ) ↔
    a ∈ wittSubspaceDef_940 g := fun a =>
    AddSubgroup.mem_map_iff_mem (f := (P : MatrixStruct42 (Fin g) →+ Fin g → ℂ)) P.injective
  refine ⟨_, fun a => hP ▸ mem a, polynomial_rings_prop_lem_664 4, fun z => ?_, fun z w => ?_, fun z t c k => ?_,
    ⟨P '' K, linear_recurrence_eq_lem_486.image P.continuous, fun z => ?_⟩, fun z _ _ _ => ⟨1, _, (one_smul _ _).symm⟩⟩
  · obtain ⟨a, rfl⟩ := P.surjective z
    rw [hP, complex_analytic_eq_lem_324 h]
    exact smul_ne_zero (inv_ne_zero (matrix_linear_ne_zero_lem_250 _)) (h.complex_analytic_ne_zero_lem_2 (by
      decide) four_ne_zero a)
  · obtain ⟨a, rfl⟩ := P.surjective z
    obtain ⟨b, rfl⟩ := P.surjective w
    rw [← map_sub, mem, witt_subspace_iff_lem_134, hP]
    refine ⟨fun ⟨c, k⟩ => ?_, fun ⟨l, k⟩ => ?_⟩
    · obtain ⟨l, rfl⟩ := witt_subspace_exists_lem_52 h (a := a) (a' := b) (by
        rw [h.complex_analytic_eq_lem_366, k, complex_analytic_eq_lem_324 h,
          smul_smul, smul_smul])
      exact ⟨l, add_sub_cancel_left _ _⟩
    · exact ⟨_, by rw [eq_add_of_sub_eq' k, complex_analytic_eq_lem_324 h,
        h.complex_analytic_eq_lem_894   (by
          decide), h.complex_analytic_eq_lem_366, smul_smul,
        smul_smul]⟩
  · let d : Fin 2 → Fin 4 := ![0, 2]
    let D : CoreArithmeticStruct10 (Fin g) 2 → CoreArithmeticStruct10 (Fin g) 4 :=
      fun b => (fun i => d (b.1 i), fun i => d (b.2 i))
    have e0 : ∀ x, ((d x : ℕ) : ℝ) / (4 : ℕ) = (x : ℕ) / (2 : ℕ) := fun x => by
      fin_cases x <;> norm_num [d]
    have e1 : ∀ b, matrixDef_680 (D b) = matrixDef_680 b :=
      fun b => Prod.ext (funext fun i => e0 _) (funext fun i => e0 _)
    have e2 : ∀ z, matrixDef_642 2 Ω ((2 : ℂ) • z) = fun b =>
      matrixDef_642 4 Ω z (D b) := fun z => funext fun b => by
      simp only [matrixDef_642, e1, smul_smul]
      norm_num
    have d1 := ((polynomial_rings_prop_lem_664 2 ((2 : ℂ) • z)).hasFDerivAt.comp z ((hasFDerivAt_id z).const_smul
      (2 : ℂ))).unique
      (funext e2 ▸ hasFDerivAt_pi.2 fun b => hasFDerivAt_pi'.1 (polynomial_rings_prop_lem_664 4 z).hasFDerivAt (D b) :
        HasFDerivAt (fun z => matrixDef_642 2 Ω ((2 : ℂ) • z)) _ z)
    refine (smul_eq_zero.1 (h.complex_analytic_eq_zero_of_deriv_lem_2 (z := (2 : ℂ) • z) (t := (2 : ℂ) • t)
      (c := c)
      ((DFunLike.congr_fun d1 t).trans ?_))).resolve_left two_ne_zero
    rw [e2]
    exact funext fun b => congrFun k (D b)
  · obtain ⟨a, rfl⟩ := P.surjective z
    obtain ⟨x, hx, l, rfl⟩ := linear_recurrence_eq_lem_500 a
    exact ⟨_, ⟨x, hx, rfl⟩, by
      rw [← map_sub, mem, add_sub_cancel_left]; exact witt_subspace_iff_lem_134.2 ⟨l, rfl⟩⟩

end ExplicitBounds.WittSubspaceNs492

end

section
open ExplicitBounds.AbelianVariety ExplicitBounds.PolynomialRingsNs24 ExplicitBounds.TorusFourierNs22
namespace ExplicitBounds.WittSubspaceNs492

open CategoryTheory AlgebraicGeometry Matrix Filter Topology
variable {g : ℕ} {I : Type} [Fintype I] {Λ : AddSubgroup (Fin g → ℂ)}
  {R : Set (Fin g → ℂ) → ((Fin g → ℂ) → I → ℂ) → Prop} {Ω H N : Matrix (Fin g) (Fin g) ℂ}
  {s : Matrix (Fin g) (Fin g) ℤ} {M : artinGaloisDef_1604} {e : artinGaloisDef_782 →+* ℂ} {B : SchemesCurvesPointsNs M}
    {w : B.X ⟶ B.X}
  {j : MatrixStruct42 (Fin g) →+ SchemesCurvesPointsNs2 B (e.comp (algebraMap M artinGaloisDef_782))} {σ : RingAut ℂ}

theorem witt_subspace_prop_lem_696 {k : Type} [Field k] {r : ℕ} {E : ℚ →
    k} {θ : WittSubspaceStruct296 (Fin g) → k} (h : ArtinGaloisNs1016 r E θ)
    (hr : 2 ≤ r) (h₀ : (r : k) ≠ 0) (hs : IsWittSubspaceExistsPred124 r θ) :
      WittSubspaceStruct80 r (wittSubspaceDef_944 (r ^ 2) E θ) := witt_subspace_prop_lem_748 h hr h₀ hs

end ExplicitBounds.WittSubspaceNs492

end
