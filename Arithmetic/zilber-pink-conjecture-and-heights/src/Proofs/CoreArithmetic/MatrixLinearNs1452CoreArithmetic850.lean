import Proofs.CoreArithmetic.MatrixLinearNs1452MatrixLinearNs1132
import Proofs.CombinatoricsGraph.MatrixLinearNs1452MatrixLinearEq

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.MatrixLinearNs1452
open Matrix PureShimura PureShimura.L PureShimura.MatrixLinearNs1452
open PolynomialRingsNs1684 (ArtinGaloisNs1828)
open MatrixLinearNs2 (CoreArithmeticNs654 CombinatoricsGraphNs4 coreArithmeticDef_664)
variable {N l R : ℕ} {H : ArtinGaloisNs1828 N l}

theorem core_arithmetic_prop_lem_850 {K : Type} [Field K] {w : coreArithmeticDef_664 l} {g g' : CoreArithmeticNs1920 N K} (s : CoreArithmeticOneNs H w g g') (δ : CoreArithmeticNs654 H K) {r : Fin N → Fin N}
    (e : ∀ a, H.wt (r a) = w (H.wt a)) : MatrixLinearNs1586 H H r g' :=
  have m := s.mon.core_arithmetic_eq_lem_90 s.inv
  have i : g' * g = 1 := mul_eq_one_comm.1 s.inv
  ⟨δ, s.hm.core_arithmetic_eq_lem_90 s.inv, fun a p =>
    have z : H.wt (r a) ≠ 0 := fun z => p (w.map_eq_zero_iff.1 ((e a).symm.trans z))
    have c := m.suppSumDef z (i := a) (by rw [e, w.symm_apply_apply])
    ⟨z, let ⟨b, f⟩ := MatrixLinearNs2.matrix_exists_lem_158 i (r a); not_not.1 (mt (c b) f) ▸ f, c, fun j f => m a j fun u =>
      f (H.one _ _ (by rw [e, u, w.apply_symm_apply]) z).symm⟩,
  fun a j p q => m a j fun u => q (w.symm.map_eq_zero_iff.1 (u.symm.trans p)), fun a k p => by
    have := congrFun₂ i a a
    rwa [mul_apply, Finset.sum_eq_single_of_mem (r a) (Finset.mem_univ _) fun c _ u => by rw [s.mon.suppSumDef (by simp [p]) (e a) c u, mul_zero],
      s.norm_integral_eq_of_measurable_lem _ a k p (e a), mul_one, one_apply_eq] at this⟩
theorem matrix_linear_eq_lem_11396 (σ : Std H) (s : Sc R H.L) (h : 99 ≤ R) {w : coreArithmeticDef_664 l} (d : ∀ b, ∃ a, H.wt a = w (H.wt b)) (c : ℕ) (e : CombinatoricsGraphNs618 R 6 ≤ c) : ∃ δ δ' : CoreArithmeticNs1920 N ℤ,
    (∃ (k : Type) (_ : Field k), IsUnit (c.factorial : k) ∧ ∃ g g' : CoreArithmeticNs1920 N k, CoreArithmeticOneNs H w g g') →
      ∀ (A : Type) [CommRing A] (r : A), c.factorial * r = 1 → CoreArithmeticOneNs H w (matrix_linear_eq_of_mvpoly_poly_lem_4 r δ) (matrix_linear_eq_of_mvpoly_poly_lem_4 r δ') := by
  choose r hr using d
  obtain ⟨D', δ', mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩ := den σ s s h r
  have SchemesCurvesNs194 : 5 * R + 9 ≤ R ^ 5 := le_trans (by nlinarith) (Nat.pow_le_pow_right (by omega) (by omega : 2 ≤ 5))
  obtain ⟨D, hD⟩ : ∃ D, D = (matrix_linear_mem_lem_2370 H.L ℤ).det * D' := ⟨_, rfl⟩
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = (matrix_linear_mem_lem_2370 H.L ℤ).adjugate * (δ'ᵀ * matrix_linear_mem_lem_2370 H.L ℤ) := ⟨_, rfl⟩
  have a1 : MatrixLinearNs1892 R (2 * R ^ 5) D := hD ▸ ((matrix_det_prop_of_mvpoly_poly_lem h s.1 s.matrix_linear_mem_lem_2370).mul mvpoly_poly_eq_lem_1986).le h
  have a2 : ∀ a b, MatrixLinearNs1892 R (2 * R ^ 5) (δ a b) := fun a b => hδ ▸ (det_le_lem_22 s.1 (fun i j => by
    rw [adjugate_apply]
    refine matrix_det_prop_of_mvpoly_poly_lem (d := 4) h s.1 fun a b => ?_
    rw [updateRow_apply, Pi.single_apply]
    split_ifs
    exacts [card_sum_le_lem_108 h, matrix_linear_le_lem_1622, s.matrix_linear_mem_lem_2370 a b]) (det_le_lem_22 (A := δ'ᵀ) s.1 (fun i j => polynomial_rings_eq_lem_4406 j i) s.matrix_linear_mem_lem_2370) a b).le h
  replace mvpoly_poly_eq_lem_1986 : MatrixLinearNs1892 R (2 * R ^ 5) D' := mvpoly_poly_eq_lem_1986.le h
  refine ⟨((c.factorial : ℤ) / D) • δ, ((c.factorial : ℤ) / D') • δ', fun ⟨k, _, u, g, g', q⟩ A _ x hx => ?_⟩
  have γ := (combinatorics_graph_eq_lem_4614 σ s h ((abs_le_lem_734 h (by omega)).trans e) k u).2.1
  obtain ⟨matrix_linear_eq_lem_12938, combinatoricsGraphDef_634⟩ := polynomial_rings_eq_lem_3516 k g' (core_arithmetic_prop_lem_850 q γ hr)
  have c1 : (D : k) ≠ 0 := by rw [hD, Int.cast_mul, ← det_le_lem_38]; exact mul_ne_zero γ.matrix_linear_mem_lem_2370.ne_zero matrix_linear_eq_lem_12938
  have c2 : δ.map (Int.cast : ℤ → k) = (D : k) • g := by
    have t : g'ᵀ * matrix_linear_mem_lem_2370 H.L k = matrix_linear_mem_lem_2370 H.L k * g := by
      conv_lhs => rw [← q.hm.matrix_linear_mem_lem_2370 q.inv, ← mul_assoc, ← mul_assoc, ← transpose_mul, q.inv, transpose_one, one_mul]
    change (Int.castRingHom k).mapMatrix δ = _
    rw [hδ, hD, map_mul, map_mul, RingHom.map_adjugate, show (Int.castRingHom k).mapMatrix (matrix_linear_mem_lem_2370 H.L ℤ) = matrix_linear_mem_lem_2370 H.L k from
      Matrix.ext fun _ _ => by simp [matrix_linear_mem_lem_2370], show (Int.castRingHom k).mapMatrix δ'ᵀ = (D' : k) • g'ᵀ from congrArg transpose combinatoricsGraphDef_634,
      smul_mul_assoc, t, mul_smul_comm, ← mul_assoc, adjugate_mul, smul_mul_assoc, one_mul, smul_smul, Int.cast_mul, det_le_lem_38, mul_comm]
  have MatrixLinearNs1518 : 4 * R ^ 5 + 9 ≤ R ^ 6 := by have := Nat.le_self_pow (n := 5) (by omega) R; rw [pow_succ R 5]; nlinarith
  have z : ∀ {x y : ℤ}, MatrixLinearNs1892 R (4 * R ^ 5 + 8) x → MatrixLinearNs1892 R (4 * R ^ 5 + 8) y → (x : k) = y → x = y := fun a b f => sub_eq_zero.1 (by_contra fun o =>
    (val_mem_lem_76 u o (((a.core_arithmetic_prop_lem_12 h b).absDef_436 h MatrixLinearNs1518).trans e)).ne_zero (by rw [Int.cast_sub, f, sub_self]))
  have i : ∀ D : ℤ, MatrixLinearNs1892 R (2 * R ^ 5) D → (D : k) ≠ 0 → ∀ δ : CoreArithmeticNs1920 N ℤ, ∃ y : A, y * D = 1 ∧ matrix_linear_eq_of_mvpoly_poly_lem_4 x (((c.factorial : ℤ) / D) • δ) = matrix_linear_eq_of_mvpoly_poly_lem_4 y δ := fun D a b δ =>
    ⟨x * ((c.factorial : ℤ) / D : ℤ), by
      rw [mul_assoc, ← Int.cast_mul, Int.ediv_mul_cancel (Int.natAbs_dvd.1 (Int.natCast_dvd_natCast.2 (Nat.dvd_factorial
        (Int.natAbs_pos.2 fun o => b (by rw [o, Int.cast_zero])) ((a.absDef_436 h (by omega)).trans e)))), Int.cast_natCast, mul_comm, hx],
      Matrix.ext fun i j => by simp only [matrix_linear_eq_of_mvpoly_poly_lem_4, Matrix.smul_apply, map_apply, smul_eq_mul, Int.cast_mul, mul_assoc]⟩
  obtain ⟨y, core_arithmetic_le_lem_1694, y2⟩ := i D a1 c1 δ
  obtain ⟨y', h_val_hyp_172, IsWittSubspaceLtPred50⟩ := i D' mvpoly_poly_eq_lem_1986 matrix_linear_eq_lem_12938 δ'
  have en : ∀ a b, (δ a b : k) = D * g a b := congrFun₂ c2
  have en' : ∀ a b, (δ' a b : k) = D' * g' a b := congrFun₂ combinatoricsGraphDef_634
  rw [y2, IsWittSubspaceLtPred50]
  refine ⟨Matrix.ext fun a b => ?_, polynomial_rings_prop_lem_102 fun j => Matrix.ext fun a b => ?_, fun a b f => ?_, fun a b j p f => ?_⟩
  · have := congrArg (Int.cast : ℤ → A) (z ((det_le_lem_22 s.1 a2 polynomial_rings_eq_lem_4406 a b).le h) (((a1.mul mvpoly_poly_eq_lem_1986).mul (e := 0) (y := if a = b then 1 else 0) (by
      split_ifs; exacts [card_sum_le_lem_108 h, matrix_linear_le_lem_1622])).le h) (by
        have := congrFun₂ q.inv a b
        simp only [mul_apply, one_apply] at this ⊢
        push_cast
        rw [← this, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [en, en', mul_mul_mul_comm]))
    rw [matrix_linear_eq_of_mvpoly_poly_lem_4, matrix_linear_eq_of_mvpoly_poly_lem_4, smul_mul_smul_comm]
    simp only [Matrix.smul_apply, mul_apply, map_apply, one_apply, smul_eq_mul] at this ⊢
    push_cast at this
    rw [this, ← mul_assoc, mul_mul_mul_comm, core_arithmetic_le_lem_1694, h_val_hyp_172, one_mul, one_mul]
  · have := congrArg (Int.cast : ℤ → A) (z ((a1.mul (det_le_lem_22 s.1 a2 (s.c j) a b)).le h) ((det_le_lem_22 (A := of fun a i => ∑ t, δ t j * H.L.c t a i) s.1
      (fun a i => mvpoly_poly_card_le_lem_12 (by simpa using s.1) fun t => (a2 t j).mul (s.c t a i)) a2 a b).le h) (by
        have := congrFun₂ (q.hm (Pi.single j 1)) a b
        rw [deriv_coeff_nat_deg_eq_lem_10] at this
        simp only [ad, mul_apply, map_apply, of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, mulVec_single_one, col_apply] at this ⊢
        push_cast
        simp only [en, mul_assoc, mul_left_comm _ (D : k), ← Finset.mul_sum, this]))
    rw [deriv_coeff_nat_deg_eq_lem_10]
    simp only [matrix_linear_eq_of_mvpoly_poly_lem_4, ad, mul_apply, map_apply, of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, mulVec_single_one, col_apply] at this ⊢
    push_cast at this
    simp only [mul_assoc, mul_left_comm _ y, ← Finset.mul_sum, ← this]
    rw [← mul_assoc y D, core_arithmetic_le_lem_1694, one_mul]
  · simp [matrix_linear_eq_of_mvpoly_poly_lem_4, z ((a2 a b).le h) matrix_linear_le_lem_1622 (by rw [en, q.mon a b f, mul_zero, Int.cast_zero])]
  · simpa [matrix_linear_eq_of_mvpoly_poly_lem_4, z ((a2 a b).le h) (a1.le h) (by rw [en, q.norm_integral_eq_of_measurable_lem a b j p f, mul_one])] using core_arithmetic_le_lem_1694
theorem core_arithmetic_exists_lem_916 (σ : Std H) (s : Sc R H.L) (h : 99 ≤ R) : ∃ c ≤ CombinatoricsGraphNs618 R 7, 0 < c ∧ ∀ (A : Type) [CommRing A], IsUnit (c.factorial : A) →
    MatrixLinearNs2206 H A ∧ CoreArithmeticNs654 H A ∧ MatrixLinearNs556 H A ∧ MatrixLinearNs1132 H A := ⟨_, le_rfl, Nat.pow_pos (by omega), fun A _ u =>
  let ⟨a, b, c⟩ := combinatorics_graph_eq_lem_4614 σ s h (abs_le_lem_734 h (by omega)) A u
  ⟨a, b, c, fun k i φ _ t t' q => let ⟨_, _, e⟩ := matrix_linear_eq_lem_11396 σ s h (core_arithmetic_exists_lem_678 q.mon q.inv) _ (abs_le_lem_734 h (by omega : 6 ≤ 7))
    ⟨_, _, e ⟨k, i, map_natCast φ _ ▸ u.map φ, t, t', q⟩ A _ u.exists_right_inv.choose_spec⟩⟩⟩

end PureShimuraBounds.MatrixLinearNs1452
