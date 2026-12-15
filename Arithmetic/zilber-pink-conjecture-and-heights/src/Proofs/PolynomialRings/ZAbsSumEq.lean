import Proofs.ComplexAnalytic.ZPolynomialRingsNs1582
import Proofs.CoreArithmetic.NAbsLe420
import Proofs.MatrixLinear.ZMvpolyPolyEq

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimuraBounds.Z
open PureShimura PureShimura.Z MvPolynomial Filter Topology
open MatrixLinearNs2372.F (AlgebraicNumbers IsMvpolyPolyIdealEqZeroPred2)
variable {a b j k R R' s : ℕ} {F : ℕ → ℕ} {κ : Type}
theorem abs_sum_eq_lem_10 (b : ℕ) : (b + 3) ^ (b + 3) ≤ A 1 b := (N.matrix_linear_eq_lem_192 b).trans (N.matrix_linear_mem_of_mvpoly_poly_lem_134 b)
theorem core_arithmetic_eq_lem_4466 (j R : ℕ) : A (j + 1) R = A 1 (A j R) := Function.iterate_succ_apply' _ _ _
theorem mono_eq_lem_66 (j k R : ℕ) : A j (A k R) = A (j + k) R := (Function.iterate_add_apply _ _ _ _).symm
theorem mono_le_lem_88 (j : ℕ) : Monotone (A j) := (ack_mono_right 6).iterate j
theorem core_arithmetic_le_lem_4240 (h : j ≤ k) (R : ℕ) : A j R ≤ A k R := Function.monotone_iterate_of_id_le (fun n => (lt_ack_right 6 n).le) h R
theorem matrix_linear_le_lem_576 (j R : ℕ) : R ≤ A j R := core_arithmetic_le_lem_4240 j.zero_le R
theorem polyDef_8 (h : a ≤ (b + 3) ^ 3) : a ≤ A 1 b := h.trans ((Nat.pow_le_pow_right (by omega) (by omega)).trans (abs_sum_eq_lem_10 b))
theorem tensorPower (h : a ≤ b + 3) (h' : k ≤ b + 3) : a ^ k ≤ A 1 b :=
  (Nat.pow_le_pow_left h k).trans ((Nat.pow_le_pow_right (by omega) h').trans (abs_sum_eq_lem_10 b))
theorem card_abs_le_lem_6 (g : PolynomialRingsNs712 F) (h : j ≤ 9) (R : ℕ) : A j R ≤ F R := (core_arithmetic_le_lem_4240 h R).trans (g.le R)
theorem polynomial_rings_le_lem_860 (g : PolynomialRingsNs712 F) (h : j ≤ k) (R : ℕ) : F^[j] R ≤ F^[k] R := Function.monotone_iterate_of_id_le (card_abs_le_lem_6 g (Nat.zero_le 9)) h R
theorem polynomial_rings_le_lem_1638 (g : PolynomialRingsNs712 F) (h : a ≤ A 9 (F^[j] R)) : a ≤ F^[j + 1] R := h.trans ((g.le _).trans_eq (Function.iterate_succ_apply' _ _ _).symm)
theorem polynomial_rings_le_lem_736 (h : ContainsSpecialLinear R) (l : R ≤ R') : ContainsSpecialLinear R' := le_trans h l
theorem matrix_linear_le_lem_554 {K : Type} [CommRing K] {z : K} (h : PolynomialRingsNs410 R z) (l : R ≤ R') : PolynomialRingsNs410 R' z :=
  h.imp fun _ h => ⟨h.1, h.2.1.trans l, fun i => (h.2.2.1 i).trans (Nat.cast_le.2 l), h.2.2.2⟩
theorem mvpoly_poly_inj_le_lem {K : Type} [CommRing K] {P : MvPolynomial κ K} (h : PolynomialRingsNs8 R P) (l : R ≤ R') : PolynomialRingsNs8 R' P := ⟨h.1.trans l, fun m => matrix_linear_le_lem_554 (h.2 m) l⟩
theorem artin_galois_le_lem_1798 {K α : Type} [Field K] [MatrixLinearNs44 K α] {T : CoreArithmeticNs1748 K} {S : T.W → α → Prop} (h : IsArtinGaloisEqPred256 T R S) (l : R ≤ R') : IsArtinGaloisEqPred256 T R' S :=
  fun _ _ _ _ e => h _ _ _ _ fun P Q p q => e P Q (mvpoly_poly_inj_le_lem p l) (mvpoly_poly_inj_le_lem q l)
theorem matrix_linear_le_lem_814 {α β : Type} [MatrixLinearNs44 ℂ α] [MatrixLinearNs44 ℂ β] {x : α} {y : β} (h : ArtinGaloisNs2632 ℂ R x y) (l : R ≤ R') : ArtinGaloisNs2632 ℂ R' x y :=
  fun j => (h j).imp fun _ h => ⟨mvpoly_poly_inj_le_lem h.1 l, h.2⟩
theorem polynomial_rings_le_of_mvpoly_poly_lem_100 {f : MvPolynomial κ ℤ} (h : MatrixLinearNs2372.CurveReduction.MatrixLinearNs1270 f R (2 ^ R)) (l : R ≤ R') : MatrixLinearNs2372.CurveReduction.MatrixLinearNs1270 f R' (2 ^ R') := fun t ρ p q =>
  (h t ρ p q).trans (mul_le_mul (pow_le_pow_right₀ one_le_two l) (pow_le_pow_right₀ p l) (by positivity) (by positivity))
theorem PolynomialRingsNs1582.mono {K : Type} [Field K] {w : Fin s → K} {z : K} (h : PolynomialRingsNs1582 R w z) (l : R ≤ R') : PolynomialRingsNs1582 R' w z :=
  h.imp fun _ h => ⟨polynomial_rings_le_of_mvpoly_poly_lem_100 h.1 l, h.2⟩
theorem polynomial_rings_le_lem_1634 {K : Type} [Field K] {x : κ → K} (h : MatrixLinearNs2372.CurveReduction.Indep x R') (l : R ≤ R') : MatrixLinearNs2372.CurveReduction.Indep x R := fun f p => h f (polynomial_rings_le_of_mvpoly_poly_lem_100 p l)
theorem PolynomialRingsNs160.mono {D : PolynomialRingsNs280} {C : D.LinearRecurrenceNs6} {M : ℕ} {𝒜 : Fin (a + 1) → CoreArithmeticNs1920 D.n ℚ} (h : PolynomialRingsNs160 C R M 𝒜) (l : R ≤ R') : PolynomialRingsNs160 C R' M 𝒜 :=
  ⟨h.lv, ⟨h.sz.1.trans l, matrix_linear_le_lem_554 h.sz.2.1 l, matrix_linear_le_lem_554 h.sz.2.2 l⟩, fun i => artin_galois_le_lem_1798 (h.polynomial_rings_prop_lem_664.1 i) l, fun γ g => artin_galois_le_lem_1798 (h.polynomial_rings_prop_lem_664.2 γ g) l⟩
variable {η y : κ → ℂ} {I : Fin s → κ}
theorem CoreArithmeticNs228.mono (h : CoreArithmeticNs228 R η I) (l : R ≤ R') : CoreArithmeticNs228 R' η I := ⟨h.1, fun j => (h.2 j).mono l⟩
theorem tensor_liouville_eq_of_matrix_lem_4 (h : y ∈ IsArtinGaloisLtPred22 η) (h' : η ∈ IsArtinGaloisLtPred22 y) : IsMvpolyPolyIdealEqZeroPred2 AlgebraicNumbers y = IsMvpolyPolyIdealEqZeroPred2 AlgebraicNumbers η := congrArg Ideal.span (Set.ext fun P =>
  and_congr_right fun c => ⟨fun e => h' P (Ideal.subset_span ⟨c, e⟩), fun e => h P (Ideal.subset_span ⟨c, e⟩)⟩)
theorem gen (b : PolynomialRingsNs852 η I) (h : y ∈ IsArtinGaloisLtPred22 η) (i : AlgebraicIndependent ℚ (y ∘ I)) : η ∈ IsArtinGaloisLtPred22 y ∧ PolynomialRingsNs852 y I := by
  refine ⟨mvpoly_poly_eq_zero_lem_256.2 fun P e => by_contra fun ne => ?_, i, fun j => by_contra fun t => ?_⟩
  · have al : IsAlgebraic (Algebra.adjoin ℚ (Set.range (η ∘ I))) (aeval η P) := by
      clear e ne
      induction P using MvPolynomial.induction_on with
      | C a => rw [aeval_C]; exact (mem_algebraicClosure_iff.1 a.2).extendScalars (algebraMap ℚ _).injective
      | add p q a b => rw [map_add]; exact a.add b
      | mul_X p j a => rw [map_mul, aeval_X]; exact a.mul (b.2 j)
    obtain ⟨t, m, r, abelianHeightsDef_526, u⟩ := al.exists_nonzero_eq_adjoin_mul (mem_nonZeroDivisors_of_ne_zero ne)
    have l : ∀ r : Algebra.adjoin ℚ (Set.range (η ∘ I)), ∃ Q : MvPolynomial (Fin s) ℚ, aeval (η ∘ I) Q = r := fun r =>
      (Algebra.adjoin_range_eq_range_aeval ℚ _).le r.2
    have f : ∀ (x : κ → ℂ) (Q : MvPolynomial (Fin s) ℚ), aeval x (map (algebraMap ℚ AlgebraicNumbers) (rename I Q)) = aeval (x ∘ I) Q := fun x Q => by
      rw [aeval_map_algebraMap, aeval_rename]
    obtain ⟨t', rfl⟩ : t ∈ (aeval η : MvPolynomial κ AlgebraicNumbers →ₐ[AlgebraicNumbers] ℂ).range := by
      clear u
      induction m using Algebra.adjoin_induction with
      | mem x m => exact ⟨P, m.symm⟩
      | algebraMap r => exact (l r).elim fun Q q => ⟨_, (f η Q).trans q⟩
      | add _ _ _ _ a b => exact add_mem a b
      | mul _ _ _ _ a b => exact mul_mem a b
    obtain ⟨Q, q⟩ := l r
    have := mvpoly_poly_eq_zero_lem_256.1 h (P * t' - map (algebraMap ℚ AlgebraicNumbers) (rename I Q)) (by rw [map_sub, map_mul, f, q]; exact sub_eq_zero.2 u)
    rw [map_sub, map_mul, e, zero_mul, zero_sub, neg_eq_zero, f] at this
    exact abelianHeightsDef_526 (Subtype.ext (q.symm.trans (by rw [algebraicIndependent_iff.1 i Q this, map_zero]; rfl)))
  · refine (AlgebraicIndependent.option_iff.1 (algebraicIndependent_iff.2 fun Q e => ?_)).2 (b.2 j)
    refine algebraicIndependent_iff.1 (AlgebraicIndependent.option_iff.2 ⟨i, t⟩) Q ?_
    have f : ∀ x : κ → ℂ, aeval x (rename (fun o : Option (Fin s) => o.elim j I) Q) = aeval (fun o : Option _ => o.elim (x j) (x ∘ I)) Q :=
      fun x => (aeval_rename _ _ _).trans (congrArg (aeval · Q) (funext fun o => by cases o <;> rfl))
    exact (f y).symm.trans (mvpoly_poly_ne_zero_lem_190 h _ ((f η).trans e))
theorem den {w q : LinearRecurrenceNs138 s} (i : AlgebraicIndependent ℚ w) {Φ : LinearRecurrenceNs138 s → Prop} (h : ∀ᶠ v in 𝓝 q, Φ v) : ∃ v, Φ v ∧ AlgebraicIndependent ℚ v := by
  obtain ⟨ε, p, h⟩ := Metric.eventually_nhds_iff.1 h
  choose a ha using fun j => exists_rat_near (q j - w j).re (half_pos p)
  choose b hb using fun j => exists_rat_near (q j - w j).im (half_pos p)
  have I : IsAlgebraic ℚ Complex.I := .of_pow two_pos (by rw [Complex.I_sq]; exact isAlgebraic_one.neg)
  refine ⟨_, h ((dist_pi_lt_iff p).2 fun j => ?_), (i.algebraicClosure.polynomial_aeval_of_transcendental
    (f := fun j => .X + .C ⟨a j + b j * Complex.I, mem_algebraicClosure_iff.2 ((isAlgebraic_rat ℚ _).add ((isAlgebraic_rat ℚ _).mul I))⟩)
    fun j => Polynomial.transcendental _ (by rw [Polynomial.natDegree_X_add_C]; exact one_ne_zero)
      (by rw [Polynomial.leadingCoeff_X_add_C]; exact one_mem _)).restrictScalars (algebraMap ℚ _).injective⟩
  rw [dist_eq_norm', map_add, Polynomial.aeval_X, Polynomial.aeval_C, ← sub_sub]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ((add_lt_add ?_ ?_).trans_eq (add_halves ε))
  · simpa using ha j
  · simpa using hb j
end PureShimuraBounds.Z
