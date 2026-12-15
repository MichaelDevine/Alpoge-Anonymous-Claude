import Proofs.CoreArithmetic.MixedShimuraBoundsAbsLe1170
import Proofs.PolynomialRings.PolynomialRingsNs274PolynomialRingsLe
import Proofs.ArtinGalois.PolynomialRingsNs402ArtinGaloisEq
import Proofs.ArtinGalois.OptimalSubvarietiesCoreArithmeticEq

set_option autoImplicit false
noncomputable section
namespace MixedShimuraBounds.CoreArithmeticNs870
open MixedShimura MvPolynomial
open PureShimuraBounds (ContainsSpecialLinear A PolynomialRingsNs410 PolynomialRingsNs8 IsArtinGaloisEqPred1512 MatrixLinearNs44)
open PureShimuraBounds.PolynomialRingsNs274 (polynomial_rings_le_lem_1476 polynomial_rings_le_lem_102 card_supp_le_of_tot_deg_lem_6)
open MatrixLinearNs2372 (ConvexMeasureNs1122)
open MatrixLinearNs2372.CurveReduction (MatrixLinearNs1270)
open CoreArithmeticNs1418 (Le matrix_linear_prop_of_surj_lem_4)
variable {σ τ : Type} {R d : ℕ}

theorem coeff_tot_deg_eq_of_mvpoly_poly_lem_12 {P : MvPolynomial σ ℂ} (h : PolynomialRingsNs8 R P) (l : R ≤ d) (p : 1 ≤ d) {e : σ → τ} (i : Function.Injective e) : PolynomialRingsNs8 d (rename e P) :=
  ⟨((totalDegree_rename_le _ _).trans h.1).trans l, fun m => by
    by_cases z : (rename e P).coeff m = 0
    · rw [z]; exact polynomial_rings_le_lem_102 p
    obtain ⟨u, rfl, -⟩ := coeff_rename_ne_zero _ _ _ z
    rw [coeff_rename_mapDomain _ i]
    exact polynomial_rings_le_lem_1476 (h.2 u) l⟩
theorem artin_galois_eq_lem_3448 [Fintype σ] [Fintype τ] {S : (σ → ℂ) × (τ → ℂ) → Prop} (h : IsArtinGaloisEqPred1512 R S) (l : R ≤ d) (p : 1 ≤ d) :
    IsArtinGaloisEqPred1512 d fun w : Unit × (σ ⊕ τ → ℂ) => S (w.2 ∘ .inl, w.2 ∘ .inr) := fun _ w _ w' u => h () _ () _ fun P Q a b => by
  let e : σ × Unit ⊕ τ × Unit → Empty ⊕ (σ ⊕ τ) × Unit := fun x => .inr (x.map Prod.fst Prod.fst, ())
  have i : Function.Injective e := by rintro (⟨x, _⟩ | ⟨x, _⟩) (⟨y, _⟩ | ⟨y, _⟩) c <;> simp_all [e]
  have v : ∀ (w : Unit × (σ ⊕ τ → ℂ)) P, PureShimuraBounds.ev (K := ℂ) w (rename e P) = PureShimuraBounds.ev (K := ℂ) (w.2 ∘ Sum.inl, w.2 ∘ Sum.inr) P := fun w P =>
    (eval_rename e _ P).trans (congrArg (eval · P) (funext (by rintro (x | x) <;> rfl)))
  rw [← v, ← v, ← v, ← v]
  exact u _ _ (coeff_tot_deg_eq_of_mvpoly_poly_lem_12 a l p i) (coeff_tot_deg_eq_of_mvpoly_poly_lem_12 b l p i)
theorem lift [Fintype σ] (ζ : ℂ) {N : ℕ} {f : MvPolynomial σ ℂ} (h : f.totalDegree ≤ d) (n : (σ →₀ ℕ) → ℕ → ℤ) (c : ℂ)
    (b : ∀ m i, |n m i| ≤ N) (e : ∀ m, c * f.coeff m = ∑ i ∈ Finset.range (d + 1), n m i * ζ ^ i) :
    ∃ F : MvPolynomial (Unit ⊕ σ) ℤ, MatrixLinearNs1270 F (d + d) (f.support.card * ((d + 1) * N) : ℕ) ∧
      ∀ w, aeval (Sum.elim (fun _ => ζ) w) F = c * eval w f := by
  refine ⟨∑ m ∈ f.support, ∑ i ∈ Finset.range (d + 1), C (n m i) * (X (.inl ()) ^ i * ∏ k ∈ m.support, X (.inr k) ^ m k),
    fun t ρ r1 r2 => ?_, fun w => ?_⟩
  · simp only [map_sum, map_mul, map_pow, map_prod, aeval_X, eq_intCast, map_intCast]
    refine ((norm_sum_le _ _).trans (Finset.sum_le_card_nsmul _ _ ((d + 1) * N * ρ ^ (d + d)) fun m u => ((norm_sum_le _ _).trans
      (Finset.sum_le_card_nsmul _ _ (N * ρ ^ (d + d)) fun i v => ?_)).trans (by simp [mul_assoc]))).trans (by simp [mul_assoc])
    have a : ‖∏ k ∈ m.support, t (.inr k) ^ m k‖ ≤ ρ ^ d := by
      rw [norm_prod]
      refine (Finset.prod_le_prod₀ (g := fun k => ρ ^ m k) (fun _ _ => norm_nonneg _) fun k _ => (norm_pow _ _).trans_le
        (pow_le_pow_left₀ (norm_nonneg _) (r2 _) _)).trans ?_
      rw [Finset.prod_pow_eq_pow_sum]
      exact pow_le_pow_right₀ r1 ((le_totalDegree u).trans h)
    have a' : ‖t (.inl ()) ^ i‖ ≤ ρ ^ d := ((norm_pow _ _).trans_le (pow_le_pow_left₀ (norm_nonneg _) (r2 _) _)).trans
      (pow_le_pow_right₀ r1 (Nat.le_of_lt_succ (Finset.mem_range.1 v)))
    rw [norm_mul, norm_mul, pow_add, Complex.norm_intCast]
    exact mul_le_mul (by exact_mod_cast b m i) (mul_le_mul a' a (norm_nonneg _) (by positivity)) (by positivity) (by positivity)
  · simp only [map_sum, map_mul, map_pow, map_prod, aeval_X, eq_intCast, map_intCast, Sum.elim_inl, Sum.elim_inr]
    rw [eval_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← mul_assoc, e, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => (mul_assoc _ _ _).symm
theorem linear_recurrence_le_lem (norm_le_lem_130 : PureShimuraBounds.K.IsNormAbsNeZeroPred) {q : ℚ} (h : PolynomialRingsNs410 d q) : ∃ n : ℤ, |n| ≤ (d.factorial * d : ℕ) ∧ (n : ℂ) = d.factorial * q := by
  obtain ⟨P, a, b, c, e⟩ := h
  obtain ⟨u, v⟩ := (norm_le_lem_130 d q ⟨P, a, b, c, (Polynomial.aeval_algHom_apply (Rat.castHom ℂ).toIntAlgHom q P).trans
    ((congrArg _ e).trans (map_zero _))⟩).2.2.2.2.2.2 q rfl
  obtain ⟨k, hk⟩ := Nat.dvd_factorial q.den_pos u
  refine ⟨k * q.num, ?_, ?_⟩
  · rw [abs_mul, Nat.abs_cast, Nat.cast_mul]
    exact mul_le_mul (Nat.cast_le.2 (hk ▸ Nat.le_mul_of_pos_left _ q.den_pos)) v (abs_nonneg _) (Nat.cast_nonneg _)
  · have : (q.den : ℂ) ≠ 0 := Nat.cast_ne_zero.2 q.den_ne_zero
    rw [hk, Rat.cast_def]
    push_cast
    field_simp
theorem IsAbsExistsPred156 (S : TensorLiouvilleNs24) {p : S.A} (m : p ∈ S.X) {u x : S.κ → ℂ} (a : ConvexMeasureNs1122 (S.θ p) u) (n : ∀ i, u i ≠ 0 → x i ≠ 0)
    (h : ∀ P : MvPolynomial S.κ ℂ, (∀ q ∈ S.X, ∀ y, ConvexMeasureNs1122 (S.θ q) y → eval y P = 0) → eval x P = 0) : ∃ T ∈ S.X, ConvexMeasureNs1122 (S.θ T) x := by
  obtain ⟨s, s0, rfl⟩ := a
  obtain ⟨i, hi⟩ := Function.ne_iff.1 (S.model.ne p m)
  obtain ⟨T, t1, t2⟩ := S.model.polynomial_rings_prop_of_mvpoly_poly_lem_412 p m
  refine S.model.image x (fun z => n i (mul_ne_zero s0 hi) (congrFun z i)) ⟨T, t1, Finset.prod_ne_zero_iff.2 fun i v =>
    n i (mul_ne_zero s0 (Finset.prod_ne_zero_iff.1 t2 i v))⟩ fun k P b c => h P ?_
  rintro q v _ ⟨t, -, rfl⟩
  rw [OptimalSubvarieties.artin_galois_eq_zero_of_mvpoly_poly_lem_26 b, c q v, mul_zero]
theorem core_arithmetic_le_lem_2860 (m n R : ℕ) : A m (A n R) = A (m + n) R := (Function.iterate_add_apply _ _ _ _).symm
theorem matrix_linear_le_lem_576 {a : ℕ} (b : ContainsSpecialLinear R) (h : Le 99 R a) : a ≤ A 1 R :=
  have : 65536 ≤ R := b
  (matrix_linear_prop_of_surj_lem_4 b h).trans (core_arithmetic_le_lem_6708 (by omega) (by omega))
theorem artin_galois_le_lem_3480 (k R : ℕ) : R ≤ A k R := core_arithmetic_le_lem_4240 (Nat.zero_le k) R
attribute [local irreducible] PureShimuraBounds.A

theorem artin_galois_eq_lem_8274 (norm_le_lem_130 : PureShimuraBounds.K.IsNormAbsNeZeroPred) : IsPolynomialRingsEqPred898 := fun polyIdealPrimeDef polynomialRingsDef_528 b B => by
  have WittSubspaceNs1172 : ∀ k, ContainsSpecialLinear (A k b) := fun k => le_trans B (artin_galois_le_lem_3480 k b)
  obtain ⟨-, -, ζ, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38, matrix_linear_mem_lem_616, polynomialRingsDef_754, h_step_hyp_15942⟩ := polynomialRingsDef_528 (A 10 b) {z | PolynomialRingsNs410 (A 10 b) z} (WittSubspaceNs1172 10) fun _ h => h
  rw [core_arithmetic_le_lem_2860] at matrix_linear_mem_lem_1776 polynomialRingsDef_754 h_step_hyp_15942
  have l1 : A (1 + 10) b ≤ A 20 b := core_arithmetic_le_lem_4240 (by norm_num) b
  have sqrtNormIntegralDef : A 10 b ≤ A (1 + 10) b := core_arithmetic_le_lem_4240 (by norm_num) b
  have core_arithmetic_le_lem_1308 : A 1 (A (1 + 10) b) ≤ A 20 b := (core_arithmetic_le_lem_2860 _ _ _).trans_le (core_arithmetic_le_lem_4240 (by norm_num) b)
  have AbelianHeightsNs314 := WittSubspaceNs1172 (1 + 10)
  generalize A (1 + 10) b = d at *
  refine ⟨ζ, ?_, fun s e x h => ?_, fun S S' PolynomialRingsNs756 c c' supp_coeff_eq_lem_16 p p' u u' x x' r a a' hf n n' => ?_⟩
  · rw [← matrix_linear_mem_lem_616] at h_step_hyp_15942
    have : NumberField (IntermediateField.adjoin ℚ {ζ}) :=
      { to_finiteDimensional := IntermediateField.adjoin.finiteDimensional matrix_linear_ne_zero_lem_38.tower_top }
    refine ⟨_, this, fun _ => ⟨ζ, IntermediateField.mem_adjoin_simple_self ℚ ζ⟩, h_step_hyp_15942.1.trans l1, fun _ => rfl, ?_⟩
    have h := PureShimura.PolynomialRingsNs606.PolynomialRingsNs402.val_iff_lem_104 (H := d + 1) (algebraMap (IntermediateField.adjoin ℚ {ζ}) ℂ)
      (x := (⟨ζ, IntermediateField.mem_adjoin_simple_self ℚ ζ⟩ : IntermediateField.adjoin ℚ {ζ})) one_ne_zero (by
        rw [map_one, one_mul]
        rintro _ (rfl | rfl)
        · exact ⟨isIntegral_one, fun s => by rw [map_one, norm_one]; exact le_add_of_nonneg_left d.cast_nonneg⟩
        · exact ⟨matrix_linear_ne_zero_lem_38, fun s => (norm_le_lem_130 _ _ ((norm_le_lem_130 _ _ matrix_linear_mem_lem_1776).2.2.2.1 s)).1⟩)
    have h' := Real.log_le_log (Height.mulHeight₁_pos _) h
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < d + 1 by positivity)
    rw [Real.log_pow] at h'
    rw [OptimalSubvarieties.MatrixLinearNs1842.ht, Fintype.sum_unique, div_le_iff₀' (Nat.cast_pos.2 Module.finrank_pos)]
    exact h'.trans (mul_le_mul_of_nonneg_left (by linarith [(Nat.cast_le (α := ℝ)).2 l1]) (Nat.cast_nonneg _))
  · obtain ⟨q, -, -, rfl⟩ := polynomialRingsDef_754 x (polynomial_rings_le_lem_1476 h (artin_galois_le_lem_3480 10 b))
    exact (Polynomial.aeval_algHom_apply (s : ℂ →+* ℂ).toRatAlgHom ζ q).symm.trans (congrArg (Polynomial.aeval · q) e)
  have c2 : Fintype.card (S.κ ⊕ S'.κ) ≤ A 1 b := matrix_linear_le_lem_576 B (by rw [Fintype.card_sum]; exact Le.add (Le.coreArithmeticDef_56 c) (Le.coreArithmeticDef_56 c'))
  have id := ((polyIdealPrimeDef Unit _ (A 1 b) _ () (WittSubspaceNs1172 1) (Nat.zero_le _) c2 (artin_galois_eq_lem_3448 supp_coeff_eq_lem_16 (artin_galois_le_lem_3480 1 b) (le_trans (by norm_num) (WittSubspaceNs1172 1)))).2 _
    (Or.inl rfl)).2 (·.elim)
  rw [core_arithmetic_le_lem_2860] at id
  have key : ∀ f : MvPolynomial (S.κ ⊕ S'.κ) ℂ, (∀ q q' y y', PolynomialRingsNs756.R q q' → ConvexMeasureNs1122 (S.θ q) y → ConvexMeasureNs1122 (S'.θ q') y' →
      eval (Sum.elim y y') f = 0) → eval (Sum.elim x x') f = 0 := fun f h => by
    refine (id.le.trans (Ideal.span_le.2 ?_) : _ ≤ RingHom.ker (eval (Sum.elim x x'))) fun w ⟨q, q', r, a, a'⟩ =>
      (congrArg (eval · f) (Sum.elim_comp_inl_inr w).symm).trans (h q q' _ _ r a a')
    rintro g ⟨g1, g2, coreArithmeticDef_2204⟩
    choose q witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182 matrix_linear_ne_zero_lem_334 using fun m => polynomialRingsDef_754 _ (coreArithmeticDef_2204 m)
    choose k linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500 using fun m i => linear_recurrence_le_lem norm_le_lem_130 (core_arithmetic_exists_lem_182 m i)
    obtain ⟨F, f1, f2⟩ := lift ζ (g2.trans sqrtNormIntegralDef) k d.factorial linear_recurrence_eq_lem_486 fun m => by
      rw [← matrix_linear_ne_zero_lem_334, Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le (witt_subspace_eq_lem_336 m)), Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [linear_recurrence_eq_lem_500, Rat.smul_def, mul_assoc]
    have matrixLinearDef_936 : eval (Sum.elim u u') g = 0 := g1 _ ⟨p, p', r, a, a'⟩
    have D : ∀ {j}, Le j d d := Le.coreArithmeticDef_56 le_rfl
    have := hf F (fun t ρ r1 r2 => (f1 t ρ r1 r2).trans (mul_le_mul (by
      exact_mod_cast ((matrix_linear_le_lem_576 AbelianHeightsNs314 (Le.mul (Le.core_arithmetic_le_lem_78 (card_supp_le_of_tot_deg_lem_6 (c2.trans ((core_arithmetic_le_lem_4240 (by norm_num) b).trans sqrtNormIntegralDef)) (g2.trans sqrtNormIntegralDef))
        (Le.pow (Le.add D Le.abelian_heights_le_lem_14) (Le.add D Le.abelian_heights_le_lem_14))) (Le.mul (Le.add D Le.abelian_heights_le_lem_14) (Le.mul (Le.core_arithmetic_eq_lem_178 D) D)))).trans core_arithmetic_le_lem_1308).trans
        Nat.lt_two_pow_self.le) (pow_le_pow_right₀ r1 ((matrix_linear_le_lem_576 AbelianHeightsNs314 (Le.add D D)).trans core_arithmetic_le_lem_1308)) (by positivity) (by positivity)))
      (by rw [f2, matrixLinearDef_936, mul_zero])
    rw [f2] at this
    exact (mul_eq_zero.1 this).resolve_left (Nat.cast_ne_zero.2 d.factorial_ne_zero)
  obtain ⟨T, t1, t2⟩ := IsAbsExistsPred156 S (PolynomialRingsNs756.mem _ _ r).1 a n fun P h => (eval_rename Sum.inl (Sum.elim x x') P).symm.trans
    (key _ fun q q' y y' r a _ => (eval_rename _ _ _).trans (h q (PolynomialRingsNs756.mem _ _ r).1 y a))
  obtain ⟨T', matrix_linear_le_lem_2088, matrix_linear_lt_lem_352⟩ := IsAbsExistsPred156 S' (PolynomialRingsNs756.mem _ _ r).2.1 a' n' fun P h => (eval_rename Sum.inr (Sum.elim x x') P).symm.trans
    (key _ fun q q' y y' r _ a => (eval_rename _ _ _).trans (h q' (PolynomialRingsNs756.mem _ _ r).2.1 y' a))
  obtain ⟨𝓡, -, cl⟩ := PolynomialRingsNs756.cl
  refine ⟨T, T', ?_, t2, matrix_linear_lt_lem_352⟩
  obtain ⟨s, s0, rfl⟩ := t2
  obtain ⟨s', s1, rfl⟩ := matrix_linear_lt_lem_352
  refine (cl T t1 T' matrix_linear_le_lem_2088 s s' s0 s1).1 fun f m => key f ?_
  rintro q q' _ _ r ⟨t, t0, rfl⟩ ⟨t', t1, rfl⟩
  exact (cl q (PolynomialRingsNs756.mem _ _ r).1 q' (PolynomialRingsNs756.mem _ _ r).2.1 t t' t0 t1).2 r f m
end MixedShimuraBounds.CoreArithmeticNs870
