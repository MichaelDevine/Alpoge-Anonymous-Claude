import Proofs.PolynomialRings.ComplexAnalyticNs108PolynomialRingsStruct336
import Proofs.PolynomialRings.MatrixLinearNs2372MatrixLinearExists
import Proofs.CoreArithmetic.CoreArithmeticNs3844CoreArithmeticEq
set_option autoImplicit false

noncomputable section
namespace MatrixLinearNs2372.CoreArithmeticNs3844
open Matrix Complex Filter Topology MatrixLinearNs2372.ComplexAnalyticNs108 MatrixLinearNs2372.CoreArithmeticNs4000 MatrixLinearNs2372.PolynomialRingsNs244
open MvPolynomial (eval C X aeval monomial)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

theorem matrix_linear_eq_lem_136 {κ : Type} {P : MvPolynomial κ ℂ} {k : ℕ} (h : P.IsHomogeneous k) (s : ℂ) (x : κ → ℂ) :
    eval (s • x) P = s ^ k * eval x P := by
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  simp only [h.degree_eq_sum_deg_support hm, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum]
  ring

theorem finrank_abs_zmod_ne_zero_lem (a2 : F.IsAbsExistsPred170) {K : Subfield ℂ} (hK : Countable K) {c : ℂ}
    (h : ∀ σ : ℂ ≃+* ℂ, (∀ y ∈ K, σ y = y) → σ c = c) : c ∈ K := by
  obtain ⟨-, a, b⟩ := a2 K hK
  have al := a c ((Set.countable_singleton c).mono (by rintro _ ⟨σ, u, rfl⟩; exact h σ u))
  have x : ∀ i, IsAlgebraic K (![1, c] i) := Fin.forall_fin_two.2 ⟨isAlgebraic_one, al⟩
  obtain ⟨d, σ, s1, -, ⟨L, _, l1, sqrtNormIntegralDef⟩, s2⟩ := b (Fin 2) ![1, c] (by simp) fun i j => (x j).mul (x i).inv
  have : d ≤ 1 := Fin.subsingleton_iff_le_one.1 ⟨fun i j => s2 i j ⟨1, one_ne_zero, funext
    (Fin.forall_fin_two.2 ⟨by simp, by simp [h _ (s1 i), h _ (s1 j)]⟩)⟩⟩
  obtain rfl := IntermediateField.finrank_eq_one_iff.1 (le_antisymm (l1.trans this) Module.finrank_pos)
  obtain ⟨y, e⟩ := IntermediateField.mem_bot.1 (sqrtNormIntegralDef 0 1)
  exact (e.trans (div_one c)).subst (motive := (· ∈ K)) y.2

theorem mvpoly_poly_card_mem_lem_2 (a2 : F.IsAbsExistsPred170) : PolynomialRingsStruct336 := by
  classical
  intro A κ _ Y θ K hK H k P
  induction hn : P.support.card using Nat.strong_induction_on generalizing P with | _ n ih =>
  intro h z
  subst hn
  have lt : ∀ {Q R : MvPolynomial κ ℂ} {m}, Q.support ⊆ P.support → R.support ⊆ P.support → m ∈ P.support →
      Q.coeff m = R.coeff m → (Q - R).support ⊂ P.support := fun a b c d => (Finset.ssubset_iff_of_subset
    ((MvPolynomial.support_sub _ _ _).trans (Finset.union_subset a b))).2 ⟨_, c, by simp [d]⟩
  have hs : ∀ {Q : MvPolynomial κ ℂ} (c : ℂ), Q.IsHomogeneous k → (c • Q).IsHomogeneous k := fun c =>
    (MvPolynomial.homogeneousSubmodule κ ℂ k).smul_mem c
  obtain rfl | ne := eq_or_ne P 0
  · exact zero_mem _
  obtain ⟨m, hm⟩ := MvPolynomial.ne_zero_iff.1 ne
  obtain ⟨Q, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334, core_arithmetic_exists_lem_1208, polynomial_rings_eq_lem_2634⟩ : ∃ Q : MvPolynomial κ ℂ, P.coeff m • Q = P ∧ Q.coeff m = 1 ∧ Q.support ⊆ P.support ∧
      Q.IsHomogeneous k ∧ ∀ τ ∈ Y, eval (θ τ) Q = 0 := ⟨(P.coeff m)⁻¹ • P, smul_inv_smul₀ hm P, by simp [hm],
    MvPolynomial.support_smul, hs _ h, fun τ a => by simp [z τ a]⟩
  by_cases! c : ∀ σ : ℂ ≃+* ℂ, (∀ y ∈ K, σ y = y) → MvPolynomial.map σ.toRingHom Q - Q = 0
  · exact witt_subspace_eq_lem_336 ▸ Submodule.smul_mem _ _ (Submodule.subset_span ⟨core_arithmetic_exists_lem_1208, fun m => finrank_abs_zmod_ne_zero_lem a2 hK fun σ a =>
      (MvPolynomial.coeff_map σ.toRingHom Q m).symm.trans (congrArg (·.coeff m) (sub_eq_zero.1 (c σ a))), polynomial_rings_eq_lem_2634⟩)
  obtain ⟨σ, a, c⟩ := c
  have r1 := lt ((MvPolynomial.support_map_subset σ.toRingHom Q).trans matrix_linear_ne_zero_lem_334) matrix_linear_ne_zero_lem_334 (MvPolynomial.mem_support_iff.2 hm)
    (by simp [MvPolynomial.coeff_map, core_arithmetic_exists_lem_182])
  have r2 := (core_arithmetic_exists_lem_1208.map σ.toRingHom).sub core_arithmetic_exists_lem_1208
  have matrix_linear_le_lem_238 : ∀ τ ∈ Y, eval (θ τ) (MvPolynomial.map σ.toRingHom Q - Q) = 0 := fun τ b => by
    obtain ⟨p, -, u, s, v, w⟩ := H σ.symm (fun y x => σ.symm_apply_eq.2 (a y x).symm) τ b
    have := polynomial_rings_eq_lem_2634 p u
    rw [w, matrix_linear_eq_lem_136 core_arithmetic_exists_lem_1208, mul_eq_zero, or_iff_right (pow_ne_zero k v)] at this
    rw [map_sub, polynomial_rings_eq_lem_2634 τ b, sub_zero, ← map_zero σ.toRingHom, ← this, MvPolynomial.map_eval]
    congr 2; funext i; simp
  generalize MvPolynomial.map σ.toRingHom Q - Q = R at *
  obtain ⟨j, hj⟩ := MvPolynomial.ne_zero_iff.1 c
  rw [← sub_add_cancel P ((P.coeff j / R.coeff j) • R)]
  exact add_mem (ih _ (Finset.card_lt_card (lt subset_rfl (MvPolynomial.support_smul.trans r1.1)
    (r1.1 (MvPolynomial.mem_support_iff.2 hj)) (by simp [hj]))) _ rfl (h.sub (hs _ r2)) fun τ b => by simp [z τ b, matrix_linear_le_lem_238 τ b])
    (Submodule.smul_mem _ _ (ih _ (Finset.card_lt_card r1) R rfl r2 matrix_linear_le_lem_238))

theorem matrix_linear_ne_zero_lem_140 (a : ℂ) (n : ℕ) : ex a ^ n = ex (n * a) := by rw [← zpow_natCast, ← polynomial_rings_eq_lem_1718, Int.cast_natCast]
theorem artin_galois_eq_lem_3402 {M : ℕ} : hasDerivDef_8 M = ex (1 / (8 * M ^ 2)) ^ 4 := by
  rw [hasDerivDef_8, matrix_linear_ne_zero_lem_140]; congr 1; push_cast; ring

theorem artin_galois_eq_lem_1176 (dq : PolynomialRingsStruct336) (t0 : MatrixLinearNs2180) : IsMvpolyPolyExistsPred210 := by
  rintro g M ⟨-, ⟨𝒯, ⟨M0, -, -, c, -, -, -, -, -, -, B⟩, hT⟩, g1, -⟩ c₀
  have hz := artin_galois_eq_lem_3402 (M := M)
  generalize ex (1 / (8 * M ^ 2)) = ζ at *
  let φ : MvPolynomial (Option (MatrixLinearNs1568 g M)) ℤ →+* MvPolynomial (MatrixLinearNs1568 g M) ℂ := (aeval fun o => o.elim (C ζ) X : _ →ₐ[ℤ] _).toRingHom
  have e : ∀ x f, aeval (fun o : Option (MatrixLinearNs1568 g M) => o.elim ζ x) f = eval x (φ f) := fun x =>
    RingHom.congr_fun (MvPolynomial.ringHom_ext' (f := (aeval fun o : Option (MatrixLinearNs1568 g M) => o.elim ζ x : _ →ₐ[ℤ] ℂ).toRingHom)
      (g := (eval x).comp φ) (RingHom.ext_int _ _) fun o => by cases o <;> simp [φ])
  obtain ⟨𝓔, hE⟩ := IsNoetherian.noetherian (⨅ τ ∈ {τ ∈ absDef_314 g | matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ c₀ ≠ 0}, RingHom.ker ((eval (artin_galois_eq_lem_56 M c₀ τ)).comp φ))
  replace hE : ∀ f, f ∈ Ideal.span (𝓔 : Set _) ↔ ∀ τ ∈ absDef_314 g, matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ c₀ ≠ 0 → eval (artin_galois_eq_lem_56 M c₀ τ) (φ f) = 0 := fun f => by
    rw [Ideal.span, hE]; simp
  simp only [e]
  refine ⟨𝓔, fun τ a b f c => (hE f).1 (Ideal.subset_span c) τ a b, fun x hx ⟨T, t1, t2⟩ => ?_⟩
  replace hx : ∀ F ∈ φ.range, (∀ τ ∈ absDef_314 g, matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ c₀ ≠ 0 → eval (artin_galois_eq_lem_56 M c₀ τ) F = 0) → eval x F = 0 := by
    rintro _ ⟨f, rfl⟩ a
    exact (Ideal.span_le (I := RingHom.ker ((eval x).comp φ))).2 hx ((hE f).2 a)
  have coreArithmeticDef_942 : ∀ c, X c ∈ φ.range := fun c => ⟨X (some c), by simp [φ]⟩
  have xC : ∀ a ∈ Subring.closure {ζ}, C a ∈ φ.range := (Subring.closure_le (t := φ.range.comap C)).2
    (Set.singleton_subset_iff.2 ⟨X none, by simp [φ]⟩)
  have one : x c₀ - 1 = 0 := by simpa using hx _ (sub_mem (coreArithmeticDef_942 c₀) (one_mem _)) fun τ _ b => by simp [artin_galois_eq_lem_56, b]
  obtain ⟨τ, a, s, -, rfl⟩ := B.image x ⟨T, (hT T).2 t1, Finset.prod_ne_zero_iff.2 t2⟩ fun k P h z => by
    refine (Submodule.span_le (p := (RingHom.ker (eval x)).restrictScalars ℂ)).2 ?_
      (dq _ _ (absDef_314 g) (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M) (Subfield.closure {ζ}) (Cardinal.mk_le_aleph0_iff.1
        ((Subfield.cardinalMk_closure_le_max _).trans (max_le Cardinal.mk_le_aleph0 le_rfl))) (fun σ u p v =>
          ((t0 g M M0 g1).1 σ (by rw [hz, map_pow, u ζ (Subfield.subset_closure rfl)]) p v).imp
            fun _ w => w.elim fun _ w => w.2) k P h z)
    rintro Q ⟨witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334⟩
    have mono : ∀ m, ∃ b ≠ 0, C b ∈ φ.range ∧ C b * monomial m (Q.coeff m) ∈ φ.range := fun m => by
      obtain ⟨u, hu, v, core_arithmetic_eq_lem_15176, w⟩ := Subfield.mem_closure_iff.1 (core_arithmetic_exists_lem_182 m)
      obtain rfl | v0 := eq_or_ne v 0
      · exact ⟨1, one_ne_zero, one_mem _, by rw [← w, div_zero, map_zero, mul_zero]; exact zero_mem _⟩
      refine ⟨v, v0, xC v core_arithmetic_eq_lem_15176, ?_⟩
      rw [MvPolynomial.monomial_eq, ← mul_assoc, ← map_mul, ← w, mul_div_cancel₀ _ v0]
      exact mul_mem (xC u hu) (prod_mem fun i _ => pow_mem (coreArithmeticDef_942 i) _)
    obtain ⟨b, matrix_linear_eq_lem_4104, -, mvpoly_poly_eq_lem_1986⟩ := Finset.sum_induction (s := Q.support) (fun m => monomial m (Q.coeff m))
      (fun F => ∃ b ≠ 0, C b ∈ φ.range ∧ C b * F ∈ φ.range) (fun F G ⟨a, a0, a1, a2⟩ ⟨b, matrix_linear_eq_lem_4104, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ =>
        ⟨a * b, mul_ne_zero a0 matrix_linear_eq_lem_4104, by
          rw [map_mul, mul_add, mul_assoc _ _ G, mul_comm (C a) (C b), mul_assoc]
          exact ⟨mul_mem mvpoly_poly_eq_lem_1986 a1, add_mem (mul_mem mvpoly_poly_eq_lem_1986 a2) (mul_mem a1 polynomial_rings_eq_lem_4406)⟩⟩)
      ⟨1, one_ne_zero, one_mem _, by rw [mul_zero]; exact zero_mem _⟩ fun m _ => mono m
    rw [← Q.as_sum] at mvpoly_poly_eq_lem_1986
    have := hx _ mvpoly_poly_eq_lem_1986 fun τ a _ => by
      rw [map_mul, show artin_galois_eq_lem_56 M c₀ τ = (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ c₀)⁻¹ • matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ from funext fun _ => div_eq_inv_mul _ _, matrix_linear_eq_lem_136 witt_subspace_eq_lem_336,
        matrix_linear_ne_zero_lem_334 τ a, mul_zero, mul_zero]
    rw [map_mul, MvPolynomial.eval_C] at this
    exact (mul_eq_zero.1 this).resolve_left matrix_linear_eq_lem_4104
  replace one : s * matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ c₀ = 1 := sub_eq_zero.1 one
  exact ⟨τ, a, right_ne_zero_of_mul_eq_one one, funext fun c => by
    rw [artin_galois_eq_lem_56, div_eq_inv_mul, ← eq_inv_of_mul_eq_one_left one]; rfl⟩

theorem matrix_exists_lem_76 {N : ℕ} {A : AbelianHeightsNs14 g ℤ} (h : TensorLiouvilleNs68 N A 1) (a : ArtinGaloisFramesNs g) : ∃ n, A *ᵥ a = a + (N : ℤ) • n := by
  choose B hB using h
  exact ⟨of B *ᵥ a, by rw [← smul_mulVec, ← show A - 1 = (N : ℤ) • of B from Matrix.ext hB, sub_mulVec, one_mulVec]; abel⟩
theorem artin_galois_eq_lem_6160 (τ : ArtinGaloisNs1088 g) (a n : ArtinGaloisFramesNs g) {N : ℕ} (h : 0 < N) : (mvpolyPolyDef_720 τ fun i => ((a + ((2 * N : ℕ) : ℤ) • n) i : ℚ) / N) =
    ex (coreArithmeticDef_62 n a / N) * mvpolyPolyDef_720 τ fun i => (a i : ℚ) / N := by
  have := core_arithmetic_eq_lem_13900 τ a ((2 : ℤ) • n) (Int.natCast_ne_zero.2 h.ne')
  rw [smul_smul, Int.cast_natCast, mul_comm (N : ℤ)] at this
  refine this.trans (congrArg (· * _) (complex_analytic_exists_lem_2 (2 * sumDef_8 n) ?_))
  have : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h.ne'
  simp only [sumDef_8, coreArithmeticDef_62, smul_dotProduct, Pi.smul_apply, smul_eq_mul, mul_mul_mul_comm (2 : ℤ) _ 2, ← Finset.mul_sum]
  push_cast; field_simp; ring
def artinGaloisDef_324 {M : ℕ} (c : MatrixLinearNs1568 g M) : ArtinGaloisFramesNs g := fun i => ((c i : ℕ) : ℤ)
theorem core_arithmetic_eq_lem_6676 {M : ℕ} (τ : ArtinGaloisNs1088 g) (c : MatrixLinearNs1568 g M) : matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ c = mvpolyPolyDef_720 τ fun i => (artinGaloisDef_324 c i : ℚ) / M := by simp [matrix_linear_eq_zero_of_mvpoly_poly_lem_124, artinGaloisDef_324]
theorem core_arithmetic_exists_lem_744 (l : ℕ) (τ : ArtinGaloisNs1088 g) (a : ArtinGaloisFramesNs g) : coreArithmeticDef_854 (2 * l) τ a = mvpolyPolyDef_720 τ fun i => (a i : ℚ) / (4 * l : ℕ) := by
  rw [coreArithmeticDef_854]; congr 1; funext i; push_cast; ring

theorem artin_galois_eq_lem_10118 (sqrtNormIntegralDef : ArtinGaloisNs94) (artin_galois_eq_lem_10278 : IsArtinGaloisMemPred24) : IsPolynomialRingsExistsPred170 := by
  rintro g M ⟨-, ⟨𝒯, lv, -⟩, g1, -⟩ σ c₀ τ hτ τ' hτ' h0 hz hr
  have ⟨M0, MatrixLinearNs2616, _, c, _, _, _, _, _, _, B⟩ := lv
  have abelianHeightsDef_240 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 M0.ne'
  have p2 : 0 < 2 * M ^ 2 := by positivity
  obtain ⟨τ₁, u, mk, k, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := g1 σ τ hτ
  obtain ⟨r, linear_recurrence_eq_lem_320⟩ := complex_analytic_eq_lem_660 (linear_recurrence_eq_lem_500.symm.trans (show σ (hasDerivDef_8 M) = hasDerivDef_8 M by rw [artin_galois_eq_lem_3402, map_pow, hz]))
  have linear_recurrence_eq_lem_844 : k - 1 = (2 * M ^ 2 : ℕ) * r := by
    apply Int.cast_injective (α := ℂ); push_cast; field_simp at linear_recurrence_eq_lem_320; linear_combination linear_recurrence_eq_lem_320
  have matrix_linear_eq_lem_2250 : TensorLiouvilleNs68 (2 * M ^ 2) (u (2 * M ^ 2)) 1 := by
    rw [linear_recurrence_eq_lem_486]; rintro (i | i) (j | j) <;> simp only [Matrix.sub_apply, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
      fromBlocks_apply₂₂, Matrix.smul_apply, Matrix.one_apply, Sum.inl.injEq, Sum.inr.injEq] <;> (try split_ifs) <;> simp_all
  obtain ⟨κ, h_ne_zero_hyp_520, hκ⟩ := mk.val
  have n1 : ∀ c, σ (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ c) = κ * matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ₁ c := fun c => by
    obtain ⟨n, hn⟩ := matrix_exists_lem_76 matrix_linear_eq_lem_2250 (artinGaloisDef_324 c)
    rw [core_arithmetic_eq_lem_6676, hκ M _ p2 dvd_rfl, hn, show ((2 * M ^ 2 : ℕ) : ℤ) = (2 * M : ℕ) * M by push_cast; ring, mul_smul,
      artin_galois_eq_lem_6160 _ _ _ M0, ← core_arithmetic_eq_lem_6676, coreArithmeticDef_62, smul_dotProduct, smul_eq_mul, Int.cast_mul, Int.cast_natCast, mul_div_cancel_left₀ _ abelianHeightsDef_240,
      artin_galois_ne_zero_lem_124, one_mul]
  have matrix_linear_mem_lem_1776 : matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ₁ c₀ ≠ 0 := right_ne_zero_of_mul (n1 c₀ ▸ (map_ne_zero σ).2 h0)
  have matrix_linear_ne_zero_lem_38 : matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ' c₀ ≠ 0 := fun z => by simpa [artin_galois_eq_lem_56, h0, z] using hr c₀
  obtain ⟨γ, hγ, rfl⟩ := B.sep τ₁ mk.tgt τ' hτ' ⟨_, div_ne_zero matrix_linear_ne_zero_lem_38 matrix_linear_mem_lem_1776, funext fun c => by
    have := hr c
    rw [artin_galois_eq_lem_56, artin_galois_eq_lem_56, map_div₀, n1, n1, mul_div_mul_left _ _ h_ne_zero_hyp_520] at this
    rw [Pi.smul_apply, smul_eq_mul, div_mul_comm, this, div_mul_cancel₀ _ matrix_linear_ne_zero_lem_38]⟩
  obtain ⟨ε, e1, e2⟩ := polynomial_rings_mem_lem_470 sqrtNormIntegralDef γ (B.polynomial_rings_prop_of_mvpoly_poly_lem_702 γ hγ)
  rw [← e2 _ mk.tgt] at matrix_linear_ne_zero_lem_38 ⊢
  have log_sum_prod_exists_lem := polynomial_rings_eq_lem_6134 artin_galois_eq_lem_10278 mk ε (.inl (matrix_linear_eq_lem_9064 (MatrixLinearNs2616.mul_left 2) e1))
  have d : 2 * M ∣ 2 * M ^ 2 := mul_dvd_mul_left 2 (dvd_pow_self M two_ne_zero)
  have c2 : TensorLiouvilleNs68 (2 * M) (ε.1 * u (2 * M ^ 2)) 1 := mul_one (1 : AbelianHeightsNs14 g ℤ) ▸ matrix_linear_prop_of_matrix_lem_262 e1 (matrix_linear_eq_lem_9064 d matrix_linear_eq_lem_2250)
  refine ⟨_, log_sum_prod_exists_lem, polynomial_rings_dvd_lem_58 (log_sum_prod_exists_lem.core_arithmetic_ne_zero_lem_468 _ _ p2 d) c2, ?_⟩
  obtain ⟨κ, h_ne_zero_hyp_520, hκ⟩ := log_sum_prod_exists_lem.val
  obtain ⟨n, hn⟩ := matrix_exists_lem_76 c2 (artinGaloisDef_324 c₀)
  obtain ⟨k, s, hk⟩ : ∃ (k : ℕ) (s : ℤ), k + coreArithmeticDef_62 n (artinGaloisDef_324 c₀) = M * s := ⟨(-coreArithmeticDef_62 n (artinGaloisDef_324 c₀) % M).toNat, -(-coreArithmeticDef_62 n (artinGaloisDef_324 c₀) / M), by
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega)), Int.emod_def]; ring⟩
  refine ⟨8 * M * k, fun l N MatrixLinearNs996 hN a => ?_⟩
  rw [subsetEqualIndicator, subsetEqualIndicator, map_div₀, core_arithmetic_exists_lem_744, core_arithmetic_exists_lem_744, hκ _ N MatrixLinearNs996 (by convert hN using 1; ring), core_arithmetic_eq_lem_6676 τ, hκ M _ p2 dvd_rfl, hn,
    artin_galois_eq_lem_6160 _ _ _ M0, ← core_arithmetic_eq_lem_6676, mul_div_mul_left _ _ h_ne_zero_hyp_520, div_mul_eq_div_div_swap, div_eq_iff (torus_fourier_ne_zero_lem_4 _), mul_right_comm,
    matrix_linear_ne_zero_lem_140, ← artin_galois_eq_lem_10166, complex_analytic_exists_lem_2 (b := 0) s, torus_fourier_ne_zero_lem, one_mul]
  have := congrArg (Int.cast : ℤ → ℂ) hk
  push_cast at this ⊢
  field_simp
  linear_combination this

theorem artin_galois_eq_lem_8596 (m : MatrixLinearNs1428.IsComplexAnalyticEqPred322) : IsAnalyticEqPred := fun g y => (m g y).1.1

end MatrixLinearNs2372.CoreArithmeticNs3844
