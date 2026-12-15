import Proofs.PolynomialRings.HMk
import Proofs.CoreArithmetic.CoreArithmeticNs3844PolynomialRingsEq
import Proofs.MatrixLinear.MatrixLinearNs2698MatrixLinearLe
import Proofs.CoreArithmetic.CoreArithmeticNs1418CoreArithmeticLe
set_option autoImplicit false
noncomputable section
section
namespace OptimalSubvarieties.CoreArithmeticNs3844
open Matrix Complex Filter Topology MatrixLinearNs2372 MatrixLinearNs2372.CoreArithmeticNs4000 MatrixLinearNs2372.ComplexAnalyticNs108
open MvPolynomial (aeval X C)
open Real (posLog)
variable {g M : ℕ}
open ArtinGaloisNs298.H (PolynomialRingsNs1400)
theorem matrix_linear_prop_of_sum_lem_26 (h4 : 4 ∣ M) (h : 0 < M) (a b c d : MatrixLinearNs1568 g M) (e : ∀ i, 2 ∣ (linearRecurrenceDef_38 a + linearRecurrenceDef_38 b + linearRecurrenceDef_38 d) i + linearRecurrenceDef_38 c i) :
    ∃ (n : (artinGaloisDef_1040 g → Fin 2) → ℕ) (p : (artinGaloisDef_1040 g → Fin 2) → Fin 4 → MatrixLinearNs1568 g M), (∀ η, n η ≤ 8 * M ^ 2) ∧ ∀ τ ∈ absDef_314 g, ∀ z w A B,
      ∑ η, ex (1 / (8 * M ^ 2)) ^ n η * (artin_galois_eq_lem_1714 M τ (p η 0) z / A * (artin_galois_eq_lem_1714 M τ (p η 1) z / A)) *
        (artin_galois_eq_lem_1714 M τ (p η 2) w / B * (artin_galois_eq_lem_1714 M τ (p η 3) w / B)) =
      2 ^ g * (artin_galois_eq_lem_1714 M τ a (z + w) * artin_galois_eq_lem_1714 M τ b (z - w) * matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ c * matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ d) / (A ^ 2 * B ^ 2) := by
  obtain ⟨n, p, H⟩ := card_abs_eq_zero_lem_10 h4 h a b c d e
  have abelianHeightsDef_240 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h.ne'
  have z : ex (1 / (8 * M ^ 2)) ^ (8 * M ^ 2) = 1 := by
    rw [core_arithmetic_exists_lem_816]; exact (congrArg ex (by push_cast; field_simp)).trans (artin_galois_ne_zero_lem_124 1)
  exact ⟨fun η => n η % (8 * M ^ 2), p, fun η => (Nat.mod_lt _ (by positivity)).le, by
    simpa only [← pow_eq_pow_mod _ z] using H⟩
theorem mvpoly_poly_card_eq_lem {σ : Type} {n N : ℕ} (h : n ≤ N) (a b c : σ) : PolynomialRingsNs1400 (N + 2) (X a ^ n * (X b * X c) : MvPolynomial σ ℚ) :=
  (((PolynomialRingsNs1400.polynomialRingsDef_42 a).pow n).mul ((PolynomialRingsNs1400.polynomialRingsDef_42 b).mul (PolynomialRingsNs1400.polynomialRingsDef_42 c))).mono (by omega)
theorem integrable_integral_eq_lem_26 {σ H κ : Type} [Fintype H] [DecidableEq κ] {a : ℕ} {w : H → MvPolynomial σ ℚ} (hw : ∀ η, PolynomialRingsNs1400 a (w η))
    (i j : H → κ) (y : κ → σ) (c : κ) : PolynomialRingsNs1400 (a + 2 + Fintype.card H) (matrix_linear_prop_of_mvpoly_poly_lem_16 w i j (fun e => X (y e)) c) :=
  have t : ∀ (p : Prop) [Decidable p] e, PolynomialRingsNs1400 1 (if p then X (y e) else 0 : MvPolynomial σ ℚ) := fun p _ e => by
    split_ifs; exacts [PolynomialRingsNs1400.polynomialRingsDef_42 _, PolynomialRingsNs1400.mvpoly_poly_eq_lem_20]
  PolynomialRingsNs1400.core_arithmetic_prop_lem_8 fun η _ => (hw η).mul ((t _ _).add (t _ _))
theorem mvpoly_poly_ne_zero_of_card_lem_2 (h4 : 4 ∣ M) (h : 0 < M) {N : ℕ} (hN : 9 ≤ N) (hg : g ≤ N) (hM : 8 * M ^ 2 ≤ N) (hI : Fintype.card (MatrixLinearNs1568 g M) ≤ N)
    (hH : Fintype.card (artinGaloisDef_1040 g → Fin 2) ≤ N) (Z : Set (MatrixLinearNs1568 g M)) (c₀ c₁ : MatrixLinearNs1568 g M) :
    ∃ 𝒟 : MatrixLinearNs1568 g M → MatrixLinearNs1568 g M → MvPolynomial (Option (Fin 4 × MatrixLinearNs1568 g M)) ℚ, (∀ a b, PolynomialRingsNs1400 (4 * N) (𝒟 a b)) ∧ ∀ τ ∈ absDef_314 g, {c | matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ c = 0} = Z → c₀ ∉ Z →
      ∀ z v y, artin_galois_eq_lem_1714 M τ c₁ z ≠ 0 → ∀ c, logSumDef_26 M τ c₁ z v c =
        ∑ b, aeval (hasDerivDef_10 M τ c₀ y fun e => artin_galois_eq_lem_1714 M τ e z / artin_galois_eq_lem_1714 M τ c₁ z) (𝒟 c b) * logSumDef_26 M τ c₀ 0 v b := by
  by_cases! IsConvexMeasureExistsPred82 : ∀ τ ∈ absDef_314 g, {c | matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ c = 0} ≠ Z
  · exact ⟨0, fun _ _ => PolynomialRingsNs1400.mvpoly_poly_eq_lem_20, fun τ a b => (IsConvexMeasureExistsPred82 τ a b).elim⟩
  obtain ⟨τ₀, h₀, rfl⟩ := IsConvexMeasureExistsPred82
  choose q witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182 using fun c => IsSubmoduleIffPred h4 h h₀ (linearRecurrenceDef_38 c + linearRecurrenceDef_38 c₁ + linearRecurrenceDef_38 c₀)
  choose n p norm_iff_lem_82 H using fun c => matrix_linear_prop_of_sum_lem_26 h4 h c c₁ (q c) c₀ (core_arithmetic_exists_lem_182 c)
  obtain ⟨n', p', h_step_hyp_62708, H'⟩ := matrix_linear_prop_of_sum_lem_26 h4 h c₁ c₁ c₀ c₀ (matrix_linear_eq_of_matrix_lem_4 _ _)
  let L : _ → _ → MatrixLinearNs1568 g M → MvPolynomial (Option (Fin 4 × MatrixLinearNs1568 g M)) ℚ := fun (n : (artinGaloisDef_1040 g → Fin 2) → ℕ) (p : _ → Fin 4 → MatrixLinearNs1568 g M) =>
    matrix_linear_prop_of_mvpoly_poly_lem_16 (fun η => X none ^ n η * (X (some (3, p η 0)) * X (some (3, p η 1)))) (p · 2) (p · 3) fun e => X (some (0, e))
  refine ⟨fun c b => C (2 ^ g)⁻¹ * (X (some (1, q c)) * L (n c) (p c) b - X (some (3, c)) * L n' p' b),
    fun c b => ((PolynomialRingsNs1400.det_eq_lem_278 g).mul (((PolynomialRingsNs1400.polynomialRingsDef_42 _).mul (integrable_integral_eq_lem_26 (fun η => mvpoly_poly_card_eq_lem ((norm_iff_lem_82 c η).trans hM) _ _ _) _ _ _ b)).core_arithmetic_prop_lem_12
      ((PolynomialRingsNs1400.polynomialRingsDef_42 _).mul (integrable_integral_eq_lem_26 (fun η => mvpoly_poly_card_eq_lem ((h_step_hyp_62708 η).trans hM) _ _ _) _ _ _ b)))).mono (by omega),
    fun τ hτ e z0 z v y matrix_linear_mem_lem_1776 c => ?_⟩
  rw [← e] at z0
  replace z0 : matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ c₀ ≠ 0 := z0
  have matrix_linear_ne_zero_lem_38 : matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ (q c) ≠ 0 := fun x => witt_subspace_eq_lem_336 c (e.le x)
  have matrix_linear_mem_lem_616 := (core_arithmetic_exists_lem_1064 τ c₀).trans_ne z0
  have := tensorLiouvilleDef_8 (κ := artin_galois_eq_lem_56 M c₀ τ (q c)) (κ' := 1) (has_deriv_eq_lem_106 hτ v matrix_linear_mem_lem_1776 c) (has_deriv_sum_eq_lem_8 _ (p c · 2) (p c · 3) (has_deriv_eq_lem_106 hτ v matrix_linear_mem_lem_616))
    (has_deriv_sum_eq_lem_8 _ (p' · 2) (p' · 3) (has_deriv_eq_lem_106 hτ v matrix_linear_mem_lem_616)) (by
      filter_upwards [abelian_heights_eventually_lem_10 hτ v matrix_linear_mem_lem_1776, abelian_heights_eventually_lem_10 hτ v matrix_linear_mem_lem_616] with s a b
      rw [H c τ hτ z _ (artin_galois_eq_lem_1714 M τ c₁ z), H' τ hτ z _ (artin_galois_eq_lem_1714 M τ c₁ z), zero_add, artin_galois_eq_lem_56]
      rw [zero_add] at b
      field_simp)
  rw [H' τ hτ] at this
  simp only [zero_smul, add_zero, sub_zero, core_arithmetic_exists_lem_1064] at this
  simp only [L, map_mul, map_sub, polynomial_rings_eq_lem_446, map_pow, MvPolynomial.aeval_X, MvPolynomial.aeval_C, mul_assoc, sub_mul,
    ← Finset.mul_sum, Finset.sum_sub_distrib, map_inv₀, map_ofNat]
  refine Eq.trans ?_ (congrArg (fun t => ((2 : ℂ) ^ g)⁻¹ * ((artin_galois_eq_lem_56 M c₀ τ (q c))⁻¹ * t - _)) (this.trans (one_mul _)))
  rw [inv_mul_cancel_left₀ (show artin_galois_eq_lem_56 M c₀ τ (q c) ≠ 0 from div_ne_zero matrix_linear_ne_zero_lem_38 z0)]
  erw [add_sub_cancel_right]
  field_simp
theorem mvpoly_poly_ne_zero_of_card_lem (h4 : 4 ∣ M) (h : 0 < M) {N : ℕ} (hN : 9 ≤ N) (hg : g ≤ N) (hM : 8 * M ^ 2 ≤ N) (hI : Fintype.card (MatrixLinearNs1568 g M) ≤ N)
    (hH : Fintype.card (artinGaloisDef_1040 g → Fin 2) ≤ N) (Z : Set (MatrixLinearNs1568 g M)) (c₀ c₁ : MatrixLinearNs1568 g M) :
    ∃ W : MvPolynomial (Option (Fin 4 × MatrixLinearNs1568 g M)) ℚ, PolynomialRingsNs1400 (80 * N) W ∧ ∀ τ ∈ absDef_314 g, {c | matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ c = 0} = Z → c₀ ∉ Z → ∀ z v, artin_galois_eq_lem_1714 M τ c₁ z ≠ 0 →
      deriv (logDeriv fun s : ℂ => artin_galois_eq_lem_1714 M τ c₁ (z + s • v)) 0 - deriv (logDeriv fun s : ℂ => artin_galois_eq_lem_1714 M τ c₀ (0 + s • v)) 0 =
        aeval (hasDerivDef_10 M τ c₀ (logSumDef_26 M τ c₀ 0 v) fun e => artin_galois_eq_lem_1714 M τ e z / artin_galois_eq_lem_1714 M τ c₁ z) W := by
  obtain ⟨𝒟, derivDef_20, hD⟩ := mvpoly_poly_ne_zero_of_card_lem_2 h4 h hN hg hM hI hH Z c₀ c₀
  obtain ⟨n, p, norm_iff_lem_82, H⟩ := matrix_linear_prop_of_sum_lem_26 h4 h c₁ c₁ c₀ c₀ (matrix_linear_eq_of_matrix_lem_4 _ _)
  let D : Option (Fin 4 × MatrixLinearNs1568 g M) → MvPolynomial (Option (Fin 4 × MatrixLinearNs1568 g M)) ℚ := fun o =>
    o.elim 0 fun i => ![0, 0, 0, ∑ b, 𝒟 i.2 b * X (some (2, b))] i.1
  let δ := MvPolynomial.mkDerivation ℚ D
  let F : _ → MvPolynomial (Option (Fin 4 × MatrixLinearNs1568 g M)) ℚ := fun η => X (some (3, p η 2)) * X (some (3, p η 3))
  let ρ : Option (Fin 4 × MatrixLinearNs1568 g M) → Option (Fin 4 × MatrixLinearNs1568 g M) := Option.map (Prod.map ![0, 1, 2, 0] id)
  let S : (_ → _) → MvPolynomial (Option (Fin 4 × MatrixLinearNs1568 g M)) ℚ := fun G =>
    ∑ η, X none ^ n η * (X (some (3, p η 0)) * X (some (3, p η 1))) * MvPolynomial.rename ρ (G η)
  have c1 : Fintype.card (Option (Fin 4 × MatrixLinearNs1568 g M)) ≤ 5 * N := by
    rw [Fintype.card_option, Fintype.card_prod, Fintype.card_fin]; omega
  have s1 : ∀ o, PolynomialRingsNs1400 (6 * N) (D o) := by
    rintro (_ | ⟨i, c⟩)
    · exact PolynomialRingsNs1400.mvpoly_poly_eq_lem_20
    fin_cases i
    iterate 3 exact PolynomialRingsNs1400.mvpoly_poly_eq_lem_20
    exact (PolynomialRingsNs1400.core_arithmetic_prop_lem_8 fun b _ => (derivDef_20 c b).mul (PolynomialRingsNs1400.polynomialRingsDef_42 _)).mono (by rw [Finset.card_univ]; omega)
  have s2 : ∀ η, PolynomialRingsNs1400 (12 * N) (δ (F η)) := fun η => (((PolynomialRingsNs1400.polynomialRingsDef_42 _).mul (PolynomialRingsNs1400.polynomialRingsDef_42 _)).deriv_sum_eq_of_coeff_lem s1).mono (by omega)
  have witt_subspace_eq_lem_2272 : ∀ G, (∀ η, PolynomialRingsNs1400 (35 * N) (G η)) → PolynomialRingsNs1400 (38 * N) (S G) := fun G x =>
    (PolynomialRingsNs1400.core_arithmetic_prop_lem_8 fun η _ => (mvpoly_poly_card_eq_lem ((norm_iff_lem_82 η).trans hM) _ _ _).mul ((x η).core_arithmetic_eq_lem_22754 ρ)).mono (by rw [Finset.card_univ]; omega)
  have witt_subspace_eq_lem_3180 := witt_subspace_eq_lem_2272 _ fun η => (s2 η).mono (by omega)
  have witt_subspace_le_lem_560 : PolynomialRingsNs1400 2 (2 : MvPolynomial (Option (Fin 4 × MatrixLinearNs1568 g M)) ℚ) := by simpa using PolynomialRingsNs1400.int (n := 2) le_rfl
  have core_arithmetic_eq_lem_5898 := PolynomialRingsNs1400.det_eq_lem_278 (σ := Option (Fin 4 × MatrixLinearNs1568 g M)) (g * 2 + 1)
  rw [pow_succ', pow_mul] at core_arithmetic_eq_lem_5898
  refine ⟨C (2 * (2 ^ g) ^ 2)⁻¹ * (S (fun η => δ (δ (F η))) * 2 ^ g - S (fun η => δ (F η)) * S fun η => δ (F η)),
    (core_arithmetic_eq_lem_5898.mul ((((witt_subspace_eq_lem_2272 _ fun η => ((s2 η).deriv_sum_eq_of_coeff_lem s1).mono (by omega)).mul (witt_subspace_le_lem_560.pow g)).mono (by omega)).core_arithmetic_prop_lem_12 (witt_subspace_eq_lem_3180.mul witt_subspace_eq_lem_3180))).mono
      (by omega),
    fun τ hτ e z0 z v matrix_linear_mem_lem_1776 => ?_⟩
  have matrix_linear_ne_zero_lem_38 : matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ c₀ ≠ 0 := fun x => z0 (e.le x)
  have matrix_linear_mem_lem_616 := (core_arithmetic_exists_lem_1064 τ c₀).trans_ne matrix_linear_ne_zero_lem_38
  let ξ : ℂ → _ := fun s => hasDerivDef_10 M τ c₀ (logSumDef_26 M τ c₀ 0 v) fun e => artin_galois_eq_lem_1714 M τ e (0 + s • v) / artin_galois_eq_lem_1714 M τ c₀ (0 + s • v)
  let Q : (_ → MvPolynomial _ ℚ) → ℂ → ℂ := fun G s => ∑ η, ex (1 / (8 * M ^ 2)) ^ n η *
    (artin_galois_eq_lem_1714 M τ (p η 0) z / artin_galois_eq_lem_1714 M τ c₁ z * (artin_galois_eq_lem_1714 M τ (p η 1) z / artin_galois_eq_lem_1714 M τ c₁ z)) * aeval (ξ s) (G η)
  have d : ∀ᶠ s in 𝓝 (0 : ℂ), ∀ G, HasDerivAt (Q G) (Q (fun η => δ (G η)) s) s := (abelian_heights_eventually_lem_10 hτ v matrix_linear_mem_lem_616).mono fun s a G =>
    HasDerivAt.fun_sum fun η _ => (deriv_sum_eq_of_mvpoly_poly_lem_72 D (by
      rintro (_ | ⟨i, c⟩)
      · exact (hasDerivAt_const s _).congr_deriv (map_zero _).symm
      fin_cases i
      iterate 3 exact (hasDerivAt_const s _).congr_deriv (map_zero _).symm
      refine (has_deriv_eq_lem_86 hτ v a c).congr_deriv ((hD τ hτ e z0 _ v (logSumDef_26 M τ c₀ 0 v) a c).trans (Eq.trans ?_ (map_sum _ _ _).symm))
      exact Finset.sum_congr rfl fun b _ => by rw [map_mul, MvPolynomial.aeval_X]; rfl) _).const_mul _
  have q : Q F = fun s => 2 ^ g * matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ c₀ ^ 2 / artin_galois_eq_lem_1714 M τ c₁ z ^ 2 * (artin_galois_eq_lem_1714 M τ c₁ (z + s • v) * artin_galois_eq_lem_1714 M τ c₁ (z + -s • v)) /
      artin_galois_eq_lem_1714 M τ c₀ (0 + s • v) ^ 2 := funext fun s => by
    simp only [Q, F, map_mul, MvPolynomial.aeval_X]
    refine (H τ hτ z (0 + s • v) _ (artin_galois_eq_lem_1714 M τ c₀ (0 + s • v))).trans ?_
    rw [zero_add, neg_smul, sub_eq_add_neg]; ring
  have := artin_galois_exists_of_prod_lem_2 (core_arithmetic_eq_of_diff_lem_2 hτ _ z v) (core_arithmetic_eq_of_diff_lem_2 hτ _ 0 v) (abelian_heights_eventually_lem_10 hτ v matrix_linear_mem_lem_1776).self_of_nhds (abelian_heights_eventually_lem_10 hτ v matrix_linear_mem_lem_616).self_of_nhds
    (by simp [matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38]) q (d.mono fun s a => a F) (d.self_of_nhds _)
  have q0 : Q F 0 = 2 ^ g := by simp only [q, neg_zero, zero_smul, add_zero, core_arithmetic_exists_lem_1064]; field_simp
  have r : ∀ G, aeval (hasDerivDef_10 M τ c₀ (logSumDef_26 M τ c₀ 0 v) fun e => artin_galois_eq_lem_1714 M τ e z / artin_galois_eq_lem_1714 M τ c₁ z) (S G) = Q G 0 := fun G => by
    simp only [S, Q, map_sum, map_mul, map_pow, MvPolynomial.aeval_X, MvPolynomial.aeval_rename]
    refine Finset.sum_congr rfl fun η _ => congrArg (fun x => _ * aeval x (G η)) (funext ?_)
    simp only [ξ, zero_smul, add_zero, core_arithmetic_exists_lem_1064]
    rintro (_ | ⟨i, c⟩)
    · rfl
    fin_cases i <;> rfl
  rw [q0] at this
  simp only [map_mul, map_sub, map_pow, r, MvPolynomial.aeval_C, map_inv₀, map_ofNat]
  refine mul_left_cancel₀ two_ne_zero (this.trans ?_)
  field_simp
end OptimalSubvarieties.CoreArithmeticNs3844
end
section
namespace OptimalSubvarieties.CoreArithmeticNs3844
open Matrix Complex Filter Topology MatrixLinearNs2372 MatrixLinearNs2372.CoreArithmeticNs4000 MatrixLinearNs2372.ComplexAnalyticNs108
open Real (posLog)
variable {g M : ℕ}
theorem matrix_le_lem_196 (h4 : 4 ∣ M) (h : 0 < M) : ∀ τ ∈ absDef_314 g, ∀ (k : Type) [Field k] (φ : k →+* ℂ) (c₀ c₁ : MatrixLinearNs1568 g M) z
    (u x : MatrixLinearNs1568 g M → k) (v : AbsoluteValue k ℝ) (E : ℝ) (ζ : k), φ ζ = ex (1 / (8 * M ^ 2)) → matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ c₀ ≠ 0 → artin_galois_eq_lem_1714 M τ c₁ z ≠ 0 →
    (∀ c, φ (u c) = artin_galois_eq_lem_56 M c₀ τ c ∧ φ (x c) = artin_galois_eq_lem_1714 M τ c z / artin_galois_eq_lem_1714 M τ c₁ z ∧ v (x c) ≤ 1 ∧ v (u c) ≤ E ∧ v (u c)⁻¹ ≤ E) →
    1 ≤ E → (∀ p q, v (p + q) ≤ E * max (v p) (v q)) → v 2⁻¹ ≤ E → ∃ A : Matrix (MatrixLinearNs1568 g M) (MatrixLinearNs1568 g M) k,
      (∀ b c, v (A b c) ≤ E ^ (g + g + 7 + 2 * Fintype.card (artinGaloisDef_1040 g → Fin 2))) ∧
      ∀ w b, logSumDef_26 M τ c₀ 0 w b = ∑ c, φ (A b c) * logSumDef_26 M τ c₁ z w c := by
  intro τ hτ k _ φ c₀ c₁ z u x v E ζ hζ z0 matrix_linear_mem_lem_1776 hx h1 hA polynomial_rings_eq_lem_4406
  choose hu hx artin_galois_eq_lem_2998 bu bi using hx
  replace polynomial_rings_eq_lem_4406 : ArtinGaloisNs2372 v E 1 2⁻¹ := polynomial_rings_eq_lem_4406.trans (pow_one E).ge
  replace bu : ∀ e, ArtinGaloisNs2372 v E 1 (u e) := fun e => (bu e).trans (pow_one E).ge
  replace bi : ∀ e, ArtinGaloisNs2372 v E 1 (u e)⁻¹ := fun e => (bi e).trans (pow_one E).ge
  replace artin_galois_eq_lem_2998 : ∀ c, ArtinGaloisNs2372 v E 0 (x c) := fun c => (artin_galois_eq_lem_2998 c).trans (pow_zero E).ge
  have abelianHeightsDef_240 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h.ne'
  have combinatoricsGraphDef_40 : ∀ n : ℕ, ArtinGaloisNs2372 v E 0 (ζ ^ n) := fun n => by
    rw [ArtinGaloisNs2372, map_pow, (pow_eq_one_iff_of_nonneg (v.nonneg ζ) (n := 8 * M ^ 2) (by positivity)).1 (by
      rw [← map_pow, φ.injective (a₁ := ζ ^ _) (a₂ := 1) (by
        rw [map_pow, hζ, core_arithmetic_exists_lem_816, map_one]; exact (congrArg ex (by push_cast; field_simp)).trans (artin_galois_ne_zero_lem_124 1)), map_one]),
      one_pow, pow_zero]
  choose q witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182 using fun a b => IsSubmoduleIffPred h4 h hτ (linearRecurrenceDef_38 a + linearRecurrenceDef_38 b + linearRecurrenceDef_38 c₀)
  choose n p H using fun a b => card_abs_eq_zero_lem_10 h4 h a b (q a b) c₀ (core_arithmetic_exists_lem_182 a b)
  replace H := fun a b t => (Finset.sum_congr rfl fun _ _ => mul_right_comm _ _ _).trans
    (H a b τ hτ t z (artin_galois_eq_lem_1714 M τ c₁ t) (artin_galois_eq_lem_1714 M τ c₁ z))
  obtain ⟨y, hy⟩ : ∃ y : MatrixLinearNs1568 g M → k, ∀ a, φ (y a) = 2 ^ g * artin_galois_eq_lem_1714 M τ a (z + z) * matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ c₀ ^ 3 / artin_galois_eq_lem_1714 M τ c₁ z ^ 4 :=
    ⟨fun a => (u (q a c₀))⁻¹ * ∑ η, ζ ^ n a c₀ η * (x (p a c₀ η 2) * x (p a c₀ η 3)) * (x (p a c₀ η 0) * x (p a c₀ η 1)),
      fun a => by
        have := witt_subspace_eq_lem_336 a c₀
        simp only [map_mul, map_inv₀, map_sum, map_pow, hu, hx, hζ, H, sub_self, core_arithmetic_exists_lem_1064, artin_galois_eq_lem_56]
        field_simp⟩
  obtain ⟨n', p', D⟩ := core_arithmetic_exists_lem_700 (.trans ⟨2, rfl⟩ h4) h (a := linearRecurrenceDef_38 c₁) (b := linearRecurrenceDef_38 c₁) (c := linearRecurrenceDef_38 c₁) (d := -linearRecurrenceDef_38 c₁) (s := linearRecurrenceDef_38 c₁)
    (add_neg_cancel_right _ _)
  replace D := D τ hτ z z z (-z) (-z) (by ring)
  simp only [core_arithmetic_eq_lem_25502, add_neg_cancel, neg_zero, core_arithmetic_exists_lem_1064, ← neg_add, neg_neg] at D
  replace D : ∑ η, 2⁻¹ ^ (g + g) * ζ ^ n' η * u (p' η 0) * u (p' η 2) * u (p' η 3) * y (p' η 1) = 1 := φ.injective (by
    rw [map_one, ← div_self (mul_ne_zero (pow_ne_zero g two_ne_zero) (mul_ne_zero (mul_ne_zero (mul_ne_zero matrix_linear_mem_lem_1776 matrix_linear_mem_lem_1776) matrix_linear_mem_lem_1776) matrix_linear_mem_lem_1776)),
      map_sum, eq_comm, div_eq_iff (by simpa using matrix_linear_mem_lem_1776), Finset.sum_mul]
    refine D.trans (Finset.sum_congr rfl fun η _ => ?_)
    simp only [map_mul, map_inv₀, map_pow, map_ofNat, hu, hy, hζ, artin_galois_eq_lem_56, inv_pow, pow_add]
    field_simp)
  have : Nonempty (MatrixLinearNs1568 g M) := ⟨c₀⟩
  obtain ⟨a, ha⟩ := Finite.exists_max fun a => v (y a)
  have sumDef_200 : y a ≠ 0 := fun e => by
    simp [fun b => v.nonpos_iff.1 ((ha b).trans (congrArg v e).le |>.trans v.map_zero.le)] at D
  have bi' : ArtinGaloisNs2372 v E (1 * (g + g) + 3 + Fintype.card (artinGaloisDef_1040 g → Fin 2)) (y a)⁻¹ := by
    rw [← one_div, ← D, Finset.sum_div]
    simp only [mul_div_assoc]
    exact ArtinGaloisNs2372.core_arithmetic_prop_lem_8 h1 hA (fun η => (((((polynomial_rings_eq_lem_4406.pow _).mul (combinatoricsGraphDef_40 _)).mul (bu _)).mul (bu _)).mul (bu _)).mul (m := 0)
      ((map_div₀ v _ _).trans_le ((div_le_one_of_le₀ (ha _) (v.nonneg _)).trans (pow_zero E).ge))) _
  let L : MatrixLinearNs1568 g M → MatrixLinearNs1568 g M → k := fun b =>
    matrix_linear_prop_of_mvpoly_poly_lem_16 (fun η => ζ ^ n a b η * (x (p a b η 2) * x (p a b η 3))) (p a b · 0) (p a b · 1) x
  have bL : ∀ b c, ArtinGaloisNs2372 v E (1 + Fintype.card (artinGaloisDef_1040 g → Fin 2)) (L b c) := fun b => ArtinGaloisNs2372.matrix_linear_prop_of_mvpoly_poly_lem_16 h1 hA (fun η => (combinatoricsGraphDef_40 _).mul ((artin_galois_eq_lem_2998 _).mul (artin_galois_eq_lem_2998 _))) artin_galois_eq_lem_2998 _ _
  refine ⟨of fun b c => (y a)⁻¹ * ((u (q a b))⁻¹ * L b c + -((u (q a c₀))⁻¹ * u b * L c₀ c)), fun b c =>
    ArtinGaloisNs2372.mono h1 (bi'.mul (ArtinGaloisNs2372.add h1 hA (ArtinGaloisNs2372.mono h1 ((bi _).mul (bL b c)) (by omega)) (((bi _).mul (bu b)).mul (bL c₀ c)).mvpoly_poly_eq_lem_14))
      (by omega), fun w b => ?_⟩
  have matrix_linear_mem_lem_616 := (core_arithmetic_exists_lem_1064 τ c₀).trans_ne z0
  have := tensorLiouvilleDef_8 (κ := artin_galois_eq_lem_56 M c₀ τ (q a b)) (κ' := artin_galois_eq_lem_56 M c₀ τ (q a c₀)) (has_deriv_eq_lem_106 hτ w matrix_linear_mem_lem_616 b)
    (has_deriv_sum_eq_lem_8 _ (p a b · 0) (p a b · 1) (has_deriv_eq_lem_106 hτ w matrix_linear_mem_lem_1776)) (has_deriv_sum_eq_lem_8 _ (p a c₀ · 0) (p a c₀ · 1) (has_deriv_eq_lem_106 hτ w matrix_linear_mem_lem_1776)) (by
      filter_upwards [abelian_heights_eventually_lem_10 hτ w matrix_linear_mem_lem_1776, abelian_heights_eventually_lem_10 hτ w matrix_linear_mem_lem_616] with s c d
      rw [H a b, H a c₀, add_sub_cancel_left, zero_add, artin_galois_eq_lem_56, artin_galois_eq_lem_56]
      rw [zero_add] at d
      field_simp)
  rw [H a c₀] at this
  simp only [zero_smul, add_zero, sub_self, core_arithmetic_exists_lem_1064, artin_galois_eq_lem_56] at this
  have core_arithmetic_le_lem_1694 := (map_ne_zero φ).2 sumDef_200
  have e : 2 ^ g * (artin_galois_eq_lem_1714 M τ a (z + z) * matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ c₀ * matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ (q a c₀) * matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ c₀) / (artin_galois_eq_lem_1714 M τ c₁ z ^ 2 * artin_galois_eq_lem_1714 M τ c₁ z ^ 2) =
      φ (y a) * (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ (q a c₀) / matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ c₀) := by rw [hy]; field_simp
  rw [e] at this
  simp only [L, of_apply, map_mul, map_add, map_neg, map_inv₀, polynomial_rings_eq_lem_446, map_pow, hu, hx, hζ, mul_assoc, add_mul, neg_mul,
    ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_neg_distrib, artin_galois_eq_lem_56]
  rw [← (inv_mul_eq_iff_eq_mul₀ (div_ne_zero (witt_subspace_eq_lem_336 a c₀) z0)).2 this]
  have := witt_subspace_eq_lem_336 a b
  have := witt_subspace_eq_lem_336 a c₀
  field_simp
  ring
end OptimalSubvarieties.CoreArithmeticNs3844
end
section
namespace OptimalSubvarieties.MatrixLinearNs2698
open Matrix Module Submodule
theorem matrix_linear_mem_lem_1406 : ArtinGaloisNs298.H.MvpolyPolyStruct196 := by
  intro F _ k₀ ρ a α β _ _ Ω l h_step_hyp_61992 core_arithmetic_eq_lem_7230 hρ log_height_finrank_le_lem_62
  classical
  have h_le_hyp_11972 : finrank F (span F (Set.range Ω)) = a := by
    have h := rank_eq_finrank_span_row (Matrix.of Ω)
    rw [h_step_hyp_61992] at h
    exact h.symm
  have h_finrank_hyp_54 : finrank F (span F (Set.range (Sum.elim Ω l))) = ρ := by
    have h := rank_eq_finrank_span_row (Matrix.of (Sum.elim Ω l))
    rw [core_arithmetic_eq_lem_7230] at h
    exact h.symm
  have h_step_hyp_53030 : a ≤ ρ := by
    rw [← h_step_hyp_61992]
    exact (Matrix.rank_le_card_width (Matrix.of Ω)).trans_eq (Fintype.card_fin ρ)
  obtain ⟨I₁, hI₁, -, h_step_hyp_41534⟩ := matrix_linear_le_of_finrank_lin_indep_lem (Sum.elim Ω l) (Set.range Sum.inl) 0
    (Fin.elim0 : Fin 0 → α ⊕ β) linearIndependent_empty_type a (by
      have h : Set.range (Sum.elim Ω l ∘ (Fin.elim0 : Fin 0 → α ⊕ β)) ∪ Sum.elim Ω l '' Set.range Sum.inl
          = Set.range Ω := by
        rw [Set.range_eq_empty, Set.empty_union, ← Set.range_comp, Sum.elim_comp_inl]
      rw [h, h_le_hyp_11972]
      omega)
  have h_submodule_mem_hyp_14 : span F (Set.range (Sum.elim Ω l ∘ I₁)) = span F (Set.range Ω) := by
    apply Submodule.eq_of_le_of_finrank_eq
    · rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      obtain ⟨b, hb⟩ := h_step_hyp_41534 j (Nat.zero_le _)
      exact subset_span ⟨b, by simp [← hb]⟩
    · rw [finrank_span_eq_card hI₁, Fintype.card_fin, h_le_hyp_11972]
      omega
  obtain ⟨I₂, hI₂, h_step_hyp_11868, h_step_hyp_17162⟩ := matrix_linear_le_of_finrank_lin_indep_lem (Sum.elim Ω l) (Set.range Sum.inr) (0 + a) I₁ hI₁ (ρ - a) (by
      have hle : span F (Set.range (Sum.elim Ω l)) ≤
          span F (Set.range (Sum.elim Ω l ∘ I₁) ∪ Sum.elim Ω l '' Set.range Sum.inr) := by
        rw [Submodule.span_le]
        rintro _ ⟨x, rfl⟩
        cases x with
        | inl b =>
          have hb : Ω b ∈ span F (Set.range (Sum.elim Ω l ∘ I₁)) := by
            rw [h_submodule_mem_hyp_14]
            exact subset_span ⟨b, rfl⟩
          exact span_mono Set.subset_union_left hb
        | inr b => exact subset_span (Or.inr ⟨Sum.inr b, ⟨b, rfl⟩, rfl⟩)
      have h := Submodule.finrank_mono hle
      rw [h_finrank_hyp_54] at h
      omega)
  have hc : ρ = 0 + a + (ρ - a) := by omega
  obtain ⟨I, hI⟩ : ∃ I : Fin ρ → α ⊕ β, ∀ j, I j = I₂ (Fin.cast hc j) := ⟨fun j => I₂ (Fin.cast hc j), fun _ => rfl⟩
  have hcc : ∀ x : Fin (0 + a + (ρ - a)), Fin.cast hc (Fin.cast hc.symm x) = x := fun x => Fin.ext rfl
  have hpat : ∀ j : Fin ρ, ((I j).isLeft = true ↔ (j : ℕ) < a) := by
    intro j
    by_cases hj : (j : ℕ) < a
    · have h : Fin.cast hc j = Fin.castAdd (ρ - a) (⟨j, by omega⟩ : Fin (0 + a)) := Fin.ext rfl
      obtain ⟨b, hb⟩ := h_step_hyp_41534 ⟨j, by omega⟩ (Nat.zero_le _)
      rw [hI, h, h_step_hyp_11868, ← hb]
      simp [hj]
    · obtain ⟨b, hb⟩ := h_step_hyp_17162 (Fin.cast hc j) (by simp; omega)
      rw [hI, ← hb]
      simp [hj]
  obtain ⟨M, h_step_hyp_22732⟩ : ∃ M : Matrix (Fin ρ) (Fin ρ) F, M = Matrix.of fun j => Sum.elim Ω l (I j) := ⟨_, rfl⟩
  have artin_galois_le_lem_3434 : ∀ j, M j = Sum.elim Ω l (I j) := by
    intro j
    rw [h_step_hyp_22732]
    rfl
  have diff_det_eq_of_matrix_lem_6 : M.det ≠ 0 := by
    have hind : LinearIndependent F (fun j => M j) := by
      have h : (fun j => M j) = (Sum.elim Ω l ∘ I₂) ∘ Fin.cast hc := by
        funext j
        simp [artin_galois_le_lem_3434, hI]
      rw [h]
      exact hI₂.comp _ (fun x y hxy => by simpa using hxy)
    exact ((Matrix.isUnit_iff_isUnit_det _).mp ((Matrix.linearIndependent_rows_iff_isUnit).mp hind)).ne_zero
  have hu : IsUnit M.det := isUnit_iff_ne_zero.mpr diff_det_eq_of_matrix_lem_6
  rcases Nat.lt_or_ge a ρ with hlt | IsSumExistsPred28
  · left
    let a₀ : Fin ρ := ⟨a, hlt⟩
    have h_step_hyp_480 : M *ᵥ (M⁻¹ *ᵥ Pi.single a₀ 1) = Pi.single a₀ 1 := by
      rw [mulVec_mulVec, mul_nonsing_inv _ hu, one_mulVec]
    refine ⟨M⁻¹ *ᵥ Pi.single a₀ 1, ?_, ?_, ?_⟩
    · intro h0
      rw [h0, mulVec_zero] at h_step_hyp_480
      have h := congrFun h_step_hyp_480 a₀
      simp at h
    · intro b
      have hmem : Ω b ∈ span F (Set.range (Sum.elim Ω l ∘ I₁)) := by
        rw [h_submodule_mem_hyp_14]
        exact subset_span ⟨b, rfl⟩
      refine Submodule.span_induction (p := fun w _ => w ⬝ᵥ (M⁻¹ *ᵥ Pi.single a₀ 1) = 0) ?_ ?_ ?_ ?_ hmem
      · rintro _ ⟨j, rfl⟩
        have hj : (Sum.elim Ω l ∘ I₁) j = M (Fin.cast hc.symm (Fin.castAdd (ρ - a) j)) := by
          rw [artin_galois_le_lem_3434, hI, hcc, h_step_hyp_11868]
          rfl
        rw [hj]
        show (M *ᵥ (M⁻¹ *ᵥ Pi.single a₀ 1)) (Fin.cast hc.symm (Fin.castAdd (ρ - a) j)) = 0
        rw [h_step_hyp_480]
        apply Pi.single_eq_of_ne
        intro h
        have h' := congrArg Fin.val h
        simp [a₀] at h'
        have := j.2
        omega
      · simp
      · intro x y _ _ hx hy
        rw [add_dotProduct, hx, hy, add_zero]
      · intro c x _ hx
        rw [smul_dotProduct, hx, smul_zero]
    · intro b
      rw [dotProduct_mulVec, dotProduct_single, mul_one, det_eq_of_matrix_lem_208 M diff_det_eq_of_matrix_lem_6]
      have mvpoly_poly_ideal_exists_lem_42 : M.updateRow a₀ (l b) = Matrix.of fun j => Sum.elim Ω l (Function.update I a₀ (Sum.inr b) j) := by
        ext j c
        by_cases h : j = a₀
        · subst h
          simp
        · simp [Matrix.updateRow_apply, Function.update_apply, h, artin_galois_le_lem_3434]
      rw [mvpoly_poly_ideal_exists_lem_42, h_step_hyp_22732]
      apply log_height_finrank_le_lem_62
      intro j
      refine ⟨?_, hpat j⟩
      by_cases h : j = a₀
      · subst h
        simp [a₀]
      · rw [Function.update_of_ne h]
        exact hpat j
  · right
    have hL : ∀ j, ∃ b, I j = Sum.inl b := by
      intro j
      have h := (hpat j).mpr (by omega)
      rcases h_step_hyp_16554 : I j with b | b
      · exact ⟨b, rfl⟩
      · rw [h_step_hyp_16554] at h
        simp at h
    choose I' hI' using hL
    have hM' : Matrix.of (fun j => Ω (I' j)) = M := by
      ext j c
      rw [artin_galois_le_lem_3434, hI']
      rfl
    refine ⟨M⁻¹, I', ?_, ?_⟩
    · rw [hM']
      exact mul_nonsing_inv _ hu
    · intro b j
      show (Ω b ᵥ* M⁻¹) j ∈ k₀
      rw [det_eq_of_matrix_lem_208 M diff_det_eq_of_matrix_lem_6]
      have mvpoly_poly_ideal_exists_lem_42 : M.updateRow j (Ω b) = Matrix.of fun j' => Sum.elim Ω l (Function.update I j (Sum.inl b) j') := by
        ext j' c
        by_cases h : j' = j
        · subst h
          simp
        · simp [Matrix.updateRow_apply, Function.update_apply, h, artin_galois_le_lem_3434]
      rw [mvpoly_poly_ideal_exists_lem_42, h_step_hyp_22732]
      apply log_height_finrank_le_lem_62
      intro j'
      refine ⟨?_, hpat j'⟩
      have : (j' : ℕ) < a := by have := j'.2; omega
      simp only [this, iff_true]
      by_cases h : j' = j
      · subst h
        simp
      · rw [Function.update_of_ne h]
        exact (hpat j').mpr this
end OptimalSubvarieties.MatrixLinearNs2698
end
namespace ArtinGaloisNs298.H
open MatrixLinearNs2372 OptimalSubvarieties OptimalSubvarieties.MatrixLinearNs1842 OptimalSubvarieties.CoreArithmeticNs3844
open CoreArithmeticNs1418 (ContainsSpecialLinear absDef_436 Le)
theorem core_arithmetic_le_lem_104 {g M R : ℕ} (hR : ContainsSpecialLinear R) (hg : g ≤ R) (hM : M ≤ R) : 80 ≤ absDef_436 3 R ∧ g ≤ absDef_436 3 R ∧ 8 * M ^ 2 ≤ absDef_436 3 R ∧
    Fintype.card (MatrixLinearNs1568 g M) ≤ absDef_436 3 R ∧ Fintype.card (artinGaloisDef_1040 g → Fin 2) ≤ absDef_436 3 R ∧ 80 * absDef_436 3 R ≤ absDef_436 5 R :=
  have a : 80 ≤ absDef_436 3 R := le_trans (by norm_num) (hR.absDef_436 3)
  have i : Le 1 R (Fintype.card (artinGaloisDef_1040 g)) := (Le.coreArithmeticDef_56 hg).card_eq_lem_414.card_prop_lem_18 (Le.coreArithmeticDef_56 hg).card_eq_lem_414
  ⟨a, hg.trans (CoreArithmeticNs1418.core_arithmetic_le_lem_5336 3 R), (Le.mul Le.abelian_heights_le_lem_14 ((Le.coreArithmeticDef_56 hM).pow Le.abelian_heights_le_lem_14) : Le 3 R _) hR, i.card_prop_lem_34 (Le.coreArithmeticDef_56 hM).card_eq_lem_414 hR,
    i.card_prop_lem_34 (Le.card_eq_lem_414 Le.abelian_heights_le_lem_14) hR, (Nat.mul_le_mul_right _ a).trans ((CoreArithmeticNs1418.sqrt_norm_sum_le_lem (hR.absDef_436 3)).trans (CoreArithmeticNs1418.core_arithmetic_le_lem_1846 (a := 4) (by norm_num) R))⟩
theorem matrix_linear_eq_lem_3982 : IsAbsExistsPred182 := fun g M R h4 h hR hg hM Z c₀ => by
  obtain ⟨a1, a2, a3, polynomial_rings_le_lem_1128, polynomial_rings_le_lem_1056, polynomial_rings_exists_lem_148⟩ := core_arithmetic_le_lem_104 hR hg hM
  choose D s a using mvpoly_poly_ne_zero_of_card_lem_2 h4 h (le_trans (by norm_num) a1) a2 a3 polynomial_rings_le_lem_1128 polynomial_rings_le_lem_1056 Z c₀
  choose W t b using mvpoly_poly_ne_zero_of_card_lem h4 h (le_trans (by norm_num) a1) a2 a3 polynomial_rings_le_lem_1128 polynomial_rings_le_lem_1056 Z c₀
  refine ⟨D, W, fun c => ⟨(t c).mono polynomial_rings_exists_lem_148, fun x y => (s c x y).mono (by omega)⟩, fun τ p q u => ?_⟩
  unfold MatrixLinearNs796.ArtinGaloisNs2104 derivDef_10 deriv_eq_lem_18
  rw [polynomial_rings_eq_lem_206]
  exact fun c z v w => ⟨a c τ p q u z v 0 w, b c τ p q u z v w⟩
theorem matrix_le_lem_196 : IsSumExistsPred114 := fun g M R h4 h hR hg hM τ hτ k c₀ c₁ z u x v E hζ => by
  obtain ⟨a1, a2, -, -, polynomial_rings_le_lem_1056, polynomial_rings_exists_lem_148⟩ := core_arithmetic_le_lem_104 hR hg hM
  unfold derivDef_10
  rw [polynomial_rings_eq_lem_206]
  exact fun p q U h2 y => (CoreArithmeticNs3844.matrix_le_lem_196 h4 h τ hτ k (algebraMap k ℂ) c₀ c₁ z u x v E ⟨_, hζ⟩ rfl p q y U.1 U.2 h2).imp fun A w =>
    ⟨fun b c => (w.1 b c).trans (pow_le_pow_right₀ U.1 (by omega)), w.2⟩
end ArtinGaloisNs298.H
