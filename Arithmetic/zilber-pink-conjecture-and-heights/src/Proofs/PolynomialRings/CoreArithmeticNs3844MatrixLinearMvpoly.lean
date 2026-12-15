import Proofs.CoreArithmetic.CoreArithmeticNs3844MatrixLinear1552
set_option autoImplicit false

noncomputable section
namespace OptimalSubvarieties.CoreArithmeticNs3844
open Matrix Complex Filter Topology MatrixLinearNs2372 MatrixLinearNs2372.CoreArithmeticNs4000 MatrixLinearNs2372.ComplexAnalyticNs108
open MvPolynomial (aeval X C)
open Real (posLog)
variable {g M : ℕ}

section
variable {R S H κ : Type} [CommRing R] [CommRing S] [Fintype H] [DecidableEq κ]
def matrix_linear_prop_of_mvpoly_poly_lem_16 (w : H → R) (i j : H → κ) (y : κ → R) (b : κ) : R :=
  ∑ η, w η * ((if i η = b then y (j η) else 0) + if j η = b then y (i η) else 0)
theorem polynomial_rings_eq_lem_446 {F : Type} [FunLike F R S] [RingHomClass F R S] (f : F) (w : H → R) (i j : H → κ) (y : κ → R) (b : κ) :
    f (matrix_linear_prop_of_mvpoly_poly_lem_16 w i j y b) = matrix_linear_prop_of_mvpoly_poly_lem_16 (fun η => f (w η)) i j (fun e => f (y e)) b := by simp [matrix_linear_prop_of_mvpoly_poly_lem_16, apply_ite f]
theorem has_deriv_sum_eq_lem_8 [Fintype κ] (w : H → ℂ) (i j : H → κ) {Y : ℂ → κ → ℂ} {ω : κ → ℂ} {s : ℂ} (h : ∀ e, HasDerivAt (Y · e) (ω e) s) :
    HasDerivAt (fun t => ∑ η, w η * (Y t (i η) * Y t (j η))) (∑ b, matrix_linear_prop_of_mvpoly_poly_lem_16 w i j (Y s) b * ω b) s := by
  refine (HasDerivAt.fun_sum fun η _ => ((h (i η)).fun_mul (h (j η))).const_mul (w η)).congr_deriv (Eq.symm ?_)
  simp only [matrix_linear_prop_of_mvpoly_poly_lem_16, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun η _ => ?_
  simp [mul_assoc, ← Finset.mul_sum, add_mul, Finset.sum_add_distrib, mul_comm (ω (i η))]
end
theorem tensorLiouvilleDef_8 {R P Q : ℂ → ℂ} {κ κ' R' P' Q' : ℂ} (hR : HasDerivAt R R' 0) (hP : HasDerivAt P P' 0) (hQ : HasDerivAt Q Q' 0)
    (e : ∀ᶠ s in 𝓝 0, κ' * P s = κ * (R s * Q s)) : κ * (R' * Q 0 + R 0 * Q') = κ' * P' :=
  (((hR.fun_mul hQ).const_mul κ).congr_of_eventuallyEq e).unique (hP.const_mul κ')
theorem deriv_sum_eq_of_mvpoly_poly_lem_72 {σ : Type} (D : σ → MvPolynomial σ ℚ) {x : ℂ → σ → ℂ} {s : ℂ} (h : ∀ j, HasDerivAt (x · j) (aeval (x s) (D j)) s)
    (F : MvPolynomial σ ℚ) : HasDerivAt (fun t => aeval (x t) F) (aeval (x s) (MvPolynomial.mkDerivation ℚ D F)) s := by
  induction F using MvPolynomial.induction_on with
  | C a => simpa using hasDerivAt_const s _
  | add p q a b => simpa using a.fun_add b
  | mul_X p j a => simpa [MvPolynomial.mkDerivation_X, add_comm, mul_comm] using a.fun_mul (h j)
theorem artin_galois_exists_of_prod_lem_2 {f b Q CoreArithmeticNs1878 : ℂ → ℂ} {κ IsValProdExistsPred : ℂ} (hf : Differentiable ℂ f) (hb : Differentiable ℂ b) (linear_recurrence_eq_lem_96 : f 0 ≠ 0) (matrix_linear_eq_lem_4104 : b 0 ≠ 0)
    (h_ne_zero_hyp_520 : κ ≠ 0) (e : Q = fun s => κ * (f s * f (-s)) / b s ^ 2) (h1 : ∀ᶠ s in 𝓝 0, HasDerivAt Q (CoreArithmeticNs1878 s) s) (h2 : HasDerivAt CoreArithmeticNs1878 IsValProdExistsPred 0) :
    2 * (deriv (logDeriv f) 0 - deriv (logDeriv b) 0) = (IsValProdExistsPred * Q 0 - CoreArithmeticNs1878 0 * CoreArithmeticNs1878 0) / Q 0 ^ 2 := by
  have L : ∀ {f : ℂ → ℂ}, Differentiable ℂ f → f 0 ≠ 0 → HasDerivAt (logDeriv f) (deriv (logDeriv f) 0) 0 := fun h h0 =>
    ((h.analyticAt 0).deriv.differentiableAt.div (h 0) h0).hasDerivAt
  have a := ((L hf linear_recurrence_eq_lem_96).fun_sub ((L hf linear_recurrence_eq_lem_96).comp_of_eq 0 (hasDerivAt_neg 0) neg_zero.symm)).fun_sub ((L hb matrix_linear_eq_lem_4104).const_mul 2)
  refine Eq.trans (by ring) ((a.congr_of_eventuallyEq ?_).unique (h2.fun_div h1.self_of_nhds (by simp [e, linear_recurrence_eq_lem_96, matrix_linear_eq_lem_4104, h_ne_zero_hyp_520])))
  filter_upwards [h1, hf.continuous.continuousAt.eventually_ne linear_recurrence_eq_lem_96, hb.continuous.continuousAt.eventually_ne matrix_linear_eq_lem_4104,
    (hf.continuous.comp continuous_neg).continuousAt.eventually_ne (show (f ∘ Neg.neg) 0 ≠ 0 by simpa using linear_recurrence_eq_lem_96)] with s hs u v w
  subst e
  rw [hs.unique ((((hf s).hasDerivAt.fun_mul ((hf (-s)).hasDerivAt.comp s (hasDerivAt_neg s))).const_mul κ).fun_div
    ((hb s).hasDerivAt.fun_pow 2) (pow_ne_zero 2 v))]
  simp only [logDeriv_apply, Function.comp] at w ⊢
  field_simp
  ring

abbrev artin_galois_eq_lem_1714 (M : ℕ) (τ : ArtinGaloisNs1088 g) (c : MatrixLinearNs1568 g M) : (Fin g → ℂ) → ℂ := core_arithmetic_eq_lem_5630 M τ (linearRecurrenceDef_38 c)
def logSumDef_26 (M : ℕ) (τ : ArtinGaloisNs1088 g) (c₁ : MatrixLinearNs1568 g M) (z v : Fin g → ℂ) (c : MatrixLinearNs1568 g M) : ℂ :=
  deriv (fun s : ℂ => artin_galois_eq_lem_1714 M τ c (z + s • v) / artin_galois_eq_lem_1714 M τ c₁ (z + s • v)) 0
def hasDerivDef_10 (M : ℕ) (τ : ArtinGaloisNs1088 g) (c₀ : MatrixLinearNs1568 g M) (p q : MatrixLinearNs1568 g M → ℂ) : Option (Fin 4 × MatrixLinearNs1568 g M) → ℂ :=
  fun o => o.elim (ex (1 / (8 * M ^ 2))) fun i => ![artin_galois_eq_lem_56 M c₀ τ, fun c => (artin_galois_eq_lem_56 M c₀ τ c)⁻¹, p, q] i.1 i.2
section
variable {τ : ArtinGaloisNs1088 g} (h : τ ∈ absDef_314 g) {c₁ : MatrixLinearNs1568 g M} {z : Fin g → ℂ} (v : Fin g → ℂ)
include h
theorem has_deriv_eq_lem_86 {s : ℂ} (h0 : artin_galois_eq_lem_1714 M τ c₁ (z + s • v) ≠ 0) (e : MatrixLinearNs1568 g M) :
    HasDerivAt (fun s : ℂ => artin_galois_eq_lem_1714 M τ e (z + s • v) / artin_galois_eq_lem_1714 M τ c₁ (z + s • v)) (logSumDef_26 M τ c₁ (z + s • v) v e) s := by
  refine ((core_arithmetic_eq_of_diff_lem_2 h _ z v s).fun_div (core_arithmetic_eq_of_diff_lem_2 h _ z v s) h0).hasDerivAt.congr_deriv (Eq.symm ?_)
  simp only [logSumDef_26, add_assoc, ← add_smul]
  exact (deriv_comp_const_add (fun s : ℂ => artin_galois_eq_lem_1714 M τ e (z + s • v) / artin_galois_eq_lem_1714 M τ c₁ (z + s • v)) s 0).trans (by rw [add_zero]; rfl)
theorem has_deriv_eq_lem_106 (h0 : artin_galois_eq_lem_1714 M τ c₁ z ≠ 0) (e : MatrixLinearNs1568 g M) :
    HasDerivAt (fun s : ℂ => artin_galois_eq_lem_1714 M τ e (z + s • v) / artin_galois_eq_lem_1714 M τ c₁ (z + s • v)) (logSumDef_26 M τ c₁ z v e) 0 := by
  simpa only [zero_smul, add_zero] using has_deriv_eq_lem_86 h v (s := 0) (z := z) (by rwa [zero_smul, add_zero]) e
theorem abelian_heights_eventually_lem_10 (h0 : artin_galois_eq_lem_1714 M τ c₁ z ≠ 0) : ∀ᶠ s in 𝓝 (0 : ℂ), artin_galois_eq_lem_1714 M τ c₁ (z + s • v) ≠ 0 :=
  (core_arithmetic_eq_of_diff_lem_2 h _ z v).continuous.continuousAt.eventually_ne (by rwa [zero_smul, add_zero])
end

theorem artin_galois_prop_lem_2030 (h2 : 2 ∣ M) (h : 0 < M) (a b c d : MatrixLinearNs1568 g M) (e : ∀ i, 2 ∣ (linearRecurrenceDef_38 a + linearRecurrenceDef_38 b + linearRecurrenceDef_38 d) i + linearRecurrenceDef_38 c i) :
    ∃ (n : (artinGaloisDef_1040 g → Fin 2) → ℕ) (p : (artinGaloisDef_1040 g → Fin 2) → Fin 4 → MatrixLinearNs1568 g M), ∀ τ ∈ absDef_314 g, ∀ z w,
      2 ^ g * (artin_galois_eq_lem_1714 M τ a (z + w) * artin_galois_eq_lem_1714 M τ b (z - w) * matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ c * matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ d) = ∑ η, ex (1 / (8 * M ^ 2)) ^ n η *
        (artin_galois_eq_lem_1714 M τ (p η 0) z * artin_galois_eq_lem_1714 M τ (p η 1) z * artin_galois_eq_lem_1714 M τ (p η 2) w * artin_galois_eq_lem_1714 M τ (p η 3) w) := by
  choose s hs using e
  obtain ⟨n, p, H⟩ := core_arithmetic_exists_lem_700 h2 h (a := linearRecurrenceDef_38 a) (b := linearRecurrenceDef_38 b) (c := linearRecurrenceDef_38 c) (d := linearRecurrenceDef_38 d) (s := s) (funext fun i => by
    have := hs i; simp only [Pi.add_apply] at this ⊢; omega)
  refine ⟨n, p, fun τ hτ z w => ?_⟩
  have := H τ hτ (z + w) (z - w) 0 0 (-z) (by ring)
  rwa [core_arithmetic_exists_lem_1064, core_arithmetic_exists_lem_1064, zero_add, neg_neg, add_neg_cancel_comm, show -(z - w + -z) = w by ring] at this
theorem card_abs_eq_zero_lem_10 (h4 : 4 ∣ M) (h : 0 < M) (a b c d : MatrixLinearNs1568 g M) (e : ∀ i, 2 ∣ (linearRecurrenceDef_38 a + linearRecurrenceDef_38 b + linearRecurrenceDef_38 d) i + linearRecurrenceDef_38 c i) :
    ∃ (n : (artinGaloisDef_1040 g → Fin 2) → ℕ) (p : (artinGaloisDef_1040 g → Fin 2) → Fin 4 → MatrixLinearNs1568 g M), ∀ τ ∈ absDef_314 g, ∀ z w A B,
      ∑ η, ex (1 / (8 * M ^ 2)) ^ n η * (artin_galois_eq_lem_1714 M τ (p η 0) z / A * (artin_galois_eq_lem_1714 M τ (p η 1) z / A)) *
        (artin_galois_eq_lem_1714 M τ (p η 2) w / B * (artin_galois_eq_lem_1714 M τ (p η 3) w / B)) =
      2 ^ g * (artin_galois_eq_lem_1714 M τ a (z + w) * artin_galois_eq_lem_1714 M τ b (z - w) * matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ c * matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ d) / (A ^ 2 * B ^ 2) :=
  (artin_galois_prop_lem_2030 (.trans ⟨2, rfl⟩ h4) h a b c d e).imp fun n => .imp fun p H τ hτ z w A B => by
    rw [H τ hτ, Finset.sum_div]; exact Finset.sum_congr rfl fun η _ => by ring
theorem matrix_linear_eq_of_matrix_lem_4 (a b : MatrixLinearNs1568 g M) (i : artinGaloisDef_1040 g) : 2 ∣ (linearRecurrenceDef_38 a + linearRecurrenceDef_38 a + linearRecurrenceDef_38 b) i + linearRecurrenceDef_38 b i := by simp only [Pi.add_apply]; omega

theorem ideal_deg_exists_of_mvpoly_poly_lem (h4 : 4 ∣ M) (h : 0 < M) (Z : Set (MatrixLinearNs1568 g M)) (c₀ c₁ : MatrixLinearNs1568 g M) :
    ∃ 𝒟 : MatrixLinearNs1568 g M → MatrixLinearNs1568 g M → MvPolynomial (Option (Fin 4 × MatrixLinearNs1568 g M)) ℚ, ∀ τ ∈ absDef_314 g, {c | matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ c = 0} = Z → c₀ ∉ Z →
      ∀ z v y, artin_galois_eq_lem_1714 M τ c₁ z ≠ 0 → ∀ c, logSumDef_26 M τ c₁ z v c =
        ∑ b, aeval (hasDerivDef_10 M τ c₀ y fun e => artin_galois_eq_lem_1714 M τ e z / artin_galois_eq_lem_1714 M τ c₁ z) (𝒟 c b) * logSumDef_26 M τ c₀ 0 v b := by
  by_cases! IsConvexMeasureExistsPred82 : ∀ τ ∈ absDef_314 g, {c | matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ c = 0} ≠ Z
  · exact ⟨0, fun τ a b => (IsConvexMeasureExistsPred82 τ a b).elim⟩
  obtain ⟨τ₀, h₀, rfl⟩ := IsConvexMeasureExistsPred82
  choose q witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182 using fun c => IsSubmoduleIffPred h4 h h₀ (linearRecurrenceDef_38 c + linearRecurrenceDef_38 c₁ + linearRecurrenceDef_38 c₀)
  choose n p H using fun c => card_abs_eq_zero_lem_10 h4 h c c₁ (q c) c₀ (core_arithmetic_exists_lem_182 c)
  obtain ⟨n', p', H'⟩ := card_abs_eq_zero_lem_10 h4 h c₁ c₁ c₀ c₀ (matrix_linear_eq_of_matrix_lem_4 _ _)
  let L : _ → _ → MatrixLinearNs1568 g M → MvPolynomial (Option (Fin 4 × MatrixLinearNs1568 g M)) ℚ := fun (n : (artinGaloisDef_1040 g → Fin 2) → ℕ) (p : _ → Fin 4 → MatrixLinearNs1568 g M) =>
    matrix_linear_prop_of_mvpoly_poly_lem_16 (fun η => X none ^ n η * (X (some (3, p η 0)) * X (some (3, p η 1)))) (p · 2) (p · 3) fun e => X (some (0, e))
  refine ⟨fun c b => C (2 ^ g)⁻¹ * (X (some (1, q c)) * L (n c) (p c) b - X (some (3, c)) * L n' p' b),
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

theorem mvpoly_poly_lin_indep_iff_lem_2 (h4 : 4 ∣ M) (h : 0 < M) (Z : Set (MatrixLinearNs1568 g M)) (c₀ c₁ : MatrixLinearNs1568 g M) :
    ∃ W : MvPolynomial (Option (Fin 4 × MatrixLinearNs1568 g M)) ℚ, ∀ τ ∈ absDef_314 g, {c | matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ c = 0} = Z → c₀ ∉ Z → ∀ z v, artin_galois_eq_lem_1714 M τ c₁ z ≠ 0 →
      deriv (logDeriv fun s : ℂ => artin_galois_eq_lem_1714 M τ c₁ (z + s • v)) 0 - deriv (logDeriv fun s : ℂ => artin_galois_eq_lem_1714 M τ c₀ (0 + s • v)) 0 =
        aeval (hasDerivDef_10 M τ c₀ (logSumDef_26 M τ c₀ 0 v) fun e => artin_galois_eq_lem_1714 M τ e z / artin_galois_eq_lem_1714 M τ c₁ z) W := by
  obtain ⟨𝒟, hD⟩ := ideal_deg_exists_of_mvpoly_poly_lem h4 h Z c₀ c₀
  obtain ⟨n, p, H⟩ := card_abs_eq_zero_lem_10 h4 h c₁ c₁ c₀ c₀ (matrix_linear_eq_of_matrix_lem_4 _ _)
  let D : Option (Fin 4 × MatrixLinearNs1568 g M) → MvPolynomial (Option (Fin 4 × MatrixLinearNs1568 g M)) ℚ := fun o =>
    o.elim 0 fun i => ![0, 0, 0, ∑ b, 𝒟 i.2 b * X (some (2, b))] i.1
  let δ := MvPolynomial.mkDerivation ℚ D
  let F : _ → MvPolynomial (Option (Fin 4 × MatrixLinearNs1568 g M)) ℚ := fun η => X (some (3, p η 2)) * X (some (3, p η 3))
  let ρ : Option (Fin 4 × MatrixLinearNs1568 g M) → Option (Fin 4 × MatrixLinearNs1568 g M) := Option.map (Prod.map ![0, 1, 2, 0] id)
  let S : (_ → _) → MvPolynomial (Option (Fin 4 × MatrixLinearNs1568 g M)) ℚ := fun G =>
    ∑ η, X none ^ n η * (X (some (3, p η 0)) * X (some (3, p η 1))) * MvPolynomial.rename ρ (G η)
  refine ⟨C (2 * (2 ^ g) ^ 2)⁻¹ * (S (fun η => δ (δ (F η))) * 2 ^ g - S (fun η => δ (F η)) * S fun η => δ (F η)),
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
