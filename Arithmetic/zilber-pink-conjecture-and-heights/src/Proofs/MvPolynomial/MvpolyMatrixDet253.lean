import Proofs.Matrix.MatrixDetSubgroupEq4
import Proofs.Matrix.MatrixFinrankSubmoduleIff6
import Proofs.Matrix.MatrixSubmoduleSubgroupLe3
import Proofs.Matrix.MatrixLinearMapRingHomEq14

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_10278.U
open Matrix Complex
open aux_sym_9078 (aux_sym_3628 AuxNs196 aux_sym_6975 aux_sym_5808 aux_sym_822 aux_sym_9036 toR aux_sym_2941 aux_lem_18853 aux_lem_15994 aux_sym_9137 aux_sym_9136)
open W (aux_sym_1372 aux_sym_816 aux_sym_4831 aux_sym_2804 auxDef_194)
open aux_sym_10665 (aux_decl_156 aux_sym_364)
open aux_sym_10665.Y (grw linearMapNormDef aux_lem_30529 aux_lem_12298 aux_sym_9676)
open aux_sym_10665.P (aux_eq_lem_10405)
open R (aux_sym_3178 aux_eq_lem_11820)
open H (aux_sym_1524 aux_sym_3093 G aux_sym_1963 aux_sym_3392 aux_lt_lem_1105 aux_sym_5029)
open N (complexDef_122)
open aux_sym_6529.AuxNs5161 (aux_iff_lem_1079 aux_decl_416)
open scoped N.aux_sym_10325
variable {D : AuxStruct54} {g B M p b k Y : ℕ} {q : ℚ} {r : Fin D.n → AuxNs196 g ℚ} {τ : aux_sym_3583 D.n ℝ → aux_sym_3628 g} {x y : aux_sym_3583 D.n ℝ} {𝒥 f : aux_sym_3583 D.n ℝ → ℂ}
  {Γ : Subgroup (aux_sym_5527 D.n)} {S : Matrix (aux_sym_6975 g) (Fin g) ℝ}

abbrev auxDef_8201 (D : AuxStruct54) := grw (fun y : D.X => 1 + ‖y.1‖) fun y => aux_sym_10665.P.aux_sym_95 y.1
theorem aux_iff_lem_1165 : f ∈ D.aux_sym_4913 ↔ D.aux_sym_8435 f ∧ (fun y : D.X => f y) ∈ auxDef_8201 D := and_congr_right' ⟨fun ⟨C, e, h⟩ => ⟨|C|, e, abs_nonneg C,
  fun y => (h y y.2).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))⟩, fun ⟨C, e, _, h⟩ => ⟨C, e, fun y m => h ⟨y, m⟩⟩⟩
theorem mem_of_complex_norm_lem_9 {φ : D.X → ℂ} {ψ : D.X → ℝ} (a : (fun y => (ψ y : ℂ)) ∈ auxDef_8201 D) (h : ∀ y, ‖φ y‖ ^ 2 ≤ ψ y) : φ ∈ auxDef_8201 D :=
  let ⟨C, e, c, k⟩ := add_mem (one_mem (auxDef_8201 D)) a
  ⟨C, e, c, fun y => le_trans (by
    refine le_trans ?_ (re_le_norm _)
    simp only [Pi.add_apply, Pi.one_apply, add_re, one_re, ofReal_re]
    nlinarith [h y]) (k y)⟩
theorem norm_le_of_linear_map_lem_2 {ι κ : Type} [Fintype ι] [Fintype κ] (F : aux_sym_3583 D.n ℝ →ₗ[ℝ] ι → κ → ℝ) (c : ι → κ → ℝ) :
    ∃ C > 0, ∀ y i j, |(F y + c) i j| ≤ C * (1 + ‖y‖) := ⟨‖LinearMap.toContinuousLinearMap F‖ + ‖c‖ + 1, by positivity, fun y i j =>
  ((norm_le_pi_norm _ j).trans ((norm_le_pi_norm _ i).trans (norm_add_le_of_le ((LinearMap.toContinuousLinearMap F).le_opNorm y) le_rfl))).trans
    (by nlinarith [norm_nonneg (LinearMap.toContinuousLinearMap F), norm_nonneg y, mul_nonneg (norm_nonneg c) (norm_nonneg y)])⟩
theorem aux_sym_1359 {ι : Type} [Fintype ι] {P : MvPolynomial ι ℂ} (h : P.IsHomogeneous k) : ∃ C, ∀ v, ‖MvPolynomial.eval v P‖ ≤ C * ‖v‖ ^ k :=
  ⟨∑ μ ∈ P.support, ‖P.coeff μ‖, fun v => by
    rw [MvPolynomial.eval_eq', Finset.sum_mul]
    refine norm_sum_le_of_le _ fun μ m => ?_
    rw [norm_mul, norm_prod, ← h (MvPolynomial.mem_support_iff.1 m), Finsupp.weight_eq_sum, ← Finset.prod_pow_eq_pow_sum]
    simp only [norm_pow, Pi.one_apply, smul_eq_mul, mul_one]
    gcongr
    exact norm_le_pi_norm v _⟩

theorem norm_le_of_finset_lem_2 (a : D.AuxNs3719) (R : Finset (aux_sym_5527 D.n)) : ∃ ρ, ∀ δ ∈ R, ∀ c, ‖c‖ ≤ 6 → ∀ x ∈ a.K, ‖aux_sym_47 δ (aux_sym_3392 ((1 : ℝ) • aux_sym_3093 a c) *ᵥ x)‖ ≤ ρ := by
  have aux_sym_2906 : Continuous (aux_sym_3093 a) := continuous_finset_sum _ fun j _ => (continuous_apply j).smul continuous_const
  have aux_sym_10311 : Continuous (ad D.L ℝ) := (aux_sym_6671.L.aux_sym_5248 D.L ℝ).continuous_of_finiteDimensional
  have aux_sym_9789 : Continuous (aux_sym_3392 (D := D)) := (continuous_const.add aux_sym_10311).add ((aux_sym_10311.pow 2).const_smul (2⁻¹ : ℝ))
  obtain ⟨ρ, h⟩ := ((isCompact_closedBall (0 : aux_sym_3583 a.m ℝ) 6).prod a.aux_sym_1588.1).exists_bound_of_continuousOn
    (f := fun u (δ : R) => aux_sym_47 δ.1 (aux_sym_3392 ((1 : ℝ) • aux_sym_3093 a u.1) *ᵥ u.2)) (continuous_pi fun δ => continuous_const.matrix_mulVec
      ((aux_sym_9789.comp ((aux_sym_2906.comp continuous_fst).const_smul (1 : ℝ))).matrix_mulVec continuous_snd)).continuousOn
  exact ⟨ρ, fun δ d c l x m => (norm_le_pi_norm (fun δ : R => aux_sym_47 δ.1 (aux_sym_3392 ((1 : ℝ) • aux_sym_3093 a c) *ᵥ x)) ⟨δ, d⟩).trans
    (h (c, x) ⟨mem_closedBall_zero_iff.2 l, m⟩)⟩
theorem aux_le_lem_7043 (L : AuxNs5727 D Γ Y) (hf : aux_sym_4509 D Γ 1 k f) (a : D.AuxNs3719) : ∃ C, ∀ x ∈ a.K, ∀ c (s : ℝ) y, complexDef_122 D (G a c s) x y → aux_sym_2804 D k f y ≤ C := by
  obtain ⟨R, -, hR⟩ := aux_lem_173 L
  obtain ⟨ρ, hρ⟩ := norm_le_of_finset_lem_2 a R
  obtain ⟨A, e, a0, hA⟩ := (aux_iff_lem_1165.1 (aux_iff_lem_1079.1 hf).1).2
  refine ⟨A * (1 + ρ) ^ e, fun x m c s y t₀ => ?_⟩
  have hx := a.aux_sym_1588.2 m
  obtain ⟨γ, g1, g2, aux_sym_8244⟩ := aux_sym_9676 aux_sym_1524 a 3 fun j => ⌊s * c j / 6⌋
  have t := H.aux_lem_1224 a (fun j => s * c j - ⌊s * c j / 6⌋ * 6) hx 1
  have t' := (aux_lem_12298 aux_sym_1524 hx (H.aux_lem_22736 _ _ _) t (aux_eq_lem_10405 g2).1).1 ((aux_eq_lem_10405 g2).2.2 _ t.1)
  rw [show aux_sym_364 D γ * G a _ _ = G a c s by
    rw [aux_sym_8244, G, G, ← (aux_sym_1524 D).2.1]
    exact congrArg (fun z => D.e2 (a.aux_sym_4347 z)) (funext fun j => by
      simp only [aux_sym_135, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; push_cast; ring)] at t'
  obtain ⟨δ, d1, d2, d3⟩ := hR _ (inv_mem g1)
  have m' := aux_sym_10665.P.aux_sym_9938 (aux_decl_416 d2) t.1
  rw [← aux_sym_6529.AuxNs5161.aux_eq_lem_3502 H.aux_decl_458 (L.1 d3) t₀.1 ((aux_iff_lem_1079.1 hf).2 _ d3 _ t₀.1), ← aux_lem_30529 aux_sym_1524 hx (H.aux_lem_22736 _ _ _) t₀,
    aux_lem_30529 aux_sym_1524 hx (H.aux_lem_22736 _ _ _) t', ← aux_sym_10665.P.aux_sym_10662, inv_mul_cancel_right]
  refine (H.aux_sym_9458 m').trans ((hA ⟨_, m'⟩).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (add_le_add le_rfl
    (hρ δ d1 _ ((pi_norm_le_iff_of_nonneg (by norm_num)).2 fun j => ?_) x m)) e) a0))
  exact (abs_of_nonneg (Int.sub_floor_div_mul_nonneg _ (by norm_num))).trans_le (Int.sub_floor_div_mul_lt _ (by norm_num)).le

variable (h : aux_sym_8690 D 1 r τ B q)
include h
theorem aux_eq_lem_7523 (u v : aux_sym_3583 D.n ℝ) : aux_sym_2941 (aux_sym_3178 r u) ∧ aux_sym_3178 r u * aux_sym_3178 r v - aux_sym_3178 r v * aux_sym_3178 r u = aux_sym_3178 r ⁅u, v⁆ := h.lie u v (aux_eq_lem_8227 u) (aux_eq_lem_8227 v)
theorem aux_sym_7631 {ι κ : Type} [Fintype ι] [Fintype κ] (A : Matrix ι (aux_sym_6975 g) ℝ) (E : Matrix (aux_sym_6975 g) κ ℝ) :
    ∃ C > 0, ∀ y ∈ D.X, ∀ i j, |(A * aux_sym_822 (τ y) * E) i j| ≤ C * (1 + ‖y‖) := by
  obtain ⟨ζ, -, -, -, e⟩ := h.aux_sym_5619
  refine (norm_le_of_linear_map_lem_2 ⟨⟨fun y => A * (2 : ℝ) • aux_sym_3178 r y * E, fun u v => by rw [map_add, smul_add, Matrix.mul_add, Matrix.add_mul]; rfl⟩,
    fun c u => show A * (2 : ℝ) • aux_sym_3178 r (c • u) * E = c • (A * (2 : ℝ) • aux_sym_3178 r u * E) by
      rw [map_smul, smul_comm, Matrix.mul_smul, Matrix.smul_mul]⟩ (A * ζ * E)).imp fun C => And.imp_right fun k y m i j => ?_
  rw [(e y (aux_sym_773 m)).2, Matrix.mul_add, Matrix.add_mul]
  exact k y i j
theorem complex_mem_of_matrix_lem_3 (S : Matrix (aux_sym_6975 g) (Fin g) ℝ) : (fun y : D.X => (aux_sym_4202 (τ y) S : ℂ)) ∈ auxDef_8201 D := by
  obtain ⟨C, c0, k⟩ := aux_sym_7631 h (-(Sᵀ * J (Fin g) ℝ)) S
  refine ⟨g.factorial * C ^ g, g, by positivity, fun y => ?_⟩
  have := det_le (abv := AbsoluteValue.abs) (k y y.2)
  rwa [Fintype.card_fin, nsmul_eq_mul, mul_pow, ← mul_assoc, Matrix.neg_mul, Matrix.mul_assoc Sᵀ, ← Matrix.mul_neg, AbsoluteValue.abs_apply,
    ← Real.norm_eq_abs, ← norm_real] at this

theorem aux_eq_zero_lem_516 (a : D.AuxNs3719) (m : x ∈ a.K) (i j : Fin a.m) : aux_sym_3178 r (aux_sym_3459 (a.N i)) * aux_sym_3178 r (aux_sym_3459 (a.N j)) = 0 := by
  obtain ⟨ζ, -, -, -, e⟩ := h.aux_sym_5619
  obtain ⟨R, hR⟩ := a.aux_sym_2926
  have k : ∀ c : aux_sym_3583 a.m ℝ, (∀ j, 0 ≤ c j) → aux_sym_3178 r (aux_sym_3093 a c) * aux_sym_3178 r (aux_sym_3093 a c) = 0 := fun c c0 => Matrix.ext fun u v => by
    have aux_sym_1771 := (aux_sym_3178 r).continuous_of_finiteDimensional
    obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : aux_sym_3583 D.n ℝ) R).exists_bound_of_continuousOn (f := fun w =>
      ((((2 : ℝ) • aux_sym_3178 r w + ζ) * aux_sym_3178 r (aux_sym_3093 a c) + aux_sym_3178 r (aux_sym_3093 a c) * ((2 : ℝ) • aux_sym_3178 r w + ζ)) u v,
        (((2 : ℝ) • aux_sym_3178 r w + ζ) * ((2 : ℝ) • aux_sym_3178 r w + ζ) + 1) u v)) (Continuous.continuousOn (by fun_prop))
    by_contra z
    have z0 := abs_pos.2 z
    obtain ⟨t, t1, t2⟩ : ∃ t : ℝ, 1 ≤ t ∧ 2 * |C| < t * |(aux_sym_3178 r (aux_sym_3093 a c) * aux_sym_3178 r (aux_sym_3093 a c)) u v| :=
      ⟨2 * |C| / _ + 1, le_add_of_nonneg_left (by positivity), by rw [add_mul, div_mul_cancel₀ _ z0.ne']; linarith⟩
    have p : ∀ j, 0 ≤ t * c j := fun j => mul_nonneg (by linarith) (c0 j)
    obtain ⟨y, hy⟩ := a.pos (fun j => I * (t * c j : ℝ)) (fun j => by simpa using p j) x (a.aux_sym_1588.2 m)
    have aux_sym_5336 := norm_prod_le_iff.1 ((hC _ (mem_closedBall_zero_iff.2 (hR _ p x m y hy))).trans (le_abs_self C))
    have aux_sym_5555 := ((aux_lem_18853 g).1 _ (aux_sym_1584 h hy.1)).1
    rw [show (∑ j, (t * c j / 2) • fun i => (a.N j i : ℝ)) = (t / 2) • aux_sym_3093 a c by
      simp only [aux_sym_3093, Finset.smul_sum, smul_smul, H.aux_eq_lem_2568, div_mul_eq_mul_div], show (2 : ℝ) • aux_sym_3178 r (y + (t / 2) • aux_sym_3093 a c) + ζ =
        aux_sym_822 (τ y) + t • aux_sym_3178 r (aux_sym_3093 a c) by rw [(e y (aux_sym_773 hy.1)).2, map_add, map_smul, aux_eq_lem_11820]; module] at aux_sym_5336
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, aux_sym_5555, Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul,
      Real.norm_eq_abs, abs_le] at aux_sym_5336
    rcases abs_cases ((aux_sym_3178 r (aux_sym_3093 a c) * aux_sym_3178 r (aux_sym_3093 a c)) u v) with ⟨w, -⟩ | ⟨w, -⟩ <;> rw [w] at t2 <;>
      nlinarith [aux_sym_5336.1.1, aux_sym_5336.1.2, aux_sym_5336.2.1, aux_sym_5336.2.2, abs_nonneg C]
  have s : ∀ i j : Fin a.m, (0 : ℝ) ≤ (Pi.single i 1 : aux_sym_3583 a.m ℝ) j := fun i j => by by_cases e : j = i <;> simp [e]
  have aux_sym_5336 := fun i => k _ (s i)
  have aux_sym_5555 := k (Pi.single i 1 + Pi.single j 1) fun l => add_nonneg (s i l) (s j l)
  have aux_sym_3657 := (aux_eq_lem_7523 h (aux_sym_3459 (a.N i)) (aux_sym_3459 (a.N j))).2
  rw [show aux_sym_3093 a _ = aux_sym_3093 a (Pi.single i 1) + aux_sym_3093 a (Pi.single j 1) by simp only [aux_sym_3093, Pi.add_apply, add_smul, Finset.sum_add_distrib],
    map_add, add_mul, mul_add, mul_add, aux_sym_5336, aux_sym_5336, H.aux_eq_lem_2294, H.aux_eq_lem_2294] at aux_sym_5555
  rw [aux_eq_lem_2287, (a.aux_sym_1126 i j i).1, show aux_sym_3459 0 = 0 from map_zero (aux_sym_1027 _), map_zero] at aux_sym_3657
  linear_combination (norm := module) (2 : ℝ)⁻¹ • aux_sym_5555 + (2 : ℝ)⁻¹ • aux_sym_3657

theorem aux_eq_lem_12453 (a : D.AuxNs3719) : ∃ S, aux_sym_5128 S ∧ ∀ x ∈ a.K, ∀ c (s : ℝ) y, complexDef_122 D (G a c s) x y → aux_sym_4202 (τ y) S = aux_sym_4202 (τ x) S := by
  have e : ∀ j, toR (∑ k, (a.N j k : ℚ) • r k) = aux_sym_3178 r (aux_sym_3459 (a.N j)) := fun j => Matrix.ext fun u v => by
    simp [toR, aux_sym_3178, Fintype.linearCombination_apply, Matrix.sum_apply]
  let ι : AuxNs196 g ℚ →+* AuxNs196 g ℝ := (Rat.castHom ℝ).mapMatrix
  have inj : Function.Injective ι := Matrix.map_injective Rat.cast_injective
  obtain ⟨S, s1, s2⟩ := aux_sym_9907 (n := fun j : a.K × Fin a.m => ∑ k, (a.N j.2 k : ℚ) • r k) (fun j => inj (by
    rw [map_add, map_mul, map_mul, map_zero, show ι (J (Fin g) ℚ) = J (Fin g) ℝ by ext (i | i) (j | j) <;> simp [ι, J, one_apply, apply_ite]]
    exact (e j.2 ▸ (aux_eq_lem_7523 h _ 0).1 : aux_sym_2941 (toR _)))) fun i j => inj ((map_mul ι _ _).trans
      ((congrArg₂ _ (e _) (e _)).trans ((aux_eq_zero_lem_516 h a i.1.2 _ _).trans (map_zero ι).symm)))
  refine ⟨S, s1, fun x m c s y t => congrArg det (sub_eq_zero.1 ?_)⟩
  have z : aux_sym_3178 r (s • aux_sym_3093 a c) * S = 0 := by
    simp only [aux_sym_3093, map_smul, map_sum, Matrix.smul_mul, Matrix.sum_mul, ← e, fun j => s2 (⟨x, m⟩, j), smul_zero, Finset.sum_const_zero]
  have k : ∀ v : aux_sym_3583 D.n ℝ, Sᵀ * (J (Fin g) ℝ * aux_sym_3178 r ⁅s • aux_sym_3093 a c, v⁆) * S = 0 := fun v => by
    rw [← (aux_eq_lem_7523 h _ v).2, mul_sub, ← mul_assoc, eq_neg_of_add_eq_zero_right (aux_eq_lem_7523 h _ v).1]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, z, Matrix.mul_zero, Matrix.neg_mul, Matrix.mul_neg]
    rw [← Matrix.mul_assoc, ← transpose_mul, z, transpose_zero, Matrix.zero_mul, neg_zero, sub_zero]
  rw [← Matrix.sub_mul, ← Matrix.mul_sub, aux_sym_9137, aux_sym_9137, neg_sub_neg, ← neg_sub, ← mul_sub, R.aux_sym_3635 h (aux_sym_773 t.1) (aux_sym_773 (a.aux_sym_1588.2 m)),
    aux_sym_10665.Y.aux_eq_lem_5899 (H.aux_eq_lem_13018 a c s ▸ t :), H.aux_eq_lem_4001, add_assoc, add_sub_cancel_left]
  simp only [map_add, map_smul, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, k,
    smul_zero, add_zero, neg_zero]

variable (aux_sym_5344 : aux_sym_4578 D 1 τ p b 𝒥)
include aux_sym_5344
theorem aux_lem_4388 {𝒯 : _} (L : aux_sym_9078.AuxNs5727 g M 𝒯) {P : MvPolynomial _ ℂ} (a : P.IsHomogeneous (2 * b)) :
    (fun y => 𝒥 y * MvPolynomial.eval (aux_sym_9136 M (τ y)) P) ∈ D.aux_sym_4913 := by
  obtain ⟨C₀, c0, e⟩ := aux_sym_5344.aux_sym_2804
  obtain ⟨_, -, C, c1, k⟩ := aux_decl_818 L
  obtain ⟨C₁, c2, aux_sym_5336⟩ := aux_sym_7631 h (1 : AuxNs196 g ℝ) (J (Fin g) ℝ)
  obtain ⟨C₂, aux_sym_5555⟩ := aux_sym_1359 a
  obtain ⟨C₃, c, aux_sym_3657, -⟩ := (H.aux_decl_458 D).2.2.2.2
  simp only [Matrix.one_mul] at aux_sym_5336
  refine aux_iff_lem_1165.2 ⟨(AuxStruct23.aux_sym_5811 D).mul_mem aux_sym_5344.aux_sym_5811.1 (of_complex_lem_496 h aux_sym_5344 ((aux_sym_9078.aux_lem_5356 g M 𝒯 L).2.2.2.2.2.2.2 _ P a).aux_sym_5811),
    mem_of_complex_norm_lem_9 (ψ := fun y => C₀ * C₂ ^ 2 * (C * C₁ ^ g) ^ b * |C₃| ^ p * (1 + ‖y.1‖) ^ (g * b + c * p))
      ⟨_, _, by positivity, fun y => ((norm_real _).trans (abs_of_nonneg (by positivity))).le⟩ fun y => ?_⟩
  have n0 := (aux_sym_1584 h y.2).2.det_pos
  have aux_sym_6713 := aux_lt_lem_1105 y.2
  have n1 : 0 ≤ aux_sym_344 M (τ y) := by rw [aux_sym_344]; positivity
  calc _ = ‖𝒥 y‖ ^ 2 * ‖MvPolynomial.eval (aux_sym_9136 M (τ y)) P‖ ^ 2 * 1 ^ p := by rw [one_pow, mul_one, ← mul_pow, ← norm_mul]
    _ ≤ ‖𝒥 y‖ ^ 2 * (C₂ * ‖aux_sym_9136 M (τ y)‖ ^ (2 * b)) ^ 2 * (|C₃| * (1 + ‖y.1‖) ^ c * aux_decl_156 D y) ^ p := by
      gcongr
      exacts [aux_sym_5555 _, (aux_sym_3657 y y.2).2.2.2.1.trans (by gcongr; exact le_abs_self _)]
    _ = C₀ * C₂ ^ 2 * aux_sym_344 M (τ y) ^ b * (|C₃| * (1 + ‖y.1‖) ^ c) ^ p := by
      rw [mul_pow _ (aux_decl_156 D y), mul_comm _ (aux_decl_156 D y ^ p), mul_mul_mul_comm, e y (aux_sym_773 y.2), aux_sym_344]
      ring
    _ ≤ C₀ * C₂ ^ 2 * (C * (C₁ * (1 + ‖y.1‖)) ^ g) ^ b * (|C₃| * (1 + ‖y.1‖) ^    c) ^ p := by
      gcongr
      exact (k _ (aux_sym_1584 h y.2)).2 _ (by positivity) (aux_sym_5336 y y.2)
    _ = _ := by
      beta_reduce
      generalize 1 + ‖y.1‖ = t
      ring

theorem aux_sym_7565 (L : AuxNs5727 D Γ Y) (hf : aux_sym_4509 D Γ 1 (p * k) f) (a : D.AuxNs3719) : ∃ S C, aux_sym_5128 S ∧ ∀ y ∈ a.set,
    aux_sym_2804 D (p * k) f y ^ 2 * aux_sym_4202 (τ y) S ^ (b * k) ≤ C := by
  obtain ⟨C₀, c0, e⟩ := aux_sym_5344.aux_sym_2804
  obtain ⟨S, s1, s2⟩ := aux_eq_lem_12453 h a
  obtain ⟨C, aux_sym_5336⟩ := aux_le_lem_7043 L hf a
  obtain ⟨A, c, a0, aux_sym_5555⟩ := complex_mem_of_matrix_lem_3 h S
  obtain ⟨ρ, aux_sym_3657⟩ := a.aux_sym_1588.1.isBounded.exists_norm_le
  have n := fun y m => R.aux_sym_9316 h c0 e (aux_sym_773 (y := y) m)
  have e1 : ∀ y ∈ D.X, ‖aux_sym_874 (τ y) S ^ b / 𝒥 y ^ 1‖ ^ 2 = C₀⁻¹ * aux_sym_4202 (τ y) S ^ b * aux_decl_156 D y ^ p := fun y m => by
    rw [norm_div, div_pow, pow_one, div_eq_iff (pow_ne_zero _ (norm_ne_zero_iff.2 (n y m))), mul_assoc, mul_comm (aux_decl_156 D y ^ p), e y (aux_sym_773 m),
      norm_pow, pow_right_comm, ← aux_sym_7356 (aux_sym_1584 h m) s1.1, mul_mul_mul_comm, inv_mul_cancel₀ c0.ne', one_mul, mul_pow]
  have m1 : (fun y => aux_sym_874 (τ y) S ^ b / 𝒥 y ^ 1) ∈ D.aux_sym_4913 := aux_iff_lem_1165.2 ⟨aux_sym_10665.P.aux_lem_2751 ((AuxStruct23.aux_sym_5811 D).pow_mem (of_complex_lem_496 h aux_sym_5344 (u := (aux_sym_874 · S))
    (R.det_complex_of_matrix_lem_18 fun i j => by
      simp only [mul_apply, aux_sym_9036, Fintype.sum_sum_type, fromCols_apply_inl, fromCols_apply_inr, Matrix.neg_apply, of_apply]
      fun_prop).differentiableOn) b) aux_sym_5344.aux_sym_5811.1 n 1, mem_of_complex_norm_lem_9 (ψ := fun y => C₀⁻¹ * aux_sym_4202 (τ y) S ^ b) (by
        simp only [ofReal_mul, ofReal_pow]
        exact (auxDef_8201 D).smul_mem ((auxDef_8201 D).pow_mem (complex_mem_of_matrix_lem_3 h S) b) (C₀⁻¹ : ℝ)) fun y => (e1 y y.2).trans_le
          (mul_le_of_le_one_right (mul_nonneg (inv_pos.2 c0).le (pow_pos (aux_lt_lem_475 (aux_sym_1584 h y.2) s1) b).le)
            (pow_le_one₀ (aux_lt_lem_1105 y.2).le (aux_sym_5029 y.2)))⟩
  have aux_sym_1112 : f * (fun y => aux_sym_874 (τ y) S ^ b / 𝒥 y ^ 1) ^ k ∈ D.aux_sym_4913 := (aux_sym_10665.P.aux_sym_10006 D).mul_mem (aux_iff_lem_1079.1 hf).1 ((aux_sym_10665.P.aux_sym_10006 D).pow_mem m1 k)
  refine ⟨S, C ^ 2 * (A * (1 + ρ) ^ c) ^ (b * k), s1, fun y ⟨t, t0, x, m, tr⟩ => ?_⟩
  have hx := a.aux_sym_1588.2 m
  have u : ∀ ζ : ℂ, 0 ≤ ζ.im → ∃ y, complexDef_122 D (G a t ζ) x y := fun ζ z =>
    a.pos (ζ • aux_sym_135 t) (fun j => by simpa [aux_sym_135] using mul_nonneg z (t0 j)) x hx
  have e2 : ∀ ζ y, complexDef_122 D (G a t ζ) x y → ‖aux_sym_1963 a t 0 (f * (fun y => aux_sym_874 (τ y) S ^ b / 𝒥 y ^ 1) ^ k) x ζ‖ ^ 2 =
      C₀⁻¹ ^ k * (aux_sym_2804 D (p * k) f y ^ 2 * aux_sym_4202 (τ y) S ^ (b * k)) := fun ζ y v => by
    rw [aux_sym_1963, pow_zero, div_one, aux_lem_30529 aux_sym_1524 hx (H.aux_lem_22736 _ _ _) v, Pi.mul_apply, Pi.pow_apply, norm_mul, norm_pow, mul_pow, pow_right_comm,
      e1 y v.1, H.aux_sym_9005]
    ring
  obtain ⟨A', e', aux_sym_8744⟩ := H.complex_norm_le_lem_33 (k := 0) hx u aux_sym_1112
  have aux_sym_7579 := (norm_nonneg _).trans (aux_sym_3657 x m)
  have := pow_le_pow_left₀ (norm_nonneg _) (H.aux_lem_14866 (M := √(C₀⁻¹ ^ k * (C ^ 2 * (A * (1 + ρ) ^ c) ^ (b * k))))
    (fun ζ z => (u ζ z).elim fun _ v => (H.complex_analytic_lem_136 hx v aux_sym_1112.1).differentiableAt) aux_sym_8744 fun s => Real.le_sqrt_of_sq_le (by
      have v := H.aux_lem_1224 a t hx s
      have := (aux_lt_lem_475 (aux_sym_1584 h hx) s1).le
      rw [e2 _ _ v, s2 x m _ _ _ v]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (pow_le_pow_left₀ H.aux_le_lem_9931 (aux_sym_5336 x m _ _ _ v) 2) (pow_le_pow_left₀ this
        ((re_le_norm (aux_sym_4202 (τ x) S : ℝ)).trans ((aux_sym_5555 ⟨x, hx⟩).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
          (add_le_add le_rfl (aux_sym_3657 x m)) c) a0))) _) (by positivity) (sq_nonneg C)) (by positivity))) 2
  rw [Real.sq_sqrt (by positivity), e2 I y tr] at this
  exact le_of_mul_le_mul_left this (by positivity)

omit h aux_sym_5344
theorem aux_sym_4440 (aux_sym_10261 : aux_sym_9078.auxDef_369) (aux_sym_3555 : aux_sym_9078.auxDef_12687) (red : auxDef_12687) (sg : auxDef_2420) (up : auxDef_9595) : auxDef_9806 := fun g => (aux_sym_5190 aux_sym_10261 aux_sym_3555 g).imp fun M₀ =>
    And.imp_right fun lv M M0 d D r τ B q p b 𝒥 s h aux_sym_5344 => ⟨fun N n P => (lv _ (Nat.mul_pos M0 n) (d.mul_right N)).elim fun _ L =>
      aux_lem_4388 h aux_sym_5344 L, fun Γ Y k f L hf => by
  obtain ⟨𝒯, L₀⟩ := lv M M0 d
  obtain ⟨Γ₁, Y₁, L₁, u⟩ := aux_eq_lem_13806 up s h one_pos
  obtain ⟨R, -, hR⟩ := aux_lem_173 (of_subgroup_lem_25 L L₁)
  obtain ⟨c, PP, c0, r1⟩ := red D
  choose 𝒞 f1 f2 using fun P => sg D P c c0
  choose S C s1 s2 using aux_sym_7565 h aux_sym_5344 L hf
  obtain ⟨C', hC⟩ := (((R.finite_toSet.preimage (f := ((↑) : D.aux_sym_5807 3 → _)) Subtype.val_injective.injOn).prod
    (PP.finite_toSet.biUnion fun P _ => f1 P)).image fun z => C (linearMapNormDef aux_sym_1524 (aux_decl_416 z.1.2) z.2)).bddAbove
  obtain ⟨ε, e0, _, -, aux_sym_5270⟩ := aux_decl_818 L₀
  obtain ⟨C₀, c1, e⟩ := aux_sym_5344.aux_sym_2804
  refine ⟨√(|C'| / (ε ^ (b * k) * C₀ ^ k)), fun y m => ?_⟩
  obtain ⟨γ, g1, P, g2, aux_sym_8244⟩ := r1 y m
  obtain ⟨a, a1, t, t0, x, a2, a3⟩ := f2 P _ aux_sym_8244
  obtain ⟨δ, d1, d2, d3⟩ := hR γ g1
  obtain ⟨ε', -, aux_sym_5663⟩ := u _ d3.2
  have aux_sym_5336 := (s2 (linearMapNormDef aux_sym_1524 (aux_decl_416 d2) a) (aux_sym_47 δ (aux_sym_47 γ y)) ⟨t, t0, aux_sym_47 δ x, Set.mem_image_of_mem _ a2, (aux_sym_10665.Y.eq_of_complex_lem_101 aux_sym_1524 (aux_decl_416 d2) a _).symm.subst
    (motive := fun Z => D.aux_sym_1065 Z _ _) (aux_sym_10665.Y.of_complex_lem_970 aux_sym_1524 (aux_decl_416 d2) a _ (a.aux_sym_1588.2 a2) a3).2⟩).trans
    ((hC ⟨(⟨δ, d2⟩, a), ⟨d1, Set.mem_biUnion g2 a1⟩, rfl⟩).trans (le_abs_self _))
  have aux_sym_5555 := (aux_sym_5270 _ (aux_mem_lem_2394 ε' (aux_sym_1584 h m))).1 _ (s1 (linearMapNormDef aux_sym_1524 (aux_decl_416 d2) a))
  rw [← aux_sym_10665.P.aux_sym_10662, aux_sym_6529.AuxNs5161.aux_eq_lem_3502 H.aux_decl_458 (L.1 d3.1) m ((aux_iff_lem_1079.1 hf).2 _ d3.1 _ m), aux_sym_5663 y m, H.aux_sym_9005] at aux_sym_5336
  rw [aux_eq_lem_9802 L₀ _ (aux_sym_1584 h m)] at aux_sym_5555
  generalize aux_sym_4202 (aux_sym_9078.aux_sym_47 ε'.1 (τ y)) (S (linearMapNormDef aux_sym_1524 (aux_decl_416 d2) a)) = w at aux_sym_5336 aux_sym_5555
  haveI : Nonempty (aux_sym_9078.aux_sym_6119 g M) := ⟨fun _ => ⟨0, M0⟩⟩
  have aux_sym_6713 := aux_lt_lem_1105 m
  have n0 := (aux_sym_1584 h m).2.det_pos
  refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (aux_lem_612 (aux_sym_9136 M (τ y)) (𝒥 y) (2 * b)) k) (Real.sqrt_nonneg _))
  rw [mul_pow, Real.sq_sqrt (by positivity), div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  refine le_of_mul_le_mul_right ?_ (pow_pos aux_sym_6713 (p * k))
  calc _ = ‖f y‖ ^ 2 * aux_decl_156 D y ^ (p * k) * ε ^ (b * k) * C₀ ^ k := by ring
    _ ≤ ‖f y‖ ^ 2 * aux_decl_156 D y ^ (p * k) * (aux_sym_344 M (τ y) * w) ^ (b * k) * C₀ ^ k := by gcongr
    _ = ‖f y‖ ^ 2 * aux_decl_156 D y ^ (p * k) * w ^ (b * k) * (aux_sym_344 M (τ y) ^ (b * k) * C₀ ^ k) := by ring
    _ ≤ |C'| * (aux_sym_344 M (τ y) ^ (b * k) * C₀ ^ k) := mul_le_mul_of_nonneg_right aux_sym_5336 (by rw [aux_sym_344]; positivity)
    _ = |C'| * ‖aux_sym_9136 M (τ y)‖ ^ (4 * b * k) * (C₀ * ((τ y).map im).det ^ b) ^ k := by rw [aux_sym_344]; ring
    _ = _ := by rw [← e y (aux_sym_773 m)]; ring⟩

end aux_sym_6671.aux_sym_10278.U
