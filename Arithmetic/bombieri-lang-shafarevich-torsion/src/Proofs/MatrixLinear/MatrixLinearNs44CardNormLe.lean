import Proofs.TensorLiouville.ArtinGaloisNs1316CoreArithmeticEq

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace MatrixLinearNs2372.Count2.MatrixLinearNs44

noncomputable section

open Filter Topology Matrix TensorLiouvilleNs66.F TensorLiouvilleNs66.MatrixLinearNs218 MatrixLinearNs2372.Count2.ArtinGaloisNs1316

theorem card_norm_le_of_matrix_lem_4 {m n : Type} [Fintype m] [Fintype n] (A : Matrix m n ℂ) (x : ℝ) (hx : 0 ≤ x)
    (hA : ∀ i j, ‖A i j‖ ≤ x) (v : n → ℂ) : ‖A *ᵥ v‖ ≤ Fintype.card n * x * ‖v‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  calc ‖(A *ᵥ v) i‖ = ‖∑ j, A i j * v j‖ := rfl
    _ ≤ ∑ j, ‖A i j * v j‖ := norm_sum_le _ _
    _ ≤ ∑ _j : n, x * ‖v‖ := Finset.sum_le_sum fun j _ => by
        rw [norm_mul]
        exact mul_le_mul (hA i j) (norm_le_pi_norm v j) (norm_nonneg _) hx
    _ = _ := by simp [mul_assoc]

def matrixDef_390 {K : ℕ} {κ : Type} (A : κ → Fin K → ℤ) : Matrix κ (Fin K) ℂ := Matrix.of fun a j => (A a j : ℂ)

theorem card_norm_abs_eq_zero_lem {K : ℕ} {κ : Type} (A : κ → Fin K → ℤ) (s : Fin K → ℂ) : matrix_linear_prop_of_mvpoly_poly_lem_16 A s = matrixDef_390 A *ᵥ s := rfl

theorem card_norm_le_of_abs_lem {κ : Type} [Fintype κ] {ℓ : ℕ} (G : κ → Fin ℓ → ℤ) (x : ℝ) (hx : 1 ≤ x)
    (hG : ∀ k i, |(G k i : ℝ)| ≤ x) (hinj : ∀ E, matrix_linear_prop_of_mvpoly_poly_lem_16 G E = 0 → E = 0) (E : Fin ℓ → ℂ) :
    ‖E‖ ≤ (ℓ * ℓ.factorial * (Fintype.card κ + 1) ^ ℓ * Fintype.card κ) * x ^ (2 * ℓ + 1) *
      ‖matrix_linear_prop_of_mvpoly_poly_lem_16 G E‖ := by
  classical
  let CombinatoricsGraphNs1094 : Matrix κ (Fin ℓ) ℤ := Matrix.of G
  have diff_det_eq_of_matrix_lem_6 : (CombinatoricsGraphNs1094ᵀ * CombinatoricsGraphNs1094).det ≠ 0 := by
    intro h0
    obtain ⟨v, core_arithmetic_eq_lem_15176, hz⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    have h1 : (CombinatoricsGraphNs1094 *ᵥ v) ⬝ᵥ (CombinatoricsGraphNs1094 *ᵥ v) = 0 := by
      rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, ← Matrix.dotProduct_mulVec, hz,
        dotProduct_zero]
    have h2 := dotProduct_self_eq_zero.1 h1
    have h3 := hinj (fun i => (v i : ℂ)) (by
      funext k
      have : ∑ j, G k j * v j = 0 := congrFun h2 k
      show ∑ j, (G k j : ℂ) * (v j : ℂ) = 0
      exact_mod_cast this)
    apply core_arithmetic_eq_lem_15176
    funext i
    have : (v i : ℂ) = 0 := congrFun h3 i
    exact_mod_cast this
  set H : Matrix (Fin ℓ) (Fin ℓ) ℂ := (matrixDef_390 G)ᵀ * matrixDef_390 G with hH
  have h_step_hyp_52890 : H.det = (((CombinatoricsGraphNs1094ᵀ * CombinatoricsGraphNs1094).det : ℤ) : ℂ) := by
    rw [Int.cast_det]
    congr 1
    ext i j
    simp [hH, matrixDef_390, CombinatoricsGraphNs1094, Matrix.mul_apply]
  have core_arithmetic_eq_lem_3242 : 1 ≤ ‖H.det‖ := by
    rw [h_step_hyp_52890, Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs diff_det_eq_of_matrix_lem_6
  have h_cont_hyp_150 : ∀ k i, ‖matrixDef_390 G k i‖ ≤ x := fun k i => by
    simpa [matrixDef_390, Complex.norm_intCast] using hG k i
  set y : ℝ := (Fintype.card κ + 1) * x ^ 2 with hy
  have hx2 : 1 ≤ x ^ 2 := one_le_pow₀ hx
  have hc0 : (0 : ℝ) ≤ Fintype.card κ := Nat.cast_nonneg _
  have hy1 : 1 ≤ y := by nlinarith
  have h_mem_hyp_2294 : ∀ i j, ‖H i j‖ ≤ y := by
    intro i j
    calc ‖H i j‖ = ‖∑ k, matrixDef_390 G k i * matrixDef_390 G k j‖ := by simp [hH, Matrix.mul_apply]
      _ ≤ ∑ k, ‖matrixDef_390 G k i * matrixDef_390 G k j‖ := norm_sum_le _ _
      _ ≤ ∑ _k : κ, x * x := Finset.sum_le_sum fun k _ => by
          rw [norm_mul]
          exact mul_le_mul (h_cont_hyp_150 k i) (h_cont_hyp_150 k j) (norm_nonneg _) (by linarith)
      _ = Fintype.card κ * x ^ 2 := by simp [sq]
      _ ≤ y := by nlinarith
  have hadj : ∀ i j, ‖H.adjugate i j‖ ≤ ℓ.factorial * y ^ ℓ := by
    intro i j
    rw [Matrix.adjugate_apply]
    have := Matrix.det_le (A := H.updateRow j (Pi.single i 1))
      (abv := NormedField.toAbsoluteValue ℂ) (x := y) (fun a b => by
        show ‖H.updateRow j (Pi.single i 1) a b‖ ≤ y
        rw [Matrix.updateRow_apply]
        split_ifs
        · rw [Pi.single_apply]
          split_ifs
          · simpa using hy1
          · simp only [norm_zero]
            linarith
        · exact h_mem_hyp_2294 a b)
    rw [Fintype.card_fin, nsmul_eq_mul] at this
    exact this
  have e : H.det • E = H.adjugate *ᵥ ((matrixDef_390 G)ᵀ *ᵥ matrix_linear_prop_of_mvpoly_poly_lem_16 G E) := by
    rw [card_norm_abs_eq_zero_lem, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc, ← hH,
      Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
  have mvpoly_poly_eq_lem_1986 := card_norm_le_of_matrix_lem_4 H.adjugate _ (by positivity) hadj ((matrixDef_390 G)ᵀ *ᵥ matrix_linear_prop_of_mvpoly_poly_lem_16 G E)
  have polynomial_rings_eq_lem_4406 := card_norm_le_of_matrix_lem_4 (matrixDef_390 G)ᵀ x (by linarith) (fun i k => h_cont_hyp_150 k i) (matrix_linear_prop_of_mvpoly_poly_lem_16 G E)
  rw [← e, norm_smul, Fintype.card_fin] at mvpoly_poly_eq_lem_1986
  calc ‖E‖ ≤ ‖H.det‖ * ‖E‖ := le_mul_of_one_le_left (norm_nonneg _) core_arithmetic_eq_lem_3242
    _ ≤ ℓ * (ℓ.factorial * y ^ ℓ) * (Fintype.card κ * x * ‖matrix_linear_prop_of_mvpoly_poly_lem_16 G E‖) :=
        mvpoly_poly_eq_lem_1986.trans (mul_le_mul_of_nonneg_left polynomial_rings_eq_lem_4406 (by positivity))
    _ = _ := by rw [hy, mul_pow, ← pow_mul]; ring

theorem norm_abs_exists_lem_6 (κ : Type) [Fintype κ] {K ℓ : ℕ} (κ' : Fin K → Fin ℓ → ℚ) :
    ∃ (c : ℝ) (n : ℕ), 0 ≤ c ∧ ∀ (A : κ → Fin K → ℤ) (T : ℝ), 1 ≤ T → (∀ k j, |(A k j : ℝ)| ≤ T) →
      (∀ E, matrix_linear_prop_of_mvpoly_poly_lem_16 A (core_arithmetic_eq_lem_218 κ' E) = 0 → E = 0) → ∀ E, ‖E‖ ≤ c * T ^ n * ‖matrix_linear_prop_of_mvpoly_poly_lem_16 A (core_arithmetic_eq_lem_218 κ' E)‖ := by
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ)
    (fun p : Fin K × Fin ℓ => κ' p.1 p.2)
  choose k hk using hb
  have polynomial_rings_eq_lem_496 : ((b : ℤ) : ℂ) ≠ 0 := by exact_mod_cast nonZeroDivisors.coe_ne_zero b
  have hk' : ∀ j i, (k (j, i) : ℂ) = ((b : ℤ) : ℂ) * (κ' j i : ℂ) := by
    intro j i
    have := hk (j, i)
    simp only [algebraMap_int_eq, eq_intCast, zsmul_eq_mul] at this
    exact_mod_cast this
  set s : ℝ := 1 + ∑ p, |(k p : ℝ)| with hs
  have hs1 : 1 ≤ s := by
    have : 0 ≤ ∑ p, |(k p : ℝ)| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith
  refine ⟨(ℓ * ℓ.factorial * (Fintype.card κ + 1) ^ ℓ * Fintype.card κ) * s ^ (2 * ℓ + 1) *
    ‖((b : ℤ) : ℂ)‖, 2 * ℓ + 1, by positivity, fun A T hT hA hinj E => ?_⟩
  let G : κ → Fin ℓ → ℤ := fun a i => ∑ j, A a j * k (j, i)
  have hG : ∀ E, matrix_linear_prop_of_mvpoly_poly_lem_16 G E = ((b : ℤ) : ℂ) • matrix_linear_prop_of_mvpoly_poly_lem_16 A (core_arithmetic_eq_lem_218 κ' E) := by
    intro E
    funext a
    simp only [matrix_linear_prop_of_mvpoly_poly_lem_16, G, norm_le_lem_1066, Pi.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul, hk',
      Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
  have h := card_norm_le_of_abs_lem G (s * T) (one_le_mul_of_one_le_of_one_le hs1 hT) (by
    intro a i
    simp only [G, Int.cast_sum, Int.cast_mul]
    calc |∑ j, (A a j : ℝ) * (k (j, i) : ℝ)| ≤ ∑ j, |(A a j : ℝ) * (k (j, i) : ℝ)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j, (∑ i', |(k (j, i') : ℝ)|) * T := Finset.sum_le_sum fun j _ => by
          rw [abs_mul, mul_comm]
          exact mul_le_mul (Finset.single_le_sum (f := fun i' => |(k (j, i') : ℝ)|)
            (fun _ _ => abs_nonneg _) (Finset.mem_univ i)) (hA a j) (abs_nonneg _)
            (Finset.sum_nonneg fun _ _ => abs_nonneg _)
      _ = (∑ p, |(k p : ℝ)|) * T := by rw [← Finset.sum_mul, Fintype.sum_prod_type]
      _ ≤ s * T := by nlinarith) (fun E hE => hinj E (by
    rw [hG] at hE
    exact (smul_eq_zero.1 hE).resolve_left polynomial_rings_eq_lem_496)) E
  rw [hG, norm_smul, mul_pow] at h
  refine h.trans_eq (by ring)

theorem matrix_linear_eq_lem_9876 {r : ℕ} (e : Fin (r + 1) → ℂ) (he : e ≠ 0) :
    ∃ (B : (Fin (r + 1) → ℂ) →ₗ[ℂ] (Fin r → ℂ)) (ρ : (Fin r → ℂ) →ₗ[ℂ] (Fin (r + 1) → ℂ)),
      ∀ E, ∃ t : ℂ, t • e = E - ρ (B E) := by
  have h1 := Submodule.finrank_quotient_add_finrank (Submodule.span ℂ {e})
  rw [finrank_span_singleton he, Module.finrank_fin_fun] at h1
  let φ : ((Fin (r + 1) → ℂ) ⧸ Submodule.span ℂ {e}) ≃ₗ[ℂ] (Fin r → ℂ) :=
    LinearEquiv.ofFinrankEq _ _ (by rw [Module.finrank_fin_fun]; omega)
  obtain ⟨ρ, hρ⟩ := (φ.toLinearMap.comp (Submodule.mkQ _)).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.2 (φ.surjective.comp (Submodule.mkQ_surjective _)))
  refine ⟨φ.toLinearMap.comp (Submodule.mkQ _), ρ, fun E => Submodule.mem_span_singleton.1 ?_⟩
  rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply]
  apply φ.injective
  have := LinearMap.congr_fun hρ ((φ.toLinearMap.comp (Submodule.mkQ _)) E)
  rw [map_sub, map_sub, map_zero, sub_eq_zero]
  exact this.symm

theorem matrix_linear_eq_lem_9768 {E F : Type} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
    (B : E →ₗ[ℂ] F) (ρ : F →ₗ[ℂ] E) (b : ℝ) (hb : 0 < b) (x : E) :
    ((b : ℂ) • ρ) (((b : ℂ)⁻¹ • B) x) = ρ (B x) := by
  have : (b : ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  rw [LinearMap.smul_apply, LinearMap.smul_apply, map_smul, smul_smul, mul_inv_cancel₀ this, one_smul]

theorem core_arithmetic_le_lem_1650 {r : ℕ} (w : Fin r → ℂ) (b : ℝ) (hb : 0 < b) (h : ‖w‖ ≤ b) :
    ‖(b : ℂ)⁻¹ • w‖ ≤ 1 := by
  rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hb,
    inv_mul_le_iff₀ hb, mul_one]
  exact h

theorem abelian_heights_le_lem_18 {α : Type} (S : Finset α) (f : α → ℝ) (hf : ∀ x, 0 ≤ f x) :
    0 < 1 + ∑ x ∈ S, f x ∧ ∀ x ∈ S, f x ≤ 1 + ∑ x ∈ S, f x := by
  have h0 : 0 ≤ ∑ x ∈ S, f x := Finset.sum_nonneg fun x _ => hf x
  exact ⟨by linarith, fun x hx => by
    linarith [Finset.single_le_sum (f := f) (fun x _ => hf x) hx]⟩

theorem matrix_linear_not_of_mvpoly_poly_lem_2 {K : ℕ} {ι L : Type} (T : ℕ → ℝ) (S : ArtinGaloisNs56 K 0)
    (CoreArithmeticNs3162 : ℕ → L → MvPolynomial (ι ⊕ Fin K) ℂ) : IsCoreArithmeticExistsPred10 T S CoreArithmeticNs3162 False := by
  intro s' ℓ μ μ' κ κ' _ _
  have hb := fun m => abelian_heights_le_lem_18 (S m) (fun x => ‖core_arithmetic_eq_lem_218 μ' x.1‖) fun _ => norm_nonneg _
  refine ⟨ℓ, fun m => ((1 + ∑ x ∈ S m, ‖core_arithmetic_eq_lem_218 μ' x.1‖ : ℝ) : ℂ)⁻¹ • LinearMap.id,
    fun m => ((1 + ∑ x ∈ S m, ‖core_arithmetic_eq_lem_218 μ' x.1‖ : ℝ) : ℂ) • LinearMap.id, le_rfl,
    Eventually.of_forall fun m => ⟨0, fun x hx => ?_⟩,
    Eventually.of_forall fun m d ζ E h => ?_, fun h => h.elim⟩
  · rw [sub_zero]
    exact core_arithmetic_le_lem_1650 _ _ (hb m).1 ((hb m).2 x hx)
  · rw [matrix_linear_eq_lem_9768 _ _ _ (hb m).1]
    simpa using h

theorem matrix_linear_prop_of_mvpoly_poly_lem_102 {K : ℕ} {ι L inf_place_fld_8 : Type} [Fintype inf_place_fld_8] (T : ℕ → ℝ) (hT : TensorLiouvilleNs66.GL.MatrixLinearNs1090 T) (S : ArtinGaloisNs56 K 0)
    (CoreArithmeticNs3162 : ℕ → L → MvPolynomial (ι ⊕ Fin K) ℂ) (A : ℕ → inf_place_fld_8 → Fin K → ℤ)
    (hA : ∀ᶠ m in PolynomialRingsNs2228, (∀ k j, |(A m k j : ℝ)| ≤ T m) ∧
      (∀ d s ζ, matrix_linear_prop_of_mvpoly_poly_lem_16 (A m) s = 0 → MatrixLinearNs100 (CoreArithmeticNs3162 m) d ζ → MatrixLinearNs100 (CoreArithmeticNs3162 m) d (ζ + s)) ∧
      ∀ x ∈ S m, ‖matrix_linear_prop_of_mvpoly_poly_lem_16 (A m) x.1‖ ≤ T m) : IsCoreArithmeticExistsPred10 T S CoreArithmeticNs3162 True := by
  classical
  intro s' ℓ μ μ' κ κ' h_exists_hyp_268 ⟨C, hC⟩
  rcases (hyperfilter ℕ).em (fun m => ∀ E, matrix_linear_prop_of_mvpoly_poly_lem_16 (A m) (core_arithmetic_eq_lem_218 κ' E) = 0 → E = 0) with h | h
  · obtain ⟨c, n, hc, hb⟩ := norm_abs_exists_lem_6 inf_place_fld_8 κ'
    have h_prime_mem_hyp_6 : ∀ m, 0 < T m ^ (n + 3) := fun m => pow_pos (by linarith [hT.2 m]) _
    set N := ‖LinearMap.toContinuousLinearMap (core_arithmetic_eq_lem_218 κ)‖ with hN
    have val_fld_4070 : 0 ≤ N := norm_nonneg _
    refine ⟨ℓ, fun m => ((T m ^ (n + 3) : ℝ) : ℂ)⁻¹ • LinearMap.id,
      fun m => ((T m ^ (n + 3) : ℝ) : ℂ) • LinearMap.id, le_rfl, ?_,
      Eventually.of_forall fun m d ζ E h => ?_, fun _ _ => ⟨((n + 3 : ℕ) : ℝ),
        Eventually.of_forall fun m E => ?_⟩⟩
    · filter_upwards [h, hA, hC, hT.1.eventually_ge_atTop (c * (2 + K * (N * (2 * |C|))))]
        with m h1 h2 ⟨c0, h3⟩ h4
      by_cases hn : (S m).Nonempty
      swap
      · exact ⟨0, fun x hx => absurd ⟨x, hx⟩ hn⟩
      obtain ⟨x', hx'⟩ := hn
      refine ⟨_, fun x hx => by
        rw [← map_sub _ (core_arithmetic_eq_lem_218 μ' x.1) (core_arithmetic_eq_lem_218 μ' x'.1)]
        refine core_arithmetic_le_lem_1650 _ _ (h_prime_mem_hyp_6 m) ?_
        have val_fld_5822 := hT.2 m
        have val_fld_2864 : 0 ≤ T m := by linarith
        have matrix_linear_eq_lem_4104 := hb (A m) (T m) val_fld_5822 h2.1 h1 (core_arithmetic_eq_lem_218 μ' x.1 - core_arithmetic_eq_lem_218 μ' x'.1)
        have e : matrix_linear_prop_of_mvpoly_poly_lem_16 (A m) (core_arithmetic_eq_lem_218 κ' (core_arithmetic_eq_lem_218 μ' x.1 - core_arithmetic_eq_lem_218 μ' x'.1)) = matrix_linear_prop_of_mvpoly_poly_lem_16 (A m) x.1 - matrix_linear_prop_of_mvpoly_poly_lem_16 (A m) x'.1 -
            matrixDef_390 (A m) *ᵥ core_arithmetic_eq_lem_218 κ (core_arithmetic_eq_lem_218 μ x.1 - c0 - (core_arithmetic_eq_lem_218 μ x'.1 - c0)) := by
          simp only [card_norm_abs_eq_zero_lem, ← Matrix.mulVec_sub]
          congr 1
          have e1 := h_exists_hyp_268 x.1
          have e2 := h_exists_hyp_268 x'.1
          simp only [map_sub]
          rw [← eq_sub_iff_add_eq'] at e1 e2
          rw [e1, e2]
          abel
        have mvpoly_poly_eq_lem_1986 : ‖core_arithmetic_eq_lem_218 μ x.1 - c0 - (core_arithmetic_eq_lem_218 μ x'.1 - c0)‖ ≤ 2 * |C| * T m := by
          have := (norm_sub_le _ _).trans (add_le_add (h3 x hx) (h3 x' hx'))
          nlinarith [mul_le_mul_of_nonneg_right (le_abs_self C) val_fld_2864]
        have polynomial_rings_eq_lem_4406 : ‖core_arithmetic_eq_lem_218 κ (core_arithmetic_eq_lem_218 μ x.1 - c0 - (core_arithmetic_eq_lem_218 μ x'.1 - c0))‖ ≤ N * (2 * |C| * T m) :=
          ((LinearMap.toContinuousLinearMap (core_arithmetic_eq_lem_218 κ)).le_opNorm _).trans
            (mul_le_mul_of_nonneg_left mvpoly_poly_eq_lem_1986 val_fld_4070)
        have polynomial_rings_eq_lem_3516 := (card_norm_le_of_matrix_lem_4 (matrixDef_390 (A m)) (T m) val_fld_2864 (fun k j => by
          simpa [matrixDef_390, Complex.norm_intCast] using h2.1 k j) _).trans
          (mul_le_mul_of_nonneg_left polynomial_rings_eq_lem_4406 (by positivity))
        rw [Fintype.card_fin] at polynomial_rings_eq_lem_3516
        have polynomial_rings_exists_lem_690 : ‖matrix_linear_prop_of_mvpoly_poly_lem_16 (A m) (core_arithmetic_eq_lem_218 κ' (core_arithmetic_eq_lem_218 μ' x.1 - core_arithmetic_eq_lem_218 μ' x'.1))‖ ≤
            (2 + K * (N * (2 * |C|))) * T m ^ 2 := by
          rw [e]
          have := (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
            (add_le_add (h2.2.2 x hx) (h2.2.2 x' hx'))) polynomial_rings_eq_lem_3516)
          nlinarith
        calc ‖core_arithmetic_eq_lem_218 μ' x.1 - core_arithmetic_eq_lem_218 μ' x'.1‖ ≤ c * T m ^ n * ((2 + K * (N * (2 * |C|))) * T m ^ 2) :=
              matrix_linear_eq_lem_4104.trans (mul_le_mul_of_nonneg_left polynomial_rings_exists_lem_690 (by positivity))
          _ = c * (2 + K * (N * (2 * |C|))) * T m ^ (n + 2) := by ring
          _ ≤ T m * T m ^ (n + 2) := mul_le_mul_of_nonneg_right h4 (by positivity)
          _ = T m ^ (n + 3) := by ring⟩
    · rw [matrix_linear_eq_lem_9768 _ _ _ (h_prime_mem_hyp_6 m)]
      simpa using h
    · rw [Real.rpow_natCast]
      show ‖E‖ ≤ _ * ‖((T m ^ (n + 3) : ℝ) : ℂ)⁻¹ • E‖
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (h_prime_mem_hyp_6 m),
        mul_inv_cancel_left₀ (h_prime_mem_hyp_6 m).ne']
  · obtain _ | r := ℓ
    · obtain ⟨m, hm⟩ := h.exists
      exact absurd (fun E _ => Subsingleton.elim _ _) hm
    have key : ∀ m, ∃ (B : (Fin (r + 1) → ℂ) →ₗ[ℂ] (Fin r → ℂ))
        (ρ : (Fin r → ℂ) →ₗ[ℂ] (Fin (r + 1) → ℂ)), (¬ ∀ E, matrix_linear_prop_of_mvpoly_poly_lem_16 (A m) (core_arithmetic_eq_lem_218 κ' E) = 0 → E = 0) →
        ∀ E, matrix_linear_prop_of_mvpoly_poly_lem_16 (A m) (core_arithmetic_eq_lem_218 κ' (E - ρ (B E))) = 0 := by
      intro m
      by_cases hm : ∀ E, matrix_linear_prop_of_mvpoly_poly_lem_16 (A m) (core_arithmetic_eq_lem_218 κ' E) = 0 → E = 0
      · exact ⟨0, 0, fun h => absurd hm h⟩
      obtain ⟨e, he⟩ := not_forall.1 hm
      obtain ⟨he1, matrix_linear_eq_lem_6442⟩ := Classical.not_imp.1 he
      obtain ⟨B, ρ, hB⟩ := matrix_linear_eq_lem_9876 e matrix_linear_eq_lem_6442
      refine ⟨B, ρ, fun _ E => ?_⟩
      obtain ⟨t, ht⟩ := hB E
      rw [← ht, map_smul, card_norm_abs_eq_zero_lem, Matrix.mulVec_smul, ← card_norm_abs_eq_zero_lem, he1, smul_zero]
    choose B ρ hB using key
    have hb := fun m => abelian_heights_le_lem_18 (S m) (fun x => ‖B m (core_arithmetic_eq_lem_218 μ' x.1)‖) fun _ => norm_nonneg _
    refine ⟨r, fun m => ((1 + ∑ x ∈ S m, ‖B m (core_arithmetic_eq_lem_218 μ' x.1)‖ : ℝ) : ℂ)⁻¹ • B m,
      fun m => ((1 + ∑ x ∈ S m, ‖B m (core_arithmetic_eq_lem_218 μ' x.1)‖ : ℝ) : ℂ) • ρ m, Nat.le_succ r,
      Eventually.of_forall fun m => ⟨0, fun x hx => ?_⟩, ?_, fun _ h => absurd h (by omega)⟩
    · rw [sub_zero]
      exact core_arithmetic_le_lem_1650 _ _ (hb m).1 ((hb m).2 x hx)
    · filter_upwards [h, hA] with m h1 h2 d ζ E h3
      rw [matrix_linear_eq_lem_9768 _ _ _ (hb m).1]
      exact h2.2.1 _ _ _ (hB m h1 E) h3

theorem matrix_linear_eq_lem_5064 : TensorLiouvilleNs66.MatrixLinearNs218.IsMatrixLinearEqPred740 :=
  matrix_linear_prop_lem_2058 TensorLiouvilleNs66.GL.MatrixLinearNs2594.matrix_linear_eq_lem_11116 MatrixLinearFrameNs2.complex_analytic_eq_lem_198 MatrixLinearFrameNs2.complex_analytic_eq_lem_1000 MatrixLinearFrameNs2.complex_analytic_eq_lem_264
    ComplexAnalyticFrameNs.complex_analytic_eq_lem_288 ComplexAnalyticFrameNs.complex_analytic_eq_lem_570 ComplexAnalyticFrameNs.complex_analytic_eq_lem_490 MatrixLinearFrameNs2.complex_analytic_eq_lem_94
    MatrixLinearFrameNs2.matrix_linear_eq_lem_10588 ComplexAnalyticFrameNs.polynomial_rings_eq_lem_2188 ComplexAnalyticFrameNs.abs_mem_lem_390

section
variable {K : ℕ} {ι L α β : Type} [Fintype ι] [DecidableEq ι] [Fintype α]
  (F : α → (Fin K → ℂ) → ℂ) (MatrixLinearNs1282 : ℕ → Finset (Fin K → ℂ)) (v : ℕ → (Fin K → ℂ) → ι → ℤ)
  (a : ℕ → β → α → ℂ) (R : ℕ → L → MvPolynomial (ι ⊕ Fin K) ℂ)

abbrev MatrixLinearNs328 : ArtinGaloisNs80 where
  K := K
  ι := ι
  L := L
  PolynomialRingsNs756 m d ζ := ComplexAnalyticNs60 F (a m) ζ ∧ MatrixLinearNs100 (R m) d ζ
  ArtinGaloisNs636 m d ζ := ζ ∈ MatrixLinearNs1282 m ∧ (∃ p' ∈ MatrixLinearNs1282 m, d = v m p') ∧ MatrixLinearNs100 (R m) (matrixLinearDef_836 d) ζ
  R l m ζ := MvPolynomial.bind₁ (Sum.elim MvPolynomial.X fun j => MvPolynomial.C (ζ j)) (R m l)

def mvpolyPolyDef_330 (d : ℕ → ι → ℤ) (m : ℕ) (l : L) : MvPolynomial (Empty ⊕ Fin K) ℂ :=
  MvPolynomial.bind₁ (Sum.elim (fun e => MvPolynomial.C (matrixLinearDef_836 (d m) e))
    fun j => MvPolynomial.X (Sum.inr j)) (R m l)

abbrev MatrixLinearNs14 (d : ℕ → ι → ℤ) : ArtinGaloisNs80 where
  K := K
  ι := Empty
  L := Empty
  PolynomialRingsNs756 m d' ζ := ComplexAnalyticNs60 F (a m) ζ ∧ MatrixLinearNs100 (mvpolyPolyDef_330 R d m) d' ζ
  ArtinGaloisNs636 m _ ζ := (MatrixLinearNs328 F MatrixLinearNs1282 v a R).ArtinGaloisNs636 m (d m) ζ
  R l _ _ := l.elim

omit [Fintype ι] [DecidableEq ι] in
theorem matrix_linear_iff_lem_486 (d : ℕ → ι → ℤ) (m : ℕ) (d' : Empty → ℂ) (ζ : Fin K → ℂ) :
    MatrixLinearNs100 (mvpolyPolyDef_330 R d m) d' ζ ↔ MatrixLinearNs100 (R m) (matrixLinearDef_836 (d m)) ζ := by
  refine forall_congr' fun l => ?_
  rw [mvpolyPolyDef_330, MatrixLinearFrameNs2.mvpoly_poly_eq_lem_1078]
  have : (fun i => MvPolynomial.eval (Sum.elim d' ζ) (Sum.elim (fun e => MvPolynomial.C (matrixLinearDef_836 (d m) e))
      (fun j => MvPolynomial.X (Sum.inr j)) i)) = Sum.elim (matrixLinearDef_836 (d m)) ζ := by
    funext i
    rcases i with e | j <;> simp
  rw [this]

theorem matrix_eq_lem_2910 (m : ℕ) (d : ι → ℂ) (ζ : Fin K → ℂ) :
    (∀ l, MvPolynomial.eval d ((MatrixLinearNs328 F MatrixLinearNs1282 v a R).R l m ζ) = 0) ↔ MatrixLinearNs100 (R m) d ζ := by
  refine forall_congr' fun l => ?_
  show MvPolynomial.eval d (MvPolynomial.bind₁ _ (R m l)) = 0 ↔ _
  rw [MatrixLinearFrameNs2.mvpoly_poly_eq_lem_1078]
  have : (fun i => MvPolynomial.eval d (Sum.elim MvPolynomial.X (fun j => MvPolynomial.C (ζ j)) i)) =
      Sum.elim d ζ := by
    funext i
    rcases i with e | j <;> simp
  rw [this]

theorem matrix_linear_prop_of_matrix_lem [Fintype L] [Fintype β] (κ : Type) [Fintype κ] (𝔉 : Set (Fin K → ℂ)) (c : ℝ) (δ : ℕ)
    (h_step_hyp_54000 : ∀ ζ ∈ 𝔉, ∀ j, 0 ≤ (ζ j).im ∧ |(ζ j).re| ≤ c)
    (hF : ∀ q ∈ closure (polynomial_rings_eq_lem_5644 '' 𝔉), ∀ i, AnalyticAt ℂ (F i) q) (T : ℕ → ℝ) (hT : TensorLiouvilleNs66.GL.MatrixLinearNs1090 T)
    (IsPolyCoeffNatDegLePred6 : ∀ m l, (R m l).totalDegree ≤ δ)
    (matrix_linear_exists_lem_288 : ∀ m, ∀ p ∈ MatrixLinearNs1282 m, p ∈ 𝔉 ∧ ComplexAnalyticNs60 F (a m) p ∧ ∀ e, |(v m p e : ℝ)| ≤ T m)
    (hA : ∀ m, ∀ p' ∈ MatrixLinearNs1282 m, ∃ A : κ → Fin K → ℤ, (∀ k j, |(A k j : ℝ)| ≤ T m) ∧
      (∀ s ζ, matrix_linear_prop_of_mvpoly_poly_lem_16 A s = 0 → MatrixLinearNs100 (R m) (matrixLinearDef_836 (v m p')) ζ → MatrixLinearNs100 (R m) (matrixLinearDef_836 (v m p')) (ζ + s)) ∧
      ∀ p ∈ MatrixLinearNs1282 m, MatrixLinearNs100 (R m) (matrixLinearDef_836 (v m p')) p → ‖matrix_linear_prop_of_mvpoly_poly_lem_16 A p‖ ≤ T m)
    (S : ArtinGaloisNs56 K 0) (g : MatrixLinearNs920 (MatrixLinearNs328 F MatrixLinearNs1282 v a R)) (hR : D.CoreArithmeticNs872 (MatrixLinearNs328 F MatrixLinearNs1282 v a R) S g) (hB : ContainsSpecialLinear T S) :
    False := by
  classical
  refine D.finrank_exists_of_card_abs_lem (MatrixLinearNs328 F MatrixLinearNs1282 v a R) T ⟨fun m d ζ h => (matrix_eq_lem_2910 F MatrixLinearNs1282 v a R m d ζ).2 h.2,
    fun m d d' ζ ζ' h h' hr => ⟨h.1, h'.2.1, (matrix_eq_lem_2910 F MatrixLinearNs1282 v a R m _ ζ).1 hr⟩⟩ ?_ ?_ S g hT hR hB
  · intro S g _ hR hB hM Pm δ' hd hP
    obtain ⟨S', MatrixLinearNs718, h1, h2, h3, -⟩ := tensor_liouville_prop_of_mvpoly_poly_lem_8 (MatrixLinearNs328 F MatrixLinearNs1282 v a R) T S g hT hB hM F a 𝔉 c R δ h_step_hyp_54000 hF
      IsPolyCoeffNatDegLePred6 (fun _ _ _ => Iff.rfl) (combinatorics_graph_eq_lem_1574 hR fun m x h => by
        obtain ⟨⟨h1, ⟨p', hp', h2⟩, h3⟩, -⟩ := h
        refine ⟨(matrix_linear_exists_lem_288 m _ h1).1, ⟨(matrix_linear_exists_lem_288 m _ h1).2.1, h3⟩, ?_⟩
        rw [h2]
        exact (matrix_linear_exists_lem_288 m _ hp').2.2) False (matrix_linear_not_of_mvpoly_poly_lem_2 T S R) Pm δ' hd hP
    exact ⟨S', MatrixLinearNs718, h1, h2, h3⟩
  · intro S g hR hB hC
    obtain ⟨d, hd⟩ : ∃ d : ℕ → ι → ℤ, ∀ᶠ m in PolynomialRingsNs2228, ∀ x ∈ S m, g m x = d m := Filter.Eventually.choice hC
    have key : ∀ m, ∃ A : κ → Fin K → ℤ, (∃ p' ∈ MatrixLinearNs1282 m, d m = v m p') →
        (∀ k j, |(A k j : ℝ)| ≤ T m) ∧
        (∀ s ζ, matrix_linear_prop_of_mvpoly_poly_lem_16 A s = 0 → MatrixLinearNs100 (R m) (matrixLinearDef_836 (d m)) ζ → MatrixLinearNs100 (R m) (matrixLinearDef_836 (d m)) (ζ + s)) ∧
        ∀ p ∈ MatrixLinearNs1282 m, MatrixLinearNs100 (R m) (matrixLinearDef_836 (d m)) p → ‖matrix_linear_prop_of_mvpoly_poly_lem_16 A p‖ ≤ T m := by
      intro m
      by_cases h : ∃ p' ∈ MatrixLinearNs1282 m, d m = v m p'
      · obtain ⟨p', hp', e⟩ := h
        obtain ⟨A, hA'⟩ := hA m p' hp'
        exact ⟨A, fun _ => e ▸ hA'⟩
      · exact ⟨0, fun h' => absurd h' h⟩
    choose A hA' using key
    refine matrix_linear_eq_lem_5064 (MatrixLinearNs14 F MatrixLinearNs1282 v a R d) T ⟨fun l => l.elim, fun _ _ _ _ l => l.elim,
      fun _ _ _ _ _ h _ _ => h⟩ TensorLiouvilleNs66.CoreArithmeticNs116.core_arithmetic_eq_lem_13946 TensorLiouvilleNs66.B.ConvexMeasureNs28.combinatorics_graph_eq_lem_2632
      TensorLiouvilleNs66.F.TensorLiouvilleNs196.tensor_liouville_eq_lem_214 TensorLiouvilleNs66.F.TensorLiouvilleNs196.card_exists_lem_110 ?_ S (fun _ _ e => e.elim) hT ?_ hB
    · intro S g _ hR hB hM Pm δ' hd hP
      obtain ⟨S', MatrixLinearNs718, h1, h2, h3, h4⟩ := tensor_liouville_prop_of_mvpoly_poly_lem_8 (MatrixLinearNs14 F MatrixLinearNs1282 v a R d) T S g hT hB hM F a 𝔉 c
        (mvpolyPolyDef_330 R d) δ h_step_hyp_54000 hF (fun m l => (MatrixLinearFrameNs2.mvpoly_poly_tot_deg_le_lem_10 _ (by
          rintro (e | j)
          · simp
          · simp) _).trans (IsPolyCoeffNatDegLePred6 m l)) (fun _ _ _ => Iff.rfl) (combinatorics_graph_eq_lem_1574 hR fun m x h =>
          ⟨(matrix_linear_exists_lem_288 m _ h.1.1).1, ⟨(matrix_linear_exists_lem_288 m _ h.1.1).2.1, (matrix_linear_iff_lem_486 R d m _ _).2 h.1.2.2⟩,
            fun e => e.elim⟩) True (matrix_linear_prop_of_mvpoly_poly_lem_102 T hT S _ A (by
          filter_upwards [hR, ComplexAnalyticFrameNs.polynomial_rings_eventually_lem_18 hT hB] with m h1 ⟨x, hx⟩
          obtain ⟨a1, a2, a3⟩ := hA' m (h1 x hx).1.2.1
          refine ⟨a1, fun d' s ζ hs h => (matrix_linear_iff_lem_486 R d m _ _).2 (a2 s ζ hs ((matrix_linear_iff_lem_486 R d m _ _).1 h)),
            fun y hy => a3 _ (h1 y hy).1.1 (h1 y hy).1.2.2⟩)) Pm δ' hd hP
      exact ⟨S', MatrixLinearNs718, h1, h2, h3.inj, h3.base, h3.prop_fld_596, h3.prop_fld_484, h3.prop_fld_1592, h3.prop_fld_654,
        h3.prop_fld_1870, h3.inj_fld, h3.prop_fld_564, h3.prop_fld_524, h3.deriv_coeff_nat_deg_eq_lem_10, h3.convex_measure_eq_lem_6880, h3.prop_fld_1978, h3.prop_fld_2002,
        h3.prop_fld_1166, h4 trivial, h3.encode, h3.core_arithmetic_eq_lem_5498⟩
    · filter_upwards [hR, hd] with m h1 h2 x hx
      have h3 : (MatrixLinearNs328 F MatrixLinearNs1282 v a R).ArtinGaloisNs636 m (d m) x.1 := h2 x hx ▸ (h1 x hx).1
      refine ⟨h3, fun ⟨d', ζ, _, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690, core_arithmetic_le_lem_4402, _⟩ => (h1 x hx).2 ⟨d m, h3, fun _ => matrixLinearDef_836 (d m), ζ,
        analyticAt_const, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, rfl, polynomial_rings_exists_lem_690,
        core_arithmetic_le_lem_4402.mono fun s hs => ⟨hs.1, (matrix_linear_iff_lem_486 R d m _ _).1 hs.2⟩, fun e e' => ?_⟩⟩
      refine ⟨MvPolynomial.X 0 - MvPolynomial.C (matrixLinearDef_836 (d m) e), ?_, Eventually.of_forall fun s => by simp⟩
      intro h0
      have h1 := congrArg (MvPolynomial.eval (fun _ => matrixLinearDef_836 (d m) e + 1)) h0
      simp at h1

end

end

end MatrixLinearNs2372.Count2.MatrixLinearNs44

namespace MatrixLinearNs2372.Count2

open Filter Topology TensorLiouvilleNs66.F TensorLiouvilleNs66.MatrixLinearNs218

theorem matrix_linear_eq_lem_10514 : IsMvpolyPolyAbsExistsPred20 := by
  intro K δ ι L κ α β _ _ _ _ _ F 𝔉 c h_step_hyp_54000 hF ε hε
  classical
  by_contra coeff_ne_zero_of_val_lem
  have key := fun m : ℕ => not_exists.1 coeff_ne_zero_of_val_lem (m : ℝ)
  simp only [not_forall, exists_prop] at key
  choose T MatrixLinearNs1282 v a R val_fld_5822 IsPolyCoeffNatDegLePred6 matrix_linear_exists_lem_288 hA hc hno using key
  let T' : ℕ → ℝ := fun m => max (T m) m
  have hle : ∀ m, T m ≤ T' m := fun m => le_max_left _ _
  let S : ArtinGaloisNs56 K 0 := fun m => (MatrixLinearNs1282 m).image (fun z => (z, (0 : Fin 0 → ℂ)))
  refine MatrixLinearNs44.matrix_linear_prop_of_matrix_lem F MatrixLinearNs1282 v a R κ 𝔉 c δ h_step_hyp_54000 hF T' ?_ IsPolyCoeffNatDegLePred6
    (fun m p hp => ⟨(matrix_linear_exists_lem_288 m p hp).1, (matrix_linear_exists_lem_288 m p hp).2.1, fun e => ((matrix_linear_exists_lem_288 m p hp).2.2.2 e).trans (hle m)⟩)
    (fun m p' hp' => ?_) S (fun m x => v m x.1) ?_ ?_
  · refine ⟨?_, fun m => le_trans (val_fld_5822 m) (hle m)⟩
    have h1 : Tendsto (fun m : ℕ => (m : ℝ)) PolynomialRingsNs2228 atTop :=
      tendsto_natCast_atTop_atTop.mono_left
        (hyperfilter_le_cofinite.trans_eq Nat.cofinite_eq_atTop)
    exact tendsto_atTop_mono (fun m => le_max_right _ _) h1
  · obtain ⟨A, h1, h2, h3⟩ := hA m p' hp'
    exact ⟨A, fun k j => (h1 k j).trans (hle m), h2, fun p hp h => (h3 p hp h).trans (hle m)⟩
  · refine Filter.Eventually.of_forall fun m x hx => ?_
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hx
    refine ⟨⟨hz, ⟨z, hz, rfl⟩, (matrix_linear_exists_lem_288 m z hz).2.2.1⟩, ?_⟩
    rintro ⟨d₀, ⟨-, ⟨p', hp', rfl⟩, -⟩, hG⟩
    exact hno m ⟨z, hz, p', hp', hG⟩
  · refine ⟨min ε 1, lt_min hε one_pos, ?_⟩
    filter_upwards [MatrixLinearNs568.matrix_linear_eventually_lem_152] with m hm
    have hcard : (S m).card = (MatrixLinearNs1282 m).card :=
      Finset.card_image_of_injective _ (fun z w hzw => congrArg Prod.fst hzw)
    rw [hcard]
    have hc' := hc m
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have h_step_hyp_45116 : 1 ≤ T m ^ ε := Real.one_le_rpow (val_fld_5822 m) hε.le
    rcases le_total (T m) (m : ℝ) with h | h
    · have e : T' m = m := max_eq_right h
      rw [e]
      calc (m : ℝ) ^ min ε 1 ≤ (m : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hm1 (min_le_right _ _)
        _ = m := Real.rpow_one _
        _ ≤ m * T m ^ ε := le_mul_of_one_le_right (by linarith) h_step_hyp_45116
        _ ≤ _ := hc'.le
    · have e : T' m = T m := max_eq_left h
      rw [e]
      calc T m ^ min ε 1 ≤ T m ^ ε :=
            Real.rpow_le_rpow_of_exponent_le (val_fld_5822 m) (min_le_left _ _)
        _ ≤ m * T m ^ ε := le_mul_of_one_le_left (by linarith) hm1
        _ ≤ _ := hc'.le

end MatrixLinearNs2372.Count2
