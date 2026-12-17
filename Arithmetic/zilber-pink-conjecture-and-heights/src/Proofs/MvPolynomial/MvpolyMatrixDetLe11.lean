import Proofs.MvPolynomial.MvpolyFinrankSubmodule7

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_9078.AuxNs20.AuxNs165

noncomputable section

open Filter Topology Matrix aux_sym_2662.F aux_sym_2662.AuxNs667 aux_sym_9078.AuxNs20.AuxStruct153

theorem norm_card_le_of_matrix_lem_3 {m n : Type} [Fintype m] [Fintype n] (A : Matrix m n ℂ) (x : ℝ) (hx : 0 ≤ x)
    (hA : ∀ i j, ‖A i j‖ ≤ x) (v : n → ℂ) : ‖A *ᵥ v‖ ≤ Fintype.card n * x * ‖v‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  calc ‖(A *ᵥ v) i‖ = ‖∑ j, A i j * v j‖ := rfl
    _ ≤ ∑ j, ‖A i j * v j‖ := norm_sum_le _ _
    _ ≤ ∑ _j : n, x * ‖v‖ := Finset.sum_le_sum fun j _ => by
        rw [norm_mul]
        exact mul_le_mul (hA i j) (norm_le_pi_norm v j) (norm_nonneg _) hx
    _ = _ := by simp [mul_assoc]

def aux_sym_3979 {K : ℕ} {κ : Type} (A : κ → Fin K → ℤ) : Matrix κ (Fin K) ℂ := Matrix.of fun a j => (A a j : ℂ)

theorem aux_sym_441 {K : ℕ} {κ : Type} (A : κ → Fin K → ℤ) (s : Fin K → ℂ) : aux_sym_378 A s = aux_sym_3979 A *ᵥ s := rfl

theorem norm_card_le_of_complex_lem_29 {κ : Type} [Fintype κ] {ℓ : ℕ} (G : κ → Fin ℓ → ℤ) (x : ℝ) (hx : 1 ≤ x)
    (hG : ∀ k i, |(G k i : ℝ)| ≤ x) (hinj : ∀ E, aux_sym_378 G E = 0 → E = 0) (E : Fin ℓ → ℂ) :
    ‖E‖ ≤ (ℓ * ℓ.factorial * (Fintype.card κ + 1) ^ ℓ * Fintype.card κ) * x ^ (2 * ℓ + 1) *
      ‖aux_sym_378 G E‖ := by
  classical
  let aux_sym_10880 : Matrix κ (Fin ℓ) ℤ := Matrix.of G
  have aux_sym_6395 : (aux_sym_10880ᵀ * aux_sym_10880).det ≠ 0 := by
    intro h0
    obtain ⟨v, aux_sym_6589, hz⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    have h1 : (aux_sym_10880 *ᵥ v) ⬝ᵥ (aux_sym_10880 *ᵥ v) = 0 := by
      rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, ← Matrix.dotProduct_mulVec, hz,
        dotProduct_zero]
    have h2 := dotProduct_self_eq_zero.1 h1
    have h3 := hinj (fun i => (v i : ℂ)) (by
      funext k
      have : ∑ j, G k j * v j = 0 := congrFun h2 k
      show ∑ j, (G k j : ℂ) * (v j : ℂ) = 0
      exact_mod_cast this)
    apply aux_sym_6589
    funext i
    have : (v i : ℂ) = 0 := congrFun h3 i
    exact_mod_cast this
  set H : Matrix (Fin ℓ) (Fin ℓ) ℂ := (aux_sym_3979 G)ᵀ * aux_sym_3979 G with hH
  have h_step_46829 : H.det = (((aux_sym_10880ᵀ * aux_sym_10880).det : ℤ) : ℂ) := by
    rw [Int.cast_det]
    congr 1
    ext i j
    simp [hH, aux_sym_3979, aux_sym_10880, Matrix.mul_apply]
  have aux_sym_1538 : 1 ≤ ‖H.det‖ := by
    rw [h_step_46829, Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs aux_sym_6395
  have h_step_32086 : ∀ k i, ‖aux_sym_3979 G k i‖ ≤ x := fun k i => by
    simpa [aux_sym_3979, Complex.norm_intCast] using hG k i
  set y : ℝ := (Fintype.card κ + 1) * x ^ 2 with hy
  have hx2 : 1 ≤ x ^ 2 := one_le_pow₀ hx
  have hc0 : (0 : ℝ) ≤ Fintype.card κ := Nat.cast_nonneg _
  have hy1 : 1 ≤ y := by nlinarith
  have h_step_29811 : ∀ i j, ‖H i j‖ ≤ y := by
    intro i j
    calc ‖H i j‖ = ‖∑ k, aux_sym_3979 G k i * aux_sym_3979 G k j‖ := by simp [hH, Matrix.mul_apply]
      _ ≤ ∑ k, ‖aux_sym_3979 G k i * aux_sym_3979 G k j‖ := norm_sum_le _ _
      _ ≤ ∑ _k : κ, x * x := Finset.sum_le_sum fun k _ => by
          rw [norm_mul]
          exact mul_le_mul (h_step_32086 k i) (h_step_32086 k j) (norm_nonneg _) (by linarith)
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
        · exact h_step_29811 a b)
    rw [Fintype.card_fin, nsmul_eq_mul] at this
    exact this
  have e : H.det • E = H.adjugate *ᵥ ((aux_sym_3979 G)ᵀ *ᵥ aux_sym_378 G E) := by
    rw [aux_sym_441, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc, ← hH,
      Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
  have aux_sym_8407 := norm_card_le_of_matrix_lem_3 H.adjugate _ (by positivity) hadj ((aux_sym_3979 G)ᵀ *ᵥ aux_sym_378 G E)
  have aux_sym_6691 := norm_card_le_of_matrix_lem_3 (aux_sym_3979 G)ᵀ x (by linarith) (fun i k => h_step_32086 k i) (aux_sym_378 G E)
  rw [← e, norm_smul, Fintype.card_fin] at aux_sym_8407
  calc ‖E‖ ≤ ‖H.det‖ * ‖E‖ := le_mul_of_one_le_left (norm_nonneg _) aux_sym_1538
    _ ≤ ℓ * (ℓ.factorial * y ^ ℓ) * (Fintype.card κ * x * ‖aux_sym_378 G E‖) :=
        aux_sym_8407.trans (mul_le_mul_of_nonneg_left aux_sym_6691 (by positivity))
    _ = _ := by rw [hy, mul_pow, ← pow_mul]; ring

theorem aux_lem_9603 (κ : Type) [Fintype κ] {K ℓ : ℕ} (κ' : Fin K → Fin ℓ → ℚ) :
    ∃ (c : ℝ) (n : ℕ), 0 ≤ c ∧ ∀ (A : κ → Fin K → ℤ) (T : ℝ), 1 ≤ T → (∀ k j, |(A k j : ℝ)| ≤ T) →
      (∀ E, aux_sym_378 A (aux_sym_274 κ' E) = 0 → E = 0) → ∀ E, ‖E‖ ≤ c * T ^ n * ‖aux_sym_378 A (aux_sym_274 κ' E)‖ := by
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ)
    (fun p : Fin K × Fin ℓ => κ' p.1 p.2)
  choose k hk using hb
  have aux_sym_989 : ((b : ℤ) : ℂ) ≠ 0 := by exact_mod_cast nonZeroDivisors.coe_ne_zero b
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
  have hG : ∀ E, aux_sym_378 G E = ((b : ℤ) : ℂ) • aux_sym_378 A (aux_sym_274 κ' E) := by
    intro E
    funext a
    simp only [aux_sym_378, G, aux_eq_lem_14665, Pi.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul, hk',
      Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
  have h := norm_card_le_of_complex_lem_29 G (s * T) (one_le_mul_of_one_le_of_one_le hs1 hT) (by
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
    exact (smul_eq_zero.1 hE).resolve_left aux_sym_989)) E
  rw [hG, norm_smul, mul_pow] at h
  refine h.trans_eq (by ring)

theorem linear_map_complex_eq_lem_7 {r : ℕ} (e : Fin (r + 1) → ℂ) (he : e ≠ 0) :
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

theorem complex_eq_of_linear_map_lem_6 {E F : Type} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
    (B : E →ₗ[ℂ] F) (ρ : F →ₗ[ℂ] E) (b : ℝ) (hb : 0 < b) (x : E) :
    ((b : ℂ) • ρ) (((b : ℂ)⁻¹ • B) x) = ρ (B x) := by
  have : (b : ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  rw [LinearMap.smul_apply, LinearMap.smul_apply, map_smul, smul_smul, mul_inv_cancel₀ this, one_smul]

theorem aux_le_lem_2402 {r : ℕ} (w : Fin r → ℂ) (b : ℝ) (hb : 0 < b) (h : ‖w‖ ≤ b) :
    ‖(b : ℂ)⁻¹ • w‖ ≤ 1 := by
  rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hb,
    inv_mul_le_iff₀ hb, mul_one]
  exact h

theorem aux_le_lem_131 {α : Type} (S : Finset α) (f : α → ℝ) (hf : ∀ x, 0 ≤ f x) :
    0 < 1 + ∑ x ∈ S, f x ∧ ∀ x ∈ S, f x ≤ 1 + ∑ x ∈ S, f x := by
  have h0 : 0 ≤ ∑ x ∈ S, f x := Finset.sum_nonneg fun x _ => hf x
  exact ⟨by linarith, fun x hx => by
    linarith [Finset.single_le_sum (f := f) (fun x _ => hf x) hx]⟩

theorem of_mvpoly_complex_lem_63 {K : ℕ} {ι L : Type} (T : ℕ → ℝ) (S : AuxNs274 K 0)
    (aux_sym_8586 : ℕ → L → MvPolynomial (ι ⊕ Fin K) ℂ) : auxDef_104 T S aux_sym_8586 False := by
  intro s' ℓ μ μ' κ κ' _ _
  have hb := fun m => aux_le_lem_131 (S m) (fun x => ‖aux_sym_274 μ' x.1‖) fun _ => norm_nonneg _
  refine ⟨ℓ, fun m => ((1 + ∑ x ∈ S m, ‖aux_sym_274 μ' x.1‖ : ℝ) : ℂ)⁻¹ • LinearMap.id,
    fun m => ((1 + ∑ x ∈ S m, ‖aux_sym_274 μ' x.1‖ : ℝ) : ℂ) • LinearMap.id, le_rfl,
    Eventually.of_forall fun m => ⟨0, fun x hx => ?_⟩,
    Eventually.of_forall fun m d ζ E h => ?_, fun h => h.elim⟩
  · rw [sub_zero]
    exact aux_le_lem_2402 _ _ (hb m).1 ((hb m).2 x hx)
  · rw [complex_eq_of_linear_map_lem_6 _ _ _ (hb m).1]
    simpa using h

theorem of_mvpoly_complex_lem_19 {K : ℕ} {ι L aux_sym_6518 : Type} [Fintype aux_sym_6518] (T : ℕ → ℝ) (hT : aux_sym_2662.GL.aux_sym_4230 T) (S : AuxNs274 K 0)
    (aux_sym_8586 : ℕ → L → MvPolynomial (ι ⊕ Fin K) ℂ) (A : ℕ → aux_sym_6518 → Fin K → ℤ)
    (hA : ∀ᶠ m in aux_sym_10496, (∀ k j, |(A m k j : ℝ)| ≤ T m) ∧
      (∀ d s ζ, aux_sym_378 (A m) s = 0 → AuxNs297 (aux_sym_8586 m) d ζ → AuxNs297 (aux_sym_8586 m) d (ζ + s)) ∧
      ∀ x ∈ S m, ‖aux_sym_378 (A m) x.1‖ ≤ T m) : auxDef_104 T S aux_sym_8586 True := by
  classical
  intro s' ℓ μ μ' κ κ' h_step_31253 ⟨C, hC⟩
  rcases (hyperfilter ℕ).em (fun m => ∀ E, aux_sym_378 (A m) (aux_sym_274 κ' E) = 0 → E = 0) with h | h
  · obtain ⟨c, n, hc, hb⟩ := aux_lem_9603 aux_sym_6518 κ'
    have h_step_18917 : ∀ m, 0 < T m ^ (n + 3) := fun m => pow_pos (by linarith [hT.2 m]) _
    set N := ‖LinearMap.toContinuousLinearMap (aux_sym_274 κ)‖ with hN
    have aux_sym_6804 : 0 ≤ N := norm_nonneg _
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
        rw [← map_sub _ (aux_sym_274 μ' x.1) (aux_sym_274 μ' x'.1)]
        refine aux_le_lem_2402 _ _ (h_step_18917 m) ?_
        have aux_sym_9572 := hT.2 m
        have aux_sym_4786 : 0 ≤ T m := by linarith
        have aux_sym_3389 := hb (A m) (T m) aux_sym_9572 h2.1 h1 (aux_sym_274 μ' x.1 - aux_sym_274 μ' x'.1)
        have e : aux_sym_378 (A m) (aux_sym_274 κ' (aux_sym_274 μ' x.1 - aux_sym_274 μ' x'.1)) = aux_sym_378 (A m) x.1 - aux_sym_378 (A m) x'.1 -
            aux_sym_3979 (A m) *ᵥ aux_sym_274 κ (aux_sym_274 μ x.1 - c0 - (aux_sym_274 μ x'.1 - c0)) := by
          simp only [aux_sym_441, ← Matrix.mulVec_sub]
          congr 1
          have e1 := h_step_31253 x.1
          have e2 := h_step_31253 x'.1
          simp only [map_sub]
          rw [← eq_sub_iff_add_eq'] at e1 e2
          rw [e1, e2]
          abel
        have aux_sym_8407 : ‖aux_sym_274 μ x.1 - c0 - (aux_sym_274 μ x'.1 - c0)‖ ≤ 2 * |C| * T m := by
          have := (norm_sub_le _ _).trans (add_le_add (h3 x hx) (h3 x' hx'))
          nlinarith [mul_le_mul_of_nonneg_right (le_abs_self C) aux_sym_4786]
        have aux_sym_6691 : ‖aux_sym_274 κ (aux_sym_274 μ x.1 - c0 - (aux_sym_274 μ x'.1 - c0))‖ ≤ N * (2 * |C| * T m) :=
          ((LinearMap.toContinuousLinearMap (aux_sym_274 κ)).le_opNorm _).trans
            (mul_le_mul_of_nonneg_left aux_sym_8407 aux_sym_6804)
        have aux_sym_5404 := (norm_card_le_of_matrix_lem_3 (aux_sym_3979 (A m)) (T m) aux_sym_4786 (fun k j => by
          simpa [aux_sym_3979, Complex.norm_intCast] using h2.1 k j) _).trans
          (mul_le_mul_of_nonneg_left aux_sym_6691 (by positivity))
        rw [Fintype.card_fin] at aux_sym_5404
        have aux_sym_9087 : ‖aux_sym_378 (A m) (aux_sym_274 κ' (aux_sym_274 μ' x.1 - aux_sym_274 μ' x'.1))‖ ≤
            (2 + K * (N * (2 * |C|))) * T m ^ 2 := by
          rw [e]
          have := (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
            (add_le_add (h2.2.2 x hx) (h2.2.2 x' hx'))) aux_sym_5404)
          nlinarith
        calc ‖aux_sym_274 μ' x.1 - aux_sym_274 μ' x'.1‖ ≤ c * T m ^ n * ((2 + K * (N * (2 * |C|))) * T m ^ 2) :=
              aux_sym_3389.trans (mul_le_mul_of_nonneg_left aux_sym_9087 (by positivity))
          _ = c * (2 + K * (N * (2 * |C|))) * T m ^ (n + 2) := by ring
          _ ≤ T m * T m ^ (n + 2) := mul_le_mul_of_nonneg_right h4 (by positivity)
          _ = T m ^ (n + 3) := by ring⟩
    · rw [complex_eq_of_linear_map_lem_6 _ _ _ (h_step_18917 m)]
      simpa using h
    · rw [Real.rpow_natCast]
      show ‖E‖ ≤ _ * ‖((T m ^ (n + 3) : ℝ) : ℂ)⁻¹ • E‖
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (h_step_18917 m),
        mul_inv_cancel_left₀ (h_step_18917 m).ne']
  · obtain _ | r := ℓ
    · obtain ⟨m, hm⟩ := h.exists
      exact absurd (fun E _ => Subsingleton.elim _ _) hm
    have key : ∀ m, ∃ (B : (Fin (r + 1) → ℂ) →ₗ[ℂ] (Fin r → ℂ))
        (ρ : (Fin r → ℂ) →ₗ[ℂ] (Fin (r + 1) → ℂ)), (¬ ∀ E, aux_sym_378 (A m) (aux_sym_274 κ' E) = 0 → E = 0) →
        ∀ E, aux_sym_378 (A m) (aux_sym_274 κ' (E - ρ (B E))) = 0 := by
      intro m
      by_cases hm : ∀ E, aux_sym_378 (A m) (aux_sym_274 κ' E) = 0 → E = 0
      · exact ⟨0, 0, fun h => absurd hm h⟩
      obtain ⟨e, he⟩ := not_forall.1 hm
      obtain ⟨he1, aux_sym_5187⟩ := Classical.not_imp.1 he
      obtain ⟨B, ρ, hB⟩ := linear_map_complex_eq_lem_7 e aux_sym_5187
      refine ⟨B, ρ, fun _ E => ?_⟩
      obtain ⟨t, ht⟩ := hB E
      rw [← ht, map_smul, aux_sym_441, Matrix.mulVec_smul, ← aux_sym_441, he1, smul_zero]
    choose B ρ hB using key
    have hb := fun m => aux_le_lem_131 (S m) (fun x => ‖B m (aux_sym_274 μ' x.1)‖) fun _ => norm_nonneg _
    refine ⟨r, fun m => ((1 + ∑ x ∈ S m, ‖B m (aux_sym_274 μ' x.1)‖ : ℝ) : ℂ)⁻¹ • B m,
      fun m => ((1 + ∑ x ∈ S m, ‖B m (aux_sym_274 μ' x.1)‖ : ℝ) : ℂ) • ρ m, Nat.le_succ r,
      Eventually.of_forall fun m => ⟨0, fun x hx => ?_⟩, ?_, fun _ h => absurd h (by omega)⟩
    · rw [sub_zero]
      exact aux_le_lem_2402 _ _ (hb m).1 ((hb m).2 x hx)
    · filter_upwards [h, hA] with m h1 h2 d ζ E h3
      rw [complex_eq_of_linear_map_lem_6 _ _ _ (hb m).1]
      exact h2.2.1 _ _ _ (hB m h1 E) h3

theorem aux_lem_12096 : aux_sym_2662.AuxNs667.auxDef_5558 :=
  aux_decl_906 aux_sym_2662.GL.MatrixDetNs52.aux_lem_26309 SchemeMvpolyNs2.aux_lem_6646 SchemeMvpolyNs2.aux_lem_32015 SchemeMvpolyNs2.aux_lem_8663
    SchemeMvpolyNs.aux_lem_9296 SchemeMvpolyNs.aux_lem_18572 SchemeMvpolyNs.aux_lem_15660 SchemeMvpolyNs2.aux_lem_3267
    SchemeMvpolyNs2.aux_lem_24972 SchemeMvpolyNs.aux_lem_9964 SchemeMvpolyNs.aux_lem_29848

section
variable {K : ℕ} {ι L α β : Type} [Fintype ι] [DecidableEq ι] [Fintype α]
  (F : α → (Fin K → ℂ) → ℂ) (aux_sym_4990 : ℕ → Finset (Fin K → ℂ)) (v : ℕ → (Fin K → ℂ) → ι → ℤ)
  (a : ℕ → β → α → ℂ) (R : ℕ → L → MvPolynomial (ι ⊕ Fin K) ℂ)

abbrev aux_sym_1090 : AuxNs400 where
  K := K
  ι := ι
  L := L
  aux_sym_3505 m d ζ := AuxNs2290 F (a m) ζ ∧ AuxNs297 (R m) d ζ
  AuxStruct77 m d ζ := ζ ∈ aux_sym_4990 m ∧ (∃ p' ∈ aux_sym_4990 m, d = v m p') ∧ AuxNs297 (R m) (aux_sym_6010 d) ζ
  R l m ζ := MvPolynomial.bind₁ (Sum.elim MvPolynomial.X fun j => MvPolynomial.C (ζ j)) (R m l)

def mvpolyComplexDef_8 (d : ℕ → ι → ℤ) (m : ℕ) (l : L) : MvPolynomial (Empty ⊕ Fin K) ℂ :=
  MvPolynomial.bind₁ (Sum.elim (fun e => MvPolynomial.C (aux_sym_6010 (d m) e))
    fun j => MvPolynomial.X (Sum.inr j)) (R m l)

abbrev aux_sym_67 (d : ℕ → ι → ℤ) : AuxNs400 where
  K := K
  ι := Empty
  L := Empty
  aux_sym_3505 m d' ζ := AuxNs2290 F (a m) ζ ∧ AuxNs297 (mvpolyComplexDef_8 R d m) d' ζ
  AuxStruct77 m _ ζ := (aux_sym_1090 F aux_sym_4990 v a R).AuxStruct77 m (d m) ζ
  R l _ _ := l.elim

omit [Fintype ι] [DecidableEq ι] in
theorem iff_of_complex_lem_42 (d : ℕ → ι → ℤ) (m : ℕ) (d' : Empty → ℂ) (ζ : Fin K → ℂ) :
    AuxNs297 (mvpolyComplexDef_8 R d m) d' ζ ↔ AuxNs297 (R m) (aux_sym_6010 (d m)) ζ := by
  refine forall_congr' fun l => ?_
  rw [mvpolyComplexDef_8, SchemeMvpolyNs2.mvpoly_eval_of_complex_lem_10]
  have : (fun i => MvPolynomial.eval (Sum.elim d' ζ) (Sum.elim (fun e => MvPolynomial.C (aux_sym_6010 (d m) e))
      (fun j => MvPolynomial.X (Sum.inr j)) i)) = Sum.elim (aux_sym_6010 (d m)) ζ := by
    funext i
    rcases i with e | j <;> simp
  rw [this]

theorem aux_lem_32056 (m : ℕ) (d : ι → ℂ) (ζ : Fin K → ℂ) :
    (∀ l, MvPolynomial.eval d ((aux_sym_1090 F aux_sym_4990 v a R).R l m ζ) = 0) ↔ AuxNs297 (R m) d ζ := by
  refine forall_congr' fun l => ?_
  show MvPolynomial.eval d (MvPolynomial.bind₁ _ (R m l)) = 0 ↔ _
  rw [SchemeMvpolyNs2.mvpoly_eval_of_complex_lem_10]
  have : (fun i => MvPolynomial.eval d (Sum.elim MvPolynomial.X (fun j => MvPolynomial.C (ζ j)) i)) =
      Sum.elim d ζ := by
    funext i
    rcases i with e | j <;> simp
  rw [this]

theorem aux_sym_216 [Fintype L] [Fintype β] (κ : Type) [Fintype κ] (𝔉 : Set (Fin K → ℂ)) (c : ℝ) (δ : ℕ)
    (h_step_47793 : ∀ ζ ∈ 𝔉, ∀ j, 0 ≤ (ζ j).im ∧ |(ζ j).re| ≤ c)
    (hF : ∀ q ∈ closure (aux_sym_8398 '' 𝔉), ∀ i, AnalyticAt ℂ (F i) q) (T : ℕ → ℝ) (hT : aux_sym_2662.GL.aux_sym_4230 T)
    (aux_sym_8921 : ∀ m l, (R m l).totalDegree ≤ δ)
    (aux_sym_2202 : ∀ m, ∀ p ∈ aux_sym_4990 m, p ∈ 𝔉 ∧ AuxNs2290 F (a m) p ∧ ∀ e, |(v m p e : ℝ)| ≤ T m)
    (hA : ∀ m, ∀ p' ∈ aux_sym_4990 m, ∃ A : κ → Fin K → ℤ, (∀ k j, |(A k j : ℝ)| ≤ T m) ∧
      (∀ s ζ, aux_sym_378 A s = 0 → AuxNs297 (R m) (aux_sym_6010 (v m p')) ζ → AuxNs297 (R m) (aux_sym_6010 (v m p')) (ζ + s)) ∧
      ∀ p ∈ aux_sym_4990 m, AuxNs297 (R m) (aux_sym_6010 (v m p')) p → ‖aux_sym_378 A p‖ ≤ T m)
    (S : AuxNs274 K 0) (g : AuxNs2351 (aux_sym_1090 F aux_sym_4990 v a R)) (hR : D.AuxNs1625 (aux_sym_1090 F aux_sym_4990 v a R) S g) (hB : aux_sym_6058 T S) :
    False := by
  classical
  refine D.aux_decl_209 (aux_sym_1090 F aux_sym_4990 v a R) T ⟨fun m d ζ h => (aux_lem_32056 F aux_sym_4990 v a R m d ζ).2 h.2,
    fun m d d' ζ ζ' h h' hr => ⟨h.1, h'.2.1, (aux_lem_32056 F aux_sym_4990 v a R m _ ζ).1 hr⟩⟩ ?_ ?_ S g hT hR hB
  · intro S g _ hR hB hM Pm δ' hd hP
    obtain ⟨S', aux_sym_2504, h1, h2, h3, -⟩ := aux_le_lem_8305 (aux_sym_1090 F aux_sym_4990 v a R) T S g hT hB hM F a 𝔉 c R δ h_step_47793 hF
      aux_sym_8921 (fun _ _ _ => Iff.rfl) (aux_lem_8854 hR fun m x h => by
        obtain ⟨⟨h1, ⟨p', hp', h2⟩, h3⟩, -⟩ := h
        refine ⟨(aux_sym_2202 m _ h1).1, ⟨(aux_sym_2202 m _ h1).2.1, h3⟩, ?_⟩
        rw [h2]
        exact (aux_sym_2202 m _ hp').2.2) False (of_mvpoly_complex_lem_63 T S R) Pm δ' hd hP
    exact ⟨S', aux_sym_2504, h1, h2, h3⟩
  · intro S g hR hB hC
    obtain ⟨d, hd⟩ : ∃ d : ℕ → ι → ℤ, ∀ᶠ m in aux_sym_10496, ∀ x ∈ S m, g m x = d m := Filter.Eventually.choice hC
    have key : ∀ m, ∃ A : κ → Fin K → ℤ, (∃ p' ∈ aux_sym_4990 m, d m = v m p') →
        (∀ k j, |(A k j : ℝ)| ≤ T m) ∧
        (∀ s ζ, aux_sym_378 A s = 0 → AuxNs297 (R m) (aux_sym_6010 (d m)) ζ → AuxNs297 (R m) (aux_sym_6010 (d m)) (ζ + s)) ∧
        ∀ p ∈ aux_sym_4990 m, AuxNs297 (R m) (aux_sym_6010 (d m)) p → ‖aux_sym_378 A p‖ ≤ T m := by
      intro m
      by_cases h : ∃ p' ∈ aux_sym_4990 m, d m = v m p'
      · obtain ⟨p', hp', e⟩ := h
        obtain ⟨A, hA'⟩ := hA m p' hp'
        exact ⟨A, fun _ => e ▸ hA'⟩
      · exact ⟨0, fun h' => absurd h' h⟩
    choose A hA' using key
    refine aux_lem_12096 (aux_sym_67 F aux_sym_4990 v a R d) T ⟨fun l => l.elim, fun _ _ _ _ l => l.elim,
      fun _ _ _ _ _ h _ _ => h⟩ aux_sym_2662.aux_sym_214.aux_lem_18022 aux_sym_2662.B.AuxNs95.aux_lem_14430
      aux_sym_2662.F.LinearMapComplexNs6.aux_lem_7374 aux_sym_2662.F.LinearMapComplexNs6.aux_lem_29290 ?_ S (fun _ _ e => e.elim) hT ?_ hB
    · intro S g _ hR hB hM Pm δ' hd hP
      obtain ⟨S', aux_sym_2504, h1, h2, h3, h4⟩ := aux_le_lem_8305 (aux_sym_67 F aux_sym_4990 v a R d) T S g hT hB hM F a 𝔉 c
        (mvpolyComplexDef_8 R d) δ h_step_47793 hF (fun m l => (SchemeMvpolyNs2.mvpoly_le_of_complex_lem _ (by
          rintro (e | j)
          · simp
          · simp) _).trans (aux_sym_8921 m l)) (fun _ _ _ => Iff.rfl) (aux_lem_8854 hR fun m x h =>
          ⟨(aux_sym_2202 m _ h.1.1).1, ⟨(aux_sym_2202 m _ h.1.1).2.1, (iff_of_complex_lem_42 R d m _ _).2 h.1.2.2⟩,
            fun e => e.elim⟩) True (of_mvpoly_complex_lem_19 T hT S _ A (by
          filter_upwards [hR, SchemeMvpolyNs.eventually_nonempty_lem_2 hT hB] with m h1 ⟨x, hx⟩
          obtain ⟨a1, a2, a3⟩ := hA' m (h1 x hx).1.2.1
          refine ⟨a1, fun d' s ζ hs h => (iff_of_complex_lem_42 R d m _ _).2 (a2 s ζ hs ((iff_of_complex_lem_42 R d m _ _).1 h)),
            fun y hy => a3 _ (h1 y hy).1.1 (h1 y hy).1.2.2⟩)) Pm δ' hd hP
      exact ⟨S', aux_sym_2504, h1, h2, h3.inj, h3.base, h3.fld_811, h3.fld_662, h3.mvpoly_eval_fld_2, h3.fld_887,
        h3.fld_2360, h3.fld_936, h3.fld_787, h3.linear_map_complex_fld, h3.aux_sym_7816, h3.aux_sym_9886, h3.sum_fld_8, h3.fld_2504,
        h3.eventually_fld_2, h4 trivial, h3.encode, h3.aux_sym_2534⟩
    · filter_upwards [hR, hd] with m h1 h2 x hx
      have h3 : (aux_sym_1090 F aux_sym_4990 v a R).AuxStruct77 m (d m) x.1 := h2 x hx ▸ (h1 x hx).1
      refine ⟨h3, fun ⟨d', ζ, _, aux_sym_6691, aux_sym_5404, aux_sym_9087, aux_sym_7089, _⟩ => (h1 x hx).2 ⟨d m, h3, fun _ => aux_sym_6010 (d m), ζ,
        analyticAt_const, aux_sym_6691, aux_sym_5404, rfl, aux_sym_9087,
        aux_sym_7089.mono fun s hs => ⟨hs.1, (iff_of_complex_lem_42 R d m _ _).1 hs.2⟩, fun e e' => ?_⟩⟩
      refine ⟨MvPolynomial.X 0 - MvPolynomial.C (aux_sym_6010 (d m) e), ?_, Eventually.of_forall fun s => by simp⟩
      intro h0
      have h1 := congrArg (MvPolynomial.eval (fun _ => aux_sym_6010 (d m) e + 1)) h0
      simp at h1

end

end

end aux_sym_9078.AuxNs20.AuxNs165

namespace aux_sym_9078.AuxNs20

open Filter Topology aux_sym_2662.F aux_sym_2662.AuxNs667

theorem aux_lem_24814 : mvpolyComplexAnalyticDef_3 := by
  intro K δ ι L κ α β _ _ _ _ _ F 𝔉 c h_step_47793 hF ε hε
  classical
  by_contra aux_sym_8036
  have key := fun m : ℕ => not_exists.1 aux_sym_8036 (m : ℝ)
  simp only [not_forall, exists_prop] at key
  choose T aux_sym_4990 v a R aux_sym_9572 aux_sym_8921 aux_sym_2202 hA hc hno using key
  let T' : ℕ → ℝ := fun m => max (T m) m
  have hle : ∀ m, T m ≤ T' m := fun m => le_max_left _ _
  let S : AuxNs274 K 0 := fun m => (aux_sym_4990 m).image (fun z => (z, (0 : Fin 0 → ℂ)))
  refine AuxNs165.aux_sym_216 F aux_sym_4990 v a R κ 𝔉 c δ h_step_47793 hF T' ?_ aux_sym_8921
    (fun m p hp => ⟨(aux_sym_2202 m p hp).1, (aux_sym_2202 m p hp).2.1, fun e => ((aux_sym_2202 m p hp).2.2.2 e).trans (hle m)⟩)
    (fun m p' hp' => ?_) S (fun m x => v m x.1) ?_ ?_
  · refine ⟨?_, fun m => le_trans (aux_sym_9572 m) (hle m)⟩
    have h1 : Tendsto (fun m : ℕ => (m : ℝ)) aux_sym_10496 atTop :=
      tendsto_natCast_atTop_atTop.mono_left
        (hyperfilter_le_cofinite.trans_eq Nat.cofinite_eq_atTop)
    exact tendsto_atTop_mono (fun m => le_max_right _ _) h1
  · obtain ⟨A, h1, h2, h3⟩ := hA m p' hp'
    exact ⟨A, fun k j => (h1 k j).trans (hle m), h2, fun p hp h => (h3 p hp h).trans (hle m)⟩
  · refine Filter.Eventually.of_forall fun m x hx => ?_
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hx
    refine ⟨⟨hz, ⟨z, hz, rfl⟩, (aux_sym_2202 m z hz).2.2.1⟩, ?_⟩
    rintro ⟨d₀, ⟨-, ⟨p', hp', rfl⟩, -⟩, hG⟩
    exact hno m ⟨z, hz, p', hp', hG⟩
  · refine ⟨min ε 1, lt_min hε one_pos, ?_⟩
    filter_upwards [MvpolyFinrankNs4.eventually_le_lem_60] with m hm
    have hcard : (S m).card = (aux_sym_4990 m).card :=
      Finset.card_image_of_injective _ (fun z w hzw => congrArg Prod.fst hzw)
    rw [hcard]
    have hc' := hc m
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have h_step_39840 : 1 ≤ T m ^ ε := Real.one_le_rpow (aux_sym_9572 m) hε.le
    rcases le_total (T m) (m : ℝ) with h | h
    · have e : T' m = m := max_eq_right h
      rw [e]
      calc (m : ℝ) ^ min ε 1 ≤ (m : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hm1 (min_le_right _ _)
        _ = m := Real.rpow_one _
        _ ≤ m * T m ^ ε := le_mul_of_one_le_right (by linarith) h_step_39840
        _ ≤ _ := hc'.le
    · have e : T' m = T m := max_eq_left h
      rw [e]
      calc T m ^ min ε 1 ≤ T m ^ ε :=
            Real.rpow_le_rpow_of_exponent_le (aux_sym_9572 m) (min_le_left _ _)
        _ ≤ m * T m ^ ε := le_mul_of_one_le_left (by linarith) hm1
        _ ≤ _ := hc'.le

end aux_sym_9078.AuxNs20
