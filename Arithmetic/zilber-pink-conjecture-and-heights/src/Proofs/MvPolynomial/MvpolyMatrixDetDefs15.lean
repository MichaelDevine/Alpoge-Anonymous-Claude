import Proofs.Matrix.MatrixDetSubgroup7

set_option autoImplicit false

noncomputable section
namespace AuxNs383.AuxNs1785
open Matrix Complex
open aux_sym_9078 hiding AuxNs2025 aux_sym_4531
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g w M k : ℕ} {𝔥 : Lie g} {G : Type} [Group G] {a : G → aux_sym_3628 g → aux_sym_3628 g} {j : G → aux_sym_3628 g → ℂ} {G₀ : Subgroup G}
  {𝒯 : Finset (Finset (aux_sym_6119 g M))} {f : aux_sym_3628 g → ℂ}

structure aux_sym_10496 : Prop where
  l1 : AuxNs382
  aux_sym_1247 : AuxNs459
  aux_sym_9088 : AuxNs5361
  aux_sym_9858 : aux_sym_448
  aux_sym_6329 : aux_sym_6087
  a2 : aux_sym_10
  st : mvpolySubgroupComplexDef_13
  aux_sym_7538 : auxDef_3095
  ac : auxDef_8036

theorem aux_sym_10662 (aux_sym_1247 : AuxNs459) (γ δ : aux_sym_5458 g) {τ : aux_sym_3628 g} (h : τ ∈ aux_sym_5808 g) : aux_sym_47 (γ * δ).1 τ = aux_sym_47 γ.1 (aux_sym_47 δ.1 τ) := by
  obtain ⟨a1, a2, -, aux_sym_6438⟩ := aux_sym_1247 g
  rw [a1, a1, a1, ← ((aux_sym_6438 _ (a2 δ).1).2 τ h).2.2 _ (a2 γ).1]
  congr 1
  exact Matrix.map_mul (f := Int.castRingHom ℚ)

theorem aux_sym_3653 (aux_sym_1247 : AuxNs459) (γ : aux_sym_5458 g) {τ : aux_sym_3628 g} (h : τ ∈ aux_sym_5808 g) : aux_sym_47 γ⁻¹.1 (aux_sym_47 γ.1 τ) = τ := by
  rw [← aux_sym_10662 aux_sym_1247 _ _ h, inv_mul_cancel, (aux_sym_1247 g).1]
  refine Eq.trans ?_ ((aux_sym_1247 g).2.2.1 τ).1
  congr 1
  exact Matrix.map_one _ Int.cast_zero Int.cast_one

theorem det_norm_eq_lem_4 (ac : auxDef_8036) (γ : aux_sym_5458 g) {τ : aux_sym_3628 g} (h : τ ∈ aux_sym_5808 g) : aux_sym_47 γ.1 τ ∈ aux_sym_5808 g ∧
    aux_sym_822 (aux_sym_47 γ.1 τ) = aux_sym_833 γ * aux_sym_822 τ * (aux_sym_833 γ)⁻¹ ∧ ‖(den γ.1 τ).det‖ ^ 2 * ((aux_sym_47 γ.1 τ).map im).det = (τ.map im).det := by
  obtain ⟨a1, a2, -, aux_sym_6438⟩ := ac g
  obtain ⟨aux_sym_8407, aux_sym_6691, aux_sym_5404, -⟩ := (aux_sym_6438 _ (a2 γ)).2.2 τ h
  rw [(a1 γ τ).1] at aux_sym_8407 aux_sym_6691 aux_sym_5404
  rw [(a1 γ τ).2] at aux_sym_5404
  exact ⟨aux_sym_8407, aux_sym_6691, aux_sym_5404⟩

theorem aux_lem_10748 {n : Type} [Fintype n] (P Q : Matrix n n ℝ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ (Y : Matrix n n ℝ) (x : ℝ),
    (∀ p q, |Y p q| ≤ x) → ((P * Y * Q)ᵀ * (P * Y * Q)).trace ≤ K * x ^ 2 := by
  refine ⟨∑ q, ∑ p, (∑ t, ∑ s, |P p s| * |Q t q|) ^ 2, by positivity, fun Y x h => ?_⟩
  simp only [trace, diag_apply, Matrix.mul_apply (M := (P * Y * Q)ᵀ), transpose_apply, Finset.sum_mul]
  refine Finset.sum_le_sum fun q _ => Finset.sum_le_sum fun p _ => ?_
  rw [← sq, ← mul_pow, ← sq_abs]
  refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
  simp only [Matrix.mul_apply, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t _ =>
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ => ?_))
  rw [abs_mul, abs_mul, mul_right_comm]
  exact mul_le_mul_of_nonneg_left (h s t) (by positivity)

theorem exp_le_lem_255 {δ : ℝ} (h : 0 < δ) (n : ℕ) : ∃ K : ℝ, ∀ t : ℝ, 0 ≤ t → Real.exp (-(δ * t)) * (1 + t) ^ n ≤ K := by
  refine ⟨n.factorial * Real.exp δ / δ ^ n, fun t ht => ?_⟩
  have := Real.pow_div_factorial_le_exp (δ * (1 + t)) (by positivity) n
  rw [div_le_iff₀ (by positivity), mul_pow, mul_add, mul_one, Real.exp_add] at this
  rw [le_div_iff₀ (by positivity), Real.exp_neg, mul_assoc, inv_mul_le_iff₀ (Real.exp_pos _)]
  linarith

theorem aux_le_lem_3249 (aux_sym_9858 : aux_sym_448) {c : ℝ} (hc : 0 < c) : ∃ B : ℝ, 0 < B ∧ ∀ ρ : aux_sym_3628 g, AuxNs143 c ρ → 0 ≤ sumDef_219 ρ ∧
    (∀ p q, |aux_sym_822 ρ p q| ≤ B * (1 + sumDef_219 ρ)) ∧ 1 ≤ B * (ρ.map im).det ∧ (ρ.map im).det ≤ B * (1 + sumDef_219 ρ) ^ g := by
  obtain ⟨c', h', h⟩ := aux_sym_9858 g c hc
  have aux_sym_7635 := inv_pos.2 hc
  have aux_sym_4725 := inv_pos.2 h'
  have p1 : (0 : ℝ) ≤ g.factorial * c'⁻¹ ^ g := by positivity
  have p2 : (0 : ℝ) ≤ g.factorial * c⁻¹ ^ g := by positivity
  refine ⟨c⁻¹ + c'⁻¹ + g.factorial * c'⁻¹ ^ g + g.factorial * c⁻¹ ^ g, by linarith, fun ρ r => ?_⟩
  have aux_sym_3129 : ∀ i, 0 ≤ (ρ i i).im := fun i => hc.le.trans (r.2.1 i)
  have t0 : 0 ≤ sumDef_219 ρ := Finset.sum_nonneg fun i _ => aux_sym_3129 i
  have aux_sym_8407 : ∀ p q, |(ρ p q).im| ≤ c⁻¹ * (1 + sumDef_219 ρ) := fun p q => by
    rw [le_inv_mul_iff₀ hc]
    linarith [r.2.2.1 p q, show (ρ p p).im ≤ sumDef_219 ρ from
      Finset.single_le_sum (f := fun i => (ρ i i).im) (fun i _ => aux_sym_3129 i) (Finset.mem_univ p)]
  have aux_sym_6691 : ∀ p q, |(aux_sym_822 ρ + aux_sym_209 (ρ.map im)) p q| ≤ c'⁻¹ := fun p q => by
    rw [← mul_one c'⁻¹, le_inv_mul_iff₀ h']
    exact (h ρ r).2 p q
  have d0 : 0 < (ρ.map im).det := r.1.2.det_pos
  refine ⟨t0, fun p q => ?_, ?_, ?_⟩
  · have aux_sym_5404 : |aux_sym_209 (ρ.map im) p q| ≤ c⁻¹ * (1 + sumDef_219 ρ) := by
      have : 0 ≤ c⁻¹ * (1 + sumDef_219 ρ) := by positivity
      rcases p with p | p <;> rcases q with q | q <;> simp [aux_sym_209, aux_sym_8407, this]
    have aux_sym_9087 := abs_sub ((aux_sym_822 ρ + aux_sym_209 (ρ.map im)) p q) (aux_sym_209 (ρ.map im) p q)
    rw [Matrix.add_apply, add_sub_cancel_right, ← Matrix.add_apply] at aux_sym_9087
    nlinarith [aux_sym_6691 p q]
  · have := Matrix.det_le (A := (ρ.map im)⁻¹) (abv := AbsoluteValue.abs) (x := c'⁻¹) fun p q => by
      simpa [aux_sym_822, aux_sym_209] using aux_sym_6691 (.inr p) (.inl q)
    rw [det_nonsing_inv, Ring.inverse_eq_inv', AbsoluteValue.abs_apply, abs_of_pos (inv_pos.2 d0), Fintype.card_fin,
      nsmul_eq_mul, inv_le_iff_one_le_mul₀ d0] at this
    exact this.trans (mul_le_mul_of_nonneg_right (by linarith) d0.le)
  · have := Matrix.det_le (A := ρ.map im) (abv := AbsoluteValue.abs) aux_sym_8407
    rw [AbsoluteValue.abs_apply, abs_of_pos d0, Fintype.card_fin, nsmul_eq_mul, mul_pow, ← mul_assoc] at this
    exact this.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

theorem aux_sym_5457 (d : aux_sym_2482 𝔥 a j w) (γ : G) {τ : aux_sym_3628 g} (t : τ ∈ aux_sym_108 𝔥) (x : ℂ) :
    ‖j γ τ ^ k * x‖ ^ 2 * ((a γ τ).map im).det ^ (w * k) = ‖x‖ ^ 2 * (τ.map im).det ^ (w * k) := by
  rw [pow_mul, pow_mul, ← d.aux_sym_3790 γ τ t, norm_mul, norm_pow]
  ring

theorem det_norm_le_lem_4 (H : aux_sym_10496) (S : AuxStruct23 𝔥 a j w G₀ M 𝒯) (hf : AuxNs2025 𝔥 a j w G₀ k f) {c : ℝ} (hc : 0 < c) :
    ∃ (C : ℝ) (n : ℕ), 0 ≤ C ∧ ∀ τ ∈ aux_sym_108 𝔥, ∀ γ : aux_sym_5458 g, AuxNs143 c (aux_sym_47 γ.1 τ) →
      ‖f τ‖ ^ 2 * (τ.map im).det ^ (w * k) ≤ C * (1 + sumDef_219 (aux_sym_47 γ.1 τ)) ^ n := by
  obtain ⟨τ₀, t₀, Y, aux_sym_2778, y2⟩ := S.aux_sym_10990.ne
  obtain ⟨n1, aux_sym_6544, -⟩ := (H.aux_sym_9088 g τ₀).2.1 𝔥 ⟨t₀, S.aux_sym_10990.sp, (((H.l1 g).1 τ₀ t₀).2.2.2.2 Y).1 y2 ▸ aux_sym_2778⟩
  have fin := H.aux_sym_7538 g c 𝔥 τ₀ hc n1
  rw [← aux_sym_6544] at fin
  haveI := (H.a2 g M 𝒯 S.aux_sym_5190).2.2.1
  obtain ⟨C, n, hC⟩ := hf.aux_sym_6938
  obtain ⟨B, aux_sym_9577, hB⟩ := aux_le_lem_3249 (g := g) H.aux_sym_9858 hc
  choose K K0 hK using fun γ : aux_sym_5458 g => aux_lem_10748 (aux_sym_833 γ⁻¹) (aux_sym_833 γ⁻¹)⁻¹
  let φ : aux_sym_5458 g → Set (aux_sym_3628 g) × (aux_sym_5458 g ⧸ aux_sym_472 g M) := fun γ => (aux_sym_47 γ.1 '' aux_sym_108 𝔥, γ)
  obtain ⟨L, hL⟩ := ((fin.prod Set.finite_univ).image fun x => K (Function.invFun φ x)).bddAbove
  refine ⟨|C| * (1 + |L| * B ^ 2) ^ n, 2 * n, by positivity, fun τ t γ r => ?_⟩
  have kl := (hL ⟨φ γ, ⟨⟨⟨γ, rfl⟩, _, ⟨τ, t, rfl⟩, r⟩, trivial⟩, rfl⟩).trans (le_abs_self L)
  obtain ⟨e1, e2⟩ := Prod.ext_iff.1 (Function.invFun_eq (f := φ) ⟨γ, rfl⟩)
  dsimp only at kl
  generalize Function.invFun φ (φ γ) = β at kl e1 e2
  obtain ⟨σ, s, e⟩ : aux_sym_47 γ.1 τ ∈ aux_sym_47 β.1 '' aux_sym_108 𝔥 := e1.superset ⟨τ, t, rfl⟩
  have aux_sym_7858 : aux_sym_47 β⁻¹.1 (aux_sym_47 γ.1 τ) = σ := by rw [← e, aux_sym_3653 H.aux_sym_1247 β s.1]
  obtain ⟨γ', m, x⟩ := S.sep _ (QuotientGroup.eq.1 e2) τ t (by rwa [aux_sym_10662 H.aux_sym_1247 _ _ t.1, aux_sym_7858])
  have aux_sym_755 : a γ' τ = σ := by rw [(x τ t).1, aux_sym_10662 H.aux_sym_1247 _ _ t.1, aux_sym_7858]
  obtain ⟨t0, aux_sym_8407, -⟩ := hB _ r
  have aux_sym_6691 := hK β _ _ aux_sym_8407
  rw [← (det_norm_eq_lem_4 H.ac β⁻¹ r.1).2.1, aux_sym_7858] at aux_sym_6691
  have aux_sym_3389 : 0 ≤ ((aux_sym_822 σ)ᵀ * aux_sym_822 σ).trace := Finset.sum_nonneg fun p _ =>
    Finset.sum_nonneg (s := Finset.univ) fun q _ => mul_self_nonneg (aux_sym_822 σ q p)
  rw [← aux_sym_5457 S.aux_sym_10990 γ' t, ← hf.inv γ' m τ t, aux_sym_755, pow_mul _ 2, mul_assoc, ← mul_pow]
  refine (hC σ s _ ((((H.l1 g).1 σ s.1).2.2.2.2 _).2 rfl)).trans
    (mul_le_mul (le_abs_self C) (pow_le_pow_left₀ (by linarith) ?_ n) (by positivity) (abs_nonneg C))
  nlinarith [mul_le_mul_of_nonneg_right kl (sq_nonneg (B * (1 + sumDef_219 (aux_sym_47 γ.1 τ))))]

theorem aux_decl_373 (H : aux_sym_10496) (S : AuxStruct23 𝔥 a j w G₀ M 𝒯) (hf : AuxNs2025 𝔥 a j w G₀ k f) : ∃ (C δ : ℝ) (n : ℕ), 0 ≤ C ∧ 0 < δ ∧
    ∀ τ ∈ aux_sym_108 𝔥, ∃ t : ℝ, 0 ≤ t ∧ ‖f τ‖ ^ 2 ≤ C * (1 + t) ^ n * ‖aux_sym_9136 M τ‖ ^ (4 * (w * k)) ∧
      (∀ T ∈ 𝒯, ‖aux_sym_4076 M T τ‖ ≤ C * Real.exp (-(δ * t)) * ‖aux_sym_9136 M τ‖ ^ 4 ^ g) ∧
      ‖aux_sym_9136 M τ‖ ^ 4 * (τ.map im).det ≤ C * (1 + t) ^ g := by
  obtain ⟨M0, -, c₁, c, η, hc, cc, -, red, -, bs⟩ := id S.aux_sym_5190
  obtain ⟨C, n, C0, hC⟩ := det_norm_le_lem_4 H S hf hc
  obtain ⟨B, aux_sym_9577, hB⟩ := aux_le_lem_3249 (g := g) H.aux_sym_9858 hc
  obtain ⟨D, δ, δ0, hD⟩ := bs.decay
  have p1 : 0 ≤ C * (B / δ ^ 4) ^ (w * k) := by positivity
  have p2 : 0 ≤ |D| / δ ^ 4 ^ g := by positivity
  have aux_sym_838 : 0 ≤ |D| ^ 4 * B := by positivity
  refine ⟨C * (B / δ ^ 4) ^ (w * k) + |D| / δ ^ 4 ^ g + |D| ^ 4 * B, δ, n, by linarith, δ0, fun τ t => ?_⟩
  obtain ⟨γ, r⟩ := red τ t.1
  replace r := (H.aux_sym_6329 g).2.1 _ _ _ hc cc r
  obtain ⟨t0, -, aux_sym_8407, aux_sym_6691⟩ := hB _ r
  obtain ⟨⟨i, d1⟩, d2, d3⟩ := hD _ r
  have d0 : 0 < (τ.map im).det := t.1.2.det_pos
  have h_step_42966 : 0 < ((aux_sym_47 γ.1 τ).map im).det := r.1.2.det_pos
  have e : ‖aux_sym_9136 M τ‖ ^ 4 * (τ.map im).det = ‖aux_sym_9136 M (aux_sym_47 γ.1 τ)‖ ^ 4 * ((aux_sym_47 γ.1 τ).map im).det := by
    rw [← (det_norm_eq_lem_4 H.ac γ t.1).2.2, pow_mul ‖aux_sym_9136 M (aux_sym_47 γ.1 τ)‖ 2 2, (H.a2 g M 𝒯 S.aux_sym_5190).2.2.2.2.2.2.1 γ τ t.1]
    ring
  refine ⟨_, t0, ?_, fun T hT => ?_, ?_⟩
  · have l1 : 1 ≤ B / δ ^ 4 * (‖aux_sym_9136 M τ‖ ^ 4 * (τ.map im).det) := by
      rw [e, div_mul_eq_mul_div, one_le_div (by positivity), mul_left_comm]
      exact (pow_le_pow_left₀ δ0.le (d1.trans (norm_le_pi_norm _ i)) 4).trans
        (le_mul_of_one_le_right (by positivity) aux_sym_8407)
    refine le_trans (le_of_mul_le_mul_right ?_ (pow_pos d0 (w * k))) (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (show C * (B / δ ^ 4) ^ (w * k) ≤ _ by linarith) (by positivity)) (by positivity))
    refine ((hC τ t γ r).trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ l1 (n := w * k)))).trans_eq ?_
    rw [mul_pow, mul_pow, pow_mul _ 4]
    ring
  · obtain ⟨π, ζ, z, tt, aux_sym_1403⟩ := bs.mono γ
    obtain ⟨s, -, hs⟩ := aux_sym_1403 τ t.1
    have aux_sym_7014 : ∀ i, ‖aux_sym_9136 M (aux_sym_47 γ.1 τ) (π i)‖ = ‖s‖ * ‖aux_sym_9136 M τ i‖ := fun i => by
      rw [hs, norm_mul, norm_mul, norm_eq_one_of_pow_eq_one (z i) (by positivity), mul_one]
    have aux_sym_619 := d3 _ (tt T hT)
    simp only [Finset.prod_map, Equiv.coe_toEmbedding, norm_prod, aux_sym_7014, Finset.prod_mul_distrib, Finset.prod_const,
      bs.card T hT] at aux_sym_619
    have aux_sym_2634 : δ ≤ ‖s‖ * ‖aux_sym_9136 M τ‖ := by
      obtain ⟨i, rfl⟩ := π.surjective i
      exact (d1.trans_eq (aux_sym_7014 i)).trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm _ i) (norm_nonneg s))
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (show |D| / δ ^ 4 ^ g ≤ _ by linarith) (Real.exp_pos _).le) (by positivity))
    rw [aux_sym_4076, norm_prod, div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ δ0.le aux_sym_2634 _)
      (Finset.prod_nonneg fun _ _ => norm_nonneg _)).trans ?_
    rw [mul_pow, ← mul_assoc, mul_comm _ (‖s‖ ^ _)]
    exact mul_le_mul_of_nonneg_right (aux_sym_619.trans (mul_le_mul_of_nonneg_right (le_abs_self D) (Real.exp_pos _).le))
      (by positivity)
  · rw [e]
    refine (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) ((pi_norm_le_iff_of_nonneg (abs_nonneg D)).2 fun i =>
      (d2 i).trans (le_abs_self D)) 4) aux_sym_6691 h_step_42966.le (by positivity)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

theorem mvpoly_complex_mem_of_finset_lem_4 (l : AuxNs5727 g M 𝒯) {T : Finset (aux_sym_6119 g M)} (hT : T ∈ 𝒯) :
    (∏ i ∈ T, MvPolynomial.X i : MvPolynomial (aux_sym_6119 g M) ℂ).IsHomogeneous (4 ^ g) := by
  obtain ⟨-, -, _, _, _, -, -, -, -, -, bs⟩ := l
  simpa [bs.card T hT] using MvPolynomial.IsHomogeneous.prod T (fun i => MvPolynomial.X i) (fun _ => 1)
    fun i _ => MvPolynomial.isHomogeneous_X ℂ i

theorem aux_lem_13117 (H : aux_sym_10496) : AuxNs1785 := by
  rintro g 𝔥 G _ a j w G₀ M 𝒯 S f ⟨k, hf⟩ T hT
  obtain ⟨e, e0, -, st⟩ := H.st g M 𝒯 S.aux_sym_5190
  obtain ⟨-, -, -, nz, -, -, -, aux_sym_10778⟩ := H.a2 g M 𝒯 S.aux_sym_5190
  have ch : ComplexNormStruct2 M (4 ^ g) (aux_sym_4076 M T) := by
    convert aux_sym_10778 _ _ (mvpoly_complex_mem_of_finset_lem_4 S.aux_sym_5190 hT) using 1
    funext τ
    simp [aux_sym_4076]
  refine ⟨2 * e, 4 ^ g + 4 * (w * k) * e, by omega, (ch.aux_sym_5811.mono fun τ t => t.1).mul (hf.holo.pow _),
    fun τ t τ' t' s hs => ?_, ?_⟩
  · obtain ⟨-, -, _, _, _, -, -, -, -, -, bs⟩ := S.aux_sym_5190
    obtain ⟨δ, m, rfl⟩ := bs.sep τ t.1 τ' t'.1 ⟨s, fun z => nz τ' t'.1 (by rw [hs, z, zero_smul]), hs⟩
    obtain ⟨γ, u, x⟩ := S.sep δ m τ t t'
    obtain ⟨i, hi⟩ := Function.ne_iff.1 (nz τ t.1)
    have e1 := (st 1 _ (MvPolynomial.isHomogeneous_X ℂ i)).inv δ m τ t.1
    simp only [MvPolynomial.eval_X, hs, Pi.smul_apply, smul_eq_mul, mul_pow, mul_one] at e1
    have e2 := mul_right_cancel₀ (pow_ne_zero _ hi) e1
    have aux_sym_7858 : (j γ τ ^ k) ^ (2 * e) = s ^ (4 * (w * k) * e) :=
      calc _ = (j γ τ ^ 2) ^ (k * e) := by ring
        _ = (s ^ (2 * e)) ^ (2 * w * k) := by rw [(x τ t).2, e2]; ring
        _ = _ := by ring
    rw [ch.inv τ t.1 _ t'.1 s hs, ← (x τ t).1, hf.inv γ u τ t, mul_pow, aux_sym_7858]
    ring
  · obtain ⟨C, δ, n, C0, δ0, h⟩ := aux_decl_373 H S hf
    obtain ⟨K, hK⟩ := exp_le_lem_255 δ0 (n * e)
    refine ⟨C * C ^ e * K, fun τ t => ?_⟩
    obtain ⟨x, x0, h1, h2, -⟩ := h τ t
    rw [norm_mul, norm_pow, pow_mul]
    refine (mul_le_mul (h2 T hT) (pow_le_pow_left₀ (by positivity) h1 e) (by positivity) (by positivity)).trans
      (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hK x x0)
        (show 0 ≤ C * C ^ e by positivity)) (by positivity)))
    generalize 4 ^ g = q
    generalize 1 + x = z
    ring

end AuxNs383.AuxNs1785
