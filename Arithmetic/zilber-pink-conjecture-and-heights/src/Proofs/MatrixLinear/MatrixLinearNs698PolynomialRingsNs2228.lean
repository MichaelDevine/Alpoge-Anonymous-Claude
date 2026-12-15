import Proofs.CoreArithmetic.CoreArithmeticNs192MatrixMatrix34

set_option autoImplicit false

noncomputable section
namespace CoreArithmeticNs192.MatrixLinearNs698
open Matrix Complex
open MatrixLinearNs2372 hiding IsForm forms
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g w M k : ℕ} {𝔥 : Lie g} {G : Type} [Group G] {a : G → ArtinGaloisNs1088 g → ArtinGaloisNs1088 g} {j : G → ArtinGaloisNs1088 g → ℂ} {G₀ : Subgroup G}
  {𝒯 : Finset (Finset (MatrixLinearNs1568 g M))} {f : ArtinGaloisNs1088 g → ℂ}

structure PolynomialRingsNs2228 : Prop where
  l1 : coefficientNorm
  sqrtNormIntegralDef : ArtinGaloisNs94
  val_fld_5530 : ArtinGaloisNs2432
  witt_subspace_eq_lem_3180 : PolynomialRingsNs136
  val_mem_lem_44 : PolynomialRingsNs1328
  a2 : MatrixLinearNs2
  st : IsMvpolyPolyExistsPred148
  IsProdLePred14 : IsAbsLtPred10
  ac : IsPolynomialRingsExistsPred286

theorem core_arithmetic_eq_lem_24950 (sqrtNormIntegralDef : ArtinGaloisNs94) (γ δ : IsMultiplicativeSpectrumPoint g) {τ : ArtinGaloisNs1088 g} (h : τ ∈ absDef_314 g) : arithmeticAction (γ * δ).1 τ = arithmeticAction γ.1 (arithmeticAction δ.1 τ) := by
  obtain ⟨a1, a2, -, polynomial_rings_le_lem_1128⟩ := sqrtNormIntegralDef g
  rw [a1, a1, a1, ← ((polynomial_rings_le_lem_1128 _ (a2 δ).1).2 τ h).2.2 _ (a2 γ).1]
  congr 1
  exact Matrix.map_mul (f := Int.castRingHom ℚ)

theorem matrix_linear_eq_lem_4446 (sqrtNormIntegralDef : ArtinGaloisNs94) (γ : IsMultiplicativeSpectrumPoint g) {τ : ArtinGaloisNs1088 g} (h : τ ∈ absDef_314 g) : arithmeticAction γ⁻¹.1 (arithmeticAction γ.1 τ) = τ := by
  rw [← core_arithmetic_eq_lem_24950 sqrtNormIntegralDef _ _ h, inv_mul_cancel, (sqrtNormIntegralDef g).1]
  refine Eq.trans ?_ ((sqrtNormIntegralDef g).2.2.1 τ).1
  congr 1
  exact Matrix.map_one _ Int.cast_zero Int.cast_one

theorem det_norm_mem_lem (ac : IsPolynomialRingsExistsPred286) (γ : IsMultiplicativeSpectrumPoint g) {τ : ArtinGaloisNs1088 g} (h : τ ∈ absDef_314 g) : arithmeticAction γ.1 τ ∈ absDef_314 g ∧
    artinGaloisDef_132 (arithmeticAction γ.1 τ) = matrixMatrixDef_34 γ * artinGaloisDef_132 τ * (matrixMatrixDef_34 γ)⁻¹ ∧ ‖(den γ.1 τ).det‖ ^ 2 * ((arithmeticAction γ.1 τ).map im).det = (τ.map im).det := by
  obtain ⟨a1, a2, -, polynomial_rings_le_lem_1128⟩ := ac g
  obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, -⟩ := (polynomial_rings_le_lem_1128 _ (a2 γ)).2.2 τ h
  rw [(a1 γ τ).1] at mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 polynomial_rings_eq_lem_3516
  rw [(a1 γ τ).2] at polynomial_rings_eq_lem_3516
  exact ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩

theorem prod_eq_of_matrix_lem_2 {n : Type} [Fintype n] (P Q : Matrix n n ℝ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ (Y : Matrix n n ℝ) (x : ℝ),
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

theorem exp_le_lem_480 {δ : ℝ} (h : 0 < δ) (n : ℕ) : ∃ K : ℝ, ∀ t : ℝ, 0 ≤ t → Real.exp (-(δ * t)) * (1 + t) ^ n ≤ K := by
  refine ⟨n.factorial * Real.exp δ / δ ^ n, fun t ht => ?_⟩
  have := Real.pow_div_factorial_le_exp (δ * (1 + t)) (by positivity) n
  rw [div_le_iff₀ (by positivity), mul_pow, mul_add, mul_one, Real.exp_add] at this
  rw [le_div_iff₀ (by positivity), Real.exp_neg, mul_assoc, inv_mul_le_iff₀ (Real.exp_pos _)]
  linarith

theorem polynomial_rings_le_lem_608 (witt_subspace_eq_lem_3180 : PolynomialRingsNs136) {c : ℝ} (hc : 0 < c) : ∃ B : ℝ, 0 < B ∧ ∀ ρ : ArtinGaloisNs1088 g, CombinatoricsGraphNs10 c ρ → 0 ≤ sumDef_590 ρ ∧
    (∀ p q, |artinGaloisDef_132 ρ p q| ≤ B * (1 + sumDef_590 ρ)) ∧ 1 ≤ B * (ρ.map im).det ∧ (ρ.map im).det ≤ B * (1 + sumDef_590 ρ) ^ g := by
  obtain ⟨c', h', h⟩ := witt_subspace_eq_lem_3180 g c hc
  have core_arithmetic_le_lem_4728 := inv_pos.2 hc
  have core_arithmetic_le_lem_2850 := inv_pos.2 h'
  have p1 : (0 : ℝ) ≤ g.factorial * c'⁻¹ ^ g := by positivity
  have p2 : (0 : ℝ) ≤ g.factorial * c⁻¹ ^ g := by positivity
  refine ⟨c⁻¹ + c'⁻¹ + g.factorial * c'⁻¹ ^ g + g.factorial * c⁻¹ ^ g, by linarith, fun ρ r => ?_⟩
  have sumDef_200 : ∀ i, 0 ≤ (ρ i i).im := fun i => hc.le.trans (r.2.1 i)
  have t0 : 0 ≤ sumDef_590 ρ := Finset.sum_nonneg fun i _ => sumDef_200 i
  have mvpoly_poly_eq_lem_1986 : ∀ p q, |(ρ p q).im| ≤ c⁻¹ * (1 + sumDef_590 ρ) := fun p q => by
    rw [le_inv_mul_iff₀ hc]
    linarith [r.2.2.1 p q, show (ρ p p).im ≤ sumDef_590 ρ from
      Finset.single_le_sum (f := fun i => (ρ i i).im) (fun i _ => sumDef_200 i) (Finset.mem_univ p)]
  have polynomial_rings_eq_lem_4406 : ∀ p q, |(artinGaloisDef_132 ρ + witt_subspace_exists_lem_2 (ρ.map im)) p q| ≤ c'⁻¹ := fun p q => by
    rw [← mul_one c'⁻¹, le_inv_mul_iff₀ h']
    exact (h ρ r).2 p q
  have d0 : 0 < (ρ.map im).det := r.1.2.det_pos
  refine ⟨t0, fun p q => ?_, ?_, ?_⟩
  · have polynomial_rings_eq_lem_3516 : |witt_subspace_exists_lem_2 (ρ.map im) p q| ≤ c⁻¹ * (1 + sumDef_590 ρ) := by
      have : 0 ≤ c⁻¹ * (1 + sumDef_590 ρ) := by positivity
      rcases p with p | p <;> rcases q with q | q <;> simp [witt_subspace_exists_lem_2, mvpoly_poly_eq_lem_1986, this]
    have polynomial_rings_exists_lem_690 := abs_sub ((artinGaloisDef_132 ρ + witt_subspace_exists_lem_2 (ρ.map im)) p q) (witt_subspace_exists_lem_2 (ρ.map im) p q)
    rw [Matrix.add_apply, add_sub_cancel_right, ← Matrix.add_apply] at polynomial_rings_exists_lem_690
    nlinarith [polynomial_rings_eq_lem_4406 p q]
  · have := Matrix.det_le (A := (ρ.map im)⁻¹) (abv := AbsoluteValue.abs) (x := c'⁻¹) fun p q => by
      simpa [artinGaloisDef_132, witt_subspace_exists_lem_2] using polynomial_rings_eq_lem_4406 (.inr p) (.inl q)
    rw [det_nonsing_inv, Ring.inverse_eq_inv', AbsoluteValue.abs_apply, abs_of_pos (inv_pos.2 d0), Fintype.card_fin,
      nsmul_eq_mul, inv_le_iff_one_le_mul₀ d0] at this
    exact this.trans (mul_le_mul_of_nonneg_right (by linarith) d0.le)
  · have := Matrix.det_le (A := ρ.map im) (abv := AbsoluteValue.abs) mvpoly_poly_eq_lem_1986
    rw [AbsoluteValue.abs_apply, abs_of_pos d0, Fintype.card_fin, nsmul_eq_mul, mul_pow, ← mul_assoc] at this
    exact this.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

theorem det_norm_eq_lem_14 (d : SchemesCurvesNs262 𝔥 a j w) (γ : G) {τ : ArtinGaloisNs1088 g} (t : τ ∈ IsAbsExistsPred6 𝔥) (x : ℂ) :
    ‖j γ τ ^ k * x‖ ^ 2 * ((a γ τ).map im).det ^ (w * k) = ‖x‖ ^ 2 * (τ.map im).det ^ (w * k) := by
  rw [pow_mul, pow_mul, ← d.threeSiteGhzOrWittVar γ τ t, norm_mul, norm_pow]
  ring

theorem det_norm_le_lem_8 (H : PolynomialRingsNs2228) (S : AbelianHeightsNs16 𝔥 a j w G₀ M 𝒯) (hf : IsForm 𝔥 a j w G₀ k f) {c : ℝ} (hc : 0 < c) :
    ∃ (C : ℝ) (n : ℕ), 0 ≤ C ∧ ∀ τ ∈ IsAbsExistsPred6 𝔥, ∀ γ : IsMultiplicativeSpectrumPoint g, CombinatoricsGraphNs10 c (arithmeticAction γ.1 τ) →
      ‖f τ‖ ^ 2 * (τ.map im).det ^ (w * k) ≤ C * (1 + sumDef_590 (arithmeticAction γ.1 τ)) ^ n := by
  obtain ⟨τ₀, t₀, Y, core_arithmetic_le_lem_1694, y2⟩ := S.matrix_linear_eq_lem_14106.ne
  obtain ⟨n1, polynomial_rings_not_lem_24, -⟩ := (H.val_fld_5530 g τ₀).2.1 𝔥 ⟨t₀, S.matrix_linear_eq_lem_14106.sp, (((H.l1 g).1 τ₀ t₀).2.2.2.2 Y).1 y2 ▸ core_arithmetic_le_lem_1694⟩
  have fin := H.IsProdLePred14 g c 𝔥 τ₀ hc n1
  rw [← polynomial_rings_not_lem_24] at fin
  haveI := (H.a2 g M 𝒯 S.polynomial_rings_prop_lem_952).2.2.1
  obtain ⟨C, n, hC⟩ := hf.submodule_mem_lem_284
  obtain ⟨B, constantZero, hB⟩ := polynomial_rings_le_lem_608 (g := g) H.witt_subspace_eq_lem_3180 hc
  choose K K0 hK using fun γ : IsMultiplicativeSpectrumPoint g => prod_eq_of_matrix_lem_2 (matrixMatrixDef_34 γ⁻¹) (matrixMatrixDef_34 γ⁻¹)⁻¹
  let φ : IsMultiplicativeSpectrumPoint g → Set (ArtinGaloisNs1088 g) × (IsMultiplicativeSpectrumPoint g ⧸ artin_galois_exists_of_submodule_lem g M) := fun γ => (arithmeticAction γ.1 '' IsAbsExistsPred6 𝔥, γ)
  obtain ⟨L, hL⟩ := ((fin.prod Set.finite_univ).image fun x => K (Function.invFun φ x)).bddAbove
  refine ⟨|C| * (1 + |L| * B ^ 2) ^ n, 2 * n, by positivity, fun τ t γ r => ?_⟩
  have kl := (hL ⟨φ γ, ⟨⟨⟨γ, rfl⟩, _, ⟨τ, t, rfl⟩, r⟩, trivial⟩, rfl⟩).trans (le_abs_self L)
  obtain ⟨e1, e2⟩ := Prod.ext_iff.1 (Function.invFun_eq (f := φ) ⟨γ, rfl⟩)
  dsimp only at kl
  generalize Function.invFun φ (φ γ) = β at kl e1 e2
  obtain ⟨σ, s, e⟩ : arithmeticAction γ.1 τ ∈ arithmeticAction β.1 '' IsAbsExistsPred6 𝔥 := e1.superset ⟨τ, t, rfl⟩
  have matrix_linear_eq_lem_9940 : arithmeticAction β⁻¹.1 (arithmeticAction γ.1 τ) = σ := by rw [← e, matrix_linear_eq_lem_4446 H.sqrtNormIntegralDef β s.1]
  obtain ⟨γ', m, x⟩ := S.sep _ (QuotientGroup.eq.1 e2) τ t (by rwa [core_arithmetic_eq_lem_24950 H.sqrtNormIntegralDef _ _ t.1, matrix_linear_eq_lem_9940])
  have matrix_linear_eq_lem_662 : a γ' τ = σ := by rw [(x τ t).1, core_arithmetic_eq_lem_24950 H.sqrtNormIntegralDef _ _ t.1, matrix_linear_eq_lem_9940]
  obtain ⟨t0, mvpoly_poly_eq_lem_1986, -⟩ := hB _ r
  have polynomial_rings_eq_lem_4406 := hK β _ _ mvpoly_poly_eq_lem_1986
  rw [← (det_norm_mem_lem H.ac β⁻¹ r.1).2.1, matrix_linear_eq_lem_9940] at polynomial_rings_eq_lem_4406
  have matrix_linear_eq_lem_4104 : 0 ≤ ((artinGaloisDef_132 σ)ᵀ * artinGaloisDef_132 σ).trace := Finset.sum_nonneg fun p _ =>
    Finset.sum_nonneg (s := Finset.univ) fun q _ => mul_self_nonneg (artinGaloisDef_132 σ q p)
  rw [← det_norm_eq_lem_14 S.matrix_linear_eq_lem_14106 γ' t, ← hf.inv γ' m τ t, matrix_linear_eq_lem_662, pow_mul _ 2, mul_assoc, ← mul_pow]
  refine (hC σ s _ ((((H.l1 g).1 σ s.1).2.2.2.2 _).2 rfl)).trans
    (mul_le_mul (le_abs_self C) (pow_le_pow_left₀ (by linarith) ?_ n) (by positivity) (abs_nonneg C))
  nlinarith [mul_le_mul_of_nonneg_right kl (sq_nonneg (B * (1 + sumDef_590 (arithmeticAction γ.1 τ))))]

theorem core_arithmetic_le_lem_104 (H : PolynomialRingsNs2228) (S : AbelianHeightsNs16 𝔥 a j w G₀ M 𝒯) (hf : IsForm 𝔥 a j w G₀ k f) : ∃ (C δ : ℝ) (n : ℕ), 0 ≤ C ∧ 0 < δ ∧
    ∀ τ ∈ IsAbsExistsPred6 𝔥, ∃ t : ℝ, 0 ≤ t ∧ ‖f τ‖ ^ 2 ≤ C * (1 + t) ^ n * ‖matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ‖ ^ (4 * (w * k)) ∧
      (∀ T ∈ 𝒯, ‖polynomial_rings_prop_of_mvpoly_poly_lem_412 M T τ‖ ≤ C * Real.exp (-(δ * t)) * ‖matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ‖ ^ 4 ^ g) ∧
      ‖matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ‖ ^ 4 * (τ.map im).det ≤ C * (1 + t) ^ g := by
  obtain ⟨M0, -, c₁, c, η, hc, cc, -, red, -, bs⟩ := id S.polynomial_rings_prop_lem_952
  obtain ⟨C, n, C0, hC⟩ := det_norm_le_lem_8 H S hf hc
  obtain ⟨B, constantZero, hB⟩ := polynomial_rings_le_lem_608 (g := g) H.witt_subspace_eq_lem_3180 hc
  obtain ⟨D, δ, δ0, hD⟩ := bs.decay
  have p1 : 0 ≤ C * (B / δ ^ 4) ^ (w * k) := by positivity
  have p2 : 0 ≤ |D| / δ ^ 4 ^ g := by positivity
  have core_arithmetic_ne_zero_lem_70 : 0 ≤ |D| ^ 4 * B := by positivity
  refine ⟨C * (B / δ ^ 4) ^ (w * k) + |D| / δ ^ 4 ^ g + |D| ^ 4 * B, δ, n, by linarith, δ0, fun τ t => ?_⟩
  obtain ⟨γ, r⟩ := red τ t.1
  replace r := (H.val_mem_lem_44 g).2.1 _ _ _ hc cc r
  obtain ⟨t0, -, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := hB _ r
  obtain ⟨⟨i, d1⟩, d2, d3⟩ := hD _ r
  have d0 : 0 < (τ.map im).det := t.1.2.det_pos
  have h_finrank_le_hyp_128 : 0 < ((arithmeticAction γ.1 τ).map im).det := r.1.2.det_pos
  have e : ‖matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ‖ ^ 4 * (τ.map im).det = ‖matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (arithmeticAction γ.1 τ)‖ ^ 4 * ((arithmeticAction γ.1 τ).map im).det := by
    rw [← (det_norm_mem_lem H.ac γ t.1).2.2, pow_mul ‖matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (arithmeticAction γ.1 τ)‖ 2 2, (H.a2 g M 𝒯 S.polynomial_rings_prop_lem_952).2.2.2.2.2.2.1 γ τ t.1]
    ring
  refine ⟨_, t0, ?_, fun T hT => ?_, ?_⟩
  · have l1 : 1 ≤ B / δ ^ 4 * (‖matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ‖ ^ 4 * (τ.map im).det) := by
      rw [e, div_mul_eq_mul_div, one_le_div (by positivity), mul_left_comm]
      exact (pow_le_pow_left₀ δ0.le (d1.trans (norm_le_pi_norm _ i)) 4).trans
        (le_mul_of_one_le_right (by positivity) mvpoly_poly_eq_lem_1986)
    refine le_trans (le_of_mul_le_mul_right ?_ (pow_pos d0 (w * k))) (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (show C * (B / δ ^ 4) ^ (w * k) ≤ _ by linarith) (by positivity)) (by positivity))
    refine ((hC τ t γ r).trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ l1 (n := w * k)))).trans_eq ?_
    rw [mul_pow, mul_pow, pow_mul _ 4]
    ring
  · obtain ⟨π, ζ, z, tt, mvpolyPolyDef_182⟩ := bs.mono γ
    obtain ⟨s, -, hs⟩ := mvpolyPolyDef_182 τ t.1
    have matrix_linear_mem_lem_1776 : ∀ i, ‖matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (arithmeticAction γ.1 τ) (π i)‖ = ‖s‖ * ‖matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ i‖ := fun i => by
      rw [hs, norm_mul, norm_mul, norm_eq_one_of_pow_eq_one (z i) (by positivity), mul_one]
    have matrix_linear_ne_zero_lem_38 := d3 _ (tt T hT)
    simp only [Finset.prod_map, Equiv.coe_toEmbedding, norm_prod, matrix_linear_mem_lem_1776, Finset.prod_mul_distrib, Finset.prod_const,
      bs.card T hT] at matrix_linear_ne_zero_lem_38
    have matrix_linear_mem_lem_616 : δ ≤ ‖s‖ * ‖matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ‖ := by
      obtain ⟨i, rfl⟩ := π.surjective i
      exact (d1.trans_eq (matrix_linear_mem_lem_1776 i)).trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm _ i) (norm_nonneg s))
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (show |D| / δ ^ 4 ^ g ≤ _ by linarith) (Real.exp_pos _).le) (by positivity))
    rw [polynomial_rings_prop_of_mvpoly_poly_lem_412, norm_prod, div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ δ0.le matrix_linear_mem_lem_616 _)
      (Finset.prod_nonneg fun _ _ => norm_nonneg _)).trans ?_
    rw [mul_pow, ← mul_assoc, mul_comm _ (‖s‖ ^ _)]
    exact mul_le_mul_of_nonneg_right (matrix_linear_ne_zero_lem_38.trans (mul_le_mul_of_nonneg_right (le_abs_self D) (Real.exp_pos _).le))
      (by positivity)
  · rw [e]
    refine (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) ((pi_norm_le_iff_of_nonneg (abs_nonneg D)).2 fun i =>
      (d2 i).trans (le_abs_self D)) 4) polynomial_rings_eq_lem_4406 h_finrank_le_hyp_128.le (by positivity)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

theorem mvpoly_poly_prod_mem_lem_6 (l : ConvexMeasureCellNs8 g M 𝒯) {T : Finset (MatrixLinearNs1568 g M)} (hT : T ∈ 𝒯) :
    (∏ i ∈ T, MvPolynomial.X i : MvPolynomial (MatrixLinearNs1568 g M) ℂ).IsHomogeneous (4 ^ g) := by
  obtain ⟨-, -, _, _, _, -, -, -, -, -, bs⟩ := l
  simpa [bs.card T hT] using MvPolynomial.IsHomogeneous.prod T (fun i => MvPolynomial.X i) (fun _ => 1)
    fun i _ => MvPolynomial.isHomogeneous_X ℂ i

theorem matrix_linear_eq_lem_5520 (H : PolynomialRingsNs2228) : MatrixLinearNs698 := by
  rintro g 𝔥 G _ a j w G₀ M 𝒯 S f ⟨k, hf⟩ T hT
  obtain ⟨e, e0, -, st⟩ := H.st g M 𝒯 S.polynomial_rings_prop_lem_952
  obtain ⟨-, -, -, nz, -, -, -, artinGaloisDef_1592⟩ := H.a2 g M 𝒯 S.polynomial_rings_prop_lem_952
  have ch : NormStruct20 M (4 ^ g) (polynomial_rings_prop_of_mvpoly_poly_lem_412 M T) := by
    convert artinGaloisDef_1592 _ _ (mvpoly_poly_prod_mem_lem_6 S.polynomial_rings_prop_lem_952 hT) using 1
    funext τ
    simp [polynomial_rings_prop_of_mvpoly_poly_lem_412]
  refine ⟨2 * e, 4 ^ g + 4 * (w * k) * e, by omega, (ch.artin_galois_prop_lem_1672.mono fun τ t => t.1).mul (hf.holo.pow _),
    fun τ t τ' t' s hs => ?_, ?_⟩
  · obtain ⟨-, -, _, _, _, -, -, -, -, -, bs⟩ := S.polynomial_rings_prop_lem_952
    obtain ⟨δ, m, rfl⟩ := bs.sep τ t.1 τ' t'.1 ⟨s, fun z => nz τ' t'.1 (by rw [hs, z, zero_smul]), hs⟩
    obtain ⟨γ, u, x⟩ := S.sep δ m τ t t'
    obtain ⟨i, hi⟩ := Function.ne_iff.1 (nz τ t.1)
    have e1 := (st 1 _ (MvPolynomial.isHomogeneous_X ℂ i)).inv δ m τ t.1
    simp only [MvPolynomial.eval_X, hs, Pi.smul_apply, smul_eq_mul, mul_pow, mul_one] at e1
    have e2 := mul_right_cancel₀ (pow_ne_zero _ hi) e1
    have matrix_linear_eq_lem_9940 : (j γ τ ^ k) ^ (2 * e) = s ^ (4 * (w * k) * e) :=
      calc _ = (j γ τ ^ 2) ^ (k * e) := by ring
        _ = (s ^ (2 * e)) ^ (2 * w * k) := by rw [(x τ t).2, e2]; ring
        _ = _ := by ring
    rw [ch.inv τ t.1 _ t'.1 s hs, ← (x τ t).1, hf.inv γ u τ t, mul_pow, matrix_linear_eq_lem_9940]
    ring
  · obtain ⟨C, δ, n, C0, δ0, h⟩ := core_arithmetic_le_lem_104 H S hf
    obtain ⟨K, hK⟩ := exp_le_lem_480 δ0 (n * e)
    refine ⟨C * C ^ e * K, fun τ t => ?_⟩
    obtain ⟨x, x0, h1, h2, -⟩ := h τ t
    rw [norm_mul, norm_pow, pow_mul]
    refine (mul_le_mul (h2 T hT) (pow_le_pow_left₀ (by positivity) h1 e) (by positivity) (by positivity)).trans
      (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hK x x0)
        (show 0 ≤ C * C ^ e by positivity)) (by positivity)))
    generalize 4 ^ g = q
    generalize 1 + x = z
    ring

end CoreArithmeticNs192.MatrixLinearNs698
