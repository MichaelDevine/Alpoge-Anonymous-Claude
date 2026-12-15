import Proofs.ArtinGalois.MatrixLinearNs1854AlgClosureLoc10

set_option autoImplicit false
noncomputable section
namespace MatrixLinearNs2372.MatrixLinearNs1854
open Matrix Complex
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem matrix_linear_eq_lem_3854 {P Q : ℕ → Prop} (p : ConvexMeasureNs412 P) (q : ConvexMeasureNs412 Q) : ConvexMeasureNs412 fun M => P M ∧ Q M := by
  obtain ⟨a, ha, p⟩ := p
  obtain ⟨b, hb, q⟩ := q
  exact ⟨a * b, by positivity, fun M h d =>
    ⟨p M h ((dvd_mul_right a b).trans d), q M h ((dvd_mul_left b a).trans d)⟩⟩

theorem matrix_linear_le_lem_522 {P Q : ℕ → Prop} (p : ConvexMeasureNs412 P) (h : ∀ M, 0 < M → P M → Q M) : ConvexMeasureNs412 Q :=
  p.imp fun _ p => ⟨p.1, fun M a b => h M a (p.2 M a b)⟩

theorem matrix_linear_le_lem_944 {p x y : ℝ} (hp : 2 ≤ p) {a b : ℕ} (hx : x ≤ p ^ a) (hy : y ≤ p ^ b) :
    x + y ≤ p ^ (a + b + 1) := by
  have h1 : p ^ a ≤ p ^ (a + b) := pow_le_pow_right₀ (by linarith) (by omega)
  have h2 : p ^ b ≤ p ^ (a + b) := pow_le_pow_right₀ (by linarith) (by omega)
  have h3 : 0 < p ^ (a + b) := by positivity
  rw [pow_succ]
  nlinarith

theorem matrix_linear_le_lem_414 {p x : ℝ} (h : 0 ≤ x) {a : ℕ} (hx : x ≤ p ^ a) (c : ℕ) : x ^ c ≤ p ^ (a * c) :=
  (pow_le_pow_left₀ h hx c).trans_eq (pow_mul p a c).symm

theorem finrank_exists_lem_66 : IsZetaLseriesEqPred := by
  intro matrix_linear_eq_lem_266 finrank_eq_lem_10 norm_le_lem_740 lt ht g
  refine matrix_linear_le_lem_522 (matrix_linear_eq_lem_3854 (norm_le_lem_740 g) (matrix_linear_eq_lem_3854 (lt g) (ht g))) ?_
  rintro M hM ⟨⟨c₁, norm_le_lem_740⟩, ⟨c₂, lt⟩, c₃, ht⟩
  have key : ∀ r : ℕ, ∃ b : ℕ, ∀ (τ : ArtinGaloisNs1088 g) k, ArtinGaloisNs846 M k τ → Module.finrank ℚ (submoduleDef_14 τ) < r →
      ∃ N, CoreArithmeticNs2664 τ N ∧ N ≤ (Module.finrank ℚ k + 2) ^ b := by
    classical
    intro r
    induction r with
    | zero => exact ⟨0, fun _ _ _ h => absurd h (by omega)⟩
    | succ r ih =>
      obtain ⟨b, ih⟩ := ih
      obtain ⟨b', hb⟩ := finrank_eq_lem_10.2 ((1 + c₃ + 1 + 1 + 1) * c₁ +
        (c₃ + (1 + (c₃ + 1 + 1) * c₂ + 1 + 1) * b + 1 + 1 + 1) * c₂)
      refine ⟨b', fun τ k hk hr => ?_⟩
      have e := (matrix_linear_eq_lem_266 g τ hk.1).1
      have hN := Nat.find_spec e
      refine ⟨_, hN, hb _ _ ?_⟩
      have h0 : (1 : ℝ) ≤ Nat.find e := by exact_mod_cast hN.choose_spec.2.1
      have h1 : 1 ≤ Real.log (3 * Nat.find e) := by
        rw [Real.le_log_iff_exp_le (by linarith)]
        linarith [Real.exp_one_lt_three]
      have H := ht τ k _ hk hN
      have d0 : (0 : ℝ) ≤ Module.finrank ℚ k := Nat.cast_nonneg _
      have p2 : 2 ≤ Module.finrank ℚ k * Real.log (3 * Nat.find e) + 2 := by nlinarith
      have pd : (Module.finrank ℚ k : ℝ) ≤ (Module.finrank ℚ k * Real.log (3 * Nat.find e) + 2) ^ 1 := by
        nlinarith
      generalize Module.finrank ℚ k * Real.log (3 * Nat.find e) + 2 = p at H p2 pd ⊢
      have p1 : 2 ≤ p ^ 1 := by simpa
      obtain h | ⟨𝔫, X, n0, polynomial_rings_exists_of_coeff_lem_6, nm, nn, nd, hX⟩ := H
      · obtain ⟨N, cN, hN'⟩ := norm_le_lem_740 τ k _ hk h
        refine (Nat.cast_le.2 (Nat.find_min' e cN)).trans (hN'.trans ((matrix_linear_le_lem_414 (by positivity)
          (matrix_linear_le_lem_944 p2 (matrix_linear_le_lem_944 p2 pd le_rfl) p1) _).trans (pow_le_pow_right₀ (by linarith) (by omega))))
      · obtain ⟨τ₁, k₁, i₁, d₁, r₁, up⟩ := lt τ k 𝔫 X hk ((matrix_linear_eq_lem_266 g τ hk.1).2.2.2.2 𝔫 polynomial_rings_exists_of_coeff_lem_6 nm nn) nm n0 nd
        obtain ⟨N₁, c1, mvpoly_poly_eq_lem_1986⟩ := ih τ₁ k₁ i₁ (by omega)
        obtain ⟨N, cN, hN'⟩ := up N₁ c1
        have e1 : (Module.finrank ℚ k₁ : ℝ) ≤ p ^ (1 + (c₃ + 1 + 1) * c₂) := by
          refine (show _ ≤ (Module.finrank ℚ k : ℝ) * (X + 2) ^ c₂ by exact_mod_cast d₁).trans ?_
          rw [pow_add]
          exact mul_le_mul pd (matrix_linear_le_lem_414 (by positivity) (matrix_linear_le_lem_944 p2 hX p1) _) (by positivity) (by positivity)
        have e2 : (N₁ : ℝ) ≤ _ := (show _ ≤ (Module.finrank ℚ k₁ + 2 : ℝ) ^ b by exact_mod_cast mvpoly_poly_eq_lem_1986).trans
          (matrix_linear_le_lem_414 (by positivity) (matrix_linear_le_lem_944 p2 e1 p1) _)
        refine (Nat.cast_le.2 (Nat.find_min' e cN)).trans
          ((show _ ≤ (X + N₁ + 2 : ℝ) ^ c₂ by exact_mod_cast hN').trans ((matrix_linear_le_lem_414 (by positivity)
          (matrix_linear_le_lem_944 p2 (matrix_linear_le_lem_944 p2 hX e2) p1) _).trans (pow_le_pow_right₀ (by linarith) (by omega))))
  obtain ⟨b, key⟩ := key (Module.finrank ℚ (AbelianHeightsNs14 g ℚ) + 1)
  refine ⟨(8 * M ^ 2 + 2) ^ b, b, fun d τ hτ hd => ?_⟩
  obtain ⟨d0, k, hk, IsHasSumEqPred⟩ := finrank_eq_lem_10.1 g M d τ hM hτ hd
  obtain ⟨N, ⟨𝔥, a, D⟩, hN⟩ := key τ k hk (Nat.lt_succ_of_le (Submodule.finrank_le (submoduleDef_14 τ).toSubmodule))
  refine ⟨𝔥, N, a.1, (matrix_linear_eq_lem_266 g τ hτ).2.1 𝔥 a, D, hN.trans ?_⟩
  rw [← mul_pow]
  exact Nat.pow_le_pow_left (by nlinarith) b

theorem matrix_mem_lem_264 {g : ℕ} (γ : IsMultiplicativeSpectrumPoint g) : combinatoricsGraphDef_32 γ⁻¹.1 * combinatoricsGraphDef_32 γ.1 = 1 :=
  ((Int.castRingHom ℚ).mapMatrix.map_mul _ _).symm.trans (by
    rw [← Submonoid.coe_mul, inv_mul_cancel, OneMemClass.coe_one, map_one])

theorem matrix_linear_eq_lem_4446 (sqrtNormIntegralDef : ArtinGaloisNs94) {g : ℕ} (γ : IsMultiplicativeSpectrumPoint g) {τ : ArtinGaloisNs1088 g} (h : τ ∈ absDef_314 g) : arithmeticAction γ⁻¹.1 (arithmeticAction γ.1 τ) = τ := by
  obtain ⟨l1, sqrtNormIntegralDef, core_arithmetic_le_lem_1308, core_arithmetic_le_lem_2090⟩ := sqrtNormIntegralDef g
  rw [l1, l1, ← ((core_arithmetic_le_lem_2090 _ (sqrtNormIntegralDef γ).1).2 τ h).2.2 _ (sqrtNormIntegralDef γ⁻¹).1, matrix_mem_lem_264, (core_arithmetic_le_lem_1308 τ).1]

theorem matrix_linear_ne_zero_lem_140 {m : ℕ} (m0 : 0 < m) : ex (1 / (8 * ((4 * m : ℕ) : ℂ) ^ 2)) ^ (2 * (4 * m) ^ 2) = I := by
  have : (m : ℂ) ≠ 0 := by exact_mod_cast m0.ne'
  rw [ex, ← exp_nat_mul]
  convert exp_pi_div_two_mul_I using 2
  push_cast
  field_simp
  ring

theorem matrix_linear_eq_lem_12988 : IsArtinGaloisEqPred1950 := by
  intro base red sqrtNormIntegralDef core_arithmetic_le_lem_6338 val_fld_3346 abs_lt_lem_182 d2 d0 d3 matrix_linear_eq_lem_8308 g1 g2 coreArithmeticDef_2204 artin_galois_eq_lem_10278 artin_galois_eq_lem_1364 matrix_linear_eq_lem_266 matrix_linear_eq_lem_11610 g
  obtain ⟨c, c0, red⟩ := red g
  refine matrix_linear_le_lem_522 (matrix_linear_eq_lem_3854 (base g c c0) (g1 g)) ?_
  rintro M hM ⟨⟨⟨m, rfl⟩, 𝒯, B⟩, g1⟩
  obtain ⟨C, artin_galois_eq_lem_1364⟩ := artin_galois_eq_lem_1364 g _ c 𝒯 B c0
  obtain ⟨κ, matrix_linear_eq_lem_11610⟩ := matrix_linear_eq_lem_11610 g c c0
  obtain ⟨a, matrix_linear_eq_lem_8308⟩ := matrix_linear_eq_lem_8308 (artinGaloisDef_1040 g)
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (|C| + (g + Fintype.card (artinGaloisDef_1040 g))) (one_lt_two (α := ℝ))
  suffices h : ∀ (τ : ArtinGaloisNs1088 g) k η, CombinatoricsGraphNs10 c τ → ArtinGaloisNs846 (4 * m) k τ → PolynomialRingsNs56 (4 * m) k τ η → ∃ N, CoreArithmeticNs2664 τ N ∧
      (N : ℝ) ≤ (Module.finrank ℚ k + η + 2) ^ (((1 + (1 + n + 1) + 1 + (n + 2) + 1 + 1 + 1) * a + 1 + 1) * κ) by
    refine ⟨((1 + (1 + n + 1) + 1 + (n + 2) + 1 + 1 + 1) * a + 1 + 1) * κ, fun τ k η hk hh => ?_⟩
    obtain ⟨γ, hγ⟩ := red τ hk.1
    have t := (artin_galois_eq_lem_10278 g γ τ).2 _ c 𝒯 k B hM hk
    obtain ⟨N, cN, hN⟩ := h _ k η hγ t.1 (t.2 η hh)
    exact ⟨N, matrix_linear_eq_lem_4446 sqrtNormIntegralDef γ hk.1 ▸ (artin_galois_eq_lem_10278 g γ⁻¹ _).1 N cN, hN⟩
  intro τ k η hr hk hh
  have matrix_eq_zero_lem_168 := artin_galois_eq_lem_1364 τ k η hr hk hh
  obtain ⟨val_fld_3528, s, s0, hs⟩ := hh
  obtain ⟨𝔩, hl⟩ := (matrix_linear_eq_lem_266 g τ hk.1).2.2.1
  obtain ⟨q, hq⟩ := (core_arithmetic_le_lem_6338 g 𝔩 τ hl.1.1).2.2.1
  obtain ⟨T, val⟩ := (abs_lt_lem_182 g).2 τ hk.1
  have := hk.2.1
  have m0 : 0 < m := by omega
  have hI : I ∈ k := matrix_linear_ne_zero_lem_140 m0 ▸ pow_mem hk.2.2.1 _
  have D := d3 _ _ _ _ g k η ((d0 _ _ _ _ s s0).1 T) ((d0 _ _ (-artinGaloisDef_132 τ) _ s s0).2.1 g (d2 g τ hk.1)) hI val_fld_3528 (fun c => by
    have : (s • IsArtinGaloisLePred46 τ) (MatrixLinearNs790.det_eq_lem_278 c) = s * matrix_linear_eq_zero_of_mvpoly_poly_lem_124 (4 * m) τ fun i => ⟨c i * (2 * m), by
        have := (c i).2
        nlinarith⟩ := by
      rw [matrix_linear_eq_zero_of_mvpoly_poly_lem_124, ← val, Pi.smul_apply, smul_eq_mul]
      congr 2
      ext i
      have : (m : ℝ) ≠ 0 := by exact_mod_cast m0.ne'
      simp only [MatrixLinearNs790.det_eq_lem_278]
      push_cast
      field_simp
      ring
    rw [this]
    exact hs _)
  have t0 : (2 : ℂ) ^ g ≠ 0 := pow_ne_zero _ two_ne_zero
  have h_finrank_le_hyp_128 : (0 : ℝ) ≤ Module.finrank ℚ k := Nat.cast_nonneg _
  have x0 : (0 : ℝ) ≤ (Module.finrank ℚ k + 1) * η + 1 := by positivity
  obtain ⟨S, N, hN, bN⟩ := matrix_linear_eq_lem_8308 _ _ _ k _ (|C| * ((Module.finrank ℚ k + 1) * η + 1)) 𝔩 q
    ((d0 _ _ _ _ _ t0).1 ((d0 _ _ _ _ s s0).1 T)) D (abs_lt_lem_182 g).1 (by positivity)
    (fun i j => by
      rw [Matrix.neg_apply, abs_neg]
      exact (matrix_eq_zero_lem_168 i j).trans (mul_le_mul_of_nonneg_right (le_abs_self C) x0))
    (fun A hA => ((val_fld_3346 g 𝔩 τ).2 hl.1).2.1 A hA)
    (fun x hx 𝔪 h => sInf_le (s := {𝔥 : Lie g | artinGaloisDef_132 τ ∈ matrixLinearDef_666 𝔥}) (neg_mem_iff.1 h) (hl.2.1 hx)) hq
    ((d0 _ _ (-artinGaloisDef_132 τ) _ _ t0).2.2 _ _ ((d0 _ _ (-artinGaloisDef_132 τ) _ s s0).2.2 _ _ fun σ hσ N MatrixLinearNs996 => by
      obtain ⟨u, mk, h4⟩ := g1 τ k σ hk hσ
      have val_iff_lem_160 : (N : ℤ) ∣ ((2 * N ^ 2 : ℕ) : ℤ) := ⟨2 * N, by push_cast; ring⟩
      refine ⟨_, (coreArithmeticDef_2204 g σ τ u N mk MatrixLinearNs996).1, fun ψ h i j => val_iff_lem_160.trans (g2 g σ τ u mk h4 _ (by positivity) ψ h i j),
        fun x hx => ?_⟩
      exact ((coreArithmeticDef_2204 g σ τ u _ mk (by positivity)).2 𝔩 hl x hx).imp fun y h => ⟨h.1, fun i j => val_iff_lem_160.trans (h.2 i j)⟩))
  obtain ⟨N', cN, hN'⟩ := matrix_linear_eq_lem_11610 𝔩 τ N _ hr hl hN bN S
  refine ⟨N', cN, hN'.trans ?_⟩
  have p2 : 2 ≤ Module.finrank ℚ k + η + 2 := by linarith
  have pd : (Module.finrank ℚ k : ℝ) ≤ (Module.finrank ℚ k + η + 2) ^ 1 := by linarith
  have combinatorics_graph_eq_lem_5482 : η ≤ (Module.finrank ℚ k + η + 2) ^ 1 := by linarith
  have polynomialRingsDef_452 : (Module.finrank ℚ k + 1) * η + 1 ≤ (Module.finrank ℚ k + η + 2) ^ 2 := by nlinarith
  generalize Module.finrank ℚ k + η + 2 = p at p2 pd combinatorics_graph_eq_lem_5482 polynomialRingsDef_452 ⊢
  have p1 : 2 ≤ p ^ 1 := by simpa
  have suppCoeffSumDef_2 : (2 : ℝ) ^ n ≤ p ^ n := pow_le_pow_left₀ (by norm_num) p2 n
  have matrixLinearDef_936 : (0 : ℝ) ≤ g + Fintype.card (artinGaloisDef_1040 g) := by positivity
  refine matrix_linear_le_lem_414 (by positivity) (matrix_linear_le_lem_944 p2 (matrix_linear_le_lem_414 (by positivity) (matrix_linear_le_lem_944 p2 (matrix_linear_le_lem_944 p2
    (matrix_linear_le_lem_944 p2 pd ?_) ?_) p1) _) p1) _
  · rw [add_assoc]
    exact matrix_linear_le_lem_944 p2 combinatorics_graph_eq_lem_5482 (by linarith [abs_nonneg C])
  · rw [pow_add]
    exact mul_le_mul (by linarith) polynomialRingsDef_452 x0 (by positivity)

theorem card_abs_sum_le_lem_22 {κ : Type} [Fintype κ] {f : κ → ℤ} {b : ℤ} (h : ∀ i, |f i| ≤ b) :
    |∑ i, f i| ≤ Fintype.card κ * b :=
  (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ b fun q _ => h q).trans_eq (by simp))

theorem card_abs_le_lem_86 {g : ℕ} (v : PlacedSiteTensor g ℤ) {b : ℤ} (core_arithmetic_eq_lem_15176 : ∀ p q, |v p q| ≤ b) :
    |(matrix_linear_exists_lem_20 v (J (Fin g) ℤ) * matrix_linear_exists_lem_20 v (J (Fin g) ℤ)).trace| ≤ Fintype.card (artinGaloisDef_1040 g) ^ 6 * b ^ 2 := by
  have matrix_eq_zero_lem_168 : ∀ i j, |J (Fin g) ℤ i j| ≤ 1 := by
    rintro (i | i) (j | j) <;> simp [J, one_apply] <;> split_ifs <;> simp
  have ht : ∀ i j, |matrix_linear_exists_lem_20 v (J (Fin g) ℤ) i j| ≤ Fintype.card (artinGaloisDef_1040 g × artinGaloisDef_1040 g) * b := fun i j => by
    rw [matrix_linear_exists_lem_20, of_apply]
    refine card_abs_sum_le_lem_22 fun q => ?_
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (matrix_eq_zero_lem_168 _ _)).trans (core_arithmetic_eq_lem_15176 _ _)
  generalize matrix_linear_exists_lem_20 v (J (Fin g) ℤ) = t at ht
  simp only [Matrix.trace, diag_apply, mul_apply]
  refine (card_abs_sum_le_lem_22 fun i => card_abs_sum_le_lem_22 (b := (Fintype.card (artinGaloisDef_1040 g × artinGaloisDef_1040 g) * b) ^ 2) fun j => ?_).trans_eq ?_
  · rw [abs_mul, sq]
    exact mul_le_mul (ht i j) (ht j i) (abs_nonneg _) ((abs_nonneg _).trans (ht i j))
  · rw [Fintype.card_prod]
    push_cast
    ring

theorem card_le_of_matrix_lem_2 {X A B C κ s : ℕ} (h : s ≤ (X + B * (A * X ^ 2) ^ 2 + 2) ^ κ) :
    C * s ≤ (X + 2) ^ (C + (B * A ^ 2 + 4 + 1) * κ) := by
  have k : ∀ n : ℕ, n < (X + 2) ^ n := fun n => Nat.lt_pow_self (by omega)
  rw [pow_add, pow_mul]
  refine Nat.mul_le_mul (k C).le (h.trans (Nat.pow_le_pow_left ?_ κ))
  have h1 : B * (A * X ^ 2) ^ 2 ≤ (X + 2) ^ (B * A ^ 2 + 4) := by
    rw [pow_add, show B * (A * X ^ 2) ^ 2 = B * A ^ 2 * X ^ 4 by ring]
    exact Nat.mul_le_mul (k _).le (Nat.pow_le_pow_left (by omega) 4)
  have h2 : X + 2 ≤ (X + 2) ^ (B * A ^ 2 + 4) := Nat.le_self_pow (by omega) _
  rw [pow_succ (X + 2)]
  nlinarith

theorem matrix_linear_eq_lem_5450 : IsMatrixLinearEqPred524 := by
  intro base red sqrtNormIntegralDef complex_analytic_eq_lem_634 inj_eq_lem_382 g1 artin_galois_eq_lem_10278 t1 t2 matrix_linear_le_lem_2088 matrix_linear_lt_lem_352 matrix_linear_eq_lem_12402 matrix_linear_prop_lem_1706 g
  obtain ⟨c, c0, red⟩ := red g
  refine matrix_linear_le_lem_522 (matrix_linear_eq_lem_3854 (base g c c0) (g1 g)) ?_
  rintro M hM ⟨⟨-, 𝒯, B⟩, g1⟩
  obtain ⟨C, inj_eq_lem_382⟩ := inj_eq_lem_382 g c c0
  obtain ⟨A, hA⟩ := exists_nat_ge C
  obtain ⟨κ, matrix_linear_le_lem_2088⟩ := matrix_linear_le_lem_2088 g c c0
  obtain ⟨C₄, matrix_linear_lt_lem_352⟩ := matrix_linear_lt_lem_352 g M c 𝒯 B hM
  obtain ⟨κ', matrix_linear_prop_lem_1706⟩ := matrix_linear_prop_lem_1706 g
  refine ⟨C₄ + (Fintype.card (artinGaloisDef_1040 g) ^ 6 * A ^ 2 + 4 + 1) * κ + κ', fun τ₀ k h_step_hyp_17132 X hk₀ h_lt_hyp_1476 h_le_hyp_12506 prop_fld_266 h_step_hyp_37660 => ?_⟩
  obtain ⟨γ, hr⟩ := red τ₀ hk₀.1
  have hk := ((artin_galois_eq_lem_10278 g γ τ₀).2 M c 𝒯 k B hM hk₀).1
  obtain ⟨e1, e2, matrix_linear_eq_lem_9940⟩ := complex_analytic_eq_lem_634 g _ ((sqrtNormIntegralDef g).2.1 γ).1
  obtain ⟨𝔫, val_lt_lem_128⟩ := e1 h_step_hyp_17132
  have cm := (e2 τ₀ hk₀.1).1
  have convexMeasureDef_126 := ((matrix_linear_eq_lem_9940 _ _ val_lt_lem_128).2.2 τ₀ hk₀.1).2.1 h_lt_hyp_1476
  have de := (matrix_linear_eq_lem_9940 _ _ val_lt_lem_128).2.1 γ rfl X h_step_hyp_37660
  have polynomial_rings_iff_lem_218 := (matrix_linear_eq_lem_9940 _ _ cm).1
  have fn := (matrix_linear_eq_lem_9940 _ _ val_lt_lem_128).1
  rw [← (sqrtNormIntegralDef g).1] at cm convexMeasureDef_126 polynomial_rings_iff_lem_218
  have back := fun N h => matrix_linear_eq_lem_4446 sqrtNormIntegralDef γ hk₀.1 ▸ (artin_galois_eq_lem_10278 g γ⁻¹ (arithmeticAction γ.1 τ₀)).1 N h
  have core_arithmetic_iff_lem_206 : combinatoricsGraphDef_32 γ.1 * combinatoricsGraphDef_32 γ⁻¹.1 = 1 := mul_eq_one_comm.1 (matrix_mem_lem_264 γ)
  have le : 𝔫 ≤ submoduleDef_14 (arithmeticAction γ.1 τ₀) := fun Y hY => by
    have e : combinatoricsGraphDef_32 γ.1 * (combinatoricsGraphDef_32 γ⁻¹.1 * Y * combinatoricsGraphDef_32 γ.1) * (combinatoricsGraphDef_32 γ.1)⁻¹ = Y := by
      rw [inv_eq_right_inv core_arithmetic_iff_lem_206, ← mul_assoc, ← mul_assoc, core_arithmetic_iff_lem_206, one_mul, mul_assoc, core_arithmetic_iff_lem_206, mul_one]
    exact e ▸ (cm _).1 (h_le_hyp_12506 ((val_lt_lem_128 _).2 (e.symm ▸ hY)))
  have ne : 𝔫 ≠ ⊥ := by
    rintro rfl
    refine prop_fld_266 (LieSubalgebra.toSubmodule_injective (Submodule.finrank_eq_zero.1 (fn.symm.trans ?_)))
    exact finrank_bot ℚ (AbelianHeightsNs14 g ℚ)
  generalize arithmeticAction γ.1 τ₀ = τ at *
  obtain ⟨v, core_arithmetic_eq_lem_15176, coreArithmeticDef_584⟩ := inj_eq_lem_382 𝔫 τ X hr convexMeasureDef_126.1 de
  obtain ⟨τ₁, w, core_arithmetic_eq_lem_13896⟩ := t1 g 𝔫 τ X _ convexMeasureDef_126.1 de.1 (coreArithmeticDef_584 _).1 (coreArithmeticDef_584 _).2
  obtain ⟨S, cS, hS⟩ := matrix_linear_le_lem_2088 τ X (Fintype.card (artinGaloisDef_1040 g) ^ 6 * (A * X ^ 2) ^ 2) hr
  have tr := card_abs_le_lem_86 v (b := A * X ^ 2) fun p q => by
    exact_mod_cast (core_arithmetic_eq_lem_15176 p q).trans (mul_le_mul_of_nonneg_right hA (by positivity))
  obtain ⟨k₁, i₁, d₁⟩ := matrix_linear_lt_lem_352 τ₁ k S hk.2.1 hk.2.2.1 fun σ hσ => by
    obtain ⟨u, mk, -⟩ := g1 τ k σ hk hσ
    obtain ⟨h_step_hyp_35684, t', τ', u', a1, a2, a3, polynomial_rings_le_lem_1128, polynomial_rings_le_lem_1056, polynomial_rings_exists_lem_148⟩ := t2 g σ τ τ₁ u 𝔫 _ X mk convexMeasureDef_126 de w core_arithmetic_eq_lem_13896
    obtain ⟨δ, hδ⟩ := red τ' polynomial_rings_le_lem_1128.tgt
    exact ⟨τ', u', δ, polynomial_rings_le_lem_1128, hS h_step_hyp_35684 t' τ' δ a1 a2 a3 polynomial_rings_le_lem_1056 (by rw [polynomial_rings_exists_lem_148]; exact_mod_cast tr) hδ⟩
  refine ⟨τ₁, k₁, i₁, d₁.trans (Nat.mul_le_mul_left _ ((card_le_of_matrix_lem_2 cS).trans
    (Nat.pow_le_pow_right (by omega) (by omega)))), polynomial_rings_iff_lem_218 ▸ Submodule.finrank_lt_finrank_of_lt
      (s := (submoduleDef_14 τ₁).toSubmodule) (t := (submoduleDef_14 τ).toSubmodule) (matrix_linear_eq_lem_12402 g 𝔫 _ τ τ₁ convexMeasureDef_126 le ne w core_arithmetic_eq_lem_13896), fun N₁ h => ?_⟩
  obtain ⟨N, cN, hN⟩ := matrix_linear_prop_lem_1706 𝔫 τ τ₁ X N₁ convexMeasureDef_126.1 le w de h
  exact ⟨N, back N cN, hN.trans (Nat.pow_le_pow_right (by omega) (by omega))⟩

end MatrixLinearNs2372.MatrixLinearNs1854
