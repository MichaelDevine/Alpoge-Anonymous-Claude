import Proofs.AbelianHeights.ArtinGaloisNs1548ArtinGaloisLt
set_option autoImplicit false
noncomputable section
namespace MatrixLinearNs2372.ComplexAnalyticNs108.ArtinGaloisNs1548
open Matrix Complex NumberField
open MatrixLinearNs2372.MatrixLinearNs1854 (AlgClosureLoc10 ArtinGaloisNs846 PolynomialRingsNs56)
variable {g M : ℕ}

def ArtinGaloisNs1956 (k : AlgClosureLoc10) (u : MatrixLinearNs1568 g M → k) (T : Finset (MatrixLinearNs1568 g M)) (φ : k →+* ℂ) (c₁ : MatrixLinearNs1568 g M) (p : ℕ) : Prop :=
  IsCardExistsPred94 T ∧ (u c₁ : ℂ) ≠ φ (u c₁) ∧ p.Prime ∧ ¬ p ∣ M ∧ ∃ (O : ValuationSubring ℂ) (σ : ℂ ≃+* ℂ),
    O.valuation (p : ℂ) < 1 ∧ ArtinGaloisNs1728 O σ ∧ (∀ a : k, σ a = φ a) ∧ (∀ c ∈ T, O.valuation (u c : ℂ) = 1) ∧
    (∀ c, (u c : ℂ) ∈ O) ∧ ∀ c, O.valuation ((u c : ℂ) - φ (u c)) ≤ O.valuation ((u c₁ : ℂ) - φ (u c₁))
def ArtinGaloisNs2232 (k : AlgClosureLoc10) (u : MatrixLinearNs1568 g M → k) (a : MatrixLinearNs1568 g M → ℕ) (c₁ : MatrixLinearNs1568 g M) (p : ℕ) : Prop :=
  u c₁ ≠ 0 ∧ 0 < a c₁ ∧ (∃ b : ArtinGaloisFramesNs g, ∀ c, ArtinGaloisNs950 b c → u c = 0 ∨ 0 < a c) ∧ p.Prime ∧ ¬ p ∣ M ∧
    ∃ (w : ValuationSubring k) (π : k), w.valuation (p : k) < 1 ∧ π ≠ 0 ∧ w.valuation π < 1 ∧
      (∀ y, w.valuation y < 1 → w.valuation y ≤ w.valuation π) ∧
      ∀ c, u c ≠ 0 → w.valuation (u c) = w.valuation π ^ a c

theorem finrank_exists_lem_52 (k : AlgClosureLoc10) [NumberField k] (φ : k →+* ℂ) : ∃ (k' : AlgClosureLoc10) (_ : NumberField k') (ι ι' : k →+* k'),
    Module.finrank ℚ k' ≤ Module.finrank ℚ k ^ 2 ∧ (∀ a, (ι a : ℂ) = a) ∧ ∀ a, (ι' a : ℂ) = φ a := by
  let e : k ≃ₐ[ℚ] φ.toRatAlgHom.fieldRange := φ.toRatAlgHom.equivFieldRange
  have : FiniteDimensional ℚ φ.toRatAlgHom.fieldRange := e.toLinearEquiv.finiteDimensional
  refine ⟨k ⊔ φ.toRatAlgHom.fieldRange, NumberField.of_module_finite ℚ _,
    (IntermediateField.inclusion le_sup_left).toRingHom,
    φ.codRestrict _ fun a => (le_sup_right : _ ≤ k ⊔ φ.toRatAlgHom.fieldRange) ⟨a, rfl⟩, ?_, fun _ => rfl, fun _ => rfl⟩
  rw [sq]
  exact (IntermediateField.finrank_sup_le _ _).trans (by rw [← e.toLinearEquiv.finrank_eq])

theorem prime_val_ne_lem (lv : ConvexMeasureSitesNs g M) {p : ℕ} (h : ¬ p ∣ M) : p ≠ 2 := by
  rintro rfl
  exact h (Dvd.dvd.trans (by norm_num) lv.1)

theorem val_eq_of_prime_lem_24 {O : ValuationSubring ℂ} {p l : ℕ} (pp : p.Prime) (lp : l.Prime) (h : ¬ p ∣ M) (hl : l ≠ p)
    (vp : O.valuation (p : ℂ) < 1) : O.valuation (M * l : ℂ) = 1 := by
  have := val_eq_of_prime_lem_42 O vp pp (n := M * l) fun h' => ((Nat.Prime.dvd_mul pp).1 h').elim h
    fun h'' => hl ((Nat.prime_dvd_prime_iff_eq pp lp).1 h'').symm
  rwa [Nat.cast_mul] at this

theorem log_height_eq_zero_lem_30 {k : Type} [Field k] [NumberField k] {x : k} {n : ℕ} (n0 : n ≠ 0) (h : x ^ n = 1) :
    Height.logHeight₁ x = 0 := by
  have := Height.logHeight₁_pow x n
  rw [h, Height.logHeight₁_one] at this
  exact (mul_eq_zero.1 this.symm).resolve_left (Nat.cast_ne_zero.2 n0)

theorem log_height_le_lem_154 {k : Type} [Field k] [NumberField k] (x y : k) :
    Height.logHeight₁ (x / y) ≤ Height.logHeight₁ x + Height.logHeight₁ y := by
  rw [div_eq_mul_inv, ← Height.logHeight₁_inv y]
  exact Height.logHeight₁_mul_le _ _

theorem log_height_finrank_ne_zero_lem_6 (hC : IsFinrankPrimeValExistsPred) (hH : FinrankCardStruct) (h1 : IsPrimeValExistsPred6) (matrix_eq_zero_lem_168 : IsArtinGaloisExistsPred68) (val_fld_2864 : MatrixLinearNs2180) (lv : ConvexMeasureSitesNs g M) : ∃ c : ℕ, ∀ (τ : ArtinGaloisNs1088 g) (k : AlgClosureLoc10)
    [NumberField k] (c₀ : MatrixLinearNs1568 g M) (u : MatrixLinearNs1568 g M → k) (𝔥 : Lie g) (N P : ℕ) (v : PlacedSiteTensor g ℤ) (T : Finset (MatrixLinearNs1568 g M))
    (φ : k →+* ℂ) (c₁ : MatrixLinearNs1568 g M) (𝒬 : Finset ℕ) (H : ℝ), ArtinGaloisNs846 M k τ → matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ c₀ ≠ 0 →
    (∀ c, (u c : ℂ) = artin_galois_eq_lem_56 M c₀ τ c) → IsComplexAnalyticMemPred8 𝔥 τ → MatrixLinearNs80 𝔥 N v → 2 ≤ P → Module.finrank ℚ k ≤ P → N ≤ 2 ^ P →
    0 ≤ H → (∀ c, Height.logHeight₁ (u c) ≤ H) → 𝒬.Nonempty → (∀ p ∈ 𝒬, ArtinGaloisNs1956 k u T φ c₁ p) →
    ConvexMeasurePermNs τ (P ^ c) ∨ ∑ p ∈ 𝒬, Real.log p ≤ H / P + P ^ c := by
  obtain ⟨m, I, hI⟩ := IsArtinGaloisLtPred2 g M
  obtain ⟨c, hw⟩ := polynomial_rings_ne_zero_of_card_lem hC hH g M m lv
  refine ⟨c, fun τ k _ c₀ u 𝔥 N P v T φ c₁ 𝒬 H core_arithmetic_prop_lem_2620 n0 hu matrix_det_le_of_cont_lem hpr BinaryPolynomial hk hN H0 hh ⟨p₁, hp₁⟩ hQ => ?_⟩
  have M0 := polynomial_rings_lt_lem_236 lv
  obtain ⟨matrix_linear_mem_lem_1776, polynomialRingsDef_754⟩ := abelian_heights_ne_zero_lem_20 M0
  have h_ne_zero_hyp_1104 : 8 * M ^ 2 ≠ 0 := by positivity
  obtain ⟨hT, coeff_ne_zero_of_val_lem, h_step_hyp_8868, h_step_hyp_7326, O₁, σ₁, h_step_hyp_57090, in₁, hφ₁, un₁, -⟩ := hQ p₁ hp₁
  have h_prime_eq_hyp_10 := abelian_heights_eq_of_val_lem_14 in₁ (val_eq_of_prime_lem_42 O₁ h_step_hyp_57090 h_step_hyp_8868 fun h => ((Nat.Prime.dvd_mul h_step_hyp_8868).1 h).elim
    (fun h => h_step_hyp_7326 (h.trans (Dvd.dvd.trans (by norm_num) lv.1))) fun h => h_step_hyp_7326 (h_step_hyp_8868.dvd_of_dvd_pow h)) matrix_linear_mem_lem_1776
  obtain ⟨τ', -, -, -, hτ', s, s0, hs⟩ := (val_fld_2864 g M M0 lv.2.2.1).1 σ₁ (by rw [← polynomialRingsDef_754, map_pow, h_prime_eq_hyp_10]) τ core_arithmetic_prop_lem_2620.1
  have hs' : ∀ c, matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ' c = s * σ₁ (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ c) := fun c => congrFun hs c
  have hu' : ∀ c, φ (u c) = artin_galois_eq_lem_56 M c₀ τ' c := fun c => by
    rw [← hφ₁, hu, artin_galois_eq_lem_56, artin_galois_eq_lem_56, hs', hs', map_div₀, mul_div_mul_left _ _ s0]
  obtain ⟨k', _, ι, ι', hk', hι, hι'⟩ := finrank_exists_lem_52 k φ
  obtain ⟨y, yz, h_step_hyp_56290, h_step_hyp_52004, h_step_hyp_28316, log_eventually_fld, h_step_hyp_5724, h_step_hyp_42266, -, core_arithmetic_eq_lem_7230⟩ := hI k' (ι (u c₁) - ι' (u c₁)) (ι ⟨_, core_arithmetic_prop_lem_2620.2.2.1⟩)
    (∏ c ∈ T, ι (u c))⁻¹ (∏ c ∈ T, ι' (u c))⁻¹ (fun c => ι (u c)) (fun c => ι' (u c))
    (fun c => (ι (u c) - ι' (u c)) / (ι (u c₁) - ι' (u c₁))) fun _ => 0
  have u0 : ∀ c ∈ T, u c ≠ 0 := fun c hc e => by simpa [e] using un₁ c hc
  have z0 : ι (u c₁) - ι' (u c₁) ≠ 0 := sub_ne_zero.2 fun e => coeff_ne_zero_of_val_lem (by rw [← hι, ← hι', e])
  have hat : ArtinGaloisNs1958 I c₀ τ τ' fun i => y i :=
    ⟨core_arithmetic_prop_lem_2620.1, hτ', n0, by rw [hs']; exact mul_ne_zero s0 ((map_ne_zero σ₁).2 n0), by simp only [h_step_hyp_56290, hι],
      fun c => ⟨by simp only [log_eventually_fld, hι, hu], by simp only [h_step_hyp_5724, hι', hu']⟩⟩
  have his : Is I P y (.inl (T, c₁)) := by
    refine ⟨hT, ?_, ?_, ?_, fun c => ?_⟩
    · simp only [h_step_hyp_52004, log_eventually_fld]
      exact inv_mul_cancel₀ (Finset.prod_ne_zero_iff.2 fun c hc => (map_ne_zero ι).2 (u0 c hc))
    · simp only [h_step_hyp_28316, h_step_hyp_5724]
      exact inv_mul_cancel₀ (Finset.prod_ne_zero_iff.2 fun c hc => (map_ne_zero ι').2 (u0 c hc))
    · rw [yz, log_eventually_fld, h_step_hyp_5724]
    · rw [yz, log_eventually_fld, h_step_hyp_5724, h_step_hyp_42266, mul_div_cancel₀ _ z0]
  have alg : ∀ x : k', IsAlgebraic ℚ (x : ℂ) := fun x =>
    (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) x).algebraMap (A := ℂ)
  choose! v' hv' using fun l => h1 g M m lv I c₀ (T, c₁) τ τ' _ P 𝔥 N v l hat (polynomial_rings_eq_lem_4416 (algebraMap k' ℂ) his le_rfl)
    (fun i => alg _) matrix_det_le_of_cont_lem hpr
  have coeffDef_30 : (Module.finrank ℚ k' : ℝ) ≤ P ^ 2 := by exact_mod_cast hk'.trans (Nat.pow_le_pow_left hk 2)
  have hj : ∀ (j : k →+* k') c, Height.logHeight₁ (j (u c)) ≤ P ^ 2 * H := fun j c => by
    have a := (hH k k' _ ![u c, 1]).1 j
    have e : j ∘ ![u c, 1] = ![j (u c), 1] := by funext i; fin_cases i <;> simp
    rw [e, ← Height.logHeight₁_eq_logHeight, ← Height.logHeight₁_eq_logHeight] at a
    exact a.trans (mul_le_mul coeffDef_30 (hh c) (Height.zero_le_logHeight₁ _) (by positivity))
  have hd : ∀ c, Height.logHeight₁ (ι (u c) - ι' (u c)) ≤ P ^ 2 + 2 * (P ^ 2 * H) := fun c => by
    have a := Height.logHeight₁_sub_le (ι (u c)) (ι' (u c))
    rw [totalWeight_eq_finrank] at a
    have sqrtNormIntegralDef : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
    have b := mul_le_of_le_one_right (Nat.cast_nonneg (α := ℝ) (Module.finrank ℚ k')) sqrtNormIntegralDef
    linarith [hj ι c, hj ι' c]
  have hp : ∀ j : k →+* k', Height.logHeight₁ (∏ c ∈ T, j (u c))⁻¹ ≤ 4 ^ g * (P ^ 2 * H) := fun j => by
    rw [Height.logHeight₁_inv]
    have := (Height.logHeight₁_prod_le T fun c => j (u c)).trans (Finset.sum_le_card_nsmul _ _ _ fun c _ => hj j c)
    rwa [hT.1, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat] at this
  have witt_subspace_eq_lem_336 : (0 : ℝ) ≤ P ^ 2 * H := by positivity
  have core_arithmetic_exists_lem_182 : (0 : ℝ) ≤ 4 ^ g * (P ^ 2 * H) := by positivity
  have matrix_linear_ne_zero_lem_334 : (0 : ℝ) ≤ P ^ 2 := by positivity
  have h_step_hyp_41554 : ι ⟨_, core_arithmetic_prop_lem_2620.2.2.1⟩ ^ (8 * M ^ 2) = 1 := by rw [← map_pow, ← map_one ι]; congr 1; exact Subtype.ext matrix_linear_mem_lem_1776
  refine hw I c₀ _ τ τ' k' y 𝔥 N P v v' 𝒬 H H0 hat his (by rwa [yz]) matrix_det_le_of_cont_lem hpr BinaryPolynomial
    (hk'.trans (Nat.pow_le_pow_left hk 2)) hN (core_arithmetic_eq_lem_7230 (fun x => Height.logHeight₁ x ≤ _) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) ?_
  · linarith [hd c₁]
  · rw [log_height_eq_zero_lem_30 h_ne_zero_hyp_1104 h_step_hyp_41554]; linarith
  · linarith [hp ι]
  · linarith [hp ι']
  · intro c; linarith [hj ι c]
  · intro c; linarith [hj ι' c]
  · intro c; linarith [hd c, hd c₁, log_height_le_lem_154 (ι (u c) - ι' (u c)) (ι (u c₁) - ι' (u c₁))]
  · intro _; rw [Height.logHeight₁_zero]; linarith
  intro p hp
  obtain ⟨-, -, pp, pM, O, σ, vp, polynomial_rings_eq_lem_5384, hφ, un, mem, IsMatrixLinearLePred76⟩ := hQ p hp
  have lt : ∀ c, O.valuation ((u c : ℂ) - φ (u c)) < 1 := fun c => by
    rw [Valuation.map_sub_swap, ← hφ]
    exact polynomial_rings_eq_lem_5384 _ (hι _ ▸ alg (ι (u c))) (mem c)
  have matrixLinearDef_510 : ∀ c, (u c : ℂ) - φ (u c) ∈ O := fun c => (O.valuation_le_one_iff _).1 (lt c).le
  have matrix_linear_exists_of_matrix_lem_28 : ∀ c ∈ T, O.valuation (φ (u c)) = 1 := fun c hc => by
    rw [← sub_sub_cancel (u c : ℂ) (φ (u c)), Valuation.map_sub_eq_of_lt_left _ (by rw [un c hc]; exact lt c), un c hc]
  have wittSubspaceDef_1018 : ∀ i, (y i : ℂ) ∈ O := by
    refine core_arithmetic_eq_lem_7230 (fun x => (x : ℂ) ∈ O) ?_ ?_ ?_ ?_ (fun c => ?_) (fun c => ?_) (fun c => ?_) fun _ => zero_mem O
    · simpa [hι, hι'] using matrixLinearDef_510 c₁
    · rw [hι]; exact (O.valuation_le_one_iff _).1 (val_eq_lem_260 O h_ne_zero_hyp_1104 matrix_linear_mem_lem_1776).le
    · rw [← O.valuation_le_one_iff]; simp [hι, Finset.prod_eq_one un]
    · rw [← O.valuation_le_one_iff]; simp [hι', Finset.prod_eq_one matrix_linear_exists_of_matrix_lem_28]
    · rw [hι]; exact mem c
    · rw [hι']; simpa using sub_mem (mem c) (matrixLinearDef_510 c)
    · rw [← O.valuation_le_one_iff]
      simpa [hι, hι'] using div_le_one_of_le₀ (IsMatrixLinearLePred76 c) zero_le
  refine ⟨pp, prime_val_ne_lem lv pM, O.comap (algebraMap k' ℂ), (val_iff_lem_312 _ O _).2 (by simpa using vp), wittSubspaceDef_1018,
    (val_iff_lem_312 _ O _).2 (by simpa [yz, hι, hι'] using lt c₁), fun O' e l lp Pl _ hl => ?_⟩
  obtain ⟨σ', h_step_hyp_43948, hσ'⟩ := matrix_eq_zero_lem_168 k' O O' σ e.symm polynomial_rings_eq_lem_5384
  have h_val_hyp_188 : O'.valuation (p : ℂ) < 1 := by
    have := (val_iff_lem_312 (algebraMap k' ℂ) O (p : k')).2 (by simpa using vp)
    rw [← e, val_iff_lem_312] at this
    simpa using this
  refine hv' l lp (lp.odd_of_ne_two (by omega)) O' σ' (val_eq_of_prime_lem_24 pp lp pM hl h_val_hyp_188) (fun i => ?_) h_step_hyp_43948 fun c => ?_
  · have : y i ∈ O.comap (algebraMap k' ℂ) := wittSubspaceDef_1018 i
    rwa [← e] at this
  · have a : σ (y (I.u c)) = y (I.u' c) := by rw [log_eventually_fld, h_step_hyp_5724, hι, hι', hφ]
    exact (hσ' _ (y (I.u c)).2 (a ▸ (y (I.u' c)).2)).trans a

theorem log_height_finrank_exists_lem_10 (hC : IsFinrankPrimeValExistsPred) (hH : FinrankCardStruct) (h2 : IsPrimeValExistsPred18) (lv : ConvexMeasureSitesNs g M) : ∃ c : ℕ, ∀ (τ : ArtinGaloisNs1088 g) (k : AlgClosureLoc10)
    [NumberField k] (c₀ : MatrixLinearNs1568 g M) (u : MatrixLinearNs1568 g M → k) (𝔥 : Lie g) (N P : ℕ) (v : PlacedSiteTensor g ℤ) (a : MatrixLinearNs1568 g M → ℕ)
    (c₁ : MatrixLinearNs1568 g M) (𝒬 : Finset ℕ) (H : ℝ), ArtinGaloisNs846 M k τ → matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ c₀ ≠ 0 →
    (∀ c, (u c : ℂ) = artin_galois_eq_lem_56 M c₀ τ c) → IsComplexAnalyticMemPred8 𝔥 τ → MatrixLinearNs80 𝔥 N v → 2 ≤ P → Module.finrank ℚ k ≤ P → N ≤ 2 ^ P →
    0 ≤ H → (∀ c, Height.logHeight₁ (u c) ≤ H) → (∃ T, IsCardExistsPred94 T ∧ ∀ c ∈ T, u c ≠ 0) → (∀ c, a c ≤ P) → 𝒬.Nonempty →
    (∀ p ∈ 𝒬, ArtinGaloisNs2232 k u a c₁ p) → ConvexMeasurePermNs τ (P ^ c) ∨ ∑ p ∈ 𝒬, Real.log p ≤ H / P + P ^ c := by
  classical
  obtain ⟨m, I, hI⟩ := IsArtinGaloisLtPred2 g M
  obtain ⟨c, hw⟩ := polynomial_rings_ne_zero_of_card_lem hC hH g M m lv
  refine ⟨c, fun τ k _ c₀ u 𝔥 N P v a c₁ 𝒬 H core_arithmetic_prop_lem_2620 n0 hu matrix_det_le_of_cont_lem hpr BinaryPolynomial hk hN H0 hh ⟨T, hT, MatrixLinearNs2180⟩ ha ⟨p₁, hp₁⟩ hQ => ?_⟩
  have M0 := polynomial_rings_lt_lem_236 lv
  obtain ⟨matrix_linear_mem_lem_1776, -⟩ := abelian_heights_ne_zero_lem_20 M0
  have h_ne_zero_hyp_1104 : 8 * M ^ 2 ≠ 0 := by positivity
  obtain ⟨z0, a0, ⟨b, hb⟩, -⟩ := hQ p₁ hp₁
  obtain ⟨y, yz, h_step_hyp_56290, -, -, log_eventually_fld, h_step_hyp_5724, h_step_hyp_42266, h_step_hyp_10850, core_arithmetic_eq_lem_7230⟩ := hI k (u c₁) ⟨_, core_arithmetic_prop_lem_2620.2.2.1⟩ 0 0 u u
    (fun c => u c ^ a c₁ / u c₁ ^ a c) fun c => (u c ^ a c₁ / u c₁ ^ a c)⁻¹
  have hat : ArtinGaloisNs1958 I c₀ τ τ fun i => y i :=
    ⟨core_arithmetic_prop_lem_2620.1, core_arithmetic_prop_lem_2620.1, n0, n0, by simp only [h_step_hyp_56290], fun c => ⟨by simp only [log_eventually_fld, hu], by simp only [h_step_hyp_5724, hu]⟩⟩
  have his : Is I P y (.inr (Finset.univ.filter fun c => u c = 0, a, c₁)) := by
    refine ⟨by simpa using z0, a0, ha, by rw [yz, log_eventually_fld], fun c => by rw [log_eventually_fld, h_step_hyp_5724], fun c hc => by simpa [log_eventually_fld] using hc,
      fun c hc => ⟨?_, ?_⟩, ⟨T, hT, Finset.disjoint_left.2 fun c hc => by simpa using MatrixLinearNs2180 c hc⟩, b,
      fun c hc => by simpa using hb c hc⟩
    · rw [log_eventually_fld, yz, h_step_hyp_42266, mul_div_cancel₀ _ (pow_ne_zero _ z0)]
    · rw [h_step_hyp_42266, h_step_hyp_10850]
      exact mul_inv_cancel₀ (div_ne_zero (pow_ne_zero _ (by simpa using hc)) (pow_ne_zero _ z0))
  have PolynomialRingsNs244 : (1 : ℝ) ≤ P := Nat.one_le_cast.2 (by omega)
  have q0 : (P : ℝ) * H ≤ P ^ 2 * H := mul_le_mul_of_nonneg_right (by nlinarith) H0
  have witt_subspace_eq_lem_336 : H ≤ P * H := le_mul_of_one_le_left H0 PolynomialRingsNs244
  have core_arithmetic_exists_lem_182 : (0 : ℝ) ≤ 4 ^ g * (P ^ 2 * H) := by positivity
  have matrix_linear_ne_zero_lem_334 : (0 : ℝ) ≤ P ^ 2 := by positivity
  have hp : ∀ c c', Height.logHeight₁ (u c ^ a c') ≤ P * H := fun c c' => by
    rw [Height.logHeight₁_pow]
    exact mul_le_mul (Nat.cast_le.2 (ha c')) (hh c) (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
  have h_step_hyp_41554 : (⟨_, core_arithmetic_prop_lem_2620.2.2.1⟩ : k) ^ (8 * M ^ 2) = 1 := Subtype.ext matrix_linear_mem_lem_1776
  refine hw I c₀ _ τ τ k y 𝔥 N P v (fun _ => 0) 𝒬 H H0 hat his (by rwa [yz]) matrix_det_le_of_cont_lem hpr BinaryPolynomial
    (hk.trans (Nat.le_self_pow two_ne_zero P)) hN (core_arithmetic_eq_lem_7230 (fun x => Height.logHeight₁ x ≤ _) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) ?_
  · linarith [hh c₁]
  · rw [log_height_eq_zero_lem_30 h_ne_zero_hyp_1104 h_step_hyp_41554]; linarith
  · rw [Height.logHeight₁_zero]; linarith
  · rw [Height.logHeight₁_zero]; linarith
  · intro c; linarith [hh c]
  · intro c; linarith [hh c]
  · intro c; linarith [hp c c₁, hp c₁ c, log_height_le_lem_154 (u c ^ a c₁) (u c₁ ^ a c)]
  · intro c; rw [Height.logHeight₁_inv]; linarith [hp c c₁, hp c₁ c, log_height_le_lem_154 (u c ^ a c₁) (u c₁ ^ a c)]
  intro p hp
  obtain ⟨-, -, -, pp, pM, w, π, vp, h_eq_hyp_8246, h_step_hyp_35446, IsMatrixLinearLePred76, ord⟩ := hQ p hp
  have mem : ∀ c, u c ∈ w := fun c => by
    rcases eq_or_ne (u c) 0 with e | e
    · rw [e]; exact zero_mem w
    · rw [← w.valuation_le_one_iff, ord c e]; exact pow_le_one' h_step_hyp_35446.le _
  have un : ∀ c, u c ^ a c₁ / u c₁ ^ a c = 0 ∨ w.valuation (u c ^ a c₁ / u c₁ ^ a c) = 1 := fun c => by
    rcases eq_or_ne (u c) 0 with e | e
    · left; rw [e, zero_pow a0.ne', zero_div]
    · right
      rw [map_div₀, map_pow, map_pow, ord c e, ord c₁ z0, ← pow_mul, ← pow_mul, mul_comm]
      exact div_self (pow_ne_zero _ ((map_ne_zero _).2 h_eq_hyp_8246))
  refine ⟨pp, prime_val_ne_lem lv pM, w, vp, core_arithmetic_eq_lem_7230 (· ∈ w) (mem c₁) ((w.valuation_le_one_iff _).1 (val_eq_lem_260 w h_ne_zero_hyp_1104 h_step_hyp_41554).le)
    (zero_mem w) (zero_mem w) mem mem (fun c => ?_) fun c => ?_,
    by rw [yz, ord c₁ z0]; exact pow_lt_one' h_step_hyp_35446 a0.ne', fun O e l lp Pl MvpolyPolyIdealStruct146 hl => ?_⟩
  · rcases un c with e | e
    · rw [e]; exact zero_mem w
    · exact (w.valuation_le_one_iff _).1 e.le
  · rcases un c with e | e
    · rw [e, _root_.inv_zero]; exact zero_mem w
    · rw [← w.valuation_le_one_iff, map_inv₀, e, inv_one]
  subst e
  have e1 := ord c₁ z0
  rw [← map_pow] at e1
  refine h2 g M lv c₀ τ k 𝔥 N v l (a c₁) O _ π core_arithmetic_prop_lem_2620 n0 matrix_det_le_of_cont_lem hpr lp MvpolyPolyIdealStruct146
    (val_eq_of_prime_lem_24 pp lp pM hl (by simpa using (val_iff_lem_312 _ O _).1 vp)) π.2 (fun e => h_eq_hyp_8246 (Subtype.ext e))
    ((val_iff_lem_312 _ O _).1 h_step_hyp_35446) (fun x hx h => (val_iff_lem_42 _ O ⟨x, hx⟩ π).1 (IsMatrixLinearLePred76 _ ((val_iff_lem_312 _ O _).2 h))) ?_
    fun h => absurd (Nat.le_of_dvd a0 h) (not_le.2 (lt_of_le_of_lt (ha c₁) Pl))
  rw [yz, ← map_pow]
  exact le_antisymm ((val_iff_lem_42 _ O _ _).1 e1.le) ((val_iff_lem_42 _ O _ _).1 e1.ge)
end MatrixLinearNs2372.ComplexAnalyticNs108.ArtinGaloisNs1548
