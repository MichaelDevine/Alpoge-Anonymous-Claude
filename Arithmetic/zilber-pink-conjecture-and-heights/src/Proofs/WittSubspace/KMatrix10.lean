import Proofs.WittSubspace.KPolynomialRings620
import Proofs.WittSubspace.KPrimeSpectrumInf

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.MatrixLinearNs1842.K
open NumberField Real Finset Filter IsDedekindDomain Height

section
variable {F : Type} [Field F] (v : AbsoluteValue F ℝ) {s : ℝ}

theorem matrixDef_10 (s0 : 0 ≤ s) (core_arithmetic_eq_lem_15176 : ∀ p q, v (p + q) ≤ exp s * max (v p) (v q)) (y : F) : ∃ i, deriv_eq_lem_6 y i / matrixLinearDef_580 y i ≠ 0 ∧
    -(2 * posLog (v y)) - s ≤ log (v (deriv_eq_lem_6 y i / matrixLinearDef_580 y i)) ∧ (s = 0 → v (matrixLinearDef_580 y i) = 1) := by
  have add : ∀ z, v z < 1 → 1 + z ≠ 0 ∧ log (v (1 + z)) ≤ s ∧ (s = 0 → v (1 + z) = 1) := fun z hz => by
    have h0 : 1 + z ≠ 0 := fun e => by rw [eq_neg_of_add_eq_zero_right e] at hz; simp at hz
    have h1 := core_arithmetic_eq_lem_15176 1 z
    rw [map_one, max_eq_left hz.le, mul_one] at h1
    refine ⟨h0, (log_le_iff_le_exp (v.pos h0)).2 h1, ?_⟩
    rintro rfl
    have h2 := core_arithmetic_eq_lem_15176 (1 + z) (-z)
    rw [add_neg_cancel_right, map_one, exp_zero, one_mul, v.map_neg] at h2
    exact le_antisymm (by simpa using h1) ((le_max_iff.1 h2).resolve_right (not_le.2 hz))
  have p0 : 0 ≤ posLog (v y) := posLog_nonneg
  rcases lt_trichotomy (v y) 1 with h | h | h
  · obtain ⟨a, b, c⟩ := add y h
    refine ⟨1, one_div_ne_zero a, ?_, c⟩
    change _ ≤ log (v (1 / (1 + y)))
    rw [one_div, map_inv₀, log_inv]; linarith
  · refine ⟨0, one_div_ne_zero (show y ≠ 0 from fun e => by simp [e] at h), ?_, fun _ => h⟩
    change _ ≤ log (v (1 / y))
    rw [one_div, map_inv₀, log_inv]; rw [h] at p0 ⊢; rw [log_one]; linarith
  · obtain ⟨a, b, c⟩ := add y⁻¹ (by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ h)
    have sumDef_200 : y ≠ 0 := fun e => by rw [e, map_zero] at h; linarith
    refine ⟨2, div_ne_zero (neg_ne_zero.2 (inv_ne_zero (pow_ne_zero 2 sumDef_200))) a, ?_, c⟩
    change _ ≤ log (v (-(y ^ 2)⁻¹ / (1 + y⁻¹)))
    have : log (v y) ≤ posLog (v y) := le_max_right _ _
    rw [map_div₀, v.map_neg, map_inv₀, map_pow, log_div (inv_ne_zero (pow_ne_zero 2 (v.ne_zero sumDef_200))) (v.ne_zero a),
      log_inv, log_pow]
    push_cast; linarith

theorem core_arithmetic_eq_lem_236 (s0 : 0 ≤ s) (core_arithmetic_eq_lem_15176 : ∀ p q, v (p + q) ≤ exp s * max (v p) (v q)) {ρ n : ℕ} {ν : Type}
    (x : (Fin ρ ⊕ Fin n) ⊕ ν → F) (V : Fin ρ ⊕ Fin n → (Fin ρ ⊕ Fin n) ⊕ ν → F)
    (hV : ∀ s t, V s (.inl t) = if s = t then 1 else 0) (d : Fin ρ → ν → F) (D : Matrix (Fin ρ) (Fin ρ) F)
    (hd : ∀ i j, d i j = ∑ l, D i l * V (.inl l) (.inr j)) (I : Fin ρ → ν) (matrixLinearDef_900 : Fin ρ → Bool)
    (h0 : (Matrix.of fun i j => d i (I j)).det ≠ 0) (h1 : ∀ j, matrixLinearDef_900 j = true → x (.inr (I j)) ≠ 0) :
    D.det ≠ 0 ∧ ∃ f, matrix_linear_eq_lem_128 x V f ≠ 0 ∧ (∀ t, matrixLinearDef_580 (x (f t).1) (f t).2 ≠ 0) ∧ log (v (Matrix.of fun i j => d i (I j)).det) -
      (∑ j, if matrixLinearDef_900 j then log (v (x (.inr (I j)))) else 2 * posLog (v (x (.inr (I j))))) ≤
        log (v D.det) + log (v (matrix_linear_eq_lem_128 x V f)) + 2 * ∑ c, posLog (v (x (.inl (.inr c)))) + (ρ + n) * s ∧
      (s = 0 → (∀ j, matrixLinearDef_900 j = true → v (x (.inr (I j))) = 1) → ∀ t, v (matrixLinearDef_580 (x (f t).1) (f t).2) = 1) := by
  have e : (Matrix.of fun i j => d i (I j)) = D * Matrix.of fun l j => V (.inl l) (.inr (I j)) :=
    Matrix.ext fun i j => hd i (I j)
  rw [e, Matrix.det_mul] at h0 ⊢
  have : ∀ j, ∃ i, deriv_eq_lem_6 (x (.inr (I j))) i / matrixLinearDef_580 (x (.inr (I j))) i ≠ 0 ∧ -(if matrixLinearDef_900 j then log (v (x (.inr (I j)))) else
      2 * posLog (v (x (.inr (I j))))) - s ≤ log (v (deriv_eq_lem_6 (x (.inr (I j))) i / matrixLinearDef_580 (x (.inr (I j))) i)) ∧
      (s = 0 → (matrixLinearDef_900 j = true → v (x (.inr (I j))) = 1) → v (matrixLinearDef_580 (x (.inr (I j))) i) = 1) := fun j => by
    split_ifs with h
    · refine ⟨0, one_div_ne_zero (h1 j h), ?_, fun _ a => a h⟩
      change _ ≤ log (v (1 / x _))
      rw [one_div, map_inv₀, log_inv]; linarith
    · exact (matrixDef_10 v s0 core_arithmetic_eq_lem_15176 _).imp fun i a => ⟨a.1, a.2.1, fun b _ => a.2.2 b⟩
  choose f f1 f2 linear_recurrence_eq_lem_228 using this
  choose g g1 g2 coreArithmeticDef_2204 using fun c => matrixDef_10 v s0 core_arithmetic_eq_lem_15176 (x (.inl (.inr c)))
  let φ : Fin ρ ⊕ Fin n → ((Fin ρ ⊕ Fin n) ⊕ ν) × Fin 3 :=
    Sum.elim (fun j => (.inr (I j), f j)) fun c => (.inl (.inr c), g c)
  have n0 : ∀ t, deriv_eq_lem_6 (x (φ t).1) (φ t).2 / matrixLinearDef_580 (x (φ t).1) (φ t).2 ≠ 0 := Sum.rec f1 g1
  have coreArithmeticDef_1900 : matrix_linear_eq_lem_128 x V φ = (∏ t, deriv_eq_lem_6 (x (φ t).1) (φ t).2 / matrixLinearDef_580 (x (φ t).1) (φ t).2) *
      (Matrix.of fun l j => V (.inl l) (.inr (I j))).det := by
    have := Matrix.det_fromBlocks_zero₁₂ (Matrix.of fun l j => V (.inl l) (.inr (I j)))
      (Matrix.of fun l j => V (.inr l) (.inr (I j))) (1 : Matrix (Fin n) (Fin n) F)
    rw [Matrix.det_one, mul_one] at this
    rw [← this, ← Matrix.det_mul_row, matrix_linear_eq_lem_128]
    congr 1
    ext a b
    rw [Matrix.of_apply, Matrix.of_apply, mul_div_assoc, mul_comm]
    congr 1
    cases a <;> cases b <;> simp [φ, hV, Matrix.one_apply]
  have p0 := prod_ne_zero_iff.2 fun t (_ : t ∈ Finset.univ) => n0 t
  refine ⟨left_ne_zero_of_mul h0, φ, coreArithmeticDef_1900 ▸ mul_ne_zero p0 (right_ne_zero_of_mul h0), fun t => (div_ne_zero_iff.1 (n0 t)).2,
    ?_, fun a b => Sum.rec (fun j => linear_recurrence_eq_lem_228 j a (b j)) fun c => coreArithmeticDef_2204 c a⟩
  have a1 := sum_le_sum fun j (_ : j ∈ Finset.univ) => f2 j
  have a2 := sum_le_sum fun j (_ : j ∈ Finset.univ) => g2 j
  simp only [sum_sub_distrib, sum_neg_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at a1 a2
  rw [← mul_sum] at a2
  rw [coreArithmeticDef_1900, map_mul, map_mul, log_mul (v.ne_zero (left_ne_zero_of_mul h0)) (v.ne_zero (right_ne_zero_of_mul h0)),
    log_mul (v.ne_zero p0) (v.ne_zero (right_ne_zero_of_mul h0)), map_prod, log_prod fun t _ => v.ne_zero (n0 t),
    Fintype.sum_sum_type]
  simp only [φ, Sum.elim_inl, Sum.elim_inr]
  linarith
end

section
variable {K : Type} [Field K] [NumberField K]
theorem matrix_linear_eventually_lem_170 {ι : Type} [Finite ι] (z : ι → K) : ∀ᶠ w : FinitePlace K in cofinite, ∀ i, z i ≠ 0 → w (z i) = 1 :=
  eventually_all.2 fun i => by
    by_cases h : z i = 0
    · exact .of_forall fun _ a => absurd h a
    · exact (eventually_cofinite.2 (FinitePlace.hasFiniteMulSupport h)).mono fun _ a _ => a

def witt_subspace_eq_lem_40 (S : Finset (FinitePlace K)) : (AbsoluteValue K ℝ → ℝ) →ₗ[ℝ] ℝ :=
  ∑ v : InfinitePlace K, (v.mult : ℝ) • LinearMap.proj v.1 + ∑ w ∈ S, LinearMap.proj w.1
theorem core_arithmetic_eq_lem_12904 (S : Finset (FinitePlace K)) (f : AbsoluteValue K ℝ → ℝ) :
    witt_subspace_eq_lem_40 S f = ∑ v : InfinitePlace K, v.mult * f v.1 + ∑ w ∈ S, f w.1 := by simp [witt_subspace_eq_lem_40]

theorem log_height_eq_of_fin_place_lem_2 {ι : Type} [Finite ι] {x : ι → K} (hx : x ≠ 0) (S : Finset (FinitePlace K))
    (h : ∀ w ∉ S, ∀ i, x i ≠ 0 → w (x i) = 1) : witt_subspace_eq_lem_40 S (fun v => log (⨆ i, v (x i))) = logHeight x := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hx
  have : Nonempty ι := ⟨j⟩
  have le : ∀ v : AbsoluteValue K ℝ, v (x j) ≤ ⨆ i, v (x i) := fun v =>
    le_ciSup (f := fun i => v (x i)) (Finite.bddAbove_range _) j
  have p : ∀ v : AbsoluteValue K ℝ, (⨆ i, v (x i)) ≠ 0 := fun v => ((v.pos hj).trans_le (le v)).ne'
  rw [logHeight_eq_log_mulHeight, NumberField.mulHeight_eq hx, finprod_eq_prod_of_mulSupport_subset (s := S) _ fun w hw => by
    by_contra c
    refine hw (le_antisymm (ciSup_le fun i => ?_) ((h w c j hj).ge.trans (le w.1)))
    by_cases z : x i = 0
    · simp [z]
    · exact (h w c i z).le]
  have a : ∀ v ∈ (Finset.univ : Finset (InfinitePlace K)), (⨆ i, v (x i)) ^ v.mult ≠ 0 := fun v _ => pow_ne_zero _ (p v.1)
  have b : ∀ w ∈ S, (⨆ i, w (x i)) ≠ 0 := fun w _ => p w.1
  rw [log_mul (prod_ne_zero_iff.2 a) (prod_ne_zero_iff.2 b), log_prod a, log_prod b, core_arithmetic_eq_lem_12904]
  simp only [log_pow]; rfl

theorem log_height_eq_of_fin_place_lem (x : K) (S : Finset (FinitePlace K)) (h : ∀ w ∉ S, x ≠ 0 → w x = 1) :
    witt_subspace_eq_lem_40 S (fun v => posLog (v x)) = logHeight₁ x := by
  rw [NumberField.logHeight₁_eq, finsum_eq_sum_of_support_subset (s := S) _ fun w hw => by
    by_contra c
    by_cases z : x = 0
    · exact hw (by simp [z])
    · exact hw (by simp [h w c z]), core_arithmetic_eq_lem_12904]
  rfl
end

theorem ideal_val_iff_of_fin_place_lem_2 {K : AlgClosureLoc10} [NumberField K] (w : FinitePlace K) : ∃ O : ValuationSubring ℂ, (∀ p : K, (p : ℂ) ∈ O ↔ w p ≤ 1) ∧
    ∀ a : 𝓞 K, O.valuation ((a : K) : ℂ) < 1 ↔ a ∈ w.maximalIdeal.asIdeal := by
  obtain ⟨O, h⟩ := MatrixLinearNs2372.CoreArithmeticInjNs.artin_galois_eq_lem_3026 (algebraMap K ℂ) (w.maximalIdeal.valuation K).valuationSubring
  refine ⟨O, fun p => ?_, fun a => ?_⟩
  · change p ∈ O.comap (algebraMap K ℂ) ↔ _
    rw [h, Valuation.mem_valuationSubring_iff, ← FinitePlace.norm_embedding_eq, FinitePlace.norm_embedding']
    exact_mod_cast (WithZeroMulInt.toNNReal_le_one_iff
      (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal w.maximalIdeal)).symm
  · refine (MatrixLinearNs2372.CoreArithmeticInjNs.val_iff_lem_312 O (algebraMap K ℂ) (a : K)).symm.trans ?_
    rw [h]
    exact (Valuation.isEquiv_valuation_valuationSubring _).lt_one_iff_lt_one.symm.trans
      (w.maximalIdeal.valuation_lt_one_iff_mem (K := K) a)

theorem tac_step_26 {K : AlgClosureLoc10} [NumberField K] {ρ n : ℕ} {ν β : Type} [Fintype ν] [Fintype β] {κ : β → Type}
    [∀ b, Fintype (κ b)] (x : (Fin ρ ⊕ Fin n) ⊕ ν → K) (V : Fin ρ ⊕ Fin n → (Fin ρ ⊕ Fin n) ⊕ ν → K)
    (hV : ∀ s t, V s (.inl t) = if s = t then 1 else 0) (d : Fin ρ → ν → K) (D : Matrix (Fin ρ) (Fin ρ) K)
    (hd : ∀ i j, d i j = ∑ l, D i l * V (.inl l) (.inr j)) (X : ∀ b, κ b → K) (e : β → ℤ) (a m : ℕ)
    {schemes_curves_prop_lem_1272 : ValuationSubring ℂ → Prop} {t : ℝ} (hW : ConvexMeasureNs1494 K schemes_curves_prop_lem_1272 t) (MatrixLinearNs766 : ∀ b, X b ≠ 0)
    (h : ∀ (v : AbsoluteValue K ℝ) (s : ℝ), 0 ≤ s → (∀ p q, v (p + q) ≤ exp s * max (v p) (v q)) →
      ∃ (I : Fin ρ → ν) (matrixLinearDef_900 : Fin ρ → Bool), (Matrix.of fun i j => d i (I j)).det ≠ 0 ∧
      (∀ j, matrixLinearDef_900 j = true → x (.inr (I j)) ≠ 0 ∧ ∀ O : ValuationSubring ℂ, (∀ p : K, (p : ℂ) ∈ O ↔ v p ≤ 1) → ¬ schemes_curves_prop_lem_1272 O →
        v (x (.inr (I j))) = 1) ∧ ∑ b, e b * log (⨆ i, v (X b i)) ≤ a * (log (v (Matrix.of fun i j => d i (I j)).det) -
        ∑ j, if matrixLinearDef_900 j then log (v (x (.inr (I j)))) else 2 * posLog (v (x (.inr (I j))))) + m * s) :
    ∃ A B, (∀ w, matrix_linear_eq_lem_128 x V (A w) ≠ 0) ∧ (∀ w, matrix_linear_eq_lem_128 x V (B w) ≠ 0) ∧ ∑ b, e b * logHeight (X b) ≤
      a * (artin_galois_lt_of_sum_lem (matrix_linear_eq_lem_128 x V) (fun I s => matrixLinearDef_580 (x (I s).1) (I s).2) A B + t * Module.finrank ℚ K +
        2 * ∑ c, logHeight₁ (x (.inl (.inr c)))) + (a * (ρ + n) + m) * Module.finrank ℚ K := by
  classical
  let L : AbsoluteValue K ℝ → ℝ := ∑ b, (e b : ℝ) • (fun v => log (⨆ i, v (X b i))) -
    (a : ℝ) • ((fun v => log (⨆ _ : Unit, v D.det)) + (2 : ℝ) • ∑ c, fun v => posLog (v (x (.inl (.inr c)))))
  have key : ∀ (v : AbsoluteValue K ℝ) (s : ℝ), 0 ≤ s → (∀ p q, v (p + q) ≤ exp s * max (v p) (v q)) → D.det ≠ 0 ∧
      ∃ f, matrix_linear_eq_lem_128 x V f ≠ 0 ∧ (∀ t, matrixLinearDef_580 (x (f t).1) (f t).2 ≠ 0) ∧ L v ≤ a * log (v (matrix_linear_eq_lem_128 x V f)) + (a * (ρ + n) + m) * s ∧
      (s = 0 → ∀ O : ValuationSubring ℂ, (∀ p : K, (p : ℂ) ∈ O ↔ v p ≤ 1) → ¬ schemes_curves_prop_lem_1272 O →
        ∀ t, v (matrixLinearDef_580 (x (f t).1) (f t).2) = 1) := fun v s s0 core_arithmetic_eq_lem_15176 => by
    obtain ⟨I, matrixLinearDef_900, h0, h1, h2⟩ := h v s s0 core_arithmetic_eq_lem_15176
    obtain ⟨a1, f, a2, a3, polynomial_rings_le_lem_1128, polynomial_rings_le_lem_1056⟩ := core_arithmetic_eq_lem_236 v s0 core_arithmetic_eq_lem_15176 x V hV d D hd I matrixLinearDef_900 h0 fun j b => (h1 j b).1
    refine ⟨a1, f, a2, a3, ?_, fun b O c c' => polynomial_rings_le_lem_1056 b fun j hj => (h1 j hj).2 O c c'⟩
    have := mul_le_mul_of_nonneg_left polynomial_rings_le_lem_1128 (Nat.cast_nonneg a)
    simp only [L, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, Finset.sum_apply, smul_eq_mul, ciSup_const]
    linarith
  choose CoreArithmeticNs646 A A1 _ MatrixLinearNs2338 _ using fun v : InfinitePlace K => key v.1 1 zero_le_one fun s t => by
    have h1 := add_one_le_exp (1 : ℝ)
    have h2 := le_max_left (v.1 s) (v.1 t)
    have h3 := le_max_right (v.1 s) (v.1 t)
    nlinarith [v.1.add_le s t, v.1.nonneg s]
  choose _ B WittSubspaceNs1172 SchemesCurvesNs650 CoreArithmeticNs626 ArtinGaloisNs1758 using fun w : FinitePlace K => key w.1 0 le_rfl fun s t => by
    rw [exp_zero, one_mul]
    exact w.add_le s t
  replace CoreArithmeticNs646 := CoreArithmeticNs646 (Classical.arbitrary _)
  refine ⟨A, B, A1, WittSubspaceNs1172, ?_⟩
  have matrix_linear_eq_of_mvpoly_poly_lem_12 := eventually_cofinite.1 (((eventually_all.2 fun b => matrix_linear_eventually_lem_170 (X b)).and (matrix_linear_eventually_lem_170 fun _ : Unit => D.det)).and
    ((matrix_linear_eventually_lem_170 x).and ((matrix_linear_eventually_lem_170 (matrix_linear_eq_lem_128 x V)).and (matrix_linear_eventually_lem_170 fun k : _ × Fin 3 => matrixLinearDef_580 (x k.1) k.2))))
  have hS := fun w (hw : w ∉ matrix_linear_eq_of_mvpoly_poly_lem_12.toFinset) => not_not.1 (matrix_linear_eq_of_mvpoly_poly_lem_12.mem_toFinset.not.1 hw)
  generalize matrix_linear_eq_of_mvpoly_poly_lem_12.toFinset = S at hS
  have eL : witt_subspace_eq_lem_40 S L = ∑ b, e b * logHeight (X b) - a * (2 * ∑ c, logHeight₁ (x (.inl (.inr c)))) := by
    have := log_height_eq_of_fin_place_lem_2 (x := fun _ : Unit => D.det) (Function.ne_iff.2 ⟨(), CoreArithmeticNs646⟩) S fun w hw => (hS w hw).1.2
    rw [logHeight_eq_zero_of_subsingleton] at this
    simp only [L, map_sub, map_sum, map_smul, map_add, smul_eq_mul, this, zero_add,
      fun b => log_height_eq_of_fin_place_lem_2 (MatrixLinearNs766 b) S fun w hw => (hS w hw).1.1 b, fun c => log_height_eq_of_fin_place_lem (x c) S fun w hw => (hS w hw).2.1 c]
  have convexMeasureDef_234 := hW ((S.filter fun w => ∃ i, w (matrixLinearDef_580 (x (B w i).1) (B w i).2) ≠ 1).image (·.maximalIdeal)) fun u hu => by
    obtain ⟨w, hw, rfl⟩ := mem_image.1 hu
    obtain ⟨O, matrix_linear_le_lem_2040, polynomial_rings_le_lem_1078⟩ := ideal_val_iff_of_fin_place_lem_2 w
    obtain ⟨i, hi⟩ := (mem_filter.1 hw).2
    exact ⟨O, by_contra fun c => hi (ArtinGaloisNs1758 w rfl O matrix_linear_le_lem_2040 c i), polynomial_rings_le_lem_1078⟩
  rw [sum_image fun _ _ _ _ e => FinitePlace.maximalIdeal_injective e, sum_filter] at convexMeasureDef_234
  have hd : ∑ v : InfinitePlace K, (v.mult : ℝ) = Module.finrank ℚ K := by exact_mod_cast InfinitePlace.sum_mult_eq
  have h1 := sum_le_sum fun (v : InfinitePlace K) (_ : v ∈ Finset.univ) =>
    mul_le_mul_of_nonneg_left (MatrixLinearNs2338 v) (Nat.cast_nonneg v.mult)
  have h2 := sum_le_sum fun (w : FinitePlace K) (_ : w ∈ S) => CoreArithmeticNs626 w
  simp only [mul_one, mul_zero, add_zero, ← mul_sum] at h1 h2
  generalize (a : ℝ) * (ρ + n) + m = N at h1 ⊢
  simp only [mul_add, sum_add_distrib, ← sum_mul, hd, mul_left_comm _ (a : ℝ), ← mul_sum] at h1
  have coreArithmeticDef_570 : artin_galois_lt_of_sum_lem (matrix_linear_eq_lem_128 x V) (fun I s => matrixLinearDef_580 (x (I s).1) (I s).2) A B = ∑ v : InfinitePlace K, v.mult * log (v.1 (matrix_linear_eq_lem_128 x V (A v))) +
      (∑ w ∈ S, log (w.1 (matrix_linear_eq_lem_128 x V (B w))) - ∑ w ∈ S, if ∃ i, w (matrixLinearDef_580 (x (B w i).1) (B w i).2) ≠ 1 then
        log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) := by
    rw [artin_galois_lt_of_sum_lem, finsum_eq_sum_of_support_subset (s := S) _ fun w hw => by
      by_contra c
      refine hw ?_
      beta_reduce
      rw [(hS w c).2.2.1 _ (WittSubspaceNs1172 w), if_neg fun ⟨i, hi⟩ => hi ((hS w c).2.2.2 _ (SchemesCurvesNs650 w i)), log_one, sub_zero],
      sum_sub_distrib]
    congr!
  have h3 := mul_le_mul_of_nonneg_left convexMeasureDef_234 (Nat.cast_nonneg (α := ℝ) a)
  rw [core_arithmetic_eq_lem_12904] at eL
  rw [coreArithmeticDef_570]
  linarith

end OptimalSubvarieties.MatrixLinearNs1842.K
