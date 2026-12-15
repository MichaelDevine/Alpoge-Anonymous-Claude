import Proofs.ArtinGalois.MatrixLinearNs1896LatticeMatrixLinearLe

noncomputable section

namespace Arithmetic2.Parshin.MatrixLinearNs1896

open Module CoreArithmeticNs3662 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

variable {L Ω K F : Type} [Field L] [Field Ω] [Field K] [Field F] [Algebra L Ω] [Algebra Ω K]

def coreArithmeticDef_584 (V : ValuationSubring K) (m : WittSubspaceNs1120 K →₀ ℤ) : V.ValueGroup := m.prod fun S k => S.1.sup V.valuation ^ k

theorem val_ne_zero_lem_72 (V : ValuationSubring K) (S : WittSubspaceNs1120 K) : S.1.sup V.valuation ≠ 0 := by
  obtain ⟨s, hs, h0⟩ := S.2
  intro h
  have := Finset.le_sup (f := V.valuation) hs
  rw [h] at this
  exact h0 (by simpa using this)

theorem artin_galois_ne_zero_lem_208 (V : ValuationSubring K) (m : WittSubspaceNs1120 K →₀ ℤ) : coreArithmeticDef_584 V m ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun S _ => zpow_ne_zero _ (val_ne_zero_lem_72 V S)

theorem artin_galois_eq_lem_3892 (V : ValuationSubring K) (m m' : WittSubspaceNs1120 K →₀ ℤ) : coreArithmeticDef_584 V (m + m') = coreArithmeticDef_584 V m * coreArithmeticDef_584 V m' :=
  Finsupp.prod_add_index' (fun _ => zpow_zero _) fun S _ _ => zpow_add₀ (val_ne_zero_lem_72 V S) _ _

theorem abs_ne_zero_lem_44 (V : ValuationSubring K) (n : ℕ) (m : WittSubspaceNs1120 K →₀ ℤ) : coreArithmeticDef_584 V (n • m) = coreArithmeticDef_584 V m ^ n := by
  induction n with
  | zero => simp [coreArithmeticDef_584]
  | succ n ih => rw [succ_nsmul, artin_galois_eq_lem_3892, ih, pow_succ]

theorem artin_galois_iff_lem_14 {V : ValuationSubring K} {a b : V.ValueGroup} {n : ℕ} (hn : n ≠ 0) (h : a ^ n = b ^ n) : a = b :=
  (pow_left_inj₀ zero_le zero_le hn).mp h

theorem artin_galois_iff_lem {V : ValuationSubring K} {a b : V.ValueGroup} {n : ℕ} (hn : n ≠ 0) : a ^ n ≤ b ^ n ↔ a ≤ b :=
  pow_le_pow_iff_left₀ zero_le zero_le hn

theorem artin_galois_eq_lem_8836 {D D' : ArtinGaloisNs28 K} {V : ValuationSubring K} {u u' : K} (h : GeneralPosition D V u) (h' : GeneralPosition D' V u') :
    GeneralPosition (D + D') V (u * u') := by
  obtain ⟨n, m, hn, hm, hu⟩ := h
  obtain ⟨n', m', hn', hm', hu'⟩ := h'
  refine ⟨n * n', n' • m + n • m', Nat.mul_pos hn hn', fun S => by simp [hm, hm']; ring, ?_⟩
  change _ = coreArithmeticDef_584 V _
  change _ = coreArithmeticDef_584 V _ at hu hu'
  rw [artin_galois_eq_lem_3892, abs_ne_zero_lem_44, abs_ne_zero_lem_44, ← hu, ← hu', map_mul, mul_pow, ← pow_mul, ← pow_mul, mul_comm n' n]

theorem val_eq_lem_194 {D : ArtinGaloisNs28 K} {V : ValuationSubring K} {u u' : K} (h : GeneralPosition D V u) (h' : GeneralPosition D V u') :
    V.valuation u = V.valuation u' := by
  obtain ⟨n, m, hn, hm, hu⟩ := h
  obtain ⟨n', m', hn', hm', hu'⟩ := h'
  change _ = coreArithmeticDef_584 V _ at hu hu'
  have e : n' • m = n • m' := by
    ext S
    have : ((n' • m) S : ℚ) = (n • m') S := by simp [hm, hm']; ring
    exact_mod_cast this
  apply artin_galois_iff_lem_14 (Nat.mul_pos hn hn').ne'
  rw [pow_mul, hu, mul_comm n n', pow_mul, hu', ← abs_ne_zero_lem_44, ← abs_ne_zero_lem_44, e]

theorem artin_galois_prop_of_val_lem_40 {D : ArtinGaloisNs28 K} {V : ValuationSubring K} {u u' : K} (h : GeneralPosition D V u)
    (e : V.valuation u' = V.valuation u) : GeneralPosition D V u' := by
  obtain ⟨n, m, hn, hm, hu⟩ := h
  exact ⟨n, m, hn, hm, e ▸ hu⟩

theorem artin_galois_ne_zero_lem_104 {D : ArtinGaloisNs28 K} {V : ValuationSubring K} {u : K} (h : GeneralPosition D V u) : u ≠ 0 := by
  obtain ⟨n, m, hn, -, hu⟩ := h
  rintro rfl
  exact artin_galois_ne_zero_lem_208 V m (by rw [coreArithmeticDef_584, ← hu]; simp [hn.ne'])

variable [IsAlgClosed K]

theorem prod_eq_zero_of_coeff_lem (D : ArtinGaloisNs28 K) (V : ValuationSubring K) : ∃ u, GeneralPosition D V u := by
  induction D using Finsupp.induction_linear with
  | zero => exact ⟨1, 1, 0, one_pos, by simp, by simp⟩
  | add D D' h h' => exact ⟨_, artin_galois_eq_lem_8836 h.choose_spec h'.choose_spec⟩
  | single S q =>
    obtain ⟨a, ha⟩ := V.valuation_surjective (coreArithmeticDef_584 V (Finsupp.single S q.num))
    obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq a q.pos
    refine ⟨u, q.den, Finsupp.single S q.num, q.pos, fun T => ?_, by rw [← map_pow, hu, ha]; rfl⟩
    by_cases h : S = T
    · subst h; simp [Rat.den_mul_eq_num]
    · simp [h]

theorem prime_iff_lem_2 {D : ArtinGaloisNs28 K} {V : ValuationSubring K} {u : K} : GeneralPosition D V u ↔ V.valuation u = matrix_linear_le_lem_4 D V :=
  ⟨fun h => val_eq_lem_194 h (Classical.epsilon_spec (prod_eq_zero_of_coeff_lem D V)),
    artin_galois_prop_of_val_lem_40 (Classical.epsilon_spec (prod_eq_zero_of_coeff_lem D V))⟩

theorem val_ne_zero_lem_98 (D : ArtinGaloisNs28 K) (V : ValuationSubring K) : ∃ u : K, u ≠ 0 ∧ V.valuation u = matrix_linear_le_lem_4 D V :=
  let ⟨u, h⟩ := prod_eq_zero_of_coeff_lem D V
  ⟨u, artin_galois_ne_zero_lem_104 h, prime_iff_lem_2.mp h⟩

theorem artin_galois_ne_zero_lem_692 (D : ArtinGaloisNs28 K) (V : ValuationSubring K) : matrix_linear_le_lem_4 D V ≠ 0 := by
  obtain ⟨u, h0, h⟩ := val_ne_zero_lem_98 D V
  rw [← h]; simpa using h0

theorem artin_galois_lt_lem_786 (D : ArtinGaloisNs28 K) (V : ValuationSubring K) : 0 < matrix_linear_le_lem_4 D V := zero_lt_iff.mpr (artin_galois_ne_zero_lem_692 D V)

theorem core_arithmetic_le_lem_6606 (D D' : ArtinGaloisNs28 K) (V : ValuationSubring K) : matrix_linear_le_lem_4 (D + D') V = matrix_linear_le_lem_4 D V * matrix_linear_le_lem_4 D' V := by
  obtain ⟨u, h⟩ := prod_eq_zero_of_coeff_lem D V
  obtain ⟨u', h'⟩ := prod_eq_zero_of_coeff_lem D' V
  rw [← prime_iff_lem_2.mp (artin_galois_eq_lem_8836 h h'), map_mul, prime_iff_lem_2.mp h, prime_iff_lem_2.mp h']

theorem artin_galois_eq_lem_4268 (V : ValuationSubring K) : matrix_linear_le_lem_4 (0 : ArtinGaloisNs28 K) V = 1 := by
  have := core_arithmetic_le_lem_6606 (0 : ArtinGaloisNs28 K) 0 V
  rw [add_zero] at this
  exact (mul_eq_left₀ (artin_galois_ne_zero_lem_692 _ V)).mp this.symm

theorem artin_galois_eq_lem_1982 (D : ArtinGaloisNs28 K) (V : ValuationSubring K) : matrix_linear_le_lem_4 (-D) V = (matrix_linear_le_lem_4 D V)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← core_arithmetic_le_lem_6606, neg_add_cancel, artin_galois_eq_lem_4268])

theorem artin_galois_eq_lem_2674 (D D' : ArtinGaloisNs28 K) (V : ValuationSubring K) : matrix_linear_le_lem_4 (D - D') V = matrix_linear_le_lem_4 D V / matrix_linear_le_lem_4 D' V := by
  rw [sub_eq_add_neg, core_arithmetic_le_lem_6606, artin_galois_eq_lem_1982, div_eq_mul_inv]

theorem abs_sum_prod_mem_lem_12 (n : ℕ) (D : ArtinGaloisNs28 K) (V : ValuationSubring K) : matrix_linear_le_lem_4 ((n : ℚ) • D) V = matrix_linear_le_lem_4 D V ^ n := by
  induction n with
  | zero => simp [artin_galois_eq_lem_4268]
  | succ n ih => rw [Nat.cast_succ, add_smul, one_smul, core_arithmetic_le_lem_6606, ih, pow_succ]

theorem card_sum_prod_exists_lem {ι : Type} (s : Finset ι) (D : ι → ArtinGaloisNs28 K) (V : ValuationSubring K) :
    matrix_linear_le_lem_4 (∑ i ∈ s, D i) V = ∏ i ∈ s, matrix_linear_le_lem_4 (D i) V := by
  induction s using Finset.induction_on with
  | empty => simp [artin_galois_eq_lem_4268]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, core_arithmetic_le_lem_6606, ih]

theorem convex_measure_eventually_lem_94 {σ : Type} [Fintype σ] (M : σ → ArtinGaloisNs28 K) (α : σ →₀ ℕ) (V : ValuationSubring K) :
    matrix_linear_le_lem_4 (mono M α) V = ∏ i, matrix_linear_le_lem_4 (M i) V ^ α i := by
  simp only [mono, card_sum_prod_exists_lem, abs_sum_prod_mem_lem_12]

theorem val_eq_lem_14 (S : WittSubspaceNs1120 K) (V : ValuationSubring K) : matrix_linear_le_lem_4 (Finsupp.single S 1) V = S.1.sup V.valuation := by
  obtain ⟨a, ha⟩ := V.valuation_surjective (S.1.sup V.valuation)
  rw [← ha]
  refine (prime_iff_lem_2.mp ⟨1, Finsupp.single S 1, one_pos, fun T => ?_, by simp [ha]⟩).symm
  by_cases h : S = T
  · subst h; simp
  · simp [h]

omit [IsAlgClosed K] in
theorem tensor_liouville_eq_lem_860 {ι : Type} [Fintype ι] {s : ι → K} (h : s ≠ 0) :
    ∃ S : WittSubspaceNs1120 K, S.1 = Finset.univ.image s ∧ IsSubmoduleIffPred s = Finsupp.single S 1 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp h
  have : ∃ a ∈ Finset.univ.image s, a ≠ 0 := ⟨s i, by simp, hi⟩
  exact ⟨⟨_, this⟩, rfl, dif_pos this⟩

theorem val_eq_lem_270 {ι : Type} [Fintype ι] {s : ι → K} (h : s ≠ 0) (V : ValuationSubring K) :
    matrix_linear_le_lem_4 (IsSubmoduleIffPred s) V = Finset.univ.sup fun i => V.valuation (s i) := by
  obtain ⟨S, h1, h2⟩ := tensor_liouville_eq_lem_860 h
  rw [h2, val_eq_lem_14, h1, Finset.sup_image]; rfl

theorem val_ne_zero_lem_58 {D : ArtinGaloisNs28 K} : EffectiveForm L Ω D ↔ ∃ s : K, s ≠ 0 ∧ ∀ V, Over L Ω V → V.valuation s ≤ matrix_linear_le_lem_4 D V := by
  refine exists_congr fun s => and_congr_right fun _ => forall₂_congr fun V _ => ⟨fun h => ?_, fun h u hu => ?_⟩
  · obtain ⟨u, hu⟩ := prod_eq_zero_of_coeff_lem D V
    have := (V.valuation_le_one_iff _).mpr (h u hu)
    rwa [map_div₀, prime_iff_lem_2.mp hu, div_le_one₀ (artin_galois_lt_lem_786 D V)] at this
  · rwa [← V.valuation_le_one_iff, map_div₀, prime_iff_lem_2.mp hu, div_le_one₀ (artin_galois_lt_lem_786 D V)]

theorem artin_galois_eq_lem_9440 : EffectiveForm L Ω (0 : ArtinGaloisNs28 K) := val_ne_zero_lem_58.mpr ⟨1, one_ne_zero, fun V _ => by simp [artin_galois_eq_lem_4268]⟩

theorem artin_galois_eq_lem_3242 {D D' : ArtinGaloisNs28 K} (h : EffectiveForm L Ω D) (h' : EffectiveForm L Ω D') : EffectiveForm L Ω (D + D') := by
  obtain ⟨s, h0, hs⟩ := val_ne_zero_lem_58.mp h
  obtain ⟨s', h_deriv_hyp_28, hs'⟩ := val_ne_zero_lem_58.mp h'
  exact val_ne_zero_lem_58.mpr ⟨s * s', mul_ne_zero h0 h_deriv_hyp_28, fun V hV => by
    rw [map_mul, core_arithmetic_le_lem_6606]; exact mul_le_mul' (hs V hV) (hs' V hV)⟩

theorem artin_galois_eq_lem_7022 {q : ℚ} (hq : 0 ≤ q) {D : ArtinGaloisNs28 K} (h : EffectiveForm L Ω D) : EffectiveForm L Ω (q • D) := by
  obtain ⟨s, h0, hs⟩ := val_ne_zero_lem_58.mp h
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (s ^ q.num.toNat) q.pos
  refine val_ne_zero_lem_58.mpr ⟨u, ?_, fun V hV => ?_⟩
  · rintro rfl
    exact pow_ne_zero _ h0 (by rw [← hu]; simp [q.den_nz])
  · have e : (q.den : ℚ) • q • D = (q.num.toNat : ℚ) • D := by
      rw [smul_smul, Rat.den_mul_eq_num]
      congr 1
      exact_mod_cast (Int.toNat_of_nonneg (Rat.num_nonneg.mpr hq)).symm
    rw [← artin_galois_iff_lem q.den_nz, ← map_pow, hu, ← abs_sum_prod_mem_lem_12, e, abs_sum_prod_mem_lem_12, map_pow]
    exact pow_le_pow_left' (hs V hV) _

omit [IsAlgClosed K] in
theorem CombinatoricsGraphNs772.matrix_linear_prop_of_mvpoly_poly_lem_16 {D D' : ArtinGaloisNs28 K} (h : CombinatoricsGraphNs772 L Ω D D') : PolynomialRingsChainNs4 L Ω D D' := ⟨1, one_ne_zero, fun V hV => by simp [h V hV]⟩

omit [IsAlgClosed K] in
theorem PolynomialRingsChainNs4.rfl {D : ArtinGaloisNs28 K} : PolynomialRingsChainNs4 L Ω D D := CombinatoricsGraphNs772.matrix_linear_prop_of_mvpoly_poly_lem_16 fun _ _ => Eq.refl _

omit [IsAlgClosed K] in
theorem PolynomialRingsChainNs4.symm {D D' : ArtinGaloisNs28 K} (h : PolynomialRingsChainNs4 L Ω D D') : PolynomialRingsChainNs4 L Ω D' D := by
  obtain ⟨s, h0, hs⟩ := h
  refine ⟨s⁻¹, inv_ne_zero h0, fun V hV => ?_⟩
  rw [hs V hV, map_inv₀, inv_mul_cancel_left₀ (by simpa using h0)]

omit [IsAlgClosed K] in
theorem PolynomialRingsChainNs4.trans {D D' D'' : ArtinGaloisNs28 K} (h : PolynomialRingsChainNs4 L Ω D D') (h' : PolynomialRingsChainNs4 L Ω D' D'') : PolynomialRingsChainNs4 L Ω D D'' := by
  obtain ⟨s, h0, hs⟩ := h
  obtain ⟨s', h_deriv_hyp_28, hs'⟩ := h'
  exact ⟨s * s', mul_ne_zero h0 h_deriv_hyp_28, fun V hV => by rw [hs V hV, hs' V hV, map_mul, mul_assoc]⟩

theorem PolynomialRingsChainNs4.add {D D' E E' : ArtinGaloisNs28 K} (h : PolynomialRingsChainNs4 L Ω D D') (h' : PolynomialRingsChainNs4 L Ω E E') : PolynomialRingsChainNs4 L Ω (D + E) (D' + E') := by
  obtain ⟨s, h0, hs⟩ := h
  obtain ⟨s', h_deriv_hyp_28, hs'⟩ := h'
  exact ⟨s * s', mul_ne_zero h0 h_deriv_hyp_28, fun V hV => by
    rw [core_arithmetic_le_lem_6606, core_arithmetic_le_lem_6606, hs V hV, hs' V hV, map_mul, mul_mul_mul_comm]⟩

theorem PolynomialRingsChainNs4.mvpoly_poly_eq_lem_14 {D D' : ArtinGaloisNs28 K} (h : PolynomialRingsChainNs4 L Ω D D') : PolynomialRingsChainNs4 L Ω (-D) (-D') := by
  have := h.symm.add (PolynomialRingsChainNs4.rfl (D := -D - D'))
  convert this using 1 <;> abel

theorem PolynomialRingsChainNs4.core_arithmetic_prop_lem_12 {D D' E E' : ArtinGaloisNs28 K} (h : PolynomialRingsChainNs4 L Ω D D') (h' : PolynomialRingsChainNs4 L Ω E E') : PolynomialRingsChainNs4 L Ω (D - E) (D' - E') := by
  simpa only [sub_eq_add_neg] using h.add h'.mvpoly_poly_eq_lem_14

theorem PolynomialRingsChainNs4.core_arithmetic_prop_lem_8 {ι : Type} (s : Finset ι) {D D' : ι → ArtinGaloisNs28 K} (h : ∀ i ∈ s, PolynomialRingsChainNs4 L Ω (D i) (D' i)) :
    PolynomialRingsChainNs4 L Ω (∑ i ∈ s, D i) (∑ i ∈ s, D' i) := by
  induction s using Finset.induction_on with
  | empty => simpa using PolynomialRingsChainNs4.rfl
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))

theorem PolynomialRingsChainNs4.artin_galois_eq_lem_2630 {D D' : ArtinGaloisNs28 K} (h : PolynomialRingsChainNs4 L Ω D D') (h' : EffectiveForm L Ω D') : EffectiveForm L Ω D := by
  obtain ⟨s, h0, hs⟩ := h
  obtain ⟨s', h_deriv_hyp_28, hs'⟩ := val_ne_zero_lem_58.mp h'
  exact val_ne_zero_lem_58.mpr ⟨s * s', mul_ne_zero h0 h_deriv_hyp_28, fun V hV => by
    rw [hs V hV, map_mul]; exact mul_le_mul' le_rfl (hs' V hV)⟩

theorem PolynomialRingsChainNs4.artin_galois_prop_lem_2146 {D D' : ArtinGaloisNs28 K} (h : PolynomialRingsChainNs4 L Ω D D') : EffectiveForm L Ω (D - D') :=
  (h.core_arithmetic_prop_lem_12 PolynomialRingsChainNs4.rfl).artin_galois_eq_lem_2630 (by simpa using artin_galois_eq_lem_9440)

variable {t : Ω} {x : K} {B : ArtinGaloisNs28 K →ₗ[ℚ] ArtinGaloisNs28 K →ₗ[ℚ] ℝ}

theorem PolynomialRingsChainNs4.right (hB : ArtinGaloisStruct472 L t x B) {D D' : ArtinGaloisNs28 K} (h : PolynomialRingsChainNs4 L Ω D D') (E : ArtinGaloisNs28 K) : B E D = B E D' := by
  induction E using Finsupp.induction_linear with
  | zero => simp
  | add E E' a b => simp [a, b]
  | single S q =>
    have h1 := hB.core_arithmetic_eq_lem_8186 S _ h.artin_galois_prop_lem_2146
    have h2 := hB.core_arithmetic_eq_lem_8186 S _ h.symm.artin_galois_prop_lem_2146
    rw [map_sub] at h1 h2
    rw [← Finsupp.smul_single_one, map_smul, LinearMap.smul_apply, LinearMap.smul_apply]
    congr 1; linarith

theorem PolynomialRingsChainNs4.both (hB : ArtinGaloisStruct472 L t x B) {D D' E E' : ArtinGaloisNs28 K} (h : PolynomialRingsChainNs4 L Ω D D') (h' : PolynomialRingsChainNs4 L Ω E E') :
    B D E = B D' E' := by
  rw [h'.right hB, hB.symm, h.right hB, hB.symm]

end Arithmetic2.Parshin.MatrixLinearNs1896
