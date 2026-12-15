import Proofs.AbelianHeights.WittSubspaceNs66SumEqZero

noncomputable section
namespace Arithmetic2.WittSubspaceNs66
open NumberField IsDedekindDomain Height Module WithZero IntermediateField Arithmetic2.LevelSeven Arithmetic2.LevelSeven.Field ArtinGaloisNs780
open Arithmetic2.LevelSeven.Field.WittSubspaceNs1092

section
variable {M : Type} [Field M] [NumberField M] {x y : M}

theorem log_height_finrank_le_lem_2 (x y : M) : logHeight₁ (x + y) ≤ logHeight₁ x + logHeight₁ y + finrank ℚ M := by
  have := logHeight₁_add_le x y
  rw [totalWeight_eq_finrank] at this
  nlinarith [Real.log_two_lt_d9, (Nat.cast_nonneg (finrank ℚ M) : (0 : ℝ) ≤ _)]

theorem log_height_finrank_abs_le_lem (n : ℕ) : logHeight₁ (n : M) ≤ n * finrank ℚ M := by
  induction n with
  | zero => simp
  | succ n ih => have := log_height_finrank_le_lem_2 (n : M) 1; rw [logHeight₁_one] at this; push_cast; linarith

theorem log_height_finrank_le_lem_28 (n : ℕ) [n.AtLeastTwo] : logHeight₁ (ofNat(n) : M) ≤ ofNat(n) * finrank ℚ M := log_height_finrank_abs_le_lem n

theorem log_height_finrank_le_lem_8 {a b : M} (e : x ^ 2 = a * x + -b) : logHeight₁ x ≤ logHeight₁ a + logHeight₁ b + finrank ℚ M := by
  have := log_height_finrank_le_lem_2 (a * x) (-b)
  rw [← e, logHeight₁_pow, logHeight₁_neg] at this
  push_cast at this
  linarith [logHeight₁_mul_le a x]

theorem log_height_sum_le_lem_4 (t : Fin 4 → M) : logHeight t ≤ ∑ j, logHeight₁ (t j) := by
  have k : ∀ j, logHeight (![t j, 1] ∘ fun i => if i = j then 0 else 1) ≤ logHeight₁ (t j) := fun j =>
    (logHeight_comp_le _ _).trans_eq (logHeight₁_eq_logHeight _).symm
  refine (congrArg logHeight (funext fun i => ?_)).trans_le (((logHeight_mul_le _ _).trans (add_le_add
    ((logHeight_mul_le _ _).trans (add_le_add ((logHeight_mul_le _ _).trans (add_le_add (k 0) (k 1))) (k 2)))
    (k 3))).trans_eq (Fin.sum_univ_four fun j => logHeight₁ (t j)).symm)
  fin_cases i <;> simp

theorem log_height_finrank_le_lem_76 (x y : M) (j : Fin 4) :
    logHeight₁ (wittSubspaceDef_646 x y j) ≤ 4 * (logHeight₁ x + logHeight₁ y) + 4 * finrank ℚ M := by
  have a0 := log_height_finrank_le_lem_28 (M := M) 2
  have a1 := log_height_finrank_le_lem_2 x 1
  have a2 := logHeight₁_mul_le (2 * x ^ 4) (y ^ 2)
  have a3 := logHeight₁_mul_le 2 (x ^ 4)
  have polynomial_rings_le_lem_1128 := logHeight₁_mul_le 2 (y ^ 2)
  have polynomial_rings_le_lem_1056 := logHeight₁_mul_le (y ^ 4) ((x + 1) ^ 4)
  have := zero_le_logHeight₁ x
  have := zero_le_logHeight₁ y
  have := zero_le_logHeight₁ (2 : M)
  simp only [logHeight₁_pow, logHeight₁_one, Nat.cast_ofNat] at a1 a2 a3 polynomial_rings_le_lem_1128 polynomial_rings_le_lem_1056
  fin_cases j <;> simp [wittSubspaceDef_646, logHeight₁_pow, logHeight₁_neg] <;> linarith

theorem log_height_finrank_le_lem_32 (hx : x ≠ 0) (hy : y ≠ 0) (g : polynomialRingsDef_1168 x y) : logHeight₁ y ≤ 3 * logHeight₁ x + 8 * finrank ℚ M ∧
    logHeight₁ x + logHeight₁ y ≤ 2 * logHeight₁ (2 * x / (x + 1) ^ 2) + 10 * finrank ℚ M := by
  unfold polynomialRingsDef_1168 at g
  have x1 : x + 1 ≠ 0 := fun z => by simp [z, hx, hy] at g
  have a0 := log_height_finrank_le_lem_28 (M := M) 2
  have a1 := log_height_finrank_le_lem_8 (x := y) (a := 2 * x / (x + 1) ^ 2 + -2) (b := 1) (by field_simp; linear_combination g)
  have a2 := log_height_finrank_le_lem_8 (x := x) (a := 2 * (2 * x / (x + 1) ^ 2)⁻¹ + -2) (b := 1) (by field_simp; ring)
  have a3 := log_height_finrank_le_lem_2 (2 * x / (x + 1) ^ 2) (-2)
  have polynomial_rings_le_lem_1128 := log_height_finrank_le_lem_2 (2 * (2 * x / (x + 1) ^ 2)⁻¹) (-2)
  have polynomial_rings_le_lem_1056 := logHeight₁_mul_le 2 (2 * x / (x + 1) ^ 2)⁻¹
  have polynomial_rings_exists_lem_148 := logHeight₁_mul_le (2 * x) ((x + 1) ^ 2)⁻¹
  have a7 := log_height_finrank_le_lem_2 x 1
  simp only [logHeight₁_pow, logHeight₁_one, logHeight₁_neg, logHeight₁_inv, Nat.cast_ofNat] at a1 a2 a3 polynomial_rings_le_lem_1128 polynomial_rings_exists_lem_148 a7
  rw [logHeight₁_inv] at polynomial_rings_le_lem_1056
  rw [← div_eq_mul_inv] at polynomial_rings_exists_lem_148
  constructor <;> linarith [logHeight₁_mul_le 2 x]

theorem log_height_finrank_le_lem_4 (hx : x ≠ 0) (hy : y ≠ 0) (g : polynomialRingsDef_1168 x y) (h : Lw (2 * x / (x + 1) ^ 2) = 0 ∨ x ^ 8 = 1 ∨ y ^ 8 = 1) :
    logHeight₁ x + logHeight₁ y ≤ 36 * finrank ℚ M := by
  have u : ∀ z : M, z ^ 8 = 1 → logHeight₁ z = 0 := fun z e => by simpa [logHeight₁_pow] using congrArg logHeight₁ e
  have a0 := log_height_finrank_le_lem_28 (M := M) 2
  have := zero_le_logHeight₁ (2 : M)
  obtain ⟨a1, a2⟩ := log_height_finrank_le_lem_32 hx hy g
  rcases h with h | h | h
  · generalize 2 * x / (x + 1) ^ 2 = w at h a2
    simp only [Lw, mul_eq_zero] at h
    rcases h with (h | h) | h
    · have := log_height_finrank_le_lem_8 (x := w) (a := 0) (b := 2) (by linear_combination h)
      rw [logHeight₁_zero] at this; linarith
    · linarith [log_height_finrank_le_lem_8 (x := w) (a := 4) (b := 8) (by linear_combination h), log_height_finrank_le_lem_28 (M := M) 4, log_height_finrank_le_lem_28 (M := M) 8]
    · have := log_height_finrank_le_lem_8 (x := w) (a := 1) (b := 2⁻¹) (by linear_combination h / 2)
      rw [logHeight₁_one, logHeight₁_inv] at this; linarith
  · linarith [u x h]
  · linarith [u y h, (log_height_finrank_le_lem_32 hy hx (witt_subspace_exists_lem_150 x y g)).1]
end

variable {F : Type} [Field F] [NumberField F] {S : Set (HeightOneSpectrum (𝓞 F))} (hS : S.Finite)
include hS

theorem prime_spectrum_log_height_finrank_le_lem {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) (hG : polynomialRingsDef_1168 x y) (hg : 2 * x ^ 2 + 3 * x + 2 ≠ 0)
    (h_dvd_hyp_98 : IsValPrimeSpectrumNePred2 S (wittSubspaceDef_646 x y)) : (count_2 fun v : HeightOneSpectrum (𝓞 F) => 1 < v.valuation F x ∨
      v.valuation F (x * (2 * x ^ 2 + 3 * x + 2)) < 1) ≤ 7 / 4 * logHeight₁ x + count_2 (· ∈ S) + 18 * finrank ℚ F := by
  have hI : logHeight₁ (2 * x ^ 2 + 3 * x + 2) ≤ 2 * logHeight₁ x + 32 * finrank ℚ F := by
    have a1 := logHeight₁_mul_le ((4 * x + 3) ^ 2 + 7) 8⁻¹
    have a2 := log_height_finrank_le_lem_2 ((4 * x + 3) ^ 2) 7
    rw [logHeight₁_inv, show ((4 * x + 3) ^ 2 + 7) * 8⁻¹ = 2 * x ^ 2 + 3 * x + 2 by ring] at a1
    rw [logHeight₁_pow, Nat.cast_ofNat] at a2
    linarith [log_height_finrank_le_lem_2 (4 * x) 3, logHeight₁_mul_le 4 x, log_height_finrank_le_lem_28 (M := F) 3, log_height_finrank_le_lem_28 (M := F) 4, log_height_finrank_le_lem_28 (M := F) 7,
      log_height_finrank_le_lem_28 (M := F) 8]
  have f2 := prime_spectrum_val_abs_ne_lem_2 (2 : F) two_ne_zero
  have c1 := witt_subspace_le_of_prime_spectrum_abs_lem_2 (· ∈ S) _ hS f2
  have c2 := (log_height_le_of_prime_spectrum_val_lem (2 : F) 1 (fun v => v.valuation F 2 ≠ 1) two_ne_zero fun v h => by
    obtain ⟨k, hk⟩ := val_eq_of_prime_spectrum_lem_38 v (two_ne_zero (α := F))
    have : v.valuation F 2 < 1 := lt_of_le_of_ne (v.valuation_le_one (K := F) 2) h
    rw [hk, ← exp_zero, exp_lt_exp] at this
    rw [hk, exp_le_exp]; omega).trans (log_height_finrank_le_lem_28 2)
  have h_step_hyp_352 : {v | v ∈ S ∨ v.valuation F 2 ≠ 1}.Finite := hS.union f2
  rw [Nat.cast_one, one_mul] at c2
  obtain ⟨A, hA, c1⟩ : ∃ A : HeightOneSpectrum (𝓞 F) → Prop, (∀ v, A v ↔ (v ∈ S ∨ v.valuation F 2 ≠ 1)) ∧
      count_2 A ≤ _ := ⟨_, fun v => Iff.rfl, c1⟩
  replace h_step_hyp_352 : {v | A v}.Finite := h_step_hyp_352.subset fun v core_arithmetic_eq_lem_15176 => (hA v).1 core_arithmetic_eq_lem_15176
  have hoff : ∀ v, ¬ A v → v ∉ S ∧ v.valuation F 2 = 1 := fun v core_arithmetic_eq_lem_15176 => by
    rw [hA, not_or, not_not] at core_arithmetic_eq_lem_15176; exact core_arithmetic_eq_lem_15176
  obtain ⟨Z, IsConvexMeasureExistsPred82⟩ : ∃ Z : HeightOneSpectrum (𝓞 F) → Prop,
      ∀ v, Z v ↔ (¬ A v ∧ v.valuation F x < 1) := ⟨_, fun v => Iff.rfl⟩
  obtain ⟨Pl, hPl⟩ : ∃ Pl : HeightOneSpectrum (𝓞 F) → Prop,
      ∀ v, Pl v ↔ (¬ A v ∧ 1 < v.valuation F x) := ⟨_, fun v => Iff.rfl⟩
  obtain ⟨CombinatoricsGraphNs1094, h_step_hyp_8710⟩ : ∃ CombinatoricsGraphNs1094 : HeightOneSpectrum (𝓞 F) → Prop,
      ∀ v, CombinatoricsGraphNs1094 v ↔ (¬ A v ∧ v.valuation F (2 * x ^ 2 + 3 * x + 2) < 1) := ⟨_, fun v => Iff.rfl⟩
  have h_le_hyp_776 : ∀ v, Z v → v.valuation F x ≤ WithZero.exp (-((4 : ℕ) : ℤ)) := by
    intro v core_arithmetic_eq_lem_15176
    obtain ⟨h_det_lt_hyp_2, hlt⟩ := (IsConvexMeasureExistsPred82 v).1 core_arithmetic_eq_lem_15176
    obtain ⟨h_mem_hyp_2832, h2⟩ := hoff v h_det_lt_hyp_2
    obtain ⟨m, hm, hxm, h_val_hyp_110⟩ := (val_exists_of_prime_spectrum_lem_4 v x y hx hy hG h2 hg).1 hlt
    have hm1 : m ≠ 1 := by
      rintro rfl
      simp only [Nat.cast_one, mul_one] at h_val_hyp_110
      exact h_dvd_hyp_98 v h_mem_hyp_2832 h_val_hyp_110
    rw [hxm, WithZero.exp_le_exp]
    omega
  have hPb : ∀ v, Pl v → v.valuation F x⁻¹ ≤ WithZero.exp (-((2 : ℕ) : ℤ)) := by
    intro v core_arithmetic_eq_lem_15176
    obtain ⟨h_det_lt_hyp_2, hlt⟩ := (hPl v).1 core_arithmetic_eq_lem_15176
    obtain ⟨h_mem_hyp_2832, h2⟩ := hoff v h_det_lt_hyp_2
    obtain ⟨m, hm, hxm⟩ := (val_exists_of_prime_spectrum_lem_4 v x y hx hy hG h2 hg).2.1 hlt
    rw [map_inv₀, hxm, ← WithZero.exp_neg, WithZero.exp_le_exp]
    omega
  have h_eq_hyp_696 : ∀ v, CombinatoricsGraphNs1094 v → v.valuation F (2 * x ^ 2 + 3 * x + 2) ≤ WithZero.exp (-((2 : ℕ) : ℤ)) := by
    intro v core_arithmetic_eq_lem_15176
    obtain ⟨h_det_lt_hyp_2, hlt⟩ := (h_step_hyp_8710 v).1 core_arithmetic_eq_lem_15176
    obtain ⟨h_mem_hyp_2832, h2⟩ := hoff v h_det_lt_hyp_2
    obtain ⟨m, hm, hgm⟩ := (val_exists_of_prime_spectrum_lem_4 v x y hx hy hG h2 hg).2.2 hlt
    rw [hgm, WithZero.exp_le_exp]
    omega
  have h_eq_hyp_2230 := log_height_le_of_prime_spectrum_val_lem x 4 Z hx h_le_hyp_776
  have h_step_hyp_54798 := log_height_le_of_prime_spectrum_val_lem x⁻¹ 2 Pl (inv_ne_zero hx) hPb
  have polyCoeffSumDef_2 := log_height_le_of_prime_spectrum_val_lem _ 2 CombinatoricsGraphNs1094 hg h_eq_hyp_696
  rw [logHeight₁_inv] at h_step_hyp_54798
  have hxf := prime_spectrum_val_abs_ne_lem_2 x hx
  have h_step_hyp_11460 : {v | Z v}.Finite := hxf.subset fun v core_arithmetic_eq_lem_15176 => ne_of_lt ((IsConvexMeasureExistsPred82 v).1 core_arithmetic_eq_lem_15176).2
  have hPf : {v | Pl v}.Finite := hxf.subset fun v core_arithmetic_eq_lem_15176 => ne_of_gt ((hPl v).1 core_arithmetic_eq_lem_15176).2
  have hGf : {v | CombinatoricsGraphNs1094 v}.Finite :=
    (prime_spectrum_val_abs_ne_lem_2 _ hg).subset fun v core_arithmetic_eq_lem_15176 => ne_of_lt ((h_step_hyp_8710 v).1 core_arithmetic_eq_lem_15176).2
  have h_abs_eq_hyp_20 : {v | Pl v ∨ CombinatoricsGraphNs1094 v}.Finite := (hPf.union hGf).subset fun v core_arithmetic_eq_lem_15176 => core_arithmetic_eq_lem_15176
  have h_abs_eq_hyp_24 : {v | Z v ∨ (Pl v ∨ CombinatoricsGraphNs1094 v)}.Finite := (h_step_hyp_11460.union h_abs_eq_hyp_20).subset fun v core_arithmetic_eq_lem_15176 => core_arithmetic_eq_lem_15176
  have h_abs_eq_hyp_22 : {v | A v ∨ (Z v ∨ (Pl v ∨ CombinatoricsGraphNs1094 v))}.Finite := (h_step_hyp_352.union h_abs_eq_hyp_24).subset fun v core_arithmetic_eq_lem_15176 => core_arithmetic_eq_lem_15176
  have hcov : ∀ v, (1 < v.valuation F x ∨ v.valuation F (x * (2 * x ^ 2 + 3 * x + 2)) < 1) →
      A v ∨ (Z v ∨ (Pl v ∨ CombinatoricsGraphNs1094 v)) := by
    intro v core_arithmetic_eq_lem_15176
    by_cases h_det_lt_hyp_2 : A v
    · exact Or.inl h_det_lt_hyp_2
    right
    rcases core_arithmetic_eq_lem_15176 with h | h
    · exact Or.inr (Or.inl ((hPl v).2 ⟨h_det_lt_hyp_2, h⟩))
    · rw [Valuation.map_mul] at h
      by_cases hx1 : v.valuation F x < 1
      · exact Or.inl ((IsConvexMeasureExistsPred82 v).2 ⟨h_det_lt_hyp_2, hx1⟩)
      · refine Or.inr (Or.inr ((h_step_hyp_8710 v).2 ⟨h_det_lt_hyp_2, ?_⟩))
        by_contra hg1
        push Not at hx1 hg1
        have : (1 : WithZero (Multiplicative ℤ)) ≤ _ :=
          (one_mul (1 : WithZero (Multiplicative ℤ))).symm.le.trans (mul_le_mul' hx1 hg1)
        exact absurd h (not_lt.2 this)
  have h1 := witt_subspace_le_of_prime_spectrum_abs_lem _ _ h_abs_eq_hyp_22 hcov
  have h2 := witt_subspace_le_of_prime_spectrum_abs_lem_2 A _ h_step_hyp_352 h_abs_eq_hyp_24
  have h3 := witt_subspace_le_of_prime_spectrum_abs_lem_2 Z _ h_step_hyp_11460 h_abs_eq_hyp_20
  have h4 := witt_subspace_le_of_prime_spectrum_abs_lem_2 Pl CombinatoricsGraphNs1094 hPf hGf
  push_cast at h_eq_hyp_2230 h_step_hyp_54798 polyCoeffSumDef_2
  linarith

theorem log_height_discr_le_of_val_lem {A : ℕ → ℕ → ℕ → ℕ → ℕ} (hA : IsSeparableCoeffNatDegLePred6 A) {s : Fin 4 → F} (i : Fin 4) (s0 : ∀ j, s j ≠ 0)
    (hY : IsPolynomialRingsEqPred1046 fun j => algebraMap F (AlgebraicClosure F) (s j))
    (h_dvd_hyp_98 : ∀ v ∉ S, v.valuation F (s i) ≠ exp (-8 : ℤ) * Finset.univ.sup fun j => v.valuation F (s j)) :
    logHeight s ≤ 512 * count_2 (· ∈ S) +
      (finrank ℚ F * (84 ^ 2 * A 3 3 (finrank ℚ F) 8 + 84 ^ 3) : ℕ) * (1 + Real.log |(discr F : ℝ)|) := by
  have d0 : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.2 finrank_pos
  have h_eq_hyp_7516 : 0 ≤ Real.log |(discr F : ℝ)| := by rw [Real.log_abs]; exact Real.log_intCast_nonneg _
  have c0 : 0 ≤ count_2 (· ∈ S) := finsum_nonneg fun _ => finsum_nonneg fun _ => Real.log_natCast_nonneg _
  have p1 : 0 ≤ finrank ℚ F * (A 3 3 (finrank ℚ F) 8 * (1 + Real.log |(discr F : ℝ)|)) := by positivity
  have p2 := mul_nonneg d0.le h_eq_hyp_7516
  push_cast
  obtain ⟨σ, X, Y, l, hX, h_mem_hyp_2608, hl, hG, hs⟩ := witt_subspace_exists_lem_128 _ _ (fun j => (map_ne_zero _).2 (s0 j)) hY
  by_cases e : Lw (2 * X / (X + 1) ^ 2) = 0 ∨ X ^ 8 = 1 ∨ Y ^ 8 = 1
  · have := finiteDimensional_adjoin_pair (Algebra.IsIntegral.isIntegral (R := F) X) (Algebra.IsIntegral.isIntegral Y)
    have := NumberField.of_module_finite F F⟮X, Y⟯
    have m : X ∈ F⟮X, Y⟯ ∧ Y ∈ F⟮X, Y⟯ := ⟨subset_adjoin _ _ (by simp), subset_adjoin _ _ (by simp)⟩
    generalize F⟮X, Y⟯ = M at *
    lift X to M using m.1
    lift Y to M using m.2
    have b := log_height_finrank_le_lem_4 (x := X) (y := Y) (by simpa using hX) (by simpa using h_mem_hyp_2608) (Subtype.ext hG)
      (e.imp Subtype.ext (Or.imp Subtype.ext Subtype.ext))
    have r : ∀ j, logHeight₁ (((s (σ 0))⁻¹ • s ∘ σ) j) ≤ 296 * finrank ℚ F := fun j => by
      have o : ∀ j, ((wittSubspaceDef_646 X Y j : M) : AlgebraicClosure F) = wittSubspaceDef_646 (X : AlgebraicClosure F) Y j := fun j => by
        fin_cases j <;> rfl
      have u := discr_finrank_log_exists_lem F M (algebraMap F M) ((s (σ 0))⁻¹ * s (σ j))
      rw [show algebraMap F M ((s (σ 0))⁻¹ * s (σ j)) = (wittSubspaceDef_646 X Y 0)⁻¹ * wittSubspaceDef_646 X Y j from Subtype.ext (by
        show algebraMap F _ _ = ((wittSubspaceDef_646 X Y 0 : M) : AlgebraicClosure F)⁻¹ * (wittSubspaceDef_646 X Y j : M)
        rw [map_mul, map_inv₀, hs, hs, o, o, mul_inv, mul_mul_mul_comm, inv_mul_cancel₀ hl, one_mul])] at u
      have a := logHeight₁_mul_le (wittSubspaceDef_646 X Y 0)⁻¹ (wittSubspaceDef_646 X Y j)
      rw [logHeight₁_inv] at a
      refine (div_le_iff₀ d0).1 (u.symm.trans_le ((div_le_iff₀ (Nat.cast_pos.2 finrank_pos)).2 ?_))
      linarith [log_height_finrank_le_lem_76 X Y 0, log_height_finrank_le_lem_76 X Y j]
    have t := log_height_sum_le_lem_4 ((s (σ 0))⁻¹ • s ∘ σ)
    rw [logHeight_smul_eq_logHeight _ (inv_ne_zero (s0 _)), logHeight_comp_equiv, Fin.sum_univ_four] at t
    linarith [r 0, r 1, r 2, r 3]
  rw [not_or, not_or] at e
  have hF := fun j => (⟨s (σ j), hs j⟩ : l * wittSubspaceDef_646 X Y j ∈ Set.range (algebraMap F (AlgebraicClosure F)))
  obtain ⟨hx, hy⟩ := witt_subspace_mem_lem_632 _ X Y l hX h_mem_hyp_2608 hl hG hF ((witt_subspace_eq_zero_lem_234 _ X Y l hX h_mem_hyp_2608 hl hG hF).resolve_right e.1)
  obtain ⟨x, rfl⟩ := hx.resolve_right e.2.1
  obtain ⟨y, rfl⟩ := hy.resolve_right e.2.2
  obtain ⟨π, c, x, y, hπ, hc, hx, hy, g, e'⟩ := witt_subspace_exists_lem_96 _ s σ x y l (ne_zero_of_map hX) (ne_zero_of_map h_mem_hyp_2608) hl
    hG hs i
  have t := log_height_sum_le_lem_4 (wittSubspaceDef_646 x y)
  rw [← logHeight_smul_eq_logHeight _ hc, show c • wittSubspaceDef_646 x y = s ∘ π from funext fun j => (e' j).symm,
    logHeight_comp_equiv, Fin.sum_univ_four] at t
  have b : logHeight₁ x ≤ 8 * (count_2 (· ∈ S) + 18 * finrank ℚ F +
      finrank ℚ F * (A 3 3 (finrank ℚ F) 8 * (1 + Real.log |(discr F : ℝ)|))) := by
    by_cases q : 2 * x ^ 2 + 3 * x + 2 = 0
    · have a1 := log_height_finrank_le_lem_8 (x := x) (a := -(3 * 2⁻¹)) (b := 1) (by linear_combination q / 2)
      have a2 := logHeight₁_mul_le (3 : F) 2⁻¹
      rw [logHeight₁_neg, logHeight₁_one] at a1
      rw [logHeight₁_inv] at a2
      linarith [log_height_finrank_le_lem_28 (M := F) 2, log_height_finrank_le_lem_28 (M := F) 3]
    have h1 := prime_spectrum_log_height_finrank_le_lem hS hx hy g q (witt_subspace_prop_of_prime_spectrum_val_lem_2 S s π c x y i hπ hc e' h_dvd_hyp_98)
    have h2 := mul_le_mul_of_nonneg_right (hA _ poly_separable_coeff_le_lem 3 _ 8 poly_coeff_abs_le_lem_2 F rfl x
      (by rw [poly_eq_lem_72]; exact mul_ne_zero hx q)) d0.le
    rw [← Polynomial.natDegree_map_eq_of_injective (Int.castRingHom ℚ).injective_int polyDef_62,
      poly_separable_nat_deg_eq_lem, poly_eq_lem_72, ht, mul_assoc, div_mul_cancel₀ _ d0.ne', add_mul,
      div_mul_cancel₀ _ d0.ne', show ((3 : ℕ) : ℝ) - 1 - 1 / (((8 : ℕ) : ℝ) + 1) = 17 / 9 by norm_num] at h2
    linarith
  linarith [log_height_finrank_le_lem_76 x y 0, log_height_finrank_le_lem_76 x y 1, log_height_finrank_le_lem_76 x y 2, log_height_finrank_le_lem_76 x y 3, (log_height_finrank_le_lem_32 hx hy g).1]

open Arithmetic2.V.EffectiveForm Corollaries VojtaEffective.Closed2 LevelSeven.ExplicitInequalities in
theorem log_height_discr_le_of_val_lem_4 {s : Fin 4 → F} (p : IsPolynomialRingsPropPred2 s) (i : Fin 4) (h : ∀ v ∉ S, ∀ k,
      (∀ j, v.valuation F (s j) ≤ v.valuation F (s k)) → v.valuation F (s i / s k) ≠ exp (-8 : ℤ) ∧
        ∀ j, v.valuation F (s j / s k) = 1 ∨ v.valuation F (s j / s k) ≤ exp (-7 : ℤ)) :
    logHeight s ≤ ack 13 28 * count_2 (· ∈ S) + ack 13 (finrank ℚ F + 28) * (1 + Real.log |(discr F : ℝ)|) := by
  have h7 : IsPrimeSpectrumValExistsPred4 s ≤ count_2 (· ∈ S) := witt_subspace_le_of_prime_spectrum_abs_lem _ _ hS fun v ⟨j, k, h1, h2, h3⟩ =>
    by_contra fun z => ((h v z k h1).2 j).elim h2.ne h3.not_ge
  have h_dvd_hyp_98 : ∀ v ∉ S, v.valuation F (s i) ≠ exp (-8 : ℤ) * Finset.univ.sup fun j => v.valuation F (s j) :=
    fun v core_arithmetic_eq_lem_15176 e => by
      obtain ⟨k, -, mvpolyPolyDef_862⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun j => v.valuation F (s j)
      refine (h v core_arithmetic_eq_lem_15176 k fun j => (Finset.le_sup (Finset.mem_univ j)).trans_eq mvpolyPolyDef_862).1 ?_
      rwa [map_div₀, div_eq_iff ((Valuation.ne_zero_iff _).2 (p.2.1 k)), ← mvpolyPolyDef_862]
  refine (log_height_discr_finrank_le_lem F s p).elim (fun y => (log_height_discr_le_of_val_lem hS (witt_subspace_eq_lem_2828 (core_arithmetic_prop_lem_520 core_arithmetic_eq_lem_18324)) i p.2.1 y h_dvd_hyp_98).trans
    (add_le_add (mul_le_mul_of_nonneg_right (Nat.ofNat_le_cast.2 ((show 512 ≤ 8 ^ 8 by norm_num).trans
      ((core_arithmetic_le_lem_4970 6 le_rfl le_rfl).2.2.trans (ack_mono_right 13 (by norm_num)))))
      (finsum_nonneg fun _ => finsum_nonneg fun _ => Real.log_natCast_nonneg _)) (mul_le_mul_of_nonneg_right
        (Nat.cast_le.2 ?_) (add_nonneg zero_le_one (by rw [Real.log_abs]; exact Real.log_intCast_nonneg _)))))
    fun b => b.trans (by gcongr)
  generalize finrank ℚ F = d
  have k : ∀ x, x = ack 12 (d + 8) → 84 ≤ x → d ≤ x →
      d * (84 ^ 2 * coreArithmeticDef_2808 linearRecurrenceDef_98 linearRecurrenceDef_146 E.PolynomialRingsNs498 3 3 d 8 + 84 ^ 3) ≤ ack 13 (d + 28) := fun x e hx hd => by
    have c : ∀ e < x, ∀ n ≤ x, Le 5 11 x (coreArithmeticDef_2808 linearRecurrenceDef_98 linearRecurrenceDef_146 E.PolynomialRingsNs498 e e d n) := fun e he n hn => by
      obtain ⟨a, b⟩ := core_arithmetic_le_lem_1556 (show 4 ≤ x by omega) e 0 e (e + 1) n ⟨he.le⟩ ⟨he⟩ ⟨hn⟩
      have a : Le 5 5 x (linearRecurrenceDef_98 e e n) := .core_arithmetic_le_lem_54 (a.le.trans (abs_le_lem_244 _ _ _)) (by omega) (by tac_step_30)
      have b : Le 5 5 x (linearRecurrenceDef_146 e e n) := .core_arithmetic_le_lem_54 (b.le.trans (abs_le_lem_244 _ _ _)) (by omega) (by tac_step_30)
      have c : Le 5 10 x (E.PolynomialRingsNs498 d (linearRecurrenceDef_98 e e n)) :=
        .core_arithmetic_le_lem_54 ((E.core_arithmetic_le_lem_2826 _ _).trans (abs_le_lem_2360 9 _)) (by omega) (by tac_step_30)
      exact c.add (b.mono (by omega))
    replace c := c 3 (by omega) 8 (by omega)
    generalize coreArithmeticDef_2808 linearRecurrenceDef_98 linearRecurrenceDef_146 E.PolynomialRingsNs498 3 3 d 8 = z at c ⊢
    have c : Le 5 19 x (d * (84 ^ 2 * z + 84 ^ 3)) := by tac_step_30
    exact c.le.trans (e ▸ (Function.iterate_succ_apply (ack 12) 19 (d + 8)).ge.trans (abs_le_lem_244 12 20 (d + 8)))
  exact k _ rfl ((le_trans (by norm_num) (core_arithmetic_le_lem_4970 (a := 8) (b := 8) 5 le_rfl le_rfl).2.2).trans
    (ack_mono_right 12 (Nat.le_add_left _ _))) ((Nat.le_add_right d 8).trans (lt_ack_right 12 _).le)

theorem log_height_discr_le_of_val_lem_2 (c x : Fin 4 → F) (n : Fin 4 → ℕ) (h7 : ∀ i, 7 ≤ n i) (h_dvd_hyp_98 : ∃ i, n i ≠ 8)
    (p : IsPolynomialRingsPropPred2 fun i => c i * x i ^ n i)
    (h : ∀ v ∉ S, (∀ i, v.valuation F (c i) = 1 ∧ v.valuation F (x i) ≤ 1) ∧ ∃ i, v.valuation F (x i) = 1) :
    logHeight (fun i => c i * x i ^ n i) ≤
      ack 13 28 * count_2 (· ∈ S) + ack 13 (finrank ℚ F + 28) * (1 + Real.log |(discr F : ℝ)|) := by
  obtain ⟨i, hi⟩ := h_dvd_hyp_98
  refine log_height_discr_le_of_val_lem_4 hS p i fun v core_arithmetic_eq_lem_15176 k hk => ?_
  obtain ⟨h1, l, hl⟩ := h v core_arithmetic_eq_lem_15176
  have g := fun j => AbelianHeightsNs70.abelian_heights_le_lem_516 _ ((Valuation.ne_zero_iff _).2 (ne_zero_pow (by have := h7 j; omega)
    (right_ne_zero_of_mul (p.2.1 j)))) (h1 j).2 _ (h7 j)
  simp only [map_div₀, map_mul, map_pow, (h1 _).1, one_mul] at hk ⊢
  rw [le_antisymm (pow_le_one' (h1 k).2 _) (by simpa [hl] using hk l)]
  simp only [div_one]
  exact ⟨mt (g i).2 hi, fun j => (g j).1⟩

omit hS in
theorem prime_spectrum_log_height_discr_exists_lem_4 (N : ℕ) (h7 : 7 ≤ N) (h_dvd_hyp_98 : N ≠ 8) (c x : Fin 4 → F) (p : IsPolynomialRingsPropPred2 fun i => c i * x i ^ N) :
    N * logHeight x ≤ logHeight c⁻¹ + (ack 13 28 * (count_2 fun v : HeightOneSpectrum (𝓞 F) =>
      ∃ i, v.valuation F (c i) ≠ 1) + ack 13 (finrank ℚ F + 28) * (1 + Real.log |(discr F : ℝ)|)) := by
  have c0 := fun i => left_ne_zero_of_mul (p.2.1 i)
  rw [← logHeight_pow, show x ^ N = c⁻¹ * fun i => c i * x i ^ N from funext fun i =>
    (inv_mul_cancel_left₀ (c0 i) _).symm]
  refine (logHeight_mul_le _ _).trans (add_le_add le_rfl (log_height_discr_le_of_val_lem_4 (fin_place_ne_of_inj_lem c0) p 0 fun v core_arithmetic_eq_lem_15176 k hk => ?_))
  have g := fun j => artin_galois_eq_lem_56 h7 (t := 1) (i := j) (j := k) (fun i => div_ne_zero (p.2.1 i) one_ne_zero) core_arithmetic_eq_lem_15176
    (by rw [div_one, div_one]) (by
      rw [map_div₀]; exact (div_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 (p.2.1 k)))).2 (hk j) :
      v.valuation F (c j * x j ^ N / (c k * x k ^ N)) ≤ 1)
  exact ⟨mt (g 0).2 h_dvd_hyp_98, fun j => (g j).1⟩

end Arithmetic2.WittSubspaceNs66
