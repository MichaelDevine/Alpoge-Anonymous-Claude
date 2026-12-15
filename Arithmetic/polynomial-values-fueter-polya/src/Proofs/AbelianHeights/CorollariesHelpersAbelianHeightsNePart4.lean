module
public import Proofs.MatrixLinear.CorollariesMatrixLinearEqPart8
public import Proofs.MatrixLinear.CorollariesIdealIff8
public import Proofs.AbelianHeights.CorollariesMvpolyPoly310Part2
public import Proofs.AbelianHeights.CorollariesAbelianHeights212Part2
public import Proofs.MatrixLinear.CorollariesMatrixLinearMatrix
public import Proofs.CoreArithmetic.CorollariesCoreArithmeticMemPart5
public import Proofs.AbelianHeights.CorollariesAbelianHeights212
public import Proofs.AbelianHeights.CorollariesIdealEqPrimePart2

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups

section Helpers

private lemma abelian_heights_ne_zero_lem_90 (g : SL(2, ℤ)) {τ σ : ℍ} (h : g • τ = σ) : CoreArithmeticNs3616 g.1 τ σ := by
  refine ⟨by simp, ?_⟩
  have hD : ((g 1 0 : ℤ) : ℂ) * τ + ((g 1 1 : ℤ) : ℂ) ≠ 0 := by
    intro h0
    have core_arithmetic_eq_of_has_deriv_lem := congrArg Complex.im h0
    have core_arithmetic_eq_of_has_deriv_lem_2 := congrArg Complex.re h0
    simp at core_arithmetic_eq_of_has_deriv_lem core_arithmetic_eq_of_has_deriv_lem_2
    have hc : g 1 0 = 0 := by
      rcases core_arithmetic_eq_of_has_deriv_lem with h | h
      · exact_mod_cast h
      · exact absurd h τ.im_pos.ne'
    have hd : g 1 1 = 0 := by simpa [hc] using core_arithmetic_eq_of_has_deriv_lem_2
    have diff_det_eq_of_matrix_lem_6 := g.2
    rw [Matrix.det_fin_two] at diff_det_eq_of_matrix_lem_6
    simp [hc, hd] at diff_det_eq_of_matrix_lem_6
  have e := congrArg UpperHalfPlane.coe h
  rw [coe_specialLinearGroup_apply] at e
  simp only [algebraMap_int_eq, eq_intCast, Complex.ofReal_intCast] at e
  rw [div_eq_iff hD] at e
  rw [e]
  ring

private lemma core_arithmetic_iff_lem_136 {X Y : Matrix (Fin 2) (Fin 2) ℤ} {τ σ ρ : ℍ} (hX : CoreArithmeticNs3616 X τ σ)
    (hY : CoreArithmeticNs3616 Y σ ρ) : CoreArithmeticNs3616 (Y * X) τ ρ := by
  refine ⟨by rw [Matrix.det_mul]; exact mul_pos hY.1 hX.1, ?_⟩
  obtain ⟨-, hX⟩ := hX
  obtain ⟨-, hY⟩ := hY
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Int.cast_add, Int.cast_mul]
  linear_combination ((X 1 0 : ℂ) * τ + X 1 1) * hY + ((Y 0 0 : ℂ) - Y 1 0 * ρ) * hX

private lemma abelian_heights_prop_of_matrix_lem_4 (g : SL(2, ℤ)) {A : Matrix (Fin 2) (Fin 2) ℤ} {τ : ℍ}
    (h : CoreArithmeticNs3616 A τ τ) : CoreArithmeticNs3616 (g.1 * (A * (g⁻¹).1)) (g • τ) (g • τ) :=
  core_arithmetic_iff_lem_136 (core_arithmetic_iff_lem_136 (abelian_heights_ne_zero_lem_90 g⁻¹ (inv_smul_smul g τ)) h) (abelian_heights_ne_zero_lem_90 g rfl)

private lemma matrix_linear_prop_of_matrix_lem_30 {X : Matrix (Fin 2) (Fin 2) ℤ} {τ σ : ℍ} (h : CoreArithmeticNs3616 X τ σ) {k : ℤ}
    (hk : 0 < k) : CoreArithmeticNs3616 (k • X) τ σ := by
  refine ⟨by rw [Matrix.det_smul, Fintype.card_fin]; exact mul_pos (pow_pos hk 2) h.1, ?_⟩
  simp only [Matrix.smul_apply, smul_eq_mul, Int.cast_mul]
  linear_combination (k : ℂ) * h.2

variable {F : Type} [Field F] [NumberField F]

private lemma val_eq_lem_126 {v : HeightOneSpectrum (𝓞 F)} {x : F} (hx : x ≠ 0)
    (h : valPrimeSpectrumDef_6 v x = 0) : v.valuation F x = 1 := by
  unfold valPrimeSpectrumDef_6 at h
  have h0 : v.valuation F x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  rw [← WithZero.exp_log h0, show WithZero.log (v.valuation F x) = 0 by omega, WithZero.exp_zero]

private lemma abelian_heights_le_of_val_lem_4 {v : HeightOneSpectrum (𝓞 F)} {x : F}
    (h : v.valuation F x ≤ 1) : 0 ≤ valPrimeSpectrumDef_6 v x := by
  unfold valPrimeSpectrumDef_6
  rcases eq_or_ne (v.valuation F x) 0 with h0 | h0
  · rw [h0, WithZero.log_zero]; simp
  rw [← WithZero.exp_log h0, ← WithZero.exp_zero, WithZero.exp_le_exp] at h
  omega

private lemma abelian_heights_eq_zero_of_prime_spectrum_ideal_lem_2 {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] (q : HeightOneSpectrum (𝓞 K)) (w : HeightOneSpectrum (𝓞 L))
    (hw : w.asIdeal.comap (algebraMap (𝓞 K) (𝓞 L)) = q.asIdeal) {x : K} (h : valPrimeSpectrumDef_6 q x = 0) :
    valPrimeSpectrumDef_6 w (algebraMap K L x) = 0 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [valPrimeSpectrumDef_6]
  have : w.asIdeal.LiesOver q.asIdeal := ⟨hw.symm⟩
  unfold valPrimeSpectrumDef_6
  rw [← HeightOneSpectrum.valuation_liesOver L q w x, val_eq_lem_126 hx h, one_pow,
    WithZero.log_one, neg_zero]

private lemma prime_spectrum_ideal_eq_lem {L M : Type} [Field L] [NumberField L] [Field M] [NumberField M]
    [Algebra L M] (w : HeightOneSpectrum (𝓞 L)) :
    ∃ w' : HeightOneSpectrum (𝓞 M), w'.asIdeal.comap (algebraMap (𝓞 L) (𝓞 M)) = w.asIdeal := by
  obtain ⟨⟨Q, hQp, hQl⟩⟩ := (inferInstance : Nonempty (w.asIdeal.primesOver (𝓞 M)))
  exact ⟨⟨Q, hQp, Ideal.ne_bot_of_liesOver_of_ne_bot w.ne_bot Q⟩, hQl.over.symm⟩

private lemma val_eq_lem_114 {K L M : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [Field M] [NumberField M] [Algebra L M] (q : HeightOneSpectrum (𝓞 K))
    (w : HeightOneSpectrum (𝓞 L)) (hw : w.asIdeal.comap (algebraMap (𝓞 K) (𝓞 L)) = q.asIdeal)
    (w' : HeightOneSpectrum (𝓞 M)) (hw' : w'.asIdeal.comap (algebraMap (𝓞 L) (𝓞 M)) = w.asIdeal) :
    ∃ ϖ : K, valPrimeSpectrumDef_6 q ϖ = 1 ∧ w'.valuation M (algebraMap L M (algebraMap K L ϖ)) < 1 := by
  obtain ⟨u, hu⟩ := q.intValuation_exists_uniformizer
  have : w.asIdeal.LiesOver q.asIdeal := ⟨hw.symm⟩
  have : w'.asIdeal.LiesOver w.asIdeal := ⟨hw'.symm⟩
  have core_arithmetic_eq_lem_15176 : q.valuation K (algebraMap (𝓞 K) K u) = WithZero.exp (-1) := by
    rw [HeightOneSpectrum.valuation_of_algebraMap, hu]
  refine ⟨algebraMap (𝓞 K) K u, by simp [valPrimeSpectrumDef_6, core_arithmetic_eq_lem_15176], ?_⟩
  rw [← HeightOneSpectrum.valuation_liesOver M w w', ← HeightOneSpectrum.valuation_liesOver L q w, core_arithmetic_eq_lem_15176]
  have h1 : (WithZero.exp (-1 : ℤ)) < 1 := by
    rw [← WithZero.exp_zero, WithZero.exp_lt_exp]
    norm_num
  exact pow_lt_one₀ zero_le (pow_lt_one₀ zero_le h1
    (Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver w.asIdeal q.ne_bot))
    (Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver w'.asIdeal w.ne_bot)

end Helpers

open Classical in
theorem abelian_heights_prop_of_galois_prime_lem_20 (hT : AbelianHeightsStruct128) {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    (ι : L →+* ℂ) (p : ℕ) [Fact p.Prime] (hp : 1000 ≤ p) (W : Fin 2 → WeierstrassCurve K) (hΔ : ∀ i, (W i).Δ ≠ 0)
    (e : ∀ i, (Fin 2 → ZMod p) →+ ((W i).baseChange L).toAffine.Point)
    (he : ∀ i, Function.Injective (e i) ∧ ∀ T, p • T = 0 → T ∈ (e i).range) (τ : Fin 2 → ℍ)
    (hτ : ∀ i, ∃ Λ : PeriodPair, IsAbelianHeightsEqPred336 ((W i).map (ι.comp (algebraMap K L))) Λ ∧
      (τ i : ℂ) = Λ.ω₁ / Λ.ω₂ ∧ ∀ v : Fin 2 → ZMod p, v ≠ 0 →
        ι ((e i v).xRep 0) = Λ.weierstrassP (((v 0).val * Λ.ω₂ - (v 1).val * Λ.ω₁) / p) -
          ι (algebraMap K L (W i).b₂) / 12)
    {t : ZMod p} {N A r : ℕ} {b : Fin r → ℍ → ℂ} {β : Fin r → ℕ → matrixZmodPrimeDef p} {n : ℕ}
    {m : Matrix (Fin 2) (Fin 2) (ZMod p) → Fin r → Fin r → matrixZmodPrimeDef p}
    {R : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℍ → ℂ} (hR : ConvexMeasureNs256 t N A r b β n m R) (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) (hψ : ψ.det = t) (ht : t ≠ 0) (ρ : L)
    (hρ : ι ρ = R ψ (τ 0) (τ 1)) (h_le_hyp_2296 : ρ ≠ 0) (l : ℕ) (hl : l.Prime) (h_mem_hyp_1610 : 5 ≤ l) (combinatorics_graph_ne_zero_lem_98 : l ≠ p)
    (h_log_le_hyp_540 : (3 * l : ℝ) < (p : ℝ) ^ (1 / 4 : ℝ)) (q : HeightOneSpectrum (𝓞 K))
    (hq : Ideal.absNorm q.asIdeal = l)
    (hj : ∀ i, (jInv (W i) = 0 ∧ l % 3 = 1) ∨ (jInv (W i) = 1728 ∧ l % 4 = 1) ∨
      (jInv (W i) ≠ 0 ∧ jInv (W i) ≠ 1728 ∧ valPrimeSpectrumDef_6 q (jInv (W i)) = 0 ∧ valPrimeSpectrumDef_6 q (jInv (W i) - 1728) = 0))
    (w : HeightOneSpectrum (𝓞 L)) (hw : w.asIdeal.comap (algebraMap (𝓞 K) (𝓞 L)) = q.asIdeal)
    (h_step_hyp_32562 : ∃ i, jInv (W i) = 0 ∨ jInv (W i) = 1728) (σ : L ≃ₐ[K] L) (hσ : IsPrimeSpectrumPropPred18 l w σ) (M : Fin 2 → Matrix (Fin 2) (Fin 2) (ZMod p))
    (hM : ∀ i (v : Fin 2 → ZMod p), WeierstrassCurve.Affine.Point.map (W' := W i) (σ : L →ₐ[K] L) (e i v) =
      e i ((M i).mulVec v))
    (h_step_hyp_22504 : ψ * M 0 = M 1 * ψ ∨ (W 0 = W 1 ∧ τ 0 = τ 1 ∧ (∀ v : Fin 2 → ZMod p, (e 0 v).xRep 0 = (e 1 v).xRep 0) ∧
      ∃ (a c : ZMod p) (J : Matrix (Fin 2) (Fin 2) (ZMod p)), ψ = a • 1 + J ∧ J.trace = 0 ∧ J ≠ 0 ∧
        M 0 * J = c • (J * M 0))) :
    PrimeSpectrumMatrixDetStruct p A N ρ (algebraMap K L (jInv (W 0))) (algebraMap K L (jInv (W 1))) w
      (⌊(p : ℝ) ^ (1 / 4 : ℝ) / (3 * l)⌋₊ * (w.asIdeal.ramificationIdx (𝓞 K) : ℝ) / 6) := by
  set K₀ := ⌊(p : ℝ) ^ (1 / 4 : ℝ) / (3 * l)⌋₊ with h_step_hyp_34712
  have h_ne_zero_hyp_608 : (0 : ℝ) < 3 * l := by have := hl.pos; positivity
  have hK₀ : 1 ≤ K₀ := Nat.le_floor (by rw [Nat.cast_one, one_le_div h_ne_zero_hyp_608]; exact h_log_le_hyp_540.le)
  have h_ne_zero_hyp_1598 : ψ.det ≠ 0 := hψ ▸ ht
  have h_mem_hyp_3684 : ∀ i, (jInv (W i) = 0 ∨ jInv (W i) = 1728) →
      (jInv (W i) = 0 ∧ l % 3 = 1) ∨ (jInv (W i) = 1728 ∧ l % 4 = 1) := fun i hi => by
    rcases hj i with h | h | h
    exacts [Or.inl h, Or.inr h, (hi.elim h.1 h.2.1).elim]
  have h_le_hyp_6898 : ∀ i, ¬ (jInv (W i) = 0 ∨ jInv (W i) = 1728) →
      jInv (W i) ≠ 0 ∧ jInv (W i) ≠ 1728 ∧ valPrimeSpectrumDef_6 q (jInv (W i)) = 0 ∧
        valPrimeSpectrumDef_6 q (jInv (W i) - 1728) = 0 := fun i hi => by
    rcases hj i with h | h | h
    exacts [(hi (Or.inl h.1)).elim, (hi (Or.inr h.1)).elim, h]
  have hint : ∀ i, 0 ≤ valPrimeSpectrumDef_6 w (algebraMap K L (jInv (W i))) := fun i => by
    by_cases hi : jInv (W i) = 0 ∨ jInv (W i) = 1728
    · refine abelian_heights_le_of_val_lem_4 ?_
      rcases hi with h | h
      · rw [h, map_zero, map_zero]; exact zero_le_one
      · rw [h, map_ofNat, show (1728 : L) = algebraMap (𝓞 L) L 1728 from (map_ofNat _ 1728).symm]
        exact w.valuation_le_one _
    · exact (abelian_heights_eq_zero_of_prime_spectrum_ideal_lem_2 q w hw (h_le_hyp_6898 i hi).2.2.1).ge
  have hFs : ∀ i, (jInv (W i) = 0 ∨ jInv (W i) = 1728) → ∃ A' : Matrix (Fin 2) (Fin 2) ℤ,
      A'.det = l ∧ CoreArithmeticNs3616 A' (τ i) (τ i) ∧ A'.map ((↑) : ℤ → ZMod p) = M i := fun i hi =>
    abelian_heights_prop_of_galois_prime_lem_16 hT ι p hp (W i) (e i) (he i) (τ i) (hτ i) (hΔ i) l hl
      h_mem_hyp_1610 combinatorics_graph_ne_zero_lem_98 q hq w hw (h_mem_hyp_3684 i hi) σ hσ (M i) (hM i)
  have key : (N * K₀ * (w.asIdeal.ramificationIdx (𝓞 K) : ℝ) / 6) ≤ valPrimeSpectrumDef_6 w ρ := by
    have h_card_eq_hyp_2 : ∀ k : ℕ, k ≤ K₀ → (k : ℝ) ≤ (p : ℝ) ^ (1 / 4 : ℝ) / (3 * l) := fun k hk =>
      (Nat.cast_le.2 hk).trans (Nat.floor_le (by positivity))
    have h_mem_hyp_3676 : ∀ X₀ : Matrix (Fin 2) (Fin 2) ℤ, CoreArithmeticNs3616 X₀ (τ 0) (τ 1) →
        (∀ k : ℕ, 1 ≤ k → (k : ℝ) ≤ (p : ℝ) ^ (1 / 4 : ℝ) / (3 * l) → CombinatoricsGraphNs160 ψ ((k : ℤ) • X₀)) →
          False := by
      intro X₀ h_step_hyp_40824 h_step_hyp_39496
      set S := (Finset.Icc 1 K₀).image (fun k : ℕ => (k : ℤ) • X₀) with hS
      have h_step_hyp_61424 : X₀ ≠ 0 := by
        rintro rfl
        have := h_step_hyp_40824.1
        simp at this
      have hmem : ∀ X ∈ S, CombinatoricsGraphNs160 ψ X ∧ CoreArithmeticNs3616 X (τ 0) (τ 1) ∧ -X ∉ S := by
        intro X hX
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hX
        obtain ⟨schemes_curves_mem_lem_272, h_le_hyp_14978⟩ := Finset.mem_Icc.1 hk
        refine ⟨h_step_hyp_39496 k schemes_curves_mem_lem_272 (h_card_eq_hyp_2 k h_le_hyp_14978), matrix_linear_prop_of_matrix_lem_30 h_step_hyp_40824 (by omega), fun hneg => ?_⟩
        obtain ⟨k', hk', h_step_hyp_16450⟩ := Finset.mem_image.1 hneg
        have h1 := (Finset.mem_Icc.1 hk').1
        have h2 : ((k' : ℤ) + k) • X₀ = 0 := by rw [add_smul, h_step_hyp_16450, neg_add_cancel]
        rcases smul_eq_zero.1 h2 with h | h
        · omega
        · exact h_step_hyp_61424 h
      obtain ⟨C, δ, hδ, hbound⟩ := hR.order ψ (τ 0) (τ 1) S hψ hmem
      have hcard : 0 < S.card :=
        Finset.card_pos.2 ⟨X₀, Finset.mem_image.2 ⟨1, Finset.mem_Icc.2 ⟨le_rfl, hK₀⟩, by simp⟩⟩
      have h0 := hbound (τ 0) (τ 1) 0 hδ (by simp) (by simp)
      rw [zero_pow (Nat.mul_pos hR.pos.1 hcard).ne', mul_zero, norm_le_zero_iff, ← hρ] at h0
      exact h_le_hyp_2296 (ι.injective (by rw [h0, map_zero]))
    have hfin : ∀ i s g : Fin 2, i ≠ s → s ≠ g → i = g := by decide
    have h_step_hyp_33458 : ∀ s g : Fin 2, s ≠ g → (jInv (W s) = 0 ∨ jInv (W s) = 1728) →
        ¬ (jInv (W g) = 0 ∨ jInv (W g) = 1728) →
          (N * K₀ * (w.asIdeal.ramificationIdx (𝓞 K) : ℝ) / 6) ≤ valPrimeSpectrumDef_6 w ρ := by
      intro s g hsg hs hg
      have hgen := h_le_hyp_6898 g hg
      obtain ⟨As, hAs, h_step_hyp_7140, h_step_hyp_53774⟩ := hFs s hs
      obtain ⟨Mf, _, _, _, ιM, h_step_hyp_62016, hζ, abs_eq_lem_1044⟩ := matrix_linear_eq_of_matrix_det_lem_38 hT ι p l hl
      obtain ⟨w', hw'⟩ := prime_spectrum_ideal_eq_lem (M := Mf) w
      obtain ⟨ϖ, hϖ, h_val_hyp_236⟩ := val_eq_lem_114 q w hw w' hw'
      obtain ⟨τ₁, A₁, j₀, hA₁, h_step_hyp_24080, prop_fld_236, h_eq_hyp_3334⟩ := matrix_linear_prop_of_prime_spectrum_ideal_norm_lem hT ι l hl h_mem_hyp_1610 ιM h_step_hyp_62016
        (fun τ₀ A hA h => (abs_eq_lem_1044 τ₀ A hA h).1) q hq w hw w' hw' ϖ hϖ (jInv (W g))
        (Or.inr (Or.inr ⟨hgen.2.2.1, hgen.2.2.2⟩))
      have h_val_hyp_130 : w'.valuation Mf (algebraMap L Mf (algebraMap K L (jInv (W g))) - j₀) < 1 := by
        have h2 := h_eq_hyp_3334.trans_lt h_val_hyp_236
        rwa [map_pow, pow_lt_one_iff two_ne_zero] at h2
      have h_mem_hyp_2638 : q.valuation K (jInv (W g)) ≤ 1 :=
        (val_eq_lem_126 hgen.1 hgen.2.2.1).le
      obtain ⟨g', h_step_hyp_10114⟩ := abelian_heights_prop_of_prime_inj_lem_6 hT ι p (W g) (e g) (he g) (τ g) (hτ g) (hΔ g) l hl h_mem_hyp_1610 combinatorics_graph_ne_zero_lem_98
        ιM h_step_hyp_62016 hζ (fun τ₀ A hA h => (abs_eq_lem_1044 τ₀ A hA h).2) q hq w hw w' hw' h_mem_hyp_2638 τ₁ A₁ hA₁ h_step_hyp_24080 j₀ prop_fld_236
        h_val_hyp_130
      have hA₂ : (g'.1 * (A₁ * (g'⁻¹).1)).det = l := by
        rw [Matrix.det_mul, Matrix.det_mul, hA₁, Matrix.SpecialLinearGroup.det_coe,
          Matrix.SpecialLinearGroup.det_coe, one_mul, mul_one]
      have h_eq_hyp_3686 := abelian_heights_prop_of_matrix_lem_4 g' h_step_hyp_24080
      have val_fld_1218 : ιM j₀ = discrMatrixDef (g' • τ₁) := by rw [core_arithmetic_mem_lem_484, prop_fld_236]
      obtain ⟨CoreArithmeticNs3388, h_step_hyp_52054, h_step_hyp_33962, h_eq_hyp_7856⟩ := abelian_heights_prop_of_galois_prime_lem_12 hT ι p hp (W g) (e g) (he g)
        (τ g) (hτ g) (hΔ g) l hl h_mem_hyp_1610 combinatorics_graph_ne_zero_lem_98 ιM h_step_hyp_62016 q hq w hw w' hw' hgen σ hσ (M g) (hM g) (g' • τ₁) _
        hA₂ h_eq_hyp_3686 j₀ val_fld_1218 h_val_hyp_130 h_step_hyp_10114
      obtain ⟨τ₀, h_step_hyp_32582, h_step_hyp_50454⟩ : ∃ τ₀ : Fin 2 → ℍ, τ₀ s = τ s ∧ τ₀ g = g' • τ₁ :=
        ⟨fun i => if i = s then τ s else g' • τ₁, by simp, by simp [Ne.symm hsg]⟩
      obtain ⟨B, hB⟩ : ∃ B : Fin 2 → Matrix (Fin 2) (Fin 2) ℤ, ∀ i, (B i).det = l ∧
          CoreArithmeticNs3616 (B i) (τ₀ i) (τ₀ i) ∧ (B i).map ((↑) : ℤ → ZMod p) = M i := by
        refine ⟨fun i => if i = s then As else CoreArithmeticNs3388, fun i => ?_⟩
        by_cases hi : i = s
        · subst hi
          simp only [↓reduceIte, h_step_hyp_32582]
          exact ⟨hAs, h_step_hyp_7140, h_step_hyp_53774⟩
        · have hig := hfin i s g hi hsg
          simp only [hi, ↓reduceIte]
          rw [hig, h_step_hyp_50454]
          exact ⟨h_step_hyp_52054, h_step_hyp_33962, h_eq_hyp_7856⟩
      have hint' : ψ * (B 0).map ((↑) : ℤ → ZMod p) = (B 1).map ((↑) : ℤ → ZMod p) * ψ := by
        rw [(hB 0).2.2, (hB 1).2.2]
        rcases h_step_hyp_22504 with h | ⟨hW, -⟩
        · exact h
        · exfalso
          have h_prod_eq_hyp_10 : ∀ i, W i = W 0 := by
            intro i
            fin_cases i
            exacts [rfl, hW.symm]
          have h_step_hyp_24856 : W s = W g := (h_prod_eq_hyp_10 s).trans (h_prod_eq_hyp_10 g).symm
          exact hg (h_step_hyp_24856 ▸ hs)
      obtain ⟨X₀, h_step_hyp_40824, h_step_hyp_39496⟩ := matrix_linear_prop_of_matrix_det_lem_32 hT p l hl h_log_le_hyp_540 (τ₀ 0) (τ₀ 1) (B 0) (B 1)
        (hB 0).1 (hB 1).1 (hB 0).2.1 (hB 1).2.1 ψ h_ne_zero_hyp_1598 (Or.inl hint')
      have h_step_hyp_22420 : CoreArithmeticNs3616 (g'.1 * (A₁ * (g'⁻¹).1)) (τ₀ g) (τ₀ g) := by rw [h_step_hyp_50454]; exact h_eq_hyp_3686
      have h_step_hyp_2448 : ιM j₀ = discrMatrixDef (τ₀ g) := by rw [h_step_hyp_50454]; exact val_fld_1218
      have h_step_hyp_22302 : ∀ (k : Fin 3) (v : Fin 2 → ZMod p), v ≠ 0 → ∃ x : Mf,
          ιM x = abelianHeightsDef_274 k p * absZmodDef_24 k p v (τ₀ g) ∧
          w'.valuation Mf (algebraMap L Mf (abelianHeightsDef_476 k p (W g) (e g v)) - x) < 1 := by
        rw [h_step_hyp_50454]; exact h_step_hyp_10114
      exact abelian_heights_prop_of_galois_prime_lem_8 hT ι p hp W hΔ e he τ hτ hR ψ hψ ht ρ hρ h_le_hyp_2296 l hl h_mem_hyp_1610 combinatorics_graph_ne_zero_lem_98 ιM
        h_step_hyp_62016 hζ abs_eq_lem_1044 q hq w hw w' hw' ϖ hϖ s g hsg hs τ₀ h_step_hyp_32582 _ hA₂ h_step_hyp_22420 j₀ h_step_hyp_2448 h_step_hyp_22302 X₀ h_step_hyp_40824 K₀
        (fun k schemes_curves_mem_lem_272 h_le_hyp_14978 => h_step_hyp_39496 k schemes_curves_mem_lem_272 (h_card_eq_hyp_2 k h_le_hyp_14978)) hgen h_eq_hyp_3334
    by_cases h0 : jInv (W 0) = 0 ∨ jInv (W 0) = 1728 <;>
      by_cases h1 : jInv (W 1) = 0 ∨ jInv (W 1) = 1728
    ·
      exfalso
      obtain ⟨PolynomialRingsNs498, h_ne_zero_hyp_1368, h_step_hyp_57412, h_step_hyp_15820⟩ := hFs 0 h0
      obtain ⟨A1, hA1, h_step_hyp_7062, h_step_hyp_15228⟩ := hFs 1 h1
      obtain ⟨X₀, h_step_hyp_40824, h_step_hyp_39496⟩ : ∃ X₀ : Matrix (Fin 2) (Fin 2) ℤ, CoreArithmeticNs3616 X₀ (τ 0) (τ 1) ∧
          ∀ k : ℕ, 1 ≤ k → (k : ℝ) ≤ (p : ℝ) ^ (1 / 4 : ℝ) / (3 * l) → CombinatoricsGraphNs160 ψ ((k : ℤ) • X₀) := by
        rcases h_step_hyp_22504 with h | ⟨-, h_step_hyp_31050, -, a, c, J, h_mem_hyp_828, hJt, h_lt_hyp_1466, h_step_hyp_7114⟩
        · exact matrix_linear_prop_of_matrix_det_lem_32 hT p l hl h_log_le_hyp_540 (τ 0) (τ 1) PolynomialRingsNs498 A1 h_ne_zero_hyp_1368 hA1 h_step_hyp_57412 h_step_hyp_7062 ψ h_ne_zero_hyp_1598
            (Or.inl (by rw [h_step_hyp_15820, h_step_hyp_15228]; exact h))
        · exact matrix_linear_prop_of_matrix_det_lem_32 hT p l hl h_log_le_hyp_540 (τ 0) (τ 1) PolynomialRingsNs498 PolynomialRingsNs498 h_ne_zero_hyp_1368 h_ne_zero_hyp_1368 h_step_hyp_57412 (h_step_hyp_31050 ▸ h_step_hyp_57412) ψ h_ne_zero_hyp_1598
            (Or.inr ⟨h_step_hyp_31050, rfl, a, c, J, h_mem_hyp_828, hJt, h_lt_hyp_1466, by rw [h_step_hyp_15820]; exact h_step_hyp_7114⟩)
      exact h_mem_hyp_3676 X₀ h_step_hyp_40824 h_step_hyp_39496
    · exact h_step_hyp_33458 0 1 (by decide) h0 h1
    · exact h_step_hyp_33458 1 0 (by decide) h1 h0
    · exfalso
      obtain ⟨i, hi⟩ := h_step_hyp_32562
      fin_cases i
      exacts [h0 hi, h1 hi]
  unfold PrimeSpectrumMatrixDetStruct primeSpectrumPrimeSpectrumDef_8
  rw [min_eq_left (by exact_mod_cast hint 0), min_eq_left (by exact_mod_cast hint 1)]
  calc (A / p : ℝ) * (0 + 0) + N * (K₀ * (w.asIdeal.ramificationIdx (𝓞 K) : ℝ) / 6)
      = N * K₀ * (w.asIdeal.ramificationIdx (𝓞 K) : ℝ) / 6 := by ring
    _ ≤ valPrimeSpectrumDef_6 w ρ := key

end Corollaries
