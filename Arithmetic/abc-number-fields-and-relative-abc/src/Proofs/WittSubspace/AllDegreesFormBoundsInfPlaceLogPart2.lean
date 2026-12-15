import Proofs.MatrixLinear.AllDegreesFormDefsWittSubspaceExists

noncomputable section
namespace Arithmetic2.AllDegreesForm
open NumberField Module
open scoped nonZeroDivisors

section ConvexMeasureNs2232
variable (F : Type) [Field F] [NumberField F]

private lemma inf_place_log_le_lem {x : F} {B : ℝ} (h : ∀ w : InfinitePlace F, w x ≤ B) :
    house x ≤ B := by
  obtain ⟨σ⟩ : Nonempty (F →+* ℂ) := inferInstance
  have hB : 0 ≤ B := (AbsoluteValue.nonneg _ _).trans (h (InfinitePlace.mk σ))
  unfold house
  refine (pi_norm_le_iff_of_nonneg hB).mpr fun φ => ?_
  rw [canonicalEmbedding.apply_at, ← InfinitePlace.apply]
  exact h _

private lemma discr_abs_le_lem_36 : (1 : ℝ) ≤ |(discr F : ℝ)| := by
  rw [← Int.cast_abs]
  exact_mod_cast Int.one_le_abs (discr_ne_zero F)

private lemma log_le_lem_1510 : 0 ≤ discrFinrankLogDef_4 F :=
  div_nonneg (Real.log_nonneg (discr_abs_le_lem_36 F)) (Nat.cast_nonneg _)

private lemma finrank_exp_eq_lem :
    Real.exp (logDef_62 F) = 6 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (2 * discrFinrankLogDef_4 F) := by
  have hd : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.mpr finrank_pos
  unfold logDef_62 finrankExpDef_4
  rw [Real.exp_add, Real.exp_log (by positivity),
    show 2 * discrFinrankLogDef_4 F = discrFinrankLogDef_4 F + discrFinrankLogDef_4 F by ring, Real.exp_add]
  ring

private lemma witt_subspace_le_lem_160 : 1 ≤ logDef_62 F := by
  have hd : (1 : ℝ) ≤ (finrank ℚ F : ℝ) ^ 2 :=
    one_le_pow₀ (Nat.one_le_cast.mpr finrank_pos)
  have he : 1 ≤ Real.exp (2 * discrFinrankLogDef_4 F) :=
    Real.one_le_exp (by linarith [log_le_lem_1510 F])
  have core_arithmetic_eq_lem_23628 : (6 : ℝ) ≤ Real.exp (logDef_62 F) := by
    rw [finrank_exp_eq_lem]
    nlinarith
  by_contra h
  have := Real.exp_lt_exp.mpr (lt_of_not_ge h)
  linarith [Real.exp_one_lt_d9]

private lemma exp_le_lem_578 : finrankExpDef_4 F ≤ Real.exp (logDef_62 F) := by
  rw [finrank_exp_eq_lem]
  unfold finrankExpDef_4
  have h1 : Real.exp (discrFinrankLogDef_4 F) ≤ Real.exp (2 * discrFinrankLogDef_4 F) :=
    Real.exp_le_exp.mpr (by linarith [log_le_lem_1510 F])
  have h2 : (0 : ℝ) ≤ (finrank ℚ F : ℝ) ^ 2 := by positivity
  nlinarith [Real.exp_pos (discrFinrankLogDef_4 F)]

private lemma ideal_exp_ne_zero_lem : ∃ δ : 𝓞 F, δ ≠ 0 ∧ δ ∈ differentIdeal ℤ (𝓞 F) ∧
    house (δ : F) ≤ Real.exp (logDef_62 F) := by
  classical
  have coeff_ne_zero_of_val_lem : (differentIdeal ℤ (𝓞 F) : FractionalIdeal (𝓞 F)⁰ F) ≠ 0 :=
    FractionalIdeal.coeIdeal_ne_zero.mpr differentIdeal_ne_bot
  set I : (FractionalIdeal (𝓞 F)⁰ F)ˣ := Units.mk0 _ coeff_ne_zero_of_val_lem with hI
  set d := finrank ℚ F with h_abs_hyp_130
  have hd : 0 < d := finrank_pos
  set D : ℝ := |(discr F : ℝ)| with h_step_hyp_33764
  have hD : 1 ≤ D := discr_abs_le_lem_36 F
  set t : ℝ := 3 * Real.exp (2 * discrFinrankLogDef_4 F) with h_step_hyp_29808
  have matrix_linear_exists_lem_1318 : 0 ≤ t := by positivity
  have htd : t ^ d = 3 ^ d * D ^ 2 := by
    have core_arithmetic_exists_lem_828 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
    have h2 : (d : ℝ) * (2 * discrFinrankLogDef_4 F) = Real.log (D ^ 2) := by
      rw [Real.log_pow]
      unfold discrFinrankLogDef_4
      rw [← h_abs_hyp_130, ← h_step_hyp_33764]
      field_simp
      push_cast
      ring
    rw [h_step_hyp_29808, mul_pow, ← Real.exp_nat_mul, h2, Real.exp_log (by positivity)]
  have hN : ((FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) = D := by
    rw [hI, Units.val_mk0, FractionalIdeal.coeIdeal_absNorm, absNorm_differentIdeal F]
    simp [h_step_hyp_33764, Nat.cast_natAbs]
  have artin_galois_eq_lem_782 : mixedEmbedding.minkowskiBound F I ≤ ENNReal.ofReal (D * D * 2 ^ d) := by
    rw [mixedEmbedding.minkowskiBound,
      mixedEmbedding.volume_fundamentalDomain_fractionalIdealLatticeBasis,
      mixedEmbedding.volume_fundamentalDomain_latticeBasis, NumberField.mixedEmbedding.finrank,
      hN, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat, ← h_abs_hyp_130]
    gcongr
    calc _ ≤ (1 : ENNReal) * ((NNReal.sqrt ‖discr F‖₊ : NNReal) : ENNReal) := by
          gcongr
          exact pow_le_one₀ (by positivity) (ENNReal.inv_le_one.mpr (by norm_num))
      _ ≤ ENNReal.ofReal D := by
          rw [one_mul, ← ENNReal.ofReal_coe_nnreal]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [Real.coe_sqrt, coe_nnnorm, Int.norm_eq_abs]
          exact Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
  set core_arithmetic_eq_lem_25240 : NNReal := ⟨t, matrix_linear_exists_lem_1318⟩ with h_eq_hyp_1834
  have hvol : ENNReal.ofReal (t ^ d) ≤
      MeasureTheory.volume (mixedEmbedding.convexBodyLT F fun _ => core_arithmetic_eq_lem_25240) := by
    rw [mixedEmbedding.convexBodyLT_volume, Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq,
      ← h_abs_hyp_130]
    calc ENNReal.ofReal (t ^ d) = ((core_arithmetic_eq_lem_25240 : ENNReal) ^ d) := by
          rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_pow (NNReal.coe_nonneg _)]
          rfl
      _ ≤ _ := le_mul_of_one_le_left (by positivity)
          (by exact_mod_cast mixedEmbedding.one_le_convexBodyLTFactor F)
  have hlt : mixedEmbedding.minkowskiBound F I <
      MeasureTheory.volume (mixedEmbedding.convexBodyLT F fun _ => core_arithmetic_eq_lem_25240) := by
    refine lt_of_le_of_lt artin_galois_eq_lem_782 (lt_of_lt_of_le ?_ hvol)
    rw [ENNReal.ofReal_lt_ofReal_iff (by positivity), htd]
    have h23 : (2 : ℝ) ^ d < 3 ^ d := pow_lt_pow_left₀ (by norm_num) (by norm_num) hd.ne'
    have val_fld_5152 : 0 < D * D := by positivity
    nlinarith
  obtain ⟨a, ha, ha0, hlt'⟩ := mixedEmbedding.exists_ne_zero_mem_ideal_lt F I hlt
  rw [hI, Units.val_mk0, FractionalIdeal.mem_coeIdeal] at ha
  obtain ⟨δ, hδ, rfl⟩ := ha
  refine ⟨δ, ?_, hδ, ?_⟩
  · rintro rfl
    simp at ha0
  · have h1 : house (algebraMap (𝓞 F) F δ) ≤ t := inf_place_log_le_lem F fun w => (hlt' w).le
    refine h1.trans ?_
    rw [finrank_exp_eq_lem, h_step_hyp_29808]
    have has_deriv_eq_lem_62 : (1 : ℝ) ≤ (d : ℝ) ^ 2 := one_le_pow₀ (Nat.one_le_cast.mpr hd)
    nlinarith [Real.exp_pos (2 * discrFinrankLogDef_4 F)]

private lemma finrank_le_lem_288 : finrank ℚ F ≤ 2 ^ zmod_eq_of_measurable_lem F :=
  (Nat.le_pow_clog one_lt_two _).trans
    (Nat.pow_le_pow_right (by norm_num) (by unfold zmod_eq_of_measurable_lem; omega))

private lemma finrank_exp_le_lem : 2 ≤ zmod_eq_of_measurable_lem F := by
  unfold zmod_eq_of_measurable_lem; omega

end ConvexMeasureNs2232

section Bounds

private lemma witt_subspace_le_lem_1234 {m n r g : ℕ} (hm : m ≤ n) (hn : 1 ≤ n) (hr : r ≤ 9 * g) (hg : 2 ≤ g) :
    40 * m ^ 4 * (r + g) * (r + 1) ^ m ≤ (100 * n * g) ^ (n + 3) := by
  have h1 : (r + 1) ^ m ≤ (10 * g) ^ n :=
    (Nat.pow_le_pow_left (by omega) m).trans (Nat.pow_le_pow_right (by omega) hm)
  have h2 : m ^ 4 ≤ n ^ 4 := Nat.pow_le_pow_left hm 4
  have h3 : n ≤ (10 * n) ^ n := (by omega : n ≤ 10 * n).trans (Nat.le_self_pow (by omega) _)
  have h4 : (100 * n * g) ^ (n + 3) = (10 * g) ^ n * (10 * n) ^ n * (100 * n * g) ^ 3 := by
    rw [pow_add, show 100 * n * g = 10 * g * (10 * n) by ring, mul_pow]
  have h5 : g ≤ g ^ 3 := Nat.le_self_pow (by norm_num) g
  have core_arithmetic_eq_lem_23628 : 400 * n ^ 4 * g ≤ n * (100 * n * g) ^ 3 := by
    calc 400 * n ^ 4 * g ≤ 1000000 * (n ^ 4 * g ^ 3) := by
          rw [← mul_assoc]; exact Nat.mul_le_mul (by omega) h5
      _ = n * (100 * n * g) ^ 3 := by ring
  rw [h4]
  calc 40 * m ^ 4 * (r + g) * (r + 1) ^ m ≤ 40 * n ^ 4 * (10 * g) * (10 * g) ^ n := by
        gcongr; omega
    _ = (10 * g) ^ n * (400 * n ^ 4 * g) := by ring
    _ ≤ (10 * g) ^ n * (n * (100 * n * g) ^ 3) := Nat.mul_le_mul_left _ core_arithmetic_eq_lem_23628
    _ ≤ (10 * g) ^ n * ((10 * n) ^ n * (100 * n * g) ^ 3) := by gcongr
    _ = _ := by ring

private lemma witt_subspace_le_lem_948 {n g : ℕ} (hn : 1 ≤ n) (hg : 2 ≤ g) :
    2 * g + 3 ≤ (100 * n * g) ^ (n + 3) := by
  have h : 100 * g ≤ 100 * n * g := by nlinarith
  exact (by omega : 2 * g + 3 ≤ 100 * g).trans (h.trans (Nat.le_self_pow (by omega) _))

private lemma witt_subspace_le_lem_40 {m n : ℕ} {g X Λ : ℝ} (hm : m ≤ n) (hn : 1 ≤ n) (hg : 2 ≤ g)
    (hX : 1 ≤ X) (hΛ : Λ = 2 * 10 ^ 6 * g ^ 2 * X) :
    500 * ((m : ℝ) + 1) ^ 5 * (Λ + g) ≤ 10 ^ 12 * (n : ℝ) ^ 6 * g ^ 2 * X := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hm' : (m : ℝ) + 1 ≤ 2 * n := by
    have : (m : ℝ) ≤ n := by exact_mod_cast hm
    linarith
  have h1 : ((m : ℝ) + 1) ^ 5 ≤ 32 * (n : ℝ) ^ 5 := by
    calc ((m : ℝ) + 1) ^ 5 ≤ (2 * (n : ℝ)) ^ 5 := pow_le_pow_left₀ (by positivity) hm' 5
      _ = 32 * (n : ℝ) ^ 5 := by ring
  have hY : g ≤ g ^ 2 * X := by nlinarith
  have h2 : Λ + g ≤ (2 * 10 ^ 6 + 1) * (g ^ 2 * X) := by rw [hΛ]; nlinarith
  have h3 : (n : ℝ) ^ 5 ≤ (n : ℝ) ^ 6 := pow_le_pow_right₀ hn' (by norm_num)
  have h_mem_hyp_2608 : 0 ≤ g ^ 2 * X := by positivity
  calc 500 * ((m : ℝ) + 1) ^ 5 * (Λ + g)
      ≤ 500 * (32 * (n : ℝ) ^ 5) * ((2 * 10 ^ 6 + 1) * (g ^ 2 * X)) := by
        gcongr
        rw [hΛ]; positivity
    _ ≤ 10 ^ 12 * (n : ℝ) ^ 6 * (g ^ 2 * X) := by
        nlinarith [mul_le_mul_of_nonneg_right h3 h_mem_hyp_2608,
          mul_nonneg (pow_nonneg (Nat.cast_nonneg n) 6) h_mem_hyp_2608]
    _ = _ := by ring

end Bounds

section MatrixLinearTransportNs
variable {F : Type} [Field F] [NumberField F]

private lemma witt_subspace_nonempty_lem_2 {r m : ℕ} {s : Fin r → 𝓞 F} {ℓ H E H' E' : ℝ} (hH : H ≤ H') (hE : E ≤ E')
    (f : Nonempty (MatrixDetStruct22 s m ℓ H E)) : Nonempty (MatrixDetStruct22 s m ℓ H' E') := by
  obtain ⟨f⟩ := f
  refine ⟨⟨f.g, f.unit, f.adapted, f.rank, f.rank_inj, f.step,
    fun I => ⟨(f.core_arithmetic_ne_lem_160 I).1, (f.core_arithmetic_ne_lem_160 I).2.trans (Real.exp_le_exp.mpr hH)⟩, f.wt,
    fun I => (f.core_arithmetic_le_lem_4040 I).trans hH, fun I N => ?_, f.total.trans hE⟩⟩
  obtain ⟨c, h0, h1, h2, h3⟩ := f.shift I N
  exact ⟨c, h0, h1, h2, fun J => (h3 J).trans (by gcongr)⟩

end MatrixLinearTransportNs

private lemma witt_subspace_eq_lem_3020 {F : Type} [Field F] {r k : ℕ} (hk : 0 < k) (s : Fin r → 𝓞 F)
    {ℓ B : ℝ} (hB : 0 ≤ B) (c : Finset (Fin r) → ℤ) (hc : PolynomialRingsNs1378 ℓ c B) :
    ∃ c' : Finset (Fin (r * k)) → ℤ,
      value_2 (fun j : Fin (r * k) => s (finProdFinEquiv.symm j).1) c' = value_2 s c ∧
        PolynomialRingsNs1378 ℓ c' B := by
  classical
  let e : Fin r ↪ Fin (r * k) := ⟨fun i => finProdFinEquiv (i, ⟨0, hk⟩), fun i j h => by
    simpa using finProdFinEquiv.injective h⟩
  let g : Finset (Fin r) → Finset (Fin (r * k)) := fun J => J.map e
  have hg : Function.Injective g := Finset.map_injective e
  have he : ∀ i, s (finProdFinEquiv.symm (e i)).1 = s i := fun i => by
    change s (finProdFinEquiv.symm (finProdFinEquiv (i, ⟨0, hk⟩))).1 = s i
    rw [Equiv.symm_apply_apply]
  refine ⟨Function.extend g c 0, ?_, ?_⟩
  · unfold value_2
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map ⟨g, hg⟩)) fun J' _ hJ' => ?_,
      Finset.sum_map]
    · refine Finset.sum_congr rfl fun J _ => ?_
      simp only [Function.Embedding.coeFn_mk, hg.extend_apply, absProdMatrixDef, Finset.empty_subset,
        ite_true, Finset.sdiff_empty, g, Finset.prod_map, he]
    · have h : ¬ ∃ J, g J = J' := fun ⟨J, matrix_eq_zero_lem_168⟩ => hJ' (Finset.mem_map.mpr ⟨J, Finset.mem_univ _, matrix_eq_zero_lem_168⟩)
      simp [Function.extend_apply' _ _ _ h]
  · intro J'
    by_cases h : ∃ J, g J = J'
    · obtain ⟨J, rfl⟩ := h
      rw [hg.extend_apply]
      simpa [g] using hc J
    · rw [Function.extend_apply' _ _ _ h]
      simpa using hB

theorem witt_subspace_eq_lem_1320 : IsWittSubspaceEqPred842 := by
  unfold IsWittSubspaceEqPred842 CoreArithmeticStruct464
  intro h_step_hyp_55808 h_step_hyp_58250 h_step_hyp_49848 h_step_hyp_29716 h_step_hyp_26650 h_eq_hyp_9296 F _ _ n K hn
  obtain ⟨δ, prop_fld_1244, h_mem_hyp_1576, h_le_hyp_10266⟩ := ideal_exp_ne_zero_lem F
  obtain ⟨θ, h_step_hyp_34214, hθ⟩ := h_step_hyp_29716 F δ prop_fld_1244
  have hS := witt_subspace_le_lem_160 F
  have h_step_hyp_27092 : house (θ : F) ≤ Real.exp (3 * logDef_62 F) := by
    have h1 := exp_le_lem_578 F
    calc house (θ : F) ≤ finrankExpDef_4 F * house (δ : F) ^ 2 := h_step_hyp_34214
      _ ≤ Real.exp (logDef_62 F) * Real.exp (logDef_62 F) ^ 2 := by
          gcongr
          exact house_nonneg _
      _ = Real.exp (3 * logDef_62 F) := by
          rw [sq, ← Real.exp_add, ← Real.exp_add]
          congr 1
          ring
  obtain ⟨r, s, i₁, i₂, v, ℓ, hr, hi, artin_galois_eq_lem_4258, hoff, hP⟩ := h_step_hyp_55808 F K θ h_step_hyp_27092
  set g : ℕ := zmod_eq_of_measurable_lem F with h_step_hyp_44526
  have hg : 2 ≤ g := finrank_exp_le_lem F
  have hg1 : (2 : ℝ) ≤ g := by exact_mod_cast hg
  have hL : 0 ≤ Real.log ((K : ℝ) + 1) :=
    Real.log_nonneg (by linarith [(Nat.cast_nonneg K : (0 : ℝ) ≤ K)])
  set X : ℝ := logDef_62 F + Real.log ((K : ℝ) + 1) with h_step_hyp_37742
  have hX : 1 ≤ X := by linarith
  set Λ : ℝ := 2 * 10 ^ 6 * (g : ℝ) ^ 2 * X with h_step_hyp_38916
  have h_le_hyp_11190 : 0 ≤ (g : ℝ) ^ 2 * X := by positivity
  have h_le_hyp_9506 : X ≤ Λ := by
    have h4 : (1 : ℝ) ≤ 2 * 10 ^ 6 * (g : ℝ) ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right h4 (by linarith : (0 : ℝ) ≤ X)]
  have h_le_hyp_3414 : logDef_62 F ≤ Λ := by linarith
  have hsurj : Function.Surjective (value_2 s) := fun x => (hP.mvpolyPolyDef_368.lift x).imp fun c hc => hc.1
  have hrel := h_step_hyp_49848 F r s ℓ Λ δ hP h_mem_hyp_1576 (h_le_hyp_10266.trans (Real.exp_le_exp.mpr h_le_hyp_3414))
  have h_exists_hyp_356 : ∀ i, ∃ P, MatrixLinearTaylorNs6 2 (mvpolyPolyMvpolyDef_258 s P)
      (MvPolynomial.C δ * (MvPolynomial.X i : MvPolynomial (Fin r) (𝓞 F))) :=
    fun i => (hrel i).imp fun P h => h.1
  have hax := hθ r s i₁ v artin_galois_eq_lem_4258 hsurj h_exists_hyp_356
  have h_eq_hyp_4292 := fun m => h_step_hyp_26650 F r m s i₁ i₂ ℓ Λ δ hP hi prop_fld_1244 h_le_hyp_10266 h_exists_hyp_356 hax
  have h_step_hyp_7750 : 0 ≤ ℓ := hP.size.1
  have h_step_hyp_19148 : ℓ * r ≤ Λ := hP.size.2.1
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast Fin.pos i₁
  have h_le_hyp_11404 : ℓ ≤ Λ := by nlinarith
  have hn1 : 1 ≤ n := hn
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have h_le_hyp_11416 : (n : ℝ) ≤ (n : ℝ) ^ 6 := le_self_pow₀ hn' (by norm_num)
  have hk : 0 < 4 * n := by omega
  have h_step_hyp_58680 : 4 * n * Λ ≤ logDef_54 F n K := by
    unfold logDef_54
    rw [← h_step_hyp_44526, ← h_step_hyp_37742, h_step_hyp_38916]
    nlinarith [mul_le_mul_of_nonneg_right h_le_hyp_11416 h_le_hyp_11190, mul_nonneg (Nat.cast_nonneg n) h_le_hyp_11190]
  have h_step_hyp_49376 : 2 * Λ ≤ logDef_54 F n K := by
    have : 0 ≤ Λ := by positivity
    nlinarith
  have hT : ((2 * g + 3 : ℕ) : ℝ) ≤ coreArithmeticDef_722 F n := by
    unfold coreArithmeticDef_722
    rw [← h_step_hyp_44526]
    exact_mod_cast witt_subspace_le_lem_948 hn1 hg
  have h_dvd_hyp_98 : 8 * (finrank ℚ F : ℝ) ^ 2 ≤ Real.exp (coreArithmeticDef_722 F n) := by
    have hd : (finrank ℚ F : ℝ) ≤ 2 ^ g := by exact_mod_cast finrank_le_lem_288 F
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have deriv_coeff_nat_deg_le_lem_6 : (2 : ℝ) ^ (2 * g + 3) ≤ Real.exp ((2 * g + 3 : ℕ) : ℝ) := by
      rw [show ((2 * g + 3 : ℕ) : ℝ) = ((2 * g + 3 : ℕ) : ℝ) * 1 by ring, Real.exp_nat_mul]
      exact pow_le_pow_left₀ (by norm_num) h2 _
    calc 8 * (finrank ℚ F : ℝ) ^ 2 ≤ 8 * ((2 : ℝ) ^ g) ^ 2 := by gcongr
      _ = 2 ^ (2 * g + 3) := by ring
      _ ≤ _ := deriv_coeff_nat_deg_le_lem_6.trans (Real.exp_le_exp.mpr hT)
  have h_le_hyp_13444 : ∀ m, m ≤ n → Nonempty (MatrixDetStruct22 (fun j : Fin (r * (4 * n)) =>
      s (finProdFinEquiv.symm j).1) m ℓ (logDef_54 F n K)
        (n ^ 5 * logDef_62 F + coreArithmeticDef_722 F n)) := by
    intro m hm
    have hm' : (m : ℝ) ≤ n := by exact_mod_cast hm
    have h_dvd_hyp_100 : (m : ℝ) ≤ ((m : ℝ) + 1) ^ 5 :=
      (by linarith : (m : ℝ) ≤ m + 1).trans
        (le_self_pow₀ (by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]) (by norm_num))
    refine witt_subspace_nonempty_lem_2 ?_ ?_
      (h_eq_hyp_9296 F r m (4 * n) (4 * m) s ℓ _ _ (by omega) (by omega) h_step_hyp_7750 ?_ (h_eq_hyp_4292 m))
    · unfold logDef_54
      rw [← h_step_hyp_44526, ← h_step_hyp_37742]
      exact witt_subspace_le_lem_40 hm hn1 hg1 hX h_step_hyp_38916
    · have h1 : (m : ℝ) ^ 5 * logDef_62 F ≤ (n : ℝ) ^ 5 * logDef_62 F := by
        gcongr
      have h2 : 40 * (m : ℝ) ^ 4 * (r + g) * (r + 1) ^ m ≤ coreArithmeticDef_722 F n := by
        unfold coreArithmeticDef_722
        rw [← h_step_hyp_44526]
        exact_mod_cast witt_subspace_le_lem_1234 hm hn1 hr hg
      linarith
    · have hA : 0 ≤ ((m : ℝ) + 1) ^ 5 * (Λ + g) := by positivity
      calc ℓ * m ≤ Λ * m := mul_le_mul_of_nonneg_right h_le_hyp_11404 (Nat.cast_nonneg m)
        _ ≤ (Λ + g) * ((m : ℝ) + 1) ^ 5 :=
          mul_le_mul (by linarith) h_dvd_hyp_100 (Nat.cast_nonneg _) (by positivity)
        _ ≤ 500 * ((m : ℝ) + 1) ^ 5 * (Λ + g) := by nlinarith
  refine ⟨⟨r * (4 * n), ?_, fun j => s (finProdFinEquiv.symm j).1, ℓ, fun j => hP.inf_place_exp_le_lem_6 _, ?_,
    fun j u hu => hoff _ u hu, ?_, fun m hm => Classical.choice (h_le_hyp_13444 m hm)⟩⟩
  · calc r * (4 * n) ≤ 9 * g * (4 * n) := Nat.mul_le_mul_right _ hr
      _ = 36 * (n * g) := by ring
      _ ≤ 40 * (n * g) := Nat.mul_le_mul_right _ (by norm_num)
      _ = 40 * n * g := by ring
  · refine ⟨h_step_hyp_7750, ?_⟩
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right h_step_hyp_19148 (by positivity : (0 : ℝ) ≤ 4 * n)]
  · intro x
    obtain ⟨c, hc, h_step_hyp_22396⟩ := h_step_hyp_58250 F r s ℓ Λ hP x
    obtain ⟨c', hc', h_step_hyp_3396⟩ := witt_subspace_eq_lem_3020 hk s
      (add_nonneg (mul_nonneg (by positivity) (house_nonneg _)) (Real.exp_pos _).le) c h_step_hyp_22396
    refine ⟨c', hc'.trans hc, fun J => (h_step_hyp_3396 J).trans ?_⟩
    have h0 := house_nonneg ((x : 𝓞 F) : F)
    have := Real.exp_le_exp.mpr h_step_hyp_49376
    nlinarith [mul_le_mul_of_nonneg_right h_dvd_hyp_98 h0]

end Arithmetic2.AllDegreesForm
