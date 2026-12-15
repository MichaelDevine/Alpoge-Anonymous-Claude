import Proofs.CoreArithmetic.PolynomialRingsNs10PolynomialRingsPred54

noncomputable section

namespace Arithmetic2.MilnorWood.CoreArithmeticNs2162.PolynomialRingsNs10

open Set Filter Topology Metric
open Genus (small WittSubspaceStruct108)
open WittSubspaceLawsNs2 (mvpolyPolyMvpolyDef nat_deg_exists_lem_2 IsSumMatrixLtPred)
open Genus (small WittSubspaceStruct108)
open WittSubspaceLawsNs2 (mvpolyPolyMvpolyDef nat_deg_exists_lem_2 IsSumMatrixLtPred)

namespace CoreArithmeticNs902

theorem norm_eventually_lem_14 {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (coeff_ne_zero_of_val_lem : ∀ᶠ s in 𝓝[≠] (0 : ℂ), f s ≠ 0) :
    ∃ m : ℕ, ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∀ᶠ s in 𝓝 (0 : ℂ),
      a * ‖s‖ ^ m ≤ ‖f s‖ ∧ ‖f s‖ ≤ b * ‖s‖ ^ m := by
  have hnz : ¬ ∀ᶠ z in 𝓝 (0 : ℂ), f z = 0 := by
    intro h
    obtain ⟨z, hz⟩ := (coeff_ne_zero_of_val_lem.and (nhdsWithin_le_nhds h)).exists
    exact hz.1 hz.2
  obtain ⟨n, u, hu, hu0, hfu⟩ := hf.exists_eventuallyEq_pow_smul_nonzero_iff.mpr hnz
  have hpos : 0 < ‖u 0‖ := norm_pos_iff.mpr hu0
  have hc := hu.continuousAt.norm
  have h1 : ∀ᶠ z in 𝓝 (0 : ℂ), ‖u 0‖ / 2 < ‖u z‖ := hc.eventually (lt_mem_nhds (by linarith))
  have h2 : ∀ᶠ z in 𝓝 (0 : ℂ), ‖u z‖ < 2 * ‖u 0‖ := hc.eventually (gt_mem_nhds (by linarith))
  refine ⟨n, ‖u 0‖ / 2, by positivity, 2 * ‖u 0‖, by positivity, ?_⟩
  filter_upwards [hfu, h1, h2] with z hz matrix_linear_eq_lem_13028 hz2
  rw [hz, sub_zero, smul_eq_mul, norm_mul, norm_pow]
  have := pow_nonneg (norm_nonneg z) n
  constructor <;> nlinarith

theorem matrix_linear_exists_of_poly_lem {N : ℕ} (hN : 0 < N) {P : ℂ → Prop} (h : ∀ᶠ s in 𝓝[≠] (0 : ℂ), P (s ^ N)) :
    ∀ᶠ t in 𝓝[≠] (0 : ℂ), P t := by
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h ⊢
  obtain ⟨ε, hε, hP⟩ := h
  refine ⟨ε ^ N, by positivity, fun t ht matrix_linear_exists_lem_1318 => ?_⟩
  obtain ⟨s, rfl⟩ := IsAlgClosed.exists_pow_nat_eq t hN
  refine hP ?_ ?_
  · rw [dist_zero_right] at ht ⊢
    rw [norm_pow] at ht
    exact (pow_lt_pow_iff_left₀ (norm_nonneg _) hε.le hN.ne').mp ht
  · simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at matrix_linear_exists_lem_1318 ⊢
    rintro rfl
    exact matrix_linear_exists_lem_1318 (zero_pow hN.ne')

theorem core_arithmetic_eq_lem_25832 {q : ℝ} (hq : 0 < q) {N : ℕ} (hN : 0 < N) (w m : ℕ) (e : ℤ) :
    (q ^ N) ^ ((w : ℝ) * ((e : ℝ) / N + (m : ℝ) / N)) = (q ^ (e : ℝ) * q ^ m) ^ w := by
  rw [← Real.rpow_natCast_mul hq.le]
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have : (N : ℝ) * ((w : ℝ) * ((e : ℝ) / N + (m : ℝ) / N)) = ((e : ℝ) + (m : ℝ)) * (w : ℕ) := by
    field_simp
  rw [this, Real.rpow_mul_natCast hq.le, Real.rpow_add hq, Real.rpow_natCast]

theorem core_arithmetic_eq_lem_1626 {q : ℝ} (hq : 0 < q) {N : ℕ} (hN : 0 < N) (P m : ℕ) (e : ℤ) :
    (q ^ N) ^ (2 * ((P : ℝ) * ((e : ℝ) / N) - (m : ℝ) / N)) * (q ^ m) ^ 2 =
      (q ^ (e : ℝ)) ^ (2 * P) := by
  rw [← Real.rpow_natCast_mul hq.le, ← Real.rpow_mul_natCast hq.le, ← pow_mul,
    ← Real.rpow_natCast q (m * 2), ← Real.rpow_add hq]
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  congr 1
  push_cast
  field_simp
  ring

theorem matrixDef_808 {N : ℕ} (hN : 0 < N) {e : ℤ} {m k : ℕ} {a B : ℝ} (ha : 0 < a)
    {y polynomial_rings_eq_lem sp : ℂ → ℂ} (mvpoly_poly_submodule_exists_lem_6 : ∀ s : ℂ, s ≠ 0 → ‖sp s‖ = ‖s‖ ^ (e : ℝ))
    (hB : ∀ᶠ s in 𝓝[≠] (0 : ℂ), ‖(sp s * polynomial_rings_eq_lem s) ^ k * y (s ^ N)‖ ≤ B)
    (hmi : ∀ᶠ s in 𝓝[≠] (0 : ℂ), a * ‖s‖ ^ m ≤ ‖polynomial_rings_eq_lem s‖) :
    ∀ᶠ t in 𝓝[≠] (0 : ℂ), ‖y t‖ * ‖t‖ ^ ((k : ℝ) * ((e : ℝ) / N + (m : ℝ) / N)) ≤ B / a ^ k := by
  refine matrix_linear_exists_of_poly_lem hN ?_
  filter_upwards [hB, hmi, self_mem_nhdsWithin] with s hs hab hs0
  have h_ne_zero_hyp_1960 : s ≠ 0 := hs0
  have hq : 0 < ‖s‖ := norm_pos_iff.mpr h_ne_zero_hyp_1960
  rw [norm_pow, core_arithmetic_eq_lem_25832 hq hN, le_div_iff₀ (by positivity)]
  calc ‖y (s ^ N)‖ * (‖s‖ ^ (e : ℝ) * ‖s‖ ^ m) ^ k * a ^ k
      = ‖y (s ^ N)‖ * (‖s‖ ^ (e : ℝ) * (a * ‖s‖ ^ m)) ^ k := by ring
    _ ≤ ‖y (s ^ N)‖ * (‖s‖ ^ (e : ℝ) * ‖polynomial_rings_eq_lem s‖) ^ k := by gcongr
    _ = ‖(sp s * polynomial_rings_eq_lem s) ^ k * y (s ^ N)‖ := by
        rw [norm_mul, norm_pow, norm_mul, mvpoly_poly_submodule_exists_lem_6 s h_ne_zero_hyp_1960]; ring
    _ ≤ B := hs

end CoreArithmeticNs902

theorem CoreArithmeticNs902 : IsLinearRecurrenceEqPred56 := by
  intro hE h_step_hyp_14024 g n N e M M' hg hM hC
  obtain ⟨hN, r, hr, hdiff, zmodDef_48, Φ, hcont, hiso⟩ := hM
  set μ : ℂ → ℂˣ := fun s => if h : s = 0 then 1 else Units.mk0 s h ^ e with hμ
  have h_step_hyp_28162 : ∀ s : ℂ, s ≠ 0 → ‖((μ s : ℂˣ) : ℂ)‖ = ‖s‖ ^ (e : ℝ) := by
    intro s hs
    simp only [hμ, hs, ↓reduceDIte, Units.val_zpow_eq_zpow_val, Units.val_mk0, norm_zpow,
      Real.rpow_intCast]
  have val_fld_5594 : M ((0 : ℂ) ^ N) = M 0 := by rw [zero_pow hN.ne']
  have h_step_hyp_47996 : ∀ᶠ s in 𝓝[≠] (0 : ℂ), s ≠ 0 ∧ ‖s‖ < r := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (ball_mem_nhds (0 : ℂ) hr)]
      with s hs hs'
    exact ⟨hs, by simpa using hs'⟩
  have h_step_hyp_44104 : ∀ s : ℂ, s ≠ 0 → ‖s‖ < r → (M (s ^ N)).MatrixLinearNs62 (M' s) (μ s) (Φ s) := by
    intro s hs hsr
    have := hiso (Units.mk0 s hs) hsr
    simpa [hμ, hs] using this
  have hdisc : WittSubspaceLawsNs2.IsDiffOnDiffExistsPred fun s => (M' s).toCoreArithmeticNs2430 :=
    ⟨r, hr, fun j w => hdiff (Sum.inl (j, w)), fun s hs => ⟨(zmodDef_48 s hs).1, (zmodDef_48 s hs).2.1⟩⟩
  have val_fld_2310 := fun j w => hE.val_fld_6536 g (fun s => (M (s ^ N)).toCoreArithmeticNs2430)
    (fun s => (M' s).toCoreArithmeticNs2430) μ j w hg hdisc (by
      filter_upwards [h_step_hyp_47996] with s hs
      have hf := (hC (s ^ N)).1.1
      refine ⟨hf.1, hf.2.1, hf.2.2.1, ?_, Φ s, (h_step_hyp_44104 s hs.1 hs.2).1⟩
      simp only [val_fld_5594]; exact hf.2.2.2)
  obtain ⟨han, -⟩ := val_fld_2310 0 0
  obtain ⟨m, a, ha, b, hb, hab⟩ := CoreArithmeticNs902.norm_eventually_lem_14 han (by
    obtain ⟨B, hB⟩ := (val_fld_2310 0 0).2
    exact hB.mono fun s hs => hs.1)
  simp only [val_fld_5594] at hab
  have hmi : ∀ᶠ s in 𝓝[≠] (0 : ℂ), a * ‖s‖ ^ m ≤ ‖mvpolyPolyMvpolyDef (M' s).toCoreArithmeticNs2430 (M 0).toCoreArithmeticNs2430‖ := by
    filter_upwards [nhdsWithin_le_nhds hab] with s hs using hs.1
  have h_eq_hyp_9046 := fun i j => h_step_hyp_14024 g n (fun s => M (s ^ N)) M' μ r i j hg hr hdiff zmodDef_48 (by
      filter_upwards [h_step_hyp_47996] with s hs
      refine ⟨?_, Φ s, h_step_hyp_44104 s hs.1 hs.2⟩
      simp only [val_fld_5594]; exact (hC _).1)
  have h_step_hyp_22058 : ∀ s, mvpolyPolyMvpolyDef (M' s).toCoreArithmeticNs2430 (M (s ^ N)).toCoreArithmeticNs2430 =
      mvpolyPolyMvpolyDef (M' s).toCoreArithmeticNs2430 (M 0).toCoreArithmeticNs2430 := by
    intro s; simp only [mvpolyPolyMvpolyDef, nat_deg_exists_lem_2, (hC (s ^ N)).1.1.2.2.2]
  have hpos : ∀ s, ∑ a, nat_deg_exists_lem_2 (M (s ^ N)).toCoreArithmeticNs2430 a = ∑ a, nat_deg_exists_lem_2 (M 0).toCoreArithmeticNs2430 a := by
    intro s; simp only [nat_deg_exists_lem_2, (hC (s ^ N)).1.1.2.2.2]
  refine ⟨(m : ℝ) / N, by positivity, fun p => ?_, ?_⟩
  · rcases p with ⟨j, w⟩ | ⟨i, j⟩
    · rcases lt_or_ge w 0 with hw | hw
      · refine ⟨0, Filter.Eventually.of_forall fun s => ?_⟩
        have h0 : (M s).wittSubspaceDef_20 (Sum.inl (j, w)) = 0 := (hC s).1.1.2.1 j w hw
        rw [h0, norm_zero, zero_mul]
      · obtain ⟨w', rfl⟩ := Int.eq_ofNat_of_zero_le hw
        obtain ⟨-, B, hB⟩ := val_fld_2310 j w'
        have hw' : (WittSubspaceNs16.mvpolyPolyIdealDef (Sum.inl (j, (w' : ℤ)) : WittSubspaceNs16 n)).toNat = w' := by
          simp [WittSubspaceNs16.mvpolyPolyIdealDef]
        refine ⟨B / a ^ w', ?_⟩
        rw [hw']
        refine CoreArithmeticNs902.matrixDef_808 hN ha (y := fun t => (M t).wittSubspaceDef_20 (Sum.inl (j, (w' : ℤ))))
          (sp := fun s => ((μ s : ℂˣ) : ℂ)) h_step_hyp_28162 ?_ hmi
        filter_upwards [hB] with s hs
        simp only [val_fld_5594] at hs
        exact hs.2
    · obtain ⟨B, hB⟩ := h_eq_hyp_9046 i j
      have hw' : (WittSubspaceNs16.mvpolyPolyIdealDef (Sum.inr (i, j) : WittSubspaceNs16 n)).toNat = j := by
        simp [WittSubspaceNs16.mvpolyPolyIdealDef]
      refine ⟨B / a ^ j, ?_⟩
      rw [hw']
      refine CoreArithmeticNs902.matrixDef_808 hN ha (y := fun t => (M t).wittSubspaceDef_20 (Sum.inr (i, j)))
        (sp := fun s => ((μ s : ℂˣ) : ℂ)) h_step_hyp_28162 ?_ hmi
      filter_upwards [hB] with s hs
      simp only [val_fld_5594] at hs
      exact hs
  · obtain ⟨c, hc, h_le_hyp_11060⟩ := hE.val_fld_5924 g (fun s => (M' s).toCoreArithmeticNs2430) hg hdisc
    refine ⟨c / b ^ 2, by positivity, CoreArithmeticNs902.matrix_linear_exists_of_poly_lem hN ?_⟩
    obtain ⟨-, B, hB⟩ := val_fld_2310 0 0
    filter_upwards [hB, h_step_hyp_47996, nhdsWithin_le_nhds hab, nhdsWithin_le_nhds h_le_hyp_11060]
      with s hs hs' hab' h_le_hyp_13476 H hH
    simp only [val_fld_5594] at hs
    have hq : 0 < ‖s‖ := norm_pos_iff.mpr hs'.1
    have hsr : s ∈ ball (0 : ℂ) r := mem_ball_zero_iff.mpr hs'.2
    have hf := (hC (s ^ N)).1.1
    have hiS := h_step_hyp_44104 s hs'.1 hs'.2
    have hint' : IsIntegrallyClosed (M' s).ring := by
      have h1 := (hC (s ^ N)).2
      rw [← hiS.1.2]
      exact @IsIntegrallyClosed.of_equiv _ _ _ _
        ((Φ s).subalgebraMap (M (s ^ N)).ring).toRingEquiv h1
    obtain ⟨H', h_lt_hyp_1960⟩ := (hE.val_fld_1956 g (M' s).toCoreArithmeticNs2430 (zmodDef_48 s hsr).2.1 hint').1
    have heq := (hE.val_fld_1956 g (M (s ^ N)).toCoreArithmeticNs2430 hf.1 (hC _).2).2 (M' s).toCoreArithmeticNs2430 (μ s) (Φ s)
      H H' hf.2.1 (zmodDef_48 s hsr).2.1 hiS.1 hH h_lt_hyp_1960
    rw [h_step_hyp_22058, hpos, h_step_hyp_28162 s hs'.1] at heq
    have hc' := h_le_hyp_13476 H' h_lt_hyp_1960
    have h_lt_hyp_344 : 0 < ‖mvpolyPolyMvpolyDef (M' s).toCoreArithmeticNs2430 (M 0).toCoreArithmeticNs2430‖ := norm_pos_iff.mpr hs.1
    have key := CoreArithmeticNs902.core_arithmetic_eq_lem_1626 hq hN (∑ a, nat_deg_exists_lem_2 (M 0).toCoreArithmeticNs2430 a) m e
    rw [norm_pow]
    set X := (‖s‖ ^ N) ^ (2 * (((∑ a, nat_deg_exists_lem_2 (M 0).toCoreArithmeticNs2430 a : ℕ) : ℝ) * ((e : ℝ) / N)
      - (m : ℝ) / N))
    set Y := ‖s‖ ^ m
    set A2 := (‖s‖ ^ (e : ℝ)) ^ (2 * ∑ a, nat_deg_exists_lem_2 (M 0).toCoreArithmeticNs2430 a)
    set polynomial_rings_eq_lem := ‖mvpolyPolyMvpolyDef (M' s).toCoreArithmeticNs2430 (M 0).toCoreArithmeticNs2430‖
    have hA : A2 * c ≤ A2 * H'.det.re := mul_le_mul_of_nonneg_left hc' (by positivity)
    have h_le_hyp_3482 : polynomial_rings_eq_lem ^ 2 ≤ (b * Y) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hab'.2 2
    have polynomial_rings_eq_lem_496 : b ≠ 0 := hb.ne'
    refine le_of_mul_le_mul_right ?_ (pow_pos h_lt_hyp_344 2)
    calc c / b ^ 2 * X * polynomial_rings_eq_lem ^ 2 ≤ c / b ^ 2 * X * (b * Y) ^ 2 := by gcongr
      _ = c * (X * Y ^ 2) := by field_simp
      _ = A2 * c := by rw [key]; ring
      _ ≤ A2 * H'.det.re := hA
      _ = H.det.re * polynomial_rings_eq_lem ^ 2 := heq.symm

end Arithmetic2.MilnorWood.CoreArithmeticNs2162.PolynomialRingsNs10
