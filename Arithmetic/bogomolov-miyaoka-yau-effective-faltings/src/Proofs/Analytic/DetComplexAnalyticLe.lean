import Proofs.Calculus.DetComplexDeriv

noncomputable section

namespace aux_sym_5167.aux_sym_7962.AuxNs3697.AuxNs32

open Set Filter Topology Metric
open AuxNs3968 (small ringHomDef_49)
open aux_sym_3661 (aux_sym_14 aux_sym_233 polyMatrixComplexDef_2)
open AuxNs3968 (small ringHomDef_49)
open aux_sym_3661 (aux_sym_14 aux_sym_233 polyMatrixComplexDef_2)

namespace AuxNs1668

theorem complex_eventually_le_of_analytic_lem {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (aux_sym_8036 : ∀ᶠ s in 𝓝[≠] (0 : ℂ), f s ≠ 0) :
    ∃ m : ℕ, ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∀ᶠ s in 𝓝 (0 : ℂ),
      a * ‖s‖ ^ m ≤ ‖f s‖ ∧ ‖f s‖ ≤ b * ‖s‖ ^ m := by
  have hnz : ¬ ∀ᶠ z in 𝓝 (0 : ℂ), f z = 0 := by
    intro h
    obtain ⟨z, hz⟩ := (aux_sym_8036.and (nhdsWithin_le_nhds h)).exists
    exact hz.1 hz.2
  obtain ⟨n, u, hu, hu0, hfu⟩ := hf.exists_eventuallyEq_pow_smul_nonzero_iff.mpr hnz
  have hpos : 0 < ‖u 0‖ := norm_pos_iff.mpr hu0
  have hc := hu.continuousAt.norm
  have h1 : ∀ᶠ z in 𝓝 (0 : ℂ), ‖u 0‖ / 2 < ‖u z‖ := hc.eventually (lt_mem_nhds (by linarith))
  have h2 : ∀ᶠ z in 𝓝 (0 : ℂ), ‖u z‖ < 2 * ‖u 0‖ := hc.eventually (gt_mem_nhds (by linarith))
  refine ⟨n, ‖u 0‖ / 2, by positivity, 2 * ‖u 0‖, by positivity, ?_⟩
  filter_upwards [hfu, h1, h2] with z hz aux_sym_10234 hz2
  rw [hz, sub_zero, smul_eq_mul, norm_mul, norm_pow]
  have := pow_nonneg (norm_nonneg z) n
  constructor <;> nlinarith

theorem aux_sym_196 {N : ℕ} (hN : 0 < N) {P : ℂ → Prop} (h : ∀ᶠ s in 𝓝[≠] (0 : ℂ), P (s ^ N)) :
    ∀ᶠ t in 𝓝[≠] (0 : ℂ), P t := by
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h ⊢
  obtain ⟨ε, hε, hP⟩ := h
  refine ⟨ε ^ N, by positivity, fun t ht aux_sym_9449 => ?_⟩
  obtain ⟨s, rfl⟩ := IsAlgClosed.exists_pow_nat_eq t hN
  refine hP ?_ ?_
  · rw [dist_zero_right] at ht ⊢
    rw [norm_pow] at ht
    exact (pow_lt_pow_iff_left₀ (norm_nonneg _) hε.le hN.ne').mp ht
  · simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at aux_sym_9449 ⊢
    rintro rfl
    exact aux_sym_9449 (zero_pow hN.ne')

theorem aux_eq_lem_16664 {q : ℝ} (hq : 0 < q) {N : ℕ} (hN : 0 < N) (w m : ℕ) (e : ℤ) :
    (q ^ N) ^ ((w : ℝ) * ((e : ℝ) / N + (m : ℝ) / N)) = (q ^ (e : ℝ) * q ^ m) ^ w := by
  rw [← Real.rpow_natCast_mul hq.le]
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have : (N : ℝ) * ((w : ℝ) * ((e : ℝ) / N + (m : ℝ) / N)) = ((e : ℝ) + (m : ℝ)) * (w : ℕ) := by
    field_simp
  rw [this, Real.rpow_mul_natCast hq.le, Real.rpow_add hq, Real.rpow_natCast]

theorem aux_lem_2271 {q : ℝ} (hq : 0 < q) {N : ℕ} (hN : 0 < N) (P m : ℕ) (e : ℤ) :
    (q ^ N) ^ (2 * ((P : ℝ) * ((e : ℝ) / N) - (m : ℝ) / N)) * (q ^ m) ^ 2 =
      (q ^ (e : ℝ)) ^ (2 * P) := by
  rw [← Real.rpow_natCast_mul hq.le, ← Real.rpow_mul_natCast hq.le, ← pow_mul,
    ← Real.rpow_natCast q (m * 2), ← Real.rpow_add hq]
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  congr 1
  push_cast
  field_simp
  ring

theorem aux_sym_9348 {N : ℕ} (hN : 0 < N) {e : ℤ} {m k : ℕ} {a B : ℝ} (ha : 0 < a)
    {y aux_sym_3 sp : ℂ → ℂ} (aux_sym_2720 : ∀ s : ℂ, s ≠ 0 → ‖sp s‖ = ‖s‖ ^ (e : ℝ))
    (hB : ∀ᶠ s in 𝓝[≠] (0 : ℂ), ‖(sp s * aux_sym_3 s) ^ k * y (s ^ N)‖ ≤ B)
    (hmi : ∀ᶠ s in 𝓝[≠] (0 : ℂ), a * ‖s‖ ^ m ≤ ‖aux_sym_3 s‖) :
    ∀ᶠ t in 𝓝[≠] (0 : ℂ), ‖y t‖ * ‖t‖ ^ ((k : ℝ) * ((e : ℝ) / N + (m : ℝ) / N)) ≤ B / a ^ k := by
  refine aux_sym_196 hN ?_
  filter_upwards [hB, hmi, self_mem_nhdsWithin] with s hs hab hs0
  have h_step_52723 : s ≠ 0 := hs0
  have hq : 0 < ‖s‖ := norm_pos_iff.mpr h_step_52723
  rw [norm_pow, aux_eq_lem_16664 hq hN, le_div_iff₀ (by positivity)]
  calc ‖y (s ^ N)‖ * (‖s‖ ^ (e : ℝ) * ‖s‖ ^ m) ^ k * a ^ k
      = ‖y (s ^ N)‖ * (‖s‖ ^ (e : ℝ) * (a * ‖s‖ ^ m)) ^ k := by ring
    _ ≤ ‖y (s ^ N)‖ * (‖s‖ ^ (e : ℝ) * ‖aux_sym_3 s‖) ^ k := by gcongr
    _ = ‖(sp s * aux_sym_3 s) ^ k * y (s ^ N)‖ := by
        rw [norm_mul, norm_pow, norm_mul, aux_sym_2720 s h_step_52723]; ring
    _ ≤ B := hs

end AuxNs1668

theorem AuxNs1668 : auxDef_3788 := by
  intro hE h_step_12375 g n N e M M' hg hM hC
  obtain ⟨hN, r, hr, hdiff, aux_sym_1515, Φ, hcont, hiso⟩ := hM
  set μ : ℂ → ℂˣ := fun s => if h : s = 0 then 1 else Units.mk0 s h ^ e with hμ
  have h_step_24898 : ∀ s : ℂ, s ≠ 0 → ‖((μ s : ℂˣ) : ℂ)‖ = ‖s‖ ^ (e : ℝ) := by
    intro s hs
    simp only [hμ, hs, ↓reduceDIte, Units.val_zpow_eq_zpow_val, Units.val_mk0, norm_zpow,
      Real.rpow_intCast]
  have aux_sym_9176 : M ((0 : ℂ) ^ N) = M 0 := by rw [zero_pow hN.ne']
  have h_step_42453 : ∀ᶠ s in 𝓝[≠] (0 : ℂ), s ≠ 0 ∧ ‖s‖ < r := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (ball_mem_nhds (0 : ℂ) hr)]
      with s hs hs'
    exact ⟨hs, by simpa using hs'⟩
  have h_step_38961 : ∀ s : ℂ, s ≠ 0 → ‖s‖ < r → (M (s ^ N)).AuxNs199 (M' s) (μ s) (Φ s) := by
    intro s hs hsr
    have := hiso (Units.mk0 s hs) hsr
    simpa [hμ, hs] using this
  have hdisc : aux_sym_3661.complexDerivDistDef_4 fun s => (M' s).toAuxStruct209 :=
    ⟨r, hr, fun j w => hdiff (Sum.inl (j, w)), fun s hs => ⟨(aux_sym_1515 s hs).1, (aux_sym_1515 s hs).2.1⟩⟩
  have aux_sym_3868 := fun j w => hE.aux_sym_10641 g (fun s => (M (s ^ N)).toAuxStruct209)
    (fun s => (M' s).toAuxStruct209) μ j w hg hdisc (by
      filter_upwards [h_step_42453] with s hs
      have hf := (hC (s ^ N)).1.1
      refine ⟨hf.1, hf.2.1, hf.2.2.1, ?_, Φ s, (h_step_38961 s hs.1 hs.2).1⟩
      simp only [aux_sym_9176]; exact hf.2.2.2)
  obtain ⟨han, -⟩ := aux_sym_3868 0 0
  obtain ⟨m, a, ha, b, hb, hab⟩ := AuxNs1668.complex_eventually_le_of_analytic_lem han (by
    obtain ⟨B, hB⟩ := (aux_sym_3868 0 0).2
    exact hB.mono fun s hs => hs.1)
  simp only [aux_sym_9176] at hab
  have hmi : ∀ᶠ s in 𝓝[≠] (0 : ℂ), a * ‖s‖ ^ m ≤ ‖aux_sym_14 (M' s).toAuxStruct209 (M 0).toAuxStruct209‖ := by
    filter_upwards [nhdsWithin_le_nhds hab] with s hs using hs.1
  have h_step_51742 := fun i j => h_step_12375 g n (fun s => M (s ^ N)) M' μ r i j hg hr hdiff aux_sym_1515 (by
      filter_upwards [h_step_42453] with s hs
      refine ⟨?_, Φ s, h_step_38961 s hs.1 hs.2⟩
      simp only [aux_sym_9176]; exact (hC _).1)
  have h_step_19501 : ∀ s, aux_sym_14 (M' s).toAuxStruct209 (M (s ^ N)).toAuxStruct209 =
      aux_sym_14 (M' s).toAuxStruct209 (M 0).toAuxStruct209 := by
    intro s; simp only [aux_sym_14, aux_sym_233, (hC (s ^ N)).1.1.2.2.2]
  have hpos : ∀ s, ∑ a, aux_sym_233 (M (s ^ N)).toAuxStruct209 a = ∑ a, aux_sym_233 (M 0).toAuxStruct209 a := by
    intro s; simp only [aux_sym_233, (hC (s ^ N)).1.1.2.2.2]
  refine ⟨(m : ℝ) / N, by positivity, fun p => ?_, ?_⟩
  · rcases p with ⟨j, w⟩ | ⟨i, j⟩
    · rcases lt_or_ge w 0 with hw | hw
      · refine ⟨0, Filter.Eventually.of_forall fun s => ?_⟩
        have h0 : (M s).aux_sym_201 (Sum.inl (j, w)) = 0 := (hC s).1.1.2.1 j w hw
        rw [h0, norm_zero, zero_mul]
      · obtain ⟨w', rfl⟩ := Int.eq_ofNat_of_zero_le hw
        obtain ⟨-, B, hB⟩ := aux_sym_3868 j w'
        have hw' : (AuxNs73.aux_sym_257 (Sum.inl (j, (w' : ℤ)) : AuxNs73 n)).toNat = w' := by
          simp [AuxNs73.aux_sym_257]
        refine ⟨B / a ^ w', ?_⟩
        rw [hw']
        refine AuxNs1668.aux_sym_9348 hN ha (y := fun t => (M t).aux_sym_201 (Sum.inl (j, (w' : ℤ))))
          (sp := fun s => ((μ s : ℂˣ) : ℂ)) h_step_24898 ?_ hmi
        filter_upwards [hB] with s hs
        simp only [aux_sym_9176] at hs
        exact hs.2
    · obtain ⟨B, hB⟩ := h_step_51742 i j
      have hw' : (AuxNs73.aux_sym_257 (Sum.inr (i, j) : AuxNs73 n)).toNat = j := by
        simp [AuxNs73.aux_sym_257]
      refine ⟨B / a ^ j, ?_⟩
      rw [hw']
      refine AuxNs1668.aux_sym_9348 hN ha (y := fun t => (M t).aux_sym_201 (Sum.inr (i, j)))
        (sp := fun s => ((μ s : ℂˣ) : ℂ)) h_step_24898 ?_ hmi
      filter_upwards [hB] with s hs
      simp only [aux_sym_9176] at hs
      exact hs
  · obtain ⟨c, hc, h_step_39626⟩ := hE.aux_sym_9698 g (fun s => (M' s).toAuxStruct209) hg hdisc
    refine ⟨c / b ^ 2, by positivity, AuxNs1668.aux_sym_196 hN ?_⟩
    obtain ⟨-, B, hB⟩ := aux_sym_3868 0 0
    filter_upwards [hB, h_step_42453, nhdsWithin_le_nhds hab, nhdsWithin_le_nhds h_step_39626]
      with s hs hs' hab' h_step_48590 H hH
    simp only [aux_sym_9176] at hs
    have hq : 0 < ‖s‖ := norm_pos_iff.mpr hs'.1
    have hsr : s ∈ ball (0 : ℂ) r := mem_ball_zero_iff.mpr hs'.2
    have hf := (hC (s ^ N)).1.1
    have hiS := h_step_38961 s hs'.1 hs'.2
    have hint' : IsIntegrallyClosed (M' s).ring := by
      have h1 := (hC (s ^ N)).2
      rw [← hiS.1.2]
      exact @IsIntegrallyClosed.of_equiv _ _ _ _
        ((Φ s).subalgebraMap (M (s ^ N)).ring).toRingEquiv h1
    obtain ⟨H', h_step_47210⟩ := (hE.aux_sym_3381 g (M' s).toAuxStruct209 (aux_sym_1515 s hsr).2.1 hint').1
    have heq := (hE.aux_sym_3381 g (M (s ^ N)).toAuxStruct209 hf.1 (hC _).2).2 (M' s).toAuxStruct209 (μ s) (Φ s)
      H H' hf.2.1 (aux_sym_1515 s hsr).2.1 hiS.1 hH h_step_47210
    rw [h_step_19501, hpos, h_step_24898 s hs'.1] at heq
    have hc' := h_step_48590 H' h_step_47210
    have h_step_8699 : 0 < ‖aux_sym_14 (M' s).toAuxStruct209 (M 0).toAuxStruct209‖ := norm_pos_iff.mpr hs.1
    have key := AuxNs1668.aux_lem_2271 hq hN (∑ a, aux_sym_233 (M 0).toAuxStruct209 a) m e
    rw [norm_pow]
    set X := (‖s‖ ^ N) ^ (2 * (((∑ a, aux_sym_233 (M 0).toAuxStruct209 a : ℕ) : ℝ) * ((e : ℝ) / N)
      - (m : ℝ) / N))
    set Y := ‖s‖ ^ m
    set A2 := (‖s‖ ^ (e : ℝ)) ^ (2 * ∑ a, aux_sym_233 (M 0).toAuxStruct209 a)
    set aux_sym_3 := ‖aux_sym_14 (M' s).toAuxStruct209 (M 0).toAuxStruct209‖
    have hA : A2 * c ≤ A2 * H'.det.re := mul_le_mul_of_nonneg_left hc' (by positivity)
    have h_step_12663 : aux_sym_3 ^ 2 ≤ (b * Y) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hab'.2 2
    have aux_sym_989 : b ≠ 0 := hb.ne'
    refine le_of_mul_le_mul_right ?_ (pow_pos h_step_8699 2)
    calc c / b ^ 2 * X * aux_sym_3 ^ 2 ≤ c / b ^ 2 * X * (b * Y) ^ 2 := by gcongr
      _ = c * (X * Y ^ 2) := by field_simp
      _ = A2 * c := by rw [key]; ring
      _ ≤ A2 * H'.det.re := hA
      _ = H.det.re * aux_sym_3 ^ 2 := heq.symm

end aux_sym_5167.aux_sym_7962.AuxNs3697.AuxNs32
