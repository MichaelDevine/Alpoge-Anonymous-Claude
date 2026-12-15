module
public import Proofs.ArtinGalois.SchemesCurvesNs564ArtinGaloisEqPart2
public import Proofs.ConvexMeasure.ArtinGaloisNs2494ConvexMeasureLt
public import Proofs.ConvexMeasure.ArtinGaloisNs1624ConvexMeasureLt
public import Proofs.ArtinGalois.SchemesCurvesNs564ArtinGaloisLePart14

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs968.ArtinGaloisNs2864
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

section CoreArithmeticNs3722

variable {E : SchemesCurvesNs564 L}

theorem artin_galois_le_lem_3090 (sc : CoreArithmeticNs3364) : 1 ≤ sc.Y := by
  obtain ⟨P, hP⟩ : sc.ω.S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have := sc.ω.artin_galois_eq_of_sum_lem_26
    rw [h, Finset.sum_empty] at this
    norm_num at this
  have h7 : (7 : ℝ) ≤ (P : ℕ) := by exact_mod_cast sc.ω.prop_fld_2172 P hP
  linarith [(sc.computable_exists_lem_38 P hP).2]

theorem artin_galois_le_lem_3284 (E : SchemesCurvesNs564 L) : 1 ≤ E.Υ := Nat.one_le_pow _ _ (Nat.pos_of_ne_zero E.p.1.P.prop.ne_zero)

theorem card_le_lem_138 (E : SchemesCurvesNs564 L) : (5 : ℝ) ≤ E.Z := by
  have hc : Fintype.card E.w.D = Nat.card (L ≃ₐ[ℚ] L) := by
    rw [IsGalois.card_aut_eq_finrank, Module.finrank_eq_card_basis E.w.b]
  have hd : 1 ≤ Fintype.card E.w.D := by
    rw [hc]
    exact Nat.card_pos
  have h5 : (5 : ℝ) ≤ ((E.p.1.P : ℕ) : ℝ) := by exact_mod_cast E.core_arithmetic_le_lem_6742
  calc (5 : ℝ) ≤ ((E.p.1.P : ℕ) : ℝ) := h5
    _ ≤ ((E.p.1.P : ℕ) : ℝ) ^ Fintype.card E.w.D := le_self_pow₀ (by linarith) (by omega)
    _ ≤ E.Z := E.pow_le

theorem exp_le_lem_556 (E : SchemesCurvesNs564 L) : Real.exp (E.Z ^ 2) ≤ (E.top : ℝ) := by
  have IsConvexMeasureExistsPred82 := card_le_lem_138 E
  have hP : (3 : ℝ) ≤ ((E.p.1.P : ℕ) : ℝ) := by
    have := E.core_arithmetic_le_lem_6742
    exact_mod_cast (by omega : 3 ≤ (E.p.1.P : ℕ))
  have h_le_hyp_6742 : E.Z ^ 2 ≤ (⌈E.Z ^ 5⌉₊ : ℝ) :=
    le_trans (pow_le_pow_right₀ (by linarith) (by norm_num)) (Nat.le_ceil _)
  calc Real.exp (E.Z ^ 2) ≤ Real.exp (⌈E.Z ^ 5⌉₊ : ℝ) := Real.exp_le_exp.2 h_le_hyp_6742
    _ = Real.exp 1 ^ ⌈E.Z ^ 5⌉₊ := (Real.exp_one_pow _).symm
    _ ≤ ((E.p.1.P : ℕ) : ℝ) ^ ⌈E.Z ^ 5⌉₊ :=
        pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) _
    _ = (E.top : ℝ) := by
        simp only [SchemesCurvesNs564.top, Nat.cast_pow]

theorem artin_galois_le_lem_2084 (F : E.ArtinGaloisNs3050) : F.q * E.Υ ≤ E.top := by
  have h : ((F.q * E.Υ : ℕ) : ℝ) ≤ (E.top : ℝ) := by
    push_cast
    exact F.core_arithmetic_eq_lem_5852.trans (exp_le_lem_556 E)
  exact_mod_cast h

theorem artin_galois_eq_lem_4558 (E : SchemesCurvesNs564 L) {m r q : ℕ} (h : E.SchemesCurvesNs40 m r q) : E.SchemesCurvesNs40 m r E.top := by
  obtain ⟨h1, h2, h3⟩ := h
  have h_le_hyp_814 : 1 ≤ E.Υ := artin_galois_le_lem_3284 E
  have hq : q ≤ E.top := by
    rcases h3 with h3 | h3
    · exact le_trans (Nat.le_mul_of_pos_right q h_le_hyp_814) h3
    · exact h3.le
  exact ⟨le_trans h1 (by exact_mod_cast hq), le_trans h2 hq, Or.inr rfl⟩

theorem artin_galois_eq_lem_1688 (F : E.ArtinGaloisNs3050) : E.SchemesCurvesNs40 F.m (2 * F.r) F.q := by
  obtain ⟨h1, h2, h3⟩ := F.side
  have h_le_hyp_814 : 1 ≤ E.Υ := artin_galois_le_lem_3284 E
  have h_le_hyp_12376 : (1 : ℝ) ≤ E.Υ := by exact_mod_cast h_le_hyp_814
  have hY : 0 ≤ E.sc.Y ^ F.m := pow_nonneg (zero_le_one.trans (artin_galois_le_lem_3090 E.sc)) _
  refine ⟨le_trans ?_ h1, le_trans ?_ h2, h3⟩
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h_le_hyp_12376 (by norm_num)) hY
  · exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right h_le_hyp_814 (by norm_num))

theorem artin_galois_eq_lem_5574 (F : E.ArtinGaloisNs3050) : E.SchemesCurvesNs40 F.m (2 * F.r) F.q₁ := by
  obtain ⟨h1, h2, -⟩ := F.side
  have h_le_hyp_814 : 1 ≤ E.Υ := artin_galois_le_lem_3284 E
  have h_lt_hyp_598 : 0 < E.Υ := h_le_hyp_814
  have h_le_hyp_2766 : F.q₁ * E.Υ ≤ F.q := by
    rw [F.q₁_eq]
    exact Nat.div_mul_le_self _ _
  have hqt := artin_galois_le_lem_2084 F
  refine ⟨?_, ?_, Or.inl (h_le_hyp_2766.trans ((Nat.le_mul_of_pos_right _ h_le_hyp_814).trans hqt))⟩
  · have hy : (1 : ℝ) ≤ E.sc.Y ^ F.m := one_le_pow₀ (artin_galois_le_lem_3090 E.sc)
    rcases Nat.eq_or_lt_of_le h_le_hyp_814 with h | h
    · have hq : F.q₁ = F.q := by rw [F.q₁_eq, ← h, Nat.div_one]
      have h_eq_hyp_8490 : (E.Υ : ℝ) = 1 := by exact_mod_cast h.symm
      rw [hq, h_eq_hyp_8490]
      rw [h_eq_hyp_8490] at h1
      simpa using h1
    · have hu : (2 : ℝ) ≤ E.Υ := by exact_mod_cast h
      have hdm := Nat.div_add_mod F.q E.Υ
      have hml := Nat.mod_lt F.q h_lt_hyp_598
      have hlt : (F.q : ℝ) < ((F.q₁ : ℝ) + 1) * E.Υ := by
        rw [F.q₁_eq]
        have : F.q < (F.q / E.Υ + 1) * E.Υ := by
          rw [add_mul, one_mul, mul_comm]
          omega
        exact_mod_cast this
      set y := E.sc.Y ^ F.m
      set u := (E.Υ : ℝ)
      have h3 : y * u ^ 3 < F.q₁ + 1 := by
        have hmul : y * u ^ 3 * u < ((F.q₁ : ℝ) + 1) * u := by
          calc y * u ^ 3 * u = y * u ^ 4 := by ring
            _ ≤ (F.q : ℝ) := h1
            _ < _ := hlt
        exact lt_of_mul_lt_mul_right hmul (by linarith)
      have hu2 : 4 ≤ u ^ 2 := by nlinarith
      have h_step_hyp_306 : 1 ≤ y * u ^ 2 := by nlinarith
      have core_arithmetic_exists_lem_630 : y * u ^ 2 + 1 ≤ y * u ^ 3 := by
        have : y * u ^ 3 = y * u ^ 2 * u := by ring
        rw [this]
        nlinarith
      linarith
  · rw [F.q₁_eq, Nat.le_div_iff_mul_le h_lt_hyp_598]
    calc E.P ^ (2 * F.r) * E.Υ ^ 2 * E.Υ = E.P ^ (2 * F.r) * E.Υ ^ 3 := by ring
      _ ≤ E.P ^ (2 * F.r) * E.Υ ^ 4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right h_le_hyp_814 (by norm_num))
      _ ≤ F.q := h2

end CoreArithmeticNs3722

section CoreArithmeticNs2422

variable {E : SchemesCurvesNs564 L}

theorem artin_galois_lt_lem_422 (F : E.ArtinGaloisNs3050) : F.i < F.V.2 := by
  have hm : 0 < E.m₁ := E.prop_fld_324
  have hq : 0 < (E.CoreArithmeticNs2718 - 1 - F.i) / E.m₁ := Nat.div_pos (by have := F.finrank_lt_of_prime_lem_2; omega) hm
  show F.i < F.i + (E.CoreArithmeticNs2718 - 1 - F.i) / E.m₁ * E.m₁
  have h := Nat.mul_pos hq hm
  generalize (E.CoreArithmeticNs2718 - 1 - F.i) / E.m₁ * E.m₁ = t at h ⊢
  omega

theorem artin_galois_lt_lem_172 (F : E.ArtinGaloisNs3050) : ConvexMeasureNs884.ArtinGaloisNs2186 E.g F.m F.mvpolyPolyDef_720 := by
  unfold ArtinGaloisNs3050.mvpolyPolyDef_720
  refine ArtinGaloisNs2494.ConvexMeasureNs1238.convex_measure_prop_lem_1750 E (fun τ j k => ?_) (fun τ j k => ?_) (fun τ j k hk => ?_)
  · simp only [SchemesCurvesNs564.IsArtinGaloisLtPred86]
    split_ifs
    · exact (Real.toNNReal_le_toNNReal (div_le_one_of_le₀ (F.prop_fld_866 k) E.A.coe_nonneg)).trans_eq
        Real.toNNReal_one
    · exact zero_le_one
  · simp only [SchemesCurvesNs564.IsArtinGaloisLtPred86]
    by_cases hc : (τ, j) = F.V ∧ k + 1 < F.r
    · rw [if_pos hc, if_pos ⟨hc.1, by have := hc.2; omega⟩]
      exact Real.toNNReal_le_toNNReal
        (div_le_div_of_nonneg_right (F.val_fld_1466 (Nat.le_succ k)) E.A.coe_nonneg)
    · rw [if_neg hc]
      exact zero_le
  · simp only [SchemesCurvesNs564.IsArtinGaloisLtPred86]
    rw [if_neg]
    rintro ⟨_, h⟩
    have := F.r_le
    omega

theorem artin_galois_eq_lem_3780 (F : E.ArtinGaloisNs3050) : ConvexMeasureNs884.ArtinGaloisNs2186 E.g F.m F.c := by
  unfold ArtinGaloisNs3050.c
  refine ArtinGaloisNs2494.ConvexMeasureNs1238.convex_measure_prop_lem_1750 E (fun τ j k => ?_) (fun τ j k => ?_) (fun τ j k hk => ?_)
  · split_ifs
    · exact zero_le_one
    · exact ArtinGaloisNs2494.ConvexMeasureNs1238.convex_measure_le_lem_1258 E F.r (fun _ _ k => F.prop_fld_866 k) τ j k
  · split_ifs
    · exact le_rfl
    · exact ArtinGaloisNs2494.ConvexMeasureNs1238.convex_measure_le_lem_1038 E F.r (fun _ _ => F.val_fld_1466) τ j k
  · split_ifs
    · rfl
    · exact ArtinGaloisNs2494.ConvexMeasureNs1238.convex_measure_eq_zero_lem_206 E _ (F.r_le.trans hk) τ j

theorem artin_galois_eq_lem_9834 (F : E.ArtinGaloisNs3050) : ConvexMeasureNs884.ArtinGaloisNs2186 E.g F.m F.deriv_coeff_abs_mem_lem := by
  unfold ArtinGaloisNs3050.deriv_coeff_abs_mem_lem
  refine ArtinGaloisNs2494.ConvexMeasureNs1238.convex_measure_prop_lem_1750 E (fun τ j k => ?_) (fun τ j k => ?_) (fun τ j k hk => ?_)
  · exact ArtinGaloisNs2494.ConvexMeasureNs1238.convex_measure_le_lem_1258 E F.r (fun _ _ k => F.prop_fld_866 k) τ j k
  · exact ArtinGaloisNs2494.ConvexMeasureNs1238.convex_measure_le_lem_1038 E F.r (fun _ _ => F.val_fld_1466) τ j k
  · exact ArtinGaloisNs2494.ConvexMeasureNs1238.convex_measure_eq_zero_lem_206 E _ (F.r_le.trans hk) τ j

theorem artin_galois_eq_lem_1854 (F : E.ArtinGaloisNs3050) : ConvexMeasureNs884.ArtinGaloisNs2186 E.g F.m F.y := by
  refine ArtinGaloisNs1624.convex_measure_le_lem_3034 E (fun τ j => ?_)
  simp only [artinGaloisDef_1080]
  split_ifs
  · exact F.val_le_lem_24.trans F.r_le
  · exact Nat.zero_le _

theorem artin_galois_le_lem_3778 (F : E.ArtinGaloisNs3050) : ConvexMeasureNs884.ArtinGaloisNs2186 E.g F.m F.s := by
  refine ArtinGaloisNs1624.convex_measure_le_lem_3034 E (fun τ j => ?_)
  have hV := artin_galois_lt_lem_422 F
  have hf := F.val_le_lem_24
  have hr := F.r_le
  simp only [Pi.add_apply, artinGaloisDef_1080]
  split_ifs with h1 h2 <;> omega

end CoreArithmeticNs2422

theorem artin_galois_le_lem_482 : ∃ c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c → ∀ F : E.ArtinGaloisNs3050,
    (∀ a ∈ [F.y, F.s, F.mvpolyPolyDef_720, F.deriv_coeff_abs_mem_lem, F.c], ∀ q ∈ [F.q, F.q₁, E.top], E.ArtinGaloisNs1154 F.m a q) ∧
      (∀ q ∈ [F.q, F.q₁, E.top], E.SchemesCurvesNs40 F.m (2 * F.r) q) ∧ F.q * E.Υ ≤ E.top ∧ F.q₁ * E.Υ ≤ E.top := by
  obtain ⟨c₁, h₁⟩ := ArtinGaloisNs2074.artin_galois_le_lem_528 (L := L)
  refine ⟨c₁, fun E hE F => ?_⟩
  have h_le_hyp_814 := artin_galois_le_lem_3284 E
  have hqt : F.q * E.Υ ≤ E.top := artin_galois_le_lem_2084 F
  have h_le_hyp_2766 : F.q₁ * E.Υ ≤ F.q := by
    rw [F.q₁_eq]
    exact Nat.div_mul_le_self _ _
  have h_le_hyp_8938 : F.q₁ * E.Υ ≤ E.top := h_le_hyp_2766.trans ((Nat.le_mul_of_pos_right _ h_le_hyp_814).trans hqt)
  have h_le_hyp_2346 : F.q₁ ≤ E.top := (Nat.le_mul_of_pos_right _ h_le_hyp_814).trans h_le_hyp_8938
  have sq := artin_galois_eq_lem_1688 F
  have sq₁ := artin_galois_eq_lem_5574 F
  have st := artin_galois_eq_lem_4558 E sq
  have h_eq_hyp_5914 : ∀ a, ConvexMeasureNs884.ArtinGaloisNs2186 E.g F.m a → E.ArtinGaloisNs1154 F.m a F.q := fun a ha =>
    ⟨F.prop_fld_1336, F.m_le_n, F.prop_fld_72, ha, F.adm⟩
  have hon : ∀ a ∈ [F.y, F.s, F.mvpolyPolyDef_720, F.deriv_coeff_abs_mem_lem, F.c], ConvexMeasureNs884.ArtinGaloisNs2186 E.g F.m a := by
    intro a ha
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl
    · exact artin_galois_eq_lem_1854 F
    · exact artin_galois_le_lem_3778 F
    · exact artin_galois_lt_lem_172 F
    · exact artin_galois_eq_lem_9834 F
    · exact artin_galois_eq_lem_3780 F
  refine ⟨fun a ha q hq => ?_, fun q hq => ?_, hqt, h_le_hyp_8938⟩
  · have h0 := h_eq_hyp_5914 a (hon a ha)
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact h0
    · exact h₁ E hE F.m (2 * F.r) F.q F.q₁ a h0 sq₁ h_le_hyp_2346
    · exact h₁ E hE F.m (2 * F.r) F.q E.top a h0 st le_rfl
  · simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact sq
    · exact sq₁
    · exact st

theorem artin_galois_prop_lem_1468 {E : SchemesCurvesNs564 L} {m : ℕ} {a : ConvexMeasureNs884 L} (h : ConvexMeasureNs884.ArtinGaloisNs2186 E.g m a) {t : ℝ≥0} (ht : t ≤ 1) :
    ConvexMeasureNs884.ArtinGaloisNs2186 E.g m (t • a) := by
  intro τ
  obtain ⟨h1, h2, h3⟩ := h τ
  refine ⟨?_, ⟨fun k i hi μ hμ μ' hμ' => ?_, fun k μ hμ => ?_⟩, fun k μ => ?_⟩
  · unfold ConvexMeasureNs1910 at h1 ⊢
    obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := h1
    refine ⟨fun k => ?_, ⟨B, fun k μ => ?_⟩, fun k μ => ?_, fun k hk => ?_⟩
    · simp only [Pi.smul_apply]
      exact (hm k).const_smul t
    · simp only [Pi.smul_apply, smul_eq_mul]
      exact (mul_le_of_le_one_left bot_le ht).trans (hB k μ)
    · simp only [Pi.smul_apply, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (hd k μ) bot_le
    · simp only [Pi.smul_apply, hz k hk, _root_.smul_zero]
  · simp only [Pi.smul_apply, smul_eq_mul, h2.1 k i hi μ hμ μ' hμ']
  · simp only [Pi.smul_apply, smul_eq_mul, h2.2 k μ hμ, mul_zero]
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_one' ht (h3 k μ)

end ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs968.ArtinGaloisNs2864

end
