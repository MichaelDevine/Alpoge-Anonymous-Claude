import Proofs.Weierstrass.WeierstrassNumberFieldMatrix8

noncomputable section

namespace AuxNs3019

open ModularForm ModularFormClass EisensteinSeries PowerSeries UpperHalfPlane ArithmeticFunction
open scoped MatrixGroups ArithmeticFunction.sigma

private lemma aux_lem_12249 (n : ℕ) : (12 : ℤ) ∣ 5 * (σ 3 n : ℤ) + 7 * (σ 5 n : ℤ) := by
  simp only [sigma_apply, Nat.cast_sum, Nat.cast_pow, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.dvd_sum fun d _ => ?_
  have hres : ∀ x : ZMod 12, 5 * x ^ 3 + 7 * x ^ 5 = 0 := by decide
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 12).mp (by push_cast; exact hres d)

private def powerSeriesDef_8 (k : ℕ) : PowerSeries ℤ := PowerSeries.mk fun n => (σ k n : ℤ)

private def powerSeriesDef_11 : PowerSeries ℤ :=
  PowerSeries.mk fun n => (5 * (σ 3 n : ℤ) + 7 * (σ 5 n : ℤ)) / 12

private def powerSeriesDef_17 : PowerSeries ℤ :=
  powerSeriesDef_11 + 100 * powerSeriesDef_8 3 ^ 2 + 8000 * powerSeriesDef_8 3 ^ 3 - 147 * powerSeriesDef_8 5 ^ 2

private lemma aux_eq_lem_1059 :
    12 * powerSeriesDef_11 = 5 * powerSeriesDef_8 3 + 7 * powerSeriesDef_8 5 := by
  ext n
  simp only [PowerSeries.coeff_ofNat_mul, map_add, powerSeriesDef_11, powerSeriesDef_8, PowerSeries.coeff_mk]
  exact Int.mul_ediv_cancel' (aux_lem_12249 n)

private lemma aux_eq_lem_13419 :
    (1 + 240 * powerSeriesDef_8 3) ^ 3 - (1 - 504 * powerSeriesDef_8 5) ^ 2 = 1728 * powerSeriesDef_17 := by
  unfold powerSeriesDef_17
  linear_combination -144 * aux_eq_lem_1059

private lemma power_series_complex_lem :
    qExpansion 1 E₄ = PowerSeries.map (Int.castRingHom ℂ) (1 + 240 * powerSeriesDef_8 3) := by
  ext n
  rw [E_qExpansion_coeff _ ⟨2, rfl⟩]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [powerSeriesDef_8, map_ofNat, -PowerSeries.coeff_zero_eq_constantCoeff]
  · have hb : bernoulli 4 = -1 / 30 := by decide +kernel
    simp [powerSeriesDef_8, hn.ne', hb, map_ofNat]
    norm_num

private lemma power_series_complex_lem_6 :
    qExpansion 1 E₆ = PowerSeries.map (Int.castRingHom ℂ) (1 - 504 * powerSeriesDef_8 5) := by
  ext n
  rw [E_qExpansion_coeff _ ⟨3, rfl⟩]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [powerSeriesDef_8, map_ofNat, -PowerSeries.coeff_zero_eq_constantCoeff]
  · have hb : bernoulli 6 = 1 / 42 := by decide +kernel
    simp [powerSeriesDef_8, hn.ne', hb, map_ofNat]
    norm_num

private def aux_sym_4797 : ModularForm 𝒮ℒ 12 :=
  ModularForm.mcast (by decide) (E₄.pow 3) - ModularForm.mcast (by decide) (E₆.pow 2)

private lemma complex_lem_15 :
    qExpansion 1 ModularForm.discriminant =
      PowerSeries.map (Int.castRingHom ℂ) powerSeriesDef_17 := by
  have h_step_55675 : (ModularForm.discriminant : ℍ → ℂ) = (1 / 1728 : ℂ) • ⇑aux_sym_4797 := by
    ext z
    rw [Pi.smul_apply, smul_eq_mul, discriminant_eq_E₄_cube_sub_E₆_sq]
    simp only [aux_sym_4797, sub_apply, coe_mcast, ModularForm.coe_pow, Pi.pow_apply]
    ring
  have h_step_32201 : qExpansion 1 aux_sym_4797 = qExpansion 1 E₄ ^ 3 - qExpansion 1 E₆ ^ 2 := by
    simp only [aux_sym_4797, FunLike.coe_sub, coe_mcast,
      ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_SL,
      ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL]
  have hint := congrArg (PowerSeries.map (Int.castRingHom ℂ)) aux_eq_lem_13419
  simp only [map_sub, map_pow, map_mul, map_ofNat] at hint
  rw [h_step_55675, ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL, h_step_32201, power_series_complex_lem,
    power_series_complex_lem_6]
  simp only [map_sub, map_mul, map_ofNat, map_add, map_one] at hint ⊢
  rw [hint, PowerSeries.smul_eq_C_mul, ← mul_assoc, ← map_ofNat (PowerSeries.C (R := ℂ)) 1728,
    ← map_mul]
  norm_num

private def subringComplexDef_8 (A : Subring ℂ) : Subring (PowerSeries ℂ) :=
  (PowerSeries.map A.subtype).range

private lemma coeff_iff_of_complex_lem {A : Subring ℂ} {p : PowerSeries ℂ} :
    p ∈ subringComplexDef_8 A ↔ ∀ i, p.coeff i ∈ A := by
  constructor
  · rintro ⟨q, rfl⟩ i
    simp
  · intro hp
    refine ⟨PowerSeries.mk fun i => ⟨p.coeff i, hp i⟩, ?_⟩
    ext i
    simp

private lemma power_series_complex_mem_of_subring_lem_2 (A : Subring ℂ) (s : PowerSeries ℤ) :
    PowerSeries.map (Int.castRingHom ℂ) s ∈ subringComplexDef_8 A :=
  coeff_iff_of_complex_lem.2 fun i => by simp [intCast_mem]

private def powerSeriesComplexCoeffDef_2 : PowerSeries ℂ :=
  PowerSeries.mk fun n => (qExpansion 1 ModularForm.discriminant).coeff (n + 1)

private lemma power_series_eq_lem_6 :
    PowerSeries.X * powerSeriesComplexCoeffDef_2 = qExpansion 1 ModularForm.discriminant := by
  ext n
  rcases n with _ | n
  · simpa [powerSeriesComplexCoeffDef_2] using (PowerSeries.coeff_of_lt_order 0
      (by rw [discriminant_qExpansion_order]; exact zero_lt_one)).symm
  · simp [powerSeriesComplexCoeffDef_2, PowerSeries.coeff_succ_X_mul]

private lemma eq_of_subring_complex_lem_3 (A : Subring ℂ) :
    ∃ V ∈ subringComplexDef_8 A, V * powerSeriesComplexCoeffDef_2 = 1 := by
  have hmem : powerSeriesComplexCoeffDef_2 ∈ subringComplexDef_8 A := by
    refine coeff_iff_of_complex_lem.2 fun i => ?_
    rw [powerSeriesComplexCoeffDef_2, PowerSeries.coeff_mk]
    exact coeff_iff_of_complex_lem.1 (complex_lem_15 ▸ power_series_complex_mem_of_subring_lem_2 A _) (i + 1)
  obtain ⟨U, hU⟩ := hmem
  have hconst : PowerSeries.constantCoeff U = ((1 : Aˣ) : A) := by
    apply Subtype.ext
    have := congrArg (PowerSeries.coeff 0) hU
    simp only [PowerSeries.coeff_map, powerSeriesComplexCoeffDef_2, PowerSeries.coeff_mk, zero_add,
      discriminant_qExpansion_coeff_one] at this
    simpa using this
  refine ⟨PowerSeries.map A.subtype (PowerSeries.invOfUnit U 1), ⟨_, rfl⟩, ?_⟩
  rw [← hU, ← map_mul, mul_comm, PowerSeries.mul_invOfUnit U 1 hconst, map_one]

private lemma coeff_eq_zero_lem_29 {V S : PowerSeries ℂ} {a : ℕ} (hV : PowerSeries.constantCoeff V = 1)
    (hS : ∀ j < a, S.coeff j = 0) :
    (∀ j < a, (V * S).coeff j = 0) ∧ (V * S).coeff a = S.coeff a := by
  obtain ⟨T, rfl⟩ := (PowerSeries.X_pow_dvd_iff (n := a)).2 hS
  rw [mul_left_comm]
  refine ⟨fun j hj => ?_, ?_⟩
  · simp [PowerSeries.coeff_X_pow_mul', show ¬ a ≤ j by omega]
  · simp [PowerSeries.coeff_X_pow_mul', hV]

private lemma power_series_coeff_eq_of_subring_lem {A : Subring ℂ} {k : ℕ}
    (g : ModularForm 𝒮ℒ ((12 * k : ℕ) : ℤ)) (hg : qExpansion 1 g ∈ subringComplexDef_8 A) :
    ∃ h : ModularForm 𝒮ℒ (((12 * k : ℕ) : ℤ) - 12), qExpansion 1 h ∈ subringComplexDef_8 A ∧
      qExpansion 1 g - (qExpansion 1 g).coeff 0 • qExpansion 1 E₄ ^ (3 * k) =
        PowerSeries.X * (powerSeriesComplexCoeffDef_2 * qExpansion 1 h) ∧
      ∀ τ, g τ = (qExpansion 1 g).coeff 0 * E₄ τ ^ (3 * k) +
        ModularForm.discriminant τ * h τ := by
  set c := (qExpansion 1 g).coeff 0 with hc
  set E : ModularForm 𝒮ℒ ((12 * k : ℕ) : ℤ) := ModularForm.mcast (by push_cast; ring) (E₄.pow (3 * k))
  set f : ModularForm 𝒮ℒ ((12 * k : ℕ) : ℤ) := g - c • E with hf
  have hfq : qExpansion 1 f = qExpansion 1 g - c • qExpansion 1 E₄ ^ (3 * k) := by
    rw [hf, FunLike.coe_sub, ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_SL,
      FunLike.coe_smul, ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL]
    simp only [E, coe_mcast, ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL]
  have h_step_4308 : (qExpansion 1 E₄).coeff 0 = 1 := E_qExpansion_coeff_zero _ ⟨2, rfl⟩
  have aux_sym_706 : (qExpansion 1 f).coeff 0 = 0 := by
    rw [hfq, map_sub, PowerSeries.coeff_smul, PowerSeries.coeff_zero_eq_constantCoeff, map_pow,
      ← PowerSeries.coeff_zero_eq_constantCoeff, h_step_4308, one_pow, smul_eq_mul, mul_one, hc, sub_self]
  set h := CuspForm.discriminantEquiv (toCuspForm f aux_sym_706)
  have h_step_43487 : qExpansion 1 f = PowerSeries.X * (powerSeriesComplexCoeffDef_2 * qExpansion 1 h) := by
    rw [qExpansion_eq_qExpansion_discriminant_mul f aux_sym_706, ← mul_assoc, power_series_eq_lem_6]
  have hfA : qExpansion 1 f ∈ subringComplexDef_8 A := by
    refine coeff_iff_of_complex_lem.2 fun i => ?_
    rw [hfq, map_sub, PowerSeries.coeff_smul, smul_eq_mul]
    refine sub_mem (coeff_iff_of_complex_lem.1 hg i) (mul_mem (coeff_iff_of_complex_lem.1 hg 0) ?_)
    exact coeff_iff_of_complex_lem.1 (pow_mem (power_series_complex_lem ▸ power_series_complex_mem_of_subring_lem_2 A _) _) i
  have hSA : powerSeriesComplexCoeffDef_2 * qExpansion 1 h ∈ subringComplexDef_8 A := by
    refine coeff_iff_of_complex_lem.2 fun i => ?_
    have := coeff_iff_of_complex_lem.1 hfA (i + 1)
    rwa [h_step_43487, PowerSeries.coeff_succ_X_mul] at this
  obtain ⟨V, h_step_17920, hV⟩ := eq_of_subring_complex_lem_3 A
  refine ⟨h, ?_, hfq ▸ h_step_43487, fun τ => ?_⟩
  · have hh : qExpansion 1 h = V * (powerSeriesComplexCoeffDef_2 * qExpansion 1 h) := by
      rw [← mul_assoc, hV, one_mul]
    rw [hh]
    exact mul_mem h_step_17920 hSA
  · have hτ : ModularForm.discriminant τ * h τ = f τ :=
      discriminant_mul_discriminantEquiv_apply (toCuspForm f aux_sym_706) τ
    have hfτ : f τ = g τ - c * E₄ τ ^ (3 * k) := by
      simp only [hf, E, sub_apply, _root_.smul_apply, coe_mcast, ModularForm.coe_pow,
        Pi.pow_apply, smul_eq_mul]
    linear_combination -hfτ - hτ

private lemma power_series_eq_lem_19 :
    PowerSeries.constantCoeff powerSeriesComplexCoeffDef_2 = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, powerSeriesComplexCoeffDef_2, PowerSeries.coeff_mk,
    zero_add, discriminant_qExpansion_coeff_one]

private lemma aux_lem_8368 (A : Subring ℂ) (m : ℕ) :
    ∀ (g : ModularForm 𝒮ℒ ((12 * m : ℕ) : ℤ)) (a : ℕ), qExpansion 1 g ∈ subringComplexDef_8 A →
      (∀ i < a, (qExpansion 1 g).coeff i = 0) → ∃ c : ℕ → ℂ, (∀ i, c i ∈ A) ∧
        (∀ i < a, c i = 0) ∧ c a = (qExpansion 1 g).coeff a ∧ (∀ i, m < i → c i = 0) ∧
        ∀ τ, g τ = ∑ i ∈ Finset.range (m + 1),
          c i * ModularForm.discriminant τ ^ i * E₄ τ ^ (3 * (m - i)) := by
  induction m with
  | zero =>
    intro g a hg ha
    obtain ⟨h, -, hq, hτ⟩ := power_series_coeff_eq_of_subring_lem g hg
    have aux_sym_6647 : ⇑h = 0 := levelOne_neg_weight_eq_zero (by norm_num) h
    have h_step_42409 : ∀ i, i ≠ 0 → (qExpansion 1 g).coeff i = 0 := by
      intro i hi
      have := congrArg (PowerSeries.coeff i) hq
      simpa [aux_sym_6647, qExpansion_zero, PowerSeries.coeff_one, hi] using this
    refine ⟨fun i => if i = 0 then (qExpansion 1 g).coeff 0 else 0, fun i => ?_, fun i hi => ?_, ?_,
      fun i hi => ?_, fun τ => ?_⟩
    · dsimp only
      split_ifs
      exacts [coeff_iff_of_complex_lem.1 hg 0, zero_mem _]
    · dsimp only
      split_ifs with h0
      · subst h0
        exact ha 0 hi
      · rfl
    · dsimp only
      split_ifs with h0
      · rw [h0]
      · exact (h_step_42409 a h0).symm
    · simp [show i ≠ 0 by omega]
    · simp [hτ, aux_sym_6647]
  | succ m ih =>
    intro g a hg ha
    obtain ⟨h, aux_sym_1977, hq, hτ⟩ := power_series_coeff_eq_of_subring_lem g hg
    have hlead : (∀ i < a - 1, (qExpansion 1 h).coeff i = 0) ∧
        (0 < a → (qExpansion 1 h).coeff (a - 1) = (qExpansion 1 g).coeff a) := by
      rcases Nat.eq_zero_or_pos a with rfl | ha0
      · exact ⟨fun i hi => absurd hi (Nat.not_lt_zero _), fun h0 => absurd h0 (lt_irrefl 0)⟩
      obtain ⟨V, -, hV⟩ := eq_of_subring_complex_lem_3 A
      have hV0 : PowerSeries.constantCoeff V = 1 := by
        have := congrArg PowerSeries.constantCoeff hV
        rwa [map_mul, power_series_eq_lem_19, mul_one, map_one] at this
      have hshift : ∀ j, (powerSeriesComplexCoeffDef_2 * qExpansion 1 h).coeff j =
          (qExpansion 1 g).coeff (j + 1) := by
        intro j
        have := congrArg (PowerSeries.coeff (j + 1)) hq
        rw [PowerSeries.coeff_succ_X_mul, map_sub, PowerSeries.coeff_smul, ha 0 ha0, zero_smul,
          sub_zero] at this
        exact this.symm
      have h_step_7688 := coeff_eq_zero_lem_29 hV0 (a := a - 1) fun j hj => by
        rw [hshift]
        exact ha (j + 1) (by omega)
      rw [← mul_assoc, hV, one_mul] at h_step_7688
      refine ⟨h_step_7688.1, fun _ => ?_⟩
      rw [h_step_7688.2, hshift, Nat.sub_add_cancel ha0]
    obtain ⟨c', h_step_54585, hc0, hca, aux_sym_7610, h_step_29340⟩ :=
      ih (ModularForm.mcast (by push_cast; ring) h) (a - 1) aux_sym_1977 hlead.1
    obtain ⟨c, hc⟩ : ∃ c : ℕ → ℂ, c = fun i => if i = 0 then (qExpansion 1 g).coeff 0 else c' (i - 1) :=
      ⟨_, rfl⟩
    have h_step_39902 : c 0 = (qExpansion 1 g).coeff 0 := by simp [hc]
    have h_step_25531 : ∀ i, c (i + 1) = c' i := by simp [hc]
    refine ⟨c, fun i => ?_, fun i hi => ?_, ?_, fun i hi => ?_, fun τ => ?_⟩
    · rcases i with _ | i
      · rw [h_step_39902]
        exact coeff_iff_of_complex_lem.1 hg 0
      · rw [h_step_25531]
        exact h_step_54585 i
    · rcases i with _ | i
      · rw [h_step_39902]
        exact ha 0 hi
      · rw [h_step_25531]
        exact hc0 i (by omega)
    · rcases a with _ | a
      · exact h_step_39902
      · have hlast := hlead.2 (Nat.succ_pos a)
        simp only [Nat.add_sub_cancel] at hca hlast
        rw [h_step_25531, hca]
        exact hlast
    · obtain ⟨i, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      rw [h_step_25531]
      exact aux_sym_7610 i (by omega)
    · have hh : h τ = _ := h_step_29340 τ
      rw [hτ, hh, Finset.mul_sum,
        Finset.sum_range_succ' (fun i => c i * ModularForm.discriminant τ ^ i * E₄ τ ^ (3 * (m + 1 - i)))]
      simp only [h_step_25531, h_step_39902, Nat.add_sub_add_right, Nat.sub_zero, pow_zero, mul_one]
      rw [add_comm]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by ring

theorem aux_lem_24281 : subringComplexFinsetDef_2 := fun A m a g hA ha =>
  aux_lem_8368 A m g a (coeff_iff_of_complex_lem.2 hA) ha

end AuxNs3019
