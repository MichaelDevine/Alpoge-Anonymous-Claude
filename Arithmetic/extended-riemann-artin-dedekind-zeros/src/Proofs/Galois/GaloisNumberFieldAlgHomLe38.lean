module

public import Proofs.Measure.MeasureGaloisNumberField61
public import Proofs.Galois.GaloisNumberFieldAlgHomLe21
public import Proofs.Galois.GaloisNumberFieldDistEqZero3
public import Proofs.Measure.MeasureGaloisNumberField95
public import Proofs.Measure.MeasurableMeasureGalois3

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace aux_sym_10207.AuxNs1123.AuxNs1514

open aux_sym_9833 aux_sym_9833.Field aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

set_option maxHeartbeats 800000 in
theorem aux_le_lem_4586 (hH : aux_sym_9833.Field.AuxNs305.expNnrealDef_4 L) :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ h_step_22687 : ℕ, c₀ ≤ h_step_22687 → ∀ (aux_sym_10075 aux_sym_1105 c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (AuxStruct101 : aux_sym_2318 L β₀ A a c B) (R : AuxNs3715 AuxStruct101 K₀ Q cH aux_sym_10075 h_step_22687 aux_sym_1105), x₀ ≤ AuxStruct101.x →
    ∀ p ∈ R.finsetDef_14, ∀ (X : R.AuxStruct203 → aux_sym_1797 → aux_sym_8728 AuxStruct101.w.D AuxStruct101.q) (aux_sym_7894 : Fin AuxStruct101.I → aux_sym_1797 → aux_sym_8728 AuxStruct101.w.D R.q'), R.auxDef_12946 X aux_sym_7894 →
      haveI := AuxStruct101.fld_337
      ∑ k, (R.fld_382 p.1).b (R.ℛ.aux_sym_3555 ((R.L' p).aux_sym_205 ((R.L' p).flat AuxStruct101.a₀ (R.S k))) AuxStruct101.q (X k))
          ((R.fld_382 p.1).aux_sym_344 (R.aux_sym_4493 X aux_sym_7894)) - AuxStruct101.I * AuxStruct101.a₀ * AuxStruct101.x ^ (-8 : ℝ) / 4 ≤
        (R.fld_382 p.1).b (aux_sym_4518 Finset.univ fun k => R.ℛ.aux_sym_3555 ((R.L' p).aux_sym_205 ((R.L' p).flat AuxStruct101.a₀ (R.S k))) AuxStruct101.q (X k))
          ((R.fld_382 p.1).aux_sym_344 (R.aux_sym_4493 X aux_sym_7894)) := by
  intro β₀ A a K₀ Q cH
  obtain ⟨cF, hF⟩ := AuxNs3715.aux_lem_53 (L := L) β₀ A a K₀ Q cH
  obtain ⟨aux_sym_6792, hP⟩ := dist_sqrt_eq_zero_lem (L := L) β₀ A a K₀ Q cH
  obtain ⟨aux_sym_519, hB⟩ := aux_sym_10207.AuxNs1799.dist_card_eq_zero_lem (L := L) 1 2
  refine ⟨max (max cF 0) (max aux_sym_6792 aux_sym_519), ?_⟩
  intro h_step_22687 h_step_21470 aux_sym_10075 aux_sym_1105 c B
  obtain ⟨aux_sym_10451, hxF⟩ := hF h_step_22687 (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) h_step_21470) aux_sym_10075 aux_sym_1105 c B
  obtain ⟨aux_sym_1780, hxP⟩ := hP h_step_22687 (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) h_step_21470) aux_sym_10075 aux_sym_1105 c B
  have h_step_30259 : aux_sym_519 ≤ h_step_22687 := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) h_step_21470
  refine ⟨max (max aux_sym_10451 3) (max aux_sym_1780 3), ?_⟩
  intro AuxStruct101 R hx p hp X aux_sym_7894 h_step_4137
  haveI := AuxStruct101.fld_337
  have h_step_9102 : aux_sym_10451 ≤ AuxStruct101.x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have h_step_45598 : aux_sym_1780 ≤ AuxStruct101.x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hx3 : (3 : ℝ) ≤ AuxStruct101.x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  have hx2 : (2 : ℝ) ≤ AuxStruct101.x := by linarith
  have hx0 : (0 : ℝ) < AuxStruct101.x := by linarith
  have hx1 : (1 : ℝ) ≤ AuxStruct101.x := by linarith
  obtain ⟨h_step_18674, h_step_27016, -, -, h_step_12497, -, -, -, -, -, hcard, -⟩ := hxF AuxStruct101 R h_step_9102
  have aux_sym_2202 := hxP AuxStruct101 R h_step_45598 p hp X aux_sym_7894 h_step_4137
  have hS0 : ∀ k τ u, 0 ≤ R.S k τ u := fun k τ u => (h_step_18674 p (R.auxDef_8728 k)).nonneg ⟨k, rfl⟩ τ u
  have h_step_49971 : ∀ k τ u, R.S k τ u ≤ (AuxStruct101.aux_sym_3042 : ℝ) / 2 := by
    intro k τ u
    have h := h_step_27016 p (R.auxDef_8728 k) τ u
    have h0 : ∑ k' ∈ Finset.univ.filter (fun k' => R.auxDef_8728 k' = R.auxDef_8728 k),
          R.S k' ((R.L' p).aux_sym_2504 ^ 0 * τ) (u + ((0 : ℕ) : ℝ) * Real.log (R.L' p).P) ≤
        ∑ i ∈ Finset.range ((R.L' p).aux_sym_7328 + 1), ∑ k' ∈ Finset.univ.filter (fun k' => R.auxDef_8728 k' = R.auxDef_8728 k),
          R.S k' ((R.L' p).aux_sym_2504 ^ i * τ) (u + i * Real.log (R.L' p).P) :=
      Finset.single_le_sum (f := fun i : ℕ => ∑ k' ∈ Finset.univ.filter (fun k' => R.auxDef_8728 k' = R.auxDef_8728 k),
          R.S k' ((R.L' p).aux_sym_2504 ^ i * τ) (u + (i : ℝ) * Real.log (R.L' p).P))
        (fun i _ => Finset.sum_nonneg fun k' _ => hS0 _ _ _) (Finset.mem_range.2 (Nat.succ_pos _))
    have h1 : R.S k τ u ≤ ∑ k' ∈ Finset.univ.filter (fun k' => R.auxDef_8728 k' = R.auxDef_8728 k),
          R.S k' ((R.L' p).aux_sym_2504 ^ 0 * τ) (u + ((0 : ℕ) : ℝ) * Real.log (R.L' p).P) := by
      simp only [pow_zero, one_mul, Nat.cast_zero, zero_mul, add_zero]
      exact Finset.single_le_sum (f := fun k' => R.S k' τ u) (fun k' _ => hS0 _ _ _)
        (Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩)
    linarith
  have aux_sym_10493 : ∀ k τ j, (R.L' p).flat AuxStruct101.a₀ (R.S k) τ j ≤ AuxStruct101.aux_sym_3042 := by
    intro k τ j
    show ⌊sInf ((fun μ => R.S k τ (Real.log (AuxStruct101.a₀ / μ))) '' (R.L' p).aux_sym_3794 j)⌋₊ ≤ AuxStruct101.aux_sym_3042
    have hs : sInf ((fun μ => R.S k τ (Real.log (AuxStruct101.a₀ / μ))) '' (R.L' p).aux_sym_3794 j) ≤ (AuxStruct101.aux_sym_3042 : ℝ) := by
      rcases Set.eq_empty_or_nonempty ((fun μ => R.S k τ (Real.log (AuxStruct101.a₀ / μ))) '' (R.L' p).aux_sym_3794 j)
        with he | ⟨y, hy⟩
      · rw [he, Real.sInf_empty]
        exact Nat.cast_nonneg _
      · have hb : BddBelow ((fun μ => R.S k τ (Real.log (AuxStruct101.a₀ / μ))) '' (R.L' p).aux_sym_3794 j) :=
          ⟨0, by rintro _ ⟨μ, -, rfl⟩; exact hS0 _ _ _⟩
        refine (csInf_le hb hy).trans ?_
        obtain ⟨μ, -, rfl⟩ := hy
        have h1 := h_step_49971 k τ (Real.log (AuxStruct101.a₀ / μ))
        have h2 : (0 : ℝ) ≤ AuxStruct101.aux_sym_3042 := Nat.cast_nonneg _
        linarith
    exact (Nat.floor_mono hs).trans (Nat.floor_natCast _).le
  have h_step_34391 : (100 : ℝ) ≤ R.Z := R.aux_sym_5516
  have h_step_1054 : (0 : ℝ) < R.Z := by linarith
  have hh : 0 < AuxStruct101.h := lt_of_lt_of_le (pow_pos h_step_1054 _) R.fld_2191
  have aux_sym_1386 : (1 : ℝ) ≤ R.q₀ := by exact_mod_cast R.prime_fld_3.one_lt.le
  have h_step_27929 : (0 : ℝ) < (R.q₀ : ℝ) ^ 3 := by positivity
  have ha0 : AuxStruct101.a₀ = AuxStruct101.h * AuxStruct101.x := rfl
  have hβ : R.β = AuxStruct101.a₀ / (R.q₀ : ℝ) ^ 3 := by rw [R.β_eq, ha0]
  have h_step_48320 : 0 < AuxStruct101.a₀ := by rw [ha0]; exact mul_pos hh hx0
  have h_step_45916 : 0 ≤ R.β := by rw [hβ]; positivity
  have h_step_3022 : R.β ≤ AuxStruct101.a₀ := by rw [hβ]; exact div_le_self h_step_48320.le (one_le_pow₀ aux_sym_1386)
  have h_step_17464 : (R.L' p).g.β = R.β := R.fld_551 p.1 p.2
  have hA : ((R.L' p).A : ℝ) = R.β * R.Z := by
    unfold AuxNs3964.A
    rw [h_step_17464]
    show ((R.β * R.Z).toNNReal : ℝ) = R.β * R.Z
    rw [Real.coe_toNNReal _ (mul_nonneg h_step_45916 h_step_1054.le)]
  have h_step_14040 : 1 ≤ aux_sym_10075 := by
    have hT : (100 : ℝ) ≤ R.Z ^ aux_sym_10075 := R.fld_380 ▸ R.sc'.aux_sym_5686
    have hgen : ∀ n : ℕ, (100 : ℝ) ≤ R.Z ^ n → 1 ≤ n := by
      intro n hn
      rcases Nat.eq_zero_or_pos n with h | h
      · subst h
        norm_num at hn
      · exact h
    exact hgen aux_sym_10075 hT
  have h_step_15793 : 1 ≤ Fintype.card (L ≃ₐ[ℚ] L) := Fintype.card_pos_iff.2 ⟨1⟩
  have hq3 : (R.q₀ : ℝ) ^ 3 ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) :=
    pow_le_pow_right₀ aux_sym_1386 (by omega)
  have hI1 : (1 : ℝ) ≤ AuxStruct101.I := by exact_mod_cast R.I_pos
  have h_step_52889 : Real.sqrt AuxStruct101.I ≤ AuxStruct101.I := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ AuxStruct101.I by linarith), Real.sqrt_nonneg (AuxStruct101.I : ℝ)]
  have hxa : (AuxStruct101.I : ℝ) * AuxStruct101.x ^ 4 ≤ AuxStruct101.x ^ (4 * (a + 30)) := by
    have h1 : (AuxStruct101.I : ℝ) * AuxStruct101.x ^ 4 ≤ AuxStruct101.x ^ a * AuxStruct101.x ^ 4 :=
      mul_le_mul_of_nonneg_right AuxStruct101.aux_sym_4974 (by positivity)
    have h2 : AuxStruct101.x ^ a * AuxStruct101.x ^ 4 = AuxStruct101.x ^ (a + 4) := by
      rw [Real.rpow_add hx0, ← Real.rpow_natCast]
      norm_num
    have h3 : AuxStruct101.x ^ (a + 4) ≤ AuxStruct101.x ^ (4 * (a + 30)) :=
      Real.rpow_le_rpow_of_exponent_le hx1 (by linarith [R.fld_404])
    linarith
  have h_step_2030 : Real.sqrt AuxStruct101.I * AuxStruct101.x ^ 4 * (R.q₀ : ℝ) ^ 3 ≤ R.Z := by
    calc Real.sqrt AuxStruct101.I * AuxStruct101.x ^ 4 * (R.q₀ : ℝ) ^ 3 ≤ AuxStruct101.I * AuxStruct101.x ^ 4 * (R.q₀ : ℝ) ^ 3 := by gcongr
      _ ≤ AuxStruct101.x ^ (4 * (a + 30)) * (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) :=
        mul_le_mul hxa hq3 (by positivity) (by positivity)
      _ = (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) * AuxStruct101.x ^ (4 * (a + 30)) := mul_comm _ _
      _ ≤ R.Z := R.alg_hom_card_fld
  have h_step_48659 : AuxStruct101.x ^ 120 ≤ R.Z := by
    have h_step_52480 : AuxStruct101.x ^ (4 * (a + 30)) ≤ R.Z :=
      le_trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ aux_sym_1386)) R.alg_hom_card_fld
    have h_step_42549 : AuxStruct101.x ^ ((120 : ℕ) : ℝ) ≤ AuxStruct101.x ^ (4 * (a + 30)) :=
      Real.rpow_le_rpow_of_exponent_le hx1 (by push_cast; linarith [R.fld_404])
    rw [Real.rpow_natCast] at h_step_42549
    linarith
  have aux_sym_1714 : AuxStruct101.aux_sym_3042 = ⌈AuxStruct101.x * Real.log AuxStruct101.x ^ 2⌉₊ := rfl
  have h_step_46413 : 0 < Real.log AuxStruct101.x := Real.log_pos (by linarith)
  have h_step_51966 : Real.log AuxStruct101.x ≤ AuxStruct101.x := (Real.log_le_sub_one_of_pos hx0).trans (by linarith)
  have h_step_22576 : 1 ≤ AuxStruct101.aux_sym_3042 := by
    rw [aux_sym_1714]
    exact Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (by positivity)).ne'
  have h_step_38147 : (AuxStruct101.aux_sym_3042 : ℝ) ≤ (R.L' p).Z := by
    show (AuxStruct101.aux_sym_3042 : ℝ) ≤ R.Z
    rw [aux_sym_1714]
    have hy0 : 0 ≤ AuxStruct101.x * Real.log AuxStruct101.x ^ 2 := by positivity
    have hc := Nat.ceil_lt_add_one hy0
    have hy : AuxStruct101.x * Real.log AuxStruct101.x ^ 2 ≤ AuxStruct101.x ^ 3 := by
      have : Real.log AuxStruct101.x ^ 2 ≤ AuxStruct101.x ^ 2 := pow_le_pow_left₀ h_step_46413.le h_step_51966 2
      nlinarith
    have h_step_43561 : (2 : ℝ) ≤ AuxStruct101.x ^ 117 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hx2 117)
    have h_step_21313 : (1 : ℝ) ≤ AuxStruct101.x ^ 3 := one_le_pow₀ hx1
    have h120 : AuxStruct101.x ^ 3 + 1 ≤ AuxStruct101.x ^ 120 := by
      rw [show AuxStruct101.x ^ 120 = AuxStruct101.x ^ 3 * AuxStruct101.x ^ 117 by ring]
      nlinarith
    linarith
  have h_step_34073 : ∀ k, (R.L' p).AuxNs2627 AuxStruct101.aux_sym_3042 ((R.L' p).aux_sym_205 ((R.L' p).flat AuxStruct101.a₀ (R.S k))) AuxStruct101.q := by
    intro k
    refine ⟨h_step_22576, ?_, h_step_38147, aux_sym_10207.AuxNs3964.AuxNs3630.aux_sym_7704 (R.L' p) (aux_sym_10493 k), h_step_12497⟩
    have h := h_step_38147.trans R.aux_sym_10437
    exact_mod_cast h
  have hU : AuxNs2909 (fun o => ((fun k => X k o), fun b => aux_sym_7894 b o)) := h_step_4137
  have h_step_47659 : (R.L' p).auxDef_4480 (q := fun _ : R.AuxStruct203 => AuxStruct101.q) X :=
    aux_sym_4249.aux_sym_1256.aux_sym_1069.aux_sym_9113 (E := fun o k => X k o) (E' := fun o b => aux_sym_7894 b o) hU
  have hdist : dist ((R.fld_382 p.1).aux_sym_344 (R.aux_sym_4493 X aux_sym_7894)) AuxNs423.o ≤ ((R.L' p).A : ℝ) * (R.L' p).sc.T := by
    rw [hA]
    show _ ≤ R.β * R.Z * R.sc'.T
    rw [R.fld_380]
    have e1 : AuxStruct101.a₀ * Real.sqrt AuxStruct101.I * AuxStruct101.x ^ 4 =
        R.β * (Real.sqrt AuxStruct101.I * AuxStruct101.x ^ 4 * (R.q₀ : ℝ) ^ 3) := by
      rw [hβ, div_mul_eq_mul_div, eq_div_iff h_step_27929.ne']
      ring
    calc dist ((R.fld_382 p.1).aux_sym_344 (R.aux_sym_4493 X aux_sym_7894)) AuxNs423.o ≤ AuxStruct101.a₀ * Real.sqrt AuxStruct101.I * AuxStruct101.x ^ 4 := aux_sym_2202.2
      _ = R.β * (Real.sqrt AuxStruct101.I * AuxStruct101.x ^ 4 * (R.q₀ : ℝ) ^ 3) := e1
      _ ≤ R.β * R.Z := mul_le_mul_of_nonneg_left h_step_2030 h_step_45916
      _ ≤ R.β * R.Z * R.Z ^ aux_sym_10075 := le_mul_of_one_le_right (mul_nonneg h_step_45916 h_step_1054.le) (one_le_pow₀ (by linarith))
  have h_step_1806 : ((R.L' p).A : ℝ) * ((R.L' p).Z ^ 2)⁻¹ ≤ AuxStruct101.I * AuxStruct101.a₀ * AuxStruct101.x ^ (-8 : ℝ) / 4 := by
    rw [hA]
    show R.β * R.Z * (R.Z ^ 2)⁻¹ ≤ _
    have e2 : R.β * R.Z * (R.Z ^ 2)⁻¹ = R.β / R.Z := by
      field_simp <;> ring
    rw [e2, Real.rpow_neg hx0.le, show ((8 : ℝ)) = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have h_step_43663 : (4 : ℝ) ≤ AuxStruct101.x ^ 112 :=
      le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hx2 112)
    have h_step_21241 : 4 * AuxStruct101.x ^ 8 ≤ AuxStruct101.x ^ 120 := by
      rw [show AuxStruct101.x ^ 120 = AuxStruct101.x ^ 8 * AuxStruct101.x ^ 112 by ring]
      nlinarith [pow_pos hx0 8]
    have h4 : 4 * AuxStruct101.x ^ 8 ≤ AuxStruct101.I * R.Z := h_step_21241.trans (h_step_48659.trans (le_mul_of_one_le_left h_step_1054.le hI1))
    have h_step_23563 : AuxStruct101.x ^ 8 ≠ 0 := (pow_pos hx0 8).ne'
    have hy0 : 0 ≤ (AuxStruct101.x ^ 8)⁻¹ := inv_nonneg.2 (pow_pos hx0 8).le
    have h_step_17688 : AuxStruct101.a₀ * (AuxStruct101.x ^ 8 * (AuxStruct101.x ^ 8)⁻¹) = AuxStruct101.a₀ := by rw [mul_inv_cancel₀ h_step_23563, mul_one]
    have hint := mul_le_mul_of_nonneg_left h4 (show 0 ≤ AuxStruct101.a₀ * (AuxStruct101.x ^ 8)⁻¹ / 4 by positivity)
    have hbz : R.β / R.Z ≤ AuxStruct101.a₀ / R.Z := div_le_div_of_nonneg_right h_step_3022 h_step_1054.le
    refine hbz.trans ?_
    rw [div_le_iff₀ h_step_1054]
    linarith [hint, h_step_17688]
  have h_step_1921 : (R.L' p).AuxNs149 aux_sym_519 := (R.fld_1504 p.1 p.2).mono h_step_30259
  have h_step_32069 : (Fintype.card R.AuxStruct203 : ℝ) ≤ (R.L' p).Z ^ 1 := by rw [pow_one]; exact hcard
  have key := hB (R.L' p) h_step_1921 (ν := R.AuxStruct203) AuxStruct101.aux_sym_3042 (fun k => (R.L' p).aux_sym_205 ((R.L' p).flat AuxStruct101.a₀ (R.S k)))
    (fun _ => AuxStruct101.q) X h_step_32069 h_step_34073 h_step_47659 ((R.fld_382 p.1).aux_sym_344 (R.aux_sym_4493 X aux_sym_7894)) aux_sym_2202.1 hdist
  have aux_sym_4918 : ∑ k, (R.fld_382 p.1).b (R.ℛ.aux_sym_3555 ((R.L' p).aux_sym_205 ((R.L' p).flat AuxStruct101.a₀ (R.S k))) AuxStruct101.q (X k))
          ((R.fld_382 p.1).aux_sym_344 (R.aux_sym_4493 X aux_sym_7894)) - ((R.L' p).A : ℝ) * ((R.L' p).Z ^ 2)⁻¹ ≤
        (R.fld_382 p.1).b (aux_sym_4518 Finset.univ fun k => R.ℛ.aux_sym_3555 ((R.L' p).aux_sym_205 ((R.L' p).flat AuxStruct101.a₀ (R.S k))) AuxStruct101.q (X k))
          ((R.fld_382 p.1).aux_sym_344 (R.aux_sym_4493 X aux_sym_7894)) := key
  linarith

end aux_sym_10207.AuxNs1123.AuxNs1514
