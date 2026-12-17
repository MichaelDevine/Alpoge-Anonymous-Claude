module

public import Proofs.Measure.MeasureGaloisNumberField61

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace aux_sym_10207.GaloisNumberFieldNs132

open aux_sym_9833 aux_sym_9833.Field aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem aux_sym_5639 : ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ x₀ : ℝ, ∀ (aux_sym_10075 h_step_22687 aux_sym_1105 c : ℕ) (B : ℝ)
    (AuxStruct101 : aux_sym_2318 L β₀ A a c B) (R : AuxNs3715 AuxStruct101 K₀ Q cH aux_sym_10075 h_step_22687 aux_sym_1105), x₀ ≤ AuxStruct101.x →
    ∀ p : R.supp, (p.1.1.P : ℕ) = R.q₀ →
      (R.L' p).aux_sym_7328 * (R.L' p).g.η + (⌈AuxStruct101.x ^ (a + 3)⌉₊ : ℝ) * ((R.L' p).auxDef_5233 + 2 * (R.L' p).g.η) ≤
        8 * AuxStruct101.x ^ (-27 : ℝ) := by
  intro β₀ A a K₀ Q cH
  have hlo : (fun x : ℝ => (3 * |(a + 12) * (cH : ℝ) + 10 * (a + 8)| +
      |40 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * ((a + 12) * cH + 11 * (a + 31))|) * Real.log x + 3)
      =o[Filter.atTop] id :=
    (Real.isLittleO_log_id_atTop.const_mul_left _).add (Asymptotics.isLittleO_const_id_atTop _)
  have aux_sym_398 : ∀ᶠ x : ℝ in Filter.atTop, Real.exp 2 ≤ x ∧
      (3 * |(a + 12) * (cH : ℝ) + 10 * (a + 8)| +
        |40 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * ((a + 12) * cH + 11 * (a + 31))|) * Real.log x + 3 ≤ x := by
    filter_upwards [hlo.bound one_pos, Filter.eventually_ge_atTop (Real.exp 2)] with x hx hx2
    refine ⟨hx2, ?_⟩
    have hx0 : 0 ≤ x := (Real.exp_pos 2).le.trans hx2
    simp only [Real.norm_eq_abs, id, one_mul, abs_of_nonneg hx0] at hx
    exact (le_abs_self _).trans hx
  obtain ⟨x₀, hx₀⟩ := Filter.eventually_atTop.mp aux_sym_398
  refine ⟨x₀, ?_⟩
  intro aux_sym_10075 h_step_22687 aux_sym_1105 c B AuxStruct101 R hx
  obtain ⟨hxe, hxl⟩ := hx₀ _ hx
  have hx3 : 3 ≤ AuxStruct101.x := by linarith [Real.add_one_le_exp (2 : ℝ)]
  have hx1 : 1 ≤ AuxStruct101.x := by linarith
  have hxpos : 0 < AuxStruct101.x := by linarith
  have h_step_51966 : 2 ≤ Real.log AuxStruct101.x := by
    rw [← Real.log_exp 2]; exact Real.log_le_log (Real.exp_pos 2) hxe
  have ha := R.fld_404
  have h_step_39626 : (1 : ℝ) ≤ cH := by exact_mod_cast R.fld_471
  set aux_sym_2031 : ℝ := (a + 12) * (cH : ℝ) + 10 * (a + 8) with h_step_4739
  set aux_sym_1382 : ℝ := 40 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * ((a + 12) * cH + 11 * (a + 31)) with hDz
  have h_step_31392 : 1 ≤ aux_sym_2031 := by
    have : 0 ≤ (a + 12) * (cH : ℝ) := by positivity
    linarith
  have h_step_23090 : 0 ≤ |aux_sym_1382| * Real.log AuxStruct101.x := mul_nonneg (abs_nonneg _) (by linarith)
  have h_step_35910 : 0 ≤ |aux_sym_2031| * Real.log AuxStruct101.x := mul_nonneg (abs_nonneg _) (by linarith)
  have h_step_3662 : 3 * (|aux_sym_2031| * Real.log AuxStruct101.x) + |aux_sym_1382| * Real.log AuxStruct101.x + 3 ≤ AuxStruct101.x := by
    have e : (3 * |aux_sym_2031| + |aux_sym_1382|) * Real.log AuxStruct101.x = 3 * (|aux_sym_2031| * Real.log AuxStruct101.x) + |aux_sym_1382| * Real.log AuxStruct101.x := by ring
    linarith
  have h_step_43038 : AuxStruct101.x ≤ R.q₀ := by
    have h1 : AuxStruct101.x ^ (1 : ℝ) ≤ AuxStruct101.x ^ aux_sym_2031 := Real.rpow_le_rpow_of_exponent_le hx1 h_step_31392
    rw [Real.rpow_one] at h1
    exact h1.trans R.fld_986
  have h_step_31928 : (0 : ℝ) < R.q₀ := by linarith
  have h_step_7959 : 2 ≤ Real.log R.q₀ := h_step_51966.trans (Real.log_le_log hxpos h_step_43038)
  intro p hP
  have h_step_15532 : (R.L' p).N₁ = ⌈AuxStruct101.x ^ (2 * (a + 30))⌉₊ := R.fld_2924 p.1 p.2
  have h_step_5214 : (R.L' p).m₁ = ⌈Real.log (p.1.1.P : ℕ) * AuxStruct101.x ^ (a + 30)⌉₊ := R.log_fld_3 p.1 p.2
  rw [hP] at h_step_5214
  have h_step_6298 : ((R.L' p).N₁ : ℝ) * (R.L' p).m₁ * (R.L' p).g.η = Real.log R.q₀ := by
    rw [← hP]; exact (R.L' p).aux_sym_5647
  have h_step_26 : (R.L' p).g.K = (R.L' p).N₁ * (R.L' p).aux_sym_7328 := (R.L' p).aux_sym_8422
  have aux_sym_4200 : Real.exp ((R.L' p).g.K * (R.L' p).g.η) ≤ R.Z := (R.L' p).aux_sym_4968
  have h_step_64 : (R.L' p).auxDef_5233 = (((R.L' p).N₁ : ℝ) - 1) * (R.L' p).g.η := rfl
  have h_step_18057 : (2 : ℝ) ≤ (R.L' p).N₁ := by exact_mod_cast (R.L' p).fld_1473
  have h_step_14500 : (1 : ℝ) ≤ (R.L' p).m₁ := by exact_mod_cast (R.L' p).fld_423
  set n1 : ℝ := ((R.L' p).N₁ : ℝ) with hn1
  set m1 : ℝ := ((R.L' p).m₁ : ℝ) with hm1
  set aux_sym_4428 : ℝ := ((R.L' p).aux_sym_7328 : ℝ) with hkp
  set η : ℝ := (R.L' p).g.η with h_step_55017
  set t : ℝ := AuxStruct101.x ^ (a + 30) with ht
  have h_step_652 : 0 < Real.log R.q₀ := by linarith
  have h_step_6479 : 0 < η := by
    have h0 : 0 < n1 * m1 * η := h_step_6298 ▸ h_step_652
    exact pos_of_mul_pos_right h0 (by positivity)
  have h_step_4179 : Real.log R.q₀ * t ≤ m1 := by rw [hm1, h_step_5214]; exact Nat.le_ceil _
  have h_step_13441 : n1 * η * t ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left h_step_4179 (by positivity : (0 : ℝ) ≤ n1 * η)
    have e1 : n1 * η * (Real.log R.q₀ * t) = n1 * η * t * Real.log R.q₀ := by ring
    have e2 : n1 * η * m1 = 1 * Real.log R.q₀ := by rw [← h_step_6298]; ring
    rw [e1, e2] at h
    exact le_of_mul_le_mul_right h h_step_652
  have h_step_35868 : AuxStruct101.x ^ (60 : ℕ) ≤ n1 := by
    have h1 : AuxStruct101.x ^ ((60 : ℕ) : ℝ) ≤ AuxStruct101.x ^ (2 * (a + 30)) :=
      Real.rpow_le_rpow_of_exponent_le hx1 (by push_cast; linarith)
    rw [Real.rpow_natCast] at h1
    rw [hn1, h_step_15532]
    exact h1.trans (Nat.le_ceil _)
  have h_step_27655 : aux_sym_4428 * η * n1 ≤ Real.log R.Z := by
    have hK : ((R.L' p).g.K : ℝ) = n1 * aux_sym_4428 := by rw [h_step_26]; push_cast; rfl
    have h := Real.log_le_log (Real.exp_pos _) aux_sym_4200
    rw [Real.log_exp, hK] at h
    linarith
  have h_step_13827 : 0 < R.Z := by linarith [R.aux_sym_5516]
  have h_step_55398 : Real.log R.Z ≤ |aux_sym_1382| * Real.log AuxStruct101.x := by
    have h := Real.log_le_log h_step_13827 R.aux_sym_3820
    rw [Real.log_rpow hxpos] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith))
  have h_step_15834 : (0 : ℝ) < AuxStruct101.x ^ (27 : ℕ) := by positivity
  have h_step_43815 : 0 < n1 := by linarith
  have aux_sym_5406 : AuxStruct101.x * AuxStruct101.x ^ (27 : ℕ) ≤ AuxStruct101.x ^ (60 : ℕ) := by
    rw [← pow_succ']; exact pow_le_pow_right₀ hx1 (by norm_num)
  have hA : aux_sym_4428 * η * AuxStruct101.x ^ (27 : ℕ) ≤ 1 := by
    have h1 : aux_sym_4428 * η * n1 ≤ AuxStruct101.x := by linarith
    have h2 : aux_sym_4428 * η * n1 * AuxStruct101.x ^ (27 : ℕ) ≤ 1 * n1 := by
      linarith [mul_le_mul_of_nonneg_right h1 h_step_15834.le]
    have h3 : aux_sym_4428 * η * AuxStruct101.x ^ (27 : ℕ) * n1 ≤ 1 * n1 := by linarith [h2]
    exact le_of_mul_le_mul_right h3 h_step_43815
  have hu1 : 1 ≤ AuxStruct101.x ^ (a + 3) := Real.one_le_rpow hx1 (by linarith)
  have aux_sym_5952 : (⌈AuxStruct101.x ^ (a + 3)⌉₊ : ℝ) ≤ 2 * AuxStruct101.x ^ (a + 3) := by
    have := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ AuxStruct101.x ^ (a + 3))
    linarith
  have hut : AuxStruct101.x ^ (a + 3) * AuxStruct101.x ^ (27 : ℕ) = t := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_add hxpos]; congr 1; push_cast; ring
  have hlen : (R.L' p).auxDef_5233 + 2 * η ≤ 2 * (n1 * η) := by
    rw [h_step_64]
    have e : (n1 - 1) * η = n1 * η - η := by ring
    have := le_mul_of_one_le_left h_step_6479.le (by linarith : (1 : ℝ) ≤ n1)
    linarith
  have hB : (⌈AuxStruct101.x ^ (a + 3)⌉₊ : ℝ) * ((R.L' p).auxDef_5233 + 2 * η) * AuxStruct101.x ^ (27 : ℕ) ≤ 4 := by
    have h_step_17229 : 0 ≤ (R.L' p).auxDef_5233 + 2 * η := by
      rw [h_step_64]
      have := mul_nonneg (by linarith : (0 : ℝ) ≤ n1 - 1) h_step_6479.le
      linarith
    calc (⌈AuxStruct101.x ^ (a + 3)⌉₊ : ℝ) * ((R.L' p).auxDef_5233 + 2 * η) * AuxStruct101.x ^ (27 : ℕ)
        ≤ (2 * AuxStruct101.x ^ (a + 3)) * (2 * (n1 * η)) * AuxStruct101.x ^ (27 : ℕ) := by gcongr
      _ = 4 * (n1 * η * (AuxStruct101.x ^ (a + 3) * AuxStruct101.x ^ (27 : ℕ))) := by ring
      _ = 4 * (n1 * η * t) := by rw [hut]
      _ ≤ 4 := by linarith
  have hrhs : 8 * AuxStruct101.x ^ (-27 : ℝ) = 8 / AuxStruct101.x ^ (27 : ℕ) := by
    rw [Real.rpow_neg hxpos.le, ← Real.rpow_natCast]; push_cast; ring
  rw [hrhs, le_div_iff₀ h_step_15834]
  have e : (aux_sym_4428 * η + (⌈AuxStruct101.x ^ (a + 3)⌉₊ : ℝ) * ((R.L' p).auxDef_5233 + 2 * η)) * AuxStruct101.x ^ (27 : ℕ) =
      aux_sym_4428 * η * AuxStruct101.x ^ (27 : ℕ) + (⌈AuxStruct101.x ^ (a + 3)⌉₊ : ℝ) * ((R.L' p).auxDef_5233 + 2 * η) * AuxStruct101.x ^ (27 : ℕ) := by ring
  rw [e]
  linarith

end aux_sym_10207.GaloisNumberFieldNs132
