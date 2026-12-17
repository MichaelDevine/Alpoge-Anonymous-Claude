module

public import Proofs.Measure.MeasureGaloisNumberField61
public import Proofs.Measure.MeasureGaloisNumberField244

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace aux_sym_10207.AuxNs1279

open aux_sym_9833 aux_sym_9833.Field aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem log_le_lem_158 (C : ℝ) (hC : 0 < C) :
    ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → C * Real.log x ^ 3 ≤ x := by
  have h := (Real.isLittleO_pow_log_id_atTop (n := 3)).bound (inv_pos.2 hC)
  obtain ⟨x₀, hx₀⟩ := Filter.eventually_atTop.1 h
  refine ⟨max x₀ 0, fun x hx => ?_⟩
  have h1 := hx₀ x (le_trans (le_max_left _ _) hx)
  have hx0 : 0 ≤ x := le_trans (le_max_right _ _) hx
  simp only [Real.norm_eq_abs, id] at h1
  rw [abs_of_nonneg hx0] at h1
  have h3 : Real.log x ^ 3 ≤ C⁻¹ * x := le_trans (le_abs_self _) h1
  calc C * Real.log x ^ 3 ≤ C * (C⁻¹ * x) := mul_le_mul_of_nonneg_left h3 hC.le
    _ = x := by field_simp

theorem aux_le_lem_9963 (sc : AuxStruct286) : sc.lo ≤ sc.Y := by
  have aux_sym_8036 : sc.ω.S.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    have h1 := sc.ω.aux_sym_7409
    rw [h, Finset.sum_empty] at h1
    exact zero_ne_one h1
  obtain ⟨P, hP⟩ := aux_sym_8036
  exact le_trans (sc.aux_sym_7862 P hP).1 (sc.aux_sym_7862 P hP).2

theorem exp_log_eq_lem_2 {r : ℝ} (hr : 0 < r) (k : ℕ) : r ^ k = Real.exp (k * Real.log r) := by
  rw [Real.exp_nat_mul, Real.exp_log hr]

theorem aux_le_lem_7760 {x ℓ D m n : ℝ} (hℓ : 1 ≤ ℓ) (hx : 1 ≤ x) (hD : 0 ≤ D)
    (hm : m ≤ x * ℓ ^ 2 + 1) (hn : n ≤ x + 1) (h_step_34892 : 100 * D * ℓ ^ 3 ≤ x) :
    20 * (m * (D * ℓ)) + 20 * (n * (D * ℓ)) + 20 * (D * ℓ) ≤ x ^ 2 := by
  have hxl : x ≤ x * ℓ ^ 2 := le_mul_of_one_le_right (by linarith) (one_le_pow₀ hℓ)
  have h1 : m + n + 1 ≤ 5 * (x * ℓ ^ 2) := by linarith
  have h2 : 0 ≤ D * ℓ := mul_nonneg hD (by linarith)
  calc 20 * (m * (D * ℓ)) + 20 * (n * (D * ℓ)) + 20 * (D * ℓ) = 20 * ((m + n + 1) * (D * ℓ)) := by ring
    _ ≤ 20 * (5 * (x * ℓ ^ 2) * (D * ℓ)) := by
      have := mul_le_mul_of_nonneg_right h1 h2
      linarith
    _ = x * (100 * D * ℓ ^ 3) := by ring
    _ ≤ x * x := mul_le_mul_of_nonneg_left h_step_34892 (by linarith)
    _ = x ^ 2 := by ring

theorem aux_sym_244 :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ h_step_22687 : ℕ, c₀ ≤ h_step_22687 → ∀ (aux_sym_10075 aux_sym_1105 c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (AuxStruct101 : aux_sym_2318 L β₀ A a c B) (R : AuxNs3715 AuxStruct101 K₀ Q cH aux_sym_10075 h_step_22687 aux_sym_1105), x₀ ≤ AuxStruct101.x →
      (∀ p : R.supp, (R.L' p).auxDef_6628 AuxStruct101.aux_sym_3042 AuxStruct101.aux_sym_3042 AuxStruct101.q ∧ (R.L' p).AuxNs421 AuxStruct101.aux_sym_3042 (AuxStruct101.aux_sym_3042 / 2) R.q' ∧
        R.q' * (R.L' p).Υ ≤ (R.L' p).top ∧ ((AuxStruct101.q : ℝ) * (R.L' p).Υ ≤ Real.exp (R.Z ^ 2))) ∧
      (∀ p ∈ R.finsetDef_14, (R.L' p).auxDef_6628 AuxStruct101.sc.n R.r' AuxStruct101.q) ∧
      (∀ p : R.supp, (p.1.1.P : ℕ) = R.q₀ → (R.L' p).AuxNs421 AuxStruct101.aux_sym_3042 AuxStruct101.sc.n R.q') := by
  intro β₀ A a K₀ Q cH
  refine ⟨0, fun h_step_22687 _ aux_sym_10075 aux_sym_1105 c B => ?_⟩
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = (a + 12) * cH + 10 * (a + 8) := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = |B| + 2 + 2 * |E| := ⟨_, rfl⟩
  have hD0 : 0 ≤ D := by rw [hD]; positivity
  obtain ⟨x₁, hx₁⟩ := log_le_lem_158 (100 * D + 1) (by positivity)
  refine ⟨max (max x₁ (Real.exp 1)) (5 + 5 * D), fun AuxStruct101 R hx => ?_⟩
  have hx1 : x₁ ≤ AuxStruct101.x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hxe : Real.exp 1 ≤ AuxStruct101.x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have h_step_13333 : 5 + 5 * D ≤ AuxStruct101.x := le_trans (le_max_right _ _) hx
  have hx0 : 0 < AuxStruct101.x := lt_of_lt_of_le (Real.exp_pos 1) hxe
  have aux_sym_2961 : 1 ≤ Real.log AuxStruct101.x := by
    have := Real.log_le_log (Real.exp_pos 1) hxe
    rwa [Real.log_exp] at this
  have h_step_17229 : 0 ≤ Real.log AuxStruct101.x := by linarith
  have h_step_34892 : 100 * D * Real.log AuxStruct101.x ^ 3 ≤ AuxStruct101.x := by
    have h := hx₁ AuxStruct101.x hx1
    have : 0 ≤ Real.log AuxStruct101.x ^ 3 := by positivity
    linarith
  have ha : 0 ≤ a := R.fld_404
  have h_step_39626 : (1 : ℝ) ≤ cH := by exact_mod_cast R.fld_471
  have aux_sym_4735 : 1 ≤ E := by
    have : 0 ≤ (a + 12) * (cH : ℝ) := by positivity
    rw [hE]; linarith
  have h_step_55940 : |E| = E := abs_of_nonneg (by linarith)
  have h_step_31928 : (0 : ℝ) < R.q₀ := by exact_mod_cast R.prime_fld_3.pos
  have hxE : 0 < AuxStruct101.x ^ E := Real.rpow_pos_of_pos hx0 E
  have h_step_982 : Real.log R.q₀ ≤ Real.log 2 + E * Real.log AuxStruct101.x := by
    have h := Real.log_le_log h_step_31928 (show (R.q₀ : ℝ) ≤ 2 * AuxStruct101.x ^ E by rw [hE]; exact R.fld_2985)
    rwa [Real.log_mul (by norm_num) hxE.ne', Real.log_rpow hx0] at h
  have h_step_21325 : E * Real.log AuxStruct101.x ≤ Real.log R.q₀ := by
    have h := Real.log_le_log hxE (show AuxStruct101.x ^ E ≤ (R.q₀ : ℝ) by rw [hE]; exact R.fld_986)
    rwa [Real.log_rpow hx0] at h
  have h_step_11388 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have h_step_12468 : 0 ≤ |B| * Real.log AuxStruct101.x := mul_nonneg (abs_nonneg B) h_step_17229
  have h_step_41195 : 2 * Real.log R.q₀ ≤ D * Real.log AuxStruct101.x := by
    rw [hD, h_step_55940]; linarith
  have h_step_4305 : Real.log AuxStruct101.x ≤ E * Real.log AuxStruct101.x := le_mul_of_one_le_left h_step_17229 aux_sym_4735
  have hlg : Real.log AuxStruct101.x ≤ Real.log R.q₀ := le_trans h_step_4305 h_step_21325
  have hg0 : 0 ≤ Real.log R.q₀ := by linarith
  have h_step_10179 := AuxStruct101.aux_sym_4392
  have aux_sym_1266 : (1 : ℝ) ≤ R.Z := le_trans (by norm_num) R.aux_sym_5516
  have h_step_23650 : 1 ≤ AuxStruct101.h := le_trans (one_le_pow₀ aux_sym_1266) R.fld_2191
  have hT : (100 : ℝ) ≤ AuxStruct101.sc.T := AuxStruct101.sc.aux_sym_5686
  have h_step_11548 : 1 ≤ AuxStruct101.sc.lo := by
    have h1 : (1 : ℝ) ≤ AuxStruct101.h * AuxStruct101.sc.T := one_le_mul_of_one_le_of_one_le h_step_23650 (by linarith)
    exact le_trans (one_le_pow₀ h1) h_step_10179.aux_sym_4805
  have h_step_40926 := aux_le_lem_9963 AuxStruct101.sc
  have h_step_33655 : 0 < AuxStruct101.sc.Y := by linarith
  have h_step_54627 : 0 < AuxStruct101.sc.lo := by linarith
  have h_step_10955 : 0 ≤ Real.log AuxStruct101.sc.lo := Real.log_nonneg h_step_11548
  have h_step_18595 : Real.log AuxStruct101.sc.lo ≤ Real.log AuxStruct101.sc.Y := Real.log_le_log h_step_54627 h_step_40926
  have hyw : Real.log AuxStruct101.sc.Y ≤ D * Real.log AuxStruct101.x := by
    have h := h_step_10179.log_fld_51
    have : B * Real.log AuxStruct101.x ≤ |B| * Real.log AuxStruct101.x := mul_le_mul_of_nonneg_right (le_abs_self B) h_step_17229
    have : 0 ≤ |E| * Real.log AuxStruct101.x := mul_nonneg (abs_nonneg E) h_step_17229
    rw [hD]; linarith
  have h_step_45958 : Real.log AuxStruct101.sc.lo ≤ D * Real.log AuxStruct101.x := le_trans h_step_18595 hyw
  have hw0 : 0 ≤ D * Real.log AuxStruct101.x := mul_nonneg hD0 h_step_17229
  have aux_sym_2439 : (0 : ℝ) < AuxStruct101.q := by
    have := AuxStruct101.fld_337.out
    exact_mod_cast Nat.pos_of_ne_zero this
  have h_step_22283 := AuxStruct101.log_fld_26
  have h_step_34006 := AuxStruct101.aux_sym_1894
  have h_step_52480 : AuxStruct101.x ^ 3 ≤ R.Z := by
    have h1 : (1 : ℝ) ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) :=
      one_le_pow₀ (by exact_mod_cast R.prime_fld_3.one_lt.le)
    have h2 : AuxStruct101.x ^ (3 : ℕ) ≤ AuxStruct101.x ^ (4 * (a + 30)) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by push_cast; linarith)
    have h3 : 0 ≤ AuxStruct101.x ^ (4 * (a + 30)) := Real.rpow_nonneg hx0.le _
    exact le_trans h2 (le_trans (le_mul_of_one_le_left h3 h1) R.alg_hom_card_fld)
  have hx3 : 3 * AuxStruct101.x ^ 2 + 1 ≤ AuxStruct101.x ^ 3 := by
    have h1 : 5 * AuxStruct101.x ^ 2 ≤ AuxStruct101.x * AuxStruct101.x ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    have h2 : 1 ≤ AuxStruct101.x ^ 2 := one_le_pow₀ (by linarith)
    calc 3 * AuxStruct101.x ^ 2 + 1 ≤ 5 * AuxStruct101.x ^ 2 := by linarith
      _ ≤ AuxStruct101.x * AuxStruct101.x ^ 2 := h1
      _ = AuxStruct101.x ^ 3 := by ring
  have h_step_41528 : R.Z ≤ R.Z ^ 5 := le_self_pow₀ aux_sym_1266 (by norm_num)
  have hZ2 : R.Z ≤ R.Z ^ 2 := le_self_pow₀ aux_sym_1266 (by norm_num)
  have aux_sym_7034 : AuxStruct101.sc.n = ⌈AuxStruct101.x⌉₊ := h_step_10179.n_eq
  have aux_sym_10062 : (AuxStruct101.sc.n : ℝ) ≤ AuxStruct101.x + 1 := by rw [aux_sym_7034]; exact (Nat.ceil_lt_add_one hx0.le).le
  have hn_ge : AuxStruct101.x ≤ (AuxStruct101.sc.n : ℝ) := by rw [aux_sym_7034]; exact Nat.le_ceil _
  have h_step_48252 : (AuxStruct101.aux_sym_3042 : ℝ) ≤ AuxStruct101.x * Real.log AuxStruct101.x ^ 2 + 1 :=
    (Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ AuxStruct101.x * Real.log AuxStruct101.x ^ 2)).le
  have h_step_20283 := aux_le_lem_7760 aux_sym_2961 (by linarith : (1 : ℝ) ≤ AuxStruct101.x) hD0 h_step_48252 aux_sym_10062 h_step_34892
  have hmw : 0 ≤ (AuxStruct101.aux_sym_3042 : ℝ) * (D * Real.log AuxStruct101.x) := mul_nonneg (Nat.cast_nonneg _) hw0
  have h_step_36821 : 0 ≤ (AuxStruct101.sc.n : ℝ) * (D * Real.log AuxStruct101.x) := mul_nonneg (Nat.cast_nonneg _) hw0
  have h_step_28654 : (AuxStruct101.aux_sym_3042 : ℝ) * Real.log AuxStruct101.sc.Y ≤ AuxStruct101.aux_sym_3042 * (D * Real.log AuxStruct101.x) :=
    mul_le_mul_of_nonneg_left hyw (Nat.cast_nonneg _)
  have hny : (AuxStruct101.sc.n : ℝ) * Real.log AuxStruct101.sc.Y ≤ AuxStruct101.sc.n * (D * Real.log AuxStruct101.x) :=
    mul_le_mul_of_nonneg_left hyw (Nat.cast_nonneg _)
  have hng : (AuxStruct101.sc.n : ℝ) * Real.log R.q₀ ≤ AuxStruct101.sc.n * (D * Real.log AuxStruct101.x) :=
    mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  have h_step_47067 : Q < R.q₀ := lt_of_le_of_lt R.fld_1327 R.fld_321
  have h_step_18664 : (0 : ℝ) < Q := by exact_mod_cast R.prime_fld.pos
  have h_step_28002 : Real.log Q ≤ Real.log R.q₀ := Real.log_le_log h_step_18664 (by exact_mod_cast h_step_47067.le)
  have h_step_39236 : (R.q' : ℝ) = (Q : ℝ) ^ R.r' * (R.q₀ : ℝ) ^ AuxStruct101.sc.n := by
    simp only [AuxNs3715.q']; push_cast; ring
  have h_step_32714 : (R.q' : ℝ) ≤ AuxStruct101.q := by
    rw [h_step_39236]
    have h := R.fld_1505
    have h1 : 1 ≤ AuxStruct101.sc.lo ^ 3 := one_le_pow₀ h_step_11548
    have h2 : 0 ≤ (Q : ℝ) ^ R.r' * (R.q₀ : ℝ) ^ AuxStruct101.sc.n := by positivity
    calc (Q : ℝ) ^ R.r' * (R.q₀ : ℝ) ^ AuxStruct101.sc.n = (Q : ℝ) ^ R.r' * (R.q₀ : ℝ) ^ AuxStruct101.sc.n * 1 := by ring
      _ ≤ (Q : ℝ) ^ R.r' * (R.q₀ : ℝ) ^ AuxStruct101.sc.n * AuxStruct101.sc.lo ^ 3 := mul_le_mul_of_nonneg_left h1 h2
      _ ≤ AuxStruct101.q := h
  have h_step_14773 : R.q' ≤ AuxStruct101.q := by exact_mod_cast h_step_32714
  have h_step_18382 : 0 < (Q : ℝ) * AuxStruct101.sc.lo ^ 3 := mul_pos h_step_18664 (pow_pos h_step_54627 3)
  have h_step_2128 : ∀ X : ℝ, X * ((Q : ℝ) * AuxStruct101.sc.lo ^ 3) ≤ AuxStruct101.q → X < R.q' := by
    intro X hX
    have h := R.fld_747
    have e : (Q : ℝ) ^ (R.r' + 1) * (R.q₀ : ℝ) ^ AuxStruct101.sc.n * AuxStruct101.sc.lo ^ 3 =
        ((Q : ℝ) ^ R.r' * (R.q₀ : ℝ) ^ AuxStruct101.sc.n) * ((Q : ℝ) * AuxStruct101.sc.lo ^ 3) := by ring
    rw [e] at h
    rw [h_step_39236]
    exact lt_of_mul_lt_mul_right (lt_of_le_of_lt hX h) h_step_18382.le
  have h_step_14140 : (Q : ℝ) * AuxStruct101.sc.lo ^ 3 = Real.exp (Real.log Q + 3 * Real.log AuxStruct101.sc.lo) := by
    rw [Real.exp_add, Real.exp_log h_step_18664, exp_log_eq_lem_2 h_step_54627]
    norm_num
  have eq : (AuxStruct101.q : ℝ) = Real.exp (Real.log AuxStruct101.q) := (Real.exp_log aux_sym_2439).symm
  have pf : ∀ p : R.supp, (5 : ℝ) ≤ ((R.L' p).P : ℝ) ∧ ((R.L' p).P : ℝ) ≤ (R.q₀ : ℝ) ^ 2 ∧
      ((R.L' p).Υ : ℝ) ≤ ((R.L' p).P : ℝ) * AuxStruct101.sc.lo ^ 2 ∧ (R.L' p).sc.Y = AuxStruct101.sc.Y ∧
      ((R.L' p).top : ℝ) = ((R.L' p).P : ℝ) ^ ⌈R.Z ^ 5⌉₊ := by
    intro p
    have h5 : 5 ≤ (R.L' p).P := (R.pl p.1 p.2).aux_sym_10850
    have hmem := (R.mem_supp p.1).1 p.2
    have h_step_39703 : (R.L' p).P ≤ R.q₀ ^ 2 := by
      show (p.1.1.P : ℕ) ≤ R.q₀ ^ 2
      rcases hmem with h | h
      · exact h.2
      · rw [h]; exact le_trans h_step_47067.le (Nat.le_self_pow two_ne_zero _)
    refine ⟨by exact_mod_cast h5, by exact_mod_cast h_step_39703, ?_, R.Y'_eq, Nat.cast_pow _ _⟩
    calc ((R.L' p).Υ : ℝ) = (((p.1.1.P : ℕ) : ℝ)) ^ (R.pl p.1 p.2).υ := Nat.cast_pow _ _
      _ ≤ _ := by rw [← R.fld_2492]; exact (R.pl p.1 p.2).fld_189
  have aux_sym_4565 : ∀ p : R.supp, 0 < ((R.L' p).P : ℝ) ∧ 1 ≤ Real.log ((R.L' p).P : ℝ) ∧
      Real.log ((R.L' p).P : ℝ) ≤ D * Real.log AuxStruct101.x ∧
      (∀ k : ℕ, ((R.L' p).Υ : ℝ) ^ k ≤
        Real.exp (k * (Real.log ((R.L' p).P : ℝ) + 2 * Real.log AuxStruct101.sc.lo))) := by
    intro p
    obtain ⟨h_step_25930, h_step_8840, h_step_2954, -, -⟩ := pf p
    have h_step_5230 : (0 : ℝ) < (R.L' p).P := by linarith
    refine ⟨h_step_5230, ?_, ?_, ?_⟩
    · have he : Real.exp 1 ≤ 5 := by
        have := Real.exp_one_lt_d9
        norm_num at this
        linarith
      have := Real.log_le_log (Real.exp_pos 1) (le_trans he h_step_25930)
      rwa [Real.log_exp] at this
    · have h := Real.log_le_log h_step_5230 h_step_8840
      rw [Real.log_pow] at h
      push_cast at h
      linarith
    · intro k
      rw [Real.exp_nat_mul]
      apply pow_le_pow_left₀ (Nat.cast_nonneg _)
      calc ((R.L' p).Υ : ℝ) ≤ ((R.L' p).P : ℝ) * AuxStruct101.sc.lo ^ 2 := h_step_2954
        _ = Real.exp (Real.log ((R.L' p).P : ℝ) + 2 * Real.log AuxStruct101.sc.lo) := by
          rw [Real.exp_add, Real.exp_log h_step_5230, exp_log_eq_lem_2 h_step_54627 2]; norm_num
  have h_step_20603 : ∀ p : R.supp, (AuxStruct101.q : ℝ) * (R.L' p).Υ ≤
      Real.exp (Real.log AuxStruct101.q + (Real.log ((R.L' p).P : ℝ) + 2 * Real.log AuxStruct101.sc.lo)) := by
    intro p
    obtain ⟨-, -, -, h_step_53200⟩ := aux_sym_4565 p
    have h := h_step_53200 1
    rw [pow_one, Nat.cast_one, one_mul] at h
    rw [Real.exp_add, Real.exp_log aux_sym_2439]
    exact mul_le_mul_of_nonneg_left h aux_sym_2439.le
  have h_step_20738 : ∀ p : R.supp, AuxStruct101.q * (R.L' p).Υ ≤ (R.L' p).top := by
    intro p
    obtain ⟨h_step_5230, h_step_37938, h_step_16510, -⟩ := aux_sym_4565 p
    obtain ⟨-, -, -, -, htop⟩ := pf p
    have hc : R.Z ^ 5 ≤ (⌈R.Z ^ 5⌉₊ : ℝ) := Nat.le_ceil _
    have h1 : (R.Z ^ 5 - 1) * 1 ≤ (R.Z ^ 5 - 1) * Real.log ((R.L' p).P : ℝ) :=
      mul_le_mul_of_nonneg_left h_step_37938 (by linarith)
    have h2 : R.Z ^ 5 * Real.log ((R.L' p).P : ℝ) ≤ (⌈R.Z ^ 5⌉₊ : ℝ) * Real.log ((R.L' p).P : ℝ) :=
      mul_le_mul_of_nonneg_right hc (by linarith)
    have : (AuxStruct101.q : ℝ) * (R.L' p).Υ ≤ (R.L' p).top := by
      rw [htop, exp_log_eq_lem_2 h_step_5230]
      refine le_trans (h_step_20603 p) (Real.exp_le_exp.2 ?_)
      linarith
    exact_mod_cast this
  have h_step_37975 : ∀ p : R.supp, (AuxStruct101.q : ℝ) * (R.L' p).Υ ≤ Real.exp (R.Z ^ 2) := by
    intro p
    obtain ⟨-, -, h_step_16510, -⟩ := aux_sym_4565 p
    refine le_trans (h_step_20603 p) (Real.exp_le_exp.2 ?_)
    linarith
  have h_step_29836 : ∀ p : R.supp, R.q' * (R.L' p).Υ ≤ (R.L' p).top :=
    fun p => le_trans (Nat.mul_le_mul_right _ h_step_14773) (h_step_20738 p)
  have h_step_18468 : ∀ p : R.supp, (R.L' p).sc.Y ^ AuxStruct101.aux_sym_3042 * ((R.L' p).Υ : ℝ) ^ 2 < R.q' := by
    intro p
    obtain ⟨-, -, h_step_16510, h_step_53200⟩ := aux_sym_4565 p
    obtain ⟨-, -, -, hY, -⟩ := pf p
    rw [hY]
    apply h_step_2128
    rw [h_step_14140, exp_log_eq_lem_2 h_step_33655]
    calc Real.exp (AuxStruct101.aux_sym_3042 * Real.log AuxStruct101.sc.Y) * ((R.L' p).Υ : ℝ) ^ 2 *
          Real.exp (Real.log Q + 3 * Real.log AuxStruct101.sc.lo)
        ≤ Real.exp (AuxStruct101.aux_sym_3042 * Real.log AuxStruct101.sc.Y) *
          Real.exp (2 * (Real.log ((R.L' p).P : ℝ) + 2 * Real.log AuxStruct101.sc.lo)) *
          Real.exp (Real.log Q + 3 * Real.log AuxStruct101.sc.lo) := by
          gcongr; exact_mod_cast h_step_53200 2
      _ ≤ Real.exp (Real.log AuxStruct101.q) := by
          rw [← Real.exp_add, ← Real.exp_add]; apply Real.exp_le_exp.2; linarith
      _ = AuxStruct101.q := Real.exp_log aux_sym_2439
  have h_step_46695 : ∀ p : R.supp, (R.L' p).P ^ (AuxStruct101.aux_sym_3042 / 2) * (R.L' p).Υ ^ 2 ≤ R.q' := by
    intro p
    obtain ⟨h_step_5230, h_step_37938, h_step_16510, h_step_53200⟩ := aux_sym_4565 p
    have hd : ((AuxStruct101.aux_sym_3042 / 2 : ℕ) : ℝ) ≤ AuxStruct101.aux_sym_3042 := by exact_mod_cast Nat.div_le_self _ _
    have aux_sym_4142 : ((AuxStruct101.aux_sym_3042 / 2 : ℕ) : ℝ) * Real.log ((R.L' p).P : ℝ) ≤ AuxStruct101.aux_sym_3042 * (D * Real.log AuxStruct101.x) :=
      le_trans (mul_le_mul_of_nonneg_right hd (by linarith))
        (mul_le_mul_of_nonneg_left h_step_16510 (Nat.cast_nonneg _))
    have : ((R.L' p).P : ℝ) ^ (AuxStruct101.aux_sym_3042 / 2) * ((R.L' p).Υ : ℝ) ^ 2 < R.q' := by
      apply h_step_2128
      rw [h_step_14140, exp_log_eq_lem_2 h_step_5230]
      calc Real.exp (((AuxStruct101.aux_sym_3042 / 2 : ℕ) : ℝ) * Real.log ((R.L' p).P : ℝ)) * ((R.L' p).Υ : ℝ) ^ 2 *
            Real.exp (Real.log Q + 3 * Real.log AuxStruct101.sc.lo)
          ≤ Real.exp (((AuxStruct101.aux_sym_3042 / 2 : ℕ) : ℝ) * Real.log ((R.L' p).P : ℝ)) *
            Real.exp (2 * (Real.log ((R.L' p).P : ℝ) + 2 * Real.log AuxStruct101.sc.lo)) *
            Real.exp (Real.log Q + 3 * Real.log AuxStruct101.sc.lo) := by
            gcongr; exact_mod_cast h_step_53200 2
        _ ≤ Real.exp (Real.log AuxStruct101.q) := by
            rw [← Real.exp_add, ← Real.exp_add]; apply Real.exp_le_exp.2; linarith
        _ = AuxStruct101.q := Real.exp_log aux_sym_2439
    exact_mod_cast this.le
  refine ⟨fun p => ⟨?_, ?_, h_step_29836 p, h_step_37975 p⟩, fun p hp => ?_, fun p hp => ?_⟩
  ·
    obtain ⟨h_step_5230, h_step_37938, h_step_16510, h_step_53200⟩ := aux_sym_4565 p
    obtain ⟨-, -, -, hY, -⟩ := pf p
    unfold AuxNs3964.auxDef_6628
    refine ⟨?_, ?_, Or.inl (h_step_20738 p)⟩
    · rw [hY, exp_log_eq_lem_2 h_step_33655]
      calc Real.exp (AuxStruct101.aux_sym_3042 * Real.log AuxStruct101.sc.Y) * ((R.L' p).Υ : ℝ) ^ 4
          ≤ Real.exp (AuxStruct101.aux_sym_3042 * Real.log AuxStruct101.sc.Y) *
            Real.exp (4 * (Real.log ((R.L' p).P : ℝ) + 2 * Real.log AuxStruct101.sc.lo)) := by
            gcongr; exact_mod_cast h_step_53200 4
        _ ≤ Real.exp (Real.log AuxStruct101.q) := by
            rw [← Real.exp_add]; apply Real.exp_le_exp.2; linarith
        _ = AuxStruct101.q := Real.exp_log aux_sym_2439
    · have hmp : (AuxStruct101.aux_sym_3042 : ℝ) * Real.log ((R.L' p).P : ℝ) ≤ AuxStruct101.aux_sym_3042 * (D * Real.log AuxStruct101.x) :=
        mul_le_mul_of_nonneg_left h_step_16510 (Nat.cast_nonneg _)
      have : ((R.L' p).P : ℝ) ^ AuxStruct101.aux_sym_3042 * ((R.L' p).Υ : ℝ) ^ 4 ≤ AuxStruct101.q := by
        rw [exp_log_eq_lem_2 h_step_5230]
        calc Real.exp (AuxStruct101.aux_sym_3042 * Real.log ((R.L' p).P : ℝ)) * ((R.L' p).Υ : ℝ) ^ 4
            ≤ Real.exp (AuxStruct101.aux_sym_3042 * Real.log ((R.L' p).P : ℝ)) *
              Real.exp (4 * (Real.log ((R.L' p).P : ℝ) + 2 * Real.log AuxStruct101.sc.lo)) := by
              gcongr; exact_mod_cast h_step_53200 4
          _ ≤ Real.exp (Real.log AuxStruct101.q) := by
              rw [← Real.exp_add]; apply Real.exp_le_exp.2; linarith
          _ = AuxStruct101.q := Real.exp_log aux_sym_2439
      exact_mod_cast this
  ·
    unfold AuxNs3964.AuxNs421
    exact ⟨(h_step_18468 p).le, h_step_46695 p, Or.inl (h_step_29836 p)⟩
  ·
    have hPQ : (p.1.1.P : ℕ) = Q := (Finset.mem_filter.1 hp).2
    obtain ⟨h_step_5230, h_step_37938, h_step_16510, h_step_53200⟩ := aux_sym_4565 p
    obtain ⟨-, -, h_step_2954, hY, -⟩ := pf p
    have hQP : ((R.L' p).P : ℝ) = Q := by
      show ((p.1.1.P : ℕ) : ℝ) = Q
      exact_mod_cast hPQ
    unfold AuxNs3964.auxDef_6628
    refine ⟨?_, ?_, Or.inl (h_step_20738 p)⟩
    · rw [hY, exp_log_eq_lem_2 h_step_33655]
      calc Real.exp (AuxStruct101.sc.n * Real.log AuxStruct101.sc.Y) * ((R.L' p).Υ : ℝ) ^ 4
          ≤ Real.exp (AuxStruct101.sc.n * Real.log AuxStruct101.sc.Y) *
            Real.exp (4 * (Real.log ((R.L' p).P : ℝ) + 2 * Real.log AuxStruct101.sc.lo)) := by
            gcongr; exact_mod_cast h_step_53200 4
        _ ≤ Real.exp (Real.log AuxStruct101.q) := by
            rw [← Real.exp_add]; apply Real.exp_le_exp.2; linarith
        _ = AuxStruct101.q := Real.exp_log aux_sym_2439
    · have h_step_41736 : (Q : ℝ) ^ 4 * AuxStruct101.sc.lo ^ 5 ≤ (R.q₀ : ℝ) ^ AuxStruct101.sc.n := by
        rw [exp_log_eq_lem_2 h_step_18664, exp_log_eq_lem_2 h_step_54627, exp_log_eq_lem_2 h_step_31928, ← Real.exp_add]
        apply Real.exp_le_exp.2
        have h1 : AuxStruct101.x * Real.log R.q₀ ≤ AuxStruct101.sc.n * Real.log R.q₀ := mul_le_mul_of_nonneg_right hn_ge hg0
        have h2 : (AuxStruct101.x - 4) * Real.log AuxStruct101.x ≤ (AuxStruct101.x - 4) * Real.log R.q₀ :=
          mul_le_mul_of_nonneg_left hlg (by linarith)
        have h3 : 5 * D * Real.log AuxStruct101.x ≤ (AuxStruct101.x - 4) * Real.log AuxStruct101.x :=
          mul_le_mul_of_nonneg_right (by linarith) h_step_17229
        push_cast
        linarith
      have h_step_38549 : ((R.L' p).Υ : ℝ) ≤ Q * AuxStruct101.sc.lo ^ 2 := by rw [← hQP]; exact h_step_2954
      have hn3 : 0 ≤ (Q : ℝ) ^ R.r' * AuxStruct101.sc.lo ^ 3 := mul_nonneg (by positivity) (pow_nonneg h_step_54627.le 3)
      have : ((R.L' p).P : ℝ) ^ R.r' * ((R.L' p).Υ : ℝ) ^ 4 ≤ AuxStruct101.q := by
        rw [hQP]
        calc (Q : ℝ) ^ R.r' * ((R.L' p).Υ : ℝ) ^ 4 ≤ (Q : ℝ) ^ R.r' * ((Q : ℝ) * AuxStruct101.sc.lo ^ 2) ^ 4 := by
              gcongr
          _ = ((Q : ℝ) ^ R.r' * AuxStruct101.sc.lo ^ 3) * ((Q : ℝ) ^ 4 * AuxStruct101.sc.lo ^ 5) := by ring
          _ ≤ ((Q : ℝ) ^ R.r' * AuxStruct101.sc.lo ^ 3) * (R.q₀ : ℝ) ^ AuxStruct101.sc.n := mul_le_mul_of_nonneg_left h_step_41736 hn3
          _ = (Q : ℝ) ^ R.r' * (R.q₀ : ℝ) ^ AuxStruct101.sc.n * AuxStruct101.sc.lo ^ 3 := by ring
          _ ≤ AuxStruct101.q := R.fld_1505
      exact_mod_cast this
  ·
    obtain ⟨h_step_5230, h_step_37938, h_step_16510, h_step_53200⟩ := aux_sym_4565 p
    have h_step_28951 : ((R.L' p).P : ℝ) = R.q₀ := by
      show ((p.1.1.P : ℕ) : ℝ) = R.q₀
      exact_mod_cast hp
    unfold AuxNs3964.AuxNs421
    refine ⟨(h_step_18468 p).le, ?_, Or.inl (h_step_29836 p)⟩
    have : ((R.L' p).P : ℝ) ^ AuxStruct101.sc.n * ((R.L' p).Υ : ℝ) ^ 2 < R.q' := by
      apply h_step_2128
      rw [h_step_28951, h_step_14140, exp_log_eq_lem_2 h_step_31928]
      calc Real.exp (AuxStruct101.sc.n * Real.log R.q₀) * ((R.L' p).Υ : ℝ) ^ 2 *
            Real.exp (Real.log Q + 3 * Real.log AuxStruct101.sc.lo)
          ≤ Real.exp (AuxStruct101.sc.n * Real.log R.q₀) *
            Real.exp (2 * (Real.log ((R.L' p).P : ℝ) + 2 * Real.log AuxStruct101.sc.lo)) *
            Real.exp (Real.log Q + 3 * Real.log AuxStruct101.sc.lo) := by
            gcongr; exact_mod_cast h_step_53200 2
        _ ≤ Real.exp (Real.log AuxStruct101.q) := by
            rw [← Real.exp_add, ← Real.exp_add]; apply Real.exp_le_exp.2; linarith
        _ = AuxStruct101.q := Real.exp_log aux_sym_2439
    exact_mod_cast this.le

end aux_sym_10207.AuxNs1279
