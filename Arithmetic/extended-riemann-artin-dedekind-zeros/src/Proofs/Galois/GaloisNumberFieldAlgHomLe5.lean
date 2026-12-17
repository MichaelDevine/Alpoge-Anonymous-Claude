module
public import Proofs.Measure.MeasureGaloisNumberField61

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace aux_sym_10207.GaloisNumberFieldNs66.GaloisNumberFieldNs2

open aux_sym_9833 aux_sym_9833.Field aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]


theorem aux_le_lem_2501 : ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ x₀ : ℝ, ∀ (aux_sym_10075 h_step_22687 aux_sym_1105 c : ℕ) (B : ℝ)
    (AuxStruct101 : aux_sym_2318 L β₀ A a c B) (R : AuxNs3715 AuxStruct101 K₀ Q cH aux_sym_10075 h_step_22687 aux_sym_1105), x₀ ≤ AuxStruct101.x →
    ∀ p : R.supp,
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
  have h_step_23090 : 0 ≤ |aux_sym_1382| * Real.log AuxStruct101.x := mul_nonneg (abs_nonneg _) (by linarith)
  have h_step_35910 : 0 ≤ |aux_sym_2031| * Real.log AuxStruct101.x := mul_nonneg (abs_nonneg _) (by linarith)
  have h_step_3662 : 3 * (|aux_sym_2031| * Real.log AuxStruct101.x) + |aux_sym_1382| * Real.log AuxStruct101.x + 3 ≤ AuxStruct101.x := by
    have e : (3 * |aux_sym_2031| + |aux_sym_1382|) * Real.log AuxStruct101.x = 3 * (|aux_sym_2031| * Real.log AuxStruct101.x) + |aux_sym_1382| * Real.log AuxStruct101.x := by ring
    linarith
  intro p
  have h_step_15532 : (R.L' p).N₁ = ⌈AuxStruct101.x ^ (2 * (a + 30))⌉₊ := R.fld_2924 p.1 p.2
  have h_step_5214 : (R.L' p).m₁ = ⌈Real.log (p.1.1.P : ℕ) * AuxStruct101.x ^ (a + 30)⌉₊ := R.log_fld_3 p.1 p.2
  have h_step_6298 : ((R.L' p).N₁ : ℝ) * (R.L' p).m₁ * (R.L' p).g.η = Real.log ((p.1.1.P : ℕ) : ℝ) :=
    (R.L' p).aux_sym_5647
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
  have h_step_652 : 0 < Real.log ((p.1.1.P : ℕ) : ℝ) :=
    Real.log_pos (by exact_mod_cast p.1.1.P.2.one_lt)
  have h_step_6479 : 0 < η := by
    have h0 : 0 < n1 * m1 * η := h_step_6298 ▸ h_step_652
    exact pos_of_mul_pos_right h0 (by positivity)
  have h_step_4179 : Real.log ((p.1.1.P : ℕ) : ℝ) * t ≤ m1 := by rw [hm1, h_step_5214]; exact Nat.le_ceil _
  have h_step_13441 : n1 * η * t ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left h_step_4179 (by positivity : (0 : ℝ) ≤ n1 * η)
    have e1 : n1 * η * (Real.log ((p.1.1.P : ℕ) : ℝ) * t) = n1 * η * t * Real.log ((p.1.1.P : ℕ) : ℝ) := by ring
    have e2 : n1 * η * m1 = 1 * Real.log ((p.1.1.P : ℕ) : ℝ) := by rw [← h_step_6298]; ring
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


theorem aux_le_lem_8524 {x G aux_sym_2105 I P aux_sym_1028 r n : ℝ} (hx : 1 ≤ x) (h_step_41509 : 0 ≤ G) (hG : 320 * G ≤ x) (h_step_37854 : 0 ≤ aux_sym_2105)
    (hI : 1 ≤ I) (hP0 : 0 < P) (hP : P ≤ 2 * I * x) (h_step_37485 : 0 ≤ aux_sym_1028) (h_step_42392 : aux_sym_1028 ≤ 10 * x ^ (-27 : ℝ))
    (hr0 : 0 ≤ r) (hr : r ≤ 2 * x ^ 2) (aux_sym_1930 : 0 ≤ n) (hn : n ≤ 2 * x) :
    G * (r * n * aux_sym_2105 * aux_sym_1028) ≤ I * aux_sym_2105 * x ^ (-8 : ℝ) / (4 * P) := by
  have hx0 : 0 < x := by linarith
  have hu0 : 0 < x ^ (-27 : ℝ) := Real.rpow_pos_of_pos hx0 _
  have h_step_21241 : x ^ (-8 : ℝ) = x ^ (-27 : ℝ) * x ^ 19 := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hx0]; norm_num
  have hx2 : 0 ≤ 2 * x ^ 2 := by positivity
  have h1 : r * n ≤ (2 * x ^ 2) * (2 * x) := mul_le_mul hr hn aux_sym_1930 hx2
  have h2 : r * n * aux_sym_2105 ≤ (2 * x ^ 2) * (2 * x) * aux_sym_2105 := mul_le_mul_of_nonneg_right h1 h_step_37854
  have h3 : r * n * aux_sym_2105 * aux_sym_1028 ≤ (2 * x ^ 2) * (2 * x) * aux_sym_2105 * (10 * x ^ (-27 : ℝ)) :=
    mul_le_mul h2 h_step_42392 h_step_37485 (mul_nonneg (mul_nonneg hx2 (by linarith)) h_step_37854)
  have h4 : G * (r * n * aux_sym_2105 * aux_sym_1028) ≤ G * ((2 * x ^ 2) * (2 * x) * aux_sym_2105 * (10 * x ^ (-27 : ℝ))) :=
    mul_le_mul_of_nonneg_left h3 h_step_41509
  have hI0 : 0 < I := by linarith
  have hnum : 0 ≤ I * aux_sym_2105 * x ^ (-8 : ℝ) := by
    rw [h_step_21241]; exact mul_nonneg (mul_nonneg hI0.le h_step_37854) (mul_nonneg hu0.le (pow_nonneg hx0.le _))
  have h5 : I * aux_sym_2105 * x ^ (-8 : ℝ) / (8 * I * x) ≤ I * aux_sym_2105 * x ^ (-8 : ℝ) / (4 * P) :=
    div_le_div_of_nonneg_left hnum (by linarith) (by linarith)
  have aux_sym_10106 : I * aux_sym_2105 * x ^ (-8 : ℝ) / (8 * I * x) = aux_sym_2105 * x ^ (-27 : ℝ) * x ^ 18 / 8 := by
    rw [h_step_21241]
    field_simp
  have h7 : 320 * G * x ^ 3 ≤ x ^ 18 := by
    have h_step_16923 : x ≤ x ^ 15 := le_self_pow₀ hx (by norm_num)
    calc 320 * G * x ^ 3 ≤ x * x ^ 3 := mul_le_mul_of_nonneg_right hG (by positivity)
      _ ≤ x ^ 15 * x ^ 3 := mul_le_mul_of_nonneg_right h_step_16923 (by positivity)
      _ = x ^ 18 := by ring
  have h_step_1139 : 0 ≤ aux_sym_2105 * x ^ (-27 : ℝ) := mul_nonneg h_step_37854 hu0.le
  have h_step_256 := mul_le_mul_of_nonneg_left h7 h_step_1139
  have h_step_42554 : G * ((2 * x ^ 2) * (2 * x) * aux_sym_2105 * (10 * x ^ (-27 : ℝ))) ≤ aux_sym_2105 * x ^ (-27 : ℝ) * x ^ 18 / 8 := by
    nlinarith [h_step_256]
  linarith

end aux_sym_10207.GaloisNumberFieldNs66.GaloisNumberFieldNs2

namespace aux_sym_10207.GaloisNumberFieldNs66

open aux_sym_9833 aux_sym_9833.Field aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

set_option maxHeartbeats 800000 in
theorem aux_le_lem_107 :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ h_step_22687 : ℕ, c₀ ≤ h_step_22687 → ∀ (aux_sym_10075 aux_sym_1105 c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (AuxStruct101 : aux_sym_2318 L β₀ A a c B) (R : AuxNs3715 AuxStruct101 K₀ Q cH aux_sym_10075 h_step_22687 aux_sym_1105), x₀ ≤ AuxStruct101.x →
    ∀ p ∈ R.finsetDef_14,
      (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * ((R.r' : ℝ) * AuxStruct101.sc.n * AuxStruct101.a₀ *
          (2 * ((R.L' p).N₁ * (R.L' p).g.η) * Real.log AuxStruct101.x + (⌈AuxStruct101.x ^ (a + 3)⌉₊ : ℝ) * (R.L' p).auxDef_5233 +
            (R.L' p).aux_sym_7328 * (R.L' p).g.η)) ≤
        AuxStruct101.I * AuxStruct101.a₀ * AuxStruct101.x ^ (-8 : ℝ) / (4 * (Fintype.card R.AuxStruct203 : ℝ)) := by
  intro β₀ A a K₀ Q cH
  obtain ⟨x₁, hx₁⟩ := GaloisNumberFieldNs2.aux_le_lem_2501 (L := L) β₀ A a K₀ Q cH
  refine ⟨0, fun h_step_22687 _ aux_sym_10075 aux_sym_1105 c B => ?_⟩
  have hlo : (fun x : ℝ => 3 * |(a + 12) * (cH : ℝ) + 10 * (a + 8)| * Real.log x + 3 * Real.log 2)
      =o[Filter.atTop] id :=
    (Real.isLittleO_log_id_atTop.const_mul_left _).add (Asymptotics.isLittleO_const_id_atTop _)
  have aux_sym_398 : ∀ᶠ x : ℝ in Filter.atTop, Real.exp 2 ≤ x ∧ 320 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ≤ x ∧
      3 * |(a + 12) * (cH : ℝ) + 10 * (a + 8)| * Real.log x + 3 * Real.log 2 ≤ x := by
    filter_upwards [hlo.bound one_pos, Filter.eventually_ge_atTop (Real.exp 2),
      Filter.eventually_ge_atTop (320 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ))] with x hx hx2 h_step_50430
    refine ⟨hx2, h_step_50430, ?_⟩
    have hx0 : 0 ≤ x := (Real.exp_pos 2).le.trans hx2
    simp only [Real.norm_eq_abs, id, one_mul, abs_of_nonneg hx0] at hx
    exact (le_abs_self _).trans hx
  obtain ⟨x₂, hx₂⟩ := Filter.eventually_atTop.mp aux_sym_398
  refine ⟨max x₁ x₂, ?_⟩
  intro AuxStruct101 R hx p hp
  obtain ⟨hxe, h_step_50430, hxl⟩ := hx₂ _ (le_trans (le_max_right _ _) hx)
  have hb := hx₁ aux_sym_10075 h_step_22687 aux_sym_1105 c B AuxStruct101 R (le_trans (le_max_left _ _) hx) p
  have hx3 : 3 ≤ AuxStruct101.x := by linarith [Real.add_one_le_exp (2 : ℝ)]
  have hx1 : 1 ≤ AuxStruct101.x := by linarith
  have hxpos : 0 < AuxStruct101.x := by linarith
  have h_step_9103 : 2 ≤ Real.log AuxStruct101.x := by
    rw [← Real.log_exp 2]; exact Real.log_le_log (Real.exp_pos 2) hxe
  have h_step_21299 : Real.log AuxStruct101.x ≤ AuxStruct101.x := (Real.log_le_sub_one_of_pos hxpos).trans (by linarith)
  have ha := R.fld_404
  have h_step_39626 : (1 : ℝ) ≤ cH := by exact_mod_cast R.fld_471
  have hPQ : (p.1.1.P : ℕ) = Q := (Finset.mem_filter.1 hp).2
  have h_step_5214 : (R.L' p).m₁ = ⌈Real.log (p.1.1.P : ℕ) * AuxStruct101.x ^ (a + 30)⌉₊ := R.log_fld_3 p.1 p.2
  have h_step_6298 : ((R.L' p).N₁ : ℝ) * (R.L' p).m₁ * (R.L' p).g.η = Real.log ((p.1.1.P : ℕ) : ℝ) :=
    (R.L' p).aux_sym_5647
  have h_step_18057 : (2 : ℝ) ≤ (R.L' p).N₁ := by exact_mod_cast (R.L' p).fld_1473
  have h_step_652 : 0 < Real.log ((p.1.1.P : ℕ) : ℝ) :=
    Real.log_pos (by exact_mod_cast p.1.1.P.2.one_lt)
  have h_step_6479 : 0 < (R.L' p).g.η := (R.L' p).g.fld_2681
  have h_step_13441 : ((R.L' p).N₁ : ℝ) * (R.L' p).g.η * AuxStruct101.x ^ (a + 30) ≤ 1 := by
    have h_step_4179 : Real.log ((p.1.1.P : ℕ) : ℝ) * AuxStruct101.x ^ (a + 30) ≤ (R.L' p).m₁ := by
      rw [h_step_5214]; exact Nat.le_ceil _
    have h := mul_le_mul_of_nonneg_left h_step_4179
      (by positivity : (0 : ℝ) ≤ ((R.L' p).N₁ : ℝ) * (R.L' p).g.η)
    have e1 : ((R.L' p).N₁ : ℝ) * (R.L' p).g.η * (Real.log ((p.1.1.P : ℕ) : ℝ) * AuxStruct101.x ^ (a + 30)) =
        ((R.L' p).N₁ : ℝ) * (R.L' p).g.η * AuxStruct101.x ^ (a + 30) * Real.log ((p.1.1.P : ℕ) : ℝ) := by ring
    have e2 : ((R.L' p).N₁ : ℝ) * (R.L' p).g.η * (R.L' p).m₁ = 1 * Real.log ((p.1.1.P : ℕ) : ℝ) := by
      rw [← h_step_6298]; ring
    rw [e1, e2] at h
    exact le_of_mul_le_mul_right h h_step_652
  have aux_sym_6910 : ((R.L' p).N₁ : ℝ) * (R.L' p).g.η * Real.log AuxStruct101.x ≤ AuxStruct101.x ^ (-27 : ℝ) := by
    have h_step_15834 : (0 : ℝ) < AuxStruct101.x ^ (27 : ℕ) := by positivity
    have h_step_45654 : AuxStruct101.x ^ (28 : ℕ) ≤ AuxStruct101.x ^ (a + 30) := by
      have h1 : AuxStruct101.x ^ ((28 : ℕ) : ℝ) ≤ AuxStruct101.x ^ (a + 30) :=
        Real.rpow_le_rpow_of_exponent_le hx1 (by push_cast; linarith)
      rwa [Real.rpow_natCast] at h1
    have h_step_30893 : (0 : ℝ) ≤ ((R.L' p).N₁ : ℝ) * (R.L' p).g.η := by positivity
    have hk : ((R.L' p).N₁ : ℝ) * (R.L' p).g.η * Real.log AuxStruct101.x * AuxStruct101.x ^ (27 : ℕ) ≤ 1 := by
      have e : AuxStruct101.x * AuxStruct101.x ^ (27 : ℕ) = AuxStruct101.x ^ (28 : ℕ) := by ring
      calc ((R.L' p).N₁ : ℝ) * (R.L' p).g.η * Real.log AuxStruct101.x * AuxStruct101.x ^ (27 : ℕ)
          ≤ ((R.L' p).N₁ : ℝ) * (R.L' p).g.η * AuxStruct101.x * AuxStruct101.x ^ (27 : ℕ) := by gcongr
        _ = ((R.L' p).N₁ : ℝ) * (R.L' p).g.η * AuxStruct101.x ^ (28 : ℕ) := by rw [mul_assoc _ AuxStruct101.x, e]
        _ ≤ ((R.L' p).N₁ : ℝ) * (R.L' p).g.η * AuxStruct101.x ^ (a + 30) := mul_le_mul_of_nonneg_left h_step_45654 h_step_30893
        _ ≤ 1 := h_step_13441
    have h_step_725 : AuxStruct101.x ^ (-27 : ℝ) = (AuxStruct101.x ^ (27 : ℕ))⁻¹ := by
      rw [Real.rpow_neg hxpos.le, ← Real.rpow_natCast]; norm_num
    rw [h_step_725, ← one_div, le_div_iff₀ h_step_15834]
    exact hk
  have h_step_35628 : (0 : ℝ) ≤ (⌈AuxStruct101.x ^ (a + 3)⌉₊ : ℝ) := Nat.cast_nonneg _
  have hlen0 : 0 ≤ (R.L' p).auxDef_5233 := by
    have e : (R.L' p).auxDef_5233 = (((R.L' p).N₁ : ℝ) - 1) * (R.L' p).g.η := rfl
    rw [e]; exact mul_nonneg (by linarith) h_step_6479.le
  have h_step_37485 : 0 ≤ 2 * (((R.L' p).N₁ : ℝ) * (R.L' p).g.η) * Real.log AuxStruct101.x +
      (⌈AuxStruct101.x ^ (a + 3)⌉₊ : ℝ) * (R.L' p).auxDef_5233 + ((R.L' p).aux_sym_7328 : ℝ) * (R.L' p).g.η := by
    have h1 : 0 ≤ 2 * (((R.L' p).N₁ : ℝ) * (R.L' p).g.η) * Real.log AuxStruct101.x := by positivity
    have h2 : 0 ≤ (⌈AuxStruct101.x ^ (a + 3)⌉₊ : ℝ) * (R.L' p).auxDef_5233 := mul_nonneg h_step_35628 hlen0
    have h3 : 0 ≤ ((R.L' p).aux_sym_7328 : ℝ) * (R.L' p).g.η := by positivity
    linarith
  have h_step_42392 : 2 * (((R.L' p).N₁ : ℝ) * (R.L' p).g.η) * Real.log AuxStruct101.x +
      (⌈AuxStruct101.x ^ (a + 3)⌉₊ : ℝ) * (R.L' p).auxDef_5233 + ((R.L' p).aux_sym_7328 : ℝ) * (R.L' p).g.η ≤
      10 * AuxStruct101.x ^ (-27 : ℝ) := by
    have h_step_35541 : 0 ≤ (⌈AuxStruct101.x ^ (a + 3)⌉₊ : ℝ) * (2 * (R.L' p).g.η) := mul_nonneg h_step_35628 (by linarith)
    have e : 2 * (((R.L' p).N₁ : ℝ) * (R.L' p).g.η) * Real.log AuxStruct101.x =
        2 * (((R.L' p).N₁ : ℝ) * (R.L' p).g.η * Real.log AuxStruct101.x) := by ring
    have e2 : (⌈AuxStruct101.x ^ (a + 3)⌉₊ : ℝ) * ((R.L' p).auxDef_5233 + 2 * (R.L' p).g.η) =
        (⌈AuxStruct101.x ^ (a + 3)⌉₊ : ℝ) * (R.L' p).auxDef_5233 + (⌈AuxStruct101.x ^ (a + 3)⌉₊ : ℝ) * (2 * (R.L' p).g.η) := by ring
    rw [e2] at hb
    rw [e]
    linarith
  have aux_sym_9572 : (1 : ℝ) ≤ AuxStruct101.sc.T := by linarith [AuxStruct101.sc.aux_sym_5686]
  have h_step_23650 : 1 ≤ AuxStruct101.h := le_trans (one_le_pow₀ aux_sym_9572) AuxStruct101.aux_sym_4392.fld_2143
  have h_step_37854 : 0 ≤ AuxStruct101.a₀ := by unfold aux_sym_2318.a₀; positivity
  have hr : (R.r' : ℝ) ≤ 2 * AuxStruct101.x ^ 2 := by
    have h_step_36435 : 1 ≤ AuxStruct101.h * AuxStruct101.sc.T := one_le_mul_of_one_le_of_one_le h_step_23650 aux_sym_9572
    have h_step_11548 : 1 ≤ AuxStruct101.sc.lo := le_trans (one_le_pow₀ h_step_36435) AuxStruct101.aux_sym_4392.aux_sym_4805
    have aux_sym_2439 : (1 : ℝ) ≤ (R.q₀ : ℝ) := by exact_mod_cast R.prime_fld_3.one_lt.le
    have h_step_30660 : (5 : ℝ) ≤ Q := by exact_mod_cast R.fld_645
    have h_step_50266 : (Q : ℝ) ^ R.r' ≤ AuxStruct101.q := by
      have h1 : (1 : ℝ) ≤ (R.q₀ : ℝ) ^ AuxStruct101.sc.n * AuxStruct101.sc.lo ^ 3 :=
        one_le_mul_of_one_le_of_one_le (one_le_pow₀ aux_sym_2439) (one_le_pow₀ h_step_11548)
      have h2 : (Q : ℝ) ^ R.r' ≤ (Q : ℝ) ^ R.r' * ((R.q₀ : ℝ) ^ AuxStruct101.sc.n * AuxStruct101.sc.lo ^ 3) :=
        le_mul_of_one_le_right (by positivity) h1
      rw [← mul_assoc] at h2
      exact h2.trans R.fld_1505
    have h_step_6634 : 1 ≤ Real.log Q := by
      rw [← Real.log_exp 1]
      exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
    have h_step_18664 : (0 : ℝ) < Q := by linarith
    have h3 := Real.log_le_log (by positivity) h_step_50266
    rw [Real.log_pow] at h3
    have h4 : (R.r' : ℝ) ≤ R.r' * Real.log Q := le_mul_of_one_le_right (Nat.cast_nonneg _) h_step_6634
    linarith [AuxStruct101.aux_sym_1894]
  have hn : (AuxStruct101.sc.n : ℝ) ≤ 2 * AuxStruct101.x := by
    rw [AuxStruct101.aux_sym_4392.n_eq]
    have := Nat.ceil_lt_add_one hxpos.le
    linarith
  have hcard : Fintype.card R.AuxStruct203 = AuxStruct101.N + AuxStruct101.I * R.aux_decl_444 := by
    simp [AuxNs3715.AuxStruct203, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  have h_step_41110 : (AuxStruct101.N : ℝ) ≤ AuxStruct101.I * AuxStruct101.x := by
    have h := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin AuxStruct101.N)))
      (t := (Finset.univ : Finset (Fin AuxStruct101.I))) (f := AuxStruct101.aux_sym_7739) (fun _ _ => Finset.mem_univ _)
    have e : (AuxStruct101.N : ℝ) = ((Finset.univ : Finset (Fin AuxStruct101.N)).card : ℝ) := by simp
    rw [e, h]
    push_cast
    calc ∑ b : Fin AuxStruct101.I, ((Finset.univ.filter fun ν => AuxStruct101.aux_sym_7739 ν = b).card : ℝ)
        ≤ ∑ _b : Fin AuxStruct101.I, AuxStruct101.x := Finset.sum_le_sum fun b _ => AuxStruct101.finset_card_fld b
      _ = AuxStruct101.I * AuxStruct101.x := by simp
  have h_step_25165 : 0 < AuxStruct101.η := lt_of_lt_of_le (Real.rpow_pos_of_pos hxpos _) AuxStruct101.fld_2507
  have h_step_7816 : (1 : ℝ) ≤ R.M₀ := by exact_mod_cast R.fld_972
  have h_step_42876 : 0 < R.aux_sym_3124 := by unfold AuxNs3715.aux_sym_3124; exact div_pos h_step_25165 (by linarith)
  have h_step_15280 : R.aux_sym_3124 ≤ 1 / 10 := by
    unfold AuxNs3715.aux_sym_3124
    have := div_le_self h_step_25165.le h_step_7816
    linarith [AuxStruct101.fld_1681]
  have aux_sym_4735 : (1 : ℝ) ≤ (a + 12) * (cH : ℝ) + 10 * (a + 8) := by nlinarith
  have h_step_52776 := R.fld_986
  have h_step_50213 := R.fld_2985
  have hxE : 0 < AuxStruct101.x ^ ((a + 12) * (cH : ℝ) + 10 * (a + 8)) := Real.rpow_pos_of_pos hxpos _
  have h_step_22294 : 2 ≤ R.auxDef_5804 := by
    unfold AuxNs3715.auxDef_5804
    have h := Real.log_le_log hxE h_step_52776
    rw [Real.log_rpow hxpos] at h
    nlinarith
  have h_step_13370 : R.auxDef_5804 ≤ Real.log 2 + |(a + 12) * (cH : ℝ) + 10 * (a + 8)| * Real.log AuxStruct101.x := by
    unfold AuxNs3715.auxDef_5804
    have h_step_54865 : (0 : ℝ) < R.q₀ := by exact_mod_cast R.prime_fld_3.pos
    have h := Real.log_le_log h_step_54865 h_step_50213
    rw [Real.log_mul (by norm_num) hxE.ne', Real.log_rpow hxpos] at h
    have := mul_le_mul_of_nonneg_right (le_abs_self ((a + 12) * (cH : ℝ) + 10 * (a + 8))) (by linarith : (0 : ℝ) ≤ Real.log AuxStruct101.x)
    linarith
  have hpc : (R.aux_decl_444 : ℝ) ≤ 3 * R.auxDef_5804 := by
    unfold AuxNs3715.aux_decl_444
    exact aux_le_lem_7306 h_step_42876 h_step_15280 h_step_22294
  have h_step_55379 : 1 ≤ R.aux_decl_444 := by unfold AuxNs3715.aux_decl_444 auxDef_2439; omega
  have hI1 : (1 : ℝ) ≤ AuxStruct101.I := by exact_mod_cast R.I_pos
  have hP0 : (0 : ℝ) < (Fintype.card R.AuxStruct203 : ℝ) := by
    rw [hcard]
    have : 1 ≤ AuxStruct101.I * R.aux_decl_444 := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by have := R.I_pos; omega) (by omega))
    exact_mod_cast (by omega : 0 < AuxStruct101.N + AuxStruct101.I * R.aux_decl_444)
  have hP : (Fintype.card R.AuxStruct203 : ℝ) ≤ 2 * AuxStruct101.I * AuxStruct101.x := by
    rw [hcard]
    push_cast
    have h3 : 3 * R.auxDef_5804 ≤ AuxStruct101.x := by linarith
    have : (AuxStruct101.I : ℝ) * R.aux_decl_444 ≤ AuxStruct101.I * AuxStruct101.x := mul_le_mul_of_nonneg_left (hpc.trans h3) (Nat.cast_nonneg _)
    linarith
  exact GaloisNumberFieldNs2.aux_le_lem_8524 hx1 (Nat.cast_nonneg _) h_step_50430 h_step_37854 hI1 hP0 hP h_step_37485 h_step_42392 (Nat.cast_nonneg _) hr
    (Nat.cast_nonneg _) hn

end aux_sym_10207.GaloisNumberFieldNs66

end
