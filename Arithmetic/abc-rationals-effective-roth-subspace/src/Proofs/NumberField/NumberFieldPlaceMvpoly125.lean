import Proofs.NumberField.NumberFieldPlaceMvpolyLe72

noncomputable section

namespace aux_sym_4781.AuxNs6255

open NumberField Polynomial Module aux_sym_4249 aux_sym_5167 aux_sym_5167.D aux_sym_4249.AuxNs4096.aux_sym_9450
open aux_sym_4249.aux_sym_1256 (aux_sym_7932)

section
variable {F : Type} [Field F] [NumberField F]

def auxDef_13512 (a N d : ℕ) : ℕ := d + N * (a * (N - 1))

def auxDef_9252 (a N d : ℕ) : ℕ := (a * N + 2) * (auxDef_13512 a N d + d + 2)

def auxDef_14258 (cr : ℕ → ℕ → ℕ → ℕ) (a N d : ℕ) : ℕ :=
  cr a N d * (1 + N + auxDef_9252 a N d) + 1 + auxDef_13512 a N d + auxDef_9252 a N d

private theorem aux_le_lem_609 {a N d n c j : ℕ} (hn : n ≤ a * N) (hc : 1 + n + c ≤ a * N + 2)
    (hj : j ≤ auxDef_13512 a N d) {X : ℝ} (hX : 1 ≤ X) :
    (n : ℝ) + (1 + n + c) * (d * X) + n * j ≤ auxDef_9252 a N d * X := by
  have key : n + (1 + n + c) * d + n * auxDef_13512 a N d ≤ auxDef_9252 a N d := by
    have h1 := Nat.mul_le_mul_right d hc
    have h2 := Nat.mul_le_mul_right (auxDef_13512 a N d) hn
    unfold auxDef_9252
    nlinarith
  have aux_sym_4918 : (n : ℝ) + (1 + n + c) * d + n * auxDef_13512 a N d ≤ auxDef_9252 a N d := by
    exact_mod_cast key
  have hj' : (j : ℝ) ≤ auxDef_13512 a N d := by exact_mod_cast hj
  have aux_sym_1930 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have e1 : (n : ℝ) ≤ n * X := le_mul_of_one_le_right aux_sym_1930 hX
  have e2 : (n : ℝ) * j ≤ n * auxDef_13512 a N d * X :=
    (mul_le_mul_of_nonneg_left hj' aux_sym_1930).trans (le_mul_of_one_le_right (by positivity) hX)
  calc (n : ℝ) + (1 + n + c) * (d * X) + n * j
      ≤ (n + (1 + n + c) * d + n * auxDef_13512 a N d) * X := by nlinarith
    _ ≤ auxDef_9252 a N d * X := mul_le_mul_of_nonneg_right aux_sym_4918 (by linarith)

private theorem log_coeff_le_of_mvpoly_lem_8 {a N : ℕ}
    {aux_sym_5294 : (MvPolynomial (Fin 2) (𝓞 F))[X]} (hG : MvpolyPolyCoeffStruct2 a N aux_sym_5294) {L : ℝ} (hL : 0 ≤ L)
    (h_step_52494 : ∀ i e, Real.log (max 1 (house (((aux_sym_5294.coeff i).coeff e : 𝓞 F) : F))) ≤ L) (i e) :
    Real.log (max 1 (house ((((derivative aux_sym_5294).coeff i).coeff e : 𝓞 F) : F))) ≤ N + L := by
  rw [mvpoly_coeff_eq_lem_69, MvPolynomial.coeff_C_mul]
  by_cases hi : i + 1 ≤ N
  · refine log_le_of_exp_lem_30 (by positivity) ?_
    have e1 : ((((i : 𝓞 F) + 1) * (aux_sym_5294.coeff (i + 1)).coeff e : 𝓞 F) : F) =
        ((i + 1 : ℕ) : F) * (((aux_sym_5294.coeff (i + 1)).coeff e : 𝓞 F) : F) := by
      push_cast
      ring
    rw [e1, Real.exp_add]
    refine (house_mul_le _ _).trans (mul_le_mul ?_ (aux_sym_3276 (h_step_52494 (i + 1) e))
      (house_nonneg _) (Real.exp_pos _).le)
    rw [aux_eq_lem_12985]
    calc ((i + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast hi
      _ ≤ Real.exp N := by linarith [Real.add_one_le_exp (N : ℝ)]
  · rw [coeff_eq_zero_of_natDegree_lt (by rw [hG.natDegree_eq]; omega)]
    refine (log_eq_zero_lem_3 ?_).trans_le (by positivity)
    simp [aux_eq_zero_lem_58]

private theorem aux_lem_15150 (G : (AuxStruct153 F)[X]) (α β : F) (lam : AuxStruct153 F) :
    ∃ m : ℕ, 1 ≤ m ∧
      Real.log m ≤ finrank ℚ F * (coeffSumDef G + mvpolyCoeffSumDef lam + aux_sym_4157.ht α + aux_sym_4157.ht β) ∧
      (∀ i e, (m : F) * (G.coeff i).coeff e ∈ (algebraMap (𝓞 F) F).range) ∧
      (∀ e, (m : F) * lam.coeff e ∈ (algebraMap (𝓞 F) F).range) ∧
      (m : F) * α ∈ (algebraMap (𝓞 F) F).range ∧ (m : F) * β ∈ (algebraMap (𝓞 F) F).range := by
  classical
  obtain ⟨m₁, hm₁, hy₁, hl₁⟩ := finrank_log_le_of_finset_lem
    (G.support.sigma fun i => (G.coeff i).support) fun p => (G.coeff p.1).coeff p.2
  obtain ⟨m₂, hm₂, hy₂, hl₂⟩ := finrank_log_le_of_finset_lem lam.support lam.coeff
  obtain ⟨m₃, h_step_49666, h_step_41241, h_step_894⟩ := finrank_log_le_of_finset_lem Finset.univ ![α, β]
  set R := (algebraMap (𝓞 F) F).range
  have hR (k n : ℕ) (x : F) (h : ∃ y : 𝓞 F, (y : F) = n * x) : ((k * n : ℕ) : F) * x ∈ R := by
    rw [Nat.cast_mul, mul_assoc]
    exact R.mul_mem (natCast_mem R k) (RingHom.mem_range.2 h)
  refine ⟨m₂ * m₃ * m₁, Nat.mul_pos (Nat.mul_pos hm₂ h_step_49666) hm₁, ?_, fun i e => ?_, fun e => ?_,
    ?_, ?_⟩
  · have e₁ : ∑ p ∈ G.support.sigma (fun i => (G.coeff i).support),
        (finrank ℚ F : ℝ) * aux_sym_4157.ht ((G.coeff p.1).coeff p.2) = finrank ℚ F * coeffSumDef G := by
      rw [Finset.sum_sigma, coeffSumDef, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [mvpolyCoeffSumDef, Finset.mul_sum]
    have e₂ : ∑ e ∈ lam.support, (finrank ℚ F : ℝ) * aux_sym_4157.ht (lam.coeff e) =
        finrank ℚ F * mvpolyCoeffSumDef lam := by
      rw [mvpolyCoeffSumDef, Finset.mul_sum]
    have e₃ : ∑ i : Fin 2, (finrank ℚ F : ℝ) * aux_sym_4157.ht (![α, β] i) =
        finrank ℚ F * (aux_sym_4157.ht α + aux_sym_4157.ht β) := by
      simp [Fin.sum_univ_two, mul_add]
    rw [Nat.cast_mul, Nat.cast_mul, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity)]
    linarith only [e₁ ▸ hl₁, e₂ ▸ hl₂, e₃ ▸ h_step_894]
  · by_cases he : (G.coeff i).coeff e = 0
    · rw [he, mul_zero]
      exact R.zero_mem
    refine hR _ _ _ (hy₁ ⟨i, e⟩ (Finset.mem_sigma.2 ⟨Polynomial.mem_support_iff.2 fun h =>
      he (by rw [h]; rfl), MvPolynomial.mem_support_iff.2 he⟩))
  · by_cases he : e ∈ lam.support
    · rw [show m₂ * m₃ * m₁ = m₃ * m₁ * m₂ by ring]
      exact hR _ _ _ (hy₂ e he)
    · rw [MvPolynomial.notMem_support_iff.1 he, mul_zero]
      exact R.zero_mem
  · rw [show m₂ * m₃ * m₁ = m₂ * m₁ * m₃ by ring]
    simpa using hR (m₂ * m₁) m₃ (![α, β] 0) (h_step_41241 0 (Finset.mem_univ _))
  · rw [show m₂ * m₃ * m₁ = m₂ * m₁ * m₃ by ring]
    simpa using hR (m₂ * m₁) m₃ (![α, β] 1) (h_step_41241 1 (Finset.mem_univ _))

end

theorem aux_sym_7973 :
    ∀ (a N d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
    ∀ (G : (AuxStruct153 F)[X]) (α β : F) (lam : AuxStruct153 F), AuxStruct29 a N G α β lam →
    ∀ s t : F, G.eval₂ (MvPolynomial.eval ![1, t]) s = 0 →
      aux_sym_4157.ht t ≤ (auxDef_14258 auxDef_8448) a N d * numberFieldDef_65 G α β lam ∨
      ∃ (aux_sym_5294 : (MvPolynomial (Fin 2) (𝓞 F))[X]) (α₁ β₁ : 𝓞 F) (h_step_20242 : MvPolynomial (Fin 2) (𝓞 F))
        (s' t' : F),
        MvpolyPolyCoeffStruct2 a N aux_sym_5294 ∧
        AuxStruct29 a N (numberFieldMvpolyAlgHomDef_10 aux_sym_5294) (α₁ : F) (β₁ : F) (h_step_20242.map (algebraMap (𝓞 F) F)) ∧
        (∀ i m, Real.log (max 1 (house (((aux_sym_5294.coeff i).coeff m : 𝓞 F) : F))) ≤
          (auxDef_14258 auxDef_8448) a N d * numberFieldDef_65 G α β lam) ∧
        Real.log (max 1 (house ((α₁ : 𝓞 F) : F))) ≤ (auxDef_14258 auxDef_8448) a N d *
          numberFieldDef_65 G α β lam ∧
        Real.log (max 1 (house ((β₁ : 𝓞 F) : F))) ≤ (auxDef_14258 auxDef_8448) a N d *
          numberFieldDef_65 G α β lam ∧
        (∀ m, Real.log (max 1 (house ((h_step_20242.coeff m : 𝓞 F) : F))) ≤
          (auxDef_14258 auxDef_8448) a N d * numberFieldDef_65 G α β lam) ∧
        MvPolynomial.eval ![0, 1] (aux_sym_81 (numberFieldMvpolyAlgHomDef_10 aux_sym_5294) (derivative (numberFieldMvpolyAlgHomDef_10 aux_sym_5294))) ≠ 0 ∧
        MvPolynomial.eval ![1, t'] (aux_sym_81 (numberFieldMvpolyAlgHomDef_10 aux_sym_5294) (derivative (numberFieldMvpolyAlgHomDef_10 aux_sym_5294))) ≠ 0 ∧
        (numberFieldMvpolyAlgHomDef_10 aux_sym_5294).eval₂ (MvPolynomial.eval ![1, t']) s' = 0 ∧
        aux_sym_4157.ht t ≤ aux_sym_4157.ht t' + (auxDef_14258 auxDef_8448) a N d * numberFieldDef_65 G α β lam ∧
        aux_sym_4157.ht t' ≤ aux_sym_4157.ht t + (auxDef_14258 auxDef_8448) a N d * numberFieldDef_65 G α β lam ∧
        ∀ w : InfinitePlace F, w t' ≤ 2 := by
  intro a N d F _ _ hd G α β lam hD s t hst
  set X := numberFieldDef_65 G α β lam with h_step_47152
  set J := auxDef_13512 a N d with h_step_5234
  set K0 := auxDef_9252 a N d with h_step_53510
  set cm := (auxDef_14258 auxDef_8448 a N d : ℝ) with h_step_40873
  set cr := (auxDef_8448 a N d : ℝ) with h_step_18510
  have hN := hD.N2
  have ha := hD.a1
  have hsum : coeffSumDef G + mvpolyCoeffSumDef lam + aux_sym_4157.ht α + aux_sym_4157.ht β ≤ X := by
    simp only [h_step_47152, numberFieldDef_65]
    linarith [log_le_lem_384 F]
  have hX1 : 1 ≤ X := by
    simp only [h_step_47152, numberFieldDef_65]
    linarith [aux_le_lem_2261 G, le_of_mvpoly_lem_153 lam, aux_sym_6339 α, aux_sym_6339 β, log_le_lem_384 F]
  have h_step_54353 : 0 ≤ X := by linarith
  have hdR : (finrank ℚ F : ℝ) = d := by rw [hd]
  have aux_sym_6653 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have aux_sym_7610 : cm = cr * (1 + N + K0) + 1 + J + K0 := by
    simp only [h_step_40873, h_step_18510, auxDef_14258, h_step_5234, h_step_53510]
    push_cast
    ring
  have h_step_20444 : 0 ≤ cr := Nat.cast_nonneg _
  have h_step_32553 : (0 : ℝ) ≤ K0 := Nat.cast_nonneg _
  have h_step_35628 : (0 : ℝ) ≤ J := Nat.cast_nonneg _
  have aux_sym_6804 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have h_step_34783 : 0 ≤ cr * (1 + N + K0) := by positivity
  have h_step_9586 : (K0 : ℝ) * X ≤ cm * X := by
    refine mul_le_mul_of_nonneg_right ?_ h_step_54353
    linarith
  have h_step_12637 : (J : ℝ) * X ≤ cm * X := by
    refine mul_le_mul_of_nonneg_right ?_ h_step_54353
    linarith
  have h_step_11388 : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  have h_step_33162 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  by_cases aux_sym_9449 : t = 0
  · left
    rw [aux_sym_9449, aux_sym_2091]
    exact mul_nonneg (by positivity) h_step_54353
  have h_step_33472 := aux_lem_19187 hD.form
  obtain ⟨j, h_step_3397, h_step_12684, h_step_10780⟩ := aux_lem_3381 t⁻¹
    (MvPolynomial.aeval (![Polynomial.X, 1] : Fin 2 → F[X]) (aux_sym_81 G (derivative G)))
    (mvpoly_poly_ne_zero_lem_15 h_step_33472 (aux_ne_zero_lem_304 hD))
  have h_step_7750 : j ≤ J := h_step_3397.trans (by
    rw [hd, h_step_5234, auxDef_13512]
    exact Nat.add_le_add_left (mvpoly_poly_le_lem_37 h_step_33472) _)
  have h_step_46658 : MvPolynomial.eval ![-(j : F), 1] (aux_sym_81 G (derivative G)) ≠ 0 := by
    rwa [mvpoly_poly_eq_lem_46] at h_step_12684
  have h_step_35353 : (j : ℝ) ≤ J := by exact_mod_cast h_step_7750
  have h_step_14126 : (j : ℝ) * Real.log 2 ≤ J * X :=
    mul_le_mul h_step_35353 (h_step_11388.trans hX1) h_step_33162 h_step_35628
  obtain ⟨φ⟩ : Nonempty (F →+* ℂ) :=
    Fintype.card_pos_iff.1 (by rw [Embeddings.card]; exact Module.finrank_pos)
  have hu0 : t⁻¹ + (j : F) ≠ 0 := by
    intro h0
    have h := h_step_10780 (InfinitePlace.mk φ)
    rw [h0, map_zero] at h
    norm_num at h
  have h_step_15035 : 1 + (j : F) * t ≠ 0 := by
    have e : 1 + (j : F) * t = t * (t⁻¹ + j) := by rw [mul_add, mul_inv_cancel₀ aux_sym_9449]; ring
    rw [e]
    exact mul_ne_zero aux_sym_9449 hu0
  have h_step_15506 : t / (1 + (j : F) * t) = (t⁻¹ + (j : F))⁻¹ := by
    field_simp
  have hw' : ∀ w : InfinitePlace F, w (t / (1 + (j : F) * t)) ≤ 2 := by
    intro w
    rw [h_step_15506, map_inv₀]
    calc (w (t⁻¹ + (j : F)))⁻¹ ≤ (1 / 2)⁻¹ := inv_anti₀ (by norm_num) (h_step_10780 w)
      _ = 2 := by norm_num
  have h_step_5866 := (AuxNs3872.log_le_of_number_field_lem_4 F (t⁻¹ + (j : F))).2.2.1
  have h_step_27595 := (AuxNs3872.log_le_of_number_field_lem_4 F t).2.2.1
  have h_step_24804 : aux_sym_4157.ht (t / (1 + (j : F) * t)) ≤ aux_sym_4157.ht t + j * Real.log 2 := by
    rw [h_step_15506, h_step_5866, ← h_step_27595]
    exact log_le_lem_37 t⁻¹ j
  have h_step_38684 : aux_sym_4157.ht t ≤ aux_sym_4157.ht (t / (1 + (j : F) * t)) + j * Real.log 2 := by
    rw [h_step_15506, h_step_5866, ← h_step_27595]
    simpa using log_le_lem_425 (t⁻¹ + (j : F)) j
  obtain ⟨m, hm1, h_step_27957, h_step_18528, h_step_7472, h_step_21016, h_step_45853⟩ := aux_lem_15150 G α β lam
  set R := (algebraMap (𝓞 F) F).range
  have h_step_17192 (n : ℕ) : (n : F) ∈ R := natCast_mem R n
  replace h_step_27957 : Real.log m ≤ d * X :=
    hdR ▸ h_step_27957.trans (mul_le_mul_of_nonneg_left hsum (by positivity))
  have h_step_41736 (x : F) (hx : aux_sym_4157.ht x ≤ X) : Real.log (max 1 (house x)) ≤ d * X := by
    obtain ⟨-, -, -, -, h⟩ := finrank_log_le_lem_15 x
    rw [hdR] at h
    exact h.trans (mul_le_mul_of_nonneg_left hx aux_sym_6653)
  have h_step_32086 (i e) : Real.log (max 1 (house ((G.coeff i).coeff e))) ≤ d * X := by
    refine h_step_41736 _ ?_
    by_cases he : (G.coeff i).coeff e = 0
    · rw [he, aux_sym_2091]
      exact h_step_54353
    have hi : i ∈ G.support := Polynomial.mem_support_iff.2 fun h => he (by rw [h]; rfl)
    calc aux_sym_4157.ht ((G.coeff i).coeff e) ≤ mvpolyCoeffSumDef (G.coeff i) :=
          Finset.single_le_sum (f := fun e => aux_sym_4157.ht ((G.coeff i).coeff e))
            (fun _ _ => aux_sym_6339 _) (MvPolynomial.mem_support_iff.2 he)
      _ ≤ coeffSumDef G := Finset.single_le_sum (f := fun i => mvpolyCoeffSumDef (G.coeff i)) (fun _ _ => le_of_mvpoly_lem_153 _) hi
      _ ≤ X := by linarith [le_of_mvpoly_lem_153 lam, aux_sym_6339 α, aux_sym_6339 β]
  have h_step_45268 (e) : Real.log (max 1 (house (lam.coeff e))) ≤ d * X := by
    refine h_step_41736 _ ?_
    by_cases he : e ∈ lam.support
    · calc aux_sym_4157.ht (lam.coeff e) ≤ mvpolyCoeffSumDef lam :=
            Finset.single_le_sum (f := fun e => aux_sym_4157.ht (lam.coeff e)) (fun _ _ => aux_sym_6339 _) he
        _ ≤ X := by linarith [aux_le_lem_2261 G, aux_sym_6339 α, aux_sym_6339 β]
    · rw [MvPolynomial.notMem_support_iff.1 he, aux_sym_2091]
      exact h_step_54353
  have h_step_49721 : Real.log (max 1 (house α)) ≤ d * X :=
    h_step_41736 α (by linarith [aux_le_lem_2261 G, le_of_mvpoly_lem_153 lam, aux_sym_6339 β])
  have h_step_54648 : Real.log (max 1 (house β)) ≤ d * X :=
    h_step_41736 β (by linarith [aux_le_lem_2261 G, le_of_mvpoly_lem_153 lam, aux_sym_6339 α])
  have aux_sym_1617 : (m : F) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have h_step_31080 : (m : ℝ) ≤ Real.exp (d * X) := (Real.log_le_iff_le_exp (by positivity)).1 h_step_27957
  have h_step_54421 : MvpolyPolyCoeffStruct2 a N G := ⟨hD.form.monic, hD.form.deg, hD.form.hom⟩
  have aux_sym_4939 : G.coeff N = 1 := by
    simpa [hD.form.deg] using hD.form.monic.coeff_natDegree
  have h_step_39906 (i) : (G.map (mvpolyAlgHomAevalDef_29 (m : F) (j : F) : AuxStruct153 F →+* AuxStruct153 F)).coeff i ∈
      (MvPolynomial.map (algebraMap (𝓞 F) F)).range := by
    rw [coeff_map, RingHom.coe_coe]
    rcases lt_trichotomy i N with hi | rfl | hi
    · have h := mvpoly_alg_hom_mem_of_coeff_lem (G.coeff i) m j 0 fun e he => by
        have hk : 1 ≤ e 0 + e 1 :=
          (le_of_mvpoly_coeff_lem_10 h_step_54421 he).2 ▸ Nat.mul_pos (by omega) (by omega)
        obtain ⟨y, hy⟩ := RingHom.mem_range.1
          (R.mul_mem (R.pow_mem (h_step_17192 m) (e 0 + e 1 - 1)) (h_step_18528 i e))
        refine ⟨y, ?_⟩
        rw [show ((y : 𝓞 F) : F) = algebraMap (𝓞 F) F y from rfl, hy,
          show e 0 + e 1 + 0 = (e 0 + e 1 - 1) + 1 by omega, pow_succ]
        ring
      rwa [pow_zero, map_one, one_mul] at h
    · rw [aux_sym_4939, map_one]
      exact Subring.one_mem _
    · rw [coeff_eq_zero_of_natDegree_lt (by rwa [hD.form.deg]), map_zero]
      exact Subring.zero_mem _
  obtain ⟨aux_sym_5294, h_step_28050⟩ :=
    (mem_lifts _).1 ((lifts_iff_coeff_lifts _).2 fun i => RingHom.mem_range.1 (h_step_39906 i))
  have h_step_21813 : numberFieldMvpolyAlgHomDef_10 aux_sym_5294 = G.map (mvpolyAlgHomAevalDef_29 (m : F) (j : F) : AuxStruct153 F →+* AuxStruct153 F) := h_step_28050
  obtain ⟨h_step_20242, h_step_3862⟩ := RingHom.mem_range.1 (mvpoly_alg_hom_mem_of_coeff_lem lam m j 2 fun e _ => by
    obtain ⟨y, hy⟩ := RingHom.mem_range.1
      (R.mul_mem (R.pow_mem (h_step_17192 m) (e 0 + e 1 + 1)) (h_step_7472 e))
    refine ⟨y, ?_⟩
    rw [show ((y : 𝓞 F) : F) = algebraMap (𝓞 F) F y from rfl, hy, pow_succ _ (e 0 + e 1 + 1)]
    ring)
  obtain ⟨α₁, hα₁⟩ := RingHom.mem_range.1 (show (m : F) * (α + j * β) ∈ R by
    rw [show (m : F) * (α + j * β) = (m : F) * α + (j : F) * ((m : F) * β) by ring]
    exact R.add_mem h_step_21016 (R.mul_mem (h_step_17192 j) h_step_45853))
  obtain ⟨β₁, hβ₁⟩ := RingHom.mem_range.1 h_step_45853
  have hα₁' : ((α₁ : 𝓞 F) : F) = (m : F) * (α + j * β) := hα₁
  have h_step_44677 : ((β₁ : 𝓞 F) : F) = (m : F) * β := hβ₁
  have h_step_10988 : AuxStruct29 a N (numberFieldMvpolyAlgHomDef_10 aux_sym_5294) (α₁ : F) (β₁ : F) (h_step_20242.map (algebraMap (𝓞 F) F)) := by
    rw [h_step_21813, h_step_3862, hα₁', h_step_44677]
    exact mvpoly_ring_hom_lem_15 hD aux_sym_1617 (j : F)
  have h_step_41516 : MvpolyPolyCoeffStruct2 a N aux_sym_5294 := of_mvpoly_ring_hom_lem RingOfIntegers.coe_injective
    ⟨h_step_10988.form.monic, h_step_10988.form.deg, h_step_10988.form.hom⟩
  have h_step_49070 : aux_sym_81 (numberFieldMvpolyAlgHomDef_10 aux_sym_5294) (derivative (numberFieldMvpolyAlgHomDef_10 aux_sym_5294)) =
      mvpolyAlgHomAevalDef_29 (m : F) (j : F) (aux_sym_81 G (derivative G)) := by
    rw [h_step_21813]
    exact ring_hom_of_poly_lem hD.form.monic _ _
  have aux_sym_3145 :
      MvPolynomial.eval ![0, 1] (aux_sym_81 (numberFieldMvpolyAlgHomDef_10 aux_sym_5294) (derivative (numberFieldMvpolyAlgHomDef_10 aux_sym_5294))) ≠ 0 := by
    rw [h_step_49070, mvpoly_eval_lem_10, show (m : F) * (0 - (j : F) * 1) = (m : F) * -(j : F) by ring,
      eval_of_mvpoly_lem_5 h_step_33472]
    exact mul_ne_zero (pow_ne_zero _ aux_sym_1617) h_step_46658
  set t' := t / (1 + (j : F) * t) with ht'
  have h_step_6279 : MvPolynomial.eval ![1, t'] (aux_sym_81 (numberFieldMvpolyAlgHomDef_10 aux_sym_5294) (derivative (numberFieldMvpolyAlgHomDef_10 aux_sym_5294))) =
      ((m : F) / (1 + (j : F) * t)) ^ (N * (a * (N - 1))) *
        MvPolynomial.eval ![1, t] (aux_sym_81 G (derivative G)) := by
    rw [h_step_49070, mvpoly_eval_lem_10, ← eval_of_mvpoly_lem_5 h_step_33472]
    congr 2
    ext i
    fin_cases i <;> simp [ht'] <;> field_simp; ring
  have aux_sym_2202 : (numberFieldMvpolyAlgHomDef_10 aux_sym_5294).eval₂ (MvPolynomial.eval ![1, t'])
      (((m : F) / (1 + (j : F) * t)) ^ a * s) = 0 := by
    rw [h_step_21813, mvpoly_ring_hom_lem_4 hD.form (m : F) (j : F) s t h_step_15035, hst, mul_zero]
  have h_step_4260 (i e) : Real.log (max 1 (house (((aux_sym_5294.coeff i).coeff e : 𝓞 F) : F))) ≤ K0 * X := by
    have hc : (((aux_sym_5294.coeff i).coeff e : 𝓞 F) : F) =
        ((G.map (mvpolyAlgHomAevalDef_29 (m : F) (j : F) : AuxStruct153 F →+* AuxStruct153 F)).coeff i).coeff e := by
      rw [← h_step_21813, Polynomial.coeff_map, MvPolynomial.coeff_map]
    rw [hc, coeff_map, RingHom.coe_coe]
    rcases lt_or_ge i N with hi | hi
    · have h := mvpoly_log_le_lem_2 (hD.form.hom i hi.le) m j 0 hm1 (by positivity)
        (h_step_32086 i) h_step_27957 e
      rw [pow_zero, map_one, one_mul] at h
      have hn : a * (N - i) ≤ a * N := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      exact h.trans (aux_le_lem_609 hn (by omega) h_step_7750 hX1)
    · refine (log_eq_zero_lem_3 ?_).trans_le (by positivity)
      rcases hi.lt_or_eq with hi | rfl
      · rw [coeff_eq_zero_of_natDegree_lt (by rwa [hD.form.deg]), map_zero]
        exact aux_eq_zero_lem_58.trans_le zero_le_one
      · rw [aux_sym_4939, map_one, MvPolynomial.coeff_one]
        split_ifs
        · exact aux_eq_lem_3208.le
        · exact aux_eq_zero_lem_58.trans_le zero_le_one
  have h_step_29010 (e) : Real.log (max 1 (house ((h_step_20242.coeff e : 𝓞 F) : F))) ≤ K0 * X := by
    have hce : ((h_step_20242.coeff e : 𝓞 F) : F) =
        (MvPolynomial.C ((m : F) ^ 2) * mvpolyAlgHomAevalDef_29 (m : F) (j : F) lam).coeff e := by
      rw [← h_step_3862, MvPolynomial.coeff_map]
    rw [hce]
    have haN : a ≤ a * N := Nat.le_mul_of_pos_right a (by omega)
    exact (mvpoly_log_le_lem_2 hD.aux_sym_6910 m j 2 hm1 (by positivity) h_step_45268 h_step_27957
      e).trans (aux_le_lem_609 (by omega) (by omega) h_step_7750 hX1)
  have h_step_8534 (x : F) (hx : Real.log (max 1 (house x)) ≤ d * X) :
      house ((m : F) * x) ≤ Real.exp (2 * (d * X)) :=
    calc house ((m : F) * x) ≤ house (m : F) * house x := house_mul_le _ _
      _ ≤ Real.exp (d * X) * Real.exp (d * X) := by
          rw [aux_eq_lem_12985]
          exact mul_le_mul h_step_31080 (aux_sym_3276 hx) (house_nonneg _) (Real.exp_pos _).le
      _ = Real.exp (2 * (d * X)) := by rw [← Real.exp_add, two_mul]
  have h_step_25411 := aux_le_lem_609 (a := a) (N := N) (d := d) (n := 1) (c := 0) (j := j)
    (Nat.mul_pos (by omega) (by omega)) (by omega) h_step_7750 hX1
  push_cast at h_step_25411
  have h_step_12611 : Real.log (max 1 (house ((α₁ : 𝓞 F) : F))) ≤ K0 * X := by
    have h : house ((α₁ : 𝓞 F) : F) ≤ Real.exp (j + 2 * (d * X)) := by
      rw [hα₁', show (m : F) * (α + j * β) = (m : F) * α + (j : F) * ((m : F) * β) by ring,
        Real.exp_add]
      calc house ((m : F) * α + (j : F) * ((m : F) * β))
          ≤ house ((m : F) * α) + house (j : F) * house ((m : F) * β) :=
            (house_add_le _ _).trans (add_le_add le_rfl (house_mul_le _ _))
        _ ≤ (1 + j) * Real.exp (2 * (d * X)) := by
            rw [aux_eq_lem_12985, add_mul, one_mul]
            gcongr
            exacts [h_step_8534 α h_step_49721, h_step_8534 β h_step_54648]
        _ ≤ Real.exp j * Real.exp (2 * (d * X)) := by
            gcongr
            linarith [Real.add_one_le_exp (j : ℝ)]
    refine (log_le_of_exp_lem_30 (by positivity) h).trans ?_
    linarith only [h_step_25411]
  have h_step_27026 : Real.log (max 1 (house ((β₁ : 𝓞 F) : F))) ≤ K0 * X := by
    rw [h_step_44677]
    refine (log_le_of_exp_lem_30 (by positivity) (h_step_8534 β h_step_54648)).trans ?_
    linarith only [h_step_25411, (Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  by_cases hz : MvPolynomial.eval ![1, t] (aux_sym_81 G (derivative G)) = 0
  · left
    have hz' :
        MvPolynomial.eval ![1, t'] (aux_sym_81 (numberFieldMvpolyAlgHomDef_10 aux_sym_5294) (derivative (numberFieldMvpolyAlgHomDef_10 aux_sym_5294))) = 0 := by
      rw [h_step_6279, hz, mul_zero]
    have h_step_50052 : (0 : ℝ) ≤ K0 * X := by positivity
    have aux_sym_5102 := log_le_of_place_mvpoly_lem hd h_step_41516 (L := N + K0 * X) (by positivity)
      (fun i e => (h_step_4260 i e).trans (by linarith only [aux_sym_6804])) (log_coeff_le_of_mvpoly_lem_8 h_step_41516
        h_step_50052 h_step_4260) aux_sym_3145 hz' hw'
    have h_step_25624 : cr ≤ cr * X := le_mul_of_one_le_right h_step_20444 hX1
    have e1 : cr * (1 + (N + K0 * X)) = cr + cr * N + cr * K0 * X := by ring
    have e2 : cm * X = cr * X + cr * N * X + cr * K0 * X + X + J * X + K0 * X := by
      rw [aux_sym_7610]
      ring
    have h_step_55782 : cr * N ≤ cr * N * X := le_mul_of_one_le_right (by positivity) hX1
    linarith only [h_step_38684, aux_sym_5102, h_step_14126, h_step_25624, h_step_11388, hX1, e1, e2, h_step_50052, h_step_55782]
  · right
    refine ⟨aux_sym_5294, α₁, β₁, h_step_20242, ((m : F) / (1 + (j : F) * t)) ^ a * s, t', h_step_41516, h_step_10988,
      fun i e => (h_step_4260 i e).trans h_step_9586, h_step_12611.trans h_step_9586, h_step_27026.trans h_step_9586,
      fun e => (h_step_29010 e).trans h_step_9586, aux_sym_3145, ?_, aux_sym_2202, by linarith only [h_step_38684, h_step_14126, h_step_12637],
      by linarith only [h_step_24804, h_step_14126, h_step_12637], hw'⟩
    rw [h_step_6279]
    exact mul_ne_zero (pow_ne_zero _ (div_ne_zero aux_sym_1617 h_step_15035)) hz

end aux_sym_4781.AuxNs6255
