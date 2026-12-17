import Proofs.NumberField.NumberFieldMvpolyPolyLe46
import Proofs.NumberField.NumberFieldPlaceMvpolyLe21

noncomputable section
namespace aux_sym_5167.aux_sym_10058
open NumberField Polynomial aux_sym_5167.D aux_sym_5167.D.AuxNs312 aux_sym_5167.D.AuxNs6858

variable {F : Type} [Field F] [NumberField F]

theorem aux_sym_7973 {a N : ℕ} {G : (AuxStruct153 F)[X]} {α β : F} {lam : AuxStruct153 F} (hD : AuxStruct29 a N G α β lam)
    {m : 𝓞 F} (hm0 : m ≠ 0) {B ℓ : ℝ} (hB : 0 ≤ B) (hℓ : 0 ≤ ℓ) (h_step_9677 : aux_sym_5167.aux_sym_349.aux_sym_2211 m ≤ B)
    (h_step_17485 : ∀ i e, ∃ y : 𝓞 F, (y : F) = m * (G.coeff i).coeff e ∧ aux_sym_5167.aux_sym_349.aux_sym_2211 y ≤ B)
    (h_step_37682 : ∀ e, ∃ y : 𝓞 F, (y : F) = m * lam.coeff e ∧ aux_sym_5167.aux_sym_349.aux_sym_2211 y ≤ B)
    (h_step_12594 : ∃ y : 𝓞 F, (y : F) = m * α ∧ aux_sym_5167.aux_sym_349.aux_sym_2211 y ≤ B)
    (h_step_10423 : ∃ y : 𝓞 F, (y : F) = m * β ∧ aux_sym_5167.aux_sym_349.aux_sym_2211 y ≤ B)
    (j : ℕ) (hj : Real.log (1 + j) ≤ ℓ) :
    ∃ (aux_sym_5294 : (MvPolynomial (Fin 2) (𝓞 F))[X]) (α₁ β₁ : 𝓞 F) (h_step_20242 : MvPolynomial (Fin 2) (𝓞 F)),
      numberFieldMvpolyAlgHomDef_10 aux_sym_5294 = G.map (mvpolyAlgHomAevalDef_29 (m : F) (j : F) : AuxStruct153 F →+* AuxStruct153 F) ∧
      AuxNs6769 a N aux_sym_5294 ∧ AuxStruct29 a N (numberFieldMvpolyAlgHomDef_10 aux_sym_5294) (α₁ : F) (β₁ : F) (h_step_20242.map (algebraMap (𝓞 F) F)) ∧
      (∀ i e, aux_sym_5167.aux_sym_349.aux_sym_2211 ((aux_sym_5294.coeff i).coeff e) ≤ (a + 1) * (N + 1) * (1 + B + ℓ)) ∧
      (∀ i e, aux_sym_5167.aux_sym_349.aux_sym_2211 (((derivative aux_sym_5294).coeff i).coeff e) ≤ (a + 1) * (N + 1) * (1 + B + ℓ) + N) ∧
      aux_sym_5167.aux_sym_349.aux_sym_2211 α₁ ≤ (a + 1) * (N + 1) * (1 + B + ℓ) ∧ aux_sym_5167.aux_sym_349.aux_sym_2211 β₁ ≤ (a + 1) * (N + 1) * (1 + B + ℓ) ∧
      ∀ e, aux_sym_5167.aux_sym_349.aux_sym_2211 (h_step_20242.coeff e) ≤ (a + 1) * (N + 1) * (1 + B + ℓ) := by
  classical
  set R := (algebraMap (𝓞 F) F).range with h_step_40938
  set M : ℝ := (a + 1) * (N + 1) * (1 + B + ℓ) with h_step_20107
  have ha := hD.a1
  have hN := hD.N2
  have aux_sym_1617 : (m : F) ≠ 0 := by exact_mod_cast hm0
  have h_step_52555 : Real.log (max 1 (house (m : F))) ≤ B := h_step_9677
  have h_step_46039 : ∀ i e, Real.log (max 1 (house ((m : F) * (G.coeff i).coeff e))) ≤ B := fun i e => by
    obtain ⟨y, hy, hl⟩ := h_step_17485 i e
    rw [← hy]
    exact hl
  have h_step_44433 : ∀ e, Real.log (max 1 (house ((m : F) * lam.coeff e))) ≤ B := fun e => by
    obtain ⟨y, hy, hl⟩ := h_step_37682 e
    rw [← hy]
    exact hl
  have h_step_18528 : ∀ i e, (m : F) * (G.coeff i).coeff e ∈ R := fun i e => by
    obtain ⟨y, hy, -⟩ := h_step_17485 i e
    exact ⟨y, hy⟩
  have h_step_7472 : ∀ e, (m : F) * lam.coeff e ∈ R := fun e => by
    obtain ⟨y, hy, -⟩ := h_step_37682 e
    exact ⟨y, hy⟩
  obtain ⟨h_step_38715, h_step_49426, h_step_16656⟩ := h_step_12594
  obtain ⟨h_step_43599, h_step_52303, h_step_13748⟩ := h_step_10423
  have hR1 : (1 : ℝ) ≤ (a + 1) * (N + 1) := by nlinarith [(Nat.cast_nonneg a : (0 : ℝ) ≤ a),
    (Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
  have h_step_18645 : 1 + B + ℓ ≤ M := by rw [h_step_20107]; nlinarith
  have aux_sym_7333 : 0 ≤ M := by linarith
  have hcz : ∀ e, (0 : AuxStruct153 F).coeff e = 0 := fun e => by simp
  have h_step_27362 : ∀ e, (0 : MvPolynomial (Fin 2) (𝓞 F)).coeff e = 0 := fun e => by simp
  have h_step_27925 : G.coeff N = 1 := by
    have := hD.form.monic.coeff_natDegree
    rwa [hD.form.deg] at this
  have h_step_39906 : ∀ i, (G.map (mvpolyAlgHomAevalDef_29 (m : F) (j : F) : AuxStruct153 F →+* AuxStruct153 F)).coeff i ∈
      (MvPolynomial.map (algebraMap (𝓞 F) F)).range := by
    intro i
    rw [coeff_map, RingHom.coe_coe]
    rcases lt_trichotomy i N with hi | hi | hi
    · have h := mvpoly_alg_hom_mem_of_coeff_lem_2 (G.coeff i) m j 0 (fun e _ => h_step_18528 i e) (fun e he => by
        have hw := hD.form.hom i hi.le (MvPolynomial.mem_support_iff.1 he)
        rw [finsupp_eq_lem_137] at hw
        have hk : 1 ≤ e 0 + e 1 := by
          rw [hw]
          exact Nat.mul_pos (by omega) (by omega)
        omega)
      rwa [pow_zero, map_one, one_mul] at h
    · rw [hi, h_step_27925, map_one]
      exact Subring.one_mem _
    · rw [coeff_eq_zero_of_natDegree_lt (by rw [hD.form.deg]; exact hi), map_zero]
      exact Subring.zero_mem _
  obtain ⟨aux_sym_5294, h_step_28050⟩ := (mem_lifts _).1 ((lifts_iff_coeff_lifts _).2 fun i => RingHom.mem_range.1 (h_step_39906 i))
  have h_step_21813 : numberFieldMvpolyAlgHomDef_10 aux_sym_5294 = G.map (mvpolyAlgHomAevalDef_29 (m : F) (j : F) : AuxStruct153 F →+* AuxStruct153 F) := h_step_28050
  obtain ⟨h_step_20242, h_step_3862⟩ := RingHom.mem_range.1
    (mvpoly_alg_hom_mem_of_coeff_lem_2 lam m j 2 (fun e _ => h_step_7472 e) (fun e _ => by omega))
  obtain ⟨α₁, hα₁⟩ := RingHom.mem_range.1 (show (m : F) * (α + j * β) ∈ R by
    rw [show (m : F) * (α + j * β) = (m : F) * α + (j : F) * ((m : F) * β) by ring]
    exact R.add_mem ⟨h_step_38715, h_step_49426⟩ (R.mul_mem (natCast_mem R j) ⟨h_step_43599, h_step_52303⟩))
  have hα₁' : ((α₁ : 𝓞 F) : F) = (m : F) * (α + j * β) := hα₁
  have h_step_10988 : AuxStruct29 a N (numberFieldMvpolyAlgHomDef_10 aux_sym_5294) (α₁ : F) (h_step_43599 : F) (h_step_20242.map (algebraMap (𝓞 F) F)) := by
    rw [h_step_21813, h_step_3862, hα₁', h_step_52303]
    exact mvpoly_ring_hom_lem_15 hD aux_sym_1617 (j : F)
  have h_step_41516 : AuxNs6769 a N aux_sym_5294 := of_mvpoly_ring_hom_lem RingOfIntegers.coe_injective (AuxNs781.aux_lem_26817 h_step_10988.form)
  have h_step_20946 : ∀ i e, (((aux_sym_5294.coeff i).coeff e : 𝓞 F) : F) =
      ((G.map (mvpolyAlgHomAevalDef_29 (m : F) (j : F) : AuxStruct153 F →+* AuxStruct153 F)).coeff i).coeff e := by
    intro i e
    rw [← h_step_21813, Polynomial.coeff_map, MvPolynomial.coeff_map]
  have h_step_4260 : ∀ i e, aux_sym_5167.aux_sym_349.aux_sym_2211 ((aux_sym_5294.coeff i).coeff e) ≤ M := by
    intro i e
    unfold aux_sym_5167.aux_sym_349.aux_sym_2211
    rw [h_step_20946, coeff_map, RingHom.coe_coe]
    rcases lt_or_ge i N with hi | hi
    · have hn1 : 1 ≤ a * (N - i) + 0 := by
        have h1 : 1 ≤ N - i := by omega
        have h2 := Nat.mul_le_mul ha h1
        omega
      have h := mvpoly_log_le_lem (hD.form.hom i hi.le) (m : F) j 0 hn1 hB hℓ h_step_52555
        (h_step_46039 i) hj e
      rw [pow_zero, map_one, one_mul] at h
      refine h.trans ?_
      have hn : ((a * (N - i) : ℕ) : ℝ) ≤ (a + 1) * (N + 1) := by
        have : a * (N - i) ≤ (a + 1) * (N + 1) :=
          Nat.mul_le_mul (Nat.le_succ a) ((Nat.sub_le N i).trans (Nat.le_succ N))
        exact_mod_cast this
      have aux_sym_1930 : (0 : ℝ) ≤ ((a * (N - i) : ℕ) : ℝ) := Nat.cast_nonneg _
      push_cast at hn aux_sym_1930 ⊢
      rw [h_step_20107]
      nlinarith
    · have hle : house (((mvpolyAlgHomAevalDef_29 (m : F) (j : F)) (G.coeff i)).coeff e) ≤ 1 := by
        rcases hi.lt_or_eq with hi | hi
        · rw [coeff_eq_zero_of_natDegree_lt (by rw [hD.form.deg]; exact hi), map_zero, hcz,
            aux_eq_zero_lem_58]
          exact zero_le_one
        · rw [← hi, h_step_27925, map_one, MvPolynomial.coeff_one]
          split_ifs
          · rw [aux_eq_lem_3208]
          · rw [aux_eq_zero_lem_58]
            exact zero_le_one
      rw [log_eq_zero_lem_3 hle]
      exact aux_sym_7333
  have h_step_29010 : ∀ e, aux_sym_5167.aux_sym_349.aux_sym_2211 (h_step_20242.coeff e) ≤ M := by
    intro e
    unfold aux_sym_5167.aux_sym_349.aux_sym_2211
    have hce : ((h_step_20242.coeff e : 𝓞 F) : F) =
        (MvPolynomial.C ((m : F) ^ 2) * mvpolyAlgHomAevalDef_29 (m : F) (j : F) lam).coeff e := by
      rw [← h_step_3862, MvPolynomial.coeff_map]
    rw [hce]
    have h := mvpoly_log_le_lem hD.aux_sym_6910 (m : F) j 2 (by omega) hB hℓ h_step_52555 h_step_44433 hj e
    refine h.trans ?_
    have e1 : ((a - 1 : ℕ) : ℝ) = a - 1 := by rw [Nat.cast_sub ha]; simp
    rw [e1]
    have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
    have aux_sym_6804 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
    have h2 : (a : ℝ) - 1 + (a - 1 + 2) * B + (a - 1) * ℓ ≤ (a + 1) * (1 + B + ℓ) := by nlinarith
    have h3 : (a + 1 : ℝ) * (1 + B + ℓ) ≤ M := by
      rw [h_step_20107]
      have : (0 : ℝ) ≤ (a + 1) * N * (1 + B + ℓ) := by positivity
      nlinarith
    push_cast
    linarith
  have h_step_12611 : aux_sym_5167.aux_sym_349.aux_sym_2211 α₁ ≤ M := by
    unfold aux_sym_5167.aux_sym_349.aux_sym_2211
    have h : house ((α₁ : 𝓞 F) : F) ≤ Real.exp (ℓ + B) := by
      rw [hα₁', show (m : F) * (α + j * β) = (m : F) * α + (j : F) * ((m : F) * β) by ring, ← h_step_49426, ← h_step_52303]
      calc house ((h_step_38715 : F) + (j : F) * (h_step_43599 : F)) ≤ house (h_step_38715 : F) + house (j : F) * house (h_step_43599 : F) :=
            (house_add_le _ _).trans (add_le_add le_rfl (house_mul_le _ _))
        _ ≤ Real.exp B + j * Real.exp B := by
            rw [aux_eq_lem_12985]
            exact add_le_add (exp_le_lem_292 h_step_16656) (mul_le_mul_of_nonneg_left (exp_le_lem_292 h_step_13748)
              (Nat.cast_nonneg _))
        _ = (1 + j) * Real.exp B := by ring
        _ ≤ Real.exp ℓ * Real.exp B :=
            mul_le_mul_of_nonneg_right ((Real.log_le_iff_le_exp (by positivity)).1 hj) (Real.exp_pos _).le
        _ = Real.exp (ℓ + B) := (Real.exp_add _ _).symm
    refine (log_le_of_exp_lem_30 (by positivity) h).trans ?_
    linarith
  have h_step_27026 : aux_sym_5167.aux_sym_349.aux_sym_2211 h_step_43599 ≤ M := by linarith
  have h_step_46571 : ∀ i e, aux_sym_5167.aux_sym_349.aux_sym_2211 (((derivative aux_sym_5294).coeff i).coeff e) ≤ M + N := by
    intro i e
    unfold aux_sym_5167.aux_sym_349.aux_sym_2211
    have aux_sym_6804 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
    rw [mvpoly_coeff_eq_lem_69, MvPolynomial.coeff_C_mul]
    by_cases hi : i + 1 ≤ N
    · have h1 : house (((((i : 𝓞 F) + 1) * (aux_sym_5294.coeff (i + 1)).coeff e : 𝓞 F) : F)) ≤ Real.exp (M + N) := by
        have e1 : ((((i : 𝓞 F) + 1) * (aux_sym_5294.coeff (i + 1)).coeff e : 𝓞 F) : F) =
            ((i + 1 : ℕ) : F) * (((aux_sym_5294.coeff (i + 1)).coeff e : 𝓞 F) : F) := by
          push_cast
          ring
        rw [e1]
        refine (house_mul_le _ _).trans ?_
        rw [aux_eq_lem_12985, Real.exp_add, mul_comm (Real.exp M)]
        refine mul_le_mul ?_ (exp_le_lem_292 (h_step_4260 (i + 1) e)) (house_nonneg _) (Real.exp_pos _).le
        calc ((i + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast hi
          _ ≤ Real.exp N := by linarith [Real.add_one_le_exp (N : ℝ)]
      exact log_le_of_exp_lem_30 (by positivity) h1
    · rw [coeff_eq_zero_of_natDegree_lt (by rw [h_step_41516.deg]; omega), h_step_27362, mul_zero]
      have h0 : house (((0 : 𝓞 F) : F)) = 0 := by
        rw [show ((0 : 𝓞 F) : F) = 0 by norm_cast, aux_eq_zero_lem_58]
      rw [h0, max_eq_left zero_le_one, Real.log_one]
      positivity
  exact ⟨aux_sym_5294, α₁, h_step_43599, h_step_20242, h_step_21813, h_step_41516, h_step_10988, h_step_4260, h_step_46571, h_step_12611, h_step_27026, h_step_29010⟩

end aux_sym_5167.aux_sym_10058
