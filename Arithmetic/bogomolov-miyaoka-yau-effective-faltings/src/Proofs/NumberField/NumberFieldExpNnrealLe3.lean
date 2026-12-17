import Proofs.General.AuxLemmas933

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 NumberField aux_sym_349

private theorem exp_le_lem_274 {F : Type} [Field F] [NumberField F] (x : 𝓞 F) :
    house (x : F) ≤ Real.exp (aux_sym_2211 x) := by
  unfold aux_sym_2211
  rw [Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _))]
  exact le_max_right _ _

private theorem aux_lem_3370 {A : AuxStruct6} {C : Type} (ω : C → A.AuxStruct4) (h : ∃ b, ω b = 1)
    (P : A.aux_sym_7730) : AuxNs6901 P (fun _ : Unit => ω) := by
  obtain ⟨b, hb⟩ := h
  unfold AuxNs6901 AuxNs564
  rw [linearIndependent_unique_iff]
  intro h0
  have h1 := congr_fun h0 b
  simp [hb] at h1

private theorem aux_le_lem_10105 {a ℓ k r x z J H T Y f h : ℝ}
    (ha : a * Real.exp (ℓ * k) ≤ Real.exp T * h + Real.exp H) (hh : h ≤ Real.exp (Y + f))
    (hY : Y + z + f + T + (4 * r + 3) * x ≤ J) (h_step_21811 : H + z + (4 * r + 3) * x ≤ J) (hx : 1 ≤ x)
    (hk : k ≤ r) :
    a * Real.exp (z + 2 * x) ≤ Real.exp (J - (ℓ + 4 * x) * k) := by
  have e1 : Real.exp T * Real.exp (Y + f) * Real.exp (z + 2 * x) ≤
      Real.exp (J - (4 * r + 1) * x) := by
    rw [← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  have e2 : Real.exp H * Real.exp (z + 2 * x) ≤ Real.exp (J - (4 * r + 1) * x) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  have aux_sym_7858 : 2 * Real.exp (J - (4 * r + 1) * x) ≤ Real.exp (J - 4 * x * k) := by
    have h2 : (2 : ℝ) ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
    have h3 : Real.exp (J - (4 * r + 1) * x) * Real.exp x ≤ Real.exp (J - 4 * x * k) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by nlinarith)
    nlinarith [Real.exp_pos (J - (4 * r + 1) * x)]
  have aux_sym_755 : Real.exp (J - (ℓ + 4 * x) * k) = Real.exp (J - 4 * x * k) * Real.exp (-(ℓ * k)) := by
    rw [← Real.exp_add]
    ring_nf
  have aux_sym_6595 : a * Real.exp (z + 2 * x) =
      a * Real.exp (ℓ * k) * Real.exp (z + 2 * x) * Real.exp (-(ℓ * k)) := by
    rw [mul_assoc a, mul_assoc a, mul_comm (Real.exp (ℓ * k)), mul_assoc, ← Real.exp_add]
    simp
  have hT := Real.exp_pos T
  have hz := Real.exp_pos (z + 2 * x)
  rw [aux_sym_6595, aux_sym_755]
  gcongr
  calc a * Real.exp (ℓ * k) * Real.exp (z + 2 * x)
      ≤ (Real.exp T * h + Real.exp H) * Real.exp (z + 2 * x) := by gcongr
    _ ≤ (Real.exp T * Real.exp (Y + f) + Real.exp H) * Real.exp (z + 2 * x) := by gcongr
    _ ≤ Real.exp (J - 4 * x * k) := by nlinarith

private theorem finset_card_le_lem_53 (r : ℕ) : ∀ j : ℕ,
    (Finset.univ.filter fun I : Finset (Fin r) => I.card ≤ j).card ≤ (r + 1) ^ j
  | 0 => by
    calc _ ≤ ({∅} : Finset (Finset (Fin r))).card := by
          apply Finset.card_le_card
          intro I hI
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, nonpos_iff_eq_zero,
            Finset.card_eq_zero] at hI
          simp [hI]
      _ = (r + 1) ^ 0 := by simp
  | j + 1 => by
    have hsub : (Finset.univ.filter fun I : Finset (Fin r) => I.card ≤ j + 1) ⊆
        (Finset.univ.filter fun I : Finset (Fin r) => I.card ≤ j) ∪
          Finset.powersetCard (j + 1) Finset.univ := by
      intro I hI
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hI
      rcases Nat.lt_or_ge I.card (j + 1) with h | h
      · apply Finset.mem_union_left
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      · apply Finset.mem_union_right
        exact Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, by omega⟩
    calc _ ≤ _ := Finset.card_le_card hsub
      _ ≤ _ := Finset.card_union_le _ _
      _ ≤ (r + 1) ^ j + r ^ (j + 1) := by
          gcongr
          · exact finset_card_le_lem_53 r j
          · rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
            exact Nat.choose_le_pow _ _
      _ ≤ (r + 1) ^ (j + 1) := by
          calc (r + 1) ^ j + r ^ (j + 1) = (r + 1) ^ j + r * r ^ j := by ring
            _ ≤ (r + 1) ^ j + r * (r + 1) ^ j := by gcongr; omega
            _ = (r + 1) ^ (j + 1) := by ring

private theorem card_le_lem_143 (m r : ℕ) : Fintype.card (finsetCardDef_41 m r) ≤ (r + 1) ^ m := by
  calc Fintype.card (finsetCardDef_41 m r)
        ≤ (Finset.univ.filter fun I : Finset (Fin r) => I.card ≤ m).card := by
        rw [Fintype.card_subtype]
        apply Finset.card_le_card
        intro I
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        omega
    _ ≤ _ := finset_card_le_lem_53 r m

section Flag
variable {F : Type} [Field F] [NumberField F] {r m : ℕ} {s : Fin r → 𝓞 F} {ℓ H T : ℝ}
  (Φ : NumberFieldMatrixDetStruct s m ℓ H T)

private theorem sum_le_lem_225 : ∑ I : auxDef_5947 Φ, cardDef_101 Φ I ≤ m * (r + 1) ^ m := by
  calc ∑ I : auxDef_5947 Φ, cardDef_101 Φ I ≤ ∑ _I : auxDef_5947 Φ, m :=
        Finset.sum_le_sum fun I _ => Nat.sub_le _ _
    _ = Fintype.card (auxDef_5947 Φ) * m := by simp
    _ ≤ (r + 1) ^ m * m :=
        Nat.mul_le_mul_right _ ((Fintype.card_subtype_le _).trans (card_le_lem_143 m r))
    _ = m * (r + 1) ^ m := mul_comm _ _

private theorem le_of_finset_lem_71 (z : Finset (Fin r) → ℝ) (hz : ∀ I, 0 ≤ z I) :
    0 ≤ finsetSumDef_60 Φ z :=
  Finset.sum_nonneg fun I _ => mul_nonneg (Nat.cast_nonneg _) (hz _)

private theorem le_of_finset_lem_75 (z : Finset (Fin r) → ℝ) {b : ℝ} (hb : 0 ≤ b) (hz : ∀ I, z I ≤ b) :
    finsetSumDef_60 Φ z ≤ ((m * (r + 1) ^ m : ℕ) : ℝ) * b := by
  calc finsetSumDef_60 Φ z ≤ ∑ I : auxDef_5947 Φ, (cardDef_101 Φ I : ℝ) * b :=
        Finset.sum_le_sum fun I _ => mul_le_mul_of_nonneg_left (hz _) (Nat.cast_nonneg _)
    _ = ((∑ I : auxDef_5947 Φ, cardDef_101 Φ I : ℕ) : ℝ) * b := by rw [Nat.cast_sum, Finset.sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast sum_le_lem_225 Φ) hb

private theorem aux_eq_zero_lem_1743 (I : auxDef_5947 Φ) : auxDef_5909 Φ I ∅ = 0 := by
  unfold auxDef_5909
  refine Finset.sum_eq_zero fun I' _ => ?_
  have h1 : ¬ I'.1 ⊆ ∅ := by
    intro h
    have h2 := I'.2.1
    rw [Finset.subset_empty.mp h] at h2
    simp at h2
  simp [auxDef_10582, h1]

private theorem sum_eq_of_finset_lem_45 (I : auxDef_5947 Φ) (c : Finset (Fin r) → ℤ) :
    ∑ J, auxDef_5909 Φ I J * (c J : 𝓞 F) = matrixFinsetSumDef_2 s Φ.g I.1 c := by
  unfold auxDef_5909 matrixFinsetSumDef_2
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun I' _ => Finset.sum_congr rfl fun J _ => ?_
  ring

private theorem aux_lem_33517 (j : ℕ) :
    (Sum.elim (Sum.elim (fun _ : Unit => j + 1) (cardDef_101 Φ)) fun _ : Unit => j) ∘
      Equiv.swap (Sum.inl (Sum.inl ()) : (Unit ⊕ auxDef_5947 Φ) ⊕ Unit) (Sum.inr ()) =
      Sum.elim (Sum.elim (fun _ : Unit => j) (cardDef_101 Φ)) fun _ : Unit => j + 1 := by
  funext β
  rcases β with (⟨⟩ | I) | ⟨⟩
  · simp only [Function.comp_apply, Equiv.swap_apply_left, Sum.elim_inl, Sum.elim_inr]
  · rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)]
    rfl
  · simp only [Function.comp_apply, Equiv.swap_apply_right, Sum.elim_inl, Sum.elim_inr]

end Flag

private theorem le_of_finset_card_lem_13 (h_step_12882 : AuxNs2119) (h_step_20409 : expCardSumDef) {A : AuxStruct6} {n : ℕ}
    (L : aux_sym_1884 A n) (hU : L.AuxNs220) {H T : ℝ} (G : NumberFieldExpStruct A.F n (L.U ^ 13) H T)
    (hbase : L.Base (3 * L.x)) {m : ℕ} (Φ : NumberFieldMatrixDetStruct G.s m G.ℓ H T) {C : Type} [Fintype C]
    [DecidableEq C] (ω : C → A.AuxStruct4) (z : C → ℝ) (D : ℝ) (c j : ℕ)
    (hcard : 2 ^ G.r + Fintype.card C + 2 ≤ L.N)
    (h_step_34892 : ∀ l : Finset (Fin G.r) ⊕ C, L.x ≤ Sum.elim (aux_sym_6678 L.J (G.ℓ + 4 * L.x)) z l)
    (h_step_26621 : ∀ I, cardDef_101 Φ I ≤ n) (hj : j + 1 ≤ n)
    (hsum : j + ∑ I, cardDef_101 Φ I + (j + 1) + 2 * n ≤ L.U) (hc : c + 7 * j + 10 ≤ L.U)
    (aux_sym_5952 : 6 * ((L.U : ℝ) ^ 15 * L.x) ≤ L.J) (hx : 0 ≤ L.x) (h_step_16923 : L.x ≤ (L.U : ℝ) ^ 15 * L.x)
    (hD : 0 ≤ D - j * (L.J - 5 * L.x)) (h_step_36136 : 4 * D ≤ L.U * L.J)
    (h0 : L.aux_sym_6479 (Sum.elim (aux_sym_6678 L.J (G.ℓ + 4 * L.x)) z)
      (aux_sym_3491 (Sum.elim (fun _ : Unit => auxDef_10582 G.s ∅) (auxDef_5909 Φ)) fun _ : Unit => ω)
      (Sum.elim (Sum.elim (fun _ : Unit => j) (cardDef_101 Φ)) fun _ : Unit => j + 1) D c) :
    ∀ k ≤ j, L.aux_sym_6479 (Sum.elim (aux_sym_6678 L.J (G.ℓ + 4 * L.x)) z)
      (aux_sym_3491 (Sum.elim (fun _ : Unit => auxDef_10582 G.s ∅) (auxDef_5909 Φ)) fun _ : Unit => ω)
      (Sum.elim (Sum.elim (fun _ : Unit => j - k) (cardDef_101 Φ)) fun _ : Unit => j + 1)
      (D - k * (L.J - 5 * L.x)) (c + 7 * k) := by
  have h_step_28268 : aux_sym_2211 (1 : A.AuxStruct4) ≤ L.J := by
    have h1 := (h_step_12882 (1 : A.AuxStruct4) 1).2.2.2.2.2.2.1 1 0 le_rfl (by simp)
    simp only [Int.cast_one] at h1
    linarith
  have h_step_31628 : Fintype.card (Finset (Fin G.r) ⊕ C) = 2 ^ G.r + Fintype.card C := by
    simp [Fintype.card_sum, Fintype.card_finset]
  have h_step_39318 : 0 ≤ L.J - 5 * L.x := by linarith
  intro k
  induction k with
  | zero =>
    intro _
    simpa using h0
  | succ k h_step_27153 =>
    intro hk
    have h_step_53081 : (k : ℝ) + 1 ≤ j := by exact_mod_cast hk
    have h_step_43015 : 0 ≤ D - k * (L.J - 5 * L.x) := by
      have h1 := mul_le_mul_of_nonneg_right (show (k : ℝ) ≤ j by linarith) h_step_39318
      linarith
    have h_step_41247 : D - k * (L.J - 5 * L.x) ≤ D := by
      have h1 : 0 ≤ (k : ℝ) * (L.J - 5 * L.x) := mul_nonneg (by positivity) h_step_39318
      linarith
    have h := h_step_20409 L hU hbase (Sum.elim (aux_sym_6678 L.J (G.ℓ + 4 * L.x)) z)
      (aux_sym_3491 (Sum.elim (fun _ : Unit => auxDef_10582 G.s ∅) (auxDef_5909 Φ)) fun _ : Unit => ω)
      (Sum.elim (Sum.elim (fun _ : Unit => j - k) (cardDef_101 Φ)) fun _ : Unit => j + 1)
      (.inl (.inl ())) 1 (L.J - 5 * L.x) (D - k * (L.J - 5 * L.x)) (c + 7 * k)
      ⟨by rw [h_step_31628]; omega, h_step_34892, by
        rintro ((⟨⟩ | I) | ⟨⟩)
        · simp only [Sum.elim_inl]
          omega
        · simp only [Sum.elim_inl, Sum.elim_inr]
          exact h_step_26621 I
        · simp only [Sum.elim_inr]
          omega,
        by simp [Fintype.sum_sum_type]; omega, by rw [abs_of_nonneg h_step_43015]; linarith, by omega⟩
      (by rw [h_step_31628]; omega) (by simp [Fintype.sum_sum_type]; omega) (by simp; omega)
      one_ne_zero h_step_28268 (by linarith) (by linarith) (fun N hN => ⟨Pi.single (.inl ∅) N,
        fun l => ?_, fun β => ?_⟩) (h_step_27153 (by omega))
    · have h_step_28212 : Function.update
          (Sum.elim (Sum.elim (fun _ : Unit => j - k) (cardDef_101 Φ)) fun _ : Unit => j + 1)
          (.inl (.inl ()))
          ((Sum.elim (Sum.elim (fun _ : Unit => j - k) (cardDef_101 Φ)) fun _ : Unit => j + 1)
            (.inl (.inl ())) - 1) =
          Sum.elim (Sum.elim (fun _ : Unit => j - (k + 1)) (cardDef_101 Φ)) fun _ : Unit => j + 1
              := by
        funext β
        rcases β with (⟨⟩ | I) | ⟨⟩
        · simp [Function.update] <;> omega
        · simp [Function.update]
        · simp [Function.update]
      rw [h_step_28212] at h
      convert h using 1
      push_cast
      ring
    · by_cases hl : l = .inl ∅
      · subst hl
        have h1 : |(N : ℝ)| * Real.exp (5 * L.x) ≤ Real.exp (L.J - 5 * L.x) *
            Real.exp (5 * L.x) := by gcongr
        rw [← Real.exp_add, sub_add_cancel] at h1
        simpa [aux_sym_6678] using h1
      · simp [hl, Real.exp_nonneg]
    · rcases β with (⟨⟩ | I) | ⟨⟩
      · simp [aux_sym_198, aux_sym_3491, Pi.single_apply, auxDef_10582]
      · simp [aux_sym_198, aux_sym_3491, Pi.single_apply, aux_eq_zero_lem_1743]
      · simp [aux_sym_198, aux_sym_3491, Pi.single_apply]

private theorem aux_lem_10728 (h_step_46907 : matrixDetCardDef_6) {A : AuxStruct6} {n : ℕ} (L : aux_sym_1884 A n)
    (hU : L.AuxNs220) {H T : ℝ} (G : NumberFieldExpStruct A.F n (L.U ^ 13) H T) {m : ℕ}
    (Φ : NumberFieldMatrixDetStruct G.s m G.ℓ H T) {C : Type} [Fintype C] [DecidableEq C] (ω : C → A.AuxStruct4) (z : C → ℝ)
    (D : ℝ) (c j : ℕ)
    (h0 : L.aux_sym_6479 (Sum.elim (aux_sym_6678 L.J (G.ℓ + 4 * L.x)) z)
      (aux_sym_3491 (Sum.elim (fun _ : Unit => auxDef_10582 G.s ∅) (auxDef_5909 Φ)) fun _ : Unit => ω)
      (Sum.elim (Sum.elim (fun _ : Unit => j - j) (cardDef_101 Φ)) fun _ : Unit => j + 1) D c) :
    L.aux_sym_6479 (Sum.elim (aux_sym_6678 L.J (G.ℓ + 4 * L.x)) z) (aux_sym_3491 (auxDef_5909 Φ) fun _ : Unit => ω)
      (Sum.elim (cardDef_101 Φ) fun _ : Unit => j + 1) D c := by
  have h := ((h_step_46907 L hU _ _ _ _ _).2 h0).2.2.2.1 (τ := auxDef_5947 Φ ⊕ Unit)
    (Sum.elim (Sum.inl ∘ Sum.inr) Sum.inr) ?_ ?_
  · convert h using 1
    · funext β l
      rcases β with I | ⟨⟩ <;> rcases l with J | b <;> rfl
    · funext β
      rcases β with I | ⟨⟩ <;> rfl
  · intro a b hab
    rcases a with I | ⟨⟩ <;> rcases b with I' | ⟨⟩ <;> simp_all
  · rintro ((⟨⟩ | I) | ⟨⟩) h
    · simp
    · exact absurd ⟨Sum.inl I, rfl⟩ h
    · exact absurd ⟨Sum.inr (), rfl⟩ h

private theorem aux_le_lem_6224 {a b c : ℝ} (h1 : a ≤ c / 25) (h2 : 0 ≤ b) (h3 : 0 ≤ c) :
    4 * (a - b) ≤ c := by
  linarith

private theorem aux_le_lem_7910 {a c : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ c / 25) (h3 : 0 ≤ c) : 4 * |a| ≤ c :=
    by
  rw [abs_of_nonneg h0]
  linarith

private theorem aux_le_lem_3782 {A : AuxStruct6} {n : ℕ} (L : aux_sym_1884 A n) (hU : L.AuxNs220) :
    (100 : ℝ) ≤ L.U ∧ (1 : ℝ) ≤ n ∧ 10 * (n : ℝ) ≤ L.U ∧ (L.U : ℝ) ≤ L.x ∧
      100 * ((L.U : ℝ) ^ 15 * L.x) ≤ L.J ∧ (L.U : ℝ) * L.x ≤ (L.U : ℝ) ^ 15 * L.x := by
  have h_step_655 : (100 : ℝ) ≤ L.U := by exact_mod_cast hU.aux_sym_9825.1
  have hUx : (L.U : ℝ) ≤ L.x := hU.size.2.2.2
  have hx0 : 0 ≤ L.x := by linarith
  have h1 : 100 * (L.U : ℝ) ^ 15 ≤ (L.U : ℝ) ^ 36 := by
    have h2 : (L.U : ℝ) ≤ (L.U : ℝ) ^ 21 := le_self_pow₀ (by linarith) (by norm_num)
    have h3 : (L.U : ℝ) ^ 36 = (L.U : ℝ) ^ 15 * (L.U : ℝ) ^ 21 := by ring
    rw [h3]
    nlinarith [pow_nonneg (show (0 : ℝ) ≤ L.U by linarith) 15]
  have h4 := mul_le_mul_of_nonneg_right h1 hx0
  have h5 : 0 ≤ (L.U : ℝ) ^ 36 * L.H := mul_nonneg (by positivity) (by linarith [hU.size.2.2.1])
  have aux_sym_10106 : (1 : ℝ) ≤ (L.U : ℝ) ^ 15 := one_le_pow₀ (by linarith)
  refine ⟨h_step_655, by exact_mod_cast hU.aux_sym_9825.2.1, by exact_mod_cast hU.aux_sym_9825.2.2, hUx, ?_, ?_⟩
  · nlinarith [hU.size.1]
  · have h7 : (L.U : ℝ) ≤ (L.U : ℝ) ^ 15 := le_self_pow₀ (by linarith) (by norm_num)
    exact mul_le_mul_of_nonneg_right h7 hx0

set_option maxHeartbeats 1000000 in
theorem aux_lem_25093 : auxDef_9265 := by
  intro h_step_18674 h_step_12882 h_step_32991 h_step_41465 h_step_53597 h_step_20409 h_step_16444 h_step_45985 h_step_46907 A n L hU H T G c₀ h_step_12484 C _ _
    ω z z₀ aux_sym_3753 hω hxz hcard hzJ
  obtain ⟨h_step_655, hn1, h_step_25206, hUx, hJx, h_step_16751⟩ := aux_le_lem_3782 L hU
  have hx0 : 0 ≤ L.x := by linarith
  have hx1 : 1 ≤ L.x := by linarith
  have h_step_11235 : 0 ≤ (L.U : ℝ) ^ 15 * L.x := mul_nonneg (by positivity) hx0
  have h_step_16923 : L.x ≤ (L.U : ℝ) ^ 15 * L.x := by
    have h1 := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ L.U by linarith) hx0
    linarith
  have h_step_35628 : 0 ≤ L.J := by linarith
  have hκ : L.S.κ ≤ 2 / 5 * (L.S.lam : ℝ) ^ 2 := hU.lam.2.2
  have h_step_28446 : 4 * H ≤ L.J := h_step_12484.size.1
  have aux_sym_4786 : 0 ≤ T := h_step_12484.size.2.1
  have h_step_44833 : 8 * T ≤ L.J := h_step_12484.size.2.2
  have aux_sym_1930 : 0 < n := hU.aux_sym_9825.2.1
  have h_step_38420 : ∀ b, 0 ≤ aux_sym_2211 (ω b) := fun b => (h_step_12882 (ω b) 1).1.trans (h_step_12882 (ω b) 1).2.1
  obtain ⟨b₀, hb₀⟩ := aux_sym_3753
  have hz₀ : L.x ≤ z₀ := by linarith [(hxz b₀).1, (hxz b₀).2, h_step_38420 b₀]
  obtain ⟨P, hP⟩ : ∃ P, (G.r + 1) ^ n = P := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M, n * (c₀ + 1) * P = M := ⟨_, rfl⟩
  have hP1 : 1 ≤ P := hP ▸ Nat.one_le_pow _ _ (by omega)
  have h_step_47174 : n * P ≤ M := by
    rw [← hM, mul_right_comm]
    exact Nat.le_mul_of_pos_right _ (by omega)
  have h_step_3858 : n ≤ n * P := Nat.le_mul_of_pos_right n hP1
  have h_step_51690 : P ≤ n * P := Nat.le_mul_of_pos_left P aux_sym_1930
  have h_step_37368 : M ≤ n * M := Nat.le_mul_of_pos_left M aux_sym_1930
  have hMU : 100 * (n * M) ≤ L.U := by
    calc 100 * (n * M) = 100 * n ^ 2 * (c₀ + 1) * (G.r + 1) ^ n := by rw [← hM, ← hP]; ring
      _ ≤ L.U := h_step_12484.count.2
  have h_step_29253 : G.r + 1 ≤ P := by
    rw [← hP]
    exact Nat.le_self_pow (by omega) _
  have h_step_41536 : 35 * n * (c₀ + 1) * (G.r + 1) ^ n = 35 * M := by rw [← hM, ← hP]; ring
  have h_step_46467 : 12 * n * (c₀ + 1) * (G.r + 1) ^ n = 12 * M := by rw [← hM, ← hP]; ring
  have aux_sym_10327 : 10 * n * (G.r + 1) ^ n = 10 * (n * P) := by rw [← hP]; ring
  have h_step_55551 : 40 * n ^ 2 * (c₀ + 1) * (G.r + 1) ^ n = 40 * (n * M) := by rw [← hM, ← hP]; ring
  have h_step_55967 : 100 * ((n * P : ℕ) : ℝ) ≤ L.U := by exact_mod_cast (by omega : 100 * (n * P) ≤ L.U)
  have h_step_37744 : (n : ℝ) ≤ ((n * P : ℕ) : ℝ) := by exact_mod_cast h_step_3858
  have hrx : (4 * (G.r : ℝ) + 3) * L.x ≤ (L.U : ℝ) ^ 15 * L.x := by
    have h1 : 4 * (G.r : ℝ) + 3 ≤ L.U := by exact_mod_cast (by omega : 4 * G.r + 3 ≤ L.U)
    have h2 := mul_le_mul_of_nonneg_right h1 hx0
    linarith
  have h_step_34314 : 0 ≤ (4 * (G.r : ℝ) + 3) * L.x := mul_nonneg (by positivity) hx0
  have h_step_14999 : 100 * ((G.r : ℝ) + 1) ≤ L.U := by exact_mod_cast (by omega : 100 * (G.r + 1) ≤ L.U)
  have h_step_31628 : Fintype.card (Finset (Fin G.r) ⊕ C) = 2 ^ G.r + Fintype.card C := by
    simp [Fintype.card_sum, Fintype.card_finset]
  have hℓ : 0 ≤ G.ℓ ∧ G.ℓ * G.r ≤ H := G.weight
  have h_step_19653 : ∀ I : Finset (Fin G.r), (I.card : ℝ) ≤ G.r := fun I => by
    exact_mod_cast (by simpa using Finset.card_le_univ I)
  have h_step_37400 : ∀ I : Finset (Fin G.r), L.x ≤ aux_sym_6678 L.J (G.ℓ + 4 * L.x) I := by
    intro I
    have a1 := mul_le_mul_of_nonneg_left (h_step_19653 I) hℓ.1
    have a2 := mul_le_mul_of_nonneg_left (h_step_19653 I) hx0
    unfold aux_sym_6678
    nlinarith
  have h_step_12328 : ∀ I : Finset (Fin G.r), aux_sym_6678 L.J (G.ℓ + 4 * L.x) I ≤ L.J := by
    intro I
    have a1 : 0 ≤ (G.ℓ + 4 * L.x) * I.card := mul_nonneg (by linarith) (by positivity)
    unfold aux_sym_6678
    linarith
  have h_step_34892 : ∀ l : Finset (Fin G.r) ⊕ C, L.x ≤ Sum.elim (aux_sym_6678 L.J (G.ℓ + 4 * L.x)) z l := by
    rintro (I | b)
    exacts [h_step_37400 I, (hxz b).1]
  have h_step_27161 : ∀ b, (L.J - z₀ - T - (4 * (G.r : ℝ) + 3) * L.x) + z b + aux_sym_2211 (ω b) + T + (4 * (G.r : ℝ)
      + 3) * L.x ≤ L.J := by
    intro b
    linarith [(hxz b).2]
  have h_step_21811 : ∀ b, H + z b + (4 * (G.r : ℝ) + 3) * L.x ≤ L.J := by
    intro b
    linarith [(hxz b).2, h_step_38420 b]
  have h_step_3675 : (L.U : ℝ) ^ 15 * L.x ≤ (L.J - z₀ - T - (4 * (G.r : ℝ) + 3) * L.x) := by linarith
  have h_step_3565 : (L.J - z₀ - T - (4 * (G.r : ℝ) + 3) * L.x) ≤ 2 * L.J := by linarith
  rw [h_step_41536]
  intro j
  induction j with
  | zero =>
    intro _
    have h0 := (h_step_46907 L hU z (fun _ : Unit => ω) 0 0 0).1 (aux_lem_3370 ω ⟨b₀, hb₀⟩)
    simp only [Nat.cast_zero, zero_mul]
    exact h0
  | succ j ih =>
    intro hj
    have hj' : j < n := hj
    have h_step_35353 : (j : ℝ) + 1 ≤ n := by exact_mod_cast hj
    have hj0 : (0 : ℝ) ≤ j := by positivity
    have hY := ih (by omega)
    have hX := h_step_16444 L hU G c₀ h_step_12484 j hj'
    rw [h_step_46467] at hX
    have h_step_46965 : j * (35 * M) + 35 * M ≤ 35 * (n * M) := by
      calc j * (35 * M) + 35 * M = (j + 1) * (35 * M) := by ring
        _ ≤ n * (35 * M) := Nat.mul_le_mul_right _ hj
        _ = 35 * (n * M) := by ring
    have h_step_38500 : ∑ I : auxDef_5947 (G.flag j hj'), cardDef_101 (G.flag j hj') I ≤ n * P := by
      refine (sum_le_lem_225 (G.flag j hj')).trans ?_
      rw [← hP]
      exact Nat.mul_le_mul hj (Nat.pow_le_pow_right (by omega) hj)
    have h_step_27360 : ∀ I, cardDef_101 (G.flag j hj') I ≤ n := fun I => (Nat.sub_le _ _).trans hj
    have h_step_3767 : 0 ≤ finsetSumDef_60 (G.flag j hj') (aux_sym_6678 L.J (G.ℓ + 4 * L.x)) := le_of_finset_lem_71
        _ _ fun I => hx0.trans (h_step_37400 I)
    have h_step_13326 : finsetSumDef_60 (G.flag j hj') (aux_sym_6678 L.J (G.ℓ + 4 * L.x)) ≤ ((n * P : ℕ) : ℝ) * L.J
        := by
      refine (le_of_finset_lem_75 _ _ h_step_35628 h_step_12328).trans (mul_le_mul_of_nonneg_right ?_ h_step_35628)
      rw [← hP]
      exact_mod_cast Nat.mul_le_mul hj (Nat.pow_le_pow_right (by omega) hj)
    have h_step_50 : 0 ≤ (((j : ℝ) + 1) * L.J + finsetSumDef_60 (G.flag j hj') (aux_sym_6678 L.J (G.ℓ + 4 * L.x))
        + (j : ℝ) * (z₀ + T)) :=
      add_nonneg (add_nonneg (mul_nonneg (by linarith) h_step_35628) h_step_3767) (mul_nonneg hj0 (by linarith))
    have aux_sym_8433 : (((j : ℝ) + 1) * L.J + finsetSumDef_60 (G.flag j hj') (aux_sym_6678 L.J (G.ℓ + 4 * L.x)) + (j
        : ℝ) * (z₀ + T)) ≤ L.U * L.J / 25 := by
      have a1 := mul_le_mul_of_nonneg_right h_step_35353 h_step_35628
      have a2 : (j : ℝ) * (z₀ + T) ≤ n * L.J := by
        have h1 := mul_le_mul_of_nonneg_left (show z₀ + T ≤ L.J by linarith) hj0
        have h2 := mul_le_mul_of_nonneg_right (show (j : ℝ) ≤ n by linarith) h_step_35628
        linarith
      have a3 := mul_le_mul_of_nonneg_right h_step_37744 h_step_35628
      have aux_sym_6438 := mul_le_mul_of_nonneg_right h_step_55967 h_step_35628
      linarith
    have hsum : L.aux_sym_6479 (Sum.elim (aux_sym_6678 L.J (G.ℓ + 4 * L.x)) z) (aux_sym_3491 (Sum.elim (fun _ :
        Unit => auxDef_10582 G.s ∅) (auxDef_5909 (G.flag j hj'))) fun _ : Unit => ω)
        (Sum.elim (Sum.elim (fun _ : Unit => j + 1) (cardDef_101 (G.flag j hj'))) fun _ : Unit => j)
        (((j : ℝ) + 1) * L.J + finsetSumDef_60 (G.flag j hj') (aux_sym_6678 L.J (G.ℓ + 4 * L.x)) + (j : ℝ) *
            (z₀ + T)) (12 * M + j * (35 * M) + 2) := by
      refine ((h_step_46907 L hU _ _ _ _ _).2 hX).2.2.2.2.2 _ _ _ _ _ ?_ hY
      refine ⟨by rw [h_step_31628]; omega, h_step_34892, ?_, ?_, by omega⟩
      · refine ((h_step_32991 L.S (Sum.elim (Sum.elim (fun _ : Unit => j + 1) (cardDef_101 (G.flag j hj')))
          fun _ : Unit => j) ?_).2.1).trans ?_
        · rintro ((⟨⟩ | I) | ⟨⟩)
          · simp only [Sum.elim_inl]
            omega
          · simp only [Sum.elim_inl, Sum.elim_inr]
            exact h_step_27360 I
          · simp only [Sum.elim_inr]
            omega
        · have h1 : (∑ α, (Sum.elim (Sum.elim (fun _ : Unit => j + 1) (cardDef_101 (G.flag j hj')))
              (fun _ : Unit => j) α) : ℕ) ≤ L.U := by
            simp [Fintype.sum_sum_type]
            omega
          exact_mod_cast h1
      · have hΛ : 0 ≤ (L.S.lam : ℝ) ^ 2 * L.J := by positivity
        have hcR : ((12 * M + j * (35 * M) + 1 : ℕ) : ℝ) ≤ L.U := by
          exact_mod_cast (by omega : 12 * M + j * (35 * M) + 1 ≤ L.U)
        have h_step_17515 : (0 : ℝ) < L.U := by linarith
        have hl : ((12 * M + j * (35 * M) + 1 : ℕ) : ℝ) * L.aux_sym_7170 ≤ (L.S.lam : ℝ) ^ 2 * L.J := by
          unfold aux_sym_1884.aux_sym_7170
          calc _ ≤ (L.U : ℝ) * ((L.S.lam : ℝ) ^ 2 * L.J / L.U) :=
                mul_le_mul_of_nonneg_right hcR (div_nonneg hΛ h_step_17515.le)
            _ = _ := by field_simp
        have hk := mul_le_mul_of_nonneg_right hκ h_step_50
        have hk' := mul_le_mul_of_nonneg_left aux_sym_8433 (show 0 ≤ (L.S.lam : ℝ) ^ 2 by positivity)
        have aux_sym_8118 := mul_le_mul_of_nonneg_right h_step_655 hΛ
        unfold aux_sym_1884.top
        linarith
    have h_step_2949 : ((j : ℝ) + 1) * (z₀ + T) + (4 * (G.r : ℝ) + 3 + 5 * j) * L.x ≤ n * L.J := by
      have a1 := mul_le_mul h_step_35353 (show z₀ + T ≤ L.J / 2 by linarith) (by linarith) (by linarith)
      have a2 : (4 * (G.r : ℝ) + 3 + 5 * j) * L.x ≤ L.J / 2 := by
        have h1 : 4 * (G.r : ℝ) + 3 + 5 * j ≤ L.U := by
          have : 100 * ((G.r : ℝ) + 1) ≤ L.U := h_step_14999
          linarith
        have := mul_le_mul_of_nonneg_right h1 hx0
        linarith
      have a3 := mul_le_mul_of_nonneg_right hn1 h_step_35628
      linarith
    have h_step_18971 : 12 * M + j * (35 * M) + 2 + 1 + 7 * j ≤ 40 * (n * M) := by omega
    have h_step_1826 : 12 * M + j * (35 * M) + 2 + 1 + 7 * j + 10 * (n * P) + 1 ≤
        j * (35 * M) + 35 * M := by omega
    have h_step_12838 : (((j : ℝ) + 1) * L.J + finsetSumDef_60 (G.flag j hj') (aux_sym_6678 L.J (G.ℓ + 4 * L.x)) + (j
        : ℝ) * (z₀ + T)) - (L.J - z₀ - T - (4 * (G.r : ℝ) + 3) * L.x) - j * (L.J - 5 * L.x) =
        finsetSumDef_60 (G.flag j hj') (aux_sym_6678 L.J (G.ℓ + 4 * L.x)) + (((j : ℝ) + 1) * (z₀ + T) + (4 *
            (G.r : ℝ) + 3 + 5 * j) * L.x) := by ring
    have h_step_4308 : 0 ≤ ((j : ℝ) + 1) * (z₀ + T) + (4 * (G.r : ℝ) + 3 + 5 * j) * L.x :=
      add_nonneg (mul_nonneg (by linarith) (by linarith)) (mul_nonneg (by positivity) hx0)
    have hs1 : j + ∑ I, cardDef_101 (G.flag j hj') I + (j + 1) + 2 * n ≤ L.U := by omega
    have aux_sym_4074 : 12 * M + j * (35 * M) + 2 + 1 + 7 * j + 10 ≤ L.U := by omega
    have h_step_27776 : 6 * ((L.U : ℝ) ^ 15 * L.x) ≤ L.J := by linarith
    have h_step_46850 : 0 ≤ (((j : ℝ) + 1) * L.J + finsetSumDef_60 (G.flag j hj') (aux_sym_6678 L.J (G.ℓ + 4 * L.x))
        + (j : ℝ) * (z₀ + T)) - (L.J - z₀ - T - (4 * (G.r : ℝ) + 3) * L.x) - j * (L.J - 5 * L.x)
        := by
      rw [h_step_12838]
      exact add_nonneg h_step_3767 h_step_4308
    have h_step_25214 : 4 * ((((j : ℝ) + 1) * L.J + finsetSumDef_60 (G.flag j hj') (aux_sym_6678 L.J (G.ℓ + 4 *
        L.x)) + (j : ℝ) * (z₀ + T)) - (L.J - z₀ - T - (4 * (G.r : ℝ) + 3) * L.x)) ≤ L.U * L.J :=
      aux_le_lem_6224 aux_sym_8433 (h_step_11235.trans h_step_3675) (mul_nonneg (by positivity) h_step_35628)
    have hR1 : Fintype.card (Finset (Fin G.r) ⊕ C) + 1 ≤ L.N := by rw [h_step_31628]; omega
    have h_step_49090 : ∑ α, (Sum.elim (Sum.elim (fun _ : Unit => j + 1) (cardDef_101 (G.flag j hj')))
        (fun _ : Unit => j) α) + n ≤ L.U := by
      simp [Fintype.sum_sum_type]
      omega
    have h_step_47396 : 4 * |(((j : ℝ) + 1) * L.J + finsetSumDef_60 (G.flag j hj') (aux_sym_6678 L.J (G.ℓ + 4 * L.x))
        + (j : ℝ) * (z₀ + T))| ≤ L.U * L.J :=
      aux_le_lem_7910 h_step_50 aux_sym_8433 (mul_nonneg (by positivity) h_step_35628)
    have h_step_45356 : 12 * M + j * (35 * M) + 2 - 5 + 10 ≤ L.U := by omega
    have h_step_55195 : ∀ α, (Sum.elim (Sum.elim (fun _ : Unit => j + 1) (cardDef_101 (G.flag j hj')))
        (fun _ : Unit => j) α) ≤ n := by
      rintro ((⟨⟩ | I) | ⟨⟩)
      · simp only [Sum.elim_inl]
        omega
      · simp only [Sum.elim_inl, Sum.elim_inr]
        exact h_step_27360 I
      · simp only [Sum.elim_inr]
        omega
    have h_step_8651 : Fintype.card (Finset (Fin G.r)) + Fintype.card C ≤ L.N := by
      simp only [Fintype.card_finset, Fintype.card_fin]
      omega
    have h_step_54861 := h_step_41465 L hU (aux_sym_6678 L.J (G.ℓ + 4 * L.x)) z (Sum.elim (fun _ : Unit => auxDef_10582 G.s
        ∅) (auxDef_5909 (G.flag j hj')))
      (fun _ : Unit => ω) (fun _ : Unit => (Sum.inl () : Unit ⊕ auxDef_5947 (G.flag j hj'))) (fun _ :
          Unit => ())
      (L.J - z₀ - T - (4 * (G.r : ℝ) + 3) * L.x) h_step_8651 (by
        intro N hN b
        have hfl : auxDef_11231 (j + 1) ((N : A.AuxStruct4) * ω b) :=
          (h_step_18674 A.AuxStruct4 n).2.2 (j + 1) _ hj ((h_step_18674 A.AuxStruct4 n).2.1 _ _ ((h_step_18674 A.AuxStruct4 n).1 N) (hω b)).2.2
        obtain ⟨c, aux_sym_1515, aux_sym_10764, hwt⟩ := (G.flag j hj').flat _ hfl
        refine ⟨c, fun I => ?_, fun α => ?_⟩
        · have hlh : aux_sym_2211 ((N : A.AuxStruct4) * ω b) ≤ (L.J - z₀ - T - (4 * (G.r : ℝ) + 3) * L.x) + aux_sym_2211 (ω b)
            := by
            have h1 := (h_step_12882 (N : A.AuxStruct4) (ω b)).2.2.1
            have h2 := (h_step_12882 (1 : A.AuxStruct4) 1).2.2.2.2.2.2.1 N _ (h_step_11235.trans h_step_3675) hN
            exact h1.trans (add_le_add h2 le_rfl)
          exact aux_le_lem_10105 (hwt I) ((exp_le_lem_274 _).trans (Real.exp_le_exp.mpr hlh)) (h_step_27161 b)
            (h_step_21811 b) hx1 (h_step_19653 I)
        · rcases α with ⟨⟩ | I
          · have h1 : aux_sym_198 (Sum.elim (fun _ : Unit => auxDef_10582 G.s ∅) (auxDef_5909 (G.flag j hj')))
              (.inl ()) c =
                (N : A.AuxStruct4) * ω b := by
              rw [← aux_sym_1515]
              exact Finset.sum_congr rfl fun l _ => mul_comm _ _
            rw [h1]
            simp
          · have h1 : aux_sym_198 (Sum.elim (fun _ : Unit => auxDef_10582 G.s ∅) (auxDef_5909 (G.flag j hj')))
              (.inr I) c = 0 := by
              rw [← aux_sym_10764 I.1 I.2]
              exact sum_eq_of_finset_lem_45 _ I c
            rw [h1]
            simp)
    have h_step_41157 : (Sum.elim (Sum.elim (fun _ : Unit => j + 1) (cardDef_101 (G.flag j hj'))) fun _ :
        Unit => j) (Sum.inr ()) + 1 = (Sum.elim (Sum.elim (fun _ : Unit => j + 1) (cardDef_101
        (G.flag j hj'))) fun _ : Unit => j) (Sum.inl (Sum.inl ())) := rfl
    have h_step_12827 : L.AuxNs3684 (Sum.elim (aux_sym_6678 L.J (G.ℓ + 4 * L.x)) z) (aux_sym_3491 (Sum.elim (fun _ :
        Unit => auxDef_10582 G.s ∅) (auxDef_5909 (G.flag j hj'))) fun _ : Unit => ω)
        (fun _ : Unit => (Sum.inl (Sum.inl ()) : (Unit ⊕ auxDef_5947 (G.flag j hj')) ⊕ Unit))
        (fun _ : Unit => (Sum.inr () : (Unit ⊕ auxDef_5947 (G.flag j hj')) ⊕ Unit))
        (L.J - z₀ - T - (4 * (G.r : ℝ) + 3) * L.x) := h_step_54861
    have h_step_9445 := h_step_53597 L hU (Sum.elim (aux_sym_6678 L.J (G.ℓ + 4 * L.x)) z) (aux_sym_3491 (Sum.elim (fun _
        : Unit => auxDef_10582 G.s ∅) (auxDef_5909 (G.flag j hj'))) fun _ : Unit => ω)
      (Sum.elim (Sum.elim (fun _ : Unit => j + 1) (cardDef_101 (G.flag j hj'))) fun _ : Unit => j)
      (.inl (.inl ())) (.inr ()) (L.J - z₀ - T - (4 * (G.r : ℝ) + 3) * L.x) (((j : ℝ) + 1) * L.J +
          finsetSumDef_60 (G.flag j hj') (aux_sym_6678 L.J (G.ℓ + 4 * L.x)) + (j : ℝ) * (z₀ + T)) (12 * M +
          j * (35 * M) + 2)
      ⟨hR1, h_step_34892, h_step_55195, h_step_49090, h_step_47396, h_step_45356⟩
      h_step_41157 h_step_12827 h_step_3675 h_step_3565 hsum
    rw [aux_lem_33517 (G.flag j hj') j] at h_step_9445
    have aux_sym_8976 := le_of_finset_card_lem_13 h_step_12882 h_step_20409 L hU G h_step_12484.base.1 (G.flag j hj') ω z ((((j : ℝ) + 1) *
        L.J + finsetSumDef_60 (G.flag j hj') (aux_sym_6678 L.J (G.ℓ + 4 * L.x)) + (j : ℝ) * (z₀ + T)) - (L.J
        - z₀ - T - (4 * (G.r : ℝ) + 3) * L.x)) ((12 * M + j * (35 * M) + 2) + 1) j
      hcard h_step_34892 h_step_27360 hj hs1 aux_sym_4074 h_step_27776 hx0 h_step_16923 h_step_46850 h_step_25214 h_step_9445 j le_rfl
    have h_step_31071 := aux_lem_10728 h_step_46907 L hU G (G.flag j hj') ω z _ _ j aux_sym_8976
    have h_step_39347 := h_step_45985 L hU G c₀ h_step_12484 j hj' ω z (j + 1) (12 * M + j * (35 * M) + 2 + 1 + 7 * j)
      (((j : ℝ) + 1) * (z₀ + T) + (4 * (G.r : ℝ) + 3 + 5 * j) * L.x) hcard (fun b => (hxz b).1) hj
      (by rw [abs_of_nonneg h_step_4308]; exact h_step_2949) (by rw [h_step_55551]; exact h_step_18971) (by
        convert h_step_31071 using 2
        rw [h_step_12838]
        ring)
    clear h_step_31071 aux_sym_8976 h_step_9445 hsum h_step_54861 h_step_12827 hX hY
    rw [aux_sym_10327] at h_step_39347
    have h_step_38790 : (4 * (G.r : ℝ) + 3 + 5 * j) * L.x ≤ (L.U : ℝ) ^ 30 * L.x := by
      have h1 : (L.U : ℝ) ≤ (L.U : ℝ) ^ 30 := le_self_pow₀ (by linarith) (by norm_num)
      have h2 : 4 * (G.r : ℝ) + 3 + 5 * j ≤ L.U := by linarith
      exact mul_le_mul_of_nonneg_right (h2.trans h1) hx0
    have hsub := ((h_step_46907 L hU _ _ _ _ _).2 h_step_39347).2.1
    refine ((h_step_46907 L hU _ _ _ _ _).2 hsub).1 _ _ ?_ ?_
    · push_cast
      linarith
    · rw [show (j + 1) * (35 * M) = j * (35 * M) + 35 * M by ring]
      exact h_step_1826

end aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
