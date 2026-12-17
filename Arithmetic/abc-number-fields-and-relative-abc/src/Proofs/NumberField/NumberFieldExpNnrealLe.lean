import Proofs.General.AuxLemmas1399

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
    (hY : Y = J - z - f - T - (4 * r + 3) * x) (h_step_21811 : H + z + (4 * r + 3) * x ≤ J) (hx : 1 ≤ x)
    (hk : k ≤ r) :
    a * Real.exp (z + 2 * x) ≤ Real.exp (J - (ℓ + 4 * x) * k) := by
  have e1 : Real.exp T * Real.exp (Y + f) * Real.exp (z + 2 * x) =
      Real.exp (J - (4 * r + 1) * x) := by
    rw [← Real.exp_add, ← Real.exp_add, hY]
    ring_nf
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

private theorem le_of_finset_card_lem_13 (h_step_12882 : AuxNs2119) (h_step_20409 : expCardSumDef) {A : AuxStruct6} {n : ℕ}
    (L : aux_sym_1884 A n) (hU : L.AuxNs220) {H T : ℝ} (G : NumberFieldExpStruct A.F n (L.U ^ 13) H T)
    (hbase : L.Base (3 * L.x)) {C : Type} [Fintype C] [DecidableEq C] (ω : C → A.AuxStruct4) (z D : ℝ)
    (c j : ℕ) (hcard : 2 ^ G.r + Fintype.card C + 2 ≤ L.N)
    (h_step_34892 : ∀ l : Finset (Fin G.r) ⊕ C, L.x ≤ Sum.elim (aux_sym_6678 L.J (G.ℓ + 4 * L.x)) (fun _ => z) l)
    (hj : j + 1 ≤ n) (hn : 4 * n ≤ L.U) (hc : c + 7 * j + 10 ≤ L.U)
    (aux_sym_5952 : 6 * ((L.U : ℝ) ^ 15 * L.x) ≤ L.J) (hx : 0 ≤ L.x) (h_step_16923 : L.x ≤ (L.U : ℝ) ^ 15 * L.x)
    (hD : 0 ≤ D - j * (L.J - 5 * L.x)) (h_step_36136 : 4 * D ≤ L.U * L.J)
    (h0 : L.aux_sym_6479 (Sum.elim (aux_sym_6678 L.J (G.ℓ + 4 * L.x)) fun _ : C => z)
      (aux_sym_3491 (fun _ : Unit => auxDef_10582 G.s ∅) fun _ : Unit => ω)
      (Sum.elim (fun _ : Unit => j) fun _ : Unit => j + 1) D c) :
    ∀ k ≤ j, L.aux_sym_6479 (Sum.elim (aux_sym_6678 L.J (G.ℓ + 4 * L.x)) fun _ : C => z)
      (aux_sym_3491 (fun _ : Unit => auxDef_10582 G.s ∅) fun _ : Unit => ω)
      (Sum.elim (fun _ : Unit => j - k) fun _ : Unit => j + 1) (D - k * (L.J - 5 * L.x))
      (c + 7 * k) := by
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
    have h := h_step_20409 L hU hbase (Sum.elim (aux_sym_6678 L.J (G.ℓ + 4 * L.x)) fun _ : C => z)
      (aux_sym_3491 (fun _ : Unit => auxDef_10582 G.s ∅) fun _ : Unit => ω)
      (Sum.elim (fun _ : Unit => j - k) fun _ : Unit => j + 1) (.inl ()) 1 (L.J - 5 * L.x)
      (D - k * (L.J - 5 * L.x)) (c + 7 * k)
      ⟨by rw [h_step_31628]; omega, h_step_34892, by rintro (_ | _) <;> simp <;> omega,
        by simp [Fintype.sum_sum_type]; omega, by rw [abs_of_nonneg h_step_43015]; linarith, by omega⟩
      (by rw [h_step_31628]; omega) (by simp [Fintype.sum_sum_type]; omega) (by simp; omega)
      one_ne_zero h_step_28268 (by linarith) (by linarith) (fun N hN => ⟨Pi.single (.inl ∅) N,
        fun l => ?_, fun β => ?_⟩) (h_step_27153 (by omega))
    · have h_step_28212 : Function.update (Sum.elim (fun _ : Unit => j - k) fun _ : Unit => j + 1)
          (.inl ()) (Sum.elim (fun _ : Unit => j - k) (fun _ : Unit => j + 1) (.inl ()) - 1) =
          Sum.elim (fun _ : Unit => j - (k + 1)) fun _ : Unit => j + 1 := by
        funext β
        rcases β with ⟨⟩ | ⟨⟩
        · simp [Function.update]
          omega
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
    · rcases β with ⟨⟩ | ⟨⟩ <;>
        simp [aux_sym_198, aux_sym_3491, Pi.single_apply, auxDef_10582]

private theorem of_finset_card_lem_17 (h_step_46907 : matrixDetCardDef_6) {A : AuxStruct6} {n : ℕ} (L : aux_sym_1884 A n)
    (hU : L.AuxNs220) {H T : ℝ} (G : NumberFieldExpStruct A.F n (L.U ^ 13) H T) {C : Type} [Fintype C]
    [DecidableEq C] (ω : C → A.AuxStruct4) (z D : ℝ) (c j : ℕ) (hcard : 2 ^ G.r + Fintype.card C ≤ L.N)
    (h_step_34892 : ∀ l : Finset (Fin G.r) ⊕ C, L.x ≤ Sum.elim (aux_sym_6678 L.J (G.ℓ + 4 * L.x)) (fun _ => z) l)
    (hj : j + 1 ≤ n) (hn : 2 * n ≤ L.U)
    (h0 : L.aux_sym_6479 (Sum.elim (aux_sym_6678 L.J (G.ℓ + 4 * L.x)) fun _ : C => z)
      (aux_sym_3491 (fun _ : Unit => auxDef_10582 G.s ∅) fun _ : Unit => ω)
      (Sum.elim (fun _ : Unit => j - j) fun _ : Unit => j + 1) D c) :
    L.aux_sym_6479 (fun _ : C => z) (fun _ : Unit => ω) (fun _ => j + 1) D (c + 1) := by
  have h_step_31628 : Fintype.card (Finset (Fin G.r) ⊕ C) = 2 ^ G.r + Fintype.card C := by
    simp [Fintype.card_sum, Fintype.card_finset]
  have aux_sym_10077 := ((h_step_46907 L hU _ _ _ _ _).2 h0).2.2.2.1 (τ := Unit) Sum.inr Sum.inr_injective (by
    rintro (⟨⟩ | ⟨⟩) h
    · simp
    · exact absurd ⟨(), rfl⟩ h)
  exact ((h_step_46907 L hU _ _ _ _ _).2 aux_sym_10077).2.2.2.2.1 (𝒜' := C) Sum.inr
    (fun _ : Unit => ω) Sum.inr_injective
    (by intro α v; simp [aux_sym_198, Fintype.sum_sum_type, aux_sym_3491])
    h_step_34892 (by rw [h_step_31628]; omega) (by intro; simp; omega) (by simp; omega)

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

theorem aux_lem_25093 : auxDef_9265 := by
  intro h_step_12882 h_step_32991 h_step_41465 h_step_53597 h_step_20409 h_step_16444 h_step_46907 A n L hU H T G c₀ h_step_12484 C _ _ ω z aux_sym_3753
    hω hcard hxz hzJ
  obtain ⟨h_step_655, hn1, h_step_25206, hUx, hJx, h_step_16751⟩ := aux_le_lem_3782 L hU
  have hx0 : 0 ≤ L.x := by linarith
  have hxU : L.x ≤ (L.U : ℝ) * L.x := by nlinarith
  have h_step_35628 : 0 ≤ L.J := by linarith
  have hκ : L.S.κ ≤ 2 / 5 * (L.S.lam : ℝ) ^ 2 := hU.lam.2.2
  have h_step_29554 : 0 ≤ aux_sym_9469 A.F := (h_step_12882 (1 : A.AuxStruct4) 1).2.2.2.2.2.2.2.1
  have h_step_28446 : 4 * H ≤ L.J := h_step_12484.size.1
  have aux_sym_4786 : 0 ≤ T := h_step_12484.size.2.1
  have aux_sym_4384 : 4 * ((n : ℝ) ^ 5 * logDef_110 A.F + aux_sym_9469 A.F + 2 * T) ≤ L.J :=
    h_step_12484.size.2.2.1
  have h_step_17771 : 0 ≤ (n : ℝ) ^ 5 * logDef_110 A.F := mul_nonneg (by positivity) h_step_12484.size.2.2.2
  have aux_sym_1930 : 0 < n := hU.aux_sym_9825.2.1
  have hr : 100 * (G.r + 1) ≤ L.U := by
    have h1 : G.r + 1 ≤ (G.r + 1) ^ n := Nat.le_self_pow (by omega) _
    have h2 : (G.r + 1) ^ n ≤ n ^ 2 * (c₀ + 1) * (G.r + 1) ^ n :=
      Nat.le_mul_of_pos_left _ (by positivity)
    have h3 := h_step_12484.count.2
    nlinarith
  have hrx : 100 * (((G.r : ℝ) + 1) * L.x) ≤ L.U * L.x := by
    have h1 : 100 * ((G.r : ℝ) + 1) ≤ L.U := by exact_mod_cast hr
    nlinarith
  have hℓ : 0 ≤ G.ℓ ∧ G.ℓ * G.r ≤ H := G.weight
  obtain ⟨M, hM⟩ : ∃ M, n * (c₀ + 1) * (G.r + 1) ^ n = M := ⟨_, rfl⟩
  have h_step_28705 : n ≤ M := by
    rw [← hM, mul_assoc]
    exact Nat.le_mul_of_pos_right _ (by positivity)
  have hMU : 100 * (n * M) ≤ L.U := by
    rw [← hM]
    linarith [h_step_12484.count.2]
  have h_step_13922 : 30 * n * (c₀ + 1) * (G.r + 1) ^ n = 30 * M := by rw [← hM]; ring
  have h_step_46467 : 12 * n * (c₀ + 1) * (G.r + 1) ^ n = 12 * M := by rw [← hM]; ring
  have h_step_31628 : Fintype.card (Finset (Fin G.r) ⊕ C) = 2 ^ G.r + Fintype.card C := by
    simp [Fintype.card_sum, Fintype.card_finset]
  have h_step_19653 : ∀ I : Finset (Fin G.r), (I.card : ℝ) ≤ G.r := fun I => by
    exact_mod_cast (by simpa using Finset.card_le_univ I)
  have h_step_37400 : ∀ I : Finset (Fin G.r), L.x ≤ aux_sym_6678 L.J (G.ℓ + 4 * L.x) I := by
    intro I
    have a1 := mul_le_mul_of_nonneg_left (h_step_19653 I) hℓ.1
    have a2 := mul_le_mul_of_nonneg_left (h_step_19653 I) hx0
    unfold aux_sym_6678
    nlinarith
  have h_step_34892 : ∀ l : Finset (Fin G.r) ⊕ C,
      L.x ≤ Sum.elim (aux_sym_6678 L.J (G.ℓ + 4 * L.x)) (fun _ : C => z) l := by
    rintro (I | b)
    exacts [h_step_37400 I, hxz]
  have h_step_28268 : aux_sym_2211 (1 : A.AuxStruct4) ≤ L.J := by
    have h1 := (h_step_12882 (1 : A.AuxStruct4) 1).2.2.2.2.2.2.1 1 0 le_rfl (by simp)
    simp only [Int.cast_one] at h1
    linarith
  rw [h_step_13922]
  intro j
  induction j with
  | zero =>
    intro _
    have h0 := (h_step_46907 L hU (fun _ : C => z) (fun _ : Unit => ω) 0 0 0).1
      (aux_lem_3370 ω aux_sym_3753)
    simp only [Nat.cast_zero, zero_mul]
    exact h0
  | succ j ih =>
    intro hj
    have h_step_35353 : (j : ℝ) + 1 ≤ n := by exact_mod_cast hj
    have hY := ih (by omega)
    rw [show j * (30 * M) = 30 * (j * M) by ring] at hY
    rw [show (j + 1) * (30 * M) = 30 * (j * M) + 30 * M by ring]
    have hX := h_step_16444 L hU G c₀ h_step_12484 (j + 1) hj
    rw [h_step_46467] at hX
    have h_step_27819 : j * M + M ≤ n * M := by
      have := Nat.mul_le_mul_right M hj
      linarith [Nat.succ_mul j M]
    set E := (n : ℝ) ^ 5 * logDef_110 A.F + aux_sym_9469 A.F + 2 * T with hE
    set h_step_31918 := L.J - z - aux_sym_9469 A.F - T - (4 * (G.r : ℝ) + 3) * L.x with h_step_16288
    have h_step_34314 : 0 ≤ (4 * (G.r : ℝ) + 3) * L.x := by positivity
    have h_step_3675 : L.U ^ 15 * L.x ≤ h_step_31918 := by linarith
    have h_step_3565 : h_step_31918 ≤ 2 * L.J := by linarith
    have h_step_21811 : H + z + (4 * (G.r : ℝ) + 3) * L.x ≤ L.J := by linarith
    have h_step_54861 := h_step_41465 L hU (aux_sym_6678 L.J (G.ℓ + 4 * L.x)) (fun _ : C => z)
      (fun _ : Unit => auxDef_10582 G.s ∅) (fun _ : Unit => ω) (fun _ : Unit => ()) (fun _ : Unit => ())
      h_step_31918 (by simp only [Fintype.card_finset, Fintype.card_fin]; omega) (by
        intro N hN b
        obtain ⟨c, hc, hwt⟩ := G.lift ((N : A.AuxStruct4) * ω b)
        refine ⟨c, fun I => ?_, fun α => ?_⟩
        · have hlh : aux_sym_2211 ((N : A.AuxStruct4) * ω b) ≤ h_step_31918 + aux_sym_9469 A.F := by
            have h1 := (h_step_12882 (N : A.AuxStruct4) (ω b)).2.2.1
            have h2 := (h_step_12882 (1 : A.AuxStruct4) 1).2.2.2.2.2.2.1 N h_step_31918 (by linarith [h_step_3675]) hN
            linarith [hω b]
          exact aux_le_lem_10105 (hwt I) ((exp_le_lem_274 _).trans (Real.exp_le_exp.mpr hlh)) h_step_16288 h_step_21811
            (by linarith) (h_step_19653 I)
        · have h1 : aux_sym_198 (fun _ : Unit => auxDef_10582 G.s ∅) α c = (N : A.AuxStruct4) * ω b := by
            rw [← hc]
            exact Finset.sum_congr rfl fun l _ => mul_comm _ _
          rw [h1]
          simp)
    have h_step_15334 := mul_le_mul_of_nonneg_right h_step_25206 h_step_35628
    have h_step_31989 := mul_le_mul_of_nonneg_right hn1 h_step_35628
    have h_step_36837 : 0 ≤ ((j + 1 : ℕ) : ℝ) * L.J + ((n : ℝ) ^ 5 * logDef_110 A.F + T) := by
      positivity
    have hDX : ((j + 1 : ℕ) : ℝ) * L.J + ((n : ℝ) ^ 5 * logDef_110 A.F + T) ≤
        n * L.J + L.J / 4 := by
      push_cast
      linarith [mul_le_mul_of_nonneg_right h_step_35353 h_step_35628]
    have h_step_18620 : z + E ≤ L.J / 2 := by linarith
    have h_step_11942 : 0 ≤ (j : ℝ) * (z + E) := mul_nonneg (by positivity) (by linarith)
    have h_step_3358 : (j : ℝ) * (z + E) ≤ n * (L.J / 2) :=
      mul_le_mul (by linarith) h_step_18620 (by linarith) (by linarith)
    have hDs : 4 * (((j + 1 : ℕ) : ℝ) * L.J + ((n : ℝ) ^ 5 * logDef_110 A.F + T) +
        (j : ℝ) * (z + E)) ≤ L.U * L.J := by
      linarith
    have hsum : L.aux_sym_6479 (Sum.elim (aux_sym_6678 L.J (G.ℓ + 4 * L.x)) fun _ : C => z)
        (aux_sym_3491 (fun _ : Unit => auxDef_10582 G.s ∅) fun _ : Unit => ω)
        (Sum.elim (fun _ : Unit => j + 1) fun _ : Unit => j)
        (((j + 1 : ℕ) : ℝ) * L.J + ((n : ℝ) ^ 5 * logDef_110 A.F + T) + (j : ℝ) * (z + E))
        (12 * M + 30 * (j * M) + 2) := by
      refine ((h_step_46907 L hU _ _ _ _ _).2 hX).2.2.2.2.2 _ _ _ _ _ ?_ hY
      refine ⟨?_, h_step_34892, ?_, ?_, ?_⟩
      · rw [h_step_31628]
        omega
      · refine ((h_step_32991 L.S (Sum.elim (fun _ : Unit => j + 1) fun _ : Unit => j)
          (by rintro (_ | _) <;> simp <;> omega)).2.1).trans ?_
        have h1 : (∑ α, (Sum.elim (fun _ : Unit => j + 1) (fun _ : Unit => j) α) : ℕ) ≤ L.U := by
          simp [Fintype.sum_sum_type]
          omega
        exact_mod_cast h1
      · have hΛ : 0 ≤ (L.S.lam : ℝ) ^ 2 * L.J := by positivity
        have hc : ((12 * M + 30 * (j * M) + 1 : ℕ) : ℝ) ≤ 3 / 10 * L.U := by
          have h2 : ((10 * (12 * M + 30 * (j * M) + 1) : ℕ) : ℝ) ≤ ((3 * L.U : ℕ) : ℝ) := by
            exact_mod_cast (by omega : 10 * (12 * M + 30 * (j * M) + 1) ≤ 3 * L.U)
          push_cast at h2 ⊢
          linarith
        have h_step_17515 : (0 : ℝ) < L.U := by linarith
        have hl : ((12 * M + 30 * (j * M) + 1 : ℕ) : ℝ) * L.aux_sym_7170 ≤
            3 / 10 * ((L.S.lam : ℝ) ^ 2 * L.J) := by
          unfold aux_sym_1884.aux_sym_7170
          calc _ ≤ 3 / 10 * L.U * ((L.S.lam : ℝ) ^ 2 * L.J / L.U) :=
                mul_le_mul_of_nonneg_right hc (by positivity)
            _ = _ := by field_simp
        have hk := mul_le_mul_of_nonneg_right hκ
          (add_nonneg h_step_36837 h_step_11942)
        have hk' := mul_le_mul_of_nonneg_left hDs (show 0 ≤ (L.S.lam : ℝ) ^ 2 by positivity)
        have aux_sym_8118 := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ L.U by linarith) hΛ
        unfold aux_sym_1884.top
        linarith
      · omega
    have h_step_9042 : 0 ≤ ((j + 1 : ℕ) : ℝ) * L.J + ((n : ℝ) ^ 5 * logDef_110 A.F + T) +
        (j : ℝ) * (z + E) := add_nonneg h_step_36837 h_step_11942
    have h_step_9445 := h_step_53597 L hU (Sum.elim (aux_sym_6678 L.J (G.ℓ + 4 * L.x)) fun _ : C => z)
      (aux_sym_3491 (fun _ : Unit => auxDef_10582 G.s ∅) fun _ : Unit => ω)
      (Sum.elim (fun _ : Unit => j + 1) fun _ : Unit => j) (.inl ()) (.inr ()) h_step_31918
      (((j + 1 : ℕ) : ℝ) * L.J + ((n : ℝ) ^ 5 * logDef_110 A.F + T) + (j : ℝ) * (z + E))
      (12 * M + 30 * (j * M) + 2) ⟨by rw [h_step_31628]; omega, h_step_34892,
      by rintro (_ | _) <;> simp <;> omega, by simp [Fintype.sum_sum_type]; omega,
      by rw [abs_of_nonneg h_step_9042]; exact hDs, by omega⟩ rfl h_step_54861 h_step_3675 h_step_3565 hsum
    have hswap : (Sum.elim (fun _ : Unit => j + 1) fun _ : Unit => j) ∘
        Equiv.swap (Sum.inl ()) (Sum.inr ()) = Sum.elim (fun _ : Unit => j) fun _ => j + 1 := by
      funext β
      rcases β with ⟨⟩ | ⟨⟩ <;> simp
    rw [hswap] at h_step_9445
    have h_step_17915 : ((j + 1 : ℕ) : ℝ) * L.J + ((n : ℝ) ^ 5 * logDef_110 A.F + T) +
        (j : ℝ) * (z + E) - h_step_31918 - j * (L.J - 5 * L.x) =
        ((j : ℝ) + 1) * (z + E) + (4 * (G.r : ℝ) + 3 + 5 * j) * L.x := by
      rw [h_step_16288, hE]
      push_cast
      ring
    have h_step_25807 : 0 ≤ ((j : ℝ) + 1) * (z + E) + (4 * (G.r : ℝ) + 3 + 5 * j) * L.x :=
      add_nonneg (mul_nonneg (by positivity) (by linarith)) (mul_nonneg (by positivity) hx0)
    have aux_sym_8976 := le_of_finset_card_lem_13 h_step_12882 h_step_20409 L hU G h_step_12484.base.1 ω z _ _ j (by omega) h_step_34892 hj
      (by omega) (by omega) (by linarith) hx0 (by linarith) (by rw [h_step_17915]; exact h_step_25807)
      (by linarith) h_step_9445 j le_rfl
    have h_step_18435 := of_finset_card_lem_17 h_step_46907 L hU G ω z _ _ j (by omega) h_step_34892 hj (by omega) aux_sym_8976
    have hsub := ((h_step_46907 L hU _ _ _ _ _).2 h_step_18435).2.1
    refine ((h_step_46907 L hU _ _ _ _ _).2 hsub).1 _ _ ?_ (by omega)
    have h_step_38790 : (4 * (G.r : ℝ) + 3 + 5 * j) * L.x ≤ (L.U : ℝ) ^ 30 * L.x := by
      have h1 : (L.U : ℝ) ≤ (L.U : ℝ) ^ 30 := le_self_pow₀ (by linarith) (by norm_num)
      have h2 : 4 * (G.r : ℝ) + 3 + 5 * j ≤ L.U := by
        have : 100 * ((G.r : ℝ) + 1) ≤ L.U := by exact_mod_cast hr
        linarith
      exact mul_le_mul_of_nonneg_right (h2.trans h1) hx0
    push_cast at h_step_17915 ⊢
    linarith

end aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
