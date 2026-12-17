import Proofs.General.AuxLemmas597

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
open aux_sym_4249 NumberField

variable {A : AuxStruct6} {n : ℕ} {L : aux_sym_1884 A n}

private theorem aux_le_lem_3161 (hN : L.AuxNs220) : 0 ≤ L.κ₁ ∧ L.κ₁ ≤ (L.S.lam : ℝ) ^ 2 / 2 := by
  have hU : (100 : ℝ) ≤ L.U := by exact_mod_cast hN.aux_sym_9825.1
  have hl : 0 ≤ (L.S.lam : ℝ) ^ 2 := by positivity
  have hk := hN.lam.2.2
  have h1 : (L.S.lam : ℝ) ^ 2 / L.U ≤ (L.S.lam : ℝ) ^ 2 / 100 :=
    div_le_div_of_nonneg_left hl (by norm_num) hU
  unfold aux_sym_1884.κ₁
  exact ⟨add_nonneg L.S.fld_2906 (by positivity), by linarith⟩

private theorem aux_le_lem_6712 (hN : L.AuxNs220) :
    0 ≤ L.h ∧ n * L.κ₁ * (3 * L.x + 1) ≤ L.h ∧ 2 * (n * L.κ₁ * (2 * L.J) + L.h) ≤ L.top := by
  obtain ⟨aux_sym_6142, aux_sym_6640⟩ := aux_le_lem_3161 hN
  have hU : (100 : ℝ) ≤ L.U := by exact_mod_cast hN.aux_sym_9825.1
  have hn : (10 : ℝ) * n ≤ L.U := by exact_mod_cast hN.aux_sym_9825.2.2
  have hx : (L.U : ℝ) ≤ L.x := hN.size.2.2.2
  have hH : 1 ≤ L.H := hN.size.2.2.1
  have aux_sym_8118 : (1 : ℝ) ≤ L.U := by linarith
  have hl : 0 ≤ (L.S.lam : ℝ) ^ 2 := by positivity
  have h_step_832 : (0 : ℝ) < (L.U : ℝ) ^ 3 := by positivity
  have hxJ : (L.U : ℝ) ^ 4 * L.x ≤ L.J :=
    calc (L.U : ℝ) ^ 4 * L.x ≤ (L.U : ℝ) ^ 36 * (L.H + L.x) :=
          mul_le_mul (pow_le_pow_right₀ aux_sym_8118 (by norm_num)) (by linarith) (by linarith)
            (by positivity)
      _ ≤ L.J := hN.size.1
  have aux_sym_5952 : 0 ≤ L.J := le_trans (mul_nonneg (by positivity) (by linarith)) hxJ
  have hx0 : 0 ≤ L.x := by linarith
  have aux_sym_8602 : 0 ≤ L.h := by
    unfold aux_sym_1884.h
    exact div_nonneg (mul_nonneg hl aux_sym_5952) (by positivity)
  refine ⟨aux_sym_8602, ?_, ?_⟩
  · unfold aux_sym_1884.h
    rw [le_div_iff₀ h_step_832]
    calc n * L.κ₁ * (3 * L.x + 1) * (L.U : ℝ) ^ 3
        ≤ (L.U / 10) * ((L.S.lam : ℝ) ^ 2 / 2) * (4 * L.x) * (L.U : ℝ) ^ 3 := by
          gcongr <;> linarith
      _ = (L.S.lam : ℝ) ^ 2 * ((L.U : ℝ) ^ 4 * L.x) / 5 := by ring
      _ ≤ (L.S.lam : ℝ) ^ 2 * ((L.U : ℝ) ^ 4 * L.x) :=
          div_le_self (mul_nonneg hl (mul_nonneg (by positivity) hx0)) (by norm_num)
      _ ≤ (L.S.lam : ℝ) ^ 2 * L.J := mul_le_mul_of_nonneg_left hxJ hl
  · have h_step_23650 : L.h ≤ (L.S.lam : ℝ) ^ 2 * L.J := by
      unfold aux_sym_1884.h
      exact div_le_self (by positivity) (one_le_pow₀ aux_sym_8118)
    have h2 : n * L.κ₁ * (2 * L.J) ≤ L.U * (L.S.lam : ℝ) ^ 2 * L.J / 10 :=
      calc n * L.κ₁ * (2 * L.J) ≤ (L.U / 10) * ((L.S.lam : ℝ) ^ 2 / 2) * (2 * L.J) := by
            gcongr
            linarith
        _ = L.U * (L.S.lam : ℝ) ^ 2 * L.J / 10 := by ring
    have h3 : 0 ≤ (L.S.lam : ℝ) ^ 2 * L.J * (4 / 5 * L.U - 2) :=
      mul_nonneg (mul_nonneg hl aux_sym_5952) (by linarith)
    unfold aux_sym_1884.top
    nlinarith

private theorem exp_log_le_lem_123 {z : ℝ} (hz : 0 ≤ z) :
    1 ≤ aux_sym_1884.aux_sym_199 z ∧ Real.log (aux_sym_1884.aux_sym_199 z) ≤ z / 2 ∧
      z / 2 ≤ Real.log (aux_sym_1884.aux_sym_199 z) + 1 ∧ 0 ≤ Real.log (aux_sym_1884.aux_sym_199 z) ∧
      (aux_sym_1884.aux_sym_199 z : ℝ) ≤ Real.exp (z / 2) := by
  have hy : (1 : ℝ) ≤ Real.exp (z / 2) := Real.one_le_exp (by linarith)
  have hu : 1 ≤ aux_sym_1884.aux_sym_199 z := Nat.le_floor (by simpa using hy)
  have hu' : (1 : ℝ) ≤ aux_sym_1884.aux_sym_199 z := by exact_mod_cast hu
  have hle : (aux_sym_1884.aux_sym_199 z : ℝ) ≤ Real.exp (z / 2) := Nat.floor_le (Real.exp_pos _).le
  have hlt : Real.exp (z / 2) < aux_sym_1884.aux_sym_199 z + 1 := Nat.lt_floor_add_one _
  refine ⟨hu, ?_, ?_, Real.log_nonneg hu', hle⟩
  · calc Real.log (aux_sym_1884.aux_sym_199 z) ≤ Real.log (Real.exp (z / 2)) :=
          Real.log_le_log (by linarith) hle
      _ = z / 2 := Real.log_exp _
  · have h2 : Real.exp (z / 2) ≤ 2 * aux_sym_1884.aux_sym_199 z := by linarith
    have h3 := Real.log_le_log (Real.exp_pos _) h2
    rw [Real.log_exp, Real.log_mul (by norm_num) (by positivity)] at h3
    linarith [Real.log_two_lt_d9]

private theorem aux_lem_18855 (P : A.aux_sym_7730) : AuxNs6901 P (fun _ _ : Unit => (1 : A.AuxStruct4)) := by
  unfold AuxNs6901 AuxNs564
  rw [linearIndependent_unique_iff]
  intro h
  have := congrFun h ()
  simp at this

private theorem aux_lem_15846 (hN : L.AuxNs220) {𝒜 σ : Type} [Fintype 𝒜] [Fintype σ]
    (z : 𝒜 → ℝ) (a : σ × Fin n → ℝ≥0) (D : ℝ) (c : ℕ) (hcard : Fintype.card 𝒜 ≤ L.N)
    (h_step_34892 : ∀ α, L.x ≤ z α) (ha : ∀ q, a q ≤ 1) (hσ : Fintype.card σ ≤ 2) (hD : 2 * D ≤ L.top)
    (hc : c ≤ L.U) : L.AuxNs149 z a D c := by
  have hn : (10 : ℝ) * n ≤ L.U := by exact_mod_cast hN.aux_sym_9825.2.2
  have hσ' : (Fintype.card σ : ℝ) ≤ 2 := by exact_mod_cast hσ
  refine ⟨hcard, h_step_34892, ?_, hD, hc⟩
  calc ∑ q, (a q : ℝ) ≤ ∑ _q : σ × Fin n, (1 : ℝ) :=
        Finset.sum_le_sum fun q _ => by exact_mod_cast ha q
    _ = Fintype.card σ * n := by simp [Fintype.card_prod]
    _ ≤ 2 * n := by gcongr
    _ ≤ L.U := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

private theorem aux_le_lem_6756 {j : Fin n} (q : Bool × Fin n) : nnrealDef_161 j q ≤ 1 := by
  unfold nnrealDef_161
  split_ifs <;> simp

private theorem aux_le_lem_7615 {κ x z l h N top J j : ℝ} (hk : 0 ≤ κ) (hj : 0 ≤ j) (h_step_29609 : j + 1 ≤ N)
    (hx : 0 ≤ x) (hl₁ : l ≤ z / 2) (hl₂ : z / 2 ≤ l + 1) (hz : 0 ≤ z) (hzJ : z ≤ 2 * J)
    (hh : N * κ * (3 * x + 1) ≤ h) (htop : 2 * (N * κ * (2 * J) + h) ≤ top) :
    (j + 1) * κ * (z / 2 + 3 * x) + j * κ * (z - l) + κ * l ≤ (j + 1) * κ * z + h ∧
      2 * ((j + 1) * κ * (z / 2 + 3 * x) + j * κ * (z - l) + κ * l) ≤ top := by
  have ht : -j ≤ (1 - j) * (z / 2 - l) := by
    nlinarith [mul_nonneg hj (show 0 ≤ 1 - (z / 2 - l) by linarith)]
  have h4 : κ * ((j + 1) * (3 * x + 1)) ≤ N * κ * (3 * x + 1) := by
    have := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right h_step_29609 (by linarith : (0 : ℝ) ≤ 3 * x + 1)) hk
    linarith
  have h5 := mul_le_mul_of_nonneg_left (show -j - 3 * x * (j + 1) ≤
    (1 - j) * (z / 2 - l) - 3 * x * (j + 1) by linarith) hk
  have aux_sym_10106 : (j + 1) * κ * z ≤ N * κ * (2 * J) := by
    have := mul_le_mul h_step_29609 hzJ hz (by linarith)
    nlinarith
  constructor <;> nlinarith

private theorem aux_lem_1024 (h_step_46907 : AuxNs5493) (h_step_5812 : AuxNs5013) (hN : L.AuxNs220) {𝒜 : Type}
    [Fintype 𝒜] [DecidableEq 𝒜] (aux_sym_10236 h_step_51291 : 𝒜 → ℝ) (w : 𝒜 → A.AuxStruct4) (j : Fin n) (D D' : ℝ) (c c' : ℕ)
    (hD : 0 ≤ D) (hD' : 0 ≤ D') (h_step_6258 : L.AuxNs149 (Sum.elim aux_sym_10236 h_step_51291) (aux_sym_3343 (Pi.single ((), j) 1)
      fun q : Unit × Fin n => if (q.2 : ℕ) + 1 = j then 1 else 0) (D + D') (c + c'))
    (hX : L.Lift aux_sym_10236 (fun _ : Unit => w) (Pi.single ((), j) 1) D c)
    (hY : L.Lift h_step_51291 (fun _ : Unit => w) (fun q => if (q.2 : ℕ) + 1 = j then 1 else 0) D' c') :
    L.Lift (Sum.elim aux_sym_10236 h_step_51291) (fun b => cond b (Sum.elim 0 w) (Sum.elim w 0)) (nnrealDef_161 j)
      (D + D') (c + c' + 1) := by
  have hS := h_step_5812 L hN aux_sym_10236 h_step_51291 (fun _ : Unit => w) (fun _ : Unit => w) _ _ D D' c c' hD hD' h_step_6258 hX hY
  have h1 := (((h_step_46907 L hN).2 (Sum.elim aux_sym_10236 h_step_51291) _).2 _ _ _ hS).2.1
    (fun b : Bool => cond b (Sum.inr ()) (Sum.inl ()))
    (by intro a b h; cases a <;> cases b <;> simp_all)
    (by rintro ⟨(⟨⟩ | ⟨⟩), k⟩ h; exacts [(h ⟨false, rfl⟩).elim, (h ⟨true, rfl⟩).elim])
  convert h1 using 1
  · funext b l
    cases b <;> cases l <;> rfl
  · funext ⟨b, k⟩
    cases b <;> simp [aux_sym_3343, nnrealDef_161, Pi.single_apply]

private theorem of_exp_lem_24 (h_step_46907 : AuxNs5493) (h_step_50656 : AuxNs3647) (hN : L.AuxNs220)
    {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] (aux_sym_10236 h_step_51291 : 𝒜 → ℝ) (w : 𝒜 → A.AuxStruct4) (i₀ : 𝒜)
    (hw : w i₀ = 1) (j : Fin n) (u : ℕ) (D : ℝ) (c : ℕ) (h_step_6258 : L.AuxNs149 (Sum.elim aux_sym_10236 h_step_51291)
      (fun q : (Unit ⊕ Unit) × Fin n =>
        nnrealDef_161 j (Sum.elim (fun _ => false) (fun _ => true) q.1, q.2)) D c)
    (hX : (u : ℝ) * Real.exp (3 * L.x) ≤ Real.exp (aux_sym_10236 i₀))
    (hY : Real.exp (3 * L.x) ≤ Real.exp (h_step_51291 i₀))
    (h : L.Lift (Sum.elim aux_sym_10236 h_step_51291)
      (fun b => cond b (Sum.elim 0 w) (Sum.elim w fun l => (u : A.AuxStruct4) * w l)) (nnrealDef_161 j) D c) :
    L.Lift (Sum.elim aux_sym_10236 h_step_51291) (fun _ : Unit => Sum.elim w fun l => (u : A.AuxStruct4) * w l)
      (fun q => nnrealDef_161 j (false, q.2)) D (c + 1) := by
  have h1 := (((h_step_46907 L hN).2 (Sum.elim aux_sym_10236 h_step_51291) _).2 _ _ _ h).2.1
    (Sum.elim (fun _ => false) (fun _ => true) : Unit ⊕ Unit → Bool)
    (by rintro (⟨⟩ | ⟨⟩) (⟨⟩ | ⟨⟩) h <;> simp_all)
    (by rintro ⟨b, k⟩ h; cases b; exacts [(h ⟨.inl (), rfl⟩).elim, (h ⟨.inr (), rfl⟩).elim])
  have e1 : ((fun b => cond b (Sum.elim (0 : 𝒜 → A.AuxStruct4) w) (Sum.elim w fun l => (u : A.AuxStruct4) * w l)) ∘
      (Sum.elim (fun _ => false) (fun _ => true) : Unit ⊕ Unit → Bool)) =
      Sum.elim (fun _ : Unit => Sum.elim w fun l => (u : A.AuxStruct4) * w l)
        (fun _ : Unit => Sum.elim (0 : 𝒜 → A.AuxStruct4) w) := by
    funext q
    rcases q with ⟨⟩ | ⟨⟩ <;> rfl
  rw [e1] at h1
  have aux_sym_6395 : (Matrix.of fun β β' : Unit => aux_sym_198 (fun _ : Unit => Sum.elim (0 : 𝒜 → A.AuxStruct4) w) β
      (Sum.elim (Pi.single i₀ (-(u : ℤ))) (Pi.single i₀ 1))).det = 1 := by
    rw [Matrix.det_unique]
    simp [aux_sym_198, Fintype.sum_sum_type, Pi.single_apply, hw]
  refine h_step_50656 L hN (Sum.elim aux_sym_10236 h_step_51291) (fun _ : Unit => Sum.elim w fun l => (u : A.AuxStruct4) * w l)
    (fun _ : Unit => Sum.elim 0 w) (fun q : (Unit ⊕ Unit) × Fin n =>
      nnrealDef_161 j (Sum.elim (fun _ => false) (fun _ => true) q.1, q.2))
    (fun _ => Sum.elim (Pi.single i₀ (-(u : ℤ))) (Pi.single i₀ 1))
    D c h_step_6258 ?_ ?_ (by rw [aux_sym_6395]; exact one_ne_zero) ?_ ?_ h1
  · simpa using le_trans (by norm_num) hN.aux_sym_9825.1
  · intro α β
    simp [aux_sym_198, Fintype.sum_sum_type, Pi.single_apply, hw]
  · rw [aux_sym_6395]
    simp only [aux_sym_4393, aux_sym_17, map_one, Int.cast_one, abs_one, max_self, Real.log_one, zero_div]
    positivity
  · rintro - (l | l) <;> by_cases hl : l = i₀
    · subst hl
      simpa using hX
    · simp [hl, (Real.exp_pos _).le]
    · subst hl
      simpa using hY
    · simp [hl, (Real.exp_pos _).le]

theorem aux_lem_1833 : auxDef_1872 := by
  intro h_step_46907 h_step_5812 h_step_32439 h_step_50656 h_step_28313 A n L hN z j c c' hN2 hz hzJ hcc hX hY
  have hx : (100 : ℝ) ≤ L.x := le_trans (by exact_mod_cast hN.aux_sym_9825.1) hN.size.2.2.2
  have h_step_18726 : 0 ≤ z := by linarith
  obtain ⟨hu1, h_step_28785, h_step_29492, h_step_16254, h_step_12282⟩ := exp_log_le_lem_123 h_step_18726
  generalize aux_sym_1884.aux_sym_199 z = u at hY hu1 h_step_28785 h_step_29492 h_step_16254 h_step_12282
  obtain ⟨aux_sym_6142, -⟩ := aux_le_lem_3161 hN
  obtain ⟨aux_sym_8602, h_step_23650, h_step_269⟩ := aux_le_lem_6712 hN
  have hcard : Fintype.card (Unit ⊕ Unit) ≤ L.N := by simpa using hN2
  have hjn : ((j : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast j.isLt
  have hj0 : (0 : ℝ) ≤ (j : ℕ) := Nat.cast_nonneg _
  obtain ⟨h_step_7688, htop⟩ := aux_le_lem_7615 aux_sym_6142 hj0 hjn (by linarith) h_step_28785 h_step_29492 h_step_18726 hzJ h_step_23650 h_step_269
  have hD0 : 0 ≤ (((j : ℕ) : ℝ) + 1) * L.κ₁ * (z / 2 + 3 * L.x) := by positivity
  have h_step_485 : 0 ≤ ((j : ℕ) : ℝ) * L.κ₁ * (z - Real.log u) :=
    mul_nonneg (mul_nonneg hj0 aux_sym_6142) (by linarith)
  have hlk : 0 ≤ L.κ₁ * Real.log u := mul_nonneg aux_sym_6142 h_step_16254
  have h_step_5914 : L.Lift (fun _ : Unit => z - Real.log u) (fun _ _ : Unit => (1 : A.AuxStruct4))
      (fun q => if (q.2 : ℕ) + 1 = j then 1 else 0) (((j : ℕ) : ℝ) * L.κ₁ * (z - Real.log u))
      c' := by
    rcases Nat.eq_zero_or_pos (j : ℕ) with hj | hj
    · have h0 := ((h_step_46907 L hN).2 (fun _ : Unit => z - Real.log u)
        (fun _ _ : Unit => (1 : A.AuxStruct4))).1 aux_lem_18855
      have ha : (fun q : Unit × Fin n => if (q.2 : ℕ) + 1 = j then (1 : ℝ≥0) else 0) = 0 := by
        funext q
        simp [hj]
      rw [ha]
      refine (((h_step_46907 L hN).2 _ _).2 0 0 0 h0).1 _ c' ?_ (Nat.zero_le _)
      simp only [hj]
      push_cast
      nlinarith
    · obtain ⟨i, hi⟩ : ∃ i : Fin n, (i : ℕ) + 1 = j := ⟨⟨j - 1, by omega⟩, by simp; omega⟩
      have h1 := hY i hi
      convert h1 using 1
      · funext ⟨_, k⟩
        rw [← hi]
        simp [Pi.single_apply, Fin.ext_iff]
      · rw [← hi]
        push_cast
        ring
  have h_step_34892 : ∀ α, L.x ≤ Sum.elim (fun _ : Unit => z / 2 + 3 * L.x)
      (fun _ : Unit => z - Real.log u) α := by
    rintro (_ | _) <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> linarith
  have hB := aux_lem_1024 h_step_46907 h_step_5812 hN _ _ (fun _ : Unit => (1 : A.AuxStruct4)) j _ _ c c' hD0 h_step_485
    (aux_lem_15846 hN _ _ _ _ hcard h_step_34892 (by
      rintro ⟨(_ | _), k⟩ <;> simp only [aux_sym_3343, Pi.single_apply] <;> split_ifs <;> simp)
      (by simp) (by linarith) (by omega)) hX h_step_5914
  have h_step_54327 := h_step_32439 L hN _ _ (fun _ : Unit => (1 : A.AuxStruct4)) j u _ (c + c' + 1)
    (aux_lem_15846 hN _ _ _ _ hcard h_step_34892 aux_le_lem_6756 (by simp) (by linarith) (by omega))
    (fun _ => by linarith) (by omega) (by linarith) hB
  have h_step_51115 := of_exp_lem_24 h_step_46907 h_step_50656 hN _ _ (fun _ : Unit => (1 : A.AuxStruct4)) () rfl j u _
    (c + c' + 1 + 1) (aux_lem_15846 hN _ _ _ _ hcard h_step_34892 (fun q => aux_le_lem_6756 _) (by simp)
      (by linarith) (by omega))
    (calc (u : ℝ) * Real.exp (3 * L.x) ≤ Real.exp (z / 2) * Real.exp (3 * L.x) := by gcongr
      _ = Real.exp (z / 2 + 3 * L.x) := (Real.exp_add _ _).symm)
    (Real.exp_le_exp.2 (by linarith)) h_step_54327
  have h_step_32599 := h_step_28313 L hN (fun _ : Unit => z) _ (fun _ : Unit => (1 : A.AuxStruct4)) _ u _
    (c + c' + 1 + 1 + 1)
    (aux_lem_15846 hN _ _ _ _ hcard h_step_34892 (fun q => aux_le_lem_6756 _) (by simp) (by linarith) (by omega))
    (by omega) (fun _ => ⟨by linarith, by linarith⟩) h_step_51115
  have hfin := (((h_step_46907 L hN).2 _ _).2 _ _ _ h_step_32599).1 (((j : ℕ) + 1) * L.κ₁ * z) (c + c' + 5)
    (by push_cast; linarith) (by omega)
  convert hfin using 1
  funext ⟨_, k⟩
  simp [nnrealDef_161, Pi.single_apply]

end aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
