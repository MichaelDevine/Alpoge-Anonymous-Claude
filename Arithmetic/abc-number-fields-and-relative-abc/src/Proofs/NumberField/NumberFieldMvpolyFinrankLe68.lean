import Proofs.NumberField.NumberFieldPlaceMvpoly144

noncomputable section
namespace aux_sym_5167.AuxNs1036
open MvPolynomial NumberField Module aux_sym_5167.V aux_sym_5167.V.AuxNs391 aux_sym_5167.V.aux_sym_7037 aux_sym_349
open aux_sym_5167.aux_sym_10058 aux_sym_5167.AuxNs108
open aux_sym_4157 (ht)

variable {F : Type} [Field F] [NumberField F] {s r : ℕ}

private theorem aux_le_lem_10699 {a l : ℝ} (ha : 0 ≤ a) (hl : 0 < l) :
    a ≤ (⌈a / l⌉₊ : ℝ) * l ∧ (⌈a / l⌉₊ : ℝ) * l ≤ a + l := by
  have h1 := Nat.le_ceil (a / l)
  have h2 := Nat.ceil_lt_add_one (div_nonneg ha hl.le)
  constructor
  · calc a = a / l * l := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right h1 hl.le
  · calc (⌈a / l⌉₊ : ℝ) * l ≤ (a / l + 1) * l := mul_le_mul_of_nonneg_right h2.le hl.le
      _ = a + l := by field_simp

private theorem aux_le_lem_10084 (d : aux_sym_3910 F s r) (hx : 0 ≤ d.J / (10 * d.K * d.T)) :
    d.J / (10 * d.K * d.T) ≤ d.logDef_37 ∧ d.logDef_37 ≤ d.J / (10 * d.K * d.T) + 1 := by
  set x := d.J / (10 * d.K * d.T) with h_step_5469
  have hc : Real.exp x ≤ (⌈Real.exp x⌉₊ : ℝ) := Nat.le_ceil _
  have hc' : (⌈Real.exp x⌉₊ : ℝ) < Real.exp x + 1 := Nat.ceil_lt_add_one (Real.exp_pos x).le
  have he1 : 1 ≤ Real.exp x := Real.one_le_exp hx
  have aux_sym_5187 : (2 : ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ); linarith
  have aux_sym_10764 : Real.exp x + 1 ≤ Real.exp (x + 1) := by
    rw [Real.exp_add]; nlinarith
  have hpos : 0 < (⌈Real.exp x⌉₊ : ℝ) := lt_of_lt_of_le (Real.exp_pos x) hc
  unfold aux_sym_3910.logDef_37 aux_sym_3910.aux_sym_226
  rw [← h_step_5469]
  constructor
  · calc x = Real.log (Real.exp x) := (Real.log_exp x).symm
      _ ≤ _ := Real.log_le_log (Real.exp_pos x) hc
  · calc Real.log (⌈Real.exp x⌉₊ : ℝ) ≤ Real.log (Real.exp (x + 1)) :=
          Real.log_le_log hpos (hc'.le.trans aux_sym_10764)
      _ = x + 1 := Real.log_exp _

private def auxDef_1176 (d : aux_sym_3910 F s r) (n : ℕ) : ℝ := if h : n < s then d.L ⟨n, h⟩ else 0

private theorem finset_sum_lt_lem_17 (f : ℕ → ℝ) {m n : ℕ} (h : m ≤ n) :
    ∑ i : Fin n with i.val < m, f i = ∑ i ∈ Finset.range m, f i := by
  rw [Finset.sum_filter, Fin.sum_univ_eq_sum_range (fun i => if i < m then f i else 0) n,
    ← Finset.sum_filter]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

private theorem finset_sum_lt_lem_10 (d : aux_sym_3910 F s r) {j : ℕ} (hj : j ≤ s) :
    ∑ k : Fin s with k.val < j, d.L k = ∑ i ∈ Finset.range j, auxDef_1176 d i := by
  rw [← finset_sum_lt_lem_17 (auxDef_1176 d) hj]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [auxDef_1176, k.2]

private theorem log_le_lem_172 (d : aux_sym_3910 F s r) (hl : 0 < d.logDef_37) (hL : ∀ a, 0 < d.L a)
    {j : ℕ} (i : Fin (s + r)) (hij : i.val < j) (his : i.val < s) :
    d.L ⟨i, his⟩ + ((s + r) ^ 2 : ℕ) * Real.log 2 ≤ (d.size j i : ℝ) * d.logDef_37 ∧
      (d.size j i : ℝ) * d.logDef_37 ≤ d.L ⟨i, his⟩ +
          ((s + r) ^ 2 : ℕ) * Real.log 2 + d.logDef_37 := by
  have hN : 0 ≤ (((s + r) ^ 2 : ℕ) : ℝ) * Real.log 2 :=
    mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num))
  unfold aux_sym_3910.size
  rw [dite_eq_left ⟨hij, his⟩, max_eq_left (hL _).le]
  exact aux_le_lem_10699 (add_nonneg (hL _).le hN) hl

private theorem log_le_lem_375 (d : aux_sym_3910 F s r) (hl : 0 < d.logDef_37) {j : ℕ} (i : Fin (s + r))
    (hij : ¬ i.val < j) :
    ((s + r) ^ 2 : ℕ) * Real.log 2 ≤ (d.size j i : ℝ) * d.logDef_37 ∧
      (d.size j i : ℝ) * d.logDef_37 ≤ ((s + r) ^ 2 : ℕ) * Real.log 2 + d.logDef_37 := by
  have hN : 0 ≤ (((s + r) ^ 2 : ℕ) : ℝ) * Real.log 2 :=
    mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num))
  unfold aux_sym_3910.size
  rw [dite_eq_right (fun h => hij h.1)]
  exact aux_le_lem_10699 hN hl

private theorem aux_lem_23 (d : aux_sym_3910 F s r) (hl : 0 < d.logDef_37) (hL : ∀ a, 0 < d.L a)
    {j : ℕ} (hj : j ≤ s) (i : Fin (s + r)) :
    (d.size j i : ℝ) * d.logDef_37 ≤
      (if i.val < j then auxDef_1176 d i else 0) + (((s + r) ^ 2 : ℕ) * Real.log 2 + d.logDef_37) := by
  by_cases hij : i.val < j
  · have his : i.val < s := by omega
    have := (log_le_lem_172 d hl hL    i hij his).2
    simp only [ite_eq_left hij, auxDef_1176, dite_eq_left his]
    linarith
  · have := (log_le_lem_375 d hl i hij).2
    simp only [ite_eq_right hij]
    linarith

private theorem finset_card_le_lem (d : aux_sym_3910 F s r) (hmono : Monotone d.L) (c : ℝ) (m : Fin s)
    (h : c ≤ d.L m) : (Finset.univ.filter fun k : Fin s => d.L k < c).card ≤ m := by
  calc (Finset.univ.filter fun k : Fin s => d.L k < c).card ≤ (Finset.Iio m).card := by
        refine Finset.card_le_card fun k hk => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
        simp only [Finset.mem_Iio]
        by_contra aux_sym_9143
        exact absurd (h.trans (hmono (not_lt.mp aux_sym_9143))) (not_le.mpr hk)
    _ = m := Fin.card_Iio m

private theorem finset_card_le_lem_70 (d : aux_sym_3910 F s r) (hmono : Monotone d.L) (c : ℝ) (m : Fin s)
    (h : d.L m < c) : m.val + 1 ≤ (Finset.univ.filter fun k : Fin s => d.L k < c).card := by
  calc m.val + 1 = (Finset.Iic m).card := (Fin.card_Iic m).symm
    _ ≤ _ := by
        refine Finset.card_le_card fun k hk => ?_
        simp only [Finset.mem_Iic] at hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact lt_of_le_of_lt (hmono hk) h

private theorem aux_le_lem_4330 (d : aux_sym_3910 F s r) (hmono : Monotone d.L) (m : Fin s)
    (hm : d.first ≤ m) : 2 * d.K * d.J ≤ d.L m := by
  by_contra h
  have h1 := finset_card_le_lem_70 d hmono _ m (not_le.mp h)
  have h2 : (Finset.univ.filter fun k : Fin s => d.L k < 2 * d.K * d.J).card ≤ d.first :=
    le_max_right _ _
  omega

private theorem aux_sym_10712 (d : aux_sym_3910 F s r) (hmono : Monotone d.L) (m : Fin s)
    (hm : m.val < d.first) : d.L m < 2 * d.K * d.J ∨ m.val = 0 := by
  by_cases h : d.L m < 2 * d.K * d.J
  · exact Or.inl h
  · right
    have h1 := finset_card_le_lem d hmono _ m (not_lt.mp h)
    have h2 : d.first ≤ max 1 m.val := max_le_max le_rfl h1
    have h3 : m.val < max 1 m.val := lt_of_lt_of_le hm h2
    rcases le_total 1 m.val with h4 | h4
    · rw [max_eq_right h4] at h3; omega
    · omega

private theorem aux_le_lem_1852 (d : aux_sym_3910 F s r) (j : ℕ) : d.aux_sym_3781 (j + 1) ≤ d.aux_sym_3781 j := by
  conv_rhs => rw [aux_sym_3910.aux_sym_3781]
  split_ifs with h
  · rw [aux_sym_3910.aux_sym_3781, ite_eq_left (by omega)]
  · omega

private theorem aux_eq_lem_9430 (d : aux_sym_3910 F s r) {j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ s) :
    d.aux_sym_3781 (j - 1) = d.aux_sym_3781 j + (2 * d.aux_sym_3781 j + 1) * (j + 1) + 1 + 11 * (d.K + 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
  rw [Nat.add_sub_cancel, aux_sym_3910.aux_sym_3781, ite_eq_right (by omega)]

private theorem aux_le_lem_2916 (d : aux_sym_3910 F s r) (m : ℕ) : ∀ j, j + m = s →
    (j + 2).factorial * (d.aux_sym_3781 j + 6 * (d.K + 1)) ≤
      2 ^ m * (s + 2).factorial * (d.y + 6 * (d.K + 1)) := by
  induction m with
  | zero =>
    intro j hj
    subst hj
    have : d.aux_sym_3781 (j + 0) = d.y := by rw [aux_sym_3910.aux_sym_3781, ite_eq_left le_rfl]
    simp only [add_zero] at this ⊢
    rw [this]; simp
  | succ m ih =>
    intro j hj
    have h1 := ih (j + 1) (by omega)
    have h_step_45035 : d.aux_sym_3781 j = d.aux_sym_3781 (j + 1) + (2 * d.aux_sym_3781 (j + 1) + 1) * (j + 2) + 1 +
        11 * (d.K + 1) := by
      rw [aux_sym_3910.aux_sym_3781, ite_eq_right (by omega)]
    have hz : d.aux_sym_3781 j + 6 * (d.K + 1) ≤ 2 * (j + 3) * (d.aux_sym_3781 (j + 1) + 6 * (d.K + 1)) := by
      rw [h_step_45035]; nlinarith
    have hf : (j + 1 + 2).factorial = (j + 3) * (j + 2).factorial := by
      rw [show j + 1 + 2 = (j + 2) + 1 by ring, Nat.factorial_succ]
    calc (j + 2).factorial * (d.aux_sym_3781 j + 6 * (d.K + 1))
        ≤ (j + 2).factorial * (2 * (j + 3) * (d.aux_sym_3781 (j + 1) + 6 * (d.K + 1))) :=
          Nat.mul_le_mul_left _ hz
      _ = 2 * ((j + 1 + 2).factorial * (d.aux_sym_3781 (j + 1) + 6 * (d.K + 1))) := by rw [hf]; ring
      _ ≤ 2 * (2 ^ m * (s + 2).factorial * (d.y + 6 * (d.K + 1))) := Nat.mul_le_mul_left _ h1
      _ = 2 ^ (m + 1) * (s + 2).factorial * (d.y + 6 * (d.K + 1)) := by ring

private theorem aux_le_lem_3856 (d : aux_sym_3910 F s r) {j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ s) :
    6 * (d.aux_sym_3781 j + 6 * (d.K + 1)) ≤ 2 ^ s * (s + 2).factorial * (d.y + 6 * (d.K + 1)) := by
  have h := aux_le_lem_2916 d (s - j) j (by omega)
  have hf : 6 ≤ (j + 2).factorial := by
    calc 6 = (1 + 2).factorial := by decide
      _ ≤ _ := Nat.factorial_le (by omega)
  have hp : 2 ^ (s - j) ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) (by omega)
  calc 6 * (d.aux_sym_3781 j + 6 * (d.K + 1)) ≤ (j + 2).factorial * (d.aux_sym_3781 j + 6 * (d.K + 1)) :=
        Nat.mul_le_mul_right _ hf
    _ ≤ _ := h
    _ ≤ _ := by gcongr

private theorem le_of_number_field_lem_100 (F : Type) [Field F] [NumberField F] : 0 ≤ aux_sym_7889 F := by
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hD : (1 : ℤ) ≤ |discr F| := Int.one_le_abs (discr_ne_zero F)
  have hD' : (1 : ℝ) ≤ |(discr F : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast hD
  have h1 : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg hd
  have h2 : 0 ≤ numberFieldFinrankLogDef_102 F := div_nonneg (Real.log_nonneg hD') (by positivity)
  unfold aux_sym_7889
  positivity

private theorem aux_le_lem_2100 {γ : Type} [Fintype γ] (c : γ → F) : 1 ≤ aux_decl_136 c := by
  have h : 0 ≤ ∑ k, ht (c k) := Finset.sum_nonneg fun k _ =>
    div_nonneg (Height.zero_le_logHeight₁ (c k)) (Nat.cast_nonneg _)
  unfold aux_decl_136
  linarith

private theorem aux_le_lem_9904 (hF : auxDef_8382) (g : ℕ) : 1000 * (g + 1) ^ 6 ≤ aux_sym_217 0 2 g := by
  have h := ((hF 0).2.2 (aux_sym_6031 0) (hF 0).1).1 1 (9 ^ 2) g g (by norm_num) le_rfl
  rw [Function.iterate_one] at h
  refine le_trans ?_ h
  have h1 : (g + 1) ^ 6 ≤ (g + 2) ^ 6 := Nat.pow_le_pow_left (by omega) 6
  have h2 : 1000 ≤ (g + 2) ^ 94 :=
    calc 1000 ≤ 2 ^ 94 := by norm_num
      _ ≤ (g + 2) ^ 94 := Nat.pow_le_pow_left (by omega) 94
  calc 1000 * (g + 1) ^ 6 ≤ (g + 2) ^ 94 * (g + 2) ^ 6 := Nat.mul_le_mul h2 h1
    _ = aux_sym_6031 0 g := by simp only [aux_sym_6031]; ring

private theorem aux_le_lem_2834 {T y K J l N2 aux_sym_9563 n j aux_sym_7073 G P E c : ℝ} (hc : c = N2 + l)
    (hE : E = N2 + 2 * (n + 1) ^ 2 * aux_sym_7073) (hN2 : 0 ≤ N2) (h_step_17720 : N2 ≤ aux_sym_9563) (h_step_17229 : 0 ≤ l)
    (hl : 10 * K * T * l ≤ J + 10 * K * T) (hj : j ≤ K) (aux_sym_1930 : 0 ≤ n) (hn : n ≤ K)
    (hy : 2 * y + 1 ≤ T) (hT : 2 ≤ T) (hK : 1 ≤ K)
    (aux_sym_4595 : 3 * K * T * aux_sym_9563 + 3 * K * T + T * aux_sym_9563 ≤ 7 * P) (h_step_40036 : T * (n + 1) ^ 2 ≤ P)
    (hP : 1000 * P ≤ G) (h_step_48072 : G ≤ J) (h_step_2825 : G * aux_sym_7073 ≤ J) (hfe : 0 ≤ aux_sym_7073) :
    T * j * c + (2 * y + 1) * n * c + (j + n) * c + T * E ≤ J := by
  have hc0 : 0 ≤ c := by rw [hc]; linarith
  have hP0 : 0 ≤ P := le_trans (by positivity) h_step_40036
  have a1 : T * j ≤ T * K := mul_le_mul_of_nonneg_left hj (by linarith)
  have a2 : (2 * y + 1) * n ≤ T * K := mul_le_mul hy hn aux_sym_1930 (by linarith)
  have a3 : 0 ≤ K * (T - 2) := mul_nonneg (by linarith) (by linarith)
  have h_step_10688 : T * j + (2 * y + 1) * n + (j + n) ≤ 3 * K * T := by nlinarith
  have e0 : (T * j + (2 * y + 1) * n + (j + n)) * c ≤ 3 * K * T * c :=
    mul_le_mul_of_nonneg_right h_step_10688 hc0
  have e1 : K * T * N2 ≤ K * T * aux_sym_9563 := mul_le_mul_of_nonneg_left h_step_17720 (by positivity)
  have e2 : T * N2 ≤ T * aux_sym_9563 := mul_le_mul_of_nonneg_left h_step_17720 (by linarith)
  have aux_sym_7858 : T * (n + 1) ^ 2 * aux_sym_7073 ≤ P * aux_sym_7073 := mul_le_mul_of_nonneg_right h_step_40036 hfe
  have aux_sym_755 : 1000 * P * aux_sym_7073 ≤ G * aux_sym_7073 := mul_le_mul_of_nonneg_right hP hfe
  subst hc hE
  nlinarith

private theorem aux_le_lem_2238 {T y D K J R Γ SL U Q aux_sym_9930 E c n j aux_sym_8736 aux_sym_998 : ℝ}
    (hΓ : R + SL + U - E ≤ Γ) (h_step_12408 : 0 ≤ R) (hR : R ≤ 2 * K * J) (h_step_9496 : 2 * K * J ≤ aux_sym_8736)
    (aux_sym_9614 : SL ≤ j * aux_sym_8736) (hQ : Q ≤ SL + j * c) (hU : U ≤ n * c) (h_step_388 : aux_sym_9930 ≤ Q + U)
    (h_step_5902 : aux_sym_8736 ≤ aux_sym_998) (h_step_24382 : D + 1 ≤ T) (hy0 : 0 ≤ y) (hM : 2 * y + 1 ≤ T) (hE : 0 ≤ E)
    (hj0 : 0 ≤ j) (hj : j ≤ K) (hK : 2 ≤ K)
    (hB : T * j * c + (2 * y + 1) * n * c + (j + n) * c + T * E ≤ J) (aux_sym_5952 : 0 ≤ J) :
    J ≤ (T - 2 * y - 1) * Γ - (D + 1) * R - 10 * (K + 1) ^ 2 * J -
      (T * (Q + U) + aux_sym_9930 + y * aux_sym_998 - (y + ((2 * y + 1) * (j + 1) + 1 + 11 * (K + 1))) * aux_sym_998) := by
  have h_step_8066 : 0 ≤ aux_sym_8736 := le_trans (by positivity) h_step_9496
  have p1 : (T - 2 * y - 1) * (R + SL + U - E) ≤ (T - 2 * y - 1) * Γ :=
    mul_le_mul_of_nonneg_left hΓ (by linarith)
  have p2 : T * Q ≤ T * (SL + j * c) := mul_le_mul_of_nonneg_left hQ (by linarith)
  have aux_sym_838 : (2 * y + 1) * U ≤ (2 * y + 1) * (n * c) := mul_le_mul_of_nonneg_left hU (by linarith)
  have aux_sym_2364 : 0 ≤ (2 * y + 1) * E := mul_nonneg (by linarith) hE
  have aux_sym_7726 : 0 ≤ (T - D - 1) * R := mul_nonneg (by linarith) h_step_12408
  have aux_sym_8279 : (2 * y + 1) * R ≤ (2 * y + 1) * aux_sym_8736 :=
      mul_le_mul_of_nonneg_left (hR.trans h_step_9496) (by linarith)
  have aux_sym_9678 : (2 * y + 2) * SL ≤ (2 * y + 2) * (j * aux_sym_8736) := mul_le_mul_of_nonneg_left aux_sym_9614 (by linarith)
  have aux_sym_9482 : ((2 * y + 1) * (j + 1) + 1 + 11 * (K + 1)) * aux_sym_8736 ≤
      ((2 * y + 1) * (j + 1) + 1 + 11 * (K + 1)) * aux_sym_998 :=
          mul_le_mul_of_nonneg_left h_step_5902 (by positivity)
  have h_step_15049 : j * aux_sym_8736 ≤ K * aux_sym_8736 := mul_le_mul_of_nonneg_right hj h_step_8066
  have h_step_6081 : (K + 1) * (2 * K * J) ≤ (K + 1) * aux_sym_8736 := mul_le_mul_of_nonneg_left h_step_9496 (by linarith)
  have p11 : 0 ≤ (K ^ 2 - 4) * J := mul_nonneg (by nlinarith) aux_sym_5952
  linarith

private theorem aux_le_lem_4450 {y K Y : ℝ} (hy0 : 0 ≤ y) (hK : 2 ≤ K)
    (hY : 6 * (y + 6 * (K + 1)) ≤ Y) :
    y + 3 + (2 * y + 2) * K + 2 * K * (2 * y + 1) + 4 * K ^ 2 * (y + 1) + 10 * (K + 1) ^ 2 + 2 ≤
      20 * (K + 1) ^ 2 * Y := by
  have h1 : (K + 1) ^ 2 * (6 * (y + 6 * (K + 1))) ≤ (K + 1) ^ 2 * Y :=
    mul_le_mul_of_nonneg_left hY (by positivity)
  have h2 : 0 ≤ y * K := mul_nonneg hy0 (by linarith)
  have h3 : 0 ≤ y * K ^ 2 := mul_nonneg hy0 (by positivity)
  have h4 : 0 ≤ K ^ 3 := by positivity
  nlinarith

private theorem aux_le_lem_4909 {T y D K J R Γ SL U Q aux_sym_9930 E c n j h_step_43083 aux_sym_2105 k Z : ℝ}
    (hΓ : R + SL + U - E ≤ Γ) (h_step_12408 : 0 ≤ R) (hR : R ≤ 2 * K * J)
    (aux_sym_9614 : SL ≤ K * (h_step_43083 + 2 * K * J)) (hQ : Q ≤ SL + j * c) (hU : U ≤ n * c) (h_step_388 : aux_sym_9930 ≤ Q + U)
    (h_step_37854 : h_step_43083 ≤ aux_sym_2105) (h_step_14704 : J ≤ k * h_step_43083) (hk : 1 ≤ k) (h_step_35489 : k * Z ≤ T)
    (aux_sym_5944 : y + 3 + (2 * y + 2) * K + 2 * K * (2 * y + 1) + 4 * K ^ 2 * (y + 1) + 10 *
             (K + 1) ^ 2 + 2 ≤ Z)
    (h_step_24382 : D + 1 ≤ T) (hy0 : 0 ≤ y) (hE : 0 ≤ E) (hK : 2 ≤ K)
    (hB : T * j * c + (2 * y + 1) * n * c + (j + n) * c + T * E ≤ J) (aux_sym_5952 : 0 ≤ J) :
    J ≤ (T - 2 * y - 1) * Γ - (D + 1) * R - 10 * (K + 1) ^ 2 * J -
      (T * (Q + U) + aux_sym_9930 + (y + 3) * aux_sym_2105 - T * aux_sym_2105) := by
  set w := y + 3 + (2 * y + 2) * K with hw
  have hw0 : 0 ≤ w := by positivity
  have h_step_10824 : w ≤ Z := by nlinarith
  have h_step_1054 : 0 ≤ Z := hw0.trans h_step_10824
  have h_step_37116 : Z ≤ T := le_trans (le_mul_of_one_le_left h_step_1054 hk) h_step_35489
  have h_step_31895 : 0 ≤ h_step_43083 := by nlinarith
  have p1 : (T - 2 * y - 1) * (R + SL + U - E) ≤ (T - 2 * y - 1) * Γ :=
    mul_le_mul_of_nonneg_left hΓ (by nlinarith)
  have p2 : T * Q ≤ T * (SL + j * c) := mul_le_mul_of_nonneg_left hQ (by linarith)
  have aux_sym_838 : (2 * y + 1) * U ≤ (2 * y + 1) * (n * c) := mul_le_mul_of_nonneg_left hU (by linarith)
  have aux_sym_2364 : 0 ≤ (2 * y + 1) * E := mul_nonneg (by linarith) hE
  have aux_sym_7726 : 0 ≤ (T - D - 1) * R := mul_nonneg (by linarith) h_step_12408
  have aux_sym_8279 : (2 * y + 1) * R ≤ (2 * y + 1) * (2 * K * J) :=
      mul_le_mul_of_nonneg_left hR (by linarith)
  have aux_sym_9678 : (2 * y + 2) * SL ≤ (2 * y + 2) * (K * (h_step_43083 + 2 * K * J)) :=
    mul_le_mul_of_nonneg_left aux_sym_9614 (by linarith)
  have aux_sym_9482 : (T - y - 3) * h_step_43083 ≤ (T - y - 3) * aux_sym_2105 := mul_le_mul_of_nonneg_left h_step_37854 (by nlinarith)
  have h_step_15049 : 0 ≤ (T - w - k * (Z - w)) * h_step_43083 := mul_nonneg (by nlinarith) h_step_31895
  have h_step_6081 : 0 ≤ (Z - w) * (k * h_step_43083 - J) := mul_nonneg (by linarith) (by linarith)
  have p11 : 0 ≤ (Z - (w + 2 * K * (2 * y + 1) + 4 * K ^ 2 * (y + 1) + 10 * (K + 1) ^ 2 + 2)) * J :=
    mul_nonneg (by linarith) aux_sym_5952
  nlinarith

theorem aux_lem_7344 : auxDef_14042 := by
  intro hF F _ _ s r φ _ d k θ g 𝓛 c V A S ch hP hC j hj R Γ h_step_12408 hR hΓ
  obtain ⟨hk, hs, hr, h_step_54576, h_step_24382, h_step_33947, hKW, -, h_step_36546, h_step_53399, -, -, h_step_40161, -, -, -, -, hMin, h_step_3617,
      -⟩ := hP
  have hmono : Monotone d.L := hMin.2.1
  have hK2 : 2 ≤ d.K := by omega
  have h_step_16155 : d.K ≤ g := by
    have : d.K + 1 ≤ (d.K + 1) ^ d.K := Nat.le_self_pow (by omega) _
    omega
  have h_step_7668 : d.T ≤ g := h_step_33947.trans h_step_53399
  have hjs : j.val ≤ s := Nat.lt_succ_iff.mp j.2
  have hj1 : 1 ≤ j.val := le_trans (le_max_left _ _) hj
  set Y := 2 ^ s * (s + 2).factorial * (d.y + 12 * (d.K + 1)) with hY
  have h_step_32427 : 6 * (d.aux_sym_3781 j + 6 * (d.K + 1)) ≤ Y := by
    refine (aux_le_lem_3856 d hj1 hjs).trans ?_
    rw [hY]; gcongr; omega
  have h_step_42868 : k * (20 * (d.K + 1) ^ 2 * Y) ≤ d.T := by
    calc k * (20 * (d.K + 1) ^ 2 * Y) = 20 * k * (d.K + 1) ^ 2 * Y := by ring
      _ ≤ d.T := h_step_36546
  have h_step_36932 : Y ≤ 20 * (d.K + 1) ^ 2 * Y := Nat.le_mul_of_pos_left _ (by positivity)
  have h_step_47764 : 20 * (d.K + 1) ^ 2 * Y ≤ d.T := le_trans (Nat.le_mul_of_pos_left _ hk) h_step_42868
  have h_step_26114 : 2 * d.aux_sym_3781 j + 1 ≤ d.T := by omega
  have hG := aux_le_lem_9904 hF g
  generalize aux_sym_217 0 2 g = aux_sym_9917 at hG h_step_40161
  have h_step_44704 : 1000 * ((g : ℝ) + 1) ^ 6 ≤ (aux_sym_9917 : ℝ) := by exact_mod_cast hG
  have h_step_10249 : (0 : ℝ) ≤ aux_sym_9917 := Nat.cast_nonneg _
  have hfe := le_of_number_field_lem_100 F
  have hh := aux_le_lem_2100 c
  have h_step_48072 : (aux_sym_9917 : ℝ) ≤ d.J := by nlinarith
  have h_step_2825 : (aux_sym_9917 : ℝ) * aux_sym_7889 F ≤ d.J := by nlinarith
  have h_step_15765 : 0 < d.J := lt_of_lt_of_le (lt_of_lt_of_le (by positivity) h_step_44704) h_step_48072
  have h_step_35928 : (0 : ℝ) < 10 * d.K * d.T := by
    have : 0 < d.T := by omega
    positivity
  have hx : 0 ≤ d.J / (10 * d.K * d.T) := (div_pos h_step_15765 h_step_35928).le
  obtain ⟨aux_sym_2961, aux_sym_7560⟩ := aux_le_lem_10084 d hx
  have h_step_21294 : 0 < d.logDef_37 := lt_of_lt_of_le (div_pos h_step_15765 h_step_35928) aux_sym_2961
  have hl : 10 * (d.K : ℝ) * d.T * d.logDef_37 ≤ d.J + 10 * d.K * d.T := by
    have := mul_le_mul_of_nonneg_left aux_sym_7560 h_step_35928.le
    rwa [mul_add, mul_div_cancel₀ _ h_step_35928.ne', mul_one] at this
  have h_step_17142 : (0 : ℝ) < k := by exact_mod_cast hk
  have h_step_28526 : ∀ a, d.J ≤ k * d.L a := fun a => by
    have := h_step_3617 a
    rw [div_lt_iff₀ h_step_17142] at this
    linarith
  have hL : ∀ a, 0 < d.L a := fun a => lt_trans (div_pos h_step_15765 h_step_17142) (h_step_3617 a)
  set l := d.logDef_37 with h_step_249
  set N2 : ℝ := (((s + r) ^ 2 : ℕ) : ℝ) * Real.log 2 with hN2
  set cc := N2 + l with hcc
  set SL := ∑ k : Fin s with k.val < j.val, d.L k with h_step_2983
  set Q := ∑ i : Fin (s + r) with i.val < j.val, (d.size j i : ℝ) * l with h_step_49587
  set U := ∑ i : Fin (s + r) with j.val ≤ i.val, (d.size j i : ℝ) * l with h_step_6651
  have hsum : ∑ i, (d.size j i : ℝ) * l = Q + U := by
    rw [h_step_49587, h_step_6651, ← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun i : Fin (s + r) => i.val < j.val)]
    simp only [not_lt]
  have h_step_6501 := finset_sum_lt_lem_10 d hjs
  have hQ : Q ≤ SL + j.val * cc := by
    calc Q ≤ ∑ i : Fin (s + r) with i.val < j.val,
          ((if i.val < j.val then auxDef_1176 d i else 0) + cc) :=
          Finset.sum_le_sum fun i _ => aux_lem_23 d h_step_21294 hL hjs i
      _ = ∑ n ∈ Finset.range j.val, ((if n < j.val then auxDef_1176 d n else 0) + cc) :=
          finset_sum_lt_lem_17 (fun n => (if n < j.val then auxDef_1176 d n else 0) + cc) (by omega)
      _ = SL + j.val * cc := by
          rw [Finset.sum_add_distrib, h_step_2983, h_step_6501, Finset.sum_const, Finset.card_range,
              nsmul_eq_mul]
          congr 1
          exact Finset.sum_congr rfl fun n hn => ite_eq_left (Finset.mem_range.mp hn)
  have hU : U ≤ ((s + r : ℕ) : ℝ) * cc := by
    calc U ≤ (Finset.univ.filter fun i : Fin (s + r) => j.val ≤ i.val).card • cc :=
          Finset.sum_le_card_nsmul _ _ _ fun i hi =>
            (log_le_lem_375 d h_step_21294 i (not_lt.mpr (Finset.mem_filter.mp hi).2)).2
      _ ≤ ((s + r : ℕ) : ℝ) * cc := by
          rw [nsmul_eq_mul]
          have hc0 : 0 ≤ cc := by positivity
          have : ((Finset.univ.filter fun i : Fin (s + r) => j.val ≤ i.val).card : ℝ) ≤
              (s + r : ℕ) := by
            exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)
          exact mul_le_mul_of_nonneg_right this hc0
  have h_step_388 : ((Finset.univ.sup (d.size j) : ℕ) : ℝ) * l ≤ Q + U := by
    rw [← hsum, ← Finset.sum_mul]
    refine mul_le_mul_of_nonneg_right ?_ h_step_21294.le
    exact_mod_cast Finset.sup_le fun i _ =>
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have h_step_12271 : ∀ i, d.size j i ≤ ∑ i, d.size j i := fun i =>
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have hB : d.T * (j.val : ℝ) * cc + (2 * (d.aux_sym_3781 j : ℝ) + 1) * ((s + r : ℕ) : ℝ) * cc +
      ((j.val : ℝ) + ((s + r : ℕ) : ℝ)) * cc +
      d.T * (N2 + 2 * (((s + r : ℕ) : ℝ) + 1) ^ 2 * aux_sym_7889 F) ≤ d.J := by
    have h_step_17720 : N2 ≤ (((s + r) ^ 2 : ℕ) : ℝ) :=
      mul_le_of_le_one_right (Nat.cast_nonneg _) (by
        have := Real.log_two_lt_d9; linarith)
    have aux_sym_8570 : d.K ≤ g + 1 := by omega
    have aux_sym_7642 : d.T ≤ g + 1 := by omega
    have h_step_55516 : s + r ≤ g + 1 := by omega
    have h_step_31310 : s + r + 1 ≤ g + 1 := by omega
    have aux_sym_4595 : 3 * d.K * d.T * (s + r) ^ 2 + 3 * d.K * d.T + d.T * (s + r) ^ 2 ≤
        7 * (g + 1) ^ 6 := by
      have h1 : d.K * d.T * (s + r) ^ 2 ≤ (g + 1) ^ 6 := by
        calc d.K * d.T * (s + r) ^ 2 ≤ (g + 1) * (g + 1) * (g + 1) ^ 2 :=
              Nat.mul_le_mul (Nat.mul_le_mul aux_sym_8570 aux_sym_7642) (Nat.pow_le_pow_left h_step_55516 2)
          _ ≤ (g + 1) ^ 6 := by rw [← pow_two, ← pow_add]; exact Nat.pow_le_pow_right (by omega)
                                  (by norm_num)
      have h2 : d.K * d.T ≤ (g + 1) ^ 6 := by
        calc d.K * d.T ≤ (g + 1) * (g + 1) := Nat.mul_le_mul aux_sym_8570 aux_sym_7642
          _ ≤ (g + 1) ^ 6 := by rw [← pow_two]; exact Nat.pow_le_pow_right (by omega) (by norm_num)
      have h3 : d.T * (s + r) ^ 2 ≤ (g + 1) ^ 6 := by
        calc d.T * (s + r) ^ 2 ≤ (g + 1) * (g + 1) ^ 2 :=
              Nat.mul_le_mul aux_sym_7642 (Nat.pow_le_pow_left h_step_55516 2)
          _ ≤ (g + 1) ^ 6 := by rw [← pow_succ']; exact Nat.pow_le_pow_right (by omega)
                                  (by norm_num)
      nlinarith
    have h_step_40036 : d.T * (s + r + 1) ^ 2 ≤ (g + 1) ^ 6 := by
      calc d.T * (s + r + 1) ^ 2 ≤ (g + 1) * (g + 1) ^ 2 :=
            Nat.mul_le_mul aux_sym_7642 (Nat.pow_le_pow_left h_step_31310 2)
        _ ≤ (g + 1) ^ 6 := by rw [← pow_succ']; exact Nat.pow_le_pow_right (by omega) (by norm_num)
    refine aux_le_lem_2834 (T := d.T) (y := d.aux_sym_3781 j) (K := d.K) (l := l)
        (aux_sym_9563 := (((s + r) ^ 2 : ℕ) : ℝ))
      (P := ((g : ℝ) + 1) ^ 6) (G := (aux_sym_9917 : ℝ)) rfl rfl (by positivity) h_step_17720 h_step_21294.le hl
      (by exact_mod_cast (le_trans hjs (by omega) : j.val ≤ d.K)) (by positivity)
      (by exact_mod_cast h_step_54576) (by exact_mod_cast h_step_26114) (by exact_mod_cast (by omega : 2 ≤ d.T))
      (by exact_mod_cast (by omega : 1 ≤ d.K)) ?_ ?_ h_step_44704 h_step_48072 h_step_2825 hfe
    · exact_mod_cast aux_sym_4595
    · exact_mod_cast h_step_40036
  have h_step_30509 : ((d.T - 2 * d.aux_sym_3781 j - 1 : ℕ) : ℝ) = d.T - 2 * d.aux_sym_3781 j - 1 := by
    rw [Nat.sub_sub, Nat.cast_sub h_step_26114]; push_cast; ring
  rw [h_step_30509]
  have h_step_21891 : (d.D : ℝ) + 1 ≤ d.T := by exact_mod_cast h_step_24382
  have hy0 : (0 : ℝ) ≤ d.aux_sym_3781 j := Nat.cast_nonneg _
  have h_step_4188 : 2 * (d.aux_sym_3781 j : ℝ) + 1 ≤ d.T := by exact_mod_cast h_step_26114
  have hE : 0 ≤ N2 + 2 * ((s : ℝ) + r + 1) ^ 2 * aux_sym_7889 F := by positivity
  have h_step_37367 : (2 : ℝ) ≤ d.K := by exact_mod_cast hK2
  have h_step_39851 : (j.val : ℝ) ≤ d.K := by exact_mod_cast (by omega : j.val ≤ d.K)
  have h_step_45970 : 0 ≤ (((s + r) ^ 2 : ℕ) : ℝ) * Real.log 2 := by positivity
  have hs0 : 0 < s + r := by omega
  push_cast at hU hB
  by_cases aux_sym_4852 : j.val = d.first
  ·
    have hb : d.T * d.auxDef_3880 j ≤ d.T * ∑ i, d.size j i + Finset.univ.sup (d.size j) +
        (d.aux_sym_3781 j + 3) * d.auxDef_3880 j := by
      have h1 : d.auxDef_3880 j ≤ ∑ i, d.size j i := by
        unfold aux_sym_3910.auxDef_3880; rw [dite_eq_left hs0]; exact h_step_12271 _
      exact (Nat.mul_le_mul_left d.T h1).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
    have aux_sym_5406 : (d.aux_decl_196 j : ℝ) * l = d.T * (Q + U) + ((Finset.univ.sup (d.size j) : ℕ) : ℝ) * l +
        (d.aux_sym_3781 j + 3) * ((d.auxDef_3880 j : ℝ) * l) - d.T * ((d.auxDef_3880 j : ℝ) * l) := by
      rw [aux_sym_3910.aux_decl_196, ite_eq_left aux_sym_4852, Nat.cast_sub hb]
      push_cast
      rw [← hsum, ← Finset.sum_mul]
      ring
    have h_step_37854 : d.L ⟨0, hs⟩ ≤ (d.auxDef_3880 j : ℝ) * l := by
      unfold aux_sym_3910.auxDef_3880; rw [dite_eq_left hs0]
      have h0 : d.L ⟨0, hs⟩ + (((s + r) ^ 2 : ℕ) : ℝ) * Real.log 2 ≤ (d.size j ⟨0, hs0⟩ : ℝ) * l :=
        (log_le_lem_172 d h_step_21294 hL (j := j.val) ⟨0, hs0⟩ (by show 0 < j.val; omega) hs).1
      linarith only [h0, h_step_45970]
    have aux_sym_9614 : SL ≤ d.K * (d.L ⟨0, hs⟩ + 2 * d.K * d.J) := by
      have h_step_14704 := hL ⟨0, hs⟩
      have h_step_24797 : 0 ≤ 2 * (d.K : ℝ) * d.J := by positivity
      rw [h_step_2983, h_step_6501]
      calc ∑ n ∈ Finset.range j.val, auxDef_1176 d n
          ≤ ∑ n ∈ Finset.range j.val, (d.L ⟨0, hs⟩ + 2 * d.K * d.J) := by
            refine Finset.sum_le_sum fun n hn => ?_
            have hnj := Finset.mem_range.mp hn
            have hns : n < s := by omega
            unfold auxDef_1176; rw [dite_eq_left hns]
            rcases aux_sym_10712 d hmono ⟨n, hns⟩ (by show n < d.first; omega) with h | h
            · linarith
            · have : (⟨n, hns⟩ : Fin s) = ⟨0, hs⟩ := Fin.ext h
              rw [this]; linarith
        _ = j.val * (d.L ⟨0, hs⟩ + 2 * d.K * d.J) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ d.K * (d.L ⟨0, hs⟩ + 2 * d.K * d.J) := mul_le_mul_of_nonneg_right h_step_39851 (by positivity)
    have aux_sym_6640 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have h_step_35489 : (k : ℝ) * (20 * ((d.K : ℝ) + 1) ^ 2 * (Y : ℝ)) ≤ d.T := by exact_mod_cast h_step_42868
    have h_step_52911 : 6 * ((d.aux_sym_3781 j : ℝ) + 6 * ((d.K : ℝ) + 1)) ≤ (Y : ℝ) := by exact_mod_cast h_step_32427
    have key := aux_le_lem_4909 hΓ h_step_12408 hR aux_sym_9614 hQ hU h_step_388 h_step_37854 (h_step_28526 _) aux_sym_6640 h_step_35489
      (aux_le_lem_4450 hy0 h_step_37367 h_step_52911) h_step_21891 hy0 hE h_step_37367 hB h_step_15765.le
    rw [← aux_sym_5406] at key
    exact key
  ·
    have hlt : d.first < j.val := lt_of_le_of_ne hj (Ne.symm aux_sym_4852)
    have hf1 : 1 ≤ d.first := le_max_left _ _
    have h_step_42644 : j.val - 1 < s + r := by omega
    have h_step_7869 : j.val - 1 < s := by omega
    have hlast : d.auxDef_12827 j = d.size j ⟨j.val - 1, h_step_42644⟩ := by
      unfold aux_sym_3910.auxDef_12827; rw [dite_eq_left h_step_42644]
    have aux_sym_5173 : 6 * (d.aux_sym_3781 (j.val - 1) + 6 * (d.K + 1)) ≤ Y := by
      refine (aux_le_lem_3856 d (by omega) (by omega)).trans ?_
      rw [hY]; gcongr; omega
    have aux_sym_4142 := aux_eq_lem_9430 d hj1 hjs
    have hb : d.aux_sym_3781 (j.val - 1) * d.auxDef_12827 j ≤ d.T * ∑ i, d.size j i +
        Finset.univ.sup (d.size j) + d.aux_sym_3781 j * d.auxDef_12827 j := by
      have h1 : d.aux_sym_3781 (j.val - 1) ≤ d.T := by omega
      have h2 : d.auxDef_12827 j ≤ ∑ i, d.size j i := by rw [hlast]; exact h_step_12271 _
      exact (Nat.mul_le_mul h1 h2).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
    have aux_sym_5406 : (d.aux_decl_196 j : ℝ) * l = d.T * (Q + U) + ((Finset.univ.sup (d.size j) : ℕ) : ℝ) * l +
        d.aux_sym_3781 j * ((d.auxDef_12827 j : ℝ) * l) - (d.aux_sym_3781 j +
            ((2 * d.aux_sym_3781 j + 1) * (j.val + 1) + 1 +
          11 * (d.K + 1))) * ((d.auxDef_12827 j : ℝ) * l) := by
      rw [aux_sym_3910.aux_decl_196, ite_eq_right aux_sym_4852, Nat.cast_sub hb, aux_sym_4142]
      push_cast
      rw [← hsum, ← Finset.sum_mul]
      ring
    have h_step_9496 : 2 * d.K * d.J ≤ d.L ⟨j.val - 1, h_step_7869⟩ :=
      aux_le_lem_4330 d hmono _ (by show d.first ≤ j.val - 1; omega)
    have h_step_5902 : d.L ⟨j.val - 1, h_step_7869⟩ ≤ (d.auxDef_12827 j : ℝ) * l := by
      rw [hlast]
      have h0 : d.L ⟨j.val - 1, h_step_7869⟩ + (((s + r) ^ 2 : ℕ) : ℝ) * Real.log 2 ≤
          (d.size j ⟨j.val - 1, h_step_42644⟩ : ℝ) * l :=
        (log_le_lem_172 d h_step_21294 hL (j := j.val) ⟨j.val - 1, h_step_42644⟩ (by show j.val - 1 < j.val; omega)
          h_step_7869).1
      linarith only [h0, h_step_45970]
    have aux_sym_9614 : SL ≤ j.val * d.L ⟨j.val - 1, h_step_7869⟩ := by
      rw [h_step_2983, h_step_6501]
      calc ∑ n ∈ Finset.range j.val, auxDef_1176 d n
          ≤ ∑ n ∈ Finset.range j.val, d.L ⟨j.val - 1, h_step_7869⟩ := by
            refine Finset.sum_le_sum fun n hn => ?_
            have hnj := Finset.mem_range.mp hn
            have hns : n < s := by omega
            unfold auxDef_1176; rw [dite_eq_left hns]
            exact hmono (Fin.mk_le_mk.mpr (by omega))
        _ = j.val * d.L ⟨j.val - 1, h_step_7869⟩ := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have key := aux_le_lem_2238 hΓ h_step_12408 hR h_step_9496 aux_sym_9614 hQ hU h_step_388 h_step_5902 h_step_21891 hy0 h_step_4188 hE
        (Nat.cast_nonneg _) h_step_39851 h_step_37367 hB
      h_step_15765.le
    rw [← aux_sym_5406] at key
    exact key

end aux_sym_5167.AuxNs1036
