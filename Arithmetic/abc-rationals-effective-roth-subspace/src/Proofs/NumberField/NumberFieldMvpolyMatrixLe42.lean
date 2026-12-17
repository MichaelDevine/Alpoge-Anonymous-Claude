import Proofs.NumberField.NumberFieldMvpolyPoly112

section

open scoped BigOperators
noncomputable section
namespace aux_sym_4781.aux_sym_9190.AuxNs4048
open aux_sym_5167 MvPolynomial NumberField

private lemma aux_le_lem_6787 (d : ℕ) : 6 ≤ aux_sym_471 d := by
  unfold aux_sym_471
  have h : 6 ≤ (d + 3).factorial :=
    calc 6 = (3 : ℕ).factorial := rfl
      _ ≤ (d + 3).factorial := Nat.factorial_le (by omega)
  exact h.trans (Nat.le_self_pow (by norm_num) _)

private lemma aux_le_lem_9055 (d : ℕ) : 16 * d ^ 2 ≤ aux_sym_471 d := by
  unfold aux_sym_471
  have h1 : d ≤ (d + 3).factorial := le_trans (by omega) (Nat.self_le_factorial _)
  have h2 : 6 ≤ (d + 3).factorial :=
    calc 6 = (3 : ℕ).factorial := rfl
      _ ≤ (d + 3).factorial := Nat.factorial_le (by omega)
  have h3 : 16 ≤ (d + 3).factorial ^ 4 := le_trans (by norm_num) (Nat.pow_le_pow_left h2 4)
  calc 16 * d ^ 2 ≤ (d + 3).factorial ^ 4 * (d + 3).factorial ^ 2 :=
        Nat.mul_le_mul h3 (Nat.pow_le_pow_left h1 2)
    _ = (d + 3).factorial ^ 6 := by ring

private lemma aux_le_lem_8147 (d : ℕ) : aux_sym_471 d ≤ 2 ^ (6 * ((d + 3) * (d + 3))) := by
  unfold aux_sym_471
  have h : (d + 3).factorial ≤ 2 ^ ((d + 3) * (d + 3)) :=
    calc (d + 3).factorial ≤ (d + 3) ^ (d + 3) := Nat.factorial_le_pow _
      _ ≤ (2 ^ (d + 3)) ^ (d + 3) := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
      _ = 2 ^ ((d + 3) * (d + 3)) := by rw [← pow_mul]
  calc (d + 3).factorial ^ 6 ≤ (2 ^ ((d + 3) * (d + 3))) ^ 6 := Nat.pow_le_pow_left h 6
    _ = 2 ^ (6 * ((d + 3) * (d + 3))) := by rw [← pow_mul, mul_comm]

private lemma aux_le_lem_6997 (d L : ℕ) :
    4 * (aux_sym_471 d + 1) * ((2 ^ 2 ^ L + 2) ^ 3 + 1) ≤
        2 ^ (6 * ((d + 3) * (d + 3)) + 3 * 2 ^ L + 7) := by
  have hC : aux_sym_471 d + 1 ≤ 2 ^ (6 * ((d + 3) * (d + 3)) + 1) := by
    have := aux_le_lem_8147 d
    have h1 : 1 ≤ 2 ^ (6 * ((d + 3) * (d + 3))) := Nat.one_le_two_pow
    have h2 : 2 ^ (6 * ((d + 3) * (d + 3)) + 1) = 2 ^ (6 * ((d + 3) * (d + 3))) * 2 := pow_succ _ _
    omega
  have hP : 2 ≤ 2 ^ 2 ^ L := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ 2 ^ L := Nat.pow_le_pow_right (by norm_num) Nat.one_le_two_pow
  have hb : (2 ^ 2 ^ L + 2) ^ 3 + 1 ≤ 2 ^ (3 * 2 ^ L + 4) := by
    have h1 : 2 ^ 2 ^ L + 2 ≤ 2 ^ (2 ^ L + 1) := by
      have h5 : 2 ^ (2 ^ L + 1) = 2 ^ 2 ^ L * 2 := pow_succ _ _
      omega
    have h2 : (2 ^ 2 ^ L + 2) ^ 3 ≤ 2 ^ (3 * 2 ^ L + 3) := by
      calc (2 ^ 2 ^ L + 2) ^ 3 ≤ (2 ^ (2 ^ L + 1)) ^ 3 := Nat.pow_le_pow_left h1 3
        _ = 2 ^ (3 * 2 ^ L + 3) := by rw [← pow_mul]; ring_nf
    have h3 : 1 ≤ 2 ^ (3 * 2 ^ L + 3) := Nat.one_le_two_pow
    have h4 : 2 ^ (3 * 2 ^ L + 4) = 2 ^ (3 * 2 ^ L + 3) * 2 := pow_succ _ _
    omega
  calc 4 * (aux_sym_471 d + 1) * ((2 ^ 2 ^ L + 2) ^ 3 + 1)
      ≤ 2 ^ 2 * 2 ^ (6 * ((d + 3) * (d + 3)) + 1) * 2 ^ (3 * 2 ^ L + 4) :=
        Nat.mul_le_mul (Nat.mul_le_mul (by norm_num) hC) hb
    _ = 2 ^ (6 * ((d + 3) * (d + 3)) + 3 * 2 ^ L + 7) := by rw [← pow_add, ← pow_add]; ring_nf

private lemma aux_le_lem_4405 (d L : ℕ) : 6 * ((d + 3) * (d + 3)) + 3 * 2 ^ L + 7 ≤
    2 ^ (L + 8 * (d + 3)) := by
  have hu : d + 3 < 2 ^ (d + 3) := Nat.lt_two_pow_self
  have hsq : (d + 3) * (d + 3) ≤ 2 ^ (2 * (d + 3)) := by
    rw [two_mul, pow_add]; exact Nat.mul_le_mul hu.le hu.le
  have h_step_21241 : 2 ^ (2 * (d + 3) + 4) ≤ 2 ^ (8 * (d + 3)) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
  have h_step_17156 : 6 * ((d + 3) * (d + 3)) + 10 ≤ 2 ^ (8 * (d + 3)) := by
    have h1 : 1 ≤ 2 ^ (2 * (d + 3)) := Nat.one_le_two_pow
    rw [pow_add] at h_step_21241; omega
  have hL : 1 ≤ 2 ^ L := Nat.one_le_two_pow
  rw [pow_add]; nlinarith

private lemma aux_le_lem_2642 (d n L : ℕ) :
    L + 8 * (d + 3) + 4 * d + 4 ≤ auxDef_7008 d n L ∧ 4 * (n + 2) * aux_sym_471 d ≤ auxDef_7008 d n L := by
  have hC := aux_le_lem_6787 d
  unfold auxDef_7008 auxDef_4408
  have hA : aux_sym_471 d ≤ (aux_sym_471 d ^ 3 + 1) ^ 3 :=
    calc aux_sym_471 d ≤ aux_sym_471 d ^ 3 := Nat.le_self_pow (by norm_num) _
      _ ≤ aux_sym_471 d ^ 3 + 1 := Nat.le_succ _
      _ ≤ (aux_sym_471 d ^ 3 + 1) ^ 3 := Nat.le_self_pow (by norm_num) _
  have hA1 : 1 ≤ (aux_sym_471 d ^ 3 + 1) ^ 3 := le_trans (by omega) hA
  constructor
  · calc L + 8 * (d + 3) + 4 * d + 4 ≤ 10 ^ 12 * 1 * 1 * (L + 8 * (d + 3) + 1) := by omega
      _ ≤ 10 ^ 12 * (aux_sym_471 d ^ 3 + 1) ^ 3 * (2 * (n + 2)) * (L + 8 * (d + 3) + 1)   := by
        gcongr; omega
  · calc 4 * (n + 2) * aux_sym_471 d ≤ 10 ^ 12 * aux_sym_471 d * (2 * (n + 2)) * 1 := by
          nlinarith [Nat.zero_le ((n + 2) * aux_sym_471 d)]
      _ ≤ 10 ^ 12 * (aux_sym_471 d ^ 3 + 1) ^ 3 * (2 * (n + 2)) * (L + 8 * (d + 3) + 1) := by
        gcongr; omega

private lemma aux_le_lem_4924 (m j : ℕ) : (m + 2) * (j + 1) ≤ (m + 2) ^ (j + 1) := by
  have h1 : j + 1 ≤ 2 ^ j := Nat.lt_two_pow_self
  have h2 : 2 ^ j ≤ (m + 2) ^ j := Nat.pow_le_pow_left (by omega) j
  calc (m + 2) * (j + 1) ≤ (m + 2) * (m + 2) ^ j := Nat.mul_le_mul_left _ (h1.trans h2)
    _ = (m + 2) ^ (j + 1) := by rw [pow_succ, mul_comm]

private lemma aux_le_lem_3039 {C b : ℕ} (hC : 2 ≤ C) : 4 * (C + 3 * b + 1) ≤
    4 * (C + 1) * (b + 1) := by
  have : 2 * b ≤ C * b := Nat.mul_le_mul_right b hC
  nlinarith

private lemma aux_le_lem_1507 {C : ℕ} (hC : 2 ≤ C) : 2 * C ≤ C ^ 3 := by
  have : 2 * 1 ≤ C * C := Nat.mul_le_mul hC (by omega)
  nlinarith

private lemma aux_lem_30828 {σ : Type} {X b c : ℕ} (hX : 1 ≤ X) (hb : b ≤ c) {P : MvPolynomial σ ℤ}
    (h : aux_sym_8528.aux_sym_270 X b P) : aux_sym_8528.aux_sym_270 X c P :=
  ⟨h.1.trans hb, h.2.trans (Nat.pow_le_pow_right hX hb)⟩

private lemma coeff_le_of_mvpoly_lem_17 {σ : Type} (H : MvPolynomial σ ℤ) (a : σ →₀ ℕ) {X κ : ℕ} (hX : 1 ≤ X)
    (h : aux_sym_4781.mvpolyCoeffSumDef_18 H ≤ X ^ κ) : aux_sym_5167.aux_sym_17 (H.coeff a) ≤ κ * Real.log X := by
  have h1 : (H.coeff a).natAbs ≤ aux_sym_4781.mvpolyCoeffSumDef_18 H := by
    by_cases ha : a ∈ H.support
    · exact Finset.single_le_sum (f := fun a => (H.coeff a).natAbs) (fun _ _ => Nat.zero_le _) ha
    · simp [notMem_support_iff.mp ha]
  have h2 : |((H.coeff a : ℤ) : ℝ)| ≤ (X : ℝ) ^ κ := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    exact_mod_cast h1.trans h
  have hX1 : (1 : ℝ) ≤ (X : ℝ) ^ κ := one_le_pow₀ (by exact_mod_cast hX)
  unfold aux_sym_5167.aux_sym_17
  rw [← Real.log_pow]
  exact Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) (max_le hX1 h2)

private lemma aux_le_lem_7873 {a T : ℕ} {l J : ℝ} (h : a ≤ T) (hl : 0 ≤ l) (hT : (T : ℝ) * l ≤ J) :
    (a : ℝ) * l ≤ J :=
  le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast h) hl) hT

private lemma aux_le_lem_8071 {C D B J l : ℝ} (hC : 1 ≤ C) (hD0 : 0 ≤ D) (hD : 16 * D ≤ C)
    (aux_sym_5952 : 1 ≤ J)
    (hB : 4 * B * l ≤ J) : 2 * C * ((C + 1) * D * (J + 1) + B * l) ≤ C ^ 3 * J := by
  have h_step_23322 : (C + 1) * (J + 1) ≤ 4 * C * J := by nlinarith
  have h1 : (C + 1) * D * (J + 1) ≤ C * C * J / 4 :=
    calc (C + 1) * D * (J + 1) = D * ((C + 1) * (J + 1)) := by ring
      _ ≤ D * (4 * C * J) := mul_le_mul_of_nonneg_left h_step_23322 hD0
      _ = (16 * D) * (C * J) / 4 := by ring
      _ ≤ C * (C * J) / 4 := by gcongr
      _ = C * C * J / 4 := by ring
  have h2 : B * l ≤ J / 4 := by linarith
  have aux_sym_2909 : C * J ≤ C ^ 3 * J := by
    apply mul_le_mul_of_nonneg_right _ (by linarith)
    nlinarith
  calc 2 * C * ((C + 1) * D * (J + 1) + B * l) ≤ 2 * C * (C * C * J / 4 + J / 4) := by
        gcongr
    _ = C ^ 3 * J / 2 + C * J / 2 := by ring
    _ ≤ C ^ 3 * J := by linarith

private lemma le_of_log_lem_33 {J l : ℝ} {T n C : ℕ} (hC : 6 ≤ C) (hT : 4 * (n + 2) * C ≤ T)
    (hl : Real.log 2 ≤ l) (aux_sym_5952 : (T : ℝ) * l ≤ J) : 2 * (n + 2) * (C : ℝ) ≤ J ∧ 1 ≤ J := by
  have h_step_11388 := Real.log_two_gt_d9
  have h1 : (4 * (n + 2) * C : ℝ) ≤ T := by exact_mod_cast hT
  have h2 : (T : ℝ) * (1 / 2) ≤ T * l := mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  have hC' : (6 : ℝ) ≤ C := by exact_mod_cast hC
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  have h_step_43846 : (2 : ℝ) * 2 * 6 ≤ 2 * (n + 2) * C :=
      mul_le_mul (by linarith) hC' (by norm_num) (by positivity)
  constructor <;> linarith

private lemma aux_sym_2026 {J A C : ℝ} {n s : ℕ} (hs : 0 < s) (h_step_35628 : 0 ≤ J) (aux_sym_6589 : J / (n + 2) ≤ A)
    (hC : 2 * (n + 2) * C ≤ J) : J / ((2 * (n + 2) : ℕ) : ℝ) ≤ s * A - C := by
  have h_step_37854 : 0 ≤ A := le_trans (div_nonneg h_step_35628 (by positivity)) aux_sym_6589
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hsA : A ≤ s * A := le_mul_of_one_le_left h_step_37854 hs1
  have h_step_6520 : J / (n + 2) = J / (2 * (n + 2)) + J / (2 * (n + 2)) := by
    field_simp; ring
  have h_step_32698 : C ≤ J / (2 * (n + 2)) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  push_cast
  linarith

private lemma sum_le_of_card_lem_2 {ι : Type} [Fintype ι] (h : ι → ℝ) {C B T d : ℕ} {J l : ℝ}
    (h_step_12338 : ∀ i, h i ≤ ((C + 1 : ℕ) : ℝ) * (d : ℝ) ^ 2 * (J + 1) + (B : ℝ) * l)
    (hcard : Fintype.card ι ≤ 2 * C) (hC : 1 ≤ C) (hD : 16 * d ^ 2 ≤ C) (aux_sym_5952 : 1 ≤ J) (hl : 0 ≤ l)
    (h_step_34827 : 4 * B ≤ T) (hT : (T : ℝ) * l ≤ J) : ∑ i, h i ≤ ((C ^ 3 : ℕ) : ℝ) * J := by
  have aux_sym_7333 : 0 ≤ ((C + 1 : ℕ) : ℝ) * (d : ℝ) ^ 2 * (J + 1) + (B : ℝ) * l := by
    have : (0 : ℝ) ≤ J + 1 := by linarith
    positivity
  have h_step_24792 : (Fintype.card ι : ℝ) ≤ 2 * (C : ℝ) := by exact_mod_cast hcard
  have hD' : 16 * (d : ℝ) ^ 2 ≤ C := by exact_mod_cast hD
  have hC' : (1 : ℝ) ≤ C := by exact_mod_cast hC
  have hB : ((4 * B : ℕ) : ℝ) * l ≤ J := aux_le_lem_7873 h_step_34827 hl hT
  push_cast at hB ⊢
  calc ∑ i, h i ≤ ∑ _i : ι, (((C : ℝ) + 1) * (d : ℝ) ^ 2 * (J + 1) + (B : ℝ) * l) :=
        Finset.sum_le_sum fun i _ => by have := h_step_12338 i; push_cast at this; exact this
    _ = (Fintype.card ι : ℝ) * (((C : ℝ) + 1) * (d : ℝ) ^ 2 * (J + 1) + (B : ℝ) * l) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ 2 * (C : ℝ) * (((C : ℝ) + 1) * (d : ℝ) ^ 2 * (J + 1) + (B : ℝ) * l) := by
        push_cast at aux_sym_7333
        exact mul_le_mul_of_nonneg_right h_step_24792 aux_sym_7333
    _ ≤ (C : ℝ) ^ 3 * J := aux_le_lem_8071 hC' (by positivity) hD' aux_sym_5952 (by linarith)

private lemma aux_le_lem_6388 {m κ T : ℕ} {c l J : ℝ} (h1 : c ≤ κ * l) (h_step_25893 : m * κ ≤ T) (hl : 0 ≤ l)
    (hT : (T : ℝ) * l ≤ J) : (m : ℝ) * c ≤ J :=
  calc (m : ℝ) * c ≤ m * (κ * l) := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
    _ = ((m * κ : ℕ) : ℝ) * l := by push_cast; ring
    _ ≤ J := aux_le_lem_7873 h_step_25893 hl hT

private lemma sum_eq_lem_403 {X b s r d : ℕ} {a : Fin d → ℚ} (S : aux_sym_8528.AuxNs343 X b s r a)
    (p q : Fin s ⊕ Fin r) :
    ∑ l, (S.left p l : ℚ) * S.right l q = if p = q then 1 else 0 := by
  have := congrFun (congrFun S.inv.1 p) q
  rw [Matrix.mul_apply, Matrix.one_apply] at this
  split_ifs at this ⊢ <;> exact_mod_cast this

private lemma sum_eq_lem_528 {X b s r d : ℕ} {a : Fin d → ℚ} (S : aux_sym_8528.AuxNs343 X b s r a)
    (w : Fin s → Fin r → ℚ) (c j : Fin s) :
    ∑ l, sumDef_202 S w c l * (S.left (.inl j) l : ℚ) = if c = j then 1 else 0 := by
  have e : ∀ l, sumDef_202 S w c l * (S.left (.inl j) l : ℚ) =
      (S.left (.inl j) l : ℚ) * S.right l (.inl c) +
        ∑ i, w c i / S.scale * ((S.left (.inl j) l : ℚ) * S.right l (.inr i)) := by
    intro l
    unfold sumDef_202
    rw [add_mul, Finset.sum_mul]
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun _ _ => by ring
  simp_rw [e, Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, sum_eq_lem_403]
  simp only [reduceCtorEq, ite_false, mul_zero, Finset.sum_const_zero, add_zero, Sum.inl.injEq]
  exact if_congr eq_comm rfl rfl

private lemma matrix_lin_indep_lem {X b s r d : ℕ} {a : Fin d → ℚ} (S : aux_sym_8528.AuxNs343 X
    b s r a)
    (w : Fin s → Fin r → ℚ) : LinearIndependent ℚ (Matrix.of (sumDef_202 S w)).row := by
  rw [Fintype.linearIndependent_iff]
  intro g hg j
  have h0 : ∀ l, ∑ c, g c * sumDef_202 S w c l = 0 := by
    intro l
    have := congrFun hg l
    simpa [Matrix.row, Finset.sum_apply] using this
  calc g j = ∑ c, g c * (if c = j then 1 else 0) := by simp
    _ = ∑ c, g c * ∑ l, sumDef_202 S w c l * (S.left (.inl j) l : ℚ) := by
        simp_rw [sum_eq_lem_528]
    _ = ∑ l, (∑ c, g c * sumDef_202 S w c l) * (S.left (.inl j) l : ℚ) := by
        simp_rw [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]; simp_rw [mul_assoc]
    _ = 0 := by simp [h0]

theorem aux_decl_945 : AuxNs6565 := by
  intro aux_sym_10652 h_step_10155 h_step_21670 h_step_37990 h_step_6722 h_step_19722 h_step_54099 d n L m X s r F _ _ x₀ S hd hx0 hx1 hsr hs hX hL h_step_38176 h_step_23792
  have h_step_17493 := aux_le_lem_6787 d
  have h_step_41877 := aux_le_lem_9055 d
  have hbase := aux_le_lem_6997 d L
  have aux_sym_4200 := aux_le_lem_4405 d L
  obtain ⟨h_step_6965, h_step_19544⟩ := aux_le_lem_2642 d n L
  have hX1 : 1 ≤ X := by omega
  have h_step_40507 : d ≤ 2 ^ 2 ^ L :=
    calc d ≤ L := by omega
      _ ≤ 2 ^ L := Nat.lt_two_pow_self.le
      _ ≤ 2 ^ 2 ^ L := Nat.lt_two_pow_self.le
  have hdb : d ≤ (2 ^ 2 ^ L + 2) ^ 3 := h_step_40507.trans
      (le_trans (Nat.le_add_right _ 2) (Nat.le_self_pow (by norm_num) _))
  have h_step_9480 : 1 ≤ 2 ^ 2 ^ auxDef_7008 d n L := Nat.one_le_two_pow
  have h_step_18868 : (4 * (aux_sym_471 d + 1) * ((2 ^ 2 ^ L + 2) ^ 3 + 1)) ^ 16 ^ (d + 1) ≤
      2 ^ 2 ^ auxDef_7008 d n L :=
    calc (4 * (aux_sym_471 d + 1) * ((2 ^ 2 ^ L + 2) ^ 3 + 1)) ^ 16 ^ (d + 1)
        ≤ (2 ^ (6 * ((d + 3) * (d + 3)) + 3 * 2 ^ L + 7)) ^ 16 ^ (d + 1) :=
            Nat.pow_le_pow_left hbase _
      _ = 2 ^ ((6 * ((d + 3) * (d + 3)) + 3 * 2 ^ L + 7) * 2 ^ (4 * (d + 1))) := by
        rw [← pow_mul, pow_mul 2 4]; norm_num
      _ ≤ 2 ^ (2 ^ (L + 8 * (d + 3)) * 2 ^ (4 * (d + 1))) :=
        Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right _ aux_sym_4200)
      _ = 2 ^ 2 ^ (L + 8 * (d + 3) + 4 * (d + 1)) := by rw [← pow_add]
      _ ≤ 2 ^ 2 ^ auxDef_7008 d n L :=
        Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega))
  have h_step_53904 : (m + 2) * 2 ^ 2 ^ auxDef_7008 d n L ≤ (m + 2) ^ 2 ^ 2 ^ auxDef_7008 d n L := by
    have := aux_le_lem_4924 m (2 ^ 2 ^ auxDef_7008 d n L - 1)
    rwa [Nat.sub_add_cancel h_step_9480] at this
  have aux_sym_9572 : m * (4 * (aux_sym_471 d + 1) * ((2 ^ 2 ^ L + 2) ^ 3 + 1)) ^ 16 ^ (d + 1) ≤
      (m + 2) ^ 2 ^ 2 ^ auxDef_7008 d n L :=
    le_trans (Nat.mul_le_mul (Nat.le_add_right m 2) h_step_18868) h_step_53904
  have h_step_30688 : 2 ^ 2 ^ auxDef_7008 d n L ≤ (m + 2) ^ 2 ^ 2 ^ auxDef_7008 d n L :=
    le_trans (Nat.le_mul_of_pos_left _ (by omega)) h_step_53904
  have aux_sym_10464 : 4 * (n + 2) * aux_sym_471 d ≤ (m + 2) ^ 2 ^ 2 ^ auxDef_7008 d n L :=
    le_trans (le_trans h_step_19544 (Nat.lt_two_pow_self.le.trans Nat.lt_two_pow_self.le)) h_step_30688
  have aux_sym_9278 : 4 * (aux_sym_471 d + 3 * (2 ^ 2 ^ L + 2) ^ 3 + 1) ≤
      (m + 2) ^ 2 ^ 2 ^ auxDef_7008 d n L := by
    refine le_trans ?_ (le_trans (Nat.le_self_pow (by positivity) _) (h_step_18868.trans h_step_30688))
    exact aux_le_lem_3039 (by omega)
  have h_step_43164 : 0 ≤ Real.log X := Real.log_nonneg (by exact_mod_cast hX1)
  have h_step_4864 : Real.log 2 ≤ Real.log X := Real.log_le_log (by norm_num) (by exact_mod_cast hX)
  have h_step_35628 : 0 ≤ aux_sym_4157.ht x₀ := le_trans (mul_nonneg (Nat.cast_nonneg _) h_step_43164) h_step_23792
  obtain ⟨hJC, hJ1⟩ := le_of_log_lem_33 h_step_17493 aux_sym_10464 h_step_4864 h_step_23792
  by_cases hz : ∃ i, S.aux_sym_313 i = 0
  · obtain ⟨i, hi⟩ := hz
    refine ⟨MvPolynomial.X i, X_ne_zero i,
        ⟨by rw [totalDegree_X]; exact h_step_9480, fun a => ?_⟩, by simp [hi]⟩
    rw [coeff_X]
    split_ifs <;> simp [aux_sym_5167.aux_sym_17, h_step_35628]
  simp only [not_exists] at hz
  obtain ⟨S', h_step_8983, h_step_32982⟩ := aux_sym_10652 X (2 ^ 2 ^ L) s r d (aux_sym_8528.aux_sym_10132 d x₀) S hX
      (by omega)
  set w : Fin s → Fin r → ℚ := fun c i =>
    -((S'.eqn i).sum fun k P => aeval S'.aux_sym_313 (pderiv c P) * aux_sym_530 S' i ^ k) /
      (S'.eqn i).derivative.eval₂ (aeval S'.aux_sym_313).toRingHom (aux_sym_530 S' i) with hw
  have h_step_14588 : AuxNs3913 S' w := fun i => ⟨h_step_32982 i, fun c => by
    simp only [hw]
    rw [mul_div_assoc', mul_neg, neg_div, mul_div_cancel_left₀ _ (h_step_32982 i), neg_add_cancel]⟩
  obtain ⟨N, ξ, hN, hξ, h_step_9445⟩ := h_step_19722 d
  rcases h_step_10155 X _ (aux_sym_471 d) s r d N (aux_sym_8528.aux_sym_10132 d x₀) S' w ξ hX hsr hdb h_step_14588 hξ with
      hrel | h_step_47011
  ·
    obtain ⟨H, h_step_8519, ⟨h_step_22732, h_step_4441⟩, h_step_42719⟩ := hrel
    rw [← h_step_8983]
    refine ⟨H, h_step_8519, ⟨h_step_22732.trans h_step_18868, fun a => ?_⟩, h_step_42719⟩
    exact aux_le_lem_6388 (coeff_le_of_mvpoly_lem_17 H a hX1 h_step_4441) aux_sym_9572 h_step_43164 h_step_23792
  ·
    have hG := h_step_9445 F x₀ s (Matrix.of (sumDef_202 S' w)) hd hx0 hx1
      (matrix_lin_indep_lem S' w) h_step_47011
    have hnz : ∀ i, S'.aux_sym_313 i ≠ 0 := by rw [h_step_8983]; exact hz
    obtain ⟨r', ρ, x, V, f, hr', h_step_54660, hρ, h_step_4656, hx, htan, h_step_18269, hxf, hxP⟩ :=
      h_step_21670 X _ (aux_sym_471 d) s r d N (aux_sym_8528.aux_sym_10132 d x₀) S' w ξ hX hsr hdb h_step_14588 hξ hnz
    have hle : aux_sym_4157.ht x₀ / ((2 * (n + 2) : ℕ) : ℝ) ≤
        s * (aux_sym_4157.ht x₀ - aux_sym_4157.finrankIdealLogDef_6 x₀ - Real.log |(discr F : ℝ)| / d) - aux_sym_471 d :=
      aux_sym_2026 hs h_step_35628 h_step_38176 hJC
    have hG' : matrixDetLogDef x V (aux_sym_4157.ht x₀ / ((2 * (n + 2) : ℕ) : ℝ)) := by
      refine h_step_6722 (Fin s) _ (Fin s ⊕ Fin r') f x V _ _ hle ?_
      have e1 : x ∘ f = fun i : {i // aeval (aux_sym_8528.aux_sym_10132 d x₀) (ξ i) ≠ 0} =>
          aeval (aux_sym_8528.aux_sym_10132 d x₀) (ξ i) :=
        funext fun i => (hxf i).1
      have e2 : V.submatrix id f = Matrix.of
          fun b (i : {i // aeval (aux_sym_8528.aux_sym_10132 d x₀) (ξ i) ≠ 0}) =>
          ∑ l, aeval (aux_sym_8528.aux_sym_10132 d x₀) (pderiv l (ξ i)) * Matrix.of (sumDef_202 S' w) b
              l := by
        ext b i
        simp [Matrix.submatrix_apply, (hxf i).2 b]
      rw [e1, e2]
      exact hG
    have h_step_12338 : ∀ l, Height.logHeight₁ (x l) ≤
        ((aux_sym_471 d + 1 : ℕ) : ℝ) * (d : ℝ) ^ 2 * (aux_sym_4157.ht x₀ + 1) +
          ((aux_sym_471 d + 3 * (2 ^ 2 ^ L + 2) ^ 3 + 1 : ℕ) : ℝ) * Real.log X := by
      intro l
      obtain ⟨P, h_step_28935, hPl, hPx⟩ := hxP l
      rw [hPx]
      exact h_step_37990 X _ _ d F x₀ P hd hX h_step_28935 hPl
    have hcard : Fintype.card (Fin s ⊕ Fin r') ≤ 2 * aux_sym_471 d := by
      have : 16 * d ≤ 16 * d ^ 2 := Nat.mul_le_mul_left 16 (Nat.le_self_pow two_ne_zero d)
      simp only [Fintype.card_sum, Fintype.card_fin]
      omega
    have hsum := sum_le_of_card_lem_2 (fun l => Height.logHeight₁ (x l)) h_step_12338 hcard
        (by omega) h_step_41877 hJ1 h_step_43164 aux_sym_9278 h_step_23792
    have hk : 2 * (n + 2) ≤ 2 ^ (L + 8 * (d + 3)) :=
      calc 2 * (n + 2) ≤ 2 * 2 ^ (n + 2) := Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le
        _ = 2 ^ (n + 3) := by rw [pow_succ]; ring
        _ ≤ 2 ^ (L + 8 * (d + 3)) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hsK : s + r' ≤ aux_sym_471 d ^ 3 := by
      have : 2 * aux_sym_471 d ≤ aux_sym_471 d ^ 3 := aux_le_lem_1507 (by omega)
      have h2 : s + r' ≤ 2 * aux_sym_471 d := by simpa using hcard
      omega
    have h_step_39170 : ∀ i, aux_sym_8528.aux_sym_270 X (2 ^ 2 ^ (L + 8 * (d + 3))) (ρ i) ∧ aeval x (ρ i) = 0 :=
        fun i =>
      ⟨aux_lem_30828 hX1 (hbase.trans (Nat.pow_le_pow_right (by norm_num) aux_sym_4200)) (hρ i).1, (hρ i).2⟩
    have hrel := h_step_54099 (aux_sym_471 d ^ 3) (2 * (n + 2)) (L + 8 * (d + 3)) m
        (by omega) hk s r' X ρ x V
      (aux_sym_4157.ht x₀) hs hr' hsK hX h_step_39170 h_step_4656 hx htan h_step_23792 hsum hG'
    have e : (fun i => x (.inl i)) = S.aux_sym_313 := funext fun i => (h_step_18269 i).trans (congrFun h_step_8983 i)
    rw [e] at hrel
    exact hrel

end aux_sym_4781.aux_sym_9190.AuxNs4048
