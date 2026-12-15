import Proofs.AbelianHeights.AbelianHeightsNs338MvpolyPolyEq

section

open scoped BigOperators
noncomputable section
namespace ExplicitBounds.PolynomialRingsNs1930.AbelianHeightsNs338
open Arithmetic2 MvPolynomial NumberField

private lemma abelian_heights_le_lem_744 (d : ℕ) : 6 ≤ wittSubspaceDef_38 d := by
  unfold wittSubspaceDef_38
  have h : 6 ≤ (d + 3).factorial :=
    calc 6 = (3 : ℕ).factorial := rfl
      _ ≤ (d + 3).factorial := Nat.factorial_le (by omega)
  exact h.trans (Nat.le_self_pow (by norm_num) _)

private lemma abelian_heights_le_lem_1006 (d : ℕ) : 16 * d ^ 2 ≤ wittSubspaceDef_38 d := by
  unfold wittSubspaceDef_38
  have h1 : d ≤ (d + 3).factorial := le_trans (by omega) (Nat.self_le_factorial _)
  have h2 : 6 ≤ (d + 3).factorial :=
    calc 6 = (3 : ℕ).factorial := rfl
      _ ≤ (d + 3).factorial := Nat.factorial_le (by omega)
  have h3 : 16 ≤ (d + 3).factorial ^ 4 := le_trans (by norm_num) (Nat.pow_le_pow_left h2 4)
  calc 16 * d ^ 2 ≤ (d + 3).factorial ^ 4 * (d + 3).factorial ^ 2 :=
        Nat.mul_le_mul h3 (Nat.pow_le_pow_left h1 2)
    _ = (d + 3).factorial ^ 6 := by ring

private lemma abelian_heights_le_lem_894 (d : ℕ) : wittSubspaceDef_38 d ≤ 2 ^ (6 * ((d + 3) * (d + 3))) := by
  unfold wittSubspaceDef_38
  have h : (d + 3).factorial ≤ 2 ^ ((d + 3) * (d + 3)) :=
    calc (d + 3).factorial ≤ (d + 3) ^ (d + 3) := Nat.factorial_le_pow _
      _ ≤ (2 ^ (d + 3)) ^ (d + 3) := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
      _ = 2 ^ ((d + 3) * (d + 3)) := by rw [← pow_mul]
  calc (d + 3).factorial ^ 6 ≤ (2 ^ ((d + 3) * (d + 3))) ^ 6 := Nat.pow_le_pow_left h 6
    _ = 2 ^ (6 * ((d + 3) * (d + 3))) := by rw [← pow_mul, mul_comm]

private lemma abelian_heights_le_lem_770 (d L : ℕ) :
    4 * (wittSubspaceDef_38 d + 1) * ((2 ^ 2 ^ L + 2) ^ 3 + 1) ≤
        2 ^ (6 * ((d + 3) * (d + 3)) + 3 * 2 ^ L + 7) := by
  have hC : wittSubspaceDef_38 d + 1 ≤ 2 ^ (6 * ((d + 3) * (d + 3)) + 1) := by
    have := abelian_heights_le_lem_894 d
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
  calc 4 * (wittSubspaceDef_38 d + 1) * ((2 ^ 2 ^ L + 2) ^ 3 + 1)
      ≤ 2 ^ 2 * 2 ^ (6 * ((d + 3) * (d + 3)) + 1) * 2 ^ (3 * 2 ^ L + 4) :=
        Nat.mul_le_mul (Nat.mul_le_mul (by norm_num) hC) hb
    _ = 2 ^ (6 * ((d + 3) * (d + 3)) + 3 * 2 ^ L + 7) := by rw [← pow_add, ← pow_add]; ring_nf

private lemma abelian_heights_le_lem_512 (d L : ℕ) : 6 * ((d + 3) * (d + 3)) + 3 * 2 ^ L + 7 ≤
    2 ^ (L + 8 * (d + 3)) := by
  have hu : d + 3 < 2 ^ (d + 3) := Nat.lt_two_pow_self
  have hsq : (d + 3) * (d + 3) ≤ 2 ^ (2 * (d + 3)) := by
    rw [two_mul, pow_add]; exact Nat.mul_le_mul hu.le hu.le
  have h_dvd_hyp_98 : 2 ^ (2 * (d + 3) + 4) ≤ 2 ^ (8 * (d + 3)) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
  have h_norm_lt_hyp_22 : 6 * ((d + 3) * (d + 3)) + 10 ≤ 2 ^ (8 * (d + 3)) := by
    have h1 : 1 ≤ 2 ^ (2 * (d + 3)) := Nat.one_le_two_pow
    rw [pow_add] at h_dvd_hyp_98; omega
  have hL : 1 ≤ 2 ^ L := Nat.one_le_two_pow
  rw [pow_add]; nlinarith

private lemma abelian_heights_le_lem_334 (d n L : ℕ) :
    L + 8 * (d + 3) + 4 * d + 4 ≤ abelianHeightsDef_446 d n L ∧ 4 * (n + 2) * wittSubspaceDef_38 d ≤ abelianHeightsDef_446 d n L := by
  have hC := abelian_heights_le_lem_744 d
  unfold abelianHeightsDef_446 wittSubspaceDef_372
  have hA : wittSubspaceDef_38 d ≤ (wittSubspaceDef_38 d ^ 3 + 1) ^ 3 :=
    calc wittSubspaceDef_38 d ≤ wittSubspaceDef_38 d ^ 3 := Nat.le_self_pow (by norm_num) _
      _ ≤ wittSubspaceDef_38 d ^ 3 + 1 := Nat.le_succ _
      _ ≤ (wittSubspaceDef_38 d ^ 3 + 1) ^ 3 := Nat.le_self_pow (by norm_num) _
  have hA1 : 1 ≤ (wittSubspaceDef_38 d ^ 3 + 1) ^ 3 := le_trans (by omega) hA
  constructor
  · calc L + 8 * (d + 3) + 4 * d + 4 ≤ 10 ^ 12 * 1 * 1 * (L + 8 * (d + 3) + 1) := by omega
      _ ≤ 10 ^ 12 * (wittSubspaceDef_38 d ^ 3 + 1) ^ 3 * (2 * (n + 2)) * (L + 8 * (d + 3) + 1)   := by
        gcongr; omega
  · calc 4 * (n + 2) * wittSubspaceDef_38 d ≤ 10 ^ 12 * wittSubspaceDef_38 d * (2 * (n + 2)) * 1 := by
          nlinarith [Nat.zero_le ((n + 2) * wittSubspaceDef_38 d)]
      _ ≤ 10 ^ 12 * (wittSubspaceDef_38 d ^ 3 + 1) ^ 3 * (2 * (n + 2)) * (L + 8 * (d + 3) + 1) := by
        gcongr; omega

private lemma abelian_heights_le_lem_550 (m j : ℕ) : (m + 2) * (j + 1) ≤ (m + 2) ^ (j + 1) := by
  have h1 : j + 1 ≤ 2 ^ j := Nat.lt_two_pow_self
  have h2 : 2 ^ j ≤ (m + 2) ^ j := Nat.pow_le_pow_left (by omega) j
  calc (m + 2) * (j + 1) ≤ (m + 2) * (m + 2) ^ j := Nat.mul_le_mul_left _ (h1.trans h2)
    _ = (m + 2) ^ (j + 1) := by rw [pow_succ, mul_comm]

private lemma abelian_heights_le_lem_386 {C b : ℕ} (hC : 2 ≤ C) : 4 * (C + 3 * b + 1) ≤
    4 * (C + 1) * (b + 1) := by
  have : 2 * b ≤ C * b := Nat.mul_le_mul_right b hC
  nlinarith

private lemma abelian_heights_le_lem_196 {C : ℕ} (hC : 2 ≤ C) : 2 * C ≤ C ^ 3 := by
  have : 2 * 1 ≤ C * C := Nat.mul_le_mul hC (by omega)
  nlinarith

private lemma core_arithmetic_le_lem_6308 {σ : Type} {X b c : ℕ} (hX : 1 ≤ X) (hb : b ≤ c) {P : MvPolynomial σ ℤ}
    (h : WittSubspaceNs940.ConvexMeasurePermNs X b P) : WittSubspaceNs940.ConvexMeasurePermNs X c P :=
  ⟨h.1.trans hb, h.2.trans (Nat.pow_le_pow_right hX hb)⟩

private lemma log_coeff_le_of_mvpoly_poly_lem_2 {σ : Type} (H : MvPolynomial σ ℤ) (a : σ →₀ ℕ) {X κ : ℕ} (hX : 1 ≤ X)
    (h : ExplicitBounds.mvpolyPolySuppDef_48 H ≤ X ^ κ) : Arithmetic2.artinGaloisDef (H.coeff a) ≤ κ * Real.log X := by
  have h1 : (H.coeff a).natAbs ≤ ExplicitBounds.mvpolyPolySuppDef_48 H := by
    by_cases ha : a ∈ H.support
    · exact Finset.single_le_sum (f := fun a => (H.coeff a).natAbs) (fun _ _ => Nat.zero_le _) ha
    · simp [notMem_support_iff.mp ha]
  have h2 : |((H.coeff a : ℤ) : ℝ)| ≤ (X : ℝ) ^ κ := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    exact_mod_cast h1.trans h
  have hX1 : (1 : ℝ) ≤ (X : ℝ) ^ κ := one_le_pow₀ (by exact_mod_cast hX)
  unfold Arithmetic2.artinGaloisDef
  rw [← Real.log_pow]
  exact Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) (max_le hX1 h2)

private lemma abelian_heights_le_lem_872 {a T : ℕ} {l J : ℝ} (h : a ≤ T) (hl : 0 ≤ l) (hT : (T : ℝ) * l ≤ J) :
    (a : ℝ) * l ≤ J :=
  le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast h) hl) hT

private lemma abelian_heights_le_lem_888 {C D B J l : ℝ} (hC : 1 ≤ C) (hD0 : 0 ≤ D) (hD : 16 * D ≤ C)
    (matrix_eq_zero_lem_168 : 1 ≤ J)
    (hB : 4 * B * l ≤ J) : 2 * C * ((C + 1) * D * (J + 1) + B * l) ≤ C ^ 3 * J := by
  have h_abs_le_hyp_124 : (C + 1) * (J + 1) ≤ 4 * C * J := by nlinarith
  have h1 : (C + 1) * D * (J + 1) ≤ C * C * J / 4 :=
    calc (C + 1) * D * (J + 1) = D * ((C + 1) * (J + 1)) := by ring
      _ ≤ D * (4 * C * J) := mul_le_mul_of_nonneg_left h_abs_le_hyp_124 hD0
      _ = (16 * D) * (C * J) / 4 := by ring
      _ ≤ C * (C * J) / 4 := by gcongr
      _ = C * C * J / 4 := by ring
  have h2 : B * l ≤ J / 4 := by linarith
  have val_fld_1626 : C * J ≤ C ^ 3 * J := by
    apply mul_le_mul_of_nonneg_right _ (by linarith)
    nlinarith
  calc 2 * C * ((C + 1) * D * (J + 1) + B * l) ≤ 2 * C * (C * C * J / 4 + J / 4) := by
        gcongr
    _ = C ^ 3 * J / 2 + C * J / 2 := by ring
    _ ≤ C ^ 3 * J := by linarith

private lemma abelian_heights_le_of_log_lem {J l : ℝ} {T n C : ℕ} (hC : 6 ≤ C) (hT : 4 * (n + 2) * C ≤ T)
    (hl : Real.log 2 ≤ l) (matrix_eq_zero_lem_168 : (T : ℝ) * l ≤ J) : 2 * (n + 2) * (C : ℝ) ≤ J ∧ 1 ≤ J := by
  have h_log_eq_hyp_6 := Real.log_two_gt_d9
  have h1 : (4 * (n + 2) * C : ℝ) ≤ T := by exact_mod_cast hT
  have h2 : (T : ℝ) * (1 / 2) ≤ T * l := mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  have hC' : (6 : ℝ) ≤ C := by exact_mod_cast hC
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  have h_le_hyp_12202 : (2 : ℝ) * 2 * 6 ≤ 2 * (n + 2) * C :=
      mul_le_mul (by linarith) hC' (by norm_num) (by positivity)
  constructor <;> linarith

private lemma abelian_heights_le_lem_226 {J A C : ℝ} {n s : ℕ} (hs : 0 < s) (h_lt_hyp_1466 : 0 ≤ J) (core_arithmetic_eq_lem_15176 : J / (n + 2) ≤ A)
    (hC : 2 * (n + 2) * C ≤ J) : J / ((2 * (n + 2) : ℕ) : ℝ) ≤ s * A - C := by
  have h_ne_zero_hyp_1368 : 0 ≤ A := le_trans (div_nonneg h_lt_hyp_1466 (by positivity)) core_arithmetic_eq_lem_15176
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hsA : A ≤ s * A := le_mul_of_one_le_left h_ne_zero_hyp_1368 hs1
  have h_le_hyp_1738 : J / (n + 2) = J / (2 * (n + 2)) + J / (2 * (n + 2)) := by
    field_simp; ring
  have h_le_hyp_9172 : C ≤ J / (2 * (n + 2)) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  push_cast
  linarith

private lemma sum_le_of_card_lem_2 {ι : Type} [Fintype ι] (h : ι → ℝ) {C B T d : ℕ} {J l : ℝ}
    (h_abs_hyp_36 : ∀ i, h i ≤ ((C + 1 : ℕ) : ℝ) * (d : ℝ) ^ 2 * (J + 1) + (B : ℝ) * l)
    (hcard : Fintype.card ι ≤ 2 * C) (hC : 1 ≤ C) (hD : 16 * d ^ 2 ≤ C) (matrix_eq_zero_lem_168 : 1 ≤ J) (hl : 0 ≤ l)
    (h_le_hyp_9770 : 4 * B ≤ T) (hT : (T : ℝ) * l ≤ J) : ∑ i, h i ≤ ((C ^ 3 : ℕ) : ℝ) * J := by
  have prop_fld_1538 : 0 ≤ ((C + 1 : ℕ) : ℝ) * (d : ℝ) ^ 2 * (J + 1) + (B : ℝ) * l := by
    have : (0 : ℝ) ≤ J + 1 := by linarith
    positivity
  have h_card_le_hyp_198 : (Fintype.card ι : ℝ) ≤ 2 * (C : ℝ) := by exact_mod_cast hcard
  have hD' : 16 * (d : ℝ) ^ 2 ≤ C := by exact_mod_cast hD
  have hC' : (1 : ℝ) ≤ C := by exact_mod_cast hC
  have hB : ((4 * B : ℕ) : ℝ) * l ≤ J := abelian_heights_le_lem_872 h_le_hyp_9770 hl hT
  push_cast at hB ⊢
  calc ∑ i, h i ≤ ∑ _i : ι, (((C : ℝ) + 1) * (d : ℝ) ^ 2 * (J + 1) + (B : ℝ) * l) :=
        Finset.sum_le_sum fun i _ => by have := h_abs_hyp_36 i; push_cast at this; exact this
    _ = (Fintype.card ι : ℝ) * (((C : ℝ) + 1) * (d : ℝ) ^ 2 * (J + 1) + (B : ℝ) * l) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ 2 * (C : ℝ) * (((C : ℝ) + 1) * (d : ℝ) ^ 2 * (J + 1) + (B : ℝ) * l) := by
        push_cast at prop_fld_1538
        exact mul_le_mul_of_nonneg_right h_card_le_hyp_198 prop_fld_1538
    _ ≤ (C : ℝ) ^ 3 * J := abelian_heights_le_lem_888 hC' (by positivity) hD' matrix_eq_zero_lem_168 (by linarith)

private lemma abelian_heights_le_lem_688 {m κ T : ℕ} {c l J : ℝ} (h1 : c ≤ κ * l) (h_le_hyp_7224 : m * κ ≤ T) (hl : 0 ≤ l)
    (hT : (T : ℝ) * l ≤ J) : (m : ℝ) * c ≤ J :=
  calc (m : ℝ) * c ≤ m * (κ * l) := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
    _ = ((m * κ : ℕ) : ℝ) * l := by push_cast; ring
    _ ≤ J := abelian_heights_le_lem_872 h_le_hyp_7224 hl hT

private lemma sum_eq_lem_1176 {X b s r d : ℕ} {a : Fin d → ℚ} (S : WittSubspaceNs940.MatrixLinearStateNs X b s r a)
    (p q : Fin s ⊕ Fin r) :
    ∑ l, (S.left p l : ℚ) * S.right l q = if p = q then 1 else 0 := by
  have := congrFun (congrFun S.inv.1 p) q
  rw [Matrix.mul_apply, Matrix.one_apply] at this
  split_ifs at this ⊢ <;> exact_mod_cast this

private lemma sum_eq_lem_1528 {X b s r d : ℕ} {a : Fin d → ℚ} (S : WittSubspaceNs940.MatrixLinearStateNs X b s r a)
    (w : Fin s → Fin r → ℚ) (c j : Fin s) :
    ∑ l, sumDef_548 S w c l * (S.left (.inl j) l : ℚ) = if c = j then 1 else 0 := by
  have e : ∀ l, sumDef_548 S w c l * (S.left (.inl j) l : ℚ) =
      (S.left (.inl j) l : ℚ) * S.right l (.inl c) +
        ∑ i, w c i / S.scale * ((S.left (.inl j) l : ℚ) * S.right l (.inr i)) := by
    intro l
    unfold sumDef_548
    rw [add_mul, Finset.sum_mul]
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun _ _ => by ring
  simp_rw [e, Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, sum_eq_lem_1176]
  simp only [reduceCtorEq, ite_false, mul_zero, Finset.sum_const_zero, add_zero, Sum.inl.injEq]
  exact if_congr eq_comm rfl rfl

private lemma lin_indep_matrix_prop_lem {X b s r d : ℕ} {a : Fin d → ℚ} (S : WittSubspaceNs940.MatrixLinearStateNs X
    b s r a)
    (w : Fin s → Fin r → ℚ) : LinearIndependent ℚ (Matrix.of (sumDef_548 S w)).row := by
  rw [Fintype.linearIndependent_iff]
  intro g hg j
  have h0 : ∀ l, ∑ c, g c * sumDef_548 S w c l = 0 := by
    intro l
    have := congrFun hg l
    simpa [Matrix.row, Finset.sum_apply] using this
  calc g j = ∑ c, g c * (if c = j then 1 else 0) := by simp
    _ = ∑ c, g c * ∑ l, sumDef_548 S w c l * (S.left (.inl j) l : ℚ) := by
        simp_rw [sum_eq_lem_1528]
    _ = ∑ l, (∑ c, g c * sumDef_548 S w c l) * (S.left (.inl j) l : ℚ) := by
        simp_rw [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]; simp_rw [mul_assoc]
    _ = 0 := by simp [h0]

theorem abelian_heights_eq_lem_2828 : AbelianHeightsNs546 := by
  intro val_fld_6544 h_step_hyp_11562 h_step_hyp_24468 h_le_hyp_10642 h_finrank_le_hyp_18 h_step_hyp_22306 h_step_hyp_61142 d n L m X s r F _ _ x₀ S hd hx0 hx1 hsr hs hX hL h_step_hyp_43232 h_le_hyp_6646
  have h_le_hyp_4848 := abelian_heights_le_lem_744 d
  have h_eq_hyp_7304 := abelian_heights_le_lem_1006 d
  have hbase := abelian_heights_le_lem_770 d L
  have matrix_linear_eq_lem_5150 := abelian_heights_le_lem_512 d L
  obtain ⟨h_step_hyp_7918, h_eq_hyp_3444⟩ := abelian_heights_le_lem_334 d n L
  have hX1 : 1 ≤ X := by omega
  have h_finrank_le_hyp_120 : d ≤ 2 ^ 2 ^ L :=
    calc d ≤ L := by omega
      _ ≤ 2 ^ L := Nat.lt_two_pow_self.le
      _ ≤ 2 ^ 2 ^ L := Nat.lt_two_pow_self.le
  have hdb : d ≤ (2 ^ 2 ^ L + 2) ^ 3 := h_finrank_le_hyp_120.trans
      (le_trans (Nat.le_add_right _ 2) (Nat.le_self_pow (by norm_num) _))
  have h_le_hyp_2576 : 1 ≤ 2 ^ 2 ^ abelianHeightsDef_446 d n L := Nat.one_le_two_pow
  have h_le_hyp_5262 : (4 * (wittSubspaceDef_38 d + 1) * ((2 ^ 2 ^ L + 2) ^ 3 + 1)) ^ 16 ^ (d + 1) ≤
      2 ^ 2 ^ abelianHeightsDef_446 d n L :=
    calc (4 * (wittSubspaceDef_38 d + 1) * ((2 ^ 2 ^ L + 2) ^ 3 + 1)) ^ 16 ^ (d + 1)
        ≤ (2 ^ (6 * ((d + 3) * (d + 3)) + 3 * 2 ^ L + 7)) ^ 16 ^ (d + 1) :=
            Nat.pow_le_pow_left hbase _
      _ = 2 ^ ((6 * ((d + 3) * (d + 3)) + 3 * 2 ^ L + 7) * 2 ^ (4 * (d + 1))) := by
        rw [← pow_mul, pow_mul 2 4]; norm_num
      _ ≤ 2 ^ (2 ^ (L + 8 * (d + 3)) * 2 ^ (4 * (d + 1))) :=
        Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right _ matrix_linear_eq_lem_5150)
      _ = 2 ^ 2 ^ (L + 8 * (d + 3) + 4 * (d + 1)) := by rw [← pow_add]
      _ ≤ 2 ^ 2 ^ abelianHeightsDef_446 d n L :=
        Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega))
  have h_le_hyp_14848 : (m + 2) * 2 ^ 2 ^ abelianHeightsDef_446 d n L ≤ (m + 2) ^ 2 ^ 2 ^ abelianHeightsDef_446 d n L := by
    have := abelian_heights_le_lem_550 m (2 ^ 2 ^ abelianHeightsDef_446 d n L - 1)
    rwa [Nat.sub_add_cancel h_le_hyp_2576] at this
  have val_fld_5822 : m * (4 * (wittSubspaceDef_38 d + 1) * ((2 ^ 2 ^ L + 2) ^ 3 + 1)) ^ 16 ^ (d + 1) ≤
      (m + 2) ^ 2 ^ 2 ^ abelianHeightsDef_446 d n L :=
    le_trans (Nat.mul_le_mul (Nat.le_add_right m 2) h_le_hyp_5262) h_le_hyp_14848
  have h_le_hyp_8556 : 2 ^ 2 ^ abelianHeightsDef_446 d n L ≤ (m + 2) ^ 2 ^ 2 ^ abelianHeightsDef_446 d n L :=
    le_trans (Nat.le_mul_of_pos_left _ (by omega)) h_le_hyp_14848
  have val_fld_6406 : 4 * (n + 2) * wittSubspaceDef_38 d ≤ (m + 2) ^ 2 ^ 2 ^ abelianHeightsDef_446 d n L :=
    le_trans (le_trans h_eq_hyp_3444 (Nat.lt_two_pow_self.le.trans Nat.lt_two_pow_self.le)) h_le_hyp_8556
  have val_fld_5644 : 4 * (wittSubspaceDef_38 d + 3 * (2 ^ 2 ^ L + 2) ^ 3 + 1) ≤
      (m + 2) ^ 2 ^ 2 ^ abelianHeightsDef_446 d n L := by
    refine le_trans ?_ (le_trans (Nat.le_self_pow (by positivity) _) (h_le_hyp_5262.trans h_le_hyp_8556))
    exact abelian_heights_le_lem_386 (by omega)
  have h_diff_on_diff_hyp_36 : 0 ≤ Real.log X := Real.log_nonneg (by exact_mod_cast hX1)
  have h_log_le_hyp_104 : Real.log 2 ≤ Real.log X := Real.log_le_log (by norm_num) (by exact_mod_cast hX)
  have h_lt_hyp_1466 : 0 ≤ AbcStatement.ht x₀ := le_trans (mul_nonneg (Nat.cast_nonneg _) h_diff_on_diff_hyp_36) h_le_hyp_6646
  obtain ⟨hJC, hJ1⟩ := abelian_heights_le_of_log_lem h_le_hyp_4848 val_fld_6406 h_log_le_hyp_104 h_le_hyp_6646
  by_cases hz : ∃ i, S.combinatorics_graph_eq_of_finrank_lem i = 0
  · obtain ⟨i, hi⟩ := hz
    refine ⟨MvPolynomial.X i, X_ne_zero i,
        ⟨by rw [totalDegree_X]; exact h_le_hyp_2576, fun a => ?_⟩, by simp [hi]⟩
    rw [coeff_X]
    split_ifs <;> simp [Arithmetic2.artinGaloisDef, h_lt_hyp_1466]
  simp only [not_exists] at hz
  obtain ⟨S', h_step_hyp_10212, h_step_hyp_37360⟩ := val_fld_6544 X (2 ^ 2 ^ L) s r d (WittSubspaceNs940.coeffDef_90 d x₀) S hX
      (by omega)
  set w : Fin s → Fin r → ℚ := fun c i =>
    -((S'.eqn i).sum fun k P => aeval S'.combinatorics_graph_eq_of_finrank_lem (pderiv c P) * mvpolyPolyDef_66 S' i ^ k) /
      (S'.eqn i).derivative.eval₂ (aeval S'.combinatorics_graph_eq_of_finrank_lem).toRingHom (mvpolyPolyDef_66 S' i) with hw
  have h_step_hyp_16566 : PolynomialRingsLinearNs S' w := fun i => ⟨h_step_hyp_37360 i, fun c => by
    simp only [hw]
    rw [mul_div_assoc', mul_neg, neg_div, mul_div_cancel_left₀ _ (h_step_hyp_37360 i), neg_add_cancel]⟩
  obtain ⟨N, ξ, hN, hξ, h_eq_hyp_1620⟩ := h_step_hyp_22306 d
  rcases h_step_hyp_11562 X _ (wittSubspaceDef_38 d) s r d N (WittSubspaceNs940.coeffDef_90 d x₀) S' w ξ hX hsr hdb h_step_hyp_16566 hξ with
      hrel | h_mem_hyp_3662
  ·
    obtain ⟨H, h_ne_zero_hyp_280, ⟨h_tot_deg_hyp_2, h_step_hyp_5034⟩, h_eq_hyp_7448⟩ := hrel
    rw [← h_step_hyp_10212]
    refine ⟨H, h_ne_zero_hyp_280, ⟨h_tot_deg_hyp_2.trans h_le_hyp_5262, fun a => ?_⟩, h_eq_hyp_7448⟩
    exact abelian_heights_le_lem_688 (log_coeff_le_of_mvpoly_poly_lem_2 H a hX1 h_step_hyp_5034) val_fld_5822 h_diff_on_diff_hyp_36 h_le_hyp_6646
  ·
    have hG := h_eq_hyp_1620 F x₀ s (Matrix.of (sumDef_548 S' w)) hd hx0 hx1
      (lin_indep_matrix_prop_lem S' w) h_mem_hyp_3662
    have hnz : ∀ i, S'.combinatorics_graph_eq_of_finrank_lem i ≠ 0 := by rw [h_step_hyp_10212]; exact hz
    obtain ⟨r', ρ, x, V, f, hr', h_step_hyp_61770, hρ, h_step_hyp_5298, hx, htan, h_step_hyp_20650, hxf, hxP⟩ :=
      h_step_hyp_24468 X _ (wittSubspaceDef_38 d) s r d N (WittSubspaceNs940.coeffDef_90 d x₀) S' w ξ hX hsr hdb h_step_hyp_16566 hξ hnz
    have hle : AbcStatement.ht x₀ / ((2 * (n + 2) : ℕ) : ℝ) ≤
        s * (AbcStatement.ht x₀ - AbcStatement.logarithmicRadical x₀ - Real.log |(discr F : ℝ)| / d) - wittSubspaceDef_38 d :=
      abelian_heights_le_lem_226 hs h_lt_hyp_1466 h_step_hyp_43232 hJC
    have hG' : IsInfPlaceFinPlaceFinrankExistsPred4 x V (AbcStatement.ht x₀ / ((2 * (n + 2) : ℕ) : ℝ)) := by
      refine h_finrank_le_hyp_18 (Fin s) _ (Fin s ⊕ Fin r') f x V _ _ hle ?_
      have e1 : x ∘ f = fun i : {i // aeval (WittSubspaceNs940.coeffDef_90 d x₀) (ξ i) ≠ 0} =>
          aeval (WittSubspaceNs940.coeffDef_90 d x₀) (ξ i) :=
        funext fun i => (hxf i).1
      have e2 : V.submatrix id f = Matrix.of
          fun b (i : {i // aeval (WittSubspaceNs940.coeffDef_90 d x₀) (ξ i) ≠ 0}) =>
          ∑ l, aeval (WittSubspaceNs940.coeffDef_90 d x₀) (pderiv l (ξ i)) * Matrix.of (sumDef_548 S' w) b
              l := by
        ext b i
        simp [Matrix.submatrix_apply, (hxf i).2 b]
      rw [e1, e2]
      exact hG
    have h_abs_hyp_36 : ∀ l, Height.logHeight₁ (x l) ≤
        ((wittSubspaceDef_38 d + 1 : ℕ) : ℝ) * (d : ℝ) ^ 2 * (AbcStatement.ht x₀ + 1) +
          ((wittSubspaceDef_38 d + 3 * (2 ^ 2 ^ L + 2) ^ 3 + 1 : ℕ) : ℝ) * Real.log X := by
      intro l
      obtain ⟨P, h_eq_hyp_4996, hPl, hPx⟩ := hxP l
      rw [hPx]
      exact h_le_hyp_10642 X _ _ d F x₀ P hd hX h_eq_hyp_4996 hPl
    have hcard : Fintype.card (Fin s ⊕ Fin r') ≤ 2 * wittSubspaceDef_38 d := by
      have : 16 * d ≤ 16 * d ^ 2 := Nat.mul_le_mul_left 16 (Nat.le_self_pow two_ne_zero d)
      simp only [Fintype.card_sum, Fintype.card_fin]
      omega
    have hsum := sum_le_of_card_lem_2 (fun l => Height.logHeight₁ (x l)) h_abs_hyp_36 hcard
        (by omega) h_eq_hyp_7304 hJ1 h_diff_on_diff_hyp_36 val_fld_5644 h_le_hyp_6646
    have hk : 2 * (n + 2) ≤ 2 ^ (L + 8 * (d + 3)) :=
      calc 2 * (n + 2) ≤ 2 * 2 ^ (n + 2) := Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le
        _ = 2 ^ (n + 3) := by rw [pow_succ]; ring
        _ ≤ 2 ^ (L + 8 * (d + 3)) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hsK : s + r' ≤ wittSubspaceDef_38 d ^ 3 := by
      have : 2 * wittSubspaceDef_38 d ≤ wittSubspaceDef_38 d ^ 3 := abelian_heights_le_lem_196 (by omega)
      have h2 : s + r' ≤ 2 * wittSubspaceDef_38 d := by simpa using hcard
      omega
    have h_le_hyp_10960 : ∀ i, WittSubspaceNs940.ConvexMeasurePermNs X (2 ^ 2 ^ (L + 8 * (d + 3))) (ρ i) ∧ aeval x (ρ i) = 0 :=
        fun i =>
      ⟨core_arithmetic_le_lem_6308 hX1 (hbase.trans (Nat.pow_le_pow_right (by norm_num) matrix_linear_eq_lem_5150)) (hρ i).1, (hρ i).2⟩
    have hrel := h_step_hyp_61142 (wittSubspaceDef_38 d ^ 3) (2 * (n + 2)) (L + 8 * (d + 3)) m
        (by omega) hk s r' X ρ x V
      (AbcStatement.ht x₀) hs hr' hsK hX h_le_hyp_10960 h_step_hyp_5298 hx htan h_le_hyp_6646 hsum hG'
    have e : (fun i => x (.inl i)) = S.combinatorics_graph_eq_of_finrank_lem := funext fun i => (h_step_hyp_20650 i).trans (congrFun h_step_hyp_10212 i)
    rw [e] at hrel
    exact hrel

end ExplicitBounds.PolynomialRingsNs1930.AbelianHeightsNs338
