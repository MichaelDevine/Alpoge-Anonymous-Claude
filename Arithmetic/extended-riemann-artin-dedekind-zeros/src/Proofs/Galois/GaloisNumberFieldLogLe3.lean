module
public import Proofs.Measure.MeasureGaloisNumberFieldDefs2
public import Proofs.Measure.MeasureGaloisNumberFieldEq60
public import Proofs.NumberField.NumberFieldEq6
public import Proofs.Galois.GaloisNumberFieldAlgHom25
public import Proofs.Galois.GaloisNumberFieldAlgHom18

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3401.GaloisNumberFieldNs100
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833 aux_sym_9833.Field aux_sym_10207.AuxNs316

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem aux_decl_217 (E : AuxNs3964 L) :
    (100 : ℝ) ≤ E.Z ∧ (5 : ℝ) ≤ (E.P : ℝ) ∧ (E.P : ℝ) ≤ E.Z ∧ 1 ≤ Fintype.card E.w.D ∧
      (Fintype.card E.w.D : ℝ) ≤ E.Z ∧ E.w.aux_sym_9065 ^ 4 ≤ E.Z := by
  have aux_sym_5944 : (100 : ℝ) ≤ E.Z := E.aux_sym_5516
  have h_step_25930 : (5 : ℝ) ≤ (E.P : ℝ) := by exact_mod_cast E.aux_sym_10850
  have aux_sym_1538 : 1 ≤ Fintype.card E.w.D := aux_sym_9833.Field.AuxNs305.AuxNs1686.card_le_lem_2 E.w
  have h_step_53568 : (Fintype.card E.w.D : ℝ) ≤ E.w.aux_sym_9065 := aux_sym_9833.Field.AuxNs305.AuxNs1686.card_le_lem_138 E.w
  have h_step_18879 : (1 : ℝ) ≤ E.w.aux_sym_9065 := le_trans (by exact_mod_cast aux_sym_1538) h_step_53568
  have h_step_49661 := E.aux_sym_5715
  refine ⟨aux_sym_5944, h_step_25930, ?_, aux_sym_1538, ?_, ?_⟩
  · exact le_trans (le_self_pow₀ (by linarith) (by omega)) E.pow_le
  · exact h_step_53568.trans (le_trans (le_self_pow₀ h_step_18879 (by norm_num)) h_step_49661)
  · exact le_trans (pow_le_pow_right₀ h_step_18879 (by norm_num)) h_step_49661

theorem aux_sym_7415 (E : AuxNs3964 L) (hcR : 1 ≤ E.aux_sym_2847) :
    1 ≤ E.g.β ∧ E.sc.T ≤ E.g.β * E.sc.T ∧ E.g.β ≤ E.g.β * E.sc.T ∧ E.g.β * E.sc.T ≤ E.sc.lo ∧
      (E.g.β * E.sc.T) ^ E.aux_sym_2847 ≤ E.sc.lo ∧ E.g.β⁻¹ ≤ E.sc.τ ∧ E.sc.Y ≤ 2 * E.sc.lo := by
  obtain ⟨⟨⟨-, h_step_37521⟩, -, -, h_step_49283, h_step_36733, -, -, -, h_step_54713⟩, -⟩ := E.aux_sym_7415
  have aux_sym_9572 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.aux_sym_5686
  have h_step_10953 : 1 ≤ E.g.β := le_trans (one_le_pow₀ aux_sym_9572) h_step_49283
  have h_step_17974 : 1 ≤ E.g.β * E.sc.T := one_le_mul_of_one_le_of_one_le h_step_10953 aux_sym_9572
  refine ⟨h_step_10953, le_mul_of_one_le_left (by linarith) h_step_10953, le_mul_of_one_le_right (by linarith) aux_sym_9572,
    le_trans (le_self_pow₀ h_step_17974 (by omega)) h_step_36733, h_step_36733, h_step_37521, h_step_54713⟩

theorem aux_le_lem_6652 (E : AuxNs3964 L) (hcR : 1 ≤ E.aux_sym_2847) :
    1 ≤ E.υ ∧ (E.υ : ℝ) ≤ E.Z / 5 + 1 ∧ E.sc.lo ≤ (E.P : ℝ) ^ E.υ ∧ 100 ≤ E.sc.lo := by
  obtain ⟨aux_sym_5944, h_step_25930, -, -, -, -⟩ := aux_decl_217 E
  obtain ⟨-, h_step_12965, -, h_step_16761, -, -, -⟩ := aux_sym_7415 E hcR
  have hP0 : (0 : ℝ) < (E.P : ℝ) := by linarith
  have h_step_49552 : (100 : ℝ) ≤ E.sc.T := E.sc.aux_sym_5686
  have h_step_13296 : 100 ≤ E.sc.lo := by linarith
  have h_step_26566 : E.sc.lo ≤ E.sc.lo ^ 2 := le_self_pow₀ (by linarith) (by norm_num)
  have h_step_49872 : E.sc.lo ^ 2 ≤ ((E.P : ℕ) : ℝ) ^ E.υ := E.fld_1571
  have h_step_41377 : ((E.P : ℕ) : ℝ) ^ E.υ ≤ (E.P : ℕ) * E.sc.lo ^ 2 := E.fld_189
  have h_step_33409 : 1 ≤ E.υ := by
    rcases Nat.eq_zero_or_pos E.υ with h | h
    · exfalso
      rw [h, pow_zero] at h_step_49872
      nlinarith
    · exact h
  have h_step_47664 : 1 ≤ Real.log (E.P : ℝ) := by
    rw [Real.le_log_iff_exp_le hP0]
    have := Real.exp_one_lt_d9
    linarith
  have h_step_12595 : (E.υ : ℝ) * Real.log (E.P : ℝ) ≤ Real.log (E.P : ℝ) + 2 * Real.sqrt E.Z := by
    have h1 : Real.log ((E.P : ℝ) ^ E.υ) ≤ Real.log ((E.P : ℝ) * E.sc.lo ^ 2) :=
      Real.log_le_log (pow_pos hP0 _) h_step_41377
    rw [Real.log_pow, Real.log_mul hP0.ne' (by positivity), Real.log_pow] at h1
    have := E.aux_sym_8071
    push_cast at h1
    linarith
  have hs := Real.sq_sqrt (by linarith : (0 : ℝ) ≤ E.Z)
  have h_step_37202 : 10 ≤ Real.sqrt E.Z := by
    rw [show (10 : ℝ) = Real.sqrt 100 by
      rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt aux_sym_5944
  refine ⟨h_step_33409, ?_, h_step_26566.trans h_step_49872, h_step_13296⟩
  have h_step_50552 : (0 : ℝ) ≤ (E.υ : ℝ) - 1 := by
    have : (1 : ℝ) ≤ E.υ := by exact_mod_cast h_step_33409
    linarith
  have h2 : ((E.υ : ℝ) - 1) * 1 ≤ ((E.υ : ℝ) - 1) * Real.log (E.P : ℝ) :=
    mul_le_mul_of_nonneg_left h_step_47664 h_step_50552
  have h3 : 2 * Real.sqrt E.Z ≤ E.Z / 5 := by nlinarith
  nlinarith

theorem aux_sym_3345 (E : AuxNs3964 L) (hcR : 1 ≤ E.aux_sym_2847) :
    E.sc.lo ≤ E.sc.Y ∧ E.sc.Y ≤ (E.P : ℝ) ^ (E.υ + 1) := by
  obtain ⟨-, h_step_25930, -, -, -, -⟩ := aux_decl_217 E
  obtain ⟨-, -, -, -, -, -, h_step_54713⟩ := aux_sym_7415 E hcR
  obtain ⟨-, -, h_step_344, -⟩ := aux_le_lem_6652 E hcR
  have hP0 : (0 : ℝ) < (E.P : ℝ) := by linarith
  refine ⟨?_, ?_⟩
  · obtain ⟨P', hP'⟩ : E.sc.ω.S.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      have := E.sc.ω.aux_sym_7409
      rw [h, Finset.sum_empty] at this
      exact zero_ne_one this
    exact (E.sc.aux_sym_7862 P' hP').1.trans (E.sc.aux_sym_7862 P' hP').2
  · rw [pow_succ]
    have h2 : ((E.P : ℝ)) ^ E.υ * 2 ≤ (E.P : ℝ) ^ E.υ * (E.P : ℝ) :=
      mul_le_mul_of_nonneg_left (by linarith) (pow_pos hP0 _).le
    linarith

theorem aux_le_lem_2529 (E : AuxNs3964 L) : E.Z ≤ (E.P : ℝ) ^ ⌈E.Z⌉₊ := by
  obtain ⟨-, h_step_25930, -, -, -, -⟩ := aux_decl_217 E
  have h1 : E.Z ≤ (⌈E.Z⌉₊ : ℝ) := Nat.le_ceil _
  have h2 : (⌈E.Z⌉₊ : ℝ) ≤ (2 : ℝ) ^ ⌈E.Z⌉₊ := by exact_mod_cast (Nat.lt_two_pow_self).le
  exact h1.trans (h2.trans (pow_le_pow_left₀ (by norm_num) (by linarith) _))

theorem aux_decl_961 (E : AuxNs3964 L) (hcR : 1 ≤ E.aux_sym_2847) {m r : ℕ} (h_step_38147 : (m : ℝ) ≤ E.Z) (h_step_25315 : (r : ℝ) ≤ E.Z ^ 3) :
    4 * E.υ * r + 2 * E.υ + (E.υ + 1) * m + ⌈E.Z ^ 2⌉₊ + 1 ≤ ⌈E.Z ^ 5⌉₊ ∧
      3 + 4 * ⌈E.Z⌉₊ + (E.υ + 1) * m + E.υ ≤ ⌈E.Z ^ 2⌉₊ := by
  obtain ⟨aux_sym_5944, -, -, -, -, -⟩ := aux_decl_217 E
  obtain ⟨-, h_step_7320, -, -⟩ := aux_le_lem_6652 E hcR
  have h_step_37083 : E.Z ^ 5 ≤ (⌈E.Z ^ 5⌉₊ : ℝ) := Nat.le_ceil _
  have h_step_10876 : E.Z ^ 2 ≤ (⌈E.Z ^ 2⌉₊ : ℝ) := Nat.le_ceil _
  have h_step_11384 : (⌈E.Z ^ 2⌉₊ : ℝ) < E.Z ^ 2 + 1 := Nat.ceil_lt_add_one (by positivity)
  have h_step_5672 : (⌈E.Z⌉₊ : ℝ) < E.Z + 1 := Nat.ceil_lt_add_one (by linarith)
  have h_step_35664 : (0 : ℝ) ≤ E.υ := by positivity
  have hr0 : (0 : ℝ) ≤ r := by positivity
  have hm0 : (0 : ℝ) ≤ m := by positivity
  have h_step_40066 : (E.υ : ℝ) * r ≤ (E.Z / 5 + 1) * E.Z ^ 3 := mul_le_mul h_step_7320 h_step_25315 hr0 (by positivity)
  have h_step_46955 : ((E.υ : ℝ) + 1) * m ≤ (E.Z / 5 + 2) * E.Z := mul_le_mul (by linarith) h_step_38147 hm0 (by positivity)
  have h_step_52626 : (0 : ℝ) ≤ E.Z ^ 3 := by positivity
  have h_step_41528 : E.Z ^ 5 = E.Z ^ 3 * E.Z * E.Z := by ring
  have hZ2 : E.Z ^ 2 * 100 ≤ E.Z ^ 3 := by nlinarith
  have h_step_1067 : E.Z ^ 3 * 100 ≤ E.Z ^ 3 * E.Z := mul_le_mul_of_nonneg_left aux_sym_5944 h_step_52626
  have h_step_25298 : E.Z ^ 3 * E.Z * 100 ≤ E.Z ^ 3 * E.Z * E.Z :=
    mul_le_mul_of_nonneg_left aux_sym_5944 (by positivity)
  refine ⟨?_, ?_⟩
  · have : (4 * E.υ * r + 2 * E.υ + (E.υ + 1) * m + ⌈E.Z ^ 2⌉₊ + 1 : ℝ) ≤ ⌈E.Z ^ 5⌉₊ := by
      nlinarith
    exact_mod_cast this
  · have : (3 + 4 * ⌈E.Z⌉₊ + (E.υ + 1) * m + E.υ : ℝ) ≤ ⌈E.Z ^ 2⌉₊ := by
      nlinarith
    exact_mod_cast this

theorem log_card_le_lem_50 (E : AuxNs3964 L) {a : ℝ} (ha0 : 0 ≤ a) (ha : a ≤ E.Z ^ 3 + 2) {k q : ℕ}
    (hk : (k : ℝ) ≤ 3 * E.Z ^ 5) (aux_sym_2439 : 0 < q) (hq : (q : ℝ) ≤ (E.P : ℝ) ^ k) :
    a * (Fintype.card E.w.D : ℝ) * Real.log q ≤ E.Z ^ 12 := by
  obtain ⟨aux_sym_5944, h_step_25930, h_step_8033, -, h_step_29461, -⟩ := aux_decl_217 E
  have hP0 : (0 : ℝ) < (E.P : ℝ) := by linarith
  have aux_sym_1386 : (1 : ℝ) ≤ q := by exact_mod_cast aux_sym_2439
  have h_step_7959 : Real.log q ≤ k * Real.log (E.P : ℝ) := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by linarith) hq
  have h_step_660 : Real.log (E.P : ℝ) ≤ E.Z := (Real.log_le_sub_one_of_pos hP0).trans (by linarith)
  have h_step_32110 : 0 ≤ Real.log (E.P : ℝ) := Real.log_nonneg (by linarith)
  have h_step_31768 : 0 ≤ Real.log q := Real.log_nonneg aux_sym_1386
  have hk' : (k : ℝ) * Real.log (E.P : ℝ) ≤ 3 * E.Z ^ 5 * E.Z :=
    mul_le_mul hk h_step_660 h_step_32110 (by positivity)
  have h_step_52626 : 2 ≤ E.Z ^ 3 := le_trans (by norm_num) (le_trans aux_sym_5944 (le_self_pow₀ (by linarith) (by norm_num)))
  calc a * (Fintype.card E.w.D : ℝ) * Real.log q ≤ (2 * E.Z ^ 3) * E.Z * (3 * E.Z ^ 5 * E.Z) := by
        gcongr
        · linarith
        · linarith
    _ = 6 * E.Z ^ 10 := by ring
    _ ≤ E.Z ^ 2 * E.Z ^ 10 := by gcongr; nlinarith
    _ = E.Z ^ 12 := by ring

theorem aux_le_lem_2436 (E : AuxNs3964 L) : 125 * E.Z ^ 4 ≤ (E.P : ℝ) ^ (3 + 4 * ⌈E.Z⌉₊) := by
  obtain ⟨aux_sym_5944, h_step_25930, -, -, -, -⟩ := aux_decl_217 E
  have h1 := aux_le_lem_2529 E
  calc 125 * E.Z ^ 4 ≤ (E.P : ℝ) ^ 3 * ((E.P : ℝ) ^ ⌈E.Z⌉₊) ^ 4 := by
        gcongr
        · calc (125 : ℝ) = 5 ^ 3 := by norm_num
            _ ≤ (E.P : ℝ) ^ 3 := by gcongr
    _ = (E.P : ℝ) ^ (3 + 4 * ⌈E.Z⌉₊) := by ring

theorem card_le_lem_289 (E : AuxNs3964 L) (hcR : 1 ≤ E.aux_sym_2847) {m r : ℕ} (h_step_38147 : (m : ℝ) ≤ E.Z)
    (h_step_25315 : (r : ℝ) ≤ E.Z ^ 3) {Q : ℝ} (hQ : (E.P : ℝ) ^ ⌈E.Z ^ 2⌉₊ ≤ Q) {x : ℝ} (hx0 : 0 ≤ x)
    (hx : x ≤ E.sc.Y) :
    4 * ((r : ℝ) + 1) * (Fintype.card E.w.D : ℝ) * x ^ m / Q ≤ E.sc.τ / 8 := by
  obtain ⟨aux_sym_5944, h_step_25930, -, -, h_step_29461, -⟩ := aux_decl_217 E
  obtain ⟨h_step_10953, h_step_12965, h_step_12443, h_step_16761, -, h_step_37521, -⟩ := aux_sym_7415 E hcR
  obtain ⟨-, -, h_step_344, -⟩ := aux_le_lem_6652 E hcR
  obtain ⟨-, hY⟩ := aux_sym_3345 E hcR
  obtain ⟨-, hN2⟩ := aux_decl_961 E hcR h_step_38147 h_step_25315
  have hP0 : (0 : ℝ) < (E.P : ℝ) := by linarith
  have hP1 : (1 : ℝ) ≤ (E.P : ℝ) := by linarith
  have h_step_17208 : 0 < Q := lt_of_lt_of_le (pow_pos hP0 _) hQ
  have h_step_45916 : 0 < E.g.β := by linarith
  have hA : 32 * (((r : ℝ) + 1) * (Fintype.card E.w.D : ℝ)) ≤ 125 * E.Z ^ 4 := by
    have h1 : ((r : ℝ) + 1) * (Fintype.card E.w.D : ℝ) ≤ (2 * E.Z ^ 3) * E.Z := by
      have h_step_52626 : 1 ≤ E.Z ^ 3 := by nlinarith
      gcongr
      linarith
    nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ E.Z) 4]
  have hxm : x ^ m ≤ (E.P : ℝ) ^ ((E.υ + 1) * m) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ hx0 (hx.trans hY) m
  have h_step_617 : E.g.β ≤ (E.P : ℝ) ^ E.υ := h_step_12443.trans (h_step_16761.trans h_step_344)
  have key : 32 * (((r : ℝ) + 1) * (Fintype.card E.w.D : ℝ)) * x ^ m * E.g.β ≤ Q := by
    calc 32 * (((r : ℝ) + 1) * (Fintype.card E.w.D : ℝ)) * x ^ m * E.g.β
        ≤ (E.P : ℝ) ^ (3 + 4 * ⌈E.Z⌉₊) * (E.P : ℝ) ^ ((E.υ + 1) * m) * (E.P : ℝ) ^ E.υ := by
          gcongr
          exact hA.trans (aux_le_lem_2436 E)
      _ = (E.P : ℝ) ^ (3 + 4 * ⌈E.Z⌉₊ + (E.υ + 1) * m + E.υ) := by ring
      _ ≤ (E.P : ℝ) ^ ⌈E.Z ^ 2⌉₊ := pow_le_pow_right₀ hP1 hN2
      _ ≤ Q := hQ
  rw [div_le_iff₀ h_step_17208]
  have h2 : 32 * (((r : ℝ) + 1) * (Fintype.card E.w.D : ℝ)) * x ^ m ≤ E.g.β⁻¹ * Q := by
    rw [le_inv_mul_iff₀ h_step_45916]
    linarith
  have h3 : E.g.β⁻¹ * Q ≤ E.sc.τ * Q := mul_le_mul_of_nonneg_right h_step_37521 h_step_17208.le
  nlinarith

theorem aux_le_lem_4381 (E : AuxNs3964 L) (hcR : 1 ≤ E.aux_sym_2847) {c m r : ℕ} (hc : c ≤ E.aux_sym_2847) (h_step_38147 : (m : ℝ) ≤ E.Z)
    (h_step_25315 : (r : ℝ) ≤ E.Z ^ 3) {Q : ℝ} (hQ : (E.P : ℝ) ^ ⌈E.Z ^ 2⌉₊ ≤ Q) :
    E.sc.Y ^ m * (E.g.β * E.sc.T) ^ c ≤ Q := by
  obtain ⟨aux_sym_5944, h_step_25930, -, -, -, -⟩ := aux_decl_217 E
  obtain ⟨h_step_10953, -, -, -, h_step_36733, -, -⟩ := aux_sym_7415 E hcR
  obtain ⟨-, -, h_step_344, h_step_13296⟩ := aux_le_lem_6652 E hcR
  obtain ⟨h_step_40926, hY⟩ := aux_sym_3345 E hcR
  obtain ⟨-, hN2⟩ := aux_decl_961 E hcR h_step_38147 h_step_25315
  have hP1 : (1 : ℝ) ≤ (E.P : ℝ) := by linarith
  have aux_sym_9572 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.aux_sym_5686
  have h_step_17974 : 1 ≤ E.g.β * E.sc.T := one_le_mul_of_one_le_of_one_le h_step_10953 aux_sym_9572
  calc E.sc.Y ^ m * (E.g.β * E.sc.T) ^ c ≤ (E.P : ℝ) ^ ((E.υ + 1) * m) * (E.P : ℝ) ^ E.υ := by
        gcongr
        · rw [pow_mul]; exact pow_le_pow_left₀ (by linarith) hY m
        · exact (pow_le_pow_right₀ h_step_17974 hc).trans (h_step_36733.trans h_step_344)
    _ = (E.P : ℝ) ^ ((E.υ + 1) * m + E.υ) := by ring
    _ ≤ (E.P : ℝ) ^ ⌈E.Z ^ 2⌉₊ := pow_le_pow_right₀ hP1 (by omega)
    _ ≤ Q := hQ

theorem card_le_lem_76 (E : AuxNs3964 L) (hcR : 1 ≤ E.aux_sym_2847) {c r : ℕ} (hc : c ≤ E.aux_sym_2847) (h_step_25315 : (r : ℝ) ≤ E.Z ^ 3)
    (hT : E.Z ^ 12 ≤ E.sc.T) :
    E.sc.T ^ c ≤ (E.P : ℝ) ^ E.υ ∧
      8 * ((r : ℝ) + 1) * (Fintype.card E.w.D : ℝ) / (E.P : ℝ) ^ E.υ ≤ E.sc.τ ∧
      E.w.aux_sym_9065 ^ 4 * (E.P : ℝ) ≤ (E.P : ℝ) ^ E.υ := by
  obtain ⟨aux_sym_5944, h_step_25930, h_step_8033, -, h_step_29461, h_step_34428⟩ := aux_decl_217 E
  obtain ⟨h_step_10953, h_step_12965, h_step_12443, h_step_16761, h_step_36733, h_step_37521, -⟩ := aux_sym_7415 E hcR
  obtain ⟨-, -, h_step_344, h_step_13296⟩ := aux_le_lem_6652 E hcR
  have hP0 : (0 : ℝ) < (E.P : ℝ) := by linarith
  have aux_sym_9572 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.aux_sym_5686
  have h_step_17974 : 1 ≤ E.g.β * E.sc.T := one_le_mul_of_one_le_of_one_le h_step_10953 aux_sym_9572
  have h_step_49872 : E.sc.lo ^ 2 ≤ ((E.P : ℕ) : ℝ) ^ E.υ := E.fld_1571
  have hZ2 : E.Z * E.Z ≤ E.Z ^ 12 := by
    rw [← pow_two]; exact pow_le_pow_right₀ (by linarith) (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · calc E.sc.T ^ c ≤ (E.g.β * E.sc.T) ^ c := by gcongr
      _ ≤ (E.g.β * E.sc.T) ^ E.aux_sym_2847 := pow_le_pow_right₀ h_step_17974 hc
      _ ≤ (E.P : ℝ) ^ E.υ := h_step_36733.trans h_step_344
  · have hu0 : 0 < (E.P : ℝ) ^ E.υ := pow_pos hP0 _
    have h_step_45916 : 0 < E.g.β := by linarith
    have hA : 8 * ((r : ℝ) + 1) * (Fintype.card E.w.D : ℝ) ≤ E.sc.T := by
      have h_step_52626 : 1 ≤ E.Z ^ 3 := by nlinarith
      have h1 : 8 * ((r : ℝ) + 1) * (Fintype.card E.w.D : ℝ) ≤ 8 * (2 * E.Z ^ 3) * E.Z := by
        gcongr
        linarith
      have h2 : 8 * (2 * E.Z ^ 3) * E.Z ≤ E.Z ^ 12 := by
        have : E.Z ^ 12 = E.Z ^ 4 * E.Z ^ 8 := by ring
        have h_step_21241 : 16 ≤ E.Z ^ 8 := by nlinarith [pow_le_pow_right₀ (by linarith : (1:ℝ) ≤ E.Z) (by norm_num : 1 ≤ 8)]
        nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ E.Z) 4]
      linarith
    rw [div_le_iff₀ hu0]
    have h1 : 8 * ((r : ℝ) + 1) * (Fintype.card E.w.D : ℝ) * E.g.β ≤ (E.P : ℝ) ^ E.υ := by
      calc 8 * ((r : ℝ) + 1) * (Fintype.card E.w.D : ℝ) * E.g.β ≤ (E.g.β * E.sc.T) * (E.g.β * E.sc.T) := by
            nlinarith
        _ = (E.g.β * E.sc.T) ^ 2 := by ring
        _ ≤ E.sc.lo ^ 2 := by gcongr
        _ ≤ _ := h_step_49872
    have h2 : 8 * ((r : ℝ) + 1) * (Fintype.card E.w.D : ℝ) ≤ E.g.β⁻¹ * (E.P : ℝ) ^ E.υ := by
      rw [le_inv_mul_iff₀ h_step_45916]; linarith
    have h3 : E.g.β⁻¹ * (E.P : ℝ) ^ E.υ ≤ E.sc.τ * (E.P : ℝ) ^ E.υ := mul_le_mul_of_nonneg_right h_step_37521 hu0.le
    linarith
  · have h1 : E.w.aux_sym_9065 ^ 4 * (E.P : ℝ) ≤ E.Z * E.Z := mul_le_mul h_step_34428 h_step_8033 hP0.le (by linarith)
    linarith

end aux_sym_10207.AuxNs3401.GaloisNumberFieldNs100

end
