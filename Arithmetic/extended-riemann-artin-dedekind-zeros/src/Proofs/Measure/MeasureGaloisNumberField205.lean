module

public import Proofs.Measure.MeasureGaloisNumberField204
public import Proofs.Measure.MeasureGaloisNumberField169
public import Proofs.Measure.MeasureGaloisNumberFieldExists6
public import Proofs.Galois.GaloisNumberFieldNnrealLe8
public import Proofs.Galois.GaloisNumberFieldNnreal15
public import Proofs.Galois.GaloisNumberFieldNnrealEq3
public import Proofs.Measure.MeasureLinIndepZmodEq2
public import Proofs.Measure.MeasureFinsetCard2

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs1799
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field aux_sym_10207.AuxNs3964

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem aux_lem_33213 (E : AuxNs3964 L) {m q : ℕ} {a : aux_sym_4209 L} (h : E.AuxNs2627 m a q) :
    AuxNs5212 E.w E.sc E.aux_sym_2847 E.B m a :=
  ⟨h.1, h.2.1, E.g, E.aux_sym_7415, E.fld_2971, h.2.2.2.1⟩

theorem aux_mem_lem_2345 (E : AuxNs3964 L) {m q : ℕ} [NeZero q] {a : aux_sym_4209 L} {X : aux_sym_1797 → aux_sym_8728 E.w.D q}
    (h : E.AuxNs2627 m a q) (hX : AuxNs2909 X) : (E.ℛ.aux_sym_3555 a q X, E.ℛ.aux_sym_3555 a q X) ∈ auxDef_2511 E.ℛ E.g :=
  ⟨m, q, inferInstance, a, a, X, h.1, h.2.1, h.2.2.2.1, h.2.2.2.1, h.2.2.2.2, hX, rfl⟩

theorem aux_mem_lem_2589 (E : AuxNs3964 L) (g : aux_sym_4202 aux_sym_247) (y u : E.w.W.M.F) (h : (y, u) ∈ auxDef_2511 E.ℛ E.g) :
    (g • y, g • u) ∈ auxDef_2511 E.ℛ E.g := by
  obtain ⟨m, q, hq, a, a', X, h1, h2, ha, ha', hadm, hX, he⟩ := h
  have hy : y = E.ℛ.aux_sym_3555 a q X := congrArg Prod.fst he
  have hu : u = E.ℛ.aux_sym_3555 a' q X := congrArg Prod.snd he
  refine ⟨m, q, hq, a, a', aux_decl_574 g X, h1, h2, ha, ha', hadm, hX.aux_decl_574 g, ?_⟩
  rw [hy, hu, E.ℛ.eqv ⟨h1, h2, E.g, E.aux_sym_7415, E.fld_2971, ha⟩ hadm g X hX,
    E.ℛ.eqv ⟨h1, h2, E.g, E.aux_sym_7415, E.fld_2971, ha'⟩ hadm g X hX]

theorem aux_sym_314 : ∀ k : ℕ, ∃ c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c →
    ∀ (m q : ℕ) [NeZero q] (a : aux_sym_4209 L) (X : aux_sym_1797 → aux_sym_8728 E.w.D q) {Γ : Type} [Fintype Γ] (T' : aux_sym_1797 → Γ)
      (z v : E.w.W.M.F), E.AuxNs2627 m a q → AuxNs2909 (fun ω => (X ω, T' ω)) → aux_sym_34 T' z → aux_sym_34 T' v → E.AuxNs458 z →
      E.AuxNs458 v → aux_sym_6129 (E.S.aux_sym_27 (E.ℛ.aux_sym_3555 a q X ⊞₂ z)) (E.S.aux_sym_27 v) ≤ aux_sym_6129 (E.S.aux_sym_27 z) (E.S.aux_sym_27 v) + (E.Z ^ k)⁻¹ := by
  intro k
  refine ⟨k + 1, fun E hE m q _ a X Γ _ T' z v h_step_34073 hU hz aux_sym_6589 hzt hvt => ?_⟩
  obtain ⟨-, h_step_13241, h_step_3152⟩ := hE
  have hX : AuxNs2909 X := (show AuxNs2909 (aux_sym_352 X T') from hU).aux_decl_90
  have hfix : aux_sym_34 X (E.ℛ.aux_sym_3555 a q X) := E.ℛ.fix X (aux_lem_33213 E h_step_34073) h_step_34073.2.2.2.2 hX
  have hap : AuxNs2807 E.w.toExt {E.ℛ.aux_sym_3555 a q X} {z, v} := by
    refine aux_sym_10207.AuxNs2966.aux_lem_21799 (T := X) (T' := T') hU ?_ ?_
    · intro y hy
      rw [Set.mem_singleton_iff] at hy
      rw [hy]
      exact hfix
    · intro y hy
      rcases hy with hy | hy
      · rw [hy]; exact hz
      · rw [Set.mem_singleton_iff] at hy
        rw [hy]; exact aux_sym_6589
  have h_step_7688 := E.indep.strip _ _ (aux_mem_lem_2345 E h_step_34073 hX) z v hzt.1 hvt.1 hap _
    (inv_nonneg.2 (sq_nonneg _)) hvt.2
  have aux_sym_5944 : (100 : ℝ) ≤ E.Z := E.aux_sym_5516
  have h_step_45489 : 0 < E.Z ^ k := pow_pos (by linarith) k
  have h_step_41176 : (1 : ℝ) ≤ E.Z ^ k := one_le_pow₀ (by linarith)
  have aux_sym_9572 : E.Z * E.Z ^ k ≤ E.sc.T := by rw [← pow_succ']; exact h_step_13241
  have h_step_50869 : (1 : ℝ) ≤ E.sc.T := by nlinarith
  have h_step_41466 : 0 < E.sc.T := by linarith
  have hγ : E.γ ≤ E.sc.T⁻¹ :=
    h_step_3152.trans (inv_anti₀ h_step_41466 (le_self_pow₀ h_step_50869 (by omega)))
  have h_step_9666 : E.sc.T ≠ 0 := h_step_41466.ne'
  have h3 : 3 * E.sc.T * (E.sc.T ^ 2)⁻¹ = 3 * E.sc.T⁻¹ := by
    field_simp
  have h4 : 4 * E.sc.T⁻¹ ≤ (E.Z ^ k)⁻¹ := by
    have h_step_6129 : E.Z ^ k ≤ E.sc.T / 4 := by
      nlinarith [mul_le_mul_of_nonneg_right (show (4 : ℝ) ≤ E.Z by linarith) h_step_45489.le]
    calc 4 * E.sc.T⁻¹ = (E.sc.T / 4)⁻¹ := by rw [inv_div, div_eq_mul_inv]
      _ ≤ (E.Z ^ k)⁻¹ := inv_anti₀ h_step_45489 h_step_6129
  linarith

theorem aux_lem_8330 (k κ : ℕ) {Z s γ : ℝ} (aux_sym_5944 : 100 ≤ Z) (hs : Z ^ (5 * k + κ + 10) ≤ s) (h_step_29846 : 0 ≤ γ)
    (hγ : γ ≤ (s ^ 2)⁻¹) :
    ∃ N : ℕ, 1 ≤ N ∧ 2 * N * (Z + Z ^ κ) ≤ s ^ 2 ∧ 2 * (N : ℝ) ≤ s ∧ 2 * N * Z ^ κ ≤ s ∧
      Z / Real.sqrt N + 4 * N * Real.sqrt (N * (γ + 4 * N * (s ^ 2)⁻¹)) ≤ (Z ^ k)⁻¹ := by
  have aux_sym_1266 : (1 : ℝ) ≤ Z := by linarith
  have h_step_1054 : (0 : ℝ) < Z := by linarith
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = Z ^ k := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = Z ^ κ := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = A ^ 2 * Z ^ 4 := ⟨_, rfl⟩
  rw [← hA, ← hB]
  have hA1 : 1 ≤ A := by rw [hA]; exact one_le_pow₀ aux_sym_1266
  have hB1 : 1 ≤ B := by rw [hB]; exact one_le_pow₀ aux_sym_1266
  have h_step_37854 : 0 < A := by linarith
  have hM1 : 1 ≤ M := by rw [hM]; exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hA1) (one_le_pow₀ aux_sym_1266)
  have h_step_48637 : A ^ 5 * B * Z ^ 10 ≤ s := by
    have e : Z ^ (5 * k + κ + 10) = A ^ 5 * B * Z ^ 10 := by rw [hA, hB]; ring
    rw [← e]; exact hs
  have h_step_10233 : 80 ≤ B * Z ^ 2 := by nlinarith [mul_le_mul_of_nonneg_right hB1 (sq_nonneg Z)]
  have hK1 : 80 * (A * M ^ 2) ≤ s :=
    calc 80 * (A * M ^ 2) = 80 * (A ^ 5 * Z ^ 8) := by rw [hM]; ring
      _ ≤ (B * Z ^ 2) * (A ^ 5 * Z ^ 8) := mul_le_mul_of_nonneg_right h_step_10233 (by positivity)
      _ = A ^ 5 * B * Z ^ 10 := by ring
      _ ≤ s := h_step_48637
  have h_step_51799 : 8 ≤ A ^ 3 * Z ^ 5 := by
    have h1 : 1 ≤ A ^ 3 := one_le_pow₀ hA1
    have h2 : Z ≤ Z ^ 5 := le_self_pow₀ aux_sym_1266 (by norm_num)
    nlinarith
  have h_step_26843 : 0 ≤ M * Z * B := mul_nonneg (mul_nonneg (by linarith) h_step_1054.le) (by linarith)
  have hK2 : 8 * (M * Z * B) ≤ s :=
    calc 8 * (M * Z * B) ≤ (A ^ 3 * Z ^ 5) * (M * Z * B) := mul_le_mul_of_nonneg_right h_step_51799 h_step_26843
      _ = A ^ 5 * B * Z ^ 10 := by rw [hM]; ring
      _ ≤ s := h_step_48637
  have h_step_19567 : 1 ≤ Z * B := one_le_mul_of_one_le_of_one_le aux_sym_1266 hB1
  have h_step_7891 : M ≤ M * Z * B := by nlinarith [mul_le_mul_of_nonneg_left h_step_19567 (show 0 ≤ M by linarith)]
  have hs1 : 1 ≤ s := by linarith
  have hs0 : 0 < s := by linarith
  obtain ⟨N, h_step_50861⟩ : ∃ N : ℕ, N = ⌈M⌉₊ := ⟨_, rfl⟩
  have hMN : M ≤ N := by rw [h_step_50861]; exact Nat.le_ceil M
  have hNM : (N : ℝ) ≤ 2 * M := by
    have := Nat.ceil_lt_add_one (show 0 ≤ M by linarith)
    rw [← h_step_50861] at this
    linarith
  have hN1 : 1 ≤ N := by exact_mod_cast (show (1 : ℝ) ≤ N by linarith)
  have aux_sym_6804 : (0 : ℝ) < N := by linarith
  refine ⟨N, hN1, ?_, by linarith, ?_, ?_⟩
  · have h_step_50309 : Z + B ≤ 2 * (Z * B) := by nlinarith
    calc 2 * (N : ℝ) * (Z + B) ≤ 2 * (2 *     M) * (2 * (Z * B)) :=
          mul_le_mul (by linarith) h_step_50309 (by linarith) (by linarith)
      _ = 8 * (M * Z * B) := by ring
      _ ≤ s := hK2
      _ ≤ s ^ 2 := by nlinarith
  · have h1 : 2 * (N : ℝ) * B ≤ 2 * (2 * M) * B := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have h2 : M * B ≤ M * Z * B := by nlinarith [mul_le_mul_of_nonneg_left aux_sym_1266 (show 0 ≤ M * B by nlinarith)]
    linarith
  · have h_step_39940 : A * Z ^ 2 ≤ Real.sqrt N := by
      have h : (A * Z ^ 2) ^ 2 ≤ (N : ℝ) := by
        rw [show (A * Z ^ 2) ^ 2 = M by rw [hM]; ring]; exact hMN
      calc A * Z ^ 2 = Real.sqrt ((A * Z ^ 2) ^ 2) := (Real.sqrt_sq (mul_nonneg h_step_37854.le (sq_nonneg Z))).symm
        _ ≤ Real.sqrt N := Real.sqrt_le_sqrt h
    have hr0 : 0 < Real.sqrt N := lt_of_lt_of_le (mul_pos h_step_37854 (by positivity)) h_step_39940
    have hinv : 0 ≤ (2 * A)⁻¹ := inv_nonneg.2 (by linarith)
    have h4 : Z / Real.sqrt N ≤ (2 * A)⁻¹ := by
      rw [div_le_iff₀ hr0]
      calc Z ≤ (2 * A)⁻¹ * (A * Z ^ 2) := by
            rw [show (2 * A)⁻¹ * (A * Z ^ 2) = Z ^ 2 / 2 by field_simp]
            nlinarith
        _ ≤ (2 * A)⁻¹ * Real.sqrt N := mul_le_mul_of_nonneg_left h_step_39940 hinv
    have aux_sym_9449 : 0 < (s ^ 2)⁻¹ := by positivity
    have hg : γ + 4 * N * (s ^ 2)⁻¹ ≤ 9 * M * (s ^ 2)⁻¹ := by
      nlinarith [mul_le_mul_of_nonneg_right hNM aux_sym_9449.le, mul_le_mul_of_nonneg_right hM1 aux_sym_9449.le]
    have hg0 : 0 ≤ γ + 4 * N * (s ^ 2)⁻¹ := by positivity
    have h_step_43032 : (N : ℝ) * (γ + 4 * N * (s ^ 2)⁻¹) ≤ (5 * M / s) ^ 2 :=
      calc (N : ℝ) * (γ + 4 * N * (s ^ 2)⁻¹) ≤ (2 * M) * (9 * M * (s ^ 2)⁻¹) :=
            mul_le_mul hNM hg hg0 (by linarith)
        _ = 18 * (M ^ 2 * (s ^ 2)⁻¹) := by ring
        _ ≤ 25 * (M ^ 2 * (s ^ 2)⁻¹) := by nlinarith [mul_nonneg (sq_nonneg M) aux_sym_9449.le]
        _ = (5 * M / s) ^ 2 := by field_simp; ring
    have hsq : Real.sqrt (N * (γ + 4 * N * (s ^ 2)⁻¹)) ≤ 5 * M / s :=
      calc Real.sqrt (N * (γ + 4 * N * (s ^ 2)⁻¹)) ≤ Real.sqrt ((5 * M / s) ^ 2) := Real.sqrt_le_sqrt h_step_43032
        _ = 5 * M / s := Real.sqrt_sq (div_nonneg (by linarith) hs0.le)
    have h_step_31637 : 40 * M ^ 2 / s ≤ (2 * A)⁻¹ := by
      rw [div_le_iff₀ hs0]
      calc 40 * M ^ 2 = (2 * A)⁻¹ * (80 * (A * M ^ 2)) := by field_simp; ring
        _ ≤ (2 * A)⁻¹ * s := mul_le_mul_of_nonneg_left hK1 hinv
    have h5 : 4 * (N : ℝ) * Real.sqrt (N * (γ + 4 * N * (s ^ 2)⁻¹)) ≤ (2 * A)⁻¹ :=
      calc 4 * (N : ℝ) * Real.sqrt (N * (γ + 4 * N * (s ^ 2)⁻¹)) ≤ 4 * (2 * M) * (5 * M / s) :=
            mul_le_mul (by linarith) hsq (Real.sqrt_nonneg _) (by linarith)
        _ = 40 * M ^ 2 / s := by ring
        _ ≤ (2 * A)⁻¹ := h_step_31637
    have e : (2 * A)⁻¹ + (2 * A)⁻¹ = A⁻¹ := by field_simp; ring
    linarith

theorem sqrt_eq_zero_lem : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c →
    ∀ (m q : ℕ) [NeZero q] (a : aux_sym_4209 L) (X : aux_sym_1797 → aux_sym_8728 E.w.D q) {Γ : Type} [Fintype Γ] (T' : aux_sym_1797 → Γ)
      (z : E.w.W.M.F) (v : E.S.R.F), E.AuxNs2627 m a q → AuxNs2909 (fun ω => (X ω, T' ω)) → aux_sym_34 T' z → aux_sym_34 T' v →
      z.aux_sym_181 = 0 → aux_sym_2804 z ≤ E.Z ^ κ → aux_sym_7723 E.w.toExt (E.Z ^ κ * Real.sqrt E.sc.T) (E.sc.T ^ 2)⁻¹ z →
      aux_sym_6129 (E.S.aux_sym_27 (E.ℛ.aux_sym_3555 a q X ⊞₂ z)) v ≤ aux_sym_6129 (E.S.aux_sym_27 z) v + aux_sym_2804 v * (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨c₁, hc₁⟩ := sqrt_exists_lem (L := L)
  obtain ⟨c₂, hc₂⟩ := aux_sym_10207.AuxNs3964.aux_le_lem_8427 (L := L)
  refine ⟨max (max c₁ c₂) (10 * k + 2 * κ + 20),
    fun E hE m q _ a X Γ _ T' z v h_step_34073 hU hz aux_sym_6589 h_step_18726 h_step_45960 h_step_27280 => ?_⟩
  have h_step_20940 : E.AuxNs149 c₁ := hE.mono (by omega)
  have h_step_26162 : E.AuxNs149 c₂ := hE.mono (by omega)
  obtain ⟨-, h_step_13241, h_step_3152⟩ := hE
  have hX : AuxNs2909 X := (show AuxNs2909 (aux_sym_352 X T') from hU).aux_decl_90
  have aux_sym_7163 := aux_lem_33213 E h_step_34073
  have hfix : aux_sym_34 X (E.ℛ.aux_sym_3555 a q X) := E.ℛ.fix X aux_sym_7163 h_step_34073.2.2.2.2 hX
  have h_step_18367 : AuxNs3846 (E.ℛ.aux_sym_3555 a q X) := E.ℛ.aux_sym_3123 X aux_sym_7163 h_step_34073.2.2.2.2 hX
  have h_step_9160 := hc₁ E h_step_20940 m q a X h_step_34073 hX
  have h_step_55645 := hc₂ E h_step_26162 m q a X h_step_34073 hX
  have aux_sym_5944 : (100 : ℝ) ≤ E.Z := E.aux_sym_5516
  have aux_sym_1266 : (1 : ℝ) ≤ E.Z := by linarith
  have h_step_4695 : 0 ≤ aux_sym_2804 (E.ℛ.aux_sym_3555 a q X) := dist_nonneg
  have hny : aux_sym_2804 (E.ℛ.aux_sym_3555 a q X) ≤ E.Z := by nlinarith
  have hT : E.Z ^ (10 * k + 2 * κ + 20) ≤ E.sc.T := (pow_le_pow_right₀ aux_sym_1266 (by omega)).trans h_step_13241
  have aux_sym_9572 : 1 ≤ E.sc.T := (one_le_pow₀ aux_sym_1266).trans hT
  have h_step_41466 : 0 < E.sc.T := by linarith
  have h_step_9666 : E.sc.T ≠ 0 := h_step_41466.ne'
  have hss : Real.sqrt E.sc.T ^ 2 = E.sc.T := Real.sq_sqrt h_step_41466.le
  have hs : E.Z ^ (5 * k + κ + 10) ≤ Real.sqrt E.sc.T :=
    calc E.Z ^ (5 * k + κ + 10) = Real.sqrt ((E.Z ^ (5 * k + κ + 10)) ^ 2) :=
          (Real.sqrt_sq (pow_nonneg (by linarith) _)).symm
      _ ≤ Real.sqrt E.sc.T := Real.sqrt_le_sqrt (by
          rw [← pow_mul, show (5 * k + κ + 10) * 2 = 10 * k + 2 * κ + 20 by ring]; exact hT)
  have hγ : E.γ ≤ (Real.sqrt E.sc.T ^ 2)⁻¹ := by
    rw [hss]
    exact h_step_3152.trans (inv_anti₀ h_step_41466 (le_self_pow₀ aux_sym_9572 (by omega)))
  obtain ⟨N, hN1, h_step_4520, h_step_16116, h_step_3688, h_step_1806⟩ := aux_lem_8330 k κ aux_sym_5944 hs E.fld_329.le hγ
  rw [hss] at h_step_4520 h_step_1806
  have aux_sym_6804 : (0 : ℝ) < N := by exact_mod_cast hN1
  obtain ⟨γ', hγ'⟩ : ∃ g : ℝ, g = E.γ + 4 * N * E.sc.T⁻¹ := ⟨_, rfl⟩
  rw [← hγ'] at h_step_1806
  have h_step_48693 : 0 ≤ 4 * (N : ℝ) * E.sc.T⁻¹ := mul_nonneg (by positivity) (inv_nonneg.2 h_step_41466.le)
  have h_step_53492 : 0 ≤ γ' := by rw [hγ']; linarith [E.fld_329]
  have hS' : Indep E.S (auxDef_2511 E.ℛ E.g) (E.g.β * E.Z).toNNReal E.sc.T γ' :=
    aux_sym_10207.Indep.mono E.S E.indep subset_rfl (by rw [hγ']; linarith)
  have ho : (E.sc.T ^ 2)⁻¹ ≤ γ' / (4 * N * E.sc.T) := by
    rw [le_div_iff₀ (mul_pos (mul_pos (by norm_num) aux_sym_6804) h_step_41466)]
    have e : (E.sc.T ^ 2)⁻¹ * (4 * N * E.sc.T) = 4 * N * E.sc.T⁻¹ := by field_simp <;> ring
    rw [e, hγ']
    linarith [E.fld_329]
  have h_step_53049 : (E.sc.T ^ 3)⁻¹ ≤ (E.sc.T ^ 2)⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ aux_sym_9572 (by norm_num))
  have hr : ∀ r : ℝ, 0 ≤ r → 2 * N * r ≤ Real.sqrt E.sc.T →
      r * Real.sqrt E.sc.T ≤ E.sc.T / (2 * N) := by
    intro r hr0 h
    rw [le_div_iff₀ (mul_pos (by norm_num) aux_sym_6804)]
    have hs0 : 0 ≤ Real.sqrt E.sc.T := Real.sqrt_nonneg _
    nlinarith [mul_le_mul_of_nonneg_right h hs0]
  have h_step_26168 : aux_sym_7723 E.w.toExt (E.sc.T / (2 * N)) (γ' / (4 * N * E.sc.T)) (E.ℛ.aux_sym_3555 a q X) := by
    obtain ⟨y', h1, h2⟩ := h_step_9160
    refine ⟨y', h1.mono ?_, h2.trans (h_step_53049.trans ho)⟩
    have := hr 1 (by norm_num) (by linarith)
    simpa using this
  have h_step_2521 : aux_sym_7723 E.w.toExt (E.sc.T / (2 * N)) (γ' / (4 * N * E.sc.T)) z := by
    obtain ⟨z', h1, h2⟩ := h_step_27280
    exact ⟨z', h1.mono (hr _ (pow_nonneg (by linarith) _) h_step_3688), h2.trans ho⟩
  have h_step_34429 : 2 * (N : ℝ) * (aux_sym_2804 (E.ℛ.aux_sym_3555 a q X) + aux_sym_2804 z) ≤ E.sc.T := by
    have : 2 * (N : ℝ) * (aux_sym_2804 (E.ℛ.aux_sym_3555 a q X) + aux_sym_2804 z) ≤ 2 * N * (E.Z + E.Z ^ κ) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  have h_step_7688 := aux_sym_10207.AuxNs2966.le_of_nnreal_lem_47 E.S hS' (aux_mem_lem_2589 E) (aux_mem_lem_2345 E h_step_34073 hX) h_step_18367
    (T := X) (T' := T') hU hfix hz h_step_18726 v aux_sym_6589 N hN1 h_step_53492 h_step_34429 h_step_26168 h_step_2521
  have aux_sym_10642 : 0 ≤ aux_sym_2804 v := dist_nonneg
  have aux_sym_4921 : aux_sym_2804 (E.ℛ.aux_sym_3555 a q X) / Real.sqrt N ≤ E.Z / Real.sqrt N :=
    div_le_div_of_nonneg_right hny (Real.sqrt_nonneg _)
  have h_step_26848 : aux_sym_2804 (E.ℛ.aux_sym_3555 a q X) / Real.sqrt N + 4 * N * Real.sqrt (N * γ') ≤ (E.Z ^ k)⁻¹ := by
    linarith
  nlinarith [mul_le_mul_of_nonneg_left h_step_26848 aux_sym_10642]

end aux_sym_10207.AuxNs1799

end

