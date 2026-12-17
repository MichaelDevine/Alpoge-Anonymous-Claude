module

public import Proofs.Galois.GaloisNumberFieldLog6
public import Proofs.Galois.GaloisNumberFieldNnrealLe2
public import Proofs.Measure.MeasureGaloisNumberField169
public import Proofs.Galois.GaloisNumberFieldNnrealEqZero3
public import Proofs.Galois.GaloisNumberFieldDistEq6
public import Proofs.Galois.GaloisNumberFieldAlgHomLe18
public import Proofs.Finset.LogNnrealFinsetEq2

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace aux_sym_10207.AuxNs4135.AuxNs4320

open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833 aux_sym_9833.Field aux_sym_10207.AuxNs3964

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem aux_sym_16 : ∀ aux_sym_6518 : ℕ, ∃ c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c →
    ∀ {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (aux_sym_7739 : κ → ι) (m q q' : ℕ)
      [NeZero q] [NeZero q'] (X : κ → aux_sym_1797 → aux_sym_8728 E.w.D q) (aux_sym_7894 : ι → aux_sym_1797 → aux_sym_8728 E.w.D q'),
      E.cardDef_121 aux_sym_6518 aux_sym_7739 m q q' X aux_sym_7894 →
    ∀ (Θ : ι → aux_sym_4209 L) (s : ℝ), (∀ b, aux_sym_4209.aux_sym_7508 E.g m (Θ b)) → s ≤ E.A →
    ∀ (a : aux_sym_4209 L) (k₁ : κ), E.AuxNs2627 m a q →
      (E.ℛ.aux_sym_3555 a q (X k₁)).aux_sym_181 = 0 ∧ aux_sym_2804 (E.ℛ.aux_sym_3555 a q (X k₁)) ≤ E.Z ^ (aux_sym_6518 + 2) ∧
      (E.ℛ.aux_sym_3555 (Θ (aux_sym_7739 k₁)) q (X k₁)).aux_sym_181 = 0 ∧ aux_sym_2804 (E.ℛ.aux_sym_3555 (Θ (aux_sym_7739 k₁)) q (X k₁)) ≤ E.Z ^ (aux_sym_6518 + 2) ∧
      (aux_sym_4518 (Finset.univ.filter fun b => b ≠ aux_sym_7739 k₁) (fun b => E.ℛ.aux_sym_3555 (Θ b) q' (aux_sym_7894 b)) ⊞₂
          (s / E.A).toNNReal • E.auxDef_12045 aux_sym_7739 X aux_sym_7894).aux_sym_181 = 0 ∧
      aux_sym_2804 (aux_sym_4518 (Finset.univ.filter fun b => b ≠ aux_sym_7739 k₁) (fun b => E.ℛ.aux_sym_3555 (Θ b) q' (aux_sym_7894 b)) ⊞₂
              (s / E.A).toNNReal • E.auxDef_12045 aux_sym_7739 X aux_sym_7894) ≤ E.Z ^ (aux_sym_6518 + 2) := by
  intro aux_sym_6518
  obtain ⟨c1, h1⟩ := aux_sym_10207.AuxNs3964.aux_le_lem_8427 (L := L)
  refine ⟨c1, ?_⟩
  intro E hE ι κ _ _ _ _ aux_sym_7739 m q q' _ _ X aux_sym_7894 hF Θ s h_step_23016 hsA a k₁ h_step_34073
  have h_step_11800 := aux_sym_10207.AuxNs4135.aux_decl_459 E aux_sym_7739 m q q' X aux_sym_7894 aux_sym_6518 hF
  obtain ⟨hm1, h_step_38147, hU, hι, -, h_step_16007, -, h_step_37499, h_step_50795, -, -, -⟩ := hF
  have aux_sym_1266 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.aux_sym_5516
  have h_step_1054 : (0 : ℝ) < E.Z := lt_of_lt_of_le one_pos aux_sym_1266
  have aux_sym_9572 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.aux_sym_5686
  have h_step_10953 : (1 : ℝ) ≤ E.g.β := le_trans (one_le_pow₀ aux_sym_9572) E.aux_sym_7415.1.2.2.2.1
  have h_step_37854 : (0 : ℝ) < (E.A : ℝ) := by
    rw [AuxNs3964.A, Real.coe_toNNReal _ (mul_nonneg (by linarith) h_step_1054.le)]
    exact mul_pos (by linarith) h_step_1054
  have hUX : AuxNs2909 (fun o k => X k o) :=
    aux_sym_1069.aux_sym_9113 (E := fun o k => X k o) (E' := fun o b => aux_sym_7894 b o) hU
  have h_step_19658 : AuxNs2909 (fun o b => aux_sym_7894 b o) :=
    aux_sym_1069.aux_sym_10511 (E := fun o k => X k o) (E' := fun o b => aux_sym_7894 b o) hU
  have h_step_6856 : AuxNs2909 (X k₁) := (aux_iff_lem_1763.mp hUX).1 k₁
  have h_step_42629 : ∀ b, AuxNs2909 (aux_sym_7894 b) := (aux_iff_lem_1763.mp h_step_19658).1
  have h_step_43301 : AuxNs2909 (fun o k => E.auxDef_5642 aux_sym_7739 X aux_sym_7894 k o) :=
    aux_sym_1069.aux_sym_10511 (E := fun o b => aux_sym_7894 b o) (E' := fun o k => E.auxDef_5642 aux_sym_7739 X aux_sym_7894 k o) h_step_11800.1
  have hn : m ≤ E.sc.n := h_step_34073.2.1
  have h_step_31216 : AuxNs5212 E.w E.sc E.aux_sym_2847 E.B m a := ⟨hm1, hn, E.g, E.aux_sym_7415, E.fld_2971, h_step_34073.2.2.2.1⟩
  have h_step_986 : ∀ b, AuxNs5212 E.w E.sc E.aux_sym_2847 E.B m (Θ b) := fun b => ⟨hm1, hn, E.g, E.aux_sym_7415, E.fld_2971, h_step_23016 b⟩
  have h_step_16128 : E.AuxNs2627 m (Θ (aux_sym_7739 k₁)) q := ⟨hm1, hn, h_step_38147, h_step_23016 _, h_step_37499⟩
  have h_step_49888 : ∀ {x : E.w.W.M.F}, AuxNs3846 x → x.aux_sym_181 = 0 := fun hx =>
    aux_sym_10207.AuxNs3964.AuxNs2764.AuxNs5206.GaloisNumberFieldNs45.aux_eq_zero_lem_826 E.w.toExt hx
  have h_step_14260 : ∀ {a' : aux_sym_4209 L} {q₀ : ℕ} [NeZero q₀] {Y : aux_sym_1797 → aux_sym_8728 E.w.D q₀}, E.AuxNs2627 m a' q₀ → AuxNs2909 Y →
      aux_sym_2804 (E.ℛ.aux_sym_3555 a' q₀ Y) ≤ E.Z := by
    intro a' q₀ _ Y hf hY
    have h := h1 E hE m q₀ a' Y hf hY
    nlinarith [h, h_step_1054, aux_sym_4249.aux_sym_10020.aux_sym_6881 (E.ℛ.aux_sym_3555 a' q₀ Y)]
  have h_step_43784 : E.Z ≤ E.Z ^ (aux_sym_6518 + 2) := le_self_pow₀ aux_sym_1266 (by omega)
  have aux_sym_799 : (((s / (E.A : ℝ)).toNNReal : ℝ≥0) : ℝ) ≤ 1 := by
    rw [Real.coe_toNNReal']
    exact max_le ((div_le_one h_step_37854).2 hsA) zero_le_one
  have h_step_49395 : (E.auxDef_12045 aux_sym_7739 X aux_sym_7894).aux_sym_181 = 0 := aux_sym_9833.aux_eq_zero_lem_1234 E.w.W h_step_43301.1
  have h_step_37997 : aux_sym_2804 (E.auxDef_12045 aux_sym_7739 X aux_sym_7894) ≤ E.Z ^ aux_sym_6518 := by
    have h := aux_sym_10207.AuxNs3964.log_card_eq_lem_20 E (fun o k => E.auxDef_5642 aux_sym_7739 X aux_sym_7894 k o) h_step_43301
    have hcard : Real.log (Fintype.card (κ → aux_sym_8728 E.w.D q)) = E.logCardDef_10 κ q := by
      rw [aux_sym_10207.AuxNs3964.logCardDef_10]
      simp only [Fintype.card_fun, ZMod.card, Nat.cast_pow, Real.log_pow]
      ring
    have h' : aux_sym_2804 (E.auxDef_12045 aux_sym_7739 X aux_sym_7894) ^ 2 ≤ E.Z ^ aux_sym_6518 := by
      have e : aux_sym_2804 (E.auxDef_12045 aux_sym_7739 X aux_sym_7894) ^ 2 = E.logCardDef_10 κ q := h.trans hcard
      rw [e]; exact h_step_16007
    have h_step_41176 : (1 : ℝ) ≤ E.Z ^ aux_sym_6518 := one_le_pow₀ aux_sym_1266
    nlinarith [h', aux_sym_4249.aux_sym_10020.aux_sym_6881 (E.auxDef_12045 aux_sym_7739 X aux_sym_7894)]
  have aux_sym_4348 : (aux_sym_4518 (Finset.univ.filter fun b => b ≠ aux_sym_7739 k₁) (fun b => E.ℛ.aux_sym_3555 (Θ b) q' (aux_sym_7894 b))).aux_sym_181 = 0 := by
    rw [aux_sym_9833.Field.AuxNs305.of_finset_lem_230 (h := E.w.toAuxStruct6)]
    exact Finset.sum_eq_zero fun b _ => h_step_49888 (E.ℛ.aux_sym_3123 (aux_sym_7894 b) (h_step_986 b) h_step_50795 (h_step_42629 b))
  have aux_sym_9715 : aux_sym_2804 (aux_sym_4518 (Finset.univ.filter fun b => b ≠ aux_sym_7739 k₁) (fun b => E.ℛ.aux_sym_3555 (Θ b) q' (aux_sym_7894 b))) ≤
      (Fintype.card ι : ℝ) * E.Z := by
    calc aux_sym_2804 (aux_sym_4518 (Finset.univ.filter fun b => b ≠ aux_sym_7739 k₁) (fun b => E.ℛ.aux_sym_3555 (Θ b) q' (aux_sym_7894 b)))
          ≤ ∑ b ∈ Finset.univ.filter (fun b => b ≠ aux_sym_7739 k₁), aux_sym_2804 (E.ℛ.aux_sym_3555 (Θ b) q' (aux_sym_7894 b)) :=
          aux_sym_9833.Field.AuxNs305.GaloisNumberFieldNs129.le_of_finset_lem_146 E.w _ _
      _ ≤ ∑ b ∈ Finset.univ.filter (fun b => b ≠ aux_sym_7739 k₁), E.Z :=
          Finset.sum_le_sum fun b _ => h_step_14260 ⟨hm1, hn, h_step_38147, h_step_23016 b, h_step_50795⟩ (h_step_42629 b)
      _ = ((Finset.univ.filter fun b => b ≠ aux_sym_7739 k₁).card : ℝ) * E.Z := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Fintype.card ι : ℝ) * E.Z := by
          refine mul_le_mul_of_nonneg_right ?_ h_step_1054.le
          exact_mod_cast (Finset.card_filter_le _ _).trans_eq Finset.card_univ
  refine ⟨h_step_49888 (E.ℛ.aux_sym_3123 (X k₁) h_step_31216 h_step_37499 h_step_6856), (h_step_14260 h_step_34073 h_step_6856).trans h_step_43784,
    h_step_49888 (E.ℛ.aux_sym_3123 (X k₁) (h_step_986 _) h_step_37499 h_step_6856), (h_step_14260 h_step_16128 h_step_6856).trans h_step_43784, ?_, ?_⟩
  · rw [aux_sym_4249.aux_sym_6440.aux_eq_lem_2289, aux_sym_4249.aux_sym_6440.aux_sym_1080, aux_sym_4348, h_step_49395]
    simp
  · have aux_sym_4595 : aux_sym_2804 ((s / (E.A : ℝ)).toNNReal • E.auxDef_12045 aux_sym_7739 X aux_sym_7894) ≤ E.Z ^ aux_sym_6518 := by
      rw [aux_sym_4249.aux_sym_10020.aux_eq_lem_14871]
      calc (((s / (E.A : ℝ)).toNNReal : ℝ≥0) : ℝ) * aux_sym_2804 (E.auxDef_12045 aux_sym_7739 X aux_sym_7894) ≤ 1 * E.Z ^ aux_sym_6518 :=
            mul_le_mul aux_sym_799 h_step_37997 (aux_sym_4249.aux_sym_10020.aux_sym_6881 _) zero_le_one
        _ = E.Z ^ aux_sym_6518 := one_mul _
    have h_step_35581 : ∀ x y : E.w.W.M.F, aux_sym_2804 (x ⊞₂ y) ≤ aux_sym_2804 x + aux_sym_2804 y := by
      intro x y
      have h := aux_sym_4249.aux_sym_10020.dist_lem_19 x y 0 0
      rw [aux_sym_4249.aux_sym_10020.aux_sym_4274] at h
      exact h
    have h_step_29256 : E.Z + 1 ≤ E.Z * E.Z := by nlinarith [E.aux_sym_5516]
    have aux_sym_5406 : E.Z ^ (aux_sym_6518 + 2) = E.Z ^ aux_sym_6518 * (E.Z * E.Z) := by ring
    have hP0 : (0 : ℝ) ≤ E.Z ^ aux_sym_6518 := pow_nonneg h_step_1054.le _
    calc _ ≤ _ := h_step_35581 _ _
      _ ≤ (Fintype.card ι : ℝ) * E.Z + E.Z ^ aux_sym_6518 := add_le_add aux_sym_9715 aux_sym_4595
      _ ≤ E.Z ^ aux_sym_6518 * E.Z + E.Z ^ aux_sym_6518 := by nlinarith [hι, h_step_1054]
      _ = E.Z ^ aux_sym_6518 * (E.Z + 1) := by ring
      _ ≤ E.Z ^ aux_sym_6518 * (E.Z * E.Z) := mul_le_mul_of_nonneg_left h_step_29256 hP0
      _ = E.Z ^ (aux_sym_6518 + 2) := aux_sym_5406.symm

end aux_sym_10207.AuxNs4135.AuxNs4320

end
