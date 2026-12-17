module

public import Proofs.Measure.MeasureGaloisNumberField218
public import Proofs.Measure.MeasureGaloisNumberField40
public import Proofs.Scheme.MeasureSchemeGaloisEq
public import Proofs.Measure.MeasureGaloisNumberFieldLe182
public import Proofs.Measure.MeasureGaloisNumberFieldLe55
public import Proofs.Measure.MeasureGaloisNumberField27
public import Proofs.Measure.MeasureGaloisNumberField36
public import Proofs.Galois.GaloisNumberFieldAlgHom25

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964.AuxNs2764
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open AuxNs1879 in
theorem dist_le_lem_257 (hH : AuxNs305.expNnrealDef_4 L) : ∃ c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c → ∀ (F : E.AuxNs1635) (k : ℕ),
    k < F.r → dist (E.S.aux_sym_344 (E.A • aux_sym_4646 F (k + 1))) (E.S.aux_sym_344 (E.A • aux_sym_4646 F k)) ≤ E.g.β / E.sc.T := by
  classical
  obtain ⟨c₀, hc₀⟩ := aux_sym_10207.AuxNs316.aux_exists_lem_523 hH
  refine ⟨c₀ + 10, ?_⟩
  intro E hE F k hk
  obtain ⟨hcR, hZc, -⟩ := hE
  have hr := F.r_eq
  have h_step_20869 : k < F.S.r := by omega
  have hm1 : 1 ≤ F.m' := F.fld_1701.trans F.aux_sym_2600
  have hn : (aux_sym_10207.AuxStruct286.depth E.sc F.m').n = F.m' := aux_sym_10207.AuxStruct286.aux_eq_lem_8452 hm1 F.fld_2649
  have aux_sym_5944 : (100 : ℝ) ≤ E.Z := E.aux_sym_5516
  have aux_sym_1266 : (1 : ℝ) ≤ E.Z := by linarith
  have h_step_49552 : (100 : ℝ) ≤ E.sc.T := E.sc.aux_sym_5686
  have h_step_26009 : E.Z ^ 10 ≤ E.sc.T := (pow_le_pow_right₀ aux_sym_1266 (by omega : 10 ≤ c₀ + 10)).trans hZc
  have hZT : E.Z ≤ E.sc.T := (le_self_pow₀ aux_sym_1266 (by norm_num : (10 : ℕ) ≠ 0)).trans h_step_26009
  have h_step_36235 := E.aux_sym_7415.2.1
  have h_step_49283 : E.sc.T ^ E.aux_sym_2847 ≤ E.g.β := h_step_36235.2.2.1
  have hlo : (E.g.β * E.sc.T) ^ E.aux_sym_2847 ≤ E.sc.lo := h_step_36235.2.2.2.1
  have h_step_10953 : (1 : ℝ) ≤ E.g.β := (one_le_pow₀ (by linarith)).trans h_step_49283
  have h_step_45884 : (1 : ℝ) ≤ E.g.β * E.sc.T := one_le_mul_of_one_le_of_one_le h_step_10953 (by linarith)
  have h_step_34208 : E.g.β⁻¹ ≤ E.sc.τ := E.aux_sym_7415.1.1.2
  have h_step_19474 : (E.g.β * E.sc.T) ^ 10 ≤ E.sc.lo := (pow_le_pow_right₀ h_step_45884 (by omega)).trans hlo
  have h_step_54627 : (E.g.β * E.sc.T) ^ c₀ ≤ E.sc.lo := (pow_le_pow_right₀ h_step_45884 (by omega)).trans hlo
  have h_step_21650 : (E.g.β * E.sc.T) ^ 2 ≤ E.sc.lo := (pow_le_pow_right₀ h_step_45884 (by omega)).trans hlo
  have h_step_11548 : (1 : ℝ) ≤ E.sc.lo := (one_le_pow₀ h_step_45884).trans h_step_19474
  have h_step_2954 : E.sc.lo ^ 2 ≤ (E.Υ : ℝ) := by
    simp only [AuxNs3964.Υ, Nat.cast_pow]; exact E.fld_1571
  have h_step_55298 : E.sc.lo ≤ (E.Υ : ℝ) := (le_self_pow₀ h_step_11548 (by norm_num)).trans h_step_2954
  have h_step_22081 : E.sc.T ^ c₀ ≤ (E.Υ : ℝ) :=
    ((pow_le_pow_left₀ (by linarith) (le_mul_of_one_le_left (by linarith) h_step_10953) c₀).trans h_step_54627).trans h_step_55298
  have h_step_33655 : 0 ≤ E.sc.Y := by
    obtain ⟨P, hP⟩ : E.sc.ω.S.Nonempty := by
      by_contra h0
      rw [Finset.not_nonempty_iff_eq_empty] at h0
      have h1 := E.sc.ω.aux_sym_7409
      rw [h0, Finset.sum_empty] at h1
      exact zero_ne_one h1
    have h2 := (E.sc.aux_sym_7862 P hP).2
    have h3 : (0 : ℝ) ≤ ((P : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  have hd : (Fintype.card E.w.D : ℝ) ≤ E.Z := card_le_lem_24 E
  have h_step_25930 : (5 : ℝ) ≤ ((E.p.1.P : ℕ) : ℝ) := by exact_mod_cast E.aux_sym_10850
  have h_step_8033 : ((E.p.1.P : ℕ) : ℝ) ≤ E.Z := by
    have hm : (E.m₁ : ℝ) ≤ E.aux_sym_7328 := by exact_mod_cast E.fld_2823
    have h1 : Real.log ((E.p.1.P : ℕ) : ℝ) ≤ E.g.K * E.g.η := by
      rw [← E.aux_sym_5647, E.aux_sym_8422]; push_cast
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg _)) E.g.fld_2681.le
    calc ((E.p.1.P : ℕ) : ℝ) = Real.exp (Real.log ((E.p.1.P : ℕ) : ℝ)) := (Real.exp_log (by linarith)).symm
      _ ≤ Real.exp (E.g.K * E.g.η) := Real.exp_le_exp.2 h1
      _ ≤ E.Z := E.aux_sym_4968
  have h_step_44540 : ((E.p.1.P : ℕ) : ℝ) ≤ E.sc.T := h_step_8033.trans hZT
  have hSP : F.S.P = E.P := F.aux_sym_5281
  have h_step_35146 : (F.S.N k : ℝ) = (E.P : ℝ) * E.Υ * F.S.N (k + 1) := by
    rw [F.S.aux_sym_8414 k h_step_20869, hSP, F.fld_537]; push_cast [AuxNs3964.Υ]; ring
  have h_step_25315 : (F.S.r : ℝ) ≤ E.Z := by rw [hr]; exact (Nat.cast_le.2 F.r_le).trans F.fld_2145
  have h_step_19654 : (Fintype.card (Option (Spec k F.S.r ⊕ Unit)) : ℝ) ≤ 2 * E.Z := by
    have h1 : Fintype.card (Option (Spec k F.S.r ⊕ Unit)) = F.S.r + 1 := by
      simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]; omega
    rw [h1]; push_cast; linarith
  have h_step_52626 : E.Z ^ 3 ≤ E.Z ^ 10 := pow_le_pow_right₀ aux_sym_1266 (by norm_num)
  have h_step_25585 : 2 * E.Z ^ 2 ≤ E.Z ^ 3 := by
    have e : E.Z ^ 3 = E.Z * E.Z ^ 2 := by ring
    rw [e]; exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  have h_step_42063 : E.Z ≤ E.Z ^ 2 := le_self_pow₀ aux_sym_1266 (by norm_num)
  have h_step_55692 : (Fintype.card (Option (Spec k F.S.r ⊕ Unit)) : ℝ) ≤ E.sc.T := by
    linarith [h_step_19654, h_step_25585, h_step_52626, h_step_26009, h_step_42063]
  have hcard : (Fintype.card E.w.D : ℝ) * Fintype.card (Option (Spec k F.S.r ⊕ Unit)) ≤ E.sc.T := by
    calc _ ≤ E.Z * (2 * E.Z) := mul_le_mul hd h_step_19654 (Nat.cast_nonneg _) (by linarith)
      _ = 2 * E.Z ^ 2 := by ring
      _ ≤ E.sc.T := (h_step_25585.trans h_step_52626).trans h_step_26009
  have hA : ((E.A : ℝ≥0) : ℝ) = E.g.β * E.Z := Real.coe_toNNReal _ (mul_pos E.g.fld_2271 (by linarith)).le
  have h_step_32201 : ∀ (q : ℕ) [NeZero q],
      (Fintype.card (aux_sym_8728 E.w.D q) : ℝ) = Real.exp ((Fintype.card E.w.D : ℝ) * Real.log q) := by
    intro q _
    have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
    rw [← Real.log_pow, Real.exp_log (pow_pos hq _)]
    simp [aux_sym_8728, Fintype.card_pi, ZMod.card]
  have h_step_18557 : ∀ (q : ℕ) [NeZero q], (Fintype.card (aux_sym_8728 E.w.D q) : ℝ) = (q : ℝ) ^ Fintype.card E.w.D := by
    intro q _
    have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
    rw [h_step_32201, ← Real.log_pow, Real.exp_log (pow_pos hq _)]
  have h_step_33525 : (Fintype.card (aux_sym_8728 E.w.D (F.S.N (k + 1))) : ℝ) ≤ Real.exp E.sc.T := by
    rw [h_step_32201]; exact Real.exp_le_exp.2 (F.adm (k + 1) (by omega)).2
  have h_step_49716 : (Fintype.card (aux_sym_8659 F k) : ℝ) ≤ Real.exp E.sc.T := exp_card_le_lem F hk h_step_26009
  have h_step_43771 : ∀ γ : Spec k F.S.r ⊕ Unit, E.sc.Y ^ (aux_sym_10207.AuxStruct286.depth E.sc F.m').n * (E.g.β * E.sc.T) ^ c₀ ≤
      (aux_sym_4014 F k γ : ℝ) ∧ (Fintype.card E.w.D : ℝ) * Real.log (aux_sym_4014 F k γ) ≤ E.sc.T := by
    intro γ
    have ha := F.adm _ (aux_le_lem_6615 F hk (some γ))
    rw [hn]
    exact ⟨(mul_le_mul_of_nonneg_left h_step_54627 (pow_nonneg h_step_33655 _)).trans ha.1, ha.2⟩
  have h_step_5087 : (aux_sym_4014 F k (.inr ()) : ℝ) * E.sc.T ^ c₀ ≤ F.S.N k ∧
      (Fintype.card E.w.D : ℝ) * Real.log (F.S.N k) ≤ E.sc.T := by
    refine ⟨?_, (F.adm k hk.le).2⟩
    show (F.S.N (k + 1) : ℝ) * E.sc.T ^ c₀ ≤ F.S.N k
    rw [h_step_35146]
    have aux_sym_6804 : (0 : ℝ) ≤ F.S.N (k + 1) := Nat.cast_nonneg _
    have h_step_38332 : E.sc.T ^ c₀ ≤ (E.P : ℝ) * E.Υ := h_step_22081.trans (le_mul_of_one_le_left (by positivity) (by linarith))
    calc (F.S.N (k + 1) : ℝ) * E.sc.T ^ c₀ ≤ F.S.N (k + 1) * ((E.P : ℝ) * E.Υ) := mul_le_mul_of_nonneg_left h_step_38332 aux_sym_6804
      _ = (E.P : ℝ) * E.Υ * F.S.N (k + 1) := by ring
  have h_step_18879 : 1 ≤ E.w.aux_sym_9065 := by linarith [E.w.fld_2853.hundred]
  have h_step_54946 : E.w.aux_sym_9065 ^ 3 ≤ E.Z := (pow_le_pow_right₀ h_step_18879 (by norm_num)).trans E.aux_sym_5715
  have h4 : 4 * (Fintype.card E.w.D : ℝ) * E.w.aux_sym_9065 ^ 3 * (F.S.P : ℝ) * F.S.N (k + 1) ≤ E.sc.τ * F.S.N k := by
    have h_step_31713 : 4 * (Fintype.card E.w.D : ℝ) * E.w.aux_sym_9065 ^ 3 ≤ E.sc.τ * E.Υ := by
      have h1 : (Fintype.card E.w.D : ℝ) * E.w.aux_sym_9065 ^ 3 ≤ E.Z * E.Z :=
        mul_le_mul hd h_step_54946 (by positivity) (by linarith)
      have h2 : E.g.β⁻¹ * (E.g.β * E.sc.T) ^ 10 ≤ E.sc.τ * E.Υ :=
        mul_le_mul h_step_34208 (h_step_19474.trans h_step_55298) (by positivity) (by linarith [E.sc.aux_sym_3445])
      have h3 : E.g.β⁻¹ * (E.g.β * E.sc.T) ^ 10 = E.g.β ^ 9 * E.sc.T ^ 10 := by
        have : E.g.β ≠ 0 := by linarith
        field_simp
      have h5 : E.sc.T ^ 10 ≤ E.g.β ^ 9 * E.sc.T ^ 10 := le_mul_of_one_le_left (by positivity) (one_le_pow₀ h_step_10953)
      have aux_sym_10106 : 4 * (E.Z * E.Z) ≤ E.sc.T ^ 10 := by
        have e0 : E.Z * E.Z ≤ E.sc.T * E.sc.T := mul_le_mul hZT hZT (by linarith) (by linarith)
        have e1 : 4 * (E.Z * E.Z) ≤ E.sc.T * E.sc.T * E.sc.T := by
          calc 4 * (E.Z * E.Z) ≤ 4 * (E.sc.T * E.sc.T) := by linarith
            _ ≤ E.sc.T * (E.sc.T * E.sc.T) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
            _ = E.sc.T * E.sc.T * E.sc.T := by ring
        have e2 : E.sc.T * E.sc.T * E.sc.T = E.sc.T ^ 3 := by ring
        rw [e2] at e1
        exact e1.trans (pow_le_pow_right₀ (by linarith) (by norm_num))
      rw [h3] at h2
      linarith [h1, aux_sym_10106, h5, h2]
    rw [h_step_35146, show (F.S.P : ℝ) = (E.P : ℝ) by rw [hSP]]
    have hPN : (0 : ℝ) ≤ (E.P : ℝ) * F.S.N (k + 1) := by positivity
    calc 4 * (Fintype.card E.w.D : ℝ) * E.w.aux_sym_9065 ^ 3 * (E.P : ℝ) * F.S.N (k + 1) =
          (4 * (Fintype.card E.w.D : ℝ) * E.w.aux_sym_9065 ^ 3) * ((E.P : ℝ) * F.S.N (k + 1)) := by ring
      _ ≤ (E.sc.τ * E.Υ) * ((E.P : ℝ) * F.S.N (k + 1)) := mul_le_mul_of_nonneg_right h_step_31713 hPN
      _ = E.sc.τ * ((E.P : ℝ) * E.Υ * F.S.N (k + 1)) := by ring
  have h_step_4223 := aux_lem_2022 F hk
  have h_step_6856 : AuxNs2909 (F.X.X k) := aux_sym_1069.aux_sym_9113 h_step_4223
  have aux_sym_6640 : k + 1 ≤ F.S.r := by omega
  have h_step_4397 : AuxNs2909 (F.X.X' k) :=
    (aux_iff_lem_1763.1 (aux_sym_1069.aux_sym_9113 (F.X.aux_lem_18355 (k + 1) aux_sym_6640))).1 ⟨k, by omega⟩
  have hNames := aux_lem_33406 F hk
  have h_step_21345 : ∀ γ, AuxNs2909 (aux_sym_5124 F k γ) := fun γ => (aux_iff_lem_1763.1 hNames).1 γ
  have h_step_13760 : ∀ α, AuxNs2909 (aux_sym_5721 F k (aux_sym_233 k F.S.r α)) := by
    rintro (_ | γ)
    · show AuxNs2909 (aux_sym_5721 F k k); rw [aux_lem_25322]; exact h_step_6856
    · exact h_step_21345 γ
  have h_step_36927 : ∀ α, AuxNs2909 (aux_sym_5721 F (k + 1) (aux_sym_233 k F.S.r α)) := by
    rintro (_ | γ)
    · show AuxNs2909 (aux_sym_5721 F (k + 1) k); rw [aux_eq_lem_3474]; exact h_step_4397
    · rw [eq_of_scheme_lem_450]; exact h_step_21345 γ
  have h_step_32598 : ∀ j, aux_sym_10207.AuxNs5212 E.w E.sc E.aux_sym_2847 E.B F.m' (F.e j) :=
    fun j => ⟨hm1, F.fld_2649, E.g, E.aux_sym_7415, E.fld_2971, aux_lem_20776 F j⟩
  have aux_sym_6778 : ∀ aux_sym_2730, (aux_sym_2730 = k ∨ aux_sym_2730 = k + 1) → (∀ α, AuxNs2909 (aux_sym_5721 F aux_sym_2730 (aux_sym_233 k F.S.r α))) →
      E.w.AuxNs6522 (aux_sym_10207.AuxStruct286.depth E.sc F.m') (aux_sym_212 F k) (fun α => E.w.algHomDef_175 1 (aux_sym_5721 F aux_sym_2730 (aux_sym_233 k F.S.r α))) (aux_sym_4646 F aux_sym_2730) := by
    intro aux_sym_2730 h_step_3248 hU
    have h := E.ℛ.fld_2934 F.m' (fun α : Option (Spec k F.S.r ⊕ Unit) => F.e (aux_sym_233 k F.S.r α))
      (fun α => F.S.N (aux_sym_233 k F.S.r α)) (fun α => aux_sym_5721 F aux_sym_2730 (aux_sym_233 k F.S.r α)) (fun _ => 1) h_step_55692
      (fun α => h_step_32598 _) (fun α => F.adm _ (aux_le_lem_6615 F hk α)) hU (fun _ => le_rfl)
    simp only [one_smul] at h
    rw [aux_lem_23003 F hk h_step_3248]
    exact h
  have hx1 := aux_sym_6778 (k + 1) (Or.inr rfl) h_step_36927
  have hx0 := aux_sym_6778 k (Or.inl rfl) h_step_13760
  have hV1 : (fun α : Option (Spec k F.S.r ⊕ Unit) => E.w.algHomDef_175 1 (aux_sym_5721 F (k + 1) (aux_sym_233 k F.S.r α))) =
      fun α => α.elim (E.w.algHomDef_175 1 (F.X.X' k)) fun γ => E.w.algHomDef_175 1 (aux_sym_5124 F k γ) := by
    funext α
    rcases α with _ | γ
    · show E.w.algHomDef_175 1 (aux_sym_5721 F (k + 1) k) = E.w.algHomDef_175 1 (F.X.X' k)
      rw [aux_eq_lem_3474]
    · show E.w.algHomDef_175 1 (aux_sym_5721 F (k + 1) (aux_sym_233 k F.S.r (some γ))) = E.w.algHomDef_175 1 (aux_sym_5124 F k γ)
      rw [eq_of_scheme_lem_450]; rfl
  have hV0 : (fun α : Option (Spec k F.S.r ⊕ Unit) => E.w.algHomDef_175 1 (aux_sym_5721 F k (aux_sym_233 k F.S.r α))) =
      fun α => α.elim (E.w.algHomDef_175 1 (F.X.X k)) fun γ => E.w.algHomDef_175 1 (aux_sym_5124 F k γ) := by
    funext α
    rcases α with _ | γ
    · show E.w.algHomDef_175 1 (aux_sym_5721 F k k) = E.w.algHomDef_175 1 (F.X.X k)
      rw [aux_lem_25322]
    · rfl
  rw [hV1] at hx1
  rw [hV0] at hx0
  have aux_sym_3530 : ∀ P ∈ (aux_sym_10207.AuxStruct286.depth E.sc F.m').ω.S, ∃ h_step_41180 : (Spec k F.S.r ⊕ Unit) × (L ≃ₐ[ℚ] L) → aux_sym_1797 →
      ZMod ((P : ℕ) ^ (aux_sym_10207.AuxStruct286.depth E.sc F.m').n),
      E.w.algHomZmodDef_5 P (aux_sym_10207.AuxStruct286.depth E.sc F.m').n ((aux_sym_10207.AuxStruct286.depth E.sc F.m').τ / 4) h_step_41180 (fun γ => E.w.algHomDef_175 1 (aux_sym_5124 F k γ)) := by
    intro P hP
    have hPs : P ∈ E.w.aux_sym_5458 := E.aux_sym_7415.2.2.1.2.1 (Finset.mem_coe.mpr hP)
    set aux_sym_4879 : ℝ := E.g.β * E.sc.T with h_step_18648
    have hB : 100 ≤ aux_sym_4879 := by
      rw [h_step_18648]
      exact le_trans (by linarith : (100 : ℝ) ≤ 1 * E.sc.T) (mul_le_mul_of_nonneg_right h_step_10953 (by linarith))
    have aux_sym_4104 : (10000 : ℝ) ≤ aux_sym_4879 ^ 2 := by
      calc (10000 : ℝ) = 100 * 100 := by norm_num
        _ ≤ aux_sym_4879 * aux_sym_4879 := mul_le_mul hB hB (by norm_num) (by linarith)
        _ = aux_sym_4879 ^ 2 := by ring
    set M : ℕ := ⌊aux_sym_4879 ^ 2⌋₊ with h_step_20107
    have hM1 : aux_sym_4879 ^ 2 - 1 < (M : ℝ) := Nat.sub_one_lt_floor _
    have hM2 : (M : ℝ) ≤ aux_sym_4879 ^ 2 := Nat.floor_le (sq_nonneg _)
    have h_step_52482 : (0 : ℝ) < M := by linarith
    have h_step_17019 : 0 < M := by exact_mod_cast h_step_52482
    have h_step_43370 : ((P : ℕ) : ℝ) ≤ E.sc.Y := (E.sc.aux_sym_7862 P hP).2
    have h_step_43576 : (0 : ℝ) < ((P : ℕ) : ℝ) ^ (aux_sym_10207.AuxStruct286.depth E.sc F.m').n := pow_pos (by exact_mod_cast P.2.pos) _
    obtain ⟨h_step_41180, h_step_29080⟩ := E.w.alg_hom_zmod_exists_lem_4 hPs (aux_sym_10207.AuxStruct286.depth E.sc F.m').n (q := aux_sym_4014 F k)
      ((P : ℕ) ^ (aux_sym_10207.AuxStruct286.depth E.sc F.m').n * M) (Nat.le_mul_of_pos_right _ h_step_17019)
      (fun γ => by
        have h₁ := (F.adm _ (aux_le_lem_6615 F hk (some γ))).1
        have h₂ : ((P : ℕ) : ℝ) ^ (aux_sym_10207.AuxStruct286.depth E.sc F.m').n * M ≤ E.sc.Y ^ F.m' * E.sc.lo := by
          rw [hn]
          exact mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) h_step_43370 _) (hM2.trans h_step_21650) h_step_52482.le
            (pow_nonneg h_step_33655 _)
        have h₃ : ((((P : ℕ) ^ (aux_sym_10207.AuxStruct286.depth E.sc F.m').n * M : ℕ)) : ℝ) ≤ (aux_sym_4014 F k γ : ℝ) := by
          push_cast; exact h₂.trans h₁
        exact_mod_cast h₃)
      (aux_sym_5124 F k) hNames
    refine ⟨h_step_41180, h_step_29080.1, fun α τ' => (h_step_29080.2 α τ').trans ?_⟩
    push_cast
    rw [mul_comm (Fintype.card E.w.D : ℝ), mul_div_mul_left _ _ h_step_43576.ne',
      div_le_div_iff₀ h_step_52482 (by norm_num)]
    have h_step_45916 : 0 < E.g.β := by linarith
    have h_step_2030 : (Fintype.card E.w.D : ℝ) * 4 ≤ E.g.β⁻¹ * (aux_sym_4879 ^ 2 / 2) := by
      have : E.g.β⁻¹ * (aux_sym_4879 ^ 2 / 2) = E.g.β * E.sc.T ^ 2 / 2 := by
        rw [h_step_18648]; field_simp
      rw [this]
      have aux_sym_5336 : (Fintype.card E.w.D : ℝ) * 4 ≤ 4 * E.sc.T := by linarith [hd, hZT]
      have aux_sym_5555 : 8 * E.sc.T ≤ E.sc.T * E.sc.T := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      have aux_sym_3657 : E.sc.T * E.sc.T ≤ E.g.β * E.sc.T ^ 2 := by
        rw [← sq]; exact le_mul_of_one_le_left (sq_nonneg _) h_step_10953
      linarith
    calc (Fintype.card E.w.D : ℝ) * 4 ≤ E.g.β⁻¹ * (aux_sym_4879 ^ 2 / 2) := h_step_2030
      _ ≤ E.sc.τ * M := mul_le_mul h_step_34208 (by linarith) (by positivity) (by linarith [inv_pos.mpr h_step_45916])
  let aux_sym_7877 : aux_sym_9833.Field.AuxNs305.AuxNs4655 E.w (aux_sym_10207.AuxStruct286.depth E.sc F.m') E.g c₀ (Spec k F.S.r) Unit (aux_sym_8659 F k)
      (aux_sym_8728 E.w.D (F.S.N (k + 1))) (F.S.N k) (aux_sym_4014 F k) :=
    { j := ()
      τ := F.τ
      card := hcard
      a := aux_sym_212 F k
      aux_sym_3831 := fun t => by rw [hn]; exact (aux_lem_20776 F _ t.2).1
      fld_2634 := fun t => (aux_lem_20776 F _ t.2).2.1
      le_one := fun t => (aux_lem_20776 F _ t.2).2.2
      aux_sym_998 := E.g.β * E.Z
      fld_529 := le_mul_of_one_le_right (by linarith) aux_sym_1266
      fld_901 := mul_le_mul_of_nonneg_left (hZT.trans (le_self_pow₀ (by linarith) (by norm_num))) (by linarith)
      int := fun m μ => aux_lem_22489 F k m μ
      aux_sym_10411 := fun m μ h => by
        have := aux_le_lem_3817 F k m μ (by linarith) h
        rw [hA] at this
        exact ⟨this.1, this.2.1⟩
      eq := fun τ' h => eq_of_alg_hom_lem_179 F k h
      X := F.X.X k
      T₀ := T₀ F k
      T₁ := F.X.X (k + 1)
      exp_card_fld := h_step_49716
      aux_sym_6761 := h_step_33525
      aux_sym_4795 := h_step_4223
      U := aux_sym_5124 F k
      fld_499 := h_step_21345
      fld_1426 := fun a => by
        rcases a with i | i
        · rw [aux_eq_lem_13603]
          intro ω ω' h
          exact congrFun (congrArg Prod.fst h) i
        · rw [aux_eq_lem_8209]
          intro ω ω' h
          exact congrFun (congrArg Prod.snd h) i
      fld_1194 := fun b => by
        obtain ⟨⟩ := b
        rw [aux_eq_lem_3636]
        exact aux_sym_1069.aux_lem_22342 _
      log_card_fld_3 := h_step_43771
      aux_sym_3530 := aux_sym_3530
      log_card_fld_4 := h_step_5087 }
  have hw := aux_sym_6851 F hZT
  have h_step_38639 : aux_sym_7877.AuxNs6111 (E.expDef_32 F.i) (expDef_34 E F.i) := fun m μ h => by
    have := aux_le_lem_3817 F k m μ (by linarith) h
    exact ⟨this.2.2.1, this.2.2.2⟩
  have hu : E.p.1.ι (F.τ • ((F.S.P : ℕ) : 𝓞 L)) = 0 := by
    have h1 : F.τ • ((F.S.P : ℕ) : 𝓞 L) = ((F.S.P : ℕ) : 𝓞 L) := by
      first
        | simp
        | exact map_natCast (MulSemiringAction.toRingHom _ _ F.τ) _
    rw [h1, hSP]
    exact aux_sym_9833.Field.ring_hom_mem_lem_6 _
  have hu0 : E.p.1.ι (F.τ • (0 : 𝓞 L)) = 0 := by rw [_root_.smul_zero, map_zero]
  have hl : Real.log (1 + NumberField.house ((((F.S.P : ℕ) : 𝓞 L)) : L)) ≤ E.sc.T := by
    have h1 : NumberField.house ((((F.S.P : ℕ) : 𝓞 L)) : L) = (F.S.P : ℝ) := by
      have := NumberField.house_intCast (K := L) (F.S.P : ℤ)
      simpa using this
    rw [h1]
    have h2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + F.S.P by positivity)
    have h3 : (F.S.P : ℝ) ≤ E.sc.T := by rw [hSP]; exact h_step_44540
    linarith
  have h_step_17229 : Real.log (1 + NumberField.house (((0 : 𝓞 L)) : L)) ≤ E.sc.T := by
    have h1 : NumberField.house (((0 : 𝓞 L)) : L) = 0 := by simp [NumberField.house]
    rw [h1]; simp; linarith
  have h_step_14732 : Loc (E.w.algHomDef_175 1 (F.X.X' k)) := Loc.comp h_step_4397.1 (fun z : aux_sym_8728 E.w.D (F.S.N k) => aux_sym_1850 (E.w.aux_decl_33 1) z)
  have h_step_6273 : Loc (E.w.algHomDef_175 1 (F.X.X k)) := Loc.comp h_step_6856.1 (fun z : aux_sym_8728 E.w.D (F.S.N k) => aux_sym_1850 (E.w.aux_decl_33 1) z)
  have hp1 : aux_sym_297 (fun o => E.w.algHomDef_175 1 (F.X.X' k) o ≠
      E.w.algHomDef_175 1 (F.X.X k) o + ((F.S.P : ℕ) : 𝓞 L) * E.w.algHomDef_175 1 (aux_sym_5124 F k (.inr ())) o) ≤ E.sc.τ / 4 := by
    rw [aux_eq_lem_3636]; exact aux_decl_32 F hk h4
  have hp0 : aux_sym_297 (fun o => E.w.algHomDef_175 1 (F.X.X k) o ≠
      E.w.algHomDef_175 1 (F.X.X k) o + (0 : 𝓞 L) * E.w.algHomDef_175 1 (aux_sym_5124 F k (.inr ())) o) ≤ E.sc.τ / 4 := by
    have : aux_sym_297 (fun o => E.w.algHomDef_175 1 (F.X.X k) o ≠
        E.w.algHomDef_175 1 (F.X.X k) o + (0 : 𝓞 L) * E.w.algHomDef_175 1 (aux_sym_5124 F k (.inr ())) o) = 0 := by simp [aux_sym_297]
    rw [this]; linarith [E.sc.aux_sym_3445]
  have hS := hc₀ E.w E.cp E.p E.S
  exact hS (aux_sym_10207.AuxStruct286.depth E.sc F.m') E.g (aux_sym_9833.Field.AuxNs305.AuxNs1686.AuxNs3444.mono E.w (by omega) E.aux_sym_7415) h_step_44540
    (Spec k F.S.r) Unit (aux_sym_8659 F k) (aux_sym_8728 E.w.D (F.S.N (k + 1))) (F.S.N k) (aux_sym_4014 F k) aux_sym_7877
    (E.expDef_32 F.i) (expDef_34 E F.i) hw.1 hw.2.1 hw.2.2.1 hw.2.2.2 h_step_38639
    ((F.S.P : ℕ) : 𝓞 L) 0 hu hu0 hl h_step_17229 (E.w.algHomDef_175 1 (F.X.X' k)) (E.w.algHomDef_175 1 (F.X.X k)) h_step_14732 h_step_6273 hp1 hp0
    (aux_sym_4646 F (k + 1)) (aux_sym_4646 F k) hx1 hx0

end aux_sym_10207.AuxNs3964.AuxNs2764

end
