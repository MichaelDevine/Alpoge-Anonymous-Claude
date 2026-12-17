module
public import Proofs.Measure.MeasureLogSqrtDefs2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.AuxNs5455.AuxNs2853
open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_5838 aux_sym_10207.AuxNs4777 aux_sym_10207.AuxNs5455


namespace MeasureExpNs7

theorem exp_finset_eq_lem_2 (η : ℝ) (T : ℕ) :
    ∑ k ∈ Finset.Ico (0 : ℤ) T, (Real.exp ((k + 1) * η) - Real.exp (k * η)) = Real.exp (T * η) - 1 := by
  have hI : Finset.Ico (0 : ℤ) T = (Finset.range T).map Nat.castEmbedding := by
    ext k
    simp only [Finset.mem_Ico, Finset.mem_map, Finset.mem_range, Nat.castEmbedding_apply]
    constructor
    · rintro ⟨h1, h2⟩
      have h3 := Int.toNat_of_nonneg h1
      exact ⟨k.toNat, by omega, h3⟩
    · rintro ⟨a, ha, rfl⟩
      omega
  rw [hI, Finset.sum_map]
  simp only [Nat.castEmbedding_apply, Int.cast_natCast]
  have h := Finset.sum_range_sub (fun i : ℕ => Real.exp (i * η)) T
  push_cast at h
  simpa using h

theorem aux_le_lem_1498 {η : ℝ} (hη : 0 < η) : 0 ≤ logDef_54 η := by
  unfold logDef_54
  exact Int.ceil_nonneg (div_nonneg (Real.log_nonneg (by norm_num)) hη.le)

theorem exp_le_lem_33 {η : ℝ} (hη : 0 < η) (h_step_21851 : η ≤ 1 / 100) : Real.exp (logDef_54 η * η) ≤ 2 := by
  have hc : ((logDef_54 η : ℤ) : ℝ) < Real.log 1.8 / η + 1 := by
    unfold logDef_54
    exact Int.ceil_lt_add_one _
  have h1 : (logDef_54 η : ℝ) * η < Real.log 1.8 + η := by
    have := mul_lt_mul_of_pos_right hc hη
    rwa [add_mul, div_mul_cancel₀ _ hη.ne', one_mul] at this
  have h2 : Real.log 1.8 = Real.log 2 + Real.log (9 / 10) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  have h3 : Real.log (9 / 10) ≤ 9 / 10 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
  have h4 : (logDef_54 η : ℝ) * η ≤ Real.log 2 := by linarith
  calc Real.exp (logDef_54 η * η) ≤ Real.exp (Real.log 2) := Real.exp_le_exp.mpr h4
    _ = 2 := Real.exp_log (by norm_num)

theorem aux_le_lem_8382 (P : aux_sym_2427) {η : ℝ} (hη : 0 < η) (m : ℕ) (k₀ k₁ : ℤ) : 0 ≤ P.wt η m k₀ k₁ := by
  unfold aux_sym_2427.wt
  refine Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => mul_nonneg (NNReal.coe_nonneg _) ?_
  rw [sub_nonneg, Real.exp_le_exp]
  nlinarith

theorem aux_le_lem_2208 (d : ℤ → ℕ) : ∀ j k, aux_sym_2427.aux_decl_583 d j k ≤ 1 := by
  intro j k
  unfold aux_sym_2427.aux_decl_583
  split_ifs <;> simp

theorem aux_le_lem_6234 (P : aux_sym_2427) {η : ℝ} (hη : 0 < η) (h_step_21851 : η ≤ 1 / 100) (m : ℕ) (hP : ∀ j k, P j k ≤ 1) :
    P.wt η m 0 (logDef_54 η) ≤ m := by
  have hlen : ∀ k : ℤ, 0 ≤ Real.exp ((k + 1) * η) - Real.exp (k * η) := fun k =>
    sub_nonneg.mpr (Real.exp_le_exp.mpr (by nlinarith))
  have h1 : P.wt η m 0 (logDef_54 η) ≤ ∑ _j ∈ Finset.range m, ∑ k ∈ Finset.Ico (0 : ℤ) (logDef_54 η),
      (Real.exp ((k + 1) * η) - Real.exp (k * η)) := by
    unfold aux_sym_2427.wt
    refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => ?_
    have h' : (P j k : ℝ) ≤ 1 := by exact_mod_cast hP j k
    exact mul_le_of_le_one_left (hlen k) h'
  have h2 : ∑ k ∈ Finset.Ico (0 : ℤ) (logDef_54 η), (Real.exp ((k + 1) * η) - Real.exp (k * η)) ≤ 1 := by
    obtain ⟨T, hT⟩ : ∃ T : ℕ, logDef_54 η = T := ⟨_, (Int.toNat_of_nonneg (aux_le_lem_1498 hη)).symm⟩
    have he := exp_le_lem_33 hη h_step_21851
    rw [hT] at he ⊢
    rw [exp_finset_eq_lem_2]
    push_cast at he
    linarith
  calc P.wt η m 0 (logDef_54 η) ≤ _ := h1
    _ ≤ ∑ _j ∈ Finset.range m, (1 : ℝ) := Finset.sum_le_sum fun j _ => h2
    _ = m := by simp

theorem finset_sum_mem_lem_72 (η : ℝ) (m : ℕ) {Λ : Type} [Fintype Λ] (f : Λ → ℤ → ℕ) (g : ℕ → ℝ) :
    ∑ α : Λ × Fin (m + 1), aux_sym_2427.wt (auxDef_4878 m f α) η m 0 (logDef_54 η) * g α.2 =
      ∑ s ∈ Finset.range (m + 1), auxDef_11608 η m f s * g s := by
  have h1 : ∀ i : Fin (m + 1), ∑ ℓ : Λ, aux_sym_2427.wt (auxDef_4878 m f (ℓ, i)) η m 0 (logDef_54 η) * g (ℓ, i).2 =
      auxDef_11608 η m f i * g i := by
    intro i
    rw [auxDef_11608, Finset.sum_mul]
    rfl
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine (Finset.sum_congr rfl fun i _ => h1 i).trans ?_
  exact Fin.sum_univ_eq_sum_range (fun s => auxDef_11608 η m f s * g s) (m + 1)

end MeasureExpNs7

theorem log_finset_le_lem_20 {h η : ℝ} {m : ℕ} {Λ : Type} [Fintype Λ] {f : Λ → ℤ → ℕ} {e e' : ℕ → ℕ} {E Θ : ℝ}
    (hh : 0 ≤ h) (hη : 0 < η) (h_step_21851 : η ≤ 1 / 100) (h_step_3053 : AuxNs6111 η f) (hf : ∀ ℓ k, f ℓ k ≤ m)
    (hee : ∀ s ≤ m, e s ≤ e' s) (aux_sym_7719 : ∀ s ≤ m, (e' s : ℝ) ≤ Θ) (h_step_4308 : 0 ≤ E) (hE : E ≤ Θ) (hΘ : 1 ≤ Θ)
    (h_step_22233 : (m : ℝ) ≤ Θ) :
    logCardSumDef_2 h η m f e E + h * Real.log 2 * ∑ s ∈ Finset.range (m + 1), auxDef_11608 η m f s * ((e' s : ℝ) - e s) =
      logCardSumDef_2 h η m f e' E ∧
    0 ≤ logCardSumDef_2 h η m f e E ∧
    logCardSumDef_2 h η m f e' E ≤ 2 * h * (Fintype.card (Λ × Fin (m + 1)) : ℝ) * Θ ^ 2 ∧
    (∀ s, 0 ≤ auxDef_11608 η m f s) ∧ ∀ s, auxDef_11608 η m f s ≤ (Fintype.card Λ : ℝ) * m := by
  have hw : ∀ α : Λ × Fin (m + 1), 0 ≤ aux_sym_2427.wt (auxDef_4878 m f α) η m 0 (logDef_54 η) := fun α =>
    MeasureExpNs7.aux_le_lem_8382 _ hη m 0 (logDef_54 η)
  have hw1 : ∀ α : Λ × Fin (m + 1), aux_sym_2427.wt (auxDef_4878 m f α) η m 0 (logDef_54 η) ≤ m := fun α =>
    MeasureExpNs7.aux_le_lem_6234 _ hη h_step_21851 m (MeasureExpNs7.aux_le_lem_2208 _)
  have aux_sym_7560 : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9
    linarith
  have h_step_17229 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hc : (0 : ℝ) ≤ Fintype.card (Λ × Fin (m + 1)) := Nat.cast_nonneg _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have key : ∑ s ∈ Finset.range (m + 1), auxDef_11608 η m f s * ((e' s : ℝ) - e s) =
        ∑ α : Λ × Fin (m + 1), aux_sym_2427.wt (auxDef_4878 m f α) η m 0 (logDef_54 η) * ((e' α.2 : ℝ) - e α.2) :=
      (MeasureExpNs7.finset_sum_mem_lem_72 η m f fun s => (e' s : ℝ) - e s).symm
    have split : ∑ α : Λ × Fin (m + 1), aux_sym_2427.wt (auxDef_4878 m f α) η m 0 (logDef_54 η) * (e' α.2 : ℝ) * Real.log 2 =
        ∑ α : Λ × Fin (m + 1), aux_sym_2427.wt (auxDef_4878 m f α) η m 0 (logDef_54 η) * (e α.2 : ℝ) * Real.log 2 +
          Real.log 2 * ∑ α : Λ × Fin (m + 1),
            aux_sym_2427.wt (auxDef_4878 m f α) η m 0 (logDef_54 η) * ((e' α.2 : ℝ) - e α.2) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun α _ => by ring
    rw [key]
    unfold logCardSumDef_2
    rw [split]
    ring
  · have hs : 0 ≤ ∑ α : Λ × Fin (m + 1), aux_sym_2427.wt (auxDef_4878 m f α) η m 0 (logDef_54 η) * (e α.2 : ℝ) * Real.log 2 :=
      Finset.sum_nonneg fun α _ => mul_nonneg (mul_nonneg (hw α) (Nat.cast_nonneg _)) h_step_17229
    unfold logCardSumDef_2
    have h1 := mul_nonneg hh hs
    have h2 := mul_nonneg (mul_nonneg hh hc) h_step_4308
    linarith
  · have h_step_12338 : ∀ α : Λ × Fin (m + 1),
        aux_sym_2427.wt (auxDef_4878 m f α) η m 0 (logDef_54 η) * (e' α.2 : ℝ) * Real.log 2 ≤ Θ ^ 2 := by
      intro α
      have hα : (α.2 : ℕ) ≤ m := Nat.lt_succ_iff.mp α.2.isLt
      have h1 : aux_sym_2427.wt (auxDef_4878 m f α) η m 0 (logDef_54 η) * (e' α.2 : ℝ) ≤ Θ * Θ :=
        mul_le_mul ((hw1 α).trans h_step_22233) (aux_sym_7719 _ hα) (Nat.cast_nonneg _) (by linarith)
      have h2 : 0 ≤ aux_sym_2427.wt (auxDef_4878 m f α) η m 0 (logDef_54 η) * (e' α.2 : ℝ) :=
        mul_nonneg (hw α) (Nat.cast_nonneg _)
      nlinarith
    have hsum : ∑ α : Λ × Fin (m + 1), aux_sym_2427.wt (auxDef_4878 m f α) η m 0 (logDef_54 η) * (e' α.2 : ℝ) * Real.log 2 ≤
        (Fintype.card (Λ × Fin (m + 1)) : ℝ) * Θ ^ 2 := by
      calc _ ≤ ∑ _α : Λ × Fin (m + 1), Θ ^ 2 := Finset.sum_le_sum fun α _ => h_step_12338 α
        _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have aux_sym_2947 : E ≤ Θ ^ 2 := by nlinarith
    have h3 : h * (Fintype.card (Λ × Fin (m + 1)) : ℝ) * E ≤ h * (Fintype.card (Λ × Fin (m + 1)) : ℝ) * Θ ^ 2 :=
      mul_le_mul_of_nonneg_left aux_sym_2947 (mul_nonneg hh hc)
    have h4 := mul_le_mul_of_nonneg_left hsum hh
    unfold logCardSumDef_2
    linarith
  · intro s
    exact Finset.sum_nonneg fun ℓ _ => MeasureExpNs7.aux_le_lem_8382 _ hη m 0 (logDef_54 η)
  · intro s
    calc auxDef_11608 η m f s ≤ ∑ h_step_30630 : Λ, (m : ℝ) :=
          Finset.sum_le_sum fun ℓ _ => MeasureExpNs7.aux_le_lem_6234 _ hη h_step_21851 m (MeasureExpNs7.aux_le_lem_2208 _)
      _ = (Fintype.card Λ : ℝ) * m := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end aux_sym_10207.AuxNs5455.AuxNs2853
