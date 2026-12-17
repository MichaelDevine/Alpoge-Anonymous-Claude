module

public import Proofs.Measure.MeasureGaloisNumberField101
public import Proofs.Measure.MeasureGaloisNumberFieldEqZero12
public import Proofs.Measure.MeasureGaloisNumberFieldEq95
public import Proofs.Measure.MeasureGaloisNumberFieldLt9
public import Proofs.Measure.MeasureGaloisNumberFieldLe125
public import Proofs.Measure.MeasureGaloisNumberFieldEq2
public import Proofs.Measure.MeasureGaloisNumberFieldEq

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace MeasureGaloisNs67

variable {E : AuxNs3964 L}

theorem aux_sym_2189 (F : E.AuxNs6642) (τ : L ≃ₐ[ℚ] L) (k : ℕ) (μ : ℝ) : F.y τ k μ = 0 ∨ F.y τ k μ = 1 := by
  have hi : F.i < E.aux_sym_7328 := by have := F.aux_sym_5094; omega
  simp only [AuxNs6642.y, AuxNs3964.aux_sym_205]
  rw [Finset.sum_eq_single F.i (fun j _ hj => ?_) (fun h => absurd (Finset.mem_range.mpr hi) h)]
  · split_ifs
    · by_cases hμ : μ ∈ E.aux_sym_3794 F.i
      · right
        simp [Set.indicator_of_mem hμ]
      · left
        simp [Set.indicator_of_notMem hμ]
    · left
      rfl
  · simp [aux_sym_7240, hj]

theorem eq_of_alg_hom_lem_155 (F : E.AuxNs6642) (τ : L ≃ₐ[ℚ] L) (k : ℕ) (μ : ℝ) :
    (F.y τ k μ : ℝ) * F.y τ k μ = F.y τ k μ := by
  rcases aux_sym_2189 F τ k μ with h | h <;> simp [h]

theorem aux_eq_lem_14542 (F : E.AuxNs6642) (m : ℕ) : sumDef_210 m F.y = aux_sym_10827 m F.y F.y := by
  simp only [sumDef_210, aux_sym_10827, integralNnrealFinsetDef_3, integralNnrealFinsetDef, eq_of_alg_hom_lem_155]

theorem aux_eq_zero_lem_94 (m : ℕ) : sumDef_210 m (0 : aux_sym_4209 L) = 0 := by
  simp [sumDef_210, integralNnrealFinsetDef_3]

theorem aux_eq_zero_lem_1006 (x : E.w.W.M.F) : aux_sym_6129 x 0 = 0 := by
  simp [aux_sym_10020.aux_sym_6129, aux_sym_10020.aux_sym_2804]

theorem aux_le_lem_6511 (E : AuxNs3964 L) (k : ℕ) : 2 * (E.Z ^ (k + 1))⁻¹ ≤ (E.Z ^ k)⁻¹ := by
  have aux_sym_5944 : (100 : ℝ) ≤ E.Z := E.aux_sym_5516
  have h_step_1054 : 0 < E.Z := by linarith
  have aux_sym_6646 : 0 < (E.Z ^ k)⁻¹ := by positivity
  have h_step_4717 : E.Z⁻¹ * 2 ≤ 1 := by
    rw [inv_mul_le_iff₀ h_step_1054]
    linarith
  rw [pow_succ, mul_inv]
  nlinarith [mul_le_mul_of_nonneg_left h_step_4717 aux_sym_6646.le]

theorem aux_le_lem_5084 (E : AuxNs3964 L) {M : ℝ} {κ : ℕ} (hM : M ≤ E.Z ^ κ) (k : ℕ) :
    M * (E.Z ^ (k + κ + 1))⁻¹ ≤ (E.Z ^ (k + 1))⁻¹ := by
  have aux_sym_5944 : (100 : ℝ) ≤ E.Z := E.aux_sym_5516
  have h_step_1054 : 0 < E.Z := by linarith
  calc M * (E.Z ^ (k + κ + 1))⁻¹ ≤ E.Z ^ κ * (E.Z ^ (k + κ + 1))⁻¹ :=
        mul_le_mul_of_nonneg_right hM (by positivity)
    _ = (E.Z ^ (k + 1))⁻¹ := by
        rw [show k + κ + 1 = κ + (k + 1) by ring, pow_add]
        field_simp

end MeasureGaloisNs67

open MeasureGaloisNs67 in
theorem aux_le_lem_9843 (hH : AuxNs305.expNnrealDef_4 L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c → ∀ F : E.AuxNs6642, (F.M : ℝ) ≤ E.Z ^ κ →
    aux_sym_6129 (E.S.aux_sym_27 F.p) (E.S.aux_sym_27 F.aux_sym_7479) ≤ aux_sym_2804 F.aux_sym_7479 ^ 2 + (E.Z ^ k)⁻¹ ∧ aux_sym_2804 F.aux_sym_7479 ^ 2 ≤ aux_sym_6129 F.p F.aux_sym_7479 + (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨k', c₁, h₁⟩ := card_sum_le_lem_48 (L := L) (κ + 1) (k + 1)
  obtain ⟨c₂, h₂⟩ := aux_exists_lem_144 hH k'
  obtain ⟨c₃, h₃⟩ := aux_le_lem_6974 (L := L)
  obtain ⟨c₄, h₄⟩ := AuxNs3204.AuxNs4248.AuxNs3431.aux_le_lem_5603 hH (k + κ + 1)
  refine ⟨c₁ + c₂ + c₃ + c₄ + κ + k + 3, ?_⟩
  intro E hE F hM
  obtain ⟨h_step_34073, h_step_51285, h_step_38262, h_step_26243⟩ := h₃ E (hE.mono (by omega)) F
  obtain ⟨-, h_step_52497⟩ := h₂ E (hE.mono (by omega)) F
  obtain ⟨-, hXs, -, h_step_51372⟩ := aux_lem_6457 F
  have aux_sym_5944 : (100 : ℝ) ≤ E.Z := E.aux_sym_5516
  have h_step_1054 : 0 < E.Z := by linarith
  have hc3 : 3 ≤ E.aux_sym_2847 := le_trans (by omega) hE.1
  have aux_sym_9572 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.aux_sym_5686
  have h_step_41466 : 0 < E.sc.T := lt_of_lt_of_le one_pos aux_sym_9572
  have h_step_14050 : E.sc.e * E.sc.T ^ 2 ≤ (E.sc.T)⁻¹ := by
    have he : E.sc.e ≤ (E.sc.T ^ E.aux_sym_2847)⁻¹ := E.aux_sym_7415.1.1.1
    have hp : E.sc.T ^ 3 ≤ E.sc.T ^ E.aux_sym_2847 := pow_le_pow_right₀ aux_sym_9572 hc3
    have hpos : 0 < E.sc.T ^ 3 := by positivity
    have h_step_9279 : E.sc.e ≤ (E.sc.T ^ 3)⁻¹ := le_trans he (inv_anti₀ hpos hp)
    calc E.sc.e * E.sc.T ^ 2 ≤ (E.sc.T ^ 3)⁻¹ * E.sc.T ^ 2 :=
          mul_le_mul_of_nonneg_right h_step_9279 (by positivity)
      _ = (E.sc.T)⁻¹ := by
          have aux_sym_4786 : E.sc.T ≠ 0 := h_step_41466.ne'
          field_simp
  have h_step_37116 : E.Z ^ (k + κ + 1) ≤ E.sc.T :=
    le_trans (pow_le_pow_right₀ (by linarith) (by omega)) hE.2.1
  have h_step_13051 : (F.M : ℝ) * (E.sc.e * E.sc.T ^ 2) ≤ (E.Z ^ (k + 1))⁻¹ := by
    have aux_sym_7333 : (0 : ℝ) ≤ F.M := Nat.cast_nonneg _
    calc (F.M : ℝ) * (E.sc.e * E.sc.T ^ 2) ≤ F.M * (E.Z ^ (k + κ + 1))⁻¹ :=
          mul_le_mul_of_nonneg_left (h_step_14050.trans (inv_anti₀ (by positivity) h_step_37116)) aux_sym_7333
      _ ≤ (E.Z ^ (k + 1))⁻¹ := aux_le_lem_5084 E hM k
  have h_step_10441 := aux_le_lem_6511 E k
  let aux_sym_5987 : Option (Fin F.M) → aux_sym_4209 L := fun i => i.elim F.aux_sym_5344 fun _ => F.s
  let co : Option (Fin F.M) → aux_sym_4209 L := fun i => i.elim 0 fun _ => F.y
  have h_step_7003 := h_step_34073 F.aux_sym_5344 (by simp) F.q (by simp)
  have h_step_45078 : aux_sym_4209.aux_sym_7508 E.g F.m (0 : aux_sym_4209 L) := by
    have h := aux_lem_4613 (AuxNs3204.AuxNs6324.aux_sym_2173 F) (t := 0) zero_le_one
    rwa [zero_smul] at h
  have h_step_9688 : ∀ i, E.AuxNs2627 F.m (aux_sym_5987 i) (F.aux_sym_4692 i) := by
    intro i
    cases i with
    | none => exact h_step_7003
    | some _ => exact h_step_34073 F.s (by simp) F.q₁ (by simp)
  have hFc : ∀ i, E.AuxNs2627 F.m (co i) (F.aux_sym_4692 i) := by
    intro i
    cases i with
    | none => exact ⟨h_step_7003.1, h_step_7003.2.1, h_step_7003.2.2.1, h_step_45078, h_step_7003.2.2.2.2⟩
    | some _ => exact h_step_34073 F.y (by simp) F.q₁ (by simp)
  have h_step_55117 : E.AuxNs2658 F.m (2 * F.r) (E.Z ^ k')⁻¹ (0 : aux_sym_4209 L) := by
    intro q q' _ _ X X' _ _ _ _ _
    show dist (E.S.aux_sym_27 (E.ℛ.aux_sym_3555 0 q X)) (E.S.aux_sym_27 (E.ℛ.aux_sym_3555 0 q' X')) ≤ _
    rw [E.ℛ.zero, E.ℛ.zero, dist_self]
    positivity
  have h_step_44942 : ∀ i, E.AuxNs2658 F.m (2 * F.r) (E.Z ^ k')⁻¹ (co i) := by
    intro i
    cases i with
    | none => exact h_step_55117
    | some _ => exact h_step_52497
  have hSo : ∀ i, E.AuxNs421 F.m (2 * F.r) (F.aux_sym_4692 i) := by
    intro i
    cases i with
    | none => exact h_step_51285 F.q (by simp)
    | some _ => exact h_step_51285 F.q₁ (by simp)
  have h_step_7433 : ∀ i, F.aux_sym_4692 i * E.Υ ≤ E.top := by
    intro i
    cases i with
    | none => exact h_step_38262
    | some _ => exact h_step_26243
  have hUo : ∀ i, AuxNs2909 (F.aux_sym_1535 i) := (aux_iff_lem_1763.mp h_step_51372).1
  have aux_sym_939 : ∀ {a : aux_sym_4209 L} {q : ℕ}, E.AuxNs2627 F.m a q → aux_sym_10207.AuxNs5212 E.w E.sc E.aux_sym_2847 E.B F.m a :=
    fun h => ⟨h.1, h.2.1, E.g, E.aux_sym_7415, E.fld_2971, h.2.2.2.1⟩
  have h_step_16038 : ∀ i, AuxNs3846 (E.ℛ.aux_sym_3555 (aux_sym_5987 i) (F.aux_sym_4692 i) (F.aux_sym_1535 i)) :=
    fun i => E.ℛ.aux_sym_3123 _ (aux_sym_939 (h_step_9688 i)) (h_step_9688 i).2.2.2.2 (hUo i)
  have h_step_42629 : ∀ i, aux_sym_34 (F.aux_sym_1535 i) (E.ℛ.aux_sym_3555 (aux_sym_5987 i) (F.aux_sym_4692 i) (F.aux_sym_1535 i)) :=
    fun i => E.ℛ.fix _ (aux_sym_939 (h_step_9688 i)) (h_step_9688 i).2.2.2.2 (hUo i)
  have h_step_16341 : ∀ i, AuxNs3846 (E.ℛ.aux_sym_3555 (co i) (F.aux_sym_4692 i) (F.aux_sym_1535 i)) :=
    fun i => E.ℛ.aux_sym_3123 _ (aux_sym_939 (hFc i)) (hFc i).2.2.2.2 (hUo i)
  have h_step_18364 : ∀ i, aux_sym_34 (F.aux_sym_1535 i) (E.ℛ.aux_sym_3555 (co i) (F.aux_sym_4692 i) (F.aux_sym_1535 i)) :=
    fun i => E.ℛ.fix _ (aux_sym_939 (hFc i)) (hFc i).2.2.2.2 (hUo i)
  have hp : E.finsetDef_88 aux_sym_5987 F.aux_sym_4692 F.aux_sym_1535 = F.p := aux_sym_10207.AuxNs205.finset_eq_of_option_lem h_step_51372 _ h_step_16038 h_step_42629
  have aux_sym_3988 : E.finsetDef_88 co F.aux_sym_4692 F.aux_sym_1535 = F.aux_sym_7479 := by
    refine (aux_sym_10207.AuxNs205.finset_eq_of_option_lem h_step_51372 _ h_step_16341 h_step_18364).trans ?_
    show E.ℛ.aux_sym_3555 0 F.q F.X ⊞₂ F.aux_sym_7479 = F.aux_sym_7479
    rw [E.ℛ.zero, aux_sym_10020.aux_sym_3680]
  have hfy := h_step_34073 F.y (by simp) F.q₁ (by simp)
  have h_step_6856 : ∀ j, AuxNs2909 (F.aux_sym_2741 j) := (aux_iff_lem_1763.mp hXs).1
  have h_step_18367 : ∀ j, AuxNs3846 (E.ℛ.aux_sym_3555 F.y F.q₁ (F.aux_sym_2741 j)) := fun j => E.ℛ.aux_sym_3123 _ (aux_sym_939 hfy) hfy.2.2.2.2 (h_step_6856 j)
  have aux_sym_8175 : ∀ j, aux_sym_34 (F.aux_sym_2741 j) (E.ℛ.aux_sym_3555 F.y F.q₁ (F.aux_sym_2741 j)) :=
    fun j => E.ℛ.fix _ (aux_sym_939 hfy) hfy.2.2.2.2 (h_step_6856 j)
  have h_step_46393 : aux_sym_2804 F.aux_sym_7479 ^ 2 = ∑ j, aux_sym_2804 (E.ℛ.aux_sym_3555 F.y F.q₁ (F.aux_sym_2741 j)) ^ 2 := by
    rw [← aux_sym_10020.aux_sym_2604]
    rw [show F.aux_sym_7479 = aux_sym_4518 Finset.univ fun j => E.ℛ.aux_sym_3555 F.y F.q₁ (F.aux_sym_2741 j) from rfl]
    rw [aux_sym_10207.AuxNs205.sum_eq_lem_800 hXs _ _ h_step_18367 h_step_18367 aux_sym_8175 aux_sym_8175]
    simp only [aux_sym_10020.aux_sym_2604]
  constructor
  ·
    have hmm := h₁ E (hE.mono (by omega)) F.m (2 * F.r) aux_sym_5987 co F.aux_sym_4692 F.aux_sym_1535 ?_ ?_ h_step_9688 hFc h_step_44942 hSo h_step_7433 h_step_51372
    · rw [hp, aux_sym_3988, Fintype.sum_option] at hmm
      have hsum : ∑ j : Fin F.M, sumDef_210 F.m (co (some j)) = F.M * aux_sym_10827 F.m F.y F.y := by
        show ∑ _j : Fin F.M, sumDef_210 F.m F.y = _
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, aux_eq_lem_14542]
      have h0 : sumDef_210 F.m (co none) = 0 := aux_eq_zero_lem_94 F.m
      rw [hsum, h0, zero_add] at hmm
      have h_step_32201 : ∀ j, aux_sym_10827 F.m F.y F.y - E.sc.e * E.sc.T ^ 2 ≤ aux_sym_2804 (E.ℛ.aux_sym_3555 F.y F.q₁ (F.aux_sym_2741 j)) ^ 2 := by
        intro j
        have h := aux_sym_10207.AuxNs205.aux_le_lem_1925 E.ℛ (by omega) (by omega) (aux_sym_939 hfy) (aux_sym_939 hfy)
          hfy.2.2.2.2 (h_step_6856 j)
        rw [aux_sym_10020.aux_sym_2604] at h
        linarith [(abs_le.mp h).1]
      have hs := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => h_step_32201 j
      rw [Finset.sum_sub_distrib] at hs
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
      rw [h_step_46393]
      nlinarith [h_step_13051, h_step_10441]
    · rw [Fintype.card_option, Fintype.card_fin, pow_succ]
      push_cast
      have h1 : (1 : ℝ) ≤ E.Z ^ κ := one_le_pow₀ (by linarith)
      nlinarith
    · have hr : (F.r : ℝ) ≤ F.m := by exact_mod_cast F.r_le
      have hm := F.fld_90
      have hZ2 : 2 ≤ E.Z * E.Z := by nlinarith
      push_cast
      nlinarith
  ·
    have hip : aux_sym_6129 F.p F.aux_sym_7479 = ∑ j, aux_sym_6129 (E.ℛ.aux_sym_3555 F.s F.q₁ (F.aux_sym_2741 j)) (E.ℛ.aux_sym_3555 F.y F.q₁ (F.aux_sym_2741 j)) := by
      rw [← hp, ← aux_sym_3988]
      unfold AuxNs3964.finsetDef_88
      rw [aux_sym_10207.AuxNs205.sum_eq_lem_800 h_step_51372 _ _ h_step_16038 h_step_16341 h_step_42629 h_step_18364, Fintype.sum_option]
      have h0 : aux_sym_6129 (E.ℛ.aux_sym_3555 (aux_sym_5987 none) (F.aux_sym_4692 none) (F.aux_sym_1535 none)) (E.ℛ.aux_sym_3555 (co none) (F.aux_sym_4692 none) (F.aux_sym_1535 none)) = 0 := by
        show aux_sym_6129 (E.ℛ.aux_sym_3555 F.aux_sym_5344 F.q F.X) (E.ℛ.aux_sym_3555 0 F.q F.X) = 0
        rw [E.ℛ.zero]
        exact aux_eq_zero_lem_1006 _
      rw [h0, zero_add]
      rfl
    have h_step_32201 : ∀ j, aux_sym_2804 (E.ℛ.aux_sym_3555 F.y F.q₁ (F.aux_sym_2741 j)) ^ 2 - (E.Z ^ (k + κ + 1))⁻¹ ≤
        aux_sym_6129 (E.ℛ.aux_sym_3555 F.s F.q₁ (F.aux_sym_2741 j)) (E.ℛ.aux_sym_3555 F.y F.q₁ (F.aux_sym_2741 j)) := by
      intro j
      rw [aux_sym_10020.aux_sym_876]
      exact h₄ E (hE.mono (by omega)) F j
    have hs := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => h_step_32201 j
    rw [Finset.sum_sub_distrib] at hs
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
    have hMk := aux_le_lem_5084 E hM k
    rw [hip, h_step_46393]
    nlinarith [hMk, h_step_10441, inv_pos.mpr (pow_pos h_step_1054 (k + 1))]

end aux_sym_10207.AuxNs3964

end
