module

public import Proofs.Measure.MeasureGaloisNumberFieldExists15
public import Proofs.Measure.MeasureNumberFieldDist
public import Proofs.Measure.MeasureGaloisNumberFieldEq17
public import Proofs.Measure.MeasureGaloisNumberField101
public import Proofs.Measure.MeasureGaloisNumberFieldEqZero5
public import Proofs.Measure.MeasureGaloisNumberFieldLe17
public import Proofs.Galois.GaloisNumberFieldDistLe21

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace MeasureGaloisNs149

theorem aux_le_lem_3189 {Z x : ℝ} (aux_sym_5944 : 1 ≤ Z) {κ : ℕ} (hx : x ≤ Z ^ κ) (j : ℕ) :
    x * (Z ^ (j + κ))⁻¹ ≤ (Z ^ j)⁻¹ := by
  have h_step_1054 : 0 < Z := lt_of_lt_of_le one_pos aux_sym_5944
  calc x * (Z ^ (j + κ))⁻¹ ≤ Z ^ κ * (Z ^ (j + κ))⁻¹ :=
        mul_le_mul_of_nonneg_right hx (inv_nonneg.2 (pow_pos h_step_1054 _).le)
    _ = (Z ^ j)⁻¹ := by rw [pow_add]; field_simp

theorem aux_le_lem_6511 {Z : ℝ} (aux_sym_5944 : 2 ≤ Z) (j : ℕ) : 2 * (Z ^ (j + 1))⁻¹ ≤ (Z ^ j)⁻¹ := by
  have h_step_1054 : 0 < Z := by linarith
  have hq : 0 < Z ^ j := pow_pos h_step_1054 j
  rw [pow_succ, mul_inv, ← mul_assoc, mul_comm 2, mul_assoc]
  have : 2 * Z⁻¹ ≤ 1 := by rw [← div_eq_mul_inv, div_le_one h_step_1054]; exact aux_sym_5944
  calc (Z ^ j)⁻¹ * (2 * Z⁻¹) ≤ (Z ^ j)⁻¹ * 1 := mul_le_mul_of_nonneg_left this (inv_nonneg.2 hq.le)
    _ = (Z ^ j)⁻¹ := mul_one _

def aux_sym_294 {M : ℕ} (A : Finset (Fin M)) : Fin M → ℝ≥0 := fun j => if j ∈ A then 1 else 0

theorem aux_le_lem_7151 {M : ℕ} (A : Finset (Fin M)) : aux_sym_294 A ≤ 1 := by
  intro j
  unfold aux_sym_294
  split_ifs
  · exact le_rfl
  · exact zero_le_one

theorem nnreal_le_lem_16 {M : ℕ} (i : Fin M) : (Pi.single i 1 : Fin M → ℝ≥0) ≤ 1 := by
  intro j
  by_cases h : j = i
  · subst h; simp
  · simp [h]

theorem inv_le_one' {M : ℕ} : (fun _ : Fin M => (M : ℝ≥0)⁻¹) ≤ 1 := by
  intro j
  exact inv_le_one_of_one_le₀ (by exact_mod_cast j.pos)

theorem finset_eq_lem_160 {E : AuxNs3964 L} (F : E.AuxNs6642) (A : Finset (Fin F.M)) :
    AuxNs17.aux_decl_365 Finset.univ F.aux_sym_3549 A = F.aux_sym_4159 (aux_sym_294 A) := by
  unfold AuxNs17.aux_decl_365 AuxNs6642.aux_sym_4159 aux_sym_294
  congr 1
  funext j
  split_ifs <;> simp

theorem nnreal_sum_eq_lem_7 {M : ℕ} (x : ℝ) : (∑ _j : Fin M, (((M : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) ^ 2) * x = x / M := by
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, NNReal.coe_inv,
    NNReal.coe_natCast]
  rcases Nat.eq_zero_or_pos M with h0 | h0
  · simp [h0]
  · have : (M : ℝ) ≠ 0 := by exact_mod_cast h0.ne'
    field_simp

theorem nnreal_sum_eq_lem_6 {M : ℕ} (j : Fin M) :
    (∑ i : Fin M, ((Pi.single j 1 : Fin M → ℝ≥0) i : ℝ) * (((M : ℝ≥0)⁻¹ : ℝ≥0) : ℝ)) = (M : ℝ)⁻¹ := by
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    simp [hij]
  · intro h
    exact absurd (Finset.mem_univ j) h

end MeasureGaloisNs149

theorem dist_sum_eq_zero_lem (hH : AuxNs305.expNnrealDef_4 L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c → ∀ F : E.AuxNs6642, (F.M : ℝ) ≤ E.Z ^ κ →
      ∀ n : E.S.X, E.S.aux_sym_10069 n = 0 → dist n AuxNs423.o ≤ E.A * E.Z ^ κ →
        ∑ j, E.S.b (F.aux_sym_3549 j) n ≤ E.S.b F.C n + E.g.β * (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨k', c₁, h₁⟩ := dist_eq_zero_lem_9 (L := L) (κ + 1) (k + κ)
  obtain ⟨c₂, h₂⟩ := nnreal_eq_zero_lem_19 hH κ (k' + 1)
  obtain ⟨c₃, h₃⟩ := nnreal_eq_zero_lem_7 (L := L) κ
  refine ⟨max c₁ (max c₂ c₃), fun E hE F hM n aux_sym_1930 hnd => ?_⟩
  have aux_sym_4735 : E.AuxNs149 c₁ := hE.mono (le_max_left _ _)
  have aux_sym_2947 : E.AuxNs149 c₂ := hE.mono ((le_max_left _ _).trans (le_max_right _ _))
  have aux_sym_3652 : E.AuxNs149 c₃ := hE.mono ((le_max_right _ _).trans (le_max_right _ _))
  have aux_sym_5944 : (2 : ℝ) ≤ E.Z := le_trans (by norm_num) E.aux_sym_5516
  have aux_sym_1266 : (1 : ℝ) ≤ E.Z := by linarith
  have aux_sym_7333 : (0 : ℝ) ≤ F.M := Nat.cast_nonneg _
  have hβ : 0 ≤ E.g.β := E.g.fld_2271.le
  set δ : ℝ := E.g.β * (E.Z ^ (k + κ))⁻¹ with hδ
  have h_step_320 : dist n AuxNs423.o ≤ E.A * E.Z ^ (κ + 1) :=
    hnd.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ aux_sym_1266 (Nat.le_succ κ)) (E.A).2)
  have aux_sym_989 : E.S.b 0 n = 0 := by
    have e := E.S.aux_sym_195.aux_sym_1544 0 0 (0 : E.w.W.M.F) n
    rw [aux_sym_10020.eq_zero_of_nnreal_lem, aux_sym_6440.aux_eq_lem_6083, NNReal.coe_zero, zero_mul] at e
    exact e
  have key : ∑ j ∈ Finset.univ, E.S.b (F.aux_sym_3549 j) n ≤
      E.S.b (AuxNs17.aux_decl_365 Finset.univ F.aux_sym_3549 Finset.univ) n + ((Finset.univ : Finset (Fin F.M)).card : ℝ) * δ := by
    refine AuxNs17.of_finset_lem_376 Finset.univ (fun A => ∑ j ∈ A, E.S.b (F.aux_sym_3549 j) n ≤
      E.S.b (AuxNs17.aux_decl_365 Finset.univ F.aux_sym_3549 A) n + (A.card : ℝ) * δ) ?_ ?_
    · simp [AuxNs17.aux_lem_27471, aux_sym_989]
    · intro A k₀ _ _ h_step_54914 aux_sym_8526 hQ
      show ∑ j ∈ insert k₀ A, E.S.b (F.aux_sym_3549 j) n ≤
        E.S.b (AuxNs17.aux_decl_365 Finset.univ F.aux_sym_3549 (insert k₀ A)) n + ((insert k₀ A).card : ℝ) * δ
      rw [aux_sym_8526 _ F.aux_sym_3549, Finset.sum_insert h_step_54914, Finset.card_insert_of_notMem h_step_54914, MeasureGaloisNs149.finset_eq_lem_160]
      rw [MeasureGaloisNs149.finset_eq_lem_160] at hQ
      obtain ⟨-, h_step_50446, h_step_16070⟩ := h₃ E aux_sym_3652 F hM (Pi.single k₀ 1) (MeasureGaloisNs149.nnreal_le_lem_16 k₀)
      rw [F.aux_eq_lem_11723] at h_step_50446 h_step_16070
      obtain ⟨-, h_step_9658, h_step_45960⟩ := h₃ E aux_sym_3652 F hM (MeasureGaloisNs149.aux_sym_294 A) (MeasureGaloisNs149.aux_le_lem_7151 A)
      have ho := h₂ E aux_sym_2947 F hM (MeasureGaloisNs149.aux_sym_294 A) k₀ (MeasureGaloisNs149.aux_le_lem_7151 A) (by simp [MeasureGaloisNs149.aux_sym_294, h_step_54914])
      have h_step_23599 : aux_sym_6129 (E.S.aux_sym_27 (F.aux_sym_3549 k₀)) (E.S.aux_sym_27 (F.aux_sym_4159 (MeasureGaloisNs149.aux_sym_294 A))) - aux_sym_6129 (F.aux_sym_3549 k₀) (F.aux_sym_4159 (MeasureGaloisNs149.aux_sym_294 A)) ≤
          (E.Z ^ k')⁻¹ := by
        have := MeasureGaloisNs149.aux_le_lem_6511 aux_sym_5944 k'
        linarith [ho.1, ho.2]
      have hs := h₁ E aux_sym_4735 (F.aux_sym_3549 k₀) (F.aux_sym_4159 (MeasureGaloisNs149.aux_sym_294 A)) n h_step_50446 h_step_9658 h_step_16070 h_step_45960 h_step_23599 aux_sym_1930 h_step_320
      push_cast
      linarith
  rw [AuxNs17.eq_of_finset_lem_56, Finset.card_univ, Fintype.card_fin] at key
  have hC : aux_sym_4518 Finset.univ F.aux_sym_3549 = F.C := rfl
  rw [hC] at key
  have hnum : (F.M : ℝ) * δ ≤ E.g.β * (E.Z ^ k)⁻¹ := by
    rw [hδ, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (MeasureGaloisNs149.aux_le_lem_3189 aux_sym_1266 hM k) hβ
  linarith

theorem dist_le_lem_10 (hH : AuxNs305.expNnrealDef_4 L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c → ∀ F : E.AuxNs6642, (F.M : ℝ) ≤ E.Z ^ κ →
      ∀ j : Fin F.M, dist (F.aux_sym_3549 j) F.aux_sym_1951 ^ 2 ≤ F.auxDef_2214 + (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨c₁, h₁⟩ := nnreal_sum_le_lem_5 hH κ (k + 2)
  obtain ⟨c₂, h₂⟩ := nnreal_sum_le_lem_6 hH κ (k + 2)
  obtain ⟨c₃, h₃⟩ := aux_eq_lem_11342 (L := L)
  refine ⟨max c₁ (max c₂ c₃), fun E hE F hM j => ?_⟩
  have aux_sym_4735 : E.AuxNs149 c₁ := hE.mono (le_max_left _ _)
  have aux_sym_2947 : E.AuxNs149 c₂ := hE.mono ((le_max_left _ _).trans (le_max_right _ _))
  have aux_sym_3652 : E.AuxNs149 c₃ := hE.mono ((le_max_right _ _).trans (le_max_right _ _))
  have aux_sym_5944 : (2 : ℝ) ≤ E.Z := le_trans (by norm_num) E.aux_sym_5516
  have hn := h₁ E aux_sym_4735 F hM _ MeasureGaloisNs149.inv_le_one'
  rw [F.nnreal_eq_lem_30, MeasureGaloisNs149.nnreal_sum_eq_lem_7] at hn
  have hi := h₂ E aux_sym_2947 F hM (Pi.single j 1) _ (MeasureGaloisNs149.nnreal_le_lem_16 j) MeasureGaloisNs149.inv_le_one'
  rw [F.aux_eq_lem_11723, F.nnreal_eq_lem_30, MeasureGaloisNs149.nnreal_sum_eq_lem_6] at hi
  have hd := dist_lem (F.aux_sym_3549 j) F.aux_sym_1951
  rw [h₃ E aux_sym_3652 F j] at hd
  have he : 3 * (E.Z ^ (k + 2))⁻¹ ≤ (E.Z ^ k)⁻¹ := by
    have a := MeasureGaloisNs149.aux_le_lem_6511 aux_sym_5944 (k + 1)
    have b := MeasureGaloisNs149.aux_le_lem_6511 aux_sym_5944 k
    have c0 : 0 ≤ (E.Z ^ (k + 2))⁻¹ := inv_nonneg.2 (pow_nonneg (by linarith) _)
    linarith
  have hρ : F.auxDef_2214 = F.aux_decl_458 ^ 2 * (1 - (F.M : ℝ)⁻¹) := rfl
  rw [hρ]
  have aux_sym_2075 : F.aux_decl_458 ^ 2 / F.M = (F.M : ℝ)⁻¹ * F.aux_decl_458 ^ 2 := by rw [div_eq_inv_mul]
  rw [aux_sym_2075] at hn
  nlinarith

theorem aux_le_lem_4152 (hH : AuxNs305.expNnrealDef_4 L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c → ∀ F : E.AuxNs6642, (F.M : ℝ) ≤ E.Z ^ κ →
      aux_sym_2804 F.aux_sym_1951 ^ 2 ≤ F.aux_decl_458 ^ 2 / F.M + (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨c₁, h₁⟩ := nnreal_sum_le_lem_5 hH κ k
  refine ⟨c₁, fun E hE F hM => ?_⟩
  have hn := h₁ E hE F hM _ MeasureGaloisNs149.inv_le_one'
  rwa [F.nnreal_eq_lem_30, MeasureGaloisNs149.nnreal_sum_eq_lem_7] at hn

end aux_sym_10207.AuxNs3964

end
