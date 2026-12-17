import Proofs.Padic.PadicMatrixDetEqZero
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly157

set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
open aux_sym_4729.X
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6929.AuxNs1546
open Matrix Finset aux_sym_6671.L aux_sym_4990 AuxNs5756
section
variable {n : ℕ} {L : MatrixSumStruct n} {K : Type} [Field K] [CharZero K] {v : Val K} {x y y' z h : aux_sym_3583 n K} {g g' : GL (Fin n) K} {c : ℕ}
  {i k : ℤ} {r r' b : ℝ}
omit [CharZero K]
end
variable {n : ℕ} {L : MatrixSumStruct n} {l : ℕ} [Fact l.Prime] {c a β : ℕ} {B : Prop} {δ w t g : aux_sym_9710 n l} (d : aux_sym_5268 L l c a β B δ w t)
  {y : aux_sym_3583 n ℚ_[l]}
theorem prime_sum_eq_lem [aux_sym_4729.T.Sc] (aux_sym_5325 : aux_sym_6671.aux_sym_6929.T.auxDef_9884) (c : ℕ) : aux_sym_4729.T.aux_sym_2678 (aux_sym_4729.T.aux_sym_10453 c) (aux_sym_4729.T.aux_sym_326 1) aux_sym_4729.T.aux_sym_10453 fun C : ℕ => ∀ {n : ℕ} {L : MatrixSumStruct n} {l : ℕ} [Fact l.Prime] {a β : ℕ} {B : Prop} {δ w t : aux_sym_9710 n l}
    (d : aux_sym_5268 L l c a β B δ w t), ∃ π : ℤ → aux_sym_5046 n ℚ_[l], ∑ k ∈ Icc (-2) 2, π k = 1 ∧ ∀ k, aux_sym_8736 (aux_sym_10744 l) (l ^ (C * β)) (π k) ∧ ∀ y,
      π k *ᵥ y ∈ wt L d.x k ∧ (d.e *ᵥ y = y → d.e *ᵥ π k *ᵥ y = π k *ᵥ y) ∧ ∀ i, y ∈ wt L d.h i → π k *ᵥ y ∈ wt L d.h i := by
  obtain ⟨C, aux_sym_5325⟩ := aux_sym_5325 c
  refine ⟨C, fun {n L l _ a β B δ w t} d => ?_⟩
  have z := d.ty.1.aux_sym_1289.2.1
  choose π p1 p2 aux_sym_838 using fun k => aux_sym_5325 _ L _ _ _ d.ok.1 d.x (aux_lem_25887 z (by have := d.ok.1.1; omega)) (d.aux_sym_2926.1 _ (by simp)) {k}
  refine ⟨π, aux_decl_456 z fun i m y q => ?_, fun k => ⟨pow_mul' (l : ℝ) C β ▸ p2 k, fun y => ⟨aux_lem_27012 z (π k *ᵥ · ∈ _)
    (by simp) (fun x y p q => mulVec_add (π k) x y ▸ add_mem p q) (fun j _ y q => ?_) y, fun m => by
      rw [mulVec_mulVec, (Algebra.commute_of_mem_adjoin_singleton_of_commute (p1 k) (aux_sym_4502 d)).eq, ← mulVec_mulVec, m],
    fun i => mem_of_matrix_lem_18 (Algebra.commute_of_mem_adjoin_singleton_of_commute (p1 k) (sub_eq_zero.1 (by
      rw [← aux_eq_lem_5927, aux_iff_lem_1775.1 d.ty.1.aux_sym_1289.2.2.1, Int.cast_zero, zero_smul, aux_eq_zero_lem_1359]))).eq.symm⟩⟩⟩
  · rw [sum_mulVec, sum_eq_single i (fun k _ o => (aux_sym_838 k i y q).2 o.symm) fun o => (o (mem_Icc.2 (by simpa using m))).elim,
      (aux_sym_838 i i y q).1 rfl, one_mulVec]
  · by_cases o : j = k
    · rwa [(aux_sym_838 k j y q).1 o, ← o]
    · rw [(aux_sym_838 k j y q).2 o]; exact zero_mem _
theorem prime_mem_lem_4 [aux_sym_4729.T.Sc] (aux_sym_2719 : aux_sym_6671.aux_sym_6929.T.auxDef_9297) (c : ℕ) : aux_sym_4729.T.aux_sym_2678 (aux_sym_4729.T.aux_sym_10453 c) (aux_sym_4729.T.aux_sym_326 1) aux_sym_4729.T.aux_sym_10453 fun C : ℕ => ∀ {n : ℕ} {L : MatrixSumStruct n} {l : ℕ} [Fact l.Prime] {β : ℕ}, AuxNs149 L (aux_sym_10744 l) c (l ^ β) →
    (∀ y g, ∀ k ∈ G L ℚ_[l], aux_sym_2678 L y g → aux_sym_2678 L (k⁻¹.1 *ᵥ y) (k⁻¹ * g * k)) ∧
    ∀ y g (j : ℕ), aux_sym_2678 L y g → AuxNs34 (aux_sym_10744 l) (l ^ (C * β + j))⁻¹ y → g ∈ aux_sym_10459 L (aux_sym_10744 l) (l ^ j)⁻¹ := by
  obtain ⟨C, aux_sym_2719⟩ := aux_sym_2719 c
  refine ⟨C, fun {n L l _ β} o => ⟨fun y g k m e => (aux_sym_2719 _ L _ _ _ o).2.1 y g k⁻¹ e (aux_iff_lem_718.1 (inv_mem m)).1, fun y g j e p => ?_⟩⟩
  have k : ∀ y g, aux_sym_2678 L y g → AuxNs34 (aux_sym_10744 l) (l ^ (C * β + j))⁻¹ y → aux_sym_2678 L (-y) g⁻¹ ∧ aux_sym_8736 (aux_sym_10744 l) (l ^ j)⁻¹ (g.1 - 1) ∧ aux_sym_8736 (aux_sym_10744 l) 1 g.1 :=
    fun y g e p => by
      obtain ⟨g, e', a, b⟩ := (aux_sym_2719 _ L _ _ _ o).2.2 y e.1
      obtain rfl := aux_eq_lem_10596 e e'
      have := b _ (by positivity) ((inv_le_one_of_one_le₀ (aux_sym_17 _)).trans (aux_sym_17 β)) p
      rw [pow_add, mul_inv, ← pow_mul', mul_inv_cancel_left₀ (one_pos.trans_le (aux_sym_17 _)).ne'] at this
      exact ⟨a, this, by simpa using (of_matrix_lem_337 this (inv_le_one_of_one_le₀ (aux_sym_17 j))).add aux_lem_25994⟩
  exact (aux_iff_lem_1094 (by positivity)).2 ⟨aux_mem_lem_443 e, ⟨(k y g e p).2.2, (k _ _ (k y g e p).1 (aux_lem_26867 p)).2.2⟩, (k y g e p).2.1⟩
end aux_sym_6671.aux_sym_6929.AuxNs1546
