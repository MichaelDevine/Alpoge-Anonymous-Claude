import Proofs.Matrix.MatrixSubmoduleLinearMapEq31
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly157

set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
open aux_sym_4729.X
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6929.AuxNs188
open Matrix Finset aux_sym_8460 aux_sym_5898
open L (aux_eq_lem_10312 aux_eq_lem_5927 aux_sym_8511 aux_eq_zero_lem_1359 aux_sym_5248)
variable {n : ℕ} {L : MatrixSumStruct n} {K : Type} [Field K] {T : Submodule K (aux_sym_3583 n K)} (R : AuxNs2394 L T) {e : aux_sym_5046 n K} {s y : aux_sym_3583 n K} {i : ℤ}
  {k β : Fin R.m}
variable {R}
variable [CharZero K] (h : aux_sym_10496 R e)
include h
omit h
theorem aux_lem_16530 [aux_sym_4729.T.Sc] (aux_sym_8633 : aux_sym_4436) : aux_sym_6671.aux_sym_6929.T.AuxNs3028 := fun n => ⟨n * (2 * (n * n ^ 2).factorial * n), fun c hc L K _ _ T R e μ a d aux_sym_10448 sl t z o ta a0 aux_sym_10896 aux_sym_3384 => by
  have := (aux_sym_8633 n n L L K T R e e e d d ⟨aux_sym_10448, aux_sym_10448, aux_sym_10448.1, rfl, fun a => (aux_sym_10448.2.2.1 _ (by rw [mulVec_mulVec, aux_sym_10448.1])).symm⟩ sl).2.2
  have h : aux_sym_10496 R e := ⟨aux_sym_10448, sl, ⟨this.1, fun k => (this.2 k).1⟩, fun k => (this.2 k).2.2⟩
  have id : e * e = e ∧ eᵀ * aux_sym_9261 L K = aux_sym_9261 L K * e ∧ ∀ a, e *ᵥ a = a → ad L K a * e = e * ad L K a ∧ (ad L K a * e = 0 → a = 0) :=
    ⟨aux_sym_10448.1, aux_sym_10448.2.1, fun a w => ⟨aux_sym_10448.2.2.1 a w, aux_sym_2728 aux_sym_10448 w⟩⟩
  choose v _ q using (aux_sym_1289 R ta).1 aux_sym_3384
  obtain ⟨x, aux_sym_4382, u, ex, aux_sym_7971, ⟨k, w, h_step_15322⟩, aux_sym_3558⟩ := h.top t z o ta q
  have aux_sym_6568 : ∀ s ∈ T, ∀ (u : Fin R.m → ℤ), (∀ k, R.α k s = u k) → ∀ k, u (R.aux_sym_6568 k) = -u k := fun s t u q k =>
    Int.cast_injective (α := K) (by rw [Int.cast_neg, ← q, ← q, ((R.aux_sym_7358 s t).2 k).2])
  by_cases A : ∃ β, e *ᵥ R.z β = R.z β ∧ v β = 0 ∧ u β = 1
  · obtain ⟨β, b, aux_sym_3389, aux_sym_8407⟩ := A
    have m := aux_decl_409 R ta (aux_sym_3389 ▸ q β)
    refine ⟨a, x, _, _, False, ⟨⟨id, ⟨aux_sym_10896, b, b, h.aux_sym_65 (sub_mem aux_sym_4382 (h.aux_sym_3994.1 x aux_sym_4382)) fun k p => by rw [map_sub, h.aux_decl_338 p aux_sym_4382, sub_self], a0,
      (R.aux_sym_3763 β).1⟩, ⟨aux_sym_3384, (aux_sym_1289 R aux_sym_4382).2 fun k => ⟨_, (aux_sym_7971 k).1.trans (by norm_num), (aux_sym_7971 k).2⟩, aux_sym_6643 R ta aux_sym_4382, m, m⟩,
      fun y i j p p1 p2 aux_sym_3129 i0 => ?_, fun _ => aux_decl_409 R aux_sym_4382 (aux_sym_8407 ▸ (aux_sym_7971 β).2), False.elim⟩, ⟨ta, aux_sym_4382, ⟨β, rfl⟩, ⟨β, rfl⟩, .inl ex⟩,
      ta, aux_sym_10896, a0, aux_sym_3384⟩, fun i y m _ => ⟨fun z => z ▸ m, fun l => aux_mem_lem_1498 l m⟩⟩
    obtain ⟨k, w, f⟩ := h.ex ta p p1 aux_sym_3129 i0
    rw [f a ta i _ p1 (q k), f x aux_sym_4382 j _ p2 (aux_sym_7971 k).2]
    exact ⟨(aux_sym_7971 k).1, fun _ => aux_sym_3558 k w⟩
  have B : ∀ β, e *ᵥ R.z β = R.z β → v β = 0 → u β = 0 := fun β b aux_sym_3389 => by
    have : u β ≠ 1 := fun z => A ⟨β, b, aux_sym_3389, z⟩
    have : -u β ≠ 1 := fun z => A ⟨_, (h.aux_sym_6568 β b).1, by rw [aux_sym_6568 a ta v q, aux_sym_3389, neg_zero], (aux_sym_6568 x aux_sym_4382 u (fun k => (aux_sym_7971 k).2) β).trans z⟩
    have := abs_le.1 (aux_sym_7971 β).1
    omega
  obtain ⟨β, b, aux_sym_3389⟩ := h.aux_sym_3459 w aux_sym_4382 aux_sym_7971
  obtain ⟨g, tg, eg, aux_sym_7740, h_step_26317⟩ := h.mul aux_sym_4382 aux_sym_7971
  have N : (0 : ℤ) < (n * n ^ 2).factorial := Int.natCast_pos.2 (Nat.factorial_pos _)
  have aux_sym_6713 : g ≠ 0 := fun z => mul_ne_zero N.ne' h_step_15322 (Int.cast_eq_zero.1 ((h_step_26317 k w).symm.trans (by rw [z, map_zero])))
  have b' := h.aux_sym_6568 β b
  have aux_sym_8407 : u (R.aux_sym_6568 β) = 0 := by rw [aux_sym_6568 x aux_sym_4382 u fun k => (aux_sym_7971 k).2, aux_sym_3389, neg_zero]
  have aux_sym_4538 : e *ᵥ R.c β = R.c β := aux_sym_1028 aux_sym_10448 b b'.1
  have z0 : ∀ k, e *ᵥ R.z k = R.z k → u k = 0 → R.z k ∈ wt L g 0 := fun k w z => aux_decl_409 R tg (by rw [h_step_26317 k w, z, mul_zero])
  replace aux_sym_7740 := aux_sym_4990.aux_lem_25887 aux_sym_7740 hc
  refine ⟨g, R.c β, _, _, True, ⟨⟨id, ⟨eg, b, b'.1, by rw [aux_sym_4538, sub_self, aux_eq_zero_lem_1359, zero_mul], aux_sym_6713, (R.aux_sym_3763 β).1⟩,
    ⟨aux_sym_7740, b'.2.1, aux_sym_6643 R tg (aux_sym_10075 R β), z0 β b aux_sym_3389, z0 _ b'.1 aux_sym_8407⟩, fun y i j p p1 p2 aux_sym_3129 i0 => ⟨?_, fun o => (o trivial).elim⟩,
    fun o => (o trivial).elim, fun _ => ⟨aux_sym_4538, aux_decl_409 R (aux_sym_10075 R β) ((R.co β).2.1 ▸ aux_sym_10311 R β β), aux_decl_409 R (aux_sym_10075 R β) (by
      rw [aux_sym_10311, (aux_sym_10665 β β).2, (R.co β).2.1]), rfl, (n * n ^ 2).factorial, fun y i p p1 aux_sym_3129 => or_iff_not_imp_left.2 fun i0 => ?_⟩⟩,
    ⟨tg, aux_sym_10075 R β, ⟨β, rfl⟩, ⟨_, rfl⟩, .inr aux_sym_4538⟩, tg, eg, aux_sym_6713, aux_sym_7740⟩, fun i y m p => ?_⟩
  · obtain ⟨k, w, f⟩ := h.ex tg p p1 aux_sym_3129 i0
    rw [f g tg i _ p1 (h_step_26317 k w)] at i0
    rw [f _ (aux_sym_10075 R β) j _ p2 (aux_sym_10311 R β k)]
    exact b'.2.2 k (fun r => i0 (by rw [r, aux_sym_3389, mul_zero])) fun r => i0 (by rw [r, aux_sym_8407, mul_zero])
  · obtain ⟨k, w, f⟩ := h.ex tg p p1 aux_sym_3129 i0
    rw [f g tg i _ p1 (h_step_26317 k w)] at i0 ⊢
    rw [abs_mul, abs_of_pos N, (aux_sym_7971 k).1.antisymm (Int.one_le_abs (right_ne_zero_of_mul i0)), mul_one]
  · have f : ∀ k, R.π k *ᵥ y ≠ 0 → v k = i := fun k o => by_contra fun z =>
      o (aux_eq_zero_lem_968 R k ta m fun r => z (Int.cast_injective ((q k).symm.trans r)))
    exact ⟨fun z => aux_sym_208 R _ (aux_sym_6643 R tg (R.dec y).1) fun k o => z0 k (h.aux_sym_638 p o) (B k (h.aux_sym_638 p o) ((f k o).trans z)),
      fun l => aux_sym_208 R _ (aux_mem_lem_1498 le_rfl (aux_sym_6643 R tg (R.dec y).1)) fun k o => aux_mem_lem_1498 (mul_nonpos_of_nonneg_of_nonpos N.le
        (((f k o).trans_le l).eq_or_lt.elim (fun z => (B k (h.aux_sym_638 p o) z).le)
          (nonpos_of_mul_nonneg_right (aux_sym_3558 k (h.aux_sym_638 p o))))) (aux_decl_409 R tg (h_step_26317 k (h.aux_sym_638 p o)))⟩⟩
end aux_sym_6671.aux_sym_6929.AuxNs188
