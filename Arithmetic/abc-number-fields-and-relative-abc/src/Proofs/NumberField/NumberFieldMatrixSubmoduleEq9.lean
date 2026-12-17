import Proofs.NumberField.NumberFieldMatrixLog9
import Proofs.NumberField.NumberFieldMatrixLog10
import Proofs.NumberField.NumberFieldMatrixLog8

section

open scoped BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs263.AuxNs3802
open aux_sym_4249 NumberField aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.AuxNs4887 Matrix

namespace AuxNs3938

variable {ι κ : Type} [Fintype ι] [Fintype κ]

theorem matrix_eq_lem_272 (t : Matrix κ ι ℤ) (c : ℤ) [DecidableEq ι] :
    aux_sym_2340 κ ι * fromRows t (c • (1 : Matrix ι ι ℤ)) = t := by
  ext k i
  simp [mul_apply, aux_sym_2340]

theorem matrix_lem_68 (t : Matrix κ ι ℤ) (c : ℤ) [DecidableEq ι] :
    fromCols (0 : Matrix ι κ ℤ) (1 : Matrix ι ι ℤ) * fromRows t (c • (1 : Matrix ι ι ℤ)) =
        c • 1 := by
  rw [fromCols_mul_fromRows, Matrix.zero_mul, Matrix.one_mul, zero_add]

omit [Fintype ι] [Fintype κ] in
theorem matrix_le_lem_41 [DecidableEq ι] {t : Matrix κ ι ℤ} {q : ℕ}
    (ht : ∀ k i, (t k i).natAbs ≤ q) :
    ∀ k i, (fromRows t ((q : ℤ) • (1 : Matrix ι ι ℤ)) k i).natAbs ≤ q := by
  rintro (k | k) i
  · exact ht k i
  · change ((q : ℤ) * (1 : Matrix ι ι ℤ) k i).natAbs ≤ q
    rw [one_apply]
    split_ifs <;> simp

theorem matrix_le_lem_25 (A : AuxStruct6) [DecidableEq ι] (t : Matrix κ ι ℤ) (c : ℤ) (S : A.M.Sub ι) :
    S ⊓ AuxStruct26.Sub.aux_sym_254 (aux_sym_9362 A.F t) (⊥ : A.M.Sub κ) ≤
      AuxStruct26.Sub.aux_sym_254 (aux_sym_9362 A.F (fromRows t (c • (1 : Matrix ι ι ℤ))) - aux_sym_9362 A.F (c • aux_sym_8832 κ ι))
        (⊥ : A.M.Sub (κ ⊕ ι)) := by
  intro x hx
  have h0 : aux_sym_47 A.M.W (aux_sym_9362 A.F t) x = 0 := (Submodule.mem_bot A.F).1 (AuxStruct26.Sub.iff_of_matrix_lem.1 hx.2)
  refine AuxStruct26.Sub.iff_of_matrix_lem.2 ((Submodule.mem_bot A.F).2 ?_)
  rw [eq_of_matrix_lem_242, sub_eq_zero]
  funext j
  rcases j with k | i
  · have := congrFun h0 k
    simp only [aux_sym_9294, Pi.zero_apply, aux_sym_9362, Matrix.map_apply] at this
    simpa [aux_sym_9294, aux_sym_9362, aux_sym_8832] using this
  · simp only [aux_sym_9294, aux_sym_9362, Matrix.map_apply, fromRows_apply_inr, Matrix.smul_apply,
        smul_eq_mul, Int.cast_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [aux_sym_8832, one_apply]

end AuxNs3938

open AuxNs3938 in
theorem aux_lem_19972 (mul : aux_sym_116.AuxNs6510) (aux_sym_4418 : aux_sym_116.AuxNs4288) (proj : aux_sym_116.AuxNs6070)
    (smul : aux_sym_116.logDef_71) (congr : aux_sym_116.matrixDef_99) : AuxNs3938 := by
  intro A ι κ _ _ _ _ t S q hS hq ht
  change aux_sym_116.aux_sym_219 A S t ≤ _
  have hq' : (q : ℤ) ≠ 0 := Int.natCast_ne_zero.2 hq
  set g : Matrix (κ ⊕ ι) ι ℤ := fromRows t ((q : ℤ) • 1) with hg
  have aux_sym_5181 : A.B.toAuxStruct53.AuxNs457 (S ⊓ AuxStruct26.Sub.aux_sym_254 (aux_sym_9362 A.F t) (⊥ : A.M.Sub κ)) :=
    AuxStruct26.AuxNs457.inf hS (AuxStruct26.AuxNs457.comap _ (AuxStruct26.AuxNs457.bot κ))
  have hmul := mul A (aux_sym_2340 κ ι) g S hS
  rw [matrix_eq_lem_272, congr A g ((q : ℤ) • aux_sym_8832 κ ι) _ (matrix_le_lem_25 A t _ S),
      smul A _ _ aux_sym_5181 hq',
    Int.cast_natCast, Nat.abs_cast] at hmul
  have h_step_5657 := aux_sym_4418 A g (fromCols 0 1) (q : ℤ) q S hS hq' (matrix_lem_68 t _)
      (matrix_le_lem_41 ht)
  have h_step_26491 := proj A (S.map (aux_sym_9362 A.F g)) (AuxStruct26.AuxNs457.map _ hS)
  have hrows := AuxNs5324.card_le_of_matrix_lem_2 (g := g) fun _ =>
      ⟨Finset.univ, Finset.card_univ.le, fun i _ => Finset.mem_univ i⟩
  have h₁ := AuxNs5324.log_le_lem_270 (m := Fintype.card (κ ⊕ ι)) (x := 1 + Fintype.card ι) (by positivity)
    (by simp [Fintype.card_sum])
  have h₂ := AuxNs5324.log_le_lem_75 (Fintype.card (κ ⊕ ι))
  rw [aux_sym_3844.eq_of_matrix_lem_354 (aux_sym_9362 A.F t) S, add_mul] at h_step_5657
  rw [add_comm (Fintype.card ι), ← Fintype.card_sum]
  linarith

end aux_sym_5167.aux_sym_10058.AuxNs263.AuxNs3802

end

end

section

open scoped BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs263.AuxNs2064
open aux_sym_5167.aux_sym_10058

namespace AuxNs6256

theorem log_le_lem_568 (H R : ℕ) (hR : 1 ≤ R) : 0 ≤ Real.log (2 * (H : ℝ) * R) := by
  rcases Nat.eq_zero_or_pos H with h0 | hpos
  · simp [h0]
  · apply Real.log_nonneg
    have hH : (1 : ℝ) ≤ H := by exact_mod_cast hpos
    have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
    nlinarith

end AuxNs6256

theorem aux_lem_19678 (aux_sym_9676 : AuxNs3802.logFinsetSumDef_4) : AuxNs6256 := by
  intro A k E e he hR
  have h := aux_sym_9676 A E e ∅ hR he
  rw [Finset.sum_empty] at h
  have hL := AuxNs6256.log_le_lem_568 E.H E.aux_sym_5734 hR
  have hsq : 0 ≤ (E.aux_sym_5734 : ℝ) ^ 2 := sq_nonneg _
  nlinarith [mul_nonneg hsq hL]

end aux_sym_5167.aux_sym_10058.AuxNs263.AuxNs2064

end

end
