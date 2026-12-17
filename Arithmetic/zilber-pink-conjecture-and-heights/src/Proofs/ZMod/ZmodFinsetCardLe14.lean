module

public import Proofs.Measure.MeasureIUnionSumLe
public import Proofs.Measure.MeasureZmodNnrealEq12
public import Proofs.NumberField.NumberFieldFinrankLinearMapEq3

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped BigOperators
namespace aux_sym_9833.Field.AuxNs4668
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_9833.Field ZmodFinsetNs

variable {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D]

theorem card_le_of_zmod_lem_3 (b : Module.Basis D ℤ O) {q N M : ℕ} [NeZero q] [NeZero N] [NeZero M] (π : O)
    {X X' : aux_sym_1797 → aux_sym_8728 D q} {Y : aux_sym_1797 → aux_sym_8728 D N} {W : aux_sym_1797 → aux_sym_8728 D M} (hY : AuxNs2909 Y)
    (hX' : ∀ ω, X' ω = X ω + zmodDef_268 b q (π * aux_sym_1850 b (Y ω)) -
      zmodDef_268 b q (π * aux_sym_1850 b (fun j => Y ω j + (((W ω j).val : ℕ) : ZMod N))))
    {τ : ℝ} (hM : (M : ℝ) ≤ τ * N) :
    aux_sym_297 (fun ω => X' ω ≠ auxDef_3892 b (X ω) (-(π * aux_sym_1850 b (W ω)))) ≤ (Fintype.card D : ℝ) * τ := by
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have key : ∀ ω, X' ω ≠ auxDef_3892 b (X ω) (-(π * aux_sym_1850 b (W ω))) → ∃ j, N - M ≤ (Y ω j).val := by
    intro ω aux_sym_8036
    by_contra hno
    push_neg at hno
    apply aux_sym_8036
    have aux_sym_6589 : ∀ j, (Y ω j + (((W ω j).val : ℕ) : ZMod N)).val = (Y ω j).val + (W ω j).val := by
      intro j
      have hW : (W ω j).val < M := ZMod.val_lt _
      have hlt := hno j
      have hsum : (Y ω j).val + (W ω j).val < N := by omega
      have h_step_31419 : (W ω j).val < N := by omega
      rw [ZMod.val_add_of_lt] <;> rw [ZMod.val_natCast, Nat.mod_eq_of_lt h_step_31419]
      exact hsum
    have hiv : aux_sym_1850 b (fun j => Y ω j + (((W ω j).val : ℕ) : ZMod N)) = aux_sym_1850 b (Y ω) + aux_sym_1850 b (W ω) := by
      simp only [aux_sym_9833.Field.aux_sym_1850, aux_sym_6589, Nat.cast_add, add_smul, Finset.sum_add_distrib]
    have hneg : zmodDef_268 b q (-(π * aux_sym_1850 b (W ω))) = -zmodDef_268 b q (π * aux_sym_1850 b (W ω)) := by
      rw [← aux_eq_lem_477, map_neg, aux_eq_lem_477]
    rw [hX' ω, hiv, mul_add, aux_eq_lem_9790, auxDef_3892, hneg]
    abel
  have hY' : ∀ j, AuxNs2909 fun ω => Y ω j := fun j => ((aux_iff_lem_1763 (E := fun j ω => Y ω j)).1 hY).1 j
  calc aux_sym_297 _ ≤ aux_sym_297 (fun ω => ∃ j, N - M ≤ (Y ω j).val) := MeasureZmodNs130.aux_le_lem_3112 key
    _ ≤ ∑ j, aux_sym_297 (fun ω => N - M ≤ (Y ω j).val) := sum_le_lem_174 (fun j ω => N - M ≤ (Y ω j).val)
    _ ≤ ∑ _j : D, τ := by
        apply Finset.sum_le_sum
        intro j _
        have hMN : N - (N - M) ≤ M := by omega
        calc aux_sym_297 _ ≤ ((N - (N - M) : ℕ) : ℝ) / N := MeasureZmodNs130.le_of_zmod_lem_30 (hY' j) _
          _ ≤ (M : ℝ) / N := by
              apply div_le_div_of_nonneg_right _ hN.le
              exact_mod_cast hMN
          _ ≤ τ := by rw [div_le_iff₀ hN]; exact hM
    _ = (Fintype.card D : ℝ) * τ := by simp [Finset.sum_const, nsmul_eq_mul]

theorem zmod_card_le_lem_17 {h n : ℕ} [NeZero h] [NeZero n] [NeZero (n * h ^ 2)] [NeZero (h * n)]
    {V₀ : aux_sym_1797 → aux_sym_8728 D (h ^ 2)} {H : aux_sym_1797 → aux_sym_8728 D h} {Lt Y₀ : aux_sym_1797 → aux_sym_8728 D n} (hH : AuxNs2909 H) :
    aux_sym_297 (fun ω => (fun j => (((V₀ ω j).val * n + (Y₀ ω j).val : ℕ) : ZMod (n * h ^ 2)) +
             ((((((H ω j).val * n + (Lt ω j).val : ℕ) : ZMod (h * n)) - (((Y₀ ω j).val : ℕ) : ZMod (h * n))).val : ℕ) :
               ZMod (n * h ^ 2))) ≠
      fun j => (((V₀ ω j + (((H ω j).val : ℕ) : ZMod (h ^ 2))).val * n + (Lt ω j).val : ℕ) : ZMod (n * h ^ 2))) ≤
      (Fintype.card D : ℝ) / h := by
  have gen : ∀ f g : aux_sym_1797 → aux_sym_8728 D (n * h ^ 2),
      aux_sym_297 (fun ω => f ω ≠ g ω) ≤ ∑ j, aux_sym_297 (fun ω => f ω j ≠ g ω j) := fun f g =>
    (MeasureZmodNs130.aux_le_lem_3112 fun ω hfg => Function.ne_iff.mp hfg).trans
      (sum_le_lem_174 (fun j ω => f ω j ≠ g ω j))
  have h_step_47210 : ∀ j, AuxNs2909 fun ω => H ω j := fun j => ((aux_iff_lem_1763 (E := fun j ω => H ω j)).1 hH).1 j
  refine (gen _ _).trans ?_
  calc ∑ j, _ ≤ ∑ _j : D, (1 : ℝ) / h := by
        apply Finset.sum_le_sum
        intro j _
        exact MeasureZmodNs130.zmod_le_lem_41 (D := n) (V₀ := fun ω => V₀ ω j) (L := fun ω => Lt ω j)
          (Y₀ := fun ω => Y₀ ω j) (h_step_47210 j)
    _ = (Fintype.card D : ℝ) / h := by simp [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]

end aux_sym_9833.Field.AuxNs4668
