module
public import Proofs.Measure.MeasureGaloisNumberField143
public import Proofs.Measure.MeasureGaloisNumberField69

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace AuxNs4475.AuxNs608

theorem zmod_eq_lem_101 {n m : ℕ} [NeZero n] (h : m ∣ n) (a : ZMod n) :
    ((a.val : ℕ) : ZMod m) = ZMod.castHom h (ZMod m) a := by
  rw [ZMod.castHom_apply, ZMod.cast_eq_val]

theorem aux_lem_11465 (E : AuxNs3964 L) {r : ℕ} (hr : r ≤ ⌈E.Z ^ 5⌉₊) : E.P ^ r ∣ E.top :=
  pow_dvd_pow _ hr

theorem aux_eq_lem_10442 (E : AuxNs3964 L) {r : ℕ} (hr : r ≤ ⌈E.Z ^ 5⌉₊) : E.top = E.P ^ r * E.auxDef_6353 r := by
  unfold AuxNs3964.top AuxNs3964.auxDef_6353
  rw [← pow_add, Nat.add_sub_cancel' hr]

theorem eq_of_matrix_lem_94 (E : AuxNs3964 L) {ι : Type} [Fintype ι] (G : Matrix ι ι ℤ) (r : ℕ)
    {aux_sym_4611 h_step_55642 : ι → ℕ} [∀ i, NeZero (aux_sym_4611 i)] (X : ∀ i, aux_sym_1797 → aux_sym_8728 E.w.D (aux_sym_4611 i)) (D : ∀ i, aux_sym_1797 → aux_sym_8728 E.w.D (h_step_55642 i))
    (H : ι → aux_sym_1797 → aux_sym_8728 E.w.D (E.auxDef_6353 r)) (hr : r ≤ ⌈E.Z ^ 5⌉₊) (hX : ∀ i, E.P ^ r ∣ aux_sym_4611 i) (i : ι) :
    E.aux_sym_81 r (matrixZmodSumDef_2 E G (aux_sym_1173 E G r D H) (fun l => aux_sym_840 (X l) (D l)) i) = E.matrixSumDef_18 G r X i := by
  have : NeZero (E.P ^ r) := ⟨pow_ne_zero _ E.p.1.P.prop.ne_zero⟩
  funext o j
  rw [MeasureGaloisNs80.zmod_eq_lem_172, zmod_eq_lem_101 (aux_lem_11465 E hr)]
  simp only [matrixZmodSumDef_2, aux_sym_1173, aux_sym_840, map_add, map_sum, map_mul, map_intCast, Nat.cast_add, Nat.cast_mul]
  simp only [map_natCast, ZMod.natCast_self, zero_mul, add_zero, ZMod.natCast_zmod_val]
  have hx : ∀ l, ((((X l o j - (((D l o j).val : ℕ) : ZMod (aux_sym_4611 l))).val : ℕ) : ZMod (E.P ^ r))) =
      E.aux_sym_81 r (X l) o j - E.aux_sym_81 r (D l) o j := by
    intro l
    rw [zmod_eq_lem_101 (hX l), map_sub, map_natCast, MeasureGaloisNs80.zmod_eq_lem_172, MeasureGaloisNs80.zmod_eq_lem_172,
      zmod_eq_lem_101 (hX l)]
  simp only [hx, AuxNs3964.matrixSumDef_18, Finset.sum_apply, zsmul_eq_mul, Pi.mul_apply, Pi.intCast_apply,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  ring

end AuxNs4475.AuxNs608

end aux_sym_10207.AuxNs3964

end
