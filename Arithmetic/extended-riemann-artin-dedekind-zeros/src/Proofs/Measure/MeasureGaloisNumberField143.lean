module
public import Proofs.Measure.MeasureGaloisNumberFieldExists18

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace AuxNs4475

def auxDef_13921 (E : AuxNs3964 L) (j : ℕ) : ℕ := E.P ^ (⌈E.Z ^ 5⌉₊ - j * E.υ)

instance h_step_53669 (E : AuxNs3964 L) (j : ℕ) : NeZero (auxDef_13921 E j) :=
  ⟨pow_ne_zero _ E.p.1.P.prop.ne_zero⟩

def aux_sym_840 {D : Type} {q q' : ℕ} (X : aux_sym_1797 → aux_sym_8728 D q) (Y : aux_sym_1797 → aux_sym_8728 D q') : aux_sym_1797 → aux_sym_8728 D q :=
  fun ω j => X ω j - (((Y ω j).val : ℕ) : ZMod q)

def aux_sym_1173 (E : AuxNs3964 L) {ι : Type} [Fintype ι] (G : Matrix ι ι ℤ) (r : ℕ) {q : ι → ℕ}
    (D : ∀ i, aux_sym_1797 → aux_sym_8728 E.w.D (q i)) (H : ι → aux_sym_1797 → aux_sym_8728 E.w.D (E.auxDef_6353 r)) : ι → aux_sym_1797 → aux_sym_8728 E.w.D E.top :=
  fun i ω j => (((E.matrixSumDef_18 G r D i ω j).val + E.P ^ r * (H i ω j).val : ℕ) : ZMod E.top)

def matrixZmodSumDef_2 (E : AuxNs3964 L) {ι : Type} [Fintype ι] (G : Matrix ι ι ℤ) {q : ι → ℕ}
    (Y : ι → aux_sym_1797 → aux_sym_8728 E.w.D E.top) (X : ∀ i, aux_sym_1797 → aux_sym_8728 E.w.D (q i)) : ι → aux_sym_1797 → aux_sym_8728 E.w.D E.top :=
  fun i ω j => Y i ω j + ∑ l, (G i l : ZMod E.top) * (((X l ω j).val : ℕ) : ZMod E.top)

end AuxNs4475

end aux_sym_10207.AuxNs3964

end
