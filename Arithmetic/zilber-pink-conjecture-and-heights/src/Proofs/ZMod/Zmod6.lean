module
public import Proofs.Measure.MeasurableMeasureZmod55
public import Proofs.Measure.MeasureFinsetCard2
public import Proofs.Measure.MeasurableMeasureEnnreal3

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_1256.aux_sym_1069

def zmodDef_55 (p : ℕ) [NeZero p] : ZMod (p ^ 1) ≃ ZMod p where
  toFun := aux_sym_1611 p 0
  invFun y := (y.val : ZMod (p ^ 1))
  left_inv x := by
    have hx : x.val < p := by simpa using ZMod.val_lt x
    show (((aux_sym_1611 p 0 x).val : ℕ) : ZMod (p ^ 1)) = x
    rw [show aux_sym_1611 p 0 x = (x.val : ZMod p) by simp [aux_sym_1611], ZMod.val_natCast_of_lt hx, ZMod.natCast_zmod_val]
  right_inv y := by
    have hy : y.val < p ^ 1 := by simpa using ZMod.val_lt y
    show aux_sym_1611 p 0 ((y.val : ZMod (p ^ 1))) = y
    rw [show aux_sym_1611 p 0 ((y.val : ZMod (p ^ 1))) = (((y.val : ZMod (p ^ 1))).val : ZMod p) by simp [aux_sym_1611],
      ZMod.val_natCast_of_lt hy, ZMod.natCast_zmod_val]

variable {p : ℕ} [NeZero p]

theorem zmod_eq_lem_209 (x : ZMod (p ^ 1)) : aux_sym_1611 p 0 x = (x.cast : ZMod p) := by
  simp [aux_sym_1611, ZMod.natCast_val]

theorem zmod_eq_lem_102 (a b : ZMod (p ^ 1)) (c : ℕ) :
    aux_sym_1611 p 0 (a - (c : ZMod (p ^ 1)) * b) = aux_sym_1611 p 0 a - (c : ZMod p) * aux_sym_1611 p 0 b := by
  have hd : p ∣ p ^ 1 := by simp
  rw [zmod_eq_lem_209, zmod_eq_lem_209, zmod_eq_lem_209, ZMod.cast_sub hd, ZMod.cast_mul hd,
    ZMod.cast_natCast hd]

theorem aux_sym_1928 {E : aux_sym_1797 → ZMod (p ^ 1)} (h : AuxNs2909 E) : AuxNs2909 (aux_sym_1611 p 0 ∘ E) :=
  aux_lem_17925 h (zmodDef_55 p)

theorem aux_lem_1379 {E E₀ : aux_sym_1797 → ZMod (p ^ 1)} (h : AuxNs2909 (aux_sym_352 E E₀)) :
    AuxNs2909 (aux_sym_352 (aux_sym_1611 p 0 ∘ E) (aux_sym_1611 p 0 ∘ E₀)) :=
  aux_lem_17925 h ((zmodDef_55 p).prodCongr (zmodDef_55 p))

private def auxDef_363 (c : ZMod p) : ZMod p × ZMod p ≃ ZMod p × ZMod p where
  toFun x := (x.1 - c * x.2, x.2)
  invFun x := (x.1 + c * x.2, x.2)
  left_inv x := by simp
  right_inv x := by simp

theorem aux_lem_15142 {a b : aux_sym_1797 → ZMod p} (h : AuxNs2909 (aux_sym_352 a b)) (c : ZMod p) :
    AuxNs2909 (aux_sym_352 (fun ω => a ω - c * b ω) b) :=
  aux_lem_17925 h (auxDef_363 c)

end aux_sym_9833
