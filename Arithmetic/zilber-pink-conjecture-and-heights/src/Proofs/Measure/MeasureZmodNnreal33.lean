module
public import Proofs.Measure.MeasureZmodDistLe80
public import Proofs.Measure.MeasureFinsetCard2
public import Proofs.Measure.MeasurableMeasureFinsetLe2

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_10020 aux_sym_4249.aux_sym_1256.aux_sym_1069 aux_sym_4249.aux_sym_1256.AuxNs325

def auxDef_6172 (Ω v : ℕ) [NeZero Ω] [NeZero v] : ZMod (Ω * v) ≃ ZMod Ω × Fin v where
  toFun x := (((x.val % Ω : ℕ) : ZMod Ω), ⟨x.val / Ω, Nat.div_lt_of_lt_mul (ZMod.val_lt x)⟩)
  invFun p := ((p.1.val + Ω * p.2.val : ℕ) : ZMod (Ω * v))
  left_inv x := by
    simp only [ZMod.val_natCast, Nat.mod_mod]
    rw [Nat.mod_add_div, ZMod.natCast_zmod_val]
  right_inv p := by
    have h_step_54887 : 0 < Ω := Nat.pos_of_ne_zero (NeZero.ne Ω)
    have h1 : p.1.val < Ω := ZMod.val_lt p.1
    have hlt : p.1.val + Ω * p.2.val < Ω * v := by
      have h2 : p.2.val + 1 ≤ v := p.2.isLt
      nlinarith
    simp only [ZMod.val_cast_of_lt hlt]
    ext
    · simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h1, ZMod.natCast_zmod_val]
    · simp only [Nat.add_mul_div_left _ _ h_step_54887, Nat.div_eq_of_lt h1, zero_add]

variable {Ω v : ℕ} [NeZero Ω] [NeZero v]

theorem aux_lem_22706 {X : aux_sym_1797 → ZMod (Ω * v)} (hX : AuxNs2909 X) :
    AuxNs2909 (fun ω => (auxDef_6172 Ω v (X ω)).1) ∧ AuxNs2909 (fun ω => (auxDef_6172 Ω v (X ω)).2) ∧
      Indep (fun ω => (auxDef_6172 Ω v (X ω)).1) (fun ω => (auxDef_6172 Ω v (X ω)).2) :=
  aux_sym_3104.mp (aux_lem_17925 hX (auxDef_6172 Ω v))

variable (w : AuxNs1686)

theorem AuxNs1686.eq_zero_of_zmod_nnreal_lem_11 (P : Nat.Primes) {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : AuxNs5949 n a)
    {E : aux_sym_1797 → ZMod ((P : ℕ) ^ n)} (hE : AuxNs2909 E) {Γ : Type} {Z : aux_sym_1797 → Γ} (h_step_26938 : Indep E Z) :
    aux_sym_6129 (aux_sym_9505 (w.A.res P) Z) (w.aux_decl_194 P n a E) = 0 := by
  unfold AuxNs1686.aux_decl_194
  split_ifs with h
  · rw [← (w.core P).aux_eq_lem_12468 h_step_26938.2.1, ((w.core P).aux_eq_lem_14581 _ _).1, aux_sym_876]
    have h_step_50400 := aux_sym_9833.Cone.aux_sym_460 (w.sys P h) ha
    exact aux_eq_zero_lem_338 h_step_26938 (h_step_50400.aux_sym_3123 E hE) (h_step_50400.eqv.aux_sym_35 hE) (aux_sym_9660 h_step_26938.2.1)
  · simp

end aux_sym_9833
