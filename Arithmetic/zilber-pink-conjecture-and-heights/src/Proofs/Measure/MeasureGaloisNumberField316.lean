module
public import Proofs.Measure.MeasureZmodNnreal33
public import Proofs.Measure.MeasureGaloisNumberFieldLe405
public import Proofs.ZMod.RingHomZmodPrimeExists2

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace aux_sym_9833.Field.AuxNs305
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_10020 aux_sym_4249.aux_sym_1256.aux_sym_1069 aux_sym_4249.aux_sym_1256.AuxNs325 aux_sym_9833.Field

section Cube
variable {D : Type} [Fintype D] [DecidableEq D] {Ω v : ℕ} [NeZero Ω] [NeZero v]

def auxDef_6172 (D : Type) (Ω v : ℕ) [NeZero Ω] [NeZero v] : aux_sym_8728 D (Ω * v) ≃ aux_sym_8728 D Ω × (D → Fin v) where
  toFun x := (fun j => (aux_sym_9833.auxDef_6172 Ω v (x j)).1, fun j => (aux_sym_9833.auxDef_6172 Ω v (x j)).2)
  invFun p := fun j => (aux_sym_9833.auxDef_6172 Ω v).symm (p.1 j, p.2 j)
  left_inv x := by
    funext j
    simp
  right_inv p := by
    ext j
    · simp
    · simp

theorem aux_eq_lem_745 (x : aux_sym_8728 D (Ω * v)) (j : D) :
    ((auxDef_6172 D Ω v x).2 j).val = auxDef_12181 Ω x j := rfl

theorem aux_lem_22706 {X : aux_sym_1797 → aux_sym_8728 D (Ω * v)} (hX : AuxNs2909 X) :
    AuxNs2909 (fun ω => (auxDef_6172 D Ω v (X ω)).1) ∧ AuxNs2909 (fun ω => (auxDef_6172 D Ω v (X ω)).2) ∧
      Indep (fun ω => (auxDef_6172 D Ω v (X ω)).1) (fun ω => (auxDef_6172 D Ω v (X ω)).2) :=
  aux_sym_3104.mp (aux_lem_17925 hX (auxDef_6172 D Ω v))

theorem sum_eq_lem_856 {O : Type} [CommRing O] (b : Module.Basis D ℤ O) (x : aux_sym_8728 D (Ω * v)) :
    aux_sym_1850 b x = aux_sym_1850 b (auxDef_6172 D Ω v x).1 + ∑ c, (((Ω * ((auxDef_6172 D Ω v x).2 c).val : ℕ) : ℤ)) • b c := by
  unfold aux_sym_1850
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← add_smul]
  congr 1
  show (((x c).val : ℕ) : ℤ) = (((((x c).val % Ω : ℕ) : ZMod Ω).val : ℕ) : ℤ) + ((Ω * ((x c).val / Ω) : ℕ) : ℤ)
  rw [ZMod.val_natCast, Nat.mod_mod]
  exact_mod_cast (Nat.mod_add_div _ _).symm

end Cube

namespace AuxNs1686
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : AuxNs1686 L)

theorem eq_zero_of_zmod_nnreal_lem_11 (P : Nat.Primes) {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : AuxNs5949 n a)
    {E : aux_sym_1797 → ZMod ((P : ℕ) ^ n)} (hE : AuxNs2909 E) {Γ : Type} {Z : aux_sym_1797 → Γ} (h_step_26938 : Indep E Z) :
    aux_sym_6129 (aux_sym_9505 (w.A.res P) Z) (w.aux_sym_345.aux_decl_194 P n a E) = 0 :=
  w.aux_sym_345.eq_zero_of_zmod_nnreal_lem_11 P ha hE h_step_26938

end AuxNs1686

end aux_sym_9833.Field.AuxNs305
