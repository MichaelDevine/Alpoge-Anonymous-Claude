import Proofs.MvPolynomial.MvpolyMatrixDet56
import Proofs.Derivation.DerivationMvpolyPolyEqZero

set_option autoImplicit false
namespace aux_sym_7646.E
theorem aux_lem_16535 : AuxStruct3 → AuxStruct338 → matrixDef_3 → detDef_21 := by
  intro o e hj
  have c := fun {f g : ℕ → ℕ} => (e.fld_1204 f g).2
  have i : Computable fun σ : ℕ => σ := Computable.id
  have q := (c i i).2.1
  refine ⟨_, (c (c (c i (c i q).2.1).1 (c (c i i).2.2.2 (c q i).2.2.1).2.1).1 i).2.2.2, fun σ => ⟨Nat.factorial_pos _, fun s N n d a b k _ F l h ha hd =>
    aux_sym_428.aux_sym_216 o.toAuxStruct206 o.fld_135 o.fld_1115 hj F (fun m p u z => h ?_) ha hd⟩⟩
  obtain ⟨t, ht⟩ := Nat.dvd_factorial p (u.trans (aux_sym_428.aux_sym_373 l hd))
  exact (congrArg Nat.cast ht).trans (by rw [Nat.cast_mul, z, zero_mul])
end aux_sym_7646.E
