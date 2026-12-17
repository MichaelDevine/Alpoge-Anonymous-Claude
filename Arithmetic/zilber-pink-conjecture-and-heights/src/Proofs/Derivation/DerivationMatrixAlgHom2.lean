module
public import Proofs.MvPolynomial.MvpolyMatrixZmod
public import Proofs.Matrix.MatrixAlgHomZmod
public import Proofs.Derivation.DerivationMvpolyMatrixEq6

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953.AuxNs110

open Matrix Complex aux_sym_5167.AuxStruct51

variable {g M : ℕ}

def auxDef_6925 (κ : zmodDef_301 g M) (a : aux_sym_10374 g M) : aux_sym_765 g :=
  auxDef_11426 M ^ (κ.2.1 a).val • aux_sym_3115 M (κ.1 a)

def sumDef_123 (κ : zmodDef_301 g M) (E : Fin g → aux_sym_10374 g M) : aux_sym_765 g :=
  auxDef_11426 M ^ (κ.2.2.1 + ∑ i, κ.2.1 (E i)).val • matrixDetDef_33 M (κ.1 ∘ E)

def auxDef_2266 (κ : zmodDef_301 g M) (f : Frame g M) : aux_sym_765 g :=
  auxDef_11426 M ^ (κ.2.2.2 + ∑ s, κ.2.1 (f s)).val • auxDef_10476 M (κ.1 ∘ f)

private theorem aux_eq_lem_15532 {M : ℕ} (hM : 0 < M) : auxDef_11426 M ^ (8 * M ^ 2) = 1 := by
  rw [auxDef_11426, ← Complex.exp_nat_mul]
  have h : ((8 * M ^ 2 : ℕ) : ℂ) * (2 * Real.pi * I / (8 * M ^ 2)) = 2 * Real.pi * I := by
    have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
    push_cast
    field_simp
  rw [h, Complex.exp_two_pi_mul_I]

private theorem zmod_eq_lem_260 {M : ℕ} (hM : 0 < M) (k : ℕ) :
    auxDef_11426 M ^ (k : ZMod (8 * M ^ 2)).val = auxDef_11426 M ^ k := by
  rw [ZMod.val_natCast]
  conv_rhs => rw [← Nat.div_add_mod k (8 * M ^ 2), pow_add, pow_mul, aux_eq_lem_15532 hM, one_pow, one_mul]

private theorem prod_eq_of_complex_lem_5 (c : optionDef_95 g → ℂ) (F : optionDef_95 g → aux_sym_765 g) :
    cardDef_99 (fun s => c s • F s) = (∏ s, c s) • cardDef_99 F := by
  have h : AuxNs6910.aux_sym_343 (fun s => c s • F s) =
      algebraMap ℂ (aux_sym_765 g) (∏ s, c s) * AuxNs6910.aux_sym_343 F := by
    unfold AuxNs6910.aux_sym_343
    rw [map_prod, ← Matrix.det_mul_column]
    congr 1
    refine Matrix.ext fun s t => ?_
    simp only [Matrix.of_apply]
    rw [Derivation.map_smul, Algebra.smul_def]
  unfold cardDef_99
  rw [h]
  simp only [Algebra.smul_def]
  ring

theorem aux_eq_lem_7631 (hM : 0 < M) (Γ : AuxStruct158 g M) (a : aux_sym_10374 g M) :
    Γ.aux_decl_258 (auxDef_6925 Γ.zmodDef_276 a) = aux_sym_3115 M a := by
  rw [auxDef_6925, AuxStruct158.zmodDef_276, zmod_eq_lem_260 hM, map_smul, ← Γ.aux_eq_lem_5671 a]

theorem aux_eq_lem_13892 (hM : 0 < M) (Γ : AuxStruct158 g M) (E : Fin g → aux_sym_10374 g M) :
    Γ.aux_decl_258 (sumDef_123 Γ.zmodDef_276 E) = matrixDetDef_33 M E := by
  have hk : ((Γ.fld_849 : ZMod (8 * M ^ 2)) + ∑ i, (Γ.exponent (E i) : ZMod (8 * M ^ 2))) =
      ((Γ.fld_849 + ∑ i, Γ.exponent (E i) : ℕ) : ZMod (8 * M ^ 2)) := by
    push_cast
    rfl
  change Γ.aux_decl_258 (auxDef_11426 M ^ ((Γ.fld_849 : ZMod (8 * M ^ 2)) +
    ∑ i, (Γ.exponent (E i) : ZMod (8 * M ^ 2))).val • matrixDetDef_33 M (Γ.perm ∘ E)) = _
  rw [hk, zmod_eq_lem_260 hM, map_smul, ← Γ.sum_lem_82 E]

theorem aux_eq_lem_10092 (hM : 0 < M) (Γ : AuxStruct158 g M) (f : Frame g M) :
    Γ.aux_decl_258 (auxDef_2266 Γ.zmodDef_276 f) = auxDef_10476 M f := by
  have key : auxDef_10476 M f = auxDef_11426 M ^ (Γ.fld_377 + ∑ s, Γ.exponent (f s)) •
      Γ.aux_decl_258 (auxDef_10476 M (Γ.perm ∘ f)) := by
    have hθ : (fun s => aux_sym_3115 M (f s)) =
        fun s => auxDef_11426 M ^ Γ.exponent (f s) • Γ.aux_decl_258 (aux_sym_3115 M (Γ.perm (f s))) :=
      funext fun s => Γ.aux_eq_lem_5671 (f s)
    rw [auxDef_10476, hθ, prod_eq_of_complex_lem_5, Γ.aux_lem_18164, smul_smul,
      Finset.prod_pow_eq_pow_sum, ← pow_add, add_comm]
    rfl
  have hk : ((Γ.fld_377 : ZMod (8 * M ^ 2)) + ∑ s, (Γ.exponent (f s) : ZMod (8 * M ^ 2))) =
      ((Γ.fld_377 + ∑ s, Γ.exponent (f s) : ℕ) : ZMod (8 * M ^ 2)) := by
    push_cast
    rfl
  change Γ.aux_decl_258 (auxDef_11426 M ^ ((Γ.fld_377 : ZMod (8 * M ^ 2)) +
    ∑ s, (Γ.exponent (f s) : ZMod (8 * M ^ 2))).val • auxDef_10476 M (Γ.perm ∘ f)) = _
  rw [hk, zmod_eq_lem_260 hM, map_smul, ← key]

end aux_sym_5167.aux_sym_6953.AuxNs110
