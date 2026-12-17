module
public import Proofs.Matrix.MatrixDetSubmoduleMem2
public import Proofs.Derivation.DerivationMvpolyMatrixEq6

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open Matrix Complex

variable {g : ℕ}

open aux_sym_5167.AuxStruct51

def AuxStruct158.zmodDef_276 {M : ℕ} (Γ : AuxStruct158 g M) : Equiv.Perm (aux_sym_10374 g M) ×
    (aux_sym_10374 g M → ZMod (8 * M ^ 2)) × ZMod (8 * M ^ 2) × ZMod (8 * M ^ 2) :=
  (Γ.perm, fun a => (Γ.exponent a : ZMod (8 * M ^ 2)), (Γ.fld_849 : ZMod (8 * M ^ 2)),
    (Γ.fld_377 : ZMod (8 * M ^ 2)))

private theorem aux_ne_zero_lem_840 (M : ℕ) : auxDef_11426 M ≠ 0 := exp_ne_zero _

private theorem aux_eq_lem_15532 {M : ℕ} (hM : 0 < M) : auxDef_11426 M ^ (8 * M ^ 2) = 1 := by
  have hN : ((8 * M ^ 2 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : 8 * M ^ 2 ≠ 0)
  rw [auxDef_11426, ← Complex.exp_nat_mul]
  have h : ((8 * M ^ 2 : ℕ) : ℂ) * (2 * Real.pi * I / (8 * M ^ 2)) = 2 * Real.pi * I := by
    have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
    push_cast
    field_simp
  rw [h, Complex.exp_two_pi_mul_I]

private theorem eq_of_zmod_lem_153 {M : ℕ} (hM : 0 < M) {n m : ℕ}
    (h : (n : ZMod (8 * M ^ 2)) = m) : auxDef_11426 M ^ n = auxDef_11426 M ^ m := by
  rw [ZMod.natCast_eq_natCast_iff'] at h
  rw [← Nat.div_add_mod n (8 * M ^ 2), ← Nat.div_add_mod m (8 * M ^ 2), pow_add, pow_add,
    pow_mul (auxDef_11426 M) (8 * M ^ 2), pow_mul (auxDef_11426 M) (8 * M ^ 2), aux_eq_lem_15532 hM, one_pow, one_pow, h]

private theorem aux_eq_lem_2077 {M n : ℕ} {F G : aux_sym_765 g}
    (h : auxDef_11426 M ^ n • F = auxDef_11426 M ^ n • G) : F = G := by
  have hc : auxDef_11426 M ^ n ≠ 0 := pow_ne_zero n (aux_ne_zero_lem_840 M)
  have h' := congrArg (fun H : aux_sym_765 g => (auxDef_11426 M ^ n)⁻¹ • H) h
  simpa only [smul_smul, inv_mul_cancel₀ hc, one_smul] using h'

private theorem aux_eq_lem_5608 {M : ℕ} (hM : 0 < M) {Γ Γ' : AuxStruct158 g M}
    (h : Γ.zmodDef_276 = Γ'.zmodDef_276) (b : aux_sym_10374 g M) :
    Γ.aux_decl_258 (aux_sym_3115 M b) = Γ'.aux_decl_258 (aux_sym_3115 M b) := by
  have h_step_3546 : Γ.perm = Γ'.perm := congrArg Prod.fst h
  have aux_sym_4200 : ∀ a, (Γ.exponent a : ZMod (8 * M ^ 2)) = Γ'.exponent a := fun a =>
    congrFun (congrArg (fun k => k.2.1) h) a
  set a := Γ.perm.symm b
  have h1 := Γ.aux_eq_lem_5671 a
  have h2 := Γ'.aux_eq_lem_5671 a
  have hb : Γ.perm a = b := Γ.perm.apply_symm_apply b
  have hb' : Γ'.perm a = b := h_step_3546 ▸ hb
  rw [hb] at h1
  rw [hb', ← eq_of_zmod_lem_153 hM (aux_sym_4200 a)] at h2
  exact aux_eq_lem_2077 (h1.symm.trans h2)

private theorem aux_eq_lem_596 {M : ℕ} (hM : 0 < M) {Γ Γ' : AuxStruct158 g M}
    (h : Γ.zmodDef_276 = Γ'.zmodDef_276) (E : Fin g → aux_sym_10374 g M) :
    Γ.aux_decl_258 (matrixDetDef_33 M E) = Γ'.aux_decl_258 (matrixDetDef_33 M E) := by
  have h_step_3546 : Γ.perm = Γ'.perm := congrArg Prod.fst h
  have aux_sym_4200 : ∀ a, (Γ.exponent a : ZMod (8 * M ^ 2)) = Γ'.exponent a := fun a =>
    congrFun (congrArg (fun k => k.2.1) h) a
  have h_step_31858 : (Γ.fld_849 : ZMod (8 * M ^ 2)) = Γ'.fld_849 := congrArg (fun k => k.2.2.1) h
  set E' := Γ.perm.symm ∘ E
  have h1 := Γ.sum_lem_82 E'
  have h2 := Γ'.sum_lem_82 E'
  have hb : Γ.perm ∘ E' = E := funext fun j => Γ.perm.apply_symm_apply (E j)
  have hb' : Γ'.perm ∘ E' = E := h_step_3546 ▸ hb
  have hsum : ((Γ.fld_849 + ∑ i, Γ.exponent (E' i) : ℕ) : ZMod (8 * M ^ 2)) =
      ((Γ'.fld_849 + ∑ i, Γ'.exponent (E' i) : ℕ) : ZMod (8 * M ^ 2)) := by
    push_cast
    rw [h_step_31858]
    simp only [aux_sym_4200]
  rw [hb] at h1
  rw [hb', ← eq_of_zmod_lem_153 hM hsum] at h2
  exact aux_eq_lem_2077 (h1.symm.trans h2)

theorem AuxStruct158.aux_eq_lem_2970 {M : ℕ} (hM : 0 < M) {Γ Γ' : AuxStruct158 g M}
    (h : Γ.zmodDef_276 = Γ'.zmodDef_276) {F : aux_sym_765 g} (hF : F ∈ aux_sym_7552 g M) : Γ.aux_decl_258 F = Γ'.aux_decl_258 F := by
  have hvol : (Γ.fld_377 : ZMod (8 * M ^ 2)) = Γ'.fld_377 := congrArg (fun k => k.2.2.2) h
  refine mem_of_alg_hom_complex_lem_4 (p := fun F => Γ.aux_decl_258 F = Γ'.aux_decl_258 F) ?_ ?_ ?_ ?_ ?_ ?_ ?_ F hF
  · rw [AlgHom.commutes, AlgHom.commutes]
  · intro q
    rw [IsScalarTower.algebraMap_apply ℚ ℂ (aux_sym_765 g), AlgHom.commutes, AlgHom.commutes]
  · exact aux_eq_lem_5608 hM h
  · exact aux_eq_lem_596 hM h
  · intro F G _ _ hF hG
    simp only [map_add, hF, hG]
  · intro F G _ _ hF hG
    simp only [map_mul, hF, hG]
  · intro F _ hF f i
    set v := Function.update (fun s => aux_sym_3115 M (f s)) i F
    have aux_sym_6589 : (fun s => Γ.aux_decl_258 (v s)) = fun s => Γ'.aux_decl_258 (v s) := by
      funext s
      rcases eq_or_ne s i with rfl | hs
      · simp only [v, Function.update_self, hF]
      · simp only [v, Function.update_of_ne hs]
        exact aux_eq_lem_5608 hM h (f s)
    have h1 := Γ.aux_lem_18164 v
    have h2 := Γ'.aux_lem_18164 v
    rw [aux_sym_6589, h2, eq_of_zmod_lem_153 hM hvol] at h1
    exact aux_eq_lem_2077 h1.symm

end aux_sym_5167.aux_sym_6953
