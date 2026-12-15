module
public import Proofs.MatrixLinear.AbelianHeightsMatrixLinear2358
public import Proofs.MatrixLinear.AbelianHeightsCardEq

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open Matrix Complex

variable {g : ℕ}

open Arithmetic2.PolynomialRingsNs260

def MatrixLinearNs1210.zmodDef_376 {M : ℕ} (Γ : MatrixLinearNs1210 g M) : Equiv.Perm (CoreArithmeticNs3768 g M) ×
    (CoreArithmeticNs3768 g M → ZMod (8 * M ^ 2)) × ZMod (8 * M ^ 2) × ZMod (8 * M ^ 2) :=
  (Γ.perm, fun a => (Γ.exponent a : ZMod (8 * M ^ 2)), (Γ.val_fld_1910 : ZMod (8 * M ^ 2)),
    (Γ.val_fld_808 : ZMod (8 * M ^ 2)))

private theorem combinatorics_graph_ne_zero_lem_360 (M : ℕ) : matrixLinearDef_1310 M ≠ 0 := exp_ne_zero _

private theorem matrix_linear_eq_lem_13134 {M : ℕ} (hM : 0 < M) : matrixLinearDef_1310 M ^ (8 * M ^ 2) = 1 := by
  have hN : ((8 * M ^ 2 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : 8 * M ^ 2 ≠ 0)
  rw [matrixLinearDef_1310, ← Complex.exp_nat_mul]
  have h : ((8 * M ^ 2 : ℕ) : ℂ) * (2 * Real.pi * I / (8 * M ^ 2)) = 2 * Real.pi * I := by
    have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
    push_cast
    field_simp
  rw [h, Complex.exp_two_pi_mul_I]

private theorem combinatorics_graph_eq_of_zmod_lem_68 {M : ℕ} (hM : 0 < M) {n m : ℕ}
    (h : (n : ZMod (8 * M ^ 2)) = m) : matrixLinearDef_1310 M ^ n = matrixLinearDef_1310 M ^ m := by
  rw [ZMod.natCast_eq_natCast_iff'] at h
  rw [← Nat.div_add_mod n (8 * M ^ 2), ← Nat.div_add_mod m (8 * M ^ 2), pow_add, pow_add,
    pow_mul (matrixLinearDef_1310 M) (8 * M ^ 2), pow_mul (matrixLinearDef_1310 M) (8 * M ^ 2), matrix_linear_eq_lem_13134 hM, one_pow, one_pow, h]

private theorem combinatorics_graph_eq_lem_664 {M n : ℕ} {F G : combinatoricsGraphDef_64 g}
    (h : matrixLinearDef_1310 M ^ n • F = matrixLinearDef_1310 M ^ n • G) : F = G := by
  have hc : matrixLinearDef_1310 M ^ n ≠ 0 := pow_ne_zero n (combinatorics_graph_ne_zero_lem_360 M)
  have h' := congrArg (fun H : combinatoricsGraphDef_64 g => (matrixLinearDef_1310 M ^ n)⁻¹ • H) h
  simpa only [smul_smul, inv_mul_cancel₀ hc, one_smul] using h'

private theorem combinatorics_graph_eq_lem_2054 {M : ℕ} (hM : 0 < M) {Γ Γ' : MatrixLinearNs1210 g M}
    (h : Γ.zmodDef_376 = Γ'.zmodDef_376) (b : CoreArithmeticNs3768 g M) :
    Γ.matrixLinearDef_40 (matrixSumMatrixDef_10 M b) = Γ'.matrixLinearDef_40 (matrixSumMatrixDef_10 M b) := by
  have h_step_hyp_4030 : Γ.perm = Γ'.perm := congrArg Prod.fst h
  have matrix_linear_eq_lem_5150 : ∀ a, (Γ.exponent a : ZMod (8 * M ^ 2)) = Γ'.exponent a := fun a =>
    congrFun (congrArg (fun k => k.2.1) h) a
  set a := Γ.perm.symm b
  have h1 := Γ.matrix_linear_eq_lem_4808 a
  have h2 := Γ'.matrix_linear_eq_lem_4808 a
  have hb : Γ.perm a = b := Γ.perm.apply_symm_apply b
  have hb' : Γ'.perm a = b := h_step_hyp_4030 ▸ hb
  rw [hb] at h1
  rw [hb', ← combinatorics_graph_eq_of_zmod_lem_68 hM (matrix_linear_eq_lem_5150 a)] at h2
  exact combinatorics_graph_eq_lem_664 (h1.symm.trans h2)

private theorem combinatorics_graph_eq_lem_164 {M : ℕ} (hM : 0 < M) {Γ Γ' : MatrixLinearNs1210 g M}
    (h : Γ.zmodDef_376 = Γ'.zmodDef_376) (E : Fin g → CoreArithmeticNs3768 g M) :
    Γ.matrixLinearDef_40 (matrixDetDef_70 M E) = Γ'.matrixLinearDef_40 (matrixDetDef_70 M E) := by
  have h_step_hyp_4030 : Γ.perm = Γ'.perm := congrArg Prod.fst h
  have matrix_linear_eq_lem_5150 : ∀ a, (Γ.exponent a : ZMod (8 * M ^ 2)) = Γ'.exponent a := fun a =>
    congrFun (congrArg (fun k => k.2.1) h) a
  have h_log_height_hyp_54 : (Γ.val_fld_1910 : ZMod (8 * M ^ 2)) = Γ'.val_fld_1910 := congrArg (fun k => k.2.2.1) h
  set E' := Γ.perm.symm ∘ E
  have h1 := Γ.sum_eq_lem_784 E'
  have h2 := Γ'.sum_eq_lem_784 E'
  have hb : Γ.perm ∘ E' = E := funext fun j => Γ.perm.apply_symm_apply (E j)
  have hb' : Γ'.perm ∘ E' = E := h_step_hyp_4030 ▸ hb
  have hsum : ((Γ.val_fld_1910 + ∑ i, Γ.exponent (E' i) : ℕ) : ZMod (8 * M ^ 2)) =
      ((Γ'.val_fld_1910 + ∑ i, Γ'.exponent (E' i) : ℕ) : ZMod (8 * M ^ 2)) := by
    push_cast
    rw [h_log_height_hyp_54]
    simp only [matrix_linear_eq_lem_5150]
  rw [hb] at h1
  rw [hb', ← combinatorics_graph_eq_of_zmod_lem_68 hM hsum] at h2
  exact combinatorics_graph_eq_lem_664 (h1.symm.trans h2)

theorem MatrixLinearNs1210.combinatorics_graph_eq_lem_962 {M : ℕ} (hM : 0 < M) {Γ Γ' : MatrixLinearNs1210 g M}
    (h : Γ.zmodDef_376 = Γ'.zmodDef_376) {F : combinatoricsGraphDef_64 g} (hF : F ∈ IsAbsMemPred30 g M) : Γ.matrixLinearDef_40 F = Γ'.matrixLinearDef_40 F := by
  have hvol : (Γ.val_fld_808 : ZMod (8 * M ^ 2)) = Γ'.val_fld_808 := congrArg (fun k => k.2.2.2) h
  refine matrix_linear_prop_lem_2358 (p := fun F => Γ.matrixLinearDef_40 F = Γ'.matrixLinearDef_40 F) ?_ ?_ ?_ ?_ ?_ ?_ ?_ F hF
  · rw [AlgHom.commutes, AlgHom.commutes]
  · intro q
    rw [IsScalarTower.algebraMap_apply ℚ ℂ (combinatoricsGraphDef_64 g), AlgHom.commutes, AlgHom.commutes]
  · exact combinatorics_graph_eq_lem_2054 hM h
  · exact combinatorics_graph_eq_lem_164 hM h
  · intro F G _ _ hF hG
    simp only [map_add, hF, hG]
  · intro F G _ _ hF hG
    simp only [map_mul, hF, hG]
  · intro F _ hF f i
    set v := Function.update (fun s => matrixSumMatrixDef_10 M (f s)) i F
    have core_arithmetic_eq_lem_15176 : (fun s => Γ.matrixLinearDef_40 (v s)) = fun s => Γ'.matrixLinearDef_40 (v s) := by
      funext s
      rcases eq_or_ne s i with rfl | hs
      · simp only [v, Function.update_self, hF]
      · simp only [v, Function.update_of_ne hs]
        exact combinatorics_graph_eq_lem_2054 hM h (f s)
    have h1 := Γ.matrix_linear_eq_lem_7714 v
    have h2 := Γ'.matrix_linear_eq_lem_7714 v
    rw [core_arithmetic_eq_lem_15176, h2, combinatorics_graph_eq_of_zmod_lem_68 hM hvol] at h1
    exact combinatorics_graph_eq_lem_664 h1.symm

end Arithmetic2.AbelianHeights
