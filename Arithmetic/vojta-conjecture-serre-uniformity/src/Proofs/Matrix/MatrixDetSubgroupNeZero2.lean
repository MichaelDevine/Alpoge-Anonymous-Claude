module

public import Proofs.Matrix.MatrixDetFinrank11

@[expose] public section

namespace AuxNs3512.E
open AuxNs3019 hiding auxDef_10244 AuxNs5506 auxDef_3239 zmodComplexFinsetDef_3 zmodComplexLogDef zmodComplexLogDef_2 zmodFinsetSumDef complexExpDef_6 complexExpDef_4
  finsetSumDef_80 complexDef_141 auxDef_4210 auxDef_5660 zmodFinsetProdDef_2 zmodComplexSumDef_6 auxDef_5051 aux_sym_1679 AuxNs4997

open UpperHalfPlane Matrix Real Function.Periodic
open scoped MatrixGroups Manifold

variable {p : ℕ} [Fact p.Prime] {t : ℕ × ℕ} {N₀ m₀ : ℕ} {c : auxDef_10244 p}
  {F : AuxStruct7 p → matrixZmodDef_42 p → ℍ → ℂ} {ψ : AuxStruct7 p}

private lemma zmod_complex_ne_zero_lem (x : ZMod p) : (ZMod.stdAddChar x : ℂ) ≠ 0 := by
  intro h
  have h1 := AddChar.map_add_eq_mul (ZMod.stdAddChar (N := p)) x (-x)
  rw [add_neg_cancel, AddChar.map_zero_eq_one, h, zero_mul] at h1
  exact one_ne_zero h1

private lemma zmod_complex_eq_zero_lem_2 (b : ZMod p) :
    ∑ x : ZMod p, (ZMod.stdAddChar (x * b) : ℂ) = if b = 0 then (p : ℂ) else 0 := by
  rw [AddChar.sum_mulShift b (ZMod.isPrimitive_stdAddChar p)]
  simp [ZMod.card]

private lemma zmod_complex_eq_zero_lem_4 (a b : ZMod p) :
    ∑ v : Fin 2 → ZMod p, (ZMod.stdAddChar (v 0 * a + v 1 * b) : ℂ) =
      if a = 0 ∧ b = 0 then (p : ℂ) ^ 2 else 0 := by
  rw [← (finTwoArrowEquiv (ZMod p)).symm.sum_comp, Fintype.sum_prod_type]
  simp only [finTwoArrowEquiv_symm_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    AddChar.map_add_eq_mul]
  rw [← Finset.sum_mul_sum, zmod_complex_eq_zero_lem_2, zmod_complex_eq_zero_lem_2]
  split_ifs <;> simp_all [sq]

private def zmodDef_47 : (Fin 2 → ZMod p) × (Fin 2 → ZMod p) ≃ matrixZmodDef_42 p where
  toFun x := !![x.1 0, x.2 0; x.1 1, x.2 1]
  invFun Z := (fun i => Z i 0, fun i => Z i 1)
  left_inv x := by
    rcases x with ⟨u, w⟩
    refine Prod.ext ?_ ?_ <;> funext i <;> fin_cases i <;> rfl
  right_inv Z := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl

private lemma aux_eq_lem_6163 (g h : SL(2, ℤ)) :
    (g * h).1.map ((↑) : ℤ → ZMod p) = g.1.map ((↑) : ℤ → ZMod p) * h.1.map ((↑) : ℤ → ZMod p) := by
  have := Matrix.map_mul (f := Int.castRingHom (ZMod p)) (L := g.1) (M := h.1)
  simpa using this

private lemma zmod_complex_eq_lem (τ : ℍ) (n : ℕ) :
    qParam p (((-1 : ℝ) +ᵥ τ : ℍ) : ℂ) ^ n = qParam p τ ^ n * ZMod.stdAddChar (-(n : ZMod p)) := by
  have h : (-(n : ZMod p)) = ((-(n : ℤ) : ℤ) : ZMod p) := by push_cast; ring
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [h, ZMod.stdAddChar_coe, UpperHalfPlane.coe_vadd, qParam, qParam, ← Complex.exp_nat_mul,
    ← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1
  push_cast
  field_simp
  ring

private lemma AuxNs5506.det_zmod_eq_lem_8 (H : AuxNs5506 t N₀ m₀ c F) (hψ : ψ.AuxStruct101 t)
    (X : matrixZmodDef_42 p) (τ : ℍ) :
    F ψ X ((-1 : ℝ) +ᵥ τ) = ZMod.stdAddChar X.det * F ψ X τ := by
  obtain ⟨aux_sym_4200, -, -, -, hcong, -⟩ := H.2.2 ψ hψ
  have key : ∀ k : ℕ, (c ψ ((k : ℤ) - m₀) X : ℂ) * qParam p (((-1 : ℝ) +ᵥ τ : ℍ) : ℂ) ^ k =
      ZMod.stdAddChar (X.det - (m₀ : ZMod p)) * ((c ψ ((k : ℤ) - m₀) X : ℂ) * qParam p τ ^ k) := by
    intro k
    rw [zmod_complex_eq_lem]
    by_cases hc : c ψ ((k : ℤ) - m₀) X = 0
    · simp [hc]
    · have hk : (((k : ℤ) - m₀ : ℤ) : ZMod p) = -X.det := by
        by_contra h
        exact hc (hcong _ _ h)
      have e : -(k : ZMod p) = X.det - (m₀ : ZMod p) := by
        push_cast at hk
        linear_combination -hk
      rw [e]
      ring
  have h3 : qParam p (((-1 : ℝ) +ᵥ τ : ℍ) : ℂ) ^ m₀ * F ψ X ((-1 : ℝ) +ᵥ τ) =
      ZMod.stdAddChar (X.det - (m₀ : ZMod p)) * (qParam p τ ^ m₀ * F ψ X τ) := by
    refine ((aux_sym_4200 X).2 ((-1 : ℝ) +ᵥ τ)).unique ?_
    convert ((aux_sym_4200 X).2 τ).mul_left (ZMod.stdAddChar (X.det - (m₀ : ZMod p))) using 1
    funext k
    exact key k
  rw [zmod_complex_eq_lem, sub_eq_add_neg, AddChar.map_add_eq_mul] at h3
  have hq : qParam p τ ^ m₀ ≠ 0 := pow_ne_zero _ (qParam_ne_zero _)
  apply mul_left_cancel₀ (mul_ne_zero hq (zmod_complex_ne_zero_lem (-(m₀ : ZMod p))))
  linear_combination h3

private lemma AuxNs5506.zmod_lem_111 (H : AuxNs5506 t N₀ m₀ c F) (hψ : ψ.AuxStruct101 t)
    (Y : matrixZmodDef_42 p) (τ : ℍ) :
    zmodComplexSumDef_6 F ψ (Y * ModularGroup.T.1.map ((↑) : ℤ → ZMod p)) (ModularGroup.T⁻¹ • τ) =
      zmodComplexSumDef_6 F ψ Y τ := by
  have hτ : ModularGroup.T⁻¹ • τ = ((-1 : ℝ) +ᵥ τ) := by
    rw [← _root_.zpow_neg_one, UpperHalfPlane.modular_T_zpow_smul]
    norm_num
  have hT : Y * ModularGroup.T.1.map ((↑) : ℤ → ZMod p) =
      !![Y 0 0, Y 0 0 + Y 0 1; Y 1 0, Y 1 0 + Y 1 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ModularGroup.coe_T, Matrix.mul_apply, Fin.sum_univ_two]
  rw [hτ, hT]
  unfold zmodComplexSumDef_6
  congr 1
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one]
  rw [H.det_zmod_eq_lem_8 hψ, mul_comm (ZMod.stdAddChar _ : ℂ), mul_assoc, ← AddChar.map_add_eq_mul]
  congr 2
  rw [Matrix.det_fin_two_of]
  ring

private lemma AuxNs5506.zmod_lem_93 (H : AuxNs5506 t N₀ m₀ c F) (hψ : ψ.AuxStruct101 t)
    (Y : matrixZmodDef_42 p) (τ : ℍ) :
    zmodComplexSumDef_6 F ψ (Y * (ModularGroup.S⁻¹).1.map ((↑) : ℤ → ZMod p)) (ModularGroup.S⁻¹⁻¹ • τ) =
      zmodComplexSumDef_6 F ψ Y τ := by
  obtain ⟨-, hinv, -⟩ := H.2.2 ψ hψ
  have hS : Y * (ModularGroup.S⁻¹).1.map ((↑) : ℤ → ZMod p) =
      !![-Y 0 1, Y 0 0; -Y 1 1, Y 1 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.SpecialLinearGroup.coe_inv, ModularGroup.coe_S, Matrix.adjugate_fin_two,
        Matrix.mul_apply, Fin.sum_univ_two]
  rw [inv_inv, hS]
  unfold zmodComplexSumDef_6
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one, hinv]
  congr 1
  simp_rw [mul_assoc ((p : ℂ) ^ 2)⁻¹, Finset.sum_mul, ← Finset.mul_sum]
  rw [Finset.sum_comm, ← (zmodDef_47 (p := p)).sum_comp, Fintype.sum_prod_type]
  have key : ∀ (a b a' b' : ZMod p) (z : ℂ), a + b = a' + b' →
      (ZMod.stdAddChar a : ℂ) * z * ZMod.stdAddChar b =
        ZMod.stdAddChar a' * z * ZMod.stdAddChar b' := by
    intro a b a' b' z h
    rw [mul_right_comm, ← AddChar.map_add_eq_mul, h, AddChar.map_add_eq_mul]
    ring
  have e : ∀ u w v : Fin 2 → ZMod p,
      (ZMod.stdAddChar (matrixTraceZmodDef_2 !![-Y 0 1, v 0; -Y 1 1, v 1] (zmodDef_47 (u, w))) : ℂ) *
          F ψ (zmodDef_47 (u, w)) τ * ZMod.stdAddChar (v 0 * Y 1 0 - v 1 * Y 0 0) =
        ZMod.stdAddChar (w 0 * Y 1 1 - w 1 * Y 0 1) * F ψ (zmodDef_47 (u, w)) τ *
          ZMod.stdAddChar (v 0 * (Y 1 0 - u 1) + v 1 * (u 0 - Y 0 0)) := by
    intro u w v
    refine key _ _ _ _ _ ?_
    simp [matrixTraceZmodDef_2, zmodDef_47, Matrix.adjugate_fin_two, Matrix.trace_fin_two]
    ring
  have hc : ∀ u : Fin 2 → ZMod p, (Y 1 0 - u 1 = 0 ∧ u 0 - Y 0 0 = 0) ↔ u = ![Y 0 0, Y 1 0] := by
    intro u
    constructor
    · rintro ⟨h1, h2⟩
      funext i
      fin_cases i
      · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
        linear_combination h2
      · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        linear_combination -h1
    · rintro rfl
      simp
  simp_rw [e, ← Finset.mul_sum, zmod_complex_eq_zero_lem_4, hc]
  rw [Finset.sum_comm]
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hcol : zmodDef_47 (![Y 0 0, Y 1 0], w) = !![Y 0 0, w 0; Y 1 0, w 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [hcol]
  field_simp

private lemma zmod_eq_lem_45 (g : SL(2, ℤ))
    (h : ∀ Y τ,
      zmodComplexSumDef_6 F ψ (Y * g.1.map ((↑) : ℤ → ZMod p)) (g⁻¹ • τ) = zmodComplexSumDef_6 F ψ Y τ)
    (Y : matrixZmodDef_42 p) (τ : ℍ) :
    zmodComplexSumDef_6 F ψ (Y * (g⁻¹).1.map ((↑) : ℤ → ZMod p)) (g⁻¹⁻¹ • τ) = zmodComplexSumDef_6 F ψ Y τ := by
  rw [inv_inv, ← h (Y * (g⁻¹).1.map ((↑) : ℤ → ZMod p)) (g • τ), mul_assoc, ← aux_eq_lem_6163,
    inv_mul_cancel, inv_smul_smul]
  simp


theorem AuxNs5506.zmod_eq_lem_76 (H : AuxNs5506 t N₀ m₀ c F) (hψ : ψ.AuxStruct101 t)
    (g : SL(2, ℤ)) (Y : matrixZmodDef_42 p) (τ : ℍ) :
    zmodComplexSumDef_6 F ψ (Y * g.1.map ((↑) : ℤ → ZMod p)) (g⁻¹ • τ) = zmodComplexSumDef_6 F ψ Y τ := by
  have hg : g ∈ Subgroup.closure {ModularGroup.S, ModularGroup.T} := by
    simp [_root_.SpecialLinearGroup.SL2Z_generators]
  revert Y τ
  induction hg using Subgroup.closure_induction with
  | one => intro Y τ; simp
  | mem g hg =>
    rcases hg with rfl | rfl
    · simpa using zmod_eq_lem_45 _ (H.zmod_lem_93 hψ)
    · exact H.zmod_lem_111 hψ
  | mul g h _ _ aux_sym_6690 ih =>
    intro Y τ
    rw [aux_eq_lem_6163, ← mul_assoc, _root_.mul_inv_rev, mul_smul, ih, aux_sym_6690]
  | inv g _ aux_sym_6690 => exact zmod_eq_lem_45 g aux_sym_6690

end AuxNs3512.E
