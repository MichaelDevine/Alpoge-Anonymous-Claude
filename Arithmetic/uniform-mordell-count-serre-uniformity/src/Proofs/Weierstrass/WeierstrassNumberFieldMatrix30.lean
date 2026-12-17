module
public import Proofs.Weierstrass.WeierstrassNumberFieldMatrix31

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups ModularForm

variable {p : ℕ}

private def zmodDef_102 (u v : Fin 2 → ZMod p) : ZMod p := u 0 * v 1 - u 1 * v 0

private theorem eq_of_zmod_lem_335 (u v : Fin 2 → ZMod p) (g : SL(2, ZMod p)) :
    zmodDef_102 (u ᵥ* g.1) (v ᵥ* g.1) = zmodDef_102 u v := by
  have hg : g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 = 1 := by
    have := g.2
    rwa [Matrix.det_fin_two] at this
  simp only [zmodDef_102, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  linear_combination (u 0 * v 1 - u 1 * v 0) * hg

private theorem eq_of_matrix_zmod_lem_13 [Fact p.Prime] {a b : Fin 2 → ZMod p}
    (hd : zmodDef_102 a b ≠ 0) {X Y : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (ha : a ᵥ* X = a ᵥ* Y) (hb : b ᵥ* X = b ᵥ* Y) : X = Y := by
  have ha0 := congrFun ha 0
  have aux_sym_4153 := congrFun ha 1
  have aux_sym_989 := congrFun hb 0
  have hb1 := congrFun hb 1
  simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two] at ha0 aux_sym_4153 aux_sym_989 hb1
  simp only [zmodDef_102] at hd
  ext i j
  fin_cases i <;> fin_cases j
  · have h : (a 0 * b 1 - a 1 * b 0) * (X 0 0 - Y 0 0) = 0 := by
      linear_combination b 1 * ha0 - a 1 * aux_sym_989
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hd)
  · have h : (a 0 * b 1 - a 1 * b 0) * (X 0 1 - Y 0 1) = 0 := by
      linear_combination b 1 * aux_sym_4153 - a 1 * hb1
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hd)
  · have h : (a 0 * b 1 - a 1 * b 0) * (X 1 0 - Y 1 0) = 0 := by
      linear_combination a 0 * aux_sym_989 - b 0 * ha0
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hd)
  · have h : (a 0 * b 1 - a 1 * b 0) * (X 1 1 - Y 1 1) = 0 := by
      linear_combination a 0 * hb1 - b 0 * aux_sym_4153
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hd)

private noncomputable def matrixDef_138 (a b : Fin 2 → ZMod p) : Matrix (Fin 2) (Fin 2) (ZMod p) :=
  (zmodDef_102 a b)⁻¹ • !![a 0 * b 1 + a 1 * b 0, 2 * a 1 * b 1; -2 * a 0 * b 0,
    -(a 1 * b 0 + a 0 * b 1)]

private theorem eq_of_zmod_prime_lem [Fact p.Prime] {a b : Fin 2 → ZMod p}
    (hd : zmodDef_102 a b ≠ 0) : a ᵥ* matrixDef_138 a b = a := by
  have key := mul_inv_cancel₀ hd
  simp only [zmodDef_102] at key
  ext i
  fin_cases i
  · simp [matrixDef_138, zmodDef_102, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
    linear_combination a 0 * key
  · simp [matrixDef_138, zmodDef_102, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
    linear_combination a 1 * key

private theorem eq_of_zmod_prime_lem_3 [Fact p.Prime] {a b : Fin 2 → ZMod p}
    (hd : zmodDef_102 a b ≠ 0) : b ᵥ* matrixDef_138 a b = -b := by
  have key := mul_inv_cancel₀ hd
  simp only [zmodDef_102] at key
  ext i
  fin_cases i
  · simp [matrixDef_138, zmodDef_102, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
    linear_combination (-b 0) * key
  · simp [matrixDef_138, zmodDef_102, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
    linear_combination (-b 1) * key

private def matrixSubgroupZmodDef_7 (J : Matrix (Fin 2) (Fin 2) (ZMod p)) : Subgroup SL(2, ZMod p) where
  carrier := {g | g.1 * J = J * g.1 ∨ g.1 * J = -(J * g.1)}
  one_mem' := by simp
  mul_mem' := by
    intro g h hg hh
    simp only [Set.mem_ofPred_eq, Matrix.SpecialLinearGroup.coe_mul] at hg hh ⊢
    rcases hg with hg | hg <;> rcases hh with hh | hh
    · left
      rw [Matrix.mul_assoc, hh, ← Matrix.mul_assoc, hg, Matrix.mul_assoc]
    · right
      rw [Matrix.mul_assoc, hh, Matrix.mul_neg, ← Matrix.mul_assoc, hg, Matrix.mul_assoc]
    · right
      rw [Matrix.mul_assoc, hh, ← Matrix.mul_assoc, hg, Matrix.neg_mul, Matrix.mul_assoc]
    · left
      rw [Matrix.mul_assoc, hh, Matrix.mul_neg, ← Matrix.mul_assoc, hg, Matrix.neg_mul, neg_neg,
        Matrix.mul_assoc]
  inv_mem' := by
    intro g hg
    have h1 : (g⁻¹).1 * g.1 = 1 := by
      rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]
    have h2 : g.1 * (g⁻¹).1 = 1 := by
      rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one]
    simp only [Set.mem_ofPred_eq] at hg ⊢
    rcases hg with hg | hg
    · left
      calc (g⁻¹).1 * J = (g⁻¹).1 * J * (g.1 * (g⁻¹).1) := by rw [h2, Matrix.mul_one]
        _ = (g⁻¹).1 * (J * g.1) * (g⁻¹).1 := by simp only [Matrix.mul_assoc]
        _ = (g⁻¹).1 * (g.1 * J) * (g⁻¹).1 := by rw [hg]
        _ = J * (g⁻¹).1 := by rw [← Matrix.mul_assoc, h1, Matrix.one_mul]
    · right
      have hg' : J * g.1 = -(g.1 * J) := by rw [hg, neg_neg]
      calc (g⁻¹).1 * J = (g⁻¹).1 * J * (g.1 * (g⁻¹).1) := by rw [h2, Matrix.mul_one]
        _ = (g⁻¹).1 * (J * g.1) * (g⁻¹).1 := by simp only [Matrix.mul_assoc]
        _ = (g⁻¹).1 * -(g.1 * J) * (g⁻¹).1 := by rw [hg']
        _ = -(J * (g⁻¹).1) := by
          rw [Matrix.mul_neg, Matrix.neg_mul, ← Matrix.mul_assoc, h1, Matrix.one_mul]

open Classical in
private theorem eq_of_matrix_zmod_lem_97 [Fact p.Prime]
    (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ) (J : Matrix (Fin 2) (Fin 2) (ZMod p))
    (φ : (Fin 3 → ZMod p) → ℂ) : matrixSubgroupZmodDef_5 ρ (matrixSubgroupZmodDef_7 J) φ = matrixZmodComplexDef_8 ρ J φ := by
  unfold matrixSubgroupZmodDef_5 matrixZmodComplexDef_8 matrixZmodFinsetDef_7
  congr 1
  ext g
  simp [matrixSubgroupZmodDef_7]

section auxDef_12235

variable {F : Type} [Field F] [NumberField F] {W : WeierstrassCurve F} [Fact p.Prime]

open Classical in
private theorem aux_lem_3207 {e : (Fin 2 → ZMod p) →+ auxDef_4766 W}
    {T : Fin 2 → auxDef_4766 W} (he : weierstrassZmodDef_3 W p e) (hT : weierstrassNumberFieldDef_8 W p T) :
    ∃ a b : Fin 2 → ZMod p, e a = T 0 ∧ e b = T 1 ∧ a ≠ 0 ∧ b ≠ 0 ∧ zmodDef_102 a b ≠ 0 := by
  obtain ⟨h_step_26621, hind, -⟩ := hT
  have hp1 : p ≠ 1 := (Fact.out : p.Prime).ne_one
  have hmem : ∀ i, T i ∈ e.range := fun i =>
    he.2 _ (by rw [← h_step_26621 i]; exact addOrderOf_nsmul_eq_zero _)
  obtain ⟨a, ha⟩ := hmem 0
  obtain ⟨b, hb⟩ := hmem 1
  have aux_sym_8036 : ∀ i, T i ≠ 0 := fun i h => hp1 (by rw [← h_step_26621 i, h, addOrderOf_zero])
  refine ⟨a, b, ha, hb, ?_, ?_, ?_⟩
  · rintro rfl
    exact aux_sym_8036 0 (by rw [← ha, map_zero])
  · rintro rfl
    exact aux_sym_8036 1 (by rw [← hb, map_zero])
  · intro hd
    apply hind
    have ha0 : a ≠ 0 := by
      rintro rfl
      exact aux_sym_8036 0 (by rw [← ha, map_zero])
    obtain ⟨m, hm⟩ : ∃ m : ZMod p, b = m • a := by
      by_cases h0 : a 0 = 0
      · have h1 : a 1 ≠ 0 := by
          intro h1
          apply ha0
          ext i
          fin_cases i
          · exact h0
          · exact h1
        refine ⟨b 1 / a 1, ?_⟩
        have aux_sym_989 : b 0 = 0 := by
          simp only [zmodDef_102, h0, zero_mul, zero_sub, neg_eq_zero, mul_eq_zero] at hd
          exact hd.resolve_left h1
        ext i
        fin_cases i
        · simp [aux_sym_989, h0]
        · simp [div_mul_cancel₀ _ h1]
      · refine ⟨b 0 / a 0, ?_⟩
        ext i
        fin_cases i
        · simp [div_mul_cancel₀ _ h0]
        · have : b 1 * a 0 = a 1 * b 0 := by
            simp only [zmodDef_102] at hd
            linear_combination hd
          simp only [Fin.mk_one, Fin.isValue, Pi.smul_apply, smul_eq_mul]
          field_simp
          linear_combination this
    rw [← hb, ← ha, hm, ← ZMod.natCast_zmod_val m, Nat.cast_smul_eq_nsmul, map_nsmul]
    exact AddSubgroup.nsmul_mem _ (AddSubgroup.mem_zmultiples _) _

open Classical in
private theorem mem_of_alg_hom_zmod_lem_2 {e : (Fin 2 → ZMod p) →+ auxDef_4766 W}
    {T : Fin 2 → auxDef_4766 W} (he : weierstrassZmodDef_3 W p e) (hT : weierstrassNumberFieldDef_8 W p T)
    {a b : Fin 2 → ZMod p} (ha : e a = T 0) (hb : e b = T 1) (hd : zmodDef_102 a b ≠ 0)
    (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (g : SL(2, ZMod p))
    (hσ : ∀ v, aux_sym_5431 W σ (e v) = e (v ᵥ* g.1)) : g ∈ matrixSubgroupZmodDef_7 (matrixDef_138 a b) := by
  have aux_sym_10077 : ∀ (i : Fin 2) (u : Fin 2 → ZMod p), e u = T i →
      ∃ (j : Fin 2) (z : ℤ), u ᵥ* g.1 = z • ![a, b] j := by
    intro i u hu
    obtain ⟨j, hj⟩ := hT.2.2 σ i
    obtain ⟨z, hz⟩ := AddSubgroup.mem_zmultiples_iff.mp hj
    refine ⟨j, z, he.1 ?_⟩
    rw [← hσ, hu, ← hz, map_zsmul]
    congr 1
    fin_cases j
    · simpa using ha.symm
    · simpa using hb.symm
  obtain ⟨j, z, hz⟩ := aux_sym_10077 0 a ha
  obtain ⟨j', z', hz'⟩ := aux_sym_10077 1 b hb
  have h_step_9400 := eq_of_zmod_lem_335 a b g
  have h_step_6214 := eq_of_zmod_prime_lem hd
  have h_step_29992 := eq_of_zmod_prime_lem_3 hd
  change _ ∨ _
  fin_cases j <;> fin_cases j' <;>
    simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Fin.mk_one, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at hz hz' <;>
    rw [← Int.cast_smul_eq_zsmul (ZMod p)] at hz hz'
  · exfalso
    apply hd
    rw [← h_step_9400, hz, hz']
    simp only [zmodDef_102, Pi.smul_apply, smul_eq_mul]
    ring
  · left
    apply eq_of_matrix_zmod_lem_13 hd
    · rw [← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul, h_step_6214, hz, Matrix.smul_vecMul, h_step_6214]
    · rw [← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul, h_step_29992, hz', Matrix.smul_vecMul, h_step_29992,
        Matrix.neg_vecMul, hz', smul_neg]
  · right
    apply eq_of_matrix_zmod_lem_13 hd
    · rw [Matrix.vecMul_neg, ← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul, hz,
        Matrix.smul_vecMul, h_step_29992, h_step_6214, hz, smul_neg]
    · rw [Matrix.vecMul_neg, ← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul, hz',
        Matrix.smul_vecMul, h_step_6214, h_step_29992, Matrix.neg_vecMul, hz', neg_neg]
  · exfalso
    apply hd
    rw [← h_step_9400, hz, hz']
    simp only [zmodDef_102, Pi.smul_apply, smul_eq_mul]
    ring

end auxDef_12235

private def auxDef_2559 (k : ℕ) : ℕ := 2 ^ 2 ^ k

private theorem aux_eq_lem_11398 : auxDef_5059 = auxDef_2559 160 := rfl

private theorem aux_le_lem_7055 (k : ℕ) (hk : 20 ≤ k) : 2 ^ 2 ^ 20 ≤ auxDef_2559 k := by
  unfold auxDef_2559
  exact Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) hk)

private theorem aux_le_lem_3180 (h : auxDef_5059 ≤ p) : 2 ^ 2 ^ 20 ≤ p := by
  rw [aux_eq_lem_11398] at h
  exact (aux_le_lem_7055 160 (by norm_num)).trans h

open Classical in
public theorem aux_lem_13496 : auxDef_7312 := by
  intro h_step_24456 hS F _ _ W p n s k _ κ ρ T hΔ hp hType h_step_54171 h_step_32577 hT
  have h_step_34892 : 2 ^ 2 ^ 20 ≤ p := aux_le_lem_3180 hp
  have h5 : (2 : ℕ) ^ 5 ≤ 2 ^ 2 ^ 20 :=
    Nat.pow_le_pow_right (by norm_num) (by norm_num)
  have h_step_41701 : 20 ≤ p := ((by norm_num : (20 : ℕ) ≤ 2 ^ 5).trans h5).trans h_step_34892
  refine or_iff_not_imp_right.mpr fun hz => ?_
  push Not at hz
  obtain ⟨ι, τ, μ, aux_sym_3024, aux_sym_8036⟩ := hz
  obtain ⟨e, f, ζ, he, hf, hζ, hσ, h_step_28292⟩ :=
    h_step_24456 F W p n s k κ ρ ι τ μ hΔ h_step_41701 hType h_step_54171 h_step_32577 aux_sym_3024
  obtain ⟨a, b, ha, hb, ha0, aux_sym_989, hd⟩ := aux_lem_3207 he hT
  have hsum : matrixZmodComplexDef_8 ρ (matrixDef_138 a b) (aux_sym_5297 κ τ) ≠ 0 := by
    refine aux_sym_8036 (matrixDef_138 a b) a b 1 one_ne_zero ha0 aux_sym_989 ?_ ?_ ?_ ?_
    · simpa using eq_of_zmod_prime_lem hd
    · simpa using eq_of_zmod_prime_lem_3 hd
    · rw [← ha]
      exact h_step_28292 a ha0
    · rw [← hb]
      exact h_step_28292 b aux_sym_989
  obtain ⟨x, hx⟩ := Function.ne_iff.mp hsum
  rw [Pi.zero_apply] at hx
  exact hS F W p n s k κ ρ ι τ μ e f ζ (matrixSubgroupZmodDef_7 (matrixDef_138 a b)) x hΔ hp hType h_step_54171
    h_step_32577 aux_sym_3024 he hf hζ hσ (mem_of_alg_hom_zmod_lem_2 he hT ha hb hd)
    (by rwa [eq_of_matrix_zmod_lem_97])

end AuxNs3019
