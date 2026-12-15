module
public import Proofs.AbelianHeights.ConvexMeasureNs62Abs238
import Proofs.CoreArithmetic.CorollariesCoreArithmeticEqPart40
import Proofs.PolynomialRings.CorollariesPolynomialRings430
import Proofs.CoreArithmetic.CorollariesZmodPrime32

@[expose] public section

namespace Corollaries.ConvexMeasureNs62

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups

variable {p : ℕ} [Fact p.Prime]

private theorem zmod_eq_of_prime_lem_34 : IsPrimitiveRoot (zmodDef_408 p) p := by
  have deriv_coeff_nat_deg_le_lem_6 : ∀ l : ℕ, (ZMod.stdAddChar (1 : ZMod p) : ℂ) ^ l = ZMod.stdAddChar (l : ZMod p) := by
    intro l
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one]
  show IsPrimitiveRoot (ZMod.stdAddChar (1 : ZMod p) : ℂ) p
  rw [IsPrimitiveRoot.iff_def]
  refine ⟨by rw [deriv_coeff_nat_deg_le_lem_6, ZMod.natCast_self, AddChar.map_zero_eq_one], fun l hl => ?_⟩
  rw [deriv_coeff_nat_deg_le_lem_6, ← AddChar.map_zero_eq_one (ZMod.stdAddChar (N := p)),
    ZMod.injective_stdAddChar.eq_iff] at hl
  exact (ZMod.natCast_eq_zero_iff l p).1 hl

private theorem zmod_ne_zero_lem_80 (σ : ℂ ≃+* ℂ) :
    ∃ c : ZMod p, c ≠ 0 ∧ σ (zmodDef_408 p) = zmodDef_408 p ^ c.val := by
  have hζ : IsPrimitiveRoot (zmodDef_408 p) p := zmod_eq_of_prime_lem_34
  have hξ : IsPrimitiveRoot (σ (zmodDef_408 p)) p := hζ.map_of_injective σ.injective
  obtain ⟨i, hi, hk⟩ := hζ.eq_pow_of_pow_eq_one hξ.pow_eq_one
  refine ⟨i, fun h0 => ?_, ?_⟩
  · rw [ZMod.natCast_eq_zero_iff] at h0
    obtain rfl : i = 0 := Nat.eq_zero_of_dvd_of_lt h0 hi
    rw [pow_zero] at hk
    have h1 : zmodDef_408 p = 1 := σ.injective (by rw [map_one]; exact hk.symm)
    exact hζ.ne_one (Fact.out : p.Prime).one_lt h1
  · rw [ZMod.val_natCast, Nat.mod_eq_of_lt hi, hk]

private theorem det_eq_of_matrix_lem_46 (g : SL(2, ℤ)) : (g.1.map ((↑) : ℤ → ZMod p)).det = 1 := by
  have h := (Int.castRingHom (ZMod p)).map_det g.1
  rw [g.2, map_one] at h
  exact h.symm

private theorem matrix_linear_eq_of_matrix_lem_536 (g h : SL(2, ℤ)) :
    (g * h).1.map ((↑) : ℤ → ZMod p) = g.1.map ((↑) : ℤ → ZMod p) * h.1.map ((↑) : ℤ → ZMod p) := by
  rw [Matrix.SpecialLinearGroup.coe_mul]
  exact Matrix.map_mul (f := Int.castRingHom (ZMod p))

private theorem zmod_ne_zero_lem_92 (g : SL(2, ℤ)) {v : Fin 2 → ZMod p} (core_arithmetic_eq_lem_15176 : v ≠ 0) :
    (g.1.map ((↑) : ℤ → ZMod p)).mulVec v ≠ 0 := by
  intro h
  apply core_arithmetic_eq_lem_15176
  calc v = ((g.1.map ((↑) : ℤ → ZMod p)).adjugate * g.1.map ((↑) : ℤ → ZMod p)).mulVec v := by
        rw [Matrix.adjugate_mul, det_eq_of_matrix_lem_46, one_smul, Matrix.one_mulVec]
    _ = 0 := by rw [← Matrix.mulVec_mulVec, h, Matrix.mulVec_zero]

private theorem matrix_zmod_eq_lem_54 (c : ZMod p) (v : Fin 2 → ZMod p) :
    (!![c, 0; 0, 1] : Matrix (Fin 2) (Fin 2) (ZMod p)).mulVec v = ![c * v 0, v 1] := by
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private theorem exp_prime_abs_ne_zero_lem {c : ZMod p} (hc : c ≠ 0) {v : Fin 2 → ZMod p} (core_arithmetic_eq_lem_15176 : v ≠ 0) :
    ![c * v 0, v 1] ≠ 0 := by
  intro h
  apply core_arithmetic_eq_lem_15176
  ext i
  fin_cases i
  · simpa [hc] using congrFun h 0
  · simpa using congrFun h 1

@[ext]
private structure ZmodStruct42 (p : ℕ) where
  v : Fin 2 → ZMod p
  ne : v ≠ 0
  k : Fin 3

private instance ZmodStruct42.val_fld : Finite (ZmodStruct42 p) :=
  Finite.of_injective (fun a : ZmodStruct42 p => (a.v, a.k)) fun a b h => by
    simp only [Prod.mk.injEq] at h
    exact ZmodStruct42.ext h.1 h.2

private noncomputable instance ZmodStruct42.val_fld_820 : MulAction SL(2, ℤ) (ZmodStruct42 p) where
  smul g a := ⟨(g.1.map ((↑) : ℤ → ZMod p)).mulVec a.v, zmod_ne_zero_lem_92 g a.ne, a.k⟩
  one_smul a := by
    refine ZmodStruct42.ext ?_ rfl
    change ((1 : SL(2, ℤ)).1.map ((↑) : ℤ → ZMod p)).mulVec a.v = a.v
    simp
  mul_smul g h a := by
    refine ZmodStruct42.ext ?_ rfl
    change ((g * h).1.map ((↑) : ℤ → ZMod p)).mulVec a.v =
      (g.1.map ((↑) : ℤ → ZMod p)).mulVec ((h.1.map ((↑) : ℤ → ZMod p)).mulVec a.v)
    rw [Matrix.mulVec_mulVec, matrix_linear_eq_of_matrix_lem_536]

private noncomputable def zmodDef_128 (a : ZmodStruct42 p) (τ : ℍ) : ℂ :=
  (abelianHeightsDef_274 a.k p : ℂ) * absZmodDef_24 a.k p a.v τ

private noncomputable def zmodDef_198 {c : ZMod p} (hc : c ≠ 0) : ZmodStruct42 p ≃ ZmodStruct42 p where
  toFun a := ⟨![c * a.v 0, a.v 1], exp_prime_abs_ne_zero_lem hc a.ne, a.k⟩
  invFun a := ⟨![c⁻¹ * a.v 0, a.v 1], exp_prime_abs_ne_zero_lem (inv_ne_zero hc) a.ne, a.k⟩
  left_inv a := ZmodStruct42.ext (funext fun i => by fin_cases i <;> simp [hc]) rfl
  right_inv a := ZmodStruct42.ext (funext fun i => by fin_cases i <;> simp [hc]) rfl

theorem matrix_zmod_prop_lem_2 (σ : ℂ ≃+* ℂ) (τ₁ τ₂ : ℍ) (h : σ (discrMatrixDef τ₁) = discrMatrixDef τ₂) :
    ∃ S : Matrix (Fin 2) (Fin 2) (ZMod p), AbelianHeightsNs176 σ τ₁ τ₂ S := by
  classical
  obtain ⟨-, -, -, -, h_le_hyp_14504, -⟩ := core_arithmetic_eq_lem_20694
  obtain ⟨-, h_eq_hyp_7568, h_computable_hyp_72, h_eq_hyp_8870, -⟩ := core_arithmetic_prop_lem_1950
  obtain ⟨c, hc0, hc⟩ := zmod_ne_zero_lem_80 (p := p) σ
  let s : (⊤ : Subfield ℂ) →+* ℂ := σ.toRingHom.comp (⊤ : Subfield ℂ).subtype
  obtain ⟨h_ne_zero_hyp_766, h_cont_hyp_160⟩ := core_arithmetic_mem_of_prime_lem (p := p) ⊤ (fun _ _ => trivial) s
  choose β hβ h_le_hyp_5088 using fun a : ZmodStruct42 p => h_computable_hyp_72 a.k p a.v a.ne
  let β' : ZmodStruct42 p → ℕ → matrixZmodPrimeDef p := fun a n => ⟨β a n, hβ a n⟩
  have hf : ∀ a, CoreArithmeticNs3652 p p (zmodDef_128 a) fun n => (β' a n : ℂ) := h_le_hyp_5088
  have hinv : ∀ (g : SL(2, ℤ)) (a : ZmodStruct42 p) τ, zmodDef_128 (g • a) (g • τ) = zmodDef_128 a τ := by
    intro g a τ
    change (abelianHeightsDef_274 a.k p : ℂ) *
        absZmodDef_24 a.k p ((g.1.map ((↑) : ℤ → ZMod p)).mulVec a.v) (g • τ) = _
    rw [h_eq_hyp_7568]
    rfl
  have hl : ∀ a n, h_ne_zero_hyp_766 (β' a n) = β' (zmodDef_198 hc0 a) n := by
    intro a n
    apply Subtype.ext
    rw [← h_cont_hyp_160 _ (hβ a n)]
    exact h_eq_hyp_8870 a.k p a.v c σ (β a) (β (zmodDef_198 hc0 a)) a.ne hc0 hc (h_le_hyp_5088 a)
      (h_le_hyp_5088 (zmodDef_198 hc0 a)) n
  obtain ⟨g, hg⟩ := polynomial_rings_prop_of_prime_lem_24 core_arithmetic_eq_lem_4080 h_le_hyp_14504 zmodDef_128 β' p hf hinv h_ne_zero_hyp_766
    (zmodDef_198 hc0) hl ⊤ (fun _ _ => trivial) s h_cont_hyp_160 τ₁ τ₂ (fun _ => trivial) trivial h.symm
  let gi := (g⁻¹).1.map ((↑) : ℤ → ZMod p)
  refine ⟨!![c, 0; 0, 1] * gi, ?_, fun k w => ?_⟩
  · rw [det_mul, det_eq_of_matrix_lem_46, mul_one, Matrix.det_fin_two_of, mul_one, mul_zero, sub_zero]
    exact hc
  by_cases hw : w = 0
  · subst hw
    rw [Matrix.mulVec_zero, matrix_zmod_eq_zero_lem_14, matrix_zmod_eq_zero_lem_14, map_zero]
  have core_arithmetic_eq_lem_15176 : gi.mulVec w ≠ 0 := zmod_ne_zero_lem_92 g⁻¹ hw
  have h_step_hyp_15664 : (g.1.map ((↑) : ℤ → ZMod p)).mulVec (gi.mulVec w) = w := by
    rw [Matrix.mulVec_mulVec, ← matrix_linear_eq_of_matrix_lem_536, mul_inv_cancel]
    simp
  have h1 : σ ((abelianHeightsDef_274 k p : ℂ) *
      absZmodDef_24 k p ((g.1.map ((↑) : ℤ → ZMod p)).mulVec (gi.mulVec w)) τ₁) =
      (abelianHeightsDef_274 k p : ℂ) * absZmodDef_24 k p ![c * gi.mulVec w 0, gi.mulVec w 1] τ₂ :=
    hg ⟨gi.mulVec w, core_arithmetic_eq_lem_15176, k⟩
  rw [map_mul, map_natCast, h_step_hyp_15664] at h1
  have hM : (abelianHeightsDef_274 k p : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.2 (pow_ne_zero _ (mul_ne_zero (by norm_num) (Fact.out : p.Prime).ne_zero))
  rw [← Matrix.mulVec_mulVec, matrix_zmod_eq_lem_54]
  exact mul_left_cancel₀ hM h1

end Corollaries.ConvexMeasureNs62
