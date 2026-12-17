module
public import Proofs.Weierstrass.WeierstrassGaloisNumberField2
import Proofs.General.AuxLemmas1051
import Proofs.MvPolynomial.MvpolyPolyMatrix107
import Proofs.Matrix.MatrixRingHomSubring2

@[expose] public section

namespace AuxNs3019.AuxNs273

open aux_sym_4157 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups

variable {p : ℕ} [Fact p.Prime]

private theorem aux_lem_12179 : IsPrimitiveRoot (zmodComplexDef_20 p) p := by
  have aux_sym_5406 : ∀ l : ℕ, (ZMod.stdAddChar (1 : ZMod p) : ℂ) ^ l = ZMod.stdAddChar (l : ZMod p) := by
    intro l
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one]
  show IsPrimitiveRoot (ZMod.stdAddChar (1 : ZMod p) : ℂ) p
  rw [IsPrimitiveRoot.iff_def]
  refine ⟨by rw [aux_sym_5406, ZMod.natCast_self, AddChar.map_zero_eq_one], fun l hl => ?_⟩
  rw [aux_sym_5406, ← AddChar.map_zero_eq_one (ZMod.stdAddChar (N := p)),
    ZMod.injective_stdAddChar.eq_iff] at hl
  exact (ZMod.natCast_eq_zero_iff l p).1 hl

private theorem zmod_ne_zero_of_ring_hom_complex_lem (σ : ℂ ≃+* ℂ) :
    ∃ c : ZMod p, c ≠ 0 ∧ σ (zmodComplexDef_20 p) = zmodComplexDef_20 p ^ c.val := by
  have hζ : IsPrimitiveRoot (zmodComplexDef_20 p) p := aux_lem_12179
  have hξ : IsPrimitiveRoot (σ (zmodComplexDef_20 p)) p := hζ.map_of_injective σ.injective
  obtain ⟨i, hi, hk⟩ := hζ.eq_pow_of_pow_eq_one hξ.pow_eq_one
  refine ⟨i, fun h0 => ?_, ?_⟩
  · rw [ZMod.natCast_eq_zero_iff] at h0
    obtain rfl : i = 0 := Nat.eq_zero_of_dvd_of_lt h0 hi
    rw [pow_zero] at hk
    have h1 : zmodComplexDef_20 p = 1 := σ.injective (by rw [map_one]; exact hk.symm)
    exact hζ.ne_one (Fact.out : p.Prime).one_lt h1
  · rw [ZMod.val_natCast, Nat.mod_eq_of_lt hi, hk]

private theorem det_eq_lem_14 (g : SL(2, ℤ)) : (g.1.map ((↑) : ℤ → ZMod p)).det = 1 := by
  have h := (Int.castRingHom (ZMod p)).map_det g.1
  rw [g.2, map_one] at h
  exact h.symm

private theorem aux_eq_lem_6163 (g h : SL(2, ℤ)) :
    (g * h).1.map ((↑) : ℤ → ZMod p) = g.1.map ((↑) : ℤ → ZMod p) * h.1.map ((↑) : ℤ → ZMod p) := by
  rw [Matrix.SpecialLinearGroup.coe_mul]
  exact Matrix.map_mul (f := Int.castRingHom (ZMod p))

private theorem zmod_ne_zero_lem_19 (g : SL(2, ℤ)) {v : Fin 2 → ZMod p} (aux_sym_6589 : v ≠ 0) :
    (g.1.map ((↑) : ℤ → ZMod p)).mulVec v ≠ 0 := by
  intro h
  apply aux_sym_6589
  calc v = ((g.1.map ((↑) : ℤ → ZMod p)).adjugate * g.1.map ((↑) : ℤ → ZMod p)).mulVec v := by
        rw [Matrix.adjugate_mul, det_eq_lem_14, one_smul, Matrix.one_mulVec]
    _ = 0 := by rw [← Matrix.mulVec_mulVec, h, Matrix.mulVec_zero]

private theorem matrix_zmod_eq_lem_31 (c : ZMod p) (v : Fin 2 → ZMod p) :
    (!![c, 0; 0, 1] : Matrix (Fin 2) (Fin 2) (ZMod p)).mulVec v = ![c * v 0, v 1] := by
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private theorem aux_ne_zero_lem_695 {c : ZMod p} (hc : c ≠ 0) {v : Fin 2 → ZMod p} (aux_sym_6589 : v ≠ 0) :
    ![c * v 0, v 1] ≠ 0 := by
  intro h
  apply aux_sym_6589
  ext i
  fin_cases i
  · simpa [hc] using congrFun h 0
  · simpa using congrFun h 1

@[ext]
private structure ZmodStruct (p : ℕ) where
  v : Fin 2 → ZMod p
  ne : v ≠ 0
  k : Fin 3

private instance ZmodStruct.h_step : Finite (ZmodStruct p) :=
  Finite.of_injective (fun a : ZmodStruct p => (a.v, a.k)) fun a b h => by
    simp only [Prod.mk.injEq] at h
    exact ZmodStruct.ext h.1 h.2

private noncomputable instance ZmodStruct.h_step_6728 : MulAction SL(2, ℤ) (ZmodStruct p) where
  smul g a := ⟨(g.1.map ((↑) : ℤ → ZMod p)).mulVec a.v, zmod_ne_zero_lem_19 g a.ne, a.k⟩
  one_smul a := by
    refine ZmodStruct.ext ?_ rfl
    change ((1 : SL(2, ℤ)).1.map ((↑) : ℤ → ZMod p)).mulVec a.v = a.v
    simp
  mul_smul g h a := by
    refine ZmodStruct.ext ?_ rfl
    change ((g * h).1.map ((↑) : ℤ → ZMod p)).mulVec a.v =
      (g.1.map ((↑) : ℤ → ZMod p)).mulVec ((h.1.map ((↑) : ℤ → ZMod p)).mulVec a.v)
    rw [Matrix.mulVec_mulVec, aux_eq_lem_6163]

private noncomputable def complexDef_188 (a : ZmodStruct p) (τ : ℍ) : ℂ :=
  (aux_sym_3180 a.k p : ℂ) * zmodComplexDef_17 a.k p a.v τ

private noncomputable def aux_sym_5447 {c : ZMod p} (hc : c ≠ 0) : ZmodStruct p ≃ ZmodStruct p where
  toFun a := ⟨![c * a.v 0, a.v 1], aux_ne_zero_lem_695 hc a.ne, a.k⟩
  invFun a := ⟨![c⁻¹ * a.v 0, a.v 1], aux_ne_zero_lem_695 (inv_ne_zero hc) a.ne, a.k⟩
  left_inv a := ZmodStruct.ext (funext fun i => by fin_cases i <;> simp [hc]) rfl
  right_inv a := ZmodStruct.ext (funext fun i => by fin_cases i <;> simp [hc]) rfl

theorem matrix_zmod_exists_of_ring_hom_lem (σ : ℂ ≃+* ℂ) (τ₁ τ₂ : ℍ) (h : σ (aux_sym_10519 τ₁) = aux_sym_10519 τ₂) :
    ∃ S : Matrix (Fin 2) (Fin 2) (ZMod p), AuxNs2036 σ τ₁ τ₂ S := by
  classical
  obtain ⟨-, -, -, -, h_step_52469, -⟩ := aux_lem_26786
  obtain ⟨-, h_step_43374, h_step_40647, h_step_50758, -⟩ := aux_lem_16417
  obtain ⟨c, hc0, hc⟩ := zmod_ne_zero_of_ring_hom_complex_lem (p := p) σ
  let s : (⊤ : Subfield ℂ) →+* ℂ := σ.toRingHom.comp (⊤ : Subfield ℂ).subtype
  obtain ⟨h_step_21984, h_step_34771⟩ := ring_hom_eq_of_subfield_complex_lem (p := p) ⊤ (fun _ _ => trivial) s
  choose β hβ h_step_18296 using fun a : ZmodStruct p => h_step_40647 a.k p a.v a.ne
  let β' : ZmodStruct p → ℕ → aux_sym_540 p := fun a n => ⟨β a n, hβ a n⟩
  have hf : ∀ a, AuxNs6266 p p (complexDef_188 a) fun n => (β' a n : ℂ) := h_step_18296
  have hinv : ∀ (g : SL(2, ℤ)) (a : ZmodStruct p) τ, complexDef_188 (g • a) (g • τ) = complexDef_188 a τ := by
    intro g a τ
    change (aux_sym_3180 a.k p : ℂ) *
        zmodComplexDef_17 a.k p ((g.1.map ((↑) : ℤ → ZMod p)).mulVec a.v) (g • τ) = _
    rw [h_step_43374]
    rfl
  have hl : ∀ a n, h_step_21984 (β' a n) = β' (aux_sym_5447 hc0 a) n := by
    intro a n
    apply Subtype.ext
    rw [← h_step_34771 _ (hβ a n)]
    exact h_step_50758 a.k p a.v c σ (β a) (β (aux_sym_5447 hc0 a)) a.ne hc0 hc (h_step_18296 a)
      (h_step_18296 (aux_sym_5447 hc0 a)) n
  obtain ⟨g, hg⟩ := eq_of_ring_hom_subfield_lem_2 aux_lem_5317 h_step_52469 complexDef_188 β' p hf hinv h_step_21984
    (aux_sym_5447 hc0) hl ⊤ (fun _ _ => trivial) s h_step_34771 τ₁ τ₂ (fun _ => trivial) trivial h.symm
  let gi := (g⁻¹).1.map ((↑) : ℤ → ZMod p)
  refine ⟨!![c, 0; 0, 1] * gi, ?_, fun k w => ?_⟩
  · rw [det_mul, det_eq_lem_14, mul_one, Matrix.det_fin_two_of, mul_one, mul_zero, sub_zero]
    exact hc
  by_cases hw : w = 0
  · subst hw
    rw [Matrix.mulVec_zero, aux_eq_zero_lem_2038, aux_eq_zero_lem_2038, map_zero]
  have aux_sym_6589 : gi.mulVec w ≠ 0 := zmod_ne_zero_lem_19 g⁻¹ hw
  have h_step_13826 : (g.1.map ((↑) : ℤ → ZMod p)).mulVec (gi.mulVec w) = w := by
    rw [Matrix.mulVec_mulVec, ← aux_eq_lem_6163, mul_inv_cancel]
    simp
  have h1 : σ ((aux_sym_3180 k p : ℂ) *
      zmodComplexDef_17 k p ((g.1.map ((↑) : ℤ → ZMod p)).mulVec (gi.mulVec w)) τ₁) =
      (aux_sym_3180 k p : ℂ) * zmodComplexDef_17 k p ![c * gi.mulVec w 0, gi.mulVec w 1] τ₂ :=
    hg ⟨gi.mulVec w, aux_sym_6589, k⟩
  rw [map_mul, map_natCast, h_step_13826] at h1
  have hM : (aux_sym_3180 k p : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.2 (pow_ne_zero _ (mul_ne_zero (by norm_num) (Fact.out : p.Prime).ne_zero))
  rw [← Matrix.mulVec_mulVec, matrix_zmod_eq_lem_31]
  exact mul_left_cancel₀ hM h1

end AuxNs3019.AuxNs273
