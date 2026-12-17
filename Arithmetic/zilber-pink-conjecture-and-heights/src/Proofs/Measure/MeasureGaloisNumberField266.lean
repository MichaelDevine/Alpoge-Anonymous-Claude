module
public import Proofs.Measure.MeasureGaloisNumberField312
public import Proofs.Measure.MeasureGaloisNumberFieldLe405
public import Proofs.NumberField.NumberFieldFinrankLinearMapEq3

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace aux_sym_9833.Field.AuxNs305.MeasureGaloisNs46
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833.Field

def auxDef_1021 {G H : Type} [AddCommGroup G] [AddCommGroup H] (f : G →+ H) (hf : Function.Surjective f) :
    H × f.ker ≃ G where
  toFun p := Function.surjInv hf p.1 + p.2
  invFun g := (f g, ⟨g - Function.surjInv hf (f g), by
    rw [AddMonoidHom.mem_ker, map_sub, Function.surjInv_eq hf, sub_self]⟩)
  left_inv p := by
    have hk : f p.2 = 0 := p.2.2
    have h1 : f (Function.surjInv hf p.1 + p.2) = p.1 := by
      rw [map_add, Function.surjInv_eq hf, hk, add_zero]
    ext
    · exact h1
    · simp only [h1, add_sub_cancel_left]
  right_inv g := by simp

theorem aux_eq_lem_15680 {G H : Type} [AddCommGroup G] [AddCommGroup H] (f : G →+ H)
    (hf : Function.Surjective f) (a : H) (r : f.ker) : f (auxDef_1021 f hf (a, r)) = a := by
  have hk : f r = 0 := r.2
  change f (Function.surjInv hf a + r) = a
  rw [map_add, Function.surjInv_eq hf, hk, add_zero]

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def aux_sym_5004 (w : AuxNs1686 L) (β : L ≃ₐ[ℚ] L) {P : Nat.Primes} (hP : P ∈ w.aux_sym_5458) (n c₁ : ℕ) :
    aux_sym_8728 w.D (c₁ * (P : ℕ) ^ (n + 1)) →+ ZMod ((P : ℕ) ^ (n + 1)) where
  toFun x := ∑ j, ZMod.castHom (dvd_mul_left _ _) (ZMod ((P : ℕ) ^ (n + 1))) (x j) *
    w.ring_hom_zmod_fld P hP (n + 1) (w.aux_decl_33 β j)
  map_zero' := by simp
  map_add' x y := by simp [add_mul, Finset.sum_add_distrib]

theorem eq_of_alg_hom_lem_55 (w : AuxNs1686 L) (β : L ≃ₐ[ℚ] L) {P : Nat.Primes} (hP : P ∈ w.aux_sym_5458) (n c₁ : ℕ) [NeZero c₁]
    (x : aux_sym_8728 w.D (c₁ * (P : ℕ) ^ (n + 1))) :
    aux_sym_5004 w β hP n c₁ x = w.aux_sym_3555 P (n + 1) (aux_sym_1850 (w.aux_decl_33 β) x) := by
  haveI : NeZero (c₁ * (P : ℕ) ^ (n + 1)) := ⟨mul_ne_zero (NeZero.ne _) (pow_ne_zero _ P.2.ne_zero)⟩
  rw [w.aux_lem_6856 hP]
  simp only [aux_sym_5004, AddMonoidHom.coe_mk, ZeroHom.coe_mk, aux_sym_1850, map_sum, map_zsmul, zsmul_eq_mul,
    Int.cast_natCast, ZMod.castHom_apply, ZMod.cast_eq_val, map_mul, map_natCast]

theorem aux_sym_1472 (w : AuxNs1686 L) (β : L ≃ₐ[ℚ] L) {P : Nat.Primes} (hP : P ∈ w.aux_sym_5458) (n c₁ : ℕ)
    [NeZero c₁] : Function.Surjective (aux_sym_5004 w β hP n c₁) := by
  haveI : NeZero (c₁ * (P : ℕ) ^ (n + 1)) := ⟨mul_ne_zero (NeZero.ne _) (pow_ne_zero _ P.2.ne_zero)⟩
  intro a
  set t : 𝓞 L := ((a.val : ℕ) : 𝓞 L)
  set x := zmodDef_268 (w.aux_decl_33 β) (c₁ * (P : ℕ) ^ (n + 1)) t
  refine ⟨x, ?_⟩
  have h0 : zmodDef_268 (w.aux_decl_33 β) (c₁ * (P : ℕ) ^ (n + 1)) (t - aux_sym_1850 (w.aux_decl_33 β) x) = 0 := by
    have := map_sub (auxDef_1389 (w.aux_decl_33 β) (c₁ * (P : ℕ) ^ (n + 1))) t (aux_sym_1850 (w.aux_decl_33 β) x)
    rw [aux_eq_lem_477, aux_eq_lem_477, aux_eq_lem_477, aux_eq_lem_2846] at this
    rw [this, sub_self]
  obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.1 ((aux_iff_lem_1756 _ _ _).1 h0)
  have hQ : w.aux_sym_3555 P (n + 1) (((c₁ * (P : ℕ) ^ (n + 1) : ℕ)) : 𝓞 L) = 0 := by
    rw [w.zmod_eq_lem_144 hP, Nat.cast_mul, ZMod.natCast_self, mul_zero]
  have ht : w.aux_sym_3555 P (n + 1) t = a := by
    rw [w.zmod_eq_lem_144 hP, ZMod.natCast_zmod_val]
  have hd : w.aux_sym_3555 P (n + 1) (t - aux_sym_1850 (w.aux_decl_33 β) x) = 0 := by
    rw [← hs, w.aux_eq_lem_5339 hP, hQ, mul_zero]
  rw [eq_of_alg_hom_lem_55, ← ht]
  rw [map_sub, sub_eq_zero] at hd
  exact hd.symm

theorem aux_lem_18055 (w : AuxNs1686 L) (β : L ≃ₐ[ℚ] L) {P : Nat.Primes} (hP : P ∈ w.aux_sym_5458) (n c₁ : ℕ) [NeZero c₁] :
    ∃ (ρ' : Type) (_ : Fintype ρ') (_ : DecidableEq ρ') (_ : Nonempty ρ')
      (aux_sym_10547 : ZMod ((P : ℕ) ^ (n + 1)) × ρ' ≃ aux_sym_8728 w.D (c₁ * (P : ℕ) ^ (n + 1))),
      ∀ a r, w.aux_sym_3555 P (n + 1) (aux_sym_1850 (w.aux_decl_33 β) (aux_sym_10547 (a, r))) = a := by
  classical
  haveI : NeZero (c₁ * (P : ℕ) ^ (n + 1)) := ⟨mul_ne_zero (NeZero.ne _) (pow_ne_zero _ P.2.ne_zero)⟩
  refine ⟨(aux_sym_5004 w β hP n c₁).ker, inferInstance, inferInstance, ⟨0⟩,
    auxDef_1021 _ (aux_sym_1472 w β hP n c₁), fun a r => ?_⟩
  rw [← eq_of_alg_hom_lem_55 w β hP n c₁]
  exact aux_eq_lem_15680 _ _ a r

end aux_sym_9833.Field.AuxNs305.MeasureGaloisNs46
