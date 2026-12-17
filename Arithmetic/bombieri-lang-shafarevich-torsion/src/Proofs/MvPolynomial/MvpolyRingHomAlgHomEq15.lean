import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceLe5
import Proofs.IntermediateField.IntermediateFieldMvpolyLinearMap2
import Proofs.MvPolynomial.MvpolyPolySubmoduleEq6

set_option autoImplicit false
noncomputable section
namespace AuxNs6005.AuxNs3972
end AuxNs6005.AuxNs3972
namespace AuxNs3345.AuxNs3972
open AuxNs6005 AuxNs6005.AuxNs3972
variable [AuxNs51]
open MvPolynomial AuxNs3345.M
open AuxNs5267 (AuxStruct153)
open AuxNs3482.C (aux_sym_7649)
variable {M κ δ : ℕ} {K L : Type} [Field K] [Field L] [Algebra K L] (fr : auxDef_12162) (σ : AuxStruct242 M κ δ) (b : Fin σ.s → K)

theorem alg_hom_eq_lem_129 (P : AuxStruct153 (κ + 1) K) : aux_sym_1602 (map (algebraMap K L) P) = map (algebraMap K L) (aux_sym_1602 P) := by
  rw [aux_sym_1602, aux_sym_1602, map_bind₁]
  exact congrArg (bind₁ · _) (_root_.funext (Fin.cases (by simp) fun j => by simp))
theorem aux_eq_lem_1473 (P : AuxStruct153 (κ + 1) K) : σ.π (algebraMap K L ∘ b) (map (algebraMap K L) P) = map (algebraMap K L) (σ.π b P) := by
  rw [AuxStruct242.π, AuxStruct242.π, aux_decl_188, aux_decl_188, map_bind₁]
  exact congrArg (bind₁ · _) (_root_.funext (Fin.cases (by simp) (Fin.cases (by simp) fun j => by simp)))
include fr
theorem aux_sym_4243 {N d : ℕ} (u : aux_sym_2678 N d → Fin σ.s) : aux_sym_7649 ((algebraMap K L ∘ b) ∘ u) = map (algebraMap K L) (aux_sym_7649 (b ∘ u)) :=
  (((fr K N d).1 _).2 L _).symm
theorem aux_sym_206 {P : AuxStruct153 M K} {Q} (e : Q = map (algebraMap K L) P) : σ.auxDef_76 (algebraMap K L ∘ b) Q ↔ σ.auxDef_76 b P := by
  simp only [e, AuxStruct242.auxDef_76, aux_sym_4243 fr, alg_hom_eq_lem_129, ← map_bind₁, aux_iff_lem_35]
theorem aux_sym_6110 (P : AuxStruct153 M K) : bind₁ (σ.F (algebraMap K L ∘ b)) (map (algebraMap K L) P) = map (algebraMap K L) (bind₁ (σ.F b) P) := by
  rw [map_bind₁]
  exact congrArg (bind₁ · _) (_root_.funext fun i => aux_sym_4243 fr σ b _)
theorem aux_sym_265 (h : σ.aux_sym_10496 (algebraMap K L ∘ b)) : σ.aux_sym_10496 b where
  one := (algebraMap K L).injective (h.one.trans (map_one _).symm)
  aux_sym_4779 := (aux_lem_28973 (L := L) (by rw [← alg_hom_eq_lem_129, ← aux_sym_4243 fr]; exact h.aux_sym_4779)).irreducible
  del := (aux_sym_206 fr σ b (map_X _ _).symm).not.1 h.del
  aux_sym_1184 j := aux_iff_lem_35 (L := L).1 (by simpa only [map_sub, map_mul, map_X, aux_sym_4243 fr, alg_hom_eq_lem_129] using h.aux_sym_1184 j)
  on := (aux_sym_206 fr σ b (by rw [← aux_sym_6110 fr, ← aux_eq_lem_1473, ← aux_sym_4243 fr])).1 h.on
  eq i := (aux_sym_206 fr σ b (by rw [← aux_sym_6110 fr, map_sub (map _), map_mul (map _), map_mul (map _), map_X, map_X, ← aux_eq_lem_1473, ← aux_eq_lem_1473, ← aux_sym_4243 fr, ← aux_sym_4243 fr])).1 (h.eq i)
  off := (aux_sym_206 fr σ b (by rw [← aux_sym_6110 fr, map_mul (map _), map_X, ← aux_eq_lem_1473, ← aux_sym_4243 fr])).not.1 h.off
  aux_sym_2907 i := (aux_sym_206 fr σ b (by simp only [AuxStruct242.aux_sym_9224, AuxStruct242.F, map_sub, map_pow, map_sum, map_mul, map_X, aux_sym_4243 fr])).1 (h.aux_sym_2907 i)
theorem aux_sym_3431 : auxDef_11478 := fun M κ δ σ Ω _ _ β aux_sym_1303 => by
  have h := aux_sym_265 fr σ β (aux_sym_1303 (AlgebraicClosure Ω))
  have p := h.aux_sym_4779.prime
  have f := fun N d u => ((fr Ω N d).1 u).1
  refine ⟨RingHom.ker (aux_sym_6886 (aux_sym_1602 (σ.H β)) fun i => aux_sym_1602 (σ.A β i)), ⟨fun _ => hom, fun _ _ => ring_hom_iff_lem_3⟩, fun L _ _ => ?_,
    aux_sym_2746 p (fun z => σ.pos (Nat.le_zero.1 ?_)) (fun k => h.del ?_) h.aux_sym_1184,
    fun P => aux_lem_221 p (f _ _ _) (fun _ => f _ _ _) (fun _ => f _ _ _) rfl (fun _ => rfl) rfl h.on h.eq h.off,
    fun i => (ring_hom_iff_lem_3 ((isHomogeneous_X_pow _ _).sub (.sum _ _ _ fun _ _ => (f _ _ _).mul (f _ _ _)))).2 (h.aux_sym_2907 i)⟩
  · rw [ring_hom_alg_hom_lem, ← alg_hom_eq_lem_129, ← aux_sym_4243 fr]
    refine aux_decl_50 (aux_sym_265 (L := AlgebraicClosure L) fr σ _ ?_).aux_sym_4779.prime
    rw [← Function.comp_assoc, ← RingHom.coe_comp, ← IsScalarTower.algebraMap_eq]
    exact aux_sym_1303 _
  · exact (monomial_le_degreeOf 0 (mem_support_iff.2 (((((fr Ω κ σ.d).2.2.2 _).2.1 σ.μ σ.deg).trans h.one).trans_ne one_ne_zero))).trans_eq z
  · rwa [AuxStruct242.auxDef_76, bind₁_X_right]

end AuxNs3345.AuxNs3972
