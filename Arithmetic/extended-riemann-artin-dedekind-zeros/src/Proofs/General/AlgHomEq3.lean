import Mathlib
import Proofs.General.AlgHomProd

namespace AuxNs288

namespace AuxNs3766

namespace AuxNs5869

namespace aux_sym_141

open scoped TensorProduct

variable {K M F : Type*} [Field K] [Field M] [Field F] [Algebra K M] [Algebra K F]

theorem aux_eq_lem_9421 (τ : M ≃ₐ[K] M) (c : F) (m : M) :
    aux_sym_47 K M F τ (c ⊗ₜ[K] m) = c ⊗ₜ[K] τ m := by
  simp [aux_sym_47, Algebra.TensorProduct.map_tmul]

theorem aux_sym_324 (x : F ⊗[K] M) : aux_sym_47 K M F 1 x = x := by
  induction x using TensorProduct.induction_on with
  | zero => exact map_zero _
  | tmul c m => rw [aux_eq_lem_9421]; rfl
  | add x y hx hy => rw [map_add, hx, hy]

theorem aux_sym_10662 (τ τ' : M ≃ₐ[K] M) (x : F ⊗[K] M) :
    aux_sym_47 K M F (τ * τ') x = aux_sym_47 K M F τ (aux_sym_47 K M F τ' x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul c m => rw [aux_eq_lem_9421, aux_eq_lem_9421, aux_eq_lem_9421, AlgEquiv.mul_apply]
  | add x y hx hy => rw [map_add, hx, hy, map_add, map_add]

theorem alg_hom_eq_lem_229 (τ : M ≃ₐ[K] M) (c : F) :
    aux_sym_47 K M F τ (algebraMap F (F ⊗[K] M) c) = algebraMap F (F ⊗[K] M) c :=
  (aux_sym_47 K M F τ).commutes c

theorem eq_of_alg_hom_lem_110 (τ τ' : M ≃ₐ[K] M) (x : (F ⊗[K] M)ˣ) :
    algHomDef_245 K M F (τ * τ') x = algHomDef_245 K M F τ (algHomDef_245 K M F τ' x) := by
  exact Units.ext (aux_sym_10662 τ τ' (x : F ⊗[K] M))

theorem aux_lem_631 (τ : M ≃ₐ[K] M) (i : ℕ) (x : F ⊗[K] M) :
    aux_sym_47 K M F (τ ^ i) x = (aux_sym_47 K M F τ)^[i] x := by
  induction i generalizing x with
  | zero => rw [pow_zero, aux_sym_324, Function.iterate_zero, id]
  | succ i ih => rw [pow_succ, aux_sym_10662, ih, Function.iterate_succ_apply]

end aux_sym_141

end AuxNs5869

end AuxNs3766

end AuxNs288
