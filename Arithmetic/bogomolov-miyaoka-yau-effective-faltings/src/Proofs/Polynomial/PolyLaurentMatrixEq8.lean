import Proofs.Polynomial.PolyLaurentMatrixEq
import Proofs.Polynomial.PolyLaurentMatrixEq5

noncomputable section

open Set Filter Polynomial
open scoped LaurentSeries

namespace aux_sym_5167.aux_sym_7962.AuxNs5282
open AuxNs3968

variable {A : Subalgebra ℂ ℂ⸨X⸩} {γ k d : ℕ} {φ f : A} {b : Fin k → A} {u : AuxNs1909 k d}

theorem AuxNs146.poly_det_eq_of_matrix_lem (hb : AuxNs146 φ b) {h : Fin k → A} {M : Matrix (Fin k) (Fin k) ℂ[X]}
    (hM : ∀ a, h a = ∑ a', aeval φ (M a a') * b a') (aux_sym_6395 : M.det ≠ 0) (N : Submodule ℂ A)
    (hN : ∀ y, y ∈ N ↔ ∃ q : Fin k → ℂ[X], y = ∑ a, aeval φ (q a) * h a) :
    Module.rank ℂ (A ⧸ N) = M.det.natDegree := by
  let L : (Fin k → ℂ[X]) →ₗ[ℂ] A :=
    { toFun := fun q => ∑ a, aeval φ (q a) * b a
      map_add' := fun q q' => by simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c q => by
        simp only [Pi.smul_apply, map_smul, smul_mul_assoc, RingHom.id_apply, Finset.smul_sum] }
  let e : (Fin k → ℂ[X]) ≃ₗ[ℂ] A :=
    LinearEquiv.ofBijective L ⟨fun _ _ => hb.aux_eq_lem_1891, fun y => (hb y).exists.imp fun _ h => h.symm⟩
  have hL : ∀ q, e (M.vecMulLinear q) = ∑ a, aeval φ (q a) * h a := fun q => by
    change ∑ a, aeval φ (∑ a', q a' * M a' a) * b a = _
    simp only [hM, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm
  have aux_sym_5060 : ((LinearMap.range M.vecMulLinear).restrictScalars ℂ).map (e : (Fin k → ℂ[X]) →ₗ[ℂ] A) = N := by
    ext y
    rw [hN]
    exact ⟨fun ⟨_, ⟨q, hq⟩, hy⟩ => ⟨q, by rw [← hL, hq]; exact hy.symm⟩,
      fun ⟨q, hq⟩ => ⟨_, ⟨q, rfl⟩, (hL q).trans hq.symm⟩⟩
  rw [← poly_det_eq_of_matrix_lem_2 M aux_sym_6395, ← (Submodule.Quotient.equiv _ _ e aux_sym_5060).rank_eq,
    (Submodule.Quotient.restrictScalarsEquiv ℂ _).rank_eq]

end aux_sym_5167.aux_sym_7962.AuxNs5282
