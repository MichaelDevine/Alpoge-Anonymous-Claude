import Proofs.Matrix.MatrixLinearMapSubring
import Proofs.Matrix.MatrixSubmoduleSubringEq

namespace AuxNs4304

open AuxNs2092.K AuxNs2092.K.aux_sym_6445 Matrix

variable {g h k j n r s t t' : ℕ} {W : Matrix (Fin h) (Fin h) ℂ} {κ ν ν' : ℂ} {R : Subring ℂ} {x z : V (Fin h)}
  {B B' : V (Fin h) → V (Fin h) → ℝ} {F G : V (Fin h) → ℂ} {v w : V (Fin h) →ₗ[ℝ] V (Fin h)}

namespace AuxNs154

theorem mono {R' : Subring ℂ} (b : AuxNs154 r W κ R) (le : R ≤ R') : AuxNs154 r W κ R' :=
  ⟨le b.1, fun t => le (b.2.1 t), fun a => have ⟨h₀, h₁, j, h₂, h₃⟩ := b.2.2 a
    ⟨h₀, fun i => le (h₁ i), j, h₂, le h₃⟩⟩

theorem aux_mem_lem_353 (b : AuxNs154 r W κ R) (hx : IsRat x) (hz : IsRat z) (t : ℤ) : ex (t * sym x z) ∈ R := by
  obtain ⟨q, e⟩ := complex_eq_lem_399 hx hz
  simpa [e] using b.2.1 (t * q)

theorem aux_sym_1144 (b : AuxNs154 r W κ R) (hx : IsRat x) : κ * aux_sym_4578 W x ∈ R := by
  obtain ⟨a, rfl⟩ := aux_eq_lem_14071 hx
  obtain ⟨-, -, c, -⟩ := b.2.2 a
  simpa using (b.2.2 (a - aux_sym_1701.aux_sym_9366 c)).2.1 c

theorem aux_lem_47 (b : AuxNs154 r W κ R) (hx : IsRat x) : ∃ l, ∃ u ∈ R, u * (κ * aux_sym_4578 W (x + aux_decl_185 r l)) = 1 := by
  obtain ⟨a, rfl⟩ := aux_eq_lem_14071 hx
  obtain ⟨-, -, c, h₀, h₁⟩ := b.2.2 a
  refine ⟨up c, _, h₁, ?_⟩
  rw [aux_decl_185, ← aux_sym_10726, ← aux_sym_5661, ← aux_eq_lem_8864]
  exact div_mul_cancel₀ _ h₀

theorem aux_mem_lem_2458 (b : AuxNs154 r W κ R) (k₀ : k ≠ 0) (hx : IsRat x) (l) :
    complexDef_335 W κ k x l ∈ R := by
  have u : IsRat (aux_decl_185 k l) := aux_lem_30127 (aux_lem_4014 l) k₀
  rw [complexDef_335, aux_sym_79, mul_left_comm]
  exact R.mul_mem (by simpa using b.aux_mem_lem_353 u hx 1) (b.aux_sym_1144 (aux_lem_3293 hx u))

theorem aux_lem_569 (b : AuxNs154 r W κ R) (hW : aux_sym_4990 W) (k₀ : k ≠ 0) (l) : ∃ u ∈ R, ∃ c : aux_sym_6119 (Fin h) k,
    ∀ z, complexDef_335 W κ k z l = u * complexDef_335 W κ k z (up c) := by
  have := NeZero.mk k₀
  obtain ⟨c, hc⟩ := aux_sym_27 (m := k) l
  obtain ⟨m, hm⟩ := hc 0
  rw [show up (0 : aux_sym_6119 (Fin h) k) = 0 by ext <;> simp [up], zero_add, zero_add] at hm
  have e₁ : aux_decl_185 k l = aux_sym_283 c + aux_sym_5846 m := by
    rw [aux_decl_185, hm, aux_lem_8507, aux_eq_lem_10001, smul_add, aux_sym_10726, Int.cast_natCast, inv_smul_smul₀ (Nat.cast_ne_zero.2 k₀)]
  have e₂ := eq_of_complex_lem_1000 1 (aux_sym_283 c) (aux_sym_5846 m) (aux_sym_4578 W)
  rw [hW.complex_eq_lem_402, aux_eq_lem_401, ← aux_lem_5761, ← inv_smul_eq_iff₀ (aux_ne_zero_lem_866 _)] at e₂
  refine ⟨_, R.mul_mem (b.aux_mem_lem_353 (aux_lem_4014 m) (aux_lem_7882 c) (-1)) (b.2.1 (m.1 ⬝ᵥ m.2 : ℤ)), c, fun z => ?_⟩
  rw [complexDef_335, complexDef_335, e₁, ← e₂, aux_decl_185, ← aux_sym_10726]
  simp only [Pi.smul_apply, smul_eq_mul, ex, ← Complex.exp_neg]
  push_cast
  ring_nf

end AuxNs154

end AuxNs4304
