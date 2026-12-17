import Proofs.IntermediateField.IntermediateFieldMvpolyMatrixMem
import Proofs.IntermediateField.IntermediateFieldValuationDerivationEqZero
import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly12
set_option autoImplicit false

namespace AuxNs5267.aux_sym_2504
open Submodule
theorem aux_decl_176 (k : Type) [Field k] [CharZero k] : J.TM k := fun L _ K _ _ _ _ _ _ v θ o h c hc => by
  have := charZero_of_injective_algebraMap (algebraMap k L).injective
  have e : ∀ c, Val.aux_decl_102 (fun _ : Unit => θ) c ∈ (1 : Submodule v.valuationSubring L).comap (LinearMap.proj (φ := fun _ : Unit => L) ()) ↔
      v (θ c / c) ≤ 1 := fun c => Submodule.mem_one.trans ⟨fun ⟨y, e⟩ => (congrArg v e).ge.trans y.2, fun h => ⟨⟨_, h⟩, rfl⟩⟩
  exact (e c).1 (Val.aux_sym_939 (fun m => show v _ ≤ 1 by simpa only [map_inv₀ (algebraMap k L), map_natCast] using o (m : k)⁻¹)
    (fun a => (e _).2 (h a)) hc)
theorem aux_sym_6384 : AuxNs251 := fun _ _ _ _ _ _ O _ z _ _ f d =>
  have := f.fin
  (J.prod_le_of_valuation_derivation_lem_7 (aux_decl_176 ℚ) O.valuation f.dual f.ind (fun c => (O.valuation_le_one_iff _).2 (d.1 c)) d.2.1 d.2.2 z).imp_right
    fun h m => h fun j => (O.valuation_le_one_iff _).2 (m j)
variable {ν : AuxStruct196} {k Ω Y R : Type} [Field k] [Field Ω] [Field Y] [Field R] [Algebra Ω R] [Algebra Ω Y] [Algebra Y R] [Algebra k Ω]
  [Algebra k Y] [Algebra k R] {S : aux_sym_2788 ν Ω Y R} [CharZero k]
theorem aux_sym_2788.AuxNs149.aux_sym_4440 (h : S.AuxNs149 k) {i n a : ℕ} {g : R} (l : ν.κ + 1 ≤ a) (m : g ∈ S.V ^ i * S.E n a) : aux_sym_4655 Y g ∈ S.P ^ (i + a) := by
  obtain ⟨_, _, _⟩ := h.tow
  have := h.aux_sym_8248
  obtain ⟨⟨D₁, f1⟩, ⟨D₀, aux_sym_1305⟩, D, f, aux_sym_3336, e⟩ := h.fr
  have := f1.sep
  have := f.sep
  refine J.bound (aux_decl_176 k) f1.dual aux_sym_1305.dual h.top (z := S.z) rfl f.dual (x := S.x) (V := S.V) (P := S.P) rfl rfl h.aux_le_lem_7906 h.int.1 S.φ aux_sym_3336 h.aux_sym_5331.1
    h.aux_sym_5331.2.2.2 fun B aux_sym_8407 aux_sym_6691 aux_sym_5404 => aux_sym_6691 i a (mul_le_mul_right (?_ : S.E n a ≤ B a) _ m)
  rw [Fintype.card_fin] at aux_sym_8407
  have aux_sym_3389 : ∀ a, ν.κ + 1 ≤ a → S.V ^ (a - (ν.κ + 1)) ≤ B a := fun a l g m => by
    have := aux_sym_6691 _ _ (mul_mem_mul m aux_sym_8407)
    rwa [mul_one, Nat.sub_add_cancel l] at this
  clear m
  induction n generalizing a with
  | zero => exact aux_sym_3389 a l
  | succ n ih =>
    refine sup_le (aux_sym_3389 a l) (map_le_iff_le_comap.2 fun g m => ?_)
    show S.τ (S.lam⁻¹ ^ a * g) ∈ B a
    rw [e]
    exact aux_sym_5404 a g (ih (l.trans (Nat.le_mul_of_pos_right _ (two_pos.trans_le h.two))) m)
theorem aux_sym_2788.AuxNs149.den (h : S.AuxNs149 k) : ∃ e, ∃ Δ ∈ S.V ^ e, Δ ≠ 0 ∧
    ∀ n a, ν.κ + 1 ≤ a → ∀ g ∈ S.E n a, Δ * g ∈ S.V ^ (e + a - (ν.κ + 1)) := by
  obtain ⟨N, p, q, r⟩ := h.aux_decl_24 (i := 0) (ρ := 1) (Submodule.one_le.1 (pow_zero S.V).ge) one_ne_zero
  refine ⟨_, N, h.mono (Nat.le_add_right _ (ν.κ + 1)) (pow_le_pow_left' h.aux_le_lem_7906 _ p), q, fun n a l g m => ?_⟩
  obtain ⟨θ, s, t⟩ := r g a fun j => by
    rw [add_comm, mul_comm]
    exact h.aux_sym_4440 l (mul_mem_mul (h.bas.2.2 j) m)
  rwa [t, one_mul, Nat.add_right_comm, Nat.add_sub_cancel]
end AuxNs5267.aux_sym_2504
