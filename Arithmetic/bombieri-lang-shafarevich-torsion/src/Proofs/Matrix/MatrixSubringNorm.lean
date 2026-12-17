import Proofs.Matrix.MatrixTraceLinearMap2
import Proofs.Matrix.MatrixDetFinrank3
import Proofs.Computability.PrimeComputableFinset2

namespace AuxNs4304

open Matrix AuxNs5799 aux_sym_9224

private theorem computable_lem_799 : Computable auxDef_5010 := by
  have hρ : Computable fun t : ℕ => (t + 2) ^ t := aux_sym_7783.pow (aux_sym_7783.add .id (.const 2)) .id
  have hd : Computable auxDef_14166 :=
    aux_sym_7783.aux_decl_18 (aux_sym_7783.mul (aux_sym_7783.aux_decl_18 .id) (aux_sym_7783.pow (aux_sym_7783.add (aux_sym_7783.mul .id .id) (.const 1)) .id))
  have hi : Computable aux_sym_2436 := aux_sym_7783.pow (aux_sym_7783.add (aux_sym_7783.mul (aux_sym_7783.mul (.const 2) .id) hρ) (.const 1)) .id
  have hc : Computable auxDef_7805 := aux_sym_7783.mul (aux_sym_7783.mul (.const 2) hi) (aux_sym_7783.aux_decl_18 hi)
  exact aux_sym_7783.mul (aux_sym_7783.aux_decl_18 .id)
    (aux_sym_7783.pow (aux_sym_7783.add (aux_sym_7783.mul hc (aux_sym_7783.mul .id (aux_sym_7783.mul (aux_sym_7783.mul hd (aux_sym_7783.mul hc hρ)) hρ))) (.const 1)) .id)

theorem aux_decl_115 : AuxNs169 := by
  refine ⟨fun t => auxDef_5010 (t * t), computable_lem_799.comp (aux_sym_7783.mul .id .id),
    fun κ _ _ j E t hκ hE hS e he aux_sym_2758 => ?_⟩
  obtain ⟨F, adjoint, norm⟩ := hE.aux_lem_30805
  have aux_sym_10555 : F.AuxNs1695 (t * t) := fun a => by
    obtain ⟨n, n₀, hn⟩ := hS a a.2
    refine ⟨n, n₀, (AddSubgroup.mem_map_iff_mem (f := (matrixSubringComapDef j).subtype.toAddMonoidHom) Subtype.val_injective).1 ?_⟩
    rw [AddMonoidHom.map_closure]
    refine AddSubgroup.closure_mono (fun b hb => ?_) hn
    refine ⟨⟨b, hb.1⟩, (sq_le_sq₀ (norm_nonneg _) (Nat.cast_nonneg _)).1 ((norm _).trans_le ?_), rfl⟩
    exact_mod_cast hb.2.trans (Nat.cast_le.2 ((Nat.le_mul_self t).trans (Nat.le_self_pow two_ne_zero _)))
  obtain ⟨r, x, w, hx, hw⟩ := aux_sym_10555.sum_eq_of_finrank_lem
    (by rw [finrank_euclideanSpace, Fintype.card_prod]; gcongr) (e := ⟨e, he⟩) (Subtype.ext aux_sym_2758)
  have key : (w : Matrix κ κ ℤ) * E⁻¹ * ∑ k, (x k : Matrix κ κ ℤ)ᵀ * E * x k =
      (auxDef_5010 (t * t)).factorial • e := by
    rw [mul_assoc, Finset.mul_sum]
    simpa only [Subring.coe_mul, AddSubmonoidClass.coe_finsetSum, AddSubmonoidClass.coe_nsmul, adjoint, mul_assoc]
      using congrArg Subtype.val hw
  refine ⟨∑ k, (x k : Matrix κ κ ℤ)ᵀ * E * x k, ?_, ?_, ?_, fun v y hy => ⟨((w : Matrix κ κ ℤ) * E⁻¹) *ᵥ y, ?_⟩⟩
  · simp [transpose_sum, hE.alternating, mul_assoc]
  · rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => by rw [mul_assoc, show _ * e = _ from congrArg Subtype.val (hx k)]
  · change (jᵀ * (Int.castRingHom ℝ).mapMatrix _).PosSemidef
    rw [map_sum, Finset.mul_sum]
    refine posSemidef_sum _ fun k _ => ?_
    have c : j * _ = _ * j := (x k).2 j rfl
    convert hE.positive.posSemidef.conjTranspose_mul_mul_same ((Int.castRingHom ℝ).mapMatrix (x k : Matrix κ κ ℤ))
      using 1
    rw [map_mul, map_mul, conjTranspose_eq_transpose_of_trivial, ← mul_assoc, ← mul_assoc, ← mul_assoc,
      ← transpose_mul, c, transpose_mul]
    rfl
  · have c := congrArg (fun A => (Int.castRingHom ℝ).mapMatrix A *ᵥ v) key
    simp only [map_mul _ (_ * _), map_nsmul, ← mulVec_mulVec, smul_mulVec] at c
    refine c.symm.trans (funext fun i => ?_)
    rw [show (Int.castRingHom ℝ).mapMatrix _ *ᵥ v = _ from hy]
    exact ((Int.castRingHom ℝ).map_mulVec _ y i).symm

end AuxNs4304
