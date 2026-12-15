import Proofs.TensorLiouville.CoreArithmeticNs2522CardProdExists
import Proofs.MatrixLinear.MatrixLinearNs2430MatrixLinear1620
import Proofs.LinearRecurrence.LinearRecurrenceNatNs8NatIdPart2

namespace CoreArithmeticNs2522

open Matrix MatrixLinearNs2430 LinearRecurrenceNs142

private theorem computable_eq_lem_1202 : Computable IsMatrixLinearLePred68 := by
  have hρ : Computable fun t : ℕ => (t + 2) ^ t := LinearRecurrenceNatNs8.pow (LinearRecurrenceNatNs8.add .id (.const 2)) .id
  have hd : Computable matrixLinearDef_1620 :=
    LinearRecurrenceNatNs8.factorial_2 (LinearRecurrenceNatNs8.mul (LinearRecurrenceNatNs8.factorial_2 .id) (LinearRecurrenceNatNs8.pow (LinearRecurrenceNatNs8.add (LinearRecurrenceNatNs8.mul .id .id) (.const 1)) .id))
  have hi : Computable lin_indep_eq_lem_20 := LinearRecurrenceNatNs8.pow (LinearRecurrenceNatNs8.add (LinearRecurrenceNatNs8.mul (LinearRecurrenceNatNs8.mul (.const 2) .id) hρ) (.const 1)) .id
  have hc : Computable matrixLinearDef_866 := LinearRecurrenceNatNs8.mul (LinearRecurrenceNatNs8.mul (.const 2) hi) (LinearRecurrenceNatNs8.factorial_2 hi)
  exact LinearRecurrenceNatNs8.mul (LinearRecurrenceNatNs8.factorial_2 .id)
    (LinearRecurrenceNatNs8.pow (LinearRecurrenceNatNs8.add (LinearRecurrenceNatNs8.mul hc (LinearRecurrenceNatNs8.mul .id (LinearRecurrenceNatNs8.mul (LinearRecurrenceNatNs8.mul hd (LinearRecurrenceNatNs8.mul hc hρ)) hρ))) (.const 1)) .id)

theorem MatrixCardStruct : PolynomialRingsNs46 := by
  refine ⟨fun t => IsMatrixLinearLePred68 (t * t), computable_eq_lem_1202.comp (LinearRecurrenceNatNs8.mul .id .id),
    fun κ _ _ j E t hκ hE hS e he complexAnalyticDef_42 => ?_⟩
  obtain ⟨F, adjoint, norm⟩ := hE.euclid_eq_of_matrix_inj_lem
  have abelian_heights_prop_lem_706 : F.AbelianHeightsNs130 (t * t) := fun a => by
    obtain ⟨n, n₀, hn⟩ := hS a a.2
    refine ⟨n, n₀, (AddSubgroup.mem_map_iff_mem (f := (matrixMatrixDef_220 j).subtype.toAddMonoidHom) Subtype.val_injective).1 ?_⟩
    rw [AddMonoidHom.map_closure]
    refine AddSubgroup.closure_mono (fun b hb => ?_) hn
    refine ⟨⟨b, hb.1⟩, (sq_le_sq₀ (norm_nonneg _) (Nat.cast_nonneg _)).1 ((norm _).trans_le ?_), rfl⟩
    exact_mod_cast hb.2.trans (Nat.cast_le.2 ((Nat.le_mul_self t).trans (Nat.le_self_pow two_ne_zero _)))
  obtain ⟨r, x, w, hx, hw⟩ := abelian_heights_prop_lem_706.sum_exists_of_finrank_lem
    (by rw [finrank_euclideanSpace, Fintype.card_prod]; gcongr) (e := ⟨e, he⟩) (Subtype.ext complexAnalyticDef_42)
  have key : (w : Matrix κ κ ℤ) * E⁻¹ * ∑ k, (x k : Matrix κ κ ℤ)ᵀ * E * x k =
      (IsMatrixLinearLePred68 (t * t)).factorial • e := by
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

end CoreArithmeticNs2522
