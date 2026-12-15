import Proofs.WittSubspace.CoreArithmeticNs2522MatrixMatrix44
import Proofs.LinearRecurrence.LinearRecurrenceNatNs8NatIdPart2

namespace CoreArithmeticNs2522

theorem core_arithmetic_prop_of_computable_lem_4 {k : ℕ → ℕ → ℕ} (hk : Computable₂ k) (bound : IsComputableExistsPred72) (kernel : IsMvpolyPolyMatrixNeZeroPred10)
    (nat_deg_ne_zero_of_coeff_lem : IsLogHeightExistsPred) (dense : AbelianHeightsNs196) (equations : PolynomialRingsNs504 k) (core_arithmetic_eq_lem_18102 : PolynomialRingsNs70) : IsComputableEqPred := by
  intro e C matrix_linear_dvd_of_ideal_prime_lem
  obtain ⟨N, c, hN, hc, h⟩ := bound
  obtain ⟨m, r, hm, hd⟩ := core_arithmetic_eq_lem_18102 e k
  have main : IsWittSubspaceNeZeroPred26 (fun g => N g * (m g (N g) + 1)) fun g d =>
      r g (N g) * (c g (N g * (m g (N g) + 1)) + 1) * d + ((List.range (r g (N g))).map fun n => C n d).sum := fun g =>
    have ⟨a, b, i, t⟩ := h g
    have z := mul_ne_zero a (m g (N g)).succ_ne_zero
    ⟨z, b.mul_right _, hd C matrix_linear_dvd_of_ideal_prime_lem kernel nat_deg_ne_zero_of_coeff_lem dense equations g _ _ a
      (even_iff_two_dvd.2 ((by norm_num : 2 ∣ 8).trans b)) i (t _ z (dvd_mul_right _ _))⟩
  refine ⟨⟨_, _, main, fun hC g => ?_⟩, fun he hC => ?_⟩
  · exact LinearRecurrenceNs142.LinearRecurrenceNatNs8.add (by fun_prop) (LinearRecurrenceNs142.LinearRecurrenceNatNs8.computable_eq_lem_1308 (LinearRecurrenceNs142.LinearRecurrenceNatNs8.map (by fun_prop) (hC.comp .snd .fst)))
  · obtain ⟨cm, cr⟩ := hm he hk
    have matrixDef_390 : Computable fun g => N g * (m g (N g) + 1) := LinearRecurrenceNs142.LinearRecurrenceNatNs8.mul hN (LinearRecurrenceNs142.LinearRecurrenceNatNs8.add (cm.comp .id hN) (.const 1))
    have matrixDef_284 : Computable fun x : ℕ × ℕ => r x.1 (N x.1) := (cr.comp .id hN).comp .fst
    refine ⟨_, _, matrixDef_390, ?_, main⟩
    exact LinearRecurrenceNs142.LinearRecurrenceNatNs8.add (LinearRecurrenceNs142.LinearRecurrenceNatNs8.mul (LinearRecurrenceNs142.LinearRecurrenceNatNs8.mul matrixDef_284 (LinearRecurrenceNs142.LinearRecurrenceNatNs8.add ((hc.comp .id matrixDef_390).comp .fst) (.const 1))) .snd)
      (LinearRecurrenceNs142.LinearRecurrenceNatNs8.computable_eq_lem_1308 (LinearRecurrenceNs142.LinearRecurrenceNatNs8.map (LinearRecurrenceNs142.LinearRecurrenceNatNs8.computable_eq_lem_14 matrixDef_284) (h := fun x n => C n x.2) (hC.comp .snd (Computable.snd.comp .fst))))

end CoreArithmeticNs2522
