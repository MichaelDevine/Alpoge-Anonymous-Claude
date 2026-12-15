import Proofs.ArtinGalois.CoreArithmeticNs3662MatrixLinear1382
import Proofs.MatrixLinear.CoreArithmeticNs3662ArtinGaloisEq

namespace Arithmetic2.CoreArithmeticNs3662

open scoped Classical

namespace CoreArithmeticNs3714

variable {k : Type} [Field k] [MatrixLinearNs232 k (RatFunc k)]

private theorem core_arithmetic_ne_lem_124 (hC : ArtinGaloisStruct412) {P : Place k (RatFunc k)}
    (hP : P.nat_deg_exists_lem RatFunc.X = -1) (c : k) : (RatFunc.X : RatFunc k) ≠ algebraMap k (RatFunc k) c := by
  intro h
  rw [h] at hP
  by_cases hc : c = 0
  · rw [hc, map_zero, Place.artin_galois_eq_zero_lem_4] at hP
    exact absurd hP (by norm_num)
  · rw [hC k (RatFunc k) P c hc] at hP
    exact absurd hP (by norm_num)

private theorem core_arithmetic_eq_lem_9372 (hK : ArtinGaloisStruct500) (hM : ArtinGaloisStruct316) (Φ : Frame k (RatFunc k))
    (hx : Φ.x = RatFunc.X) {P : Place k (RatFunc k)} (hP : P.nat_deg_exists_lem RatFunc.X = -1) :
    Φ.K P = -2 := by
  have h_step_hyp_61424 : (RatFunc.X : RatFunc k) ≠ 0 := by
    intro h
    rw [h, Place.artin_galois_eq_zero_lem_4] at hP
    exact absurd hP (by norm_num)
  have hz : P.nat_deg_exists_lem (RatFunc.X : RatFunc k)⁻¹ = 1 := by
    rw [P.artin_galois_eq_lem_9850 hM h_step_hyp_61424, hP]; rfl
  rw [hK k (RatFunc k) Φ P _ hz, Derivation.leibniz_inv, ← hx, Φ.hD, smul_eq_mul, mul_one, hx,
    P.artin_galois_eq_lem_102 hM, P.artin_galois_eq_lem_18 hM (inv_ne_zero h_step_hyp_61424), hz]
  norm_num

private theorem core_arithmetic_eq_zero_lem_594 (hK : ArtinGaloisStruct500) (hM : ArtinGaloisStruct316) (Φ : Frame k (RatFunc k))
    (hx : Φ.x = RatFunc.X) {P : Place k (RatFunc k)} {a : k}
    (hP : P.nat_deg_exists_lem (RatFunc.X - algebraMap k (RatFunc k) a) = 1) : Φ.K P = 0 := by
  rw [hK k (RatFunc k) Φ P _ hP, map_sub, Derivation.map_algebraMap, sub_zero, ← hx, Φ.hD,
    P.artin_galois_eq_zero_lem_10 hM]
  rfl

end CoreArithmeticNs3714

theorem core_arithmetic_eq_lem_11522 : IsArtinGaloisEqPred296 := by
  intro h_step_hyp_59878 hPl h_step_hyp_31798 hK hM _hA hC h_step_hyp_23996 h_step_hyp_39184 h_step_hyp_39358 k _ _ _
  have : MatrixLinearNs232 k (RatFunc k) := h_step_hyp_59878 k
  refine ⟨this, ?_⟩
  obtain ⟨core_arithmetic_eq_lem_7230, -, ⟨Pinf, h_sum_le_hyp_18, huniq⟩⟩ := hPl k
  obtain ⟨D, hD⟩ := h_step_hyp_39358 k (RatFunc k) RatFunc.X (CoreArithmeticNs3714.core_arithmetic_ne_lem_124 hC h_sum_le_hyp_18)
  let Φ : Frame k (RatFunc k) := ⟨RatFunc.X, D, hD⟩
  have h_step_hyp_32 : Φ.K = Finsupp.single Pinf (-2) := by
    ext P
    by_cases hP : P = Pinf
    · subst hP
      rw [Finsupp.single_eq_same]
      exact CoreArithmeticNs3714.core_arithmetic_eq_lem_9372 hK hM Φ rfl h_sum_le_hyp_18
    · rw [Finsupp.single_eq_of_ne hP]
      rcases core_arithmetic_eq_lem_7230 P with ⟨a, ha⟩ | h
      · exact CoreArithmeticNs3714.core_arithmetic_eq_zero_lem_594 hK hM Φ rfl ha
      · exact absurd (huniq P h) hP
  have h := h_step_hyp_31798 k (RatFunc k) Φ
  rw [h_step_hyp_32, SchemesCurvesNs8.deg_ne_lem, Finsupp.sum_single_index rfl] at h
  omega

end Arithmetic2.CoreArithmeticNs3662
