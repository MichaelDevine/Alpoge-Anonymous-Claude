import Proofs.CoreArithmetic.CoreArithmeticNs2322CoreArithmeticLePart2

noncomputable section
namespace Arithmetic2.E.CoreArithmeticNs2322
open PlacedTensorLiouville
open PlacedTensorLiouville.MatrixLinearNs1650 (ArtinGaloisJoinNs CoreArithmeticNs3364)
open PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770 (absDef_456)

private theorem core_arithmetic_eq_zero_lem_480 {𝔏 : Type} [Lattice 𝔏] [ConvexMeasureNs2062 𝔏] {a b : 𝔏} (hab : a ≤ b) : ConvexMeasureNs2062.rel a b = 0 := by
  simp [ConvexMeasureNs2062.rel, inf_eq_left.mpr hab]

theorem core_arithmetic_eq_lem_10970 : IsCoreArithmeticEqPred2842 := by
  unfold IsCoreArithmeticEqPred2842 IsCoreArithmeticLePred258
  intro h_eq_hyp_1614 h_eq_hyp_4186 h_step_hyp_2238 _ h_step_hyp_2040 hRS hW h_step_hyp_57450 T s m dp w ε L hH hε hw r hr f hf
  set S := L.ev T true r.S
  set K := L.ev T false (r.K T.o)
  set P := L.ev T false f.P
  set O := L.ev T false (.atom (.t T.o {f.ϖ} (f.g + r.θ)))
  set matrix_linear_eq_zero_of_norm_lem_2 := L.ev T true (.atom (.t r.z {f.ϖ} r.θ))
  set c := dp r.z f.ϖ * (f.g * s.N)
  obtain ⟨-, h_step_hyp_46178⟩ := hRS T hH.wf r hr
  obtain ⟨h_step_hyp_22166, h_step_hyp_17754⟩ := h_step_hyp_46178 f hf
  have h_le_hyp_9422 : absDef_456 f.P ≤ T.k := ((hW T hH.wf T.k le_rfl r hr).2.2.2.2.2.2 f hf).2.2.2.1
  have h_eq_hyp_3822 := h_step_hyp_2238 T s m hH f.P h_step_hyp_22166
  have h_eq_hyp_6792 := h_step_hyp_2238 T s m hH (.atom (.t T.o {f.ϖ} (f.g + r.θ))) ⟨h_step_hyp_17754, hH.wf.zero⟩
  have hm : 1 ≤ m := le_trans hH.wf.card.2.2 hH.k
  have log_height_finrank_log_le_lem_8 : absDef_456 (up T s false f.P) + absDef_456 (up T s false (.atom (.t T.o {f.ϖ} (f.g + r.θ)))) ≤ w := by
    have h1 := h_step_hyp_2040 T s m hH false f.P
    have h2 := h_step_hyp_2040 T s m hH false (.atom (.t T.o {f.ϖ} (f.g + r.θ)))
    have h3 : absDef_456 (ArtinGaloisJoinNs.atom (Arithmetic2.CoreArithmeticNs2806.t T.o {f.ϖ} (f.g + r.θ)) : ArtinGaloisJoinNs (Arithmetic2.CoreArithmeticNs2806 T.ι T.V)) = 1 := rfl
    have h4 : 7 * m ^ 2 * absDef_456 f.P ≤ 7 * m ^ 2 * m := Nat.mul_le_mul_left _ (h_le_hyp_9422.trans hH.k)
    have h5 : 7 * m ^ 2 * 1 ≤ 7 * m ^ 2 * m := Nat.mul_le_mul_left _ hm
    rw [h3] at h2
    calc _ ≤ 7 * m ^ 2 * absDef_456 f.P + 7 * m ^ 2 * 1 := Nat.add_le_add h1 h2
      _ ≤ 7 * m ^ 2 * m + 7 * m ^ 2 * m := Nat.add_le_add h4 h5
      _ = 14 * m ^ 3 := by ring
      _ ≤ w := hw
  have e1 := L.convex_measure_le_lem_3112 r hr f hf S (P ⊓ O) K
  have e2 := L.convex_measure_le_lem_498 r hr f hf (P ⊓ O) K
  have h_le_hyp_444 : P ⊓ O ≤ K := (h_step_hyp_57450 T s L.val r).2 f hf
  rw [core_arithmetic_eq_zero_lem_480 h_le_hyp_444, mul_zero] at e2
  have matrix_linear_eq_lem_9940 := L.convex_measure_le_lem_662 r hr f hf (up T s false f.P) (up T s false (.atom (.t T.o {f.ϖ} (f.g + r.θ)))) S
  have matrix_linear_eq_lem_662 := L.convex_measure_le_lem_3112 r hr f hf S matrix_linear_eq_zero_of_norm_lem_2 O
  have matrix_linear_eq_lem_8308 := L.convex_measure_le_lem_498 r hr f hf S P
  have core_arithmetic_eq_lem_18972 := L.convex_measure_le_lem_498 r hr f hf S matrix_linear_eq_zero_of_norm_lem_2
  have h_eq_hyp_5750 := h_eq_hyp_4186 T s m dp w ε L hH hε hw r hr f hf
  have witt_subspace_eq_lem_2668 := h_eq_hyp_1614 T s m dp w ε L hε none _ _ h_eq_hyp_3822 h_eq_hyp_6792 log_height_finrank_log_le_lem_8
  change L.primeDef_258 r f S (P ⊓ O) ≤ L.primeDef_258 r f S P + L.primeDef_258 r f S O + L.io P O at matrix_linear_eq_lem_9940
  change L.io P O ≤ 3 * w * ε at witt_subspace_eq_lem_2668
  change L.primeDef_258 r f S K ≤ c * (ConvexMeasureNs2062.rel S P + ConvexMeasureNs2062.rel S matrix_linear_eq_zero_of_norm_lem_2) + 10 * w * ε
  rw [mul_add]
  linarith

end Arithmetic2.E.CoreArithmeticNs2322
