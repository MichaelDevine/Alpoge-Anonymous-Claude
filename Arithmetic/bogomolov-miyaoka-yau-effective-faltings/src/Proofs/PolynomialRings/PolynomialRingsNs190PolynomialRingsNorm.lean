import Proofs.LinearRecurrence.PolynomialRingsNs190ArtinGaloisStruct12
import Proofs.TensorLiouville.LinearRecurrenceNs130SeparableAbsExists

noncomputable section

open Set Filter Topology Metric Polynomial

namespace Arithmetic2.MilnorWood.WittSubspaceLawsNs2.PolynomialRingsNs190
open MatrixLinearNs116
open Hyperbolic (Space2 matrixNormSumDef)

theorem polynomial_rings_prop_of_norm_sum_lem {X ι : Type} [TopologicalSpace X] [Fintype ι] {n : ℕ} {V : MatrixLinearNs626 X n} {f : X → ℂ}
    {F : ι → X → ℂ} (hf : V.ComplexAnalyticNs154 f) (hF : ∀ i, V.MatrixLinearNs1264 (F i)) (h : ∀ x ∈ V.Ω, ‖f x‖ ≤ ∑ i, ‖F i x‖) :
    V.MatrixLinearNs1264 f := by
  obtain ⟨a, C, -, hb⟩ := mvpoly_poly_tot_deg_exists_lem_26 hF
  refine ⟨hf, a, Fintype.card ι * C, fun x hx => (mul_le_mul_of_nonneg_left (h x hx) (by positivity)).trans ?_⟩
  rw [Finset.mul_sum, mul_assoc, ← nsmul_eq_mul]
  exact Finset.sum_le_card_nsmul _ _ _ fun i _ => hb i x hx

variable {B : Type} [TopologicalSpace B] {k d : ℕ} {U : MatrixLinearNs626 B 1} {u : B → Plane k d} {Q : MvPolynomial (Fin 2) ℂ}

theorem mvpoly_poly_eq_lem_606 {f : B → ℂ} (hf : U.MatrixLinearNs1264 f)
    (h : (mvpolyPolyAbsDef_24 U u (MvPolynomial.rename (fun _ => 0) U.Δ * Q)).ComplexAnalyticNs154 fun z => f z.1) :
    (mvpolyPolyAbsDef_24 U u (MvPolynomial.rename (fun _ => 0) U.Δ * Q)).MatrixLinearNs1264 fun z => f z.1 := by
  obtain ⟨a, C, hC, hb⟩ := (mvpoly_poly_tot_deg_exists_lem_40 hf).exists
  obtain ⟨K, hK, hQ⟩ := MatrixLinearNs116.exp_norm_le_of_mvpoly_poly_lem Q
  refine polynomial_rings_prop_of_mvpoly_poly_lem_1110 h (a := a) (m := a * (U.Δ.totalDegree + 1) + Q.totalDegree * a) (C := C * K ^ a) fun z hz => ?_
  have h1 := hb z.1 hz.1
  have h2 := linear_recurrence_le_lem_12 ![U.p z.1 0, z.2.1]
  have h3 := hQ ![U.p z.1 0, z.2.1]
  have h4 := polynomial_rings_le_lem_1180 (U.p z.1)
  rw [linear_recurrence_eq_lem_70] at h2
  have h5 := h4.trans h2
  change ‖MvPolynomial.eval ![U.p z.1 0, z.2.1] (_ * _)‖ ^ a * ‖f z.1‖ ≤ _ * (1 + matrixNormSumDef ![U.p z.1 0, z.2.1]) ^ _
  rw [map_mul, mvpoly_poly_eq_lem_2110, linear_recurrence_eq_lem_70, norm_mul, mul_pow, mul_right_comm, pow_add, mul_mul_mul_comm, pow_mul _ _ a,
    ← mul_pow]
  exact mul_le_mul (h1.trans (by gcongr)) (by gcongr) (by positivity) (by positivity)

theorem polynomial_rings_eq_of_mvpoly_poly_lem_760 {Δ : MvPolynomial (Fin 2) ℂ} (hk : 0 < k) (h : (mvpolyPolyAbsDef_24 U u Δ).ComplexAnalyticNs154 fun z => z.2.2)
    (hu : ∀ p, (mvpolyPolyAbsDef_24 U u Δ).MatrixLinearNs1264 fun z => (u z.1).1 p) : (mvpolyPolyAbsDef_24 U u Δ).MatrixLinearNs1264 fun z => z.2.2 := by
  have hT : (mvpolyPolyAbsDef_24 U u Δ).MatrixLinearNs1264 fun z => z.2.1 :=
    polynomial_rings_eq_lem_742 (mvpoly_poly_eq_lem_316 (MvPolynomial.X 1)) fun z _ => MvPolynomial.eval_X 1
  refine polynomial_rings_prop_of_norm_sum_lem (ι := Option (Option (CoreArithmeticNs30 k))) (F := fun o z => o.elim 1 fun o =>
    o.elim (z.2.1 ^ (k + 1)) fun p => (u z.1).1 p * z.2.1 ^ (p.1.1 : ℕ)) h ?_ fun z hz => ?_
  · rintro (_ | _ | p)
    exacts [polynomial_rings_eq_lem_2060 1, matrix_linear_eq_lem_12052 hT _, polynomial_rings_eq_lem_1782 (hu p) (matrix_linear_eq_lem_12052 hT _)]
  · simpa [Fintype.sum_option] using LinearRecurrenceNs130.coeff_nat_deg_le_of_poly_lem_30 hk hz.2.2

end Arithmetic2.MilnorWood.WittSubspaceLawsNs2.PolynomialRingsNs190
