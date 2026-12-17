module

public import Proofs.Polynomial.PolyMatrix3
public import Proofs.Polynomial.PolyMatrixExpNeZero
public import Proofs.Polynomial.PolyMatrixZmodNeZero
public import Proofs.Measure.MeasureIntegrableIntegralLe60
public import Proofs.Matrix.MatrixDetNnrealEqZero
public import Proofs.Polynomial.PolyMatrixDet37
public import Proofs.Prime.PrimeCoprimeLogEq5

@[expose] public section

noncomputable section

namespace aux_sym_10207.aux_sym_4778

open aux_sym_4249 aux_sym_4249.aux_sym_279 aux_sym_4249.aux_sym_10033 Matrix Polynomial aux_sym_10020

namespace AuxNs5834

theorem zmod_exp_ne_zero_lem : ∃ C : ℝ, ∀ (A : aux_sym_279) (d : AuxNs273 A) (k : ℕ) (F : AuxNs5834 A k) (a H : ℕ) (c : AuxStruct209 A.M)
    (κ : ℝ) (b : ℕ) (a' : Fin k → A.M.F),
    1 ≤ a → 1 ≤ H → (∀ v, |F.node v| ≤ H) → (∀ w v, F.u a w v ≠ 0) → 0 < κ → 1 ≤ b → b ∣ 2 * F.aux_sym_7579 →
      (1 / k : ℝ) * ∑ w, d.D (F.E.aux_sym_347 (aux_sym_154 (F.aux_sym_283 a w))) ≤
        ∑ v, d.D (F.E.z v) + Real.log a * F.aux_sym_10325 +
          6 * (2 * F.aux_sym_7579 : ℕ) * ∑ v, F.aux_sym_2064 v * matrixDistDef_2 c (F.E.g v) κ b (F.E.z v) (a' v) +
          2 * (2 * F.aux_sym_7579 : ℕ) / (κ * b) * ∑ v, ∑ ℓ ∈ AuxNs2728.aux_sym_5528 (F.aux_sym_8326 v).natAbs,
            F.logDef_60 v ℓ * aux_sym_9833.aux_sym_83 ℓ c (F.node v : ZMod ℓ) b +
          C * k * (2 * F.aux_sym_7579 : ℕ) ^ 2 * Real.log (Real.exp 1 * k) +
          C * k ^ 2 * (2 * F.aux_sym_7579 : ℕ) * Real.log (2 * a * H * k * (2 * F.aux_sym_7579 : ℕ)) := by
  obtain ⟨C, hC⟩ := exp_log_ne_zero_lem_6
  refine ⟨C, fun A d k F a H c κ b a' ha hH hn hu hκ hb h_step_25814 => ?_⟩
  have h_step_6994 : ∀ v ℓ, 0 ≤ F.logDef_60 v ℓ := fun v ℓ =>
    mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast ℓ.2.one_lt.le))
  obtain ⟨θ, h_step_54337, h_step_28844, hθ⟩ := aux_sym_318.zmod_sum_le_of_finset_lem c hκ hb F.aux_sym_7579 F.node (fun v ℓ => F.logDef_60 v ℓ) h_step_6994
    (fun v => AuxNs2728.aux_sym_5528 (F.aux_sym_8326 v).natAbs)
  have hdisc : ∀ v, F.aux_sym_8326 v ≠ 0 := by
    intro v
    unfold AuxNs5834.aux_sym_8326 AuxNs5834.polyFinsetProdDef_3
    rw [Polynomial.eval_prod, Finset.prod_ne_zero_iff]
    intro w hw
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    exact sub_ne_zero.2 fun h => Finset.ne_of_mem_erase hw (F.inj h).symm
  have hΛ : ∀ v, 0 ≤ F.aux_sym_2064 v := fun v =>
    Real.log_nonneg (by exact_mod_cast Int.one_le_abs (hdisc v))
  have hB : Antitone (auxDef_5093 c κ F.aux_sym_7579 θ) := by
    intro i j hij
    have hij' : (i : ℝ) ≤ j := by exact_mod_cast hij
    exact c.anti (mul_le_mul_of_nonneg_left (by linarith) hκ.le)
  have hfin : ∀ i, (auxDef_5093 c κ F.aux_sym_7579 θ i).AuxNs586 := fun i => c.deg _
  have hloc := F.zmod_sum_le_lem_7 d hb h_step_25814 hB hfin
  have h_step_20283 := hC A d k F a H ha hH hn hu
  have hz : ∀ v, AuxNs2652 (F.E.z v) F.aux_sym_7579 := fun v => by
    have h := F.E.int v
    rwa [F.aux_sym_3438 v] at h
  have h_step_23054 : ∀ v, _ := fun v => le_of_matrix_det_lem_47 A.mass c (F.E.det v) hκ hb h_step_25814 h_step_54337 h_step_28844 (hz v) (a' v)
  have hΔ : ∀ v, 0 ≤ matrixDistDef_2 c (F.E.g v) κ b (F.E.z v) (a' v) := fun v => by
    unfold matrixDistDef_2
    positivity
  have hR : (0 : ℝ) ≤ ((2 * F.aux_sym_7579 : ℕ) : ℝ) := Nat.cast_nonneg _
  have h1 : ∑ v, F.aux_sym_2064 v * aux_sym_2804 (F.aux_sym_9445 v) ^ 2 ≤ sumDef_67 F.aux_sym_7579 b (auxDef_5093 c κ F.aux_sym_7579 θ) * ∑ v, F.aux_sym_2064 v +
      2 * ((2 * F.aux_sym_7579 : ℕ) : ℝ) * ∑ v, F.aux_sym_2064 v * matrixDistDef_2 c (F.E.g v) κ b (F.E.z v) (a' v) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun v _ => ?_
    have h := mul_le_mul_of_nonneg_left (h_step_23054 v).2 (hΛ v)
    have hzs : F.aux_sym_9445 v = (F.E.z v).aux_sym_366 F.aux_sym_7579 := rfl
    rw [hzs]
    nlinarith [h]
  have h2 : 2 * ((2 * F.aux_sym_7579 : ℕ) : ℝ) * ∑ v, F.aux_sym_2064 v * F.delta b (auxDef_5093 c κ F.aux_sym_7579 θ) v ≤
      2 * ((2 * F.aux_sym_7579 : ℕ) : ℝ) * ∑ v, F.aux_sym_2064 v * matrixDistDef_2 c (F.E.g v) κ b (F.E.z v) (a' v) :=
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (h_step_23054 v).1 (hΛ v))
      (by positivity)
  have h3 : 0 ≤ ((2 * F.aux_sym_7579 : ℕ) : ℝ) * ∑ v, F.aux_sym_2064 v * matrixDistDef_2 c (F.E.g v) κ b (F.E.z v) (a' v) :=
    mul_nonneg hR (Finset.sum_nonneg fun v _ => mul_nonneg (hΛ v) (hΔ v))
  have h4 := mul_le_mul_of_nonneg_left hθ (by positivity : (0 : ℝ) ≤ 2 * ((2 * F.aux_sym_7579 : ℕ) : ℝ))
  have h5 : 2 * ((2 * F.aux_sym_7579 : ℕ) : ℝ) * ((∑ v, ∑ ℓ ∈ AuxNs2728.aux_sym_5528 (F.aux_sym_8326 v).natAbs,
        F.logDef_60 v ℓ * aux_sym_9833.aux_sym_83 ℓ c (F.node v : ZMod ℓ) b) / (κ * b)) =
      2 * ((2 * F.aux_sym_7579 : ℕ) : ℝ) / (κ * b) * ∑ v, ∑ ℓ ∈ AuxNs2728.aux_sym_5528 (F.aux_sym_8326 v).natAbs,
        F.logDef_60 v ℓ * aux_sym_9833.aux_sym_83 ℓ c (F.node v : ZMod ℓ) b := by ring
  linarith [h_step_20283, hloc, h1, h2, h3, h4, h5]

theorem zmod_dist_ne_zero_lem_2 : ∃ C : ℝ, ∀ (A : aux_sym_279) (d : AuxNs273 A) (k : ℕ) (F : AuxNs5834 A k) (a H : ℕ) (k' : ℕ)
    (D' : aux_sym_10033.AuxStruct29 A.M k') (b : ℕ),
    1 ≤ a → 1 ≤ H → (∀ v, |F.node v| ≤ H) → (∀ w v, F.u a w v ≠ 0) → 2 ≤ k' → 1 ≤ b → b ∣ 2 * F.aux_sym_7579 →
    (∀ v, D'.aux_sym_10349 (aux_sym_1536 (F.E.g v))) →
      (1 / k : ℝ) * ∑ w, d.D (F.E.aux_sym_347 (aux_sym_154 (F.aux_sym_283 a w))) ≤
        ∑ v, d.D (F.E.z v) + Real.log a * F.aux_sym_10325 +
          6 * (2 * F.aux_sym_7579 : ℕ) * ∑ v, F.aux_sym_2064 v *
            (2 * dist (F.E.z v) (((k' : NNReal))⁻¹ • D'.aux_sym_228.aux_sym_347 (aux_sym_1536 (F.E.g v))) + b) +
          2 * (2 * F.aux_sym_7579 : ℕ) / ((k' : ℝ) * b) * ∑ v, ∑ ℓ ∈ AuxNs2728.aux_sym_5528 (F.aux_sym_8326 v).natAbs,
            F.logDef_60 v ℓ * aux_sym_9833.aux_sym_83 ℓ D'.aux_sym_228 (F.node v : ZMod ℓ) b +
          C * k * (2 * F.aux_sym_7579 : ℕ) ^ 2 * Real.log (Real.exp 1 * k) +
          C * k ^ 2 * (2 * F.aux_sym_7579 : ℕ) * Real.log (2 * a * H * k * (2 * F.aux_sym_7579 : ℕ)) := by
  obtain ⟨C, hC⟩ := zmod_exp_ne_zero_lem
  refine ⟨C, fun A d k F a H k' D' b ha hH hn hu hk' hb h_step_25814 hoff => ?_⟩
  have aux_sym_6142 : (0 : ℝ) < k' := by exact_mod_cast (by omega : 0 < k')
  have h := hC A d k F a H D'.aux_sym_228 (k' : ℝ) b (fun v => ((k' : NNReal))⁻¹ • D'.aux_sym_228.aux_sym_347 (aux_sym_1536 (F.E.g v)))
    ha hH hn hu aux_sym_6142 hb h_step_25814
  have aux_sym_5102 : ∀ v, matrixDistDef_2 D'.aux_sym_228 (F.E.g v) (k' : ℝ) b (F.E.z v)
      (((k' : NNReal))⁻¹ • D'.aux_sym_228.aux_sym_347 (aux_sym_1536 (F.E.g v))) =
        2 * dist (F.E.z v) (((k' : NNReal))⁻¹ • D'.aux_sym_228.aux_sym_347 (aux_sym_1536 (F.E.g v))) + b := by
    intro v
    unfold matrixDistDef_2
    have hc := AuxNs153.nnreal_eq_zero_of_matrix_det_lem A.mass D' hk' (F.E.det v) (hoff v)
    push_cast at hc ⊢
    rw [hc]
    ring
  simp only [aux_sym_5102] at h
  exact h

end AuxNs5834

end aux_sym_10207.aux_sym_4778
