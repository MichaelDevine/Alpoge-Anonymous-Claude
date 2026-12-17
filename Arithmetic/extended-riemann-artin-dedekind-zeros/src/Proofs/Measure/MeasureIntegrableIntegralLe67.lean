module
public import Proofs.Measure.MeasureIntegrableZmodEqZero

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs4689.AuxNs5280

open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 aux_sym_10207.AuxNs829 aux_sym_10207.AuxNs214 aux_sym_10207.AuxNs4689

variable {p : ℕ} [Fact p.Prime] {r n : ℕ}

theorem finset_sum_le_of_zmod_lem_4 (hW : aux_sym_9833.auxDef_5356) (hp : 7 ≤ p) (L : NnrealStruct2 p n) {N : Finset (OnePoint (ZMod p))}
    (hN : N.card = 3) {B : Set ℝ} (hB : measurableDef L B) :
    ∑ j ∈ Finset.range n, integralZmodPrimeDef_2 p r N (fun _ => L.a • L.b) (fun _ => L.a • L.c) j ≤
      primeSumDef p n (nnrealIndicatorDef_4 r L.a L.b L.c) (nnrealIndicatorDef_4 r L.a L.b L.c) +
        ∑ e ∈ finsetDef_406 L.a L.lo, primeSumDef p n (nnrealIndicatorDef_2 r L.a L.c L.aux_sym_7644 B e) (nnrealIndicatorDef_2 r L.a L.c L.aux_sym_7644 B e) +
          primeSumDef p n (nnrealIndicatorDef_8 r L.a L.lo L.b L.c B) (nnrealIndicatorDef_8 r L.a L.lo L.b L.c B) + aux_decl_862 p r n := by
  haveI : IsFiniteMeasure (measureEnnrealDef p) := aux_sym_9833.AuxNs257.aux_lem_18775
  have h_step_6216 := AuxNs4331.aux_lem_10648 (r := r) L
  have h_step_16490 := fun e => AuxNs4331.of_measurable_lem_25 (r := r) L hB.1 e
  have h_step_13241 := AuxNs4331.of_measurable_lem_18 (r := r) L hB.1
  have h_step_8739 : ∀ t : aux_decl_584 r, primeSumDef p n t t =
      ∑ j ∈ Finset.range n, ∑ i : Fin (r + 1), ∫ μ in aux_decl_165 p, (t i j μ : ℝ) ^ 2 ∂measureEnnrealDef p := by
    intro t
    simp only [primeSumDef, aux_sym_9833.Cone.aux_decl_156, aux_sym_9833.Cone.MeasurableMeasureNs26.integral_eq_of_nnreal_lem_3]
    exact Finset.sum_comm
  have h_step_41930 : (measureEnnrealDef p).real (aux_decl_165 p) ≤ Real.log p :=
    (measureReal_mono (Set.subset_univ _)).trans_eq aux_sym_9833.AuxNs257.log_eq_lem_102
  have hc0 : (0 : ℝ) ≤ (r + 1) * (r : ℝ) ^ 2 := by positivity
  have h_step_24235 : ∀ j, integralZmodPrimeDef_2 p r N (fun _ => L.a • L.b) (fun _ => L.a • L.c) j ≤
      ∑ i : Fin (r + 1), ∫ μ in aux_decl_165 p, (nnrealIndicatorDef_4 r L.a L.b L.c i j μ : ℝ) ^ 2 ∂measureEnnrealDef p +
        ∑ e ∈ finsetDef_406 (L.a : ℝ) L.lo, ∑ i : Fin (r + 1), ∫ μ in aux_decl_165 p, (nnrealIndicatorDef_2 r L.a L.c L.aux_sym_7644 B e i j μ : ℝ) ^ 2 ∂measureEnnrealDef p +
          ∑ i : Fin (r + 1), ∫ μ in aux_decl_165 p, (nnrealIndicatorDef_8 r L.a L.lo L.b L.c B i j μ : ℝ) ^ 2 ∂measureEnnrealDef p +
            (r + 1) * (r : ℝ) ^ 2 * Real.log p := by
    intro j
    have h_step_27446 : Integrable (fun μ => ∑ i : Fin (r + 1), (nnrealIndicatorDef_4 r L.a L.b L.c i j μ : ℝ) ^ 2)
        ((measureEnnrealDef p).restrict (aux_decl_165 p)) :=
      integrable_finset_sum _ fun i _ => integrable_lem_2 h_step_6216 i j
    have iL : Integrable (fun μ => ∑ e ∈ finsetDef_406 (L.a : ℝ) L.lo, ∑ i : Fin (r + 1),
        (nnrealIndicatorDef_2 r L.a L.c L.aux_sym_7644 B e i j μ : ℝ) ^ 2) ((measureEnnrealDef p).restrict (aux_decl_165 p)) :=
      integrable_finset_sum _ fun e _ => integrable_finset_sum _ fun i _ => integrable_lem_2 (h_step_16490 e) i j
    have iC : Integrable (fun μ => ∑ i : Fin (r + 1), (nnrealIndicatorDef_8 r L.a L.lo L.b L.c B i j μ : ℝ) ^ 2)
        ((measureEnnrealDef p).restrict (aux_decl_165 p)) :=
      integrable_finset_sum _ fun i _ => integrable_lem_2 h_step_13241 i j
    have h_step_21910 : Integrable (fun μ => ∑ i : Fin (r + 1), (nnrealIndicatorDef_4 r L.a L.b L.c i j μ : ℝ) ^ 2 +
        ∑ e ∈ finsetDef_406 (L.a : ℝ) L.lo, ∑ i : Fin (r + 1), (nnrealIndicatorDef_2 r L.a L.c L.aux_sym_7644 B e i j μ : ℝ) ^ 2)
        ((measureEnnrealDef p).restrict (aux_decl_165 p)) := h_step_27446.add iL
    have h_step_29850 : Integrable (fun μ => ∑ i : Fin (r + 1), (nnrealIndicatorDef_4 r L.a L.b L.c i j μ : ℝ) ^ 2 +
        ∑ e ∈ finsetDef_406 (L.a : ℝ) L.lo, ∑ i : Fin (r + 1), (nnrealIndicatorDef_2 r L.a L.c L.aux_sym_7644 B e i j μ : ℝ) ^ 2 +
          ∑ i : Fin (r + 1), (nnrealIndicatorDef_8 r L.a L.lo L.b L.c B i j μ : ℝ) ^ 2) ((measureEnnrealDef p).restrict (aux_decl_165 p)) :=
      h_step_21910.add iC
    have hmono : integralZmodPrimeDef_2 p r N (fun _ => L.a • L.b) (fun _ => L.a • L.c) j ≤
        ∫ μ in aux_decl_165 p, (∑ i : Fin (r + 1), (nnrealIndicatorDef_4 r L.a L.b L.c i j μ : ℝ) ^ 2 +
          ∑ e ∈ finsetDef_406 (L.a : ℝ) L.lo, ∑ i : Fin (r + 1), (nnrealIndicatorDef_2 r L.a L.c L.aux_sym_7644 B e i j μ : ℝ) ^ 2 +
            ∑ i : Fin (r + 1), (nnrealIndicatorDef_8 r L.a L.lo L.b L.c B i j μ : ℝ) ^ 2 + (r + 1) * (r : ℝ) ^ 2) ∂measureEnnrealDef p := by
      unfold integralZmodPrimeDef_2
      refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun μ => Finset.sum_nonneg fun i _ => sq_nonneg _)
        (h_step_29850.add (integrable_const _)) ?_
      filter_upwards [ae_restrict_mem aux_sym_9833.Cone.measurable_lem_43] with μ hμ
      exact aux_le_lem_3570 hW hp L hN hB j hμ
    have aux_sym_898 : ∫ μ in aux_decl_165 p, (∑ i : Fin (r + 1), (nnrealIndicatorDef_4 r L.a L.b L.c i j μ : ℝ) ^ 2 +
          ∑ e ∈ finsetDef_406 (L.a : ℝ) L.lo, ∑ i : Fin (r + 1), (nnrealIndicatorDef_2 r L.a L.c L.aux_sym_7644 B e i j μ : ℝ) ^ 2 +
            ∑ i : Fin (r + 1), (nnrealIndicatorDef_8 r L.a L.lo L.b L.c B i j μ : ℝ) ^ 2 + (r + 1) * (r : ℝ) ^ 2) ∂measureEnnrealDef p =
        ∫ μ in aux_decl_165 p, ∑ i : Fin (r + 1), (nnrealIndicatorDef_4 r L.a L.b L.c i j μ : ℝ) ^ 2 ∂measureEnnrealDef p +
          ∫ μ in aux_decl_165 p, ∑ e ∈ finsetDef_406 (L.a : ℝ) L.lo, ∑ i : Fin (r + 1), (nnrealIndicatorDef_2 r L.a L.c L.aux_sym_7644 B e i j μ : ℝ) ^ 2 ∂measureEnnrealDef p +
            ∫ μ in aux_decl_165 p, ∑ i : Fin (r + 1), (nnrealIndicatorDef_8 r L.a L.lo L.b L.c B i j μ : ℝ) ^ 2 ∂measureEnnrealDef p +
              (measureEnnrealDef p).real (aux_decl_165 p) * ((r + 1) * (r : ℝ) ^ 2) := by
      rw [integral_add h_step_29850 (integrable_const _), integral_add h_step_21910 iC, integral_add h_step_27446 iL, setIntegral_const,
        smul_eq_mul]
    have aux_sym_2954 : ∫ μ in aux_decl_165 p, ∑ i : Fin (r + 1), (nnrealIndicatorDef_4 r L.a L.b L.c i j μ : ℝ) ^ 2 ∂measureEnnrealDef p =
        ∑ i : Fin (r + 1), ∫ μ in aux_decl_165 p, (nnrealIndicatorDef_4 r L.a L.b L.c i j μ : ℝ) ^ 2 ∂measureEnnrealDef p :=
      integral_finset_sum _ fun i _ => integrable_lem_2 h_step_6216 i j
    have eL : ∫ μ in aux_decl_165 p, ∑ e ∈ finsetDef_406 (L.a : ℝ) L.lo, ∑ i : Fin (r + 1),
          (nnrealIndicatorDef_2 r L.a L.c L.aux_sym_7644 B e i j μ : ℝ) ^ 2 ∂measureEnnrealDef p =
        ∑ e ∈ finsetDef_406 (L.a : ℝ) L.lo, ∑ i : Fin (r + 1), ∫ μ in aux_decl_165 p, (nnrealIndicatorDef_2 r L.a L.c L.aux_sym_7644 B e i j μ : ℝ) ^ 2 ∂measureEnnrealDef p :=
      (integral_finset_sum _ fun e _ => integrable_finset_sum _ fun i _ => integrable_lem_2 (h_step_16490 e) i j).trans
        (Finset.sum_congr rfl fun e _ => integral_finset_sum _ fun i _ => integrable_lem_2 (h_step_16490 e) i j)
    have aux_sym_2158 : ∫ μ in aux_decl_165 p, ∑ i : Fin (r + 1), (nnrealIndicatorDef_8 r L.a L.lo L.b L.c B i j μ : ℝ) ^ 2 ∂measureEnnrealDef p =
        ∑ i : Fin (r + 1), ∫ μ in aux_decl_165 p, (nnrealIndicatorDef_8 r L.a L.lo L.b L.c B i j μ : ℝ) ^ 2 ∂measureEnnrealDef p :=
      integral_finset_sum _ fun i _ => integrable_lem_2 h_step_13241 i j
    linarith [mul_le_mul_of_nonneg_right h_step_41930 hc0]
  have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.range n) => h_step_24235 j
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  have hswap : ∑ j ∈ Finset.range n, ∑ e ∈ finsetDef_406 (L.a : ℝ) L.lo, ∑ i : Fin (r + 1),
        ∫ μ in aux_decl_165 p, (nnrealIndicatorDef_2 r L.a L.c L.aux_sym_7644 B e i j μ : ℝ) ^ 2 ∂measureEnnrealDef p =
      ∑ e ∈ finsetDef_406 (L.a : ℝ) L.lo, ∑ j ∈ Finset.range n, ∑ i : Fin (r + 1),
        ∫ μ in aux_decl_165 p, (nnrealIndicatorDef_2 r L.a L.c L.aux_sym_7644 B e i j μ : ℝ) ^ 2 ∂measureEnnrealDef p :=
    Finset.sum_comm
  have hL : ∑ e ∈ finsetDef_406 (L.a : ℝ) L.lo, primeSumDef p n (nnrealIndicatorDef_2 r L.a L.c L.aux_sym_7644 B e) (nnrealIndicatorDef_2 r L.a L.c L.aux_sym_7644 B e) =
      ∑ e ∈ finsetDef_406 (L.a : ℝ) L.lo, ∑ j ∈ Finset.range n, ∑ i : Fin (r + 1),
        ∫ μ in aux_decl_165 p, (nnrealIndicatorDef_2 r L.a L.c L.aux_sym_7644 B e i j μ : ℝ) ^ 2 ∂measureEnnrealDef p :=
    Finset.sum_congr rfl fun e _ => h_step_8739 _
  have hH := h_step_8739 (nnrealIndicatorDef_4 r L.a L.b L.c)
  have hC := h_step_8739 (nnrealIndicatorDef_8 r L.a L.lo L.b L.c B)
  unfold aux_decl_862
  linarith

end aux_sym_10207.AuxNs4689.AuxNs5280

namespace aux_sym_10207.AuxNs4689.AuxNs4331

open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 aux_sym_10207.AuxNs829 aux_sym_10207.AuxNs214 aux_sym_10207.AuxNs4689

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (S : aux_sym_10109 D) {r n : ℕ}
  {Z : aux_sym_1797 → Fin (r + 1) → ZMod (p ^ n)}

theorem sum_le_of_zmod_finset_lem_6 (hW : aux_sym_9833.auxDef_5356) (hn : 1 ≤ n) (hp : 7 ≤ p) (hrp : r < p) (L : NnrealStruct2 p n)
    {N : Finset (OnePoint (ZMod p))} (hN : N.card = 3) (ℓ : OnePoint (ZMod p) → AuxNs269)
    (hℓ : ∀ v, (ℓ v).aux_sym_205 p = v) {Δ : Type} {Z' : aux_sym_1797 → Δ} {y : OnePoint (ZMod p) → W.M.F}
    (hy : ∀ v ∈ N, aux_sym_34 Z' (y v)) (aux_sym_5944 : AuxNs2909 Z) (h_step_29191 : Indep Z Z') {B : Set ℝ} (hB : measurableDef L B) (s : AuxNs269) :
    aux_sym_2804 (zmodFinsetDef_15 S L r N ℓ y Z s) ^ 2 ≤
      primeSumDef p n (nnrealIndicatorDef_4 r L.a L.b L.c) (nnrealIndicatorDef_4 r L.a L.b L.c) +
        ∑ e ∈ finsetDef_406 L.a L.lo, primeSumDef p n (nnrealIndicatorDef_2 r L.a L.c L.aux_sym_7644 B e) (nnrealIndicatorDef_2 r L.a L.c L.aux_sym_7644 B e) +
          primeSumDef p n (nnrealIndicatorDef_8 r L.a L.lo L.b L.c B) (nnrealIndicatorDef_8 r L.a L.lo L.b L.c B) +
            aux_sym_2804 (aux_sym_312 p N y (s.aux_sym_205 p)) ^ 2 + aux_decl_862 p r n := by
  have hnorm : aux_sym_2804 (zmodFinsetDef_15 S L r N ℓ y Z s) ^ 2 ≤
      ∑ j ∈ Finset.range n, integralZmodPrimeDef_2 p r N (fun _ => L.a • L.b) (fun _ => L.a • L.c) j +
        aux_sym_2804 (aux_sym_312 p N y (s.aux_sym_205 p)) ^ 2 := by
    have h := finset_sum_le_of_zmod_lem_3 S hW hn aux_sym_5944 h_step_29191 N (fun _ => L.a • L.b) (fun _ => L.a • L.c)
      (fun _ => AuxNs3473.of_nnreal_lem_244 L.fld_371 L.fld_2396 L.a)
      (fun _ => AuxNs3473.of_nnreal_lem_244 L.fld_1563 L.fld_2396 L.a) ℓ hℓ hy (s.aux_sym_205 p)
    rw [zmodFinsetDef_15, AuxNs5280.aux_eq_lem_5692]
    exact h
  have hsum := AuxNs5280.finset_sum_le_of_zmod_lem_4 (r := r) hW hp L hN hB
  linarith

end aux_sym_10207.AuxNs4689.AuxNs4331
