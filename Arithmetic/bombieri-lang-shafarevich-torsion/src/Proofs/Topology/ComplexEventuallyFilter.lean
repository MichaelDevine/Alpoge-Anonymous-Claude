import Proofs.MvPolynomial.MvpolyAlgHomComplex8
import Proofs.Measure.MeasurableMeasureIntegralLe2
set_option autoImplicit false

open Metric Filter Topology aux_sym_5167.AuxNs5459

namespace aux_sym_7646

theorem AuxNs6607.aux_sym_8948 (z : aux_decl_844) {n : ℕ} (m : ℕ) {Z : aux_sym_280 n} {W : AuxStruct22 n × ℂ → ℝ} (h : aux_sym_7570 Z W) {ε : ℝ} (hε : 0 < ε) :
    Z.complexDef_258 fun q => m * Real.log (max (W q) ε) := fun U t s => by
  have c := AuxNs6607.aux_sym_1733 (h.2.2.1 U t s) m hε
  have wt : AuxNs4801 U fun ξ => m * Real.log (max (W (ξ, t ξ)) ε) := ⟨c.upperSemicontinuousOn, fun y hy =>
    ⟨_, (c.continuousAt (s.1.mem_nhds hy)).eventually (le_mem_nhds (sub_one_lt _))⟩⟩
  have p := h.2.2.2 ε hε U t s
  refine ⟨wt, (z.aux_sym_10536 n U _ s.1 wt).2 ⟨wt, fun y v aux_sym_6589 => ?_⟩⟩
  exact (mul_le_mul_of_nonneg_left (((z.aux_sym_10536 n U _ s.1 p.1).1 p.2).2 y v aux_sym_6589) m.cast_nonneg).trans_eq
    (Real.circleAverage_fun_smul (a := (m : ℝ))).symm

theorem aux_lem_11714 : aux_decl_844 → complexDistNormDef_3 → complexTendstoNhdsDef_11 → complexNormLogDef_6 := fun z T M n m Z W h => by
  obtain ⟨q, hq, pos⟩ := h.2.1
  obtain ⟨a₀, ha₀⟩ := (z.aux_sym_4316 n 0 0 Z Fin.elim0).2.2.exists
  obtain ⟨-, -, t, sh, e, -⟩ := ha₀ q hq
  have hy : q.1 ∈ ball q.1 (Z.aux_sym_10411 a₀ q.1) := mem_ball_self (AuxNs6607.aux_sym_10344 a₀ hq.2)
  have pos' : 0 < W (q.1, t q.1) := by
    rw [e]
    exact pos
  obtain ⟨r, aux_sym_6612, hr⟩ := Metric.nhds_basis_closedBall.eventually_iff.1
    (AuxNs6607.low (ρ := fun ξ => W (ξ, t ξ)) sh.1 (h.2.2.1 _ t sh) hy pos')
  obtain ⟨a, ha⟩ := T n Z
  obtain ⟨C, hC⟩ := ha _ t q.1 r sh fun ξ k => (hr k).1
  obtain ⟨g, aux_sym_6713, g1, g2⟩ := AuxNs6607.aux_sym_9169 q.1 aux_sym_6612
  have aux_sym_1252 : 0 < r / 3 := by linarith
  refine ⟨a, AuxNs6607.aux_sym_216 (AuxStruct242 := Z.auxDef_2664) (aux_sym_8435 := Z.complexDerivDef_10) (P := Z.aux_sym_8060) (γ := Z.aux_sym_10411 a)
    (L := fun ξ => Real.log (1 + aux_sym_1914 (ξ - q.1))) (L₀ := fun ξ => Real.log (1 + aux_sym_1914 ξ))
    (D := fun ξ => aux_sym_1914 fun j => aux_sym_1609 g ξ (aux_decl_1015 j)) (g := g) (t := t) (w := fun ε q => m * Real.log (max (W q) ε))
    (c := m * Real.log (W (q.1, t q.1) / 2)) (b := Real.log (1 + (r / 3) ^ 2)) (r := r) (C := C)
    (fun U t s => ⟨s.1, fun ξ k => ⟨s.2.2 ξ k, AuxNs6607.aux_sym_10344 a (s.2.2 ξ k).2⟩, fun ε hε => AuxNs6607.aux_sym_1733 (h.2.2.1 U t s) m hε,
      fun f hf => (hf U t s).continuousOn⟩)
    (AuxNs6607.mvpoly_complex_lem_16 Z.aux_sym_8326 a) (AuxNs6607.complex_continuous_lem_8 q.1) AuxNs6607.complex_continuous_lem_5 (AuxNs6607.complex_deriv_lem_176 aux_sym_6713.1 aux_decl_1015) sh hy
    (fun ε hε ε' k q => mul_le_mul_of_nonneg_left
      (Real.log_le_log (lt_max_of_lt_right hε) (max_le_max le_rfl k)) m.cast_nonneg)
    (fun ε ξ k => mul_le_mul_of_nonneg_left (Real.log_le_log (half_pos pos')
      (le_max_of_le_left (hr (ball_subset_closedBall k)).2)) m.cast_nonneg)
    (fun ξ => ⟨g1 ξ, fun k => image_eq_zero_of_notMem_tsupport fun u => k (aux_sym_6713.2.2 u)⟩)
    (Eventually.mono (ball_mem_nhds q.1 aux_sym_1252) fun ξ k => (g2 ξ k).1) (Real.log_pos (lt_add_of_pos_right 1 (pow_pos aux_sym_1252 2)))
    (fun ξ => ?_) ?_ (AuxNs6607.shift q.1) (fun ε hε l hl => hC _ l g (AuxNs6607.aux_sym_8948 z m h hε) hl aux_sym_6713) (M n Z)⟩
  · by_cases k : ξ ∈ ball q.1 (r / 3)
    · exact Or.inl (by simp [aux_sym_1914, aux_sym_1609, (g2 ξ k).2])
    · exact Or.inr (AuxNs6607.aux_sym_3399 aux_sym_1252 k)
  · simp [aux_sym_1914]

end aux_sym_7646
