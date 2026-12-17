import Proofs.Metric.ZmodPrimeDist20
import Proofs.Matrix.MatrixDetFinsetEq2
import Proofs.Measure.MeasureEventuallyFilter10

open scoped NNReal BigOperators

namespace aux_sym_5167.E.AuxNs430.aux_sym_8188.NnrealFinsetNs10
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_5167.E aux_sym_5167.E.aux_sym_96 aux_sym_5167.E.AuxNs430

theorem sum_lem_19 (n : ℕ) (a : Fin n → ℝ≥0) :
    ∑ l ∈ Finset.range n, aux_sym_5807 a l = ∑ j, a j * ((j : ℕ) + 1) := by
  unfold AuxNs1028.aux_sym_5807
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  congr 1
  have hj := j.isLt
  have e : (Finset.range n).filter (fun l => l ≤ (j : ℕ)) = Finset.range ((j : ℕ) + 1) := by
    ext l
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [e, Finset.card_range]
  push_cast
  ring

theorem aux_sym_10508 (n : ℕ) (κ : ℝ) (a : Fin n → ℝ≥0) :
    aux_sym_127 n κ a = κ * ∑ l ∈ Finset.range n, (aux_sym_5807 a l : ℝ) := by
  have h := congrArg (fun x : ℝ≥0 => (x : ℝ)) (sum_lem_19 n a)
  simp only [NNReal.coe_sum, NNReal.coe_mul, NNReal.coe_add, NNReal.coe_natCast,
      NNReal.coe_one] at h
  rw [h, AuxNs1028.aux_sym_127, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem aux_sym_1187 : nnrealDef_213 := by
  intro n κ a a' hκ aux_sym_3428
  simp only [aux_sym_10508]
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  have h0 : ∀ l ∈ Finset.range n, (0 : ℝ) ≤ (aux_sym_5807 a l : ℝ) - aux_sym_5807 a' l := fun l _ =>
    sub_nonneg.2 (NNReal.coe_le_coe.2 (aux_sym_3428 l).1)
  have h1 : ∀ l ∈ Finset.range n, (aux_sym_5807 a l : ℝ) - aux_sym_5807 a' l ≤ 1 := fun l _ => by
    have := NNReal.coe_le_coe.2 (aux_sym_3428 l).2.1
    push_cast at this
    linarith
  refine ⟨mul_nonneg hκ (Finset.sum_nonneg h0), ?_⟩
  have hs : ∑ l ∈ Finset.range n, ((aux_sym_5807 a l : ℝ) - aux_sym_5807 a' l) ≤ n := by
    calc _ ≤ ∑ l ∈ Finset.range n, (1 : ℝ) := Finset.sum_le_sum h1
      _ = n := by simp
  have := mul_le_mul_of_nonneg_left hs hκ
  linarith

theorem aux_sym_3906 (hoff : auxDef_11220) : AuxNs1387 := by
  intro A σ _ _ Z α γ y ρ k H N π' F d n S s hy hs
  have off : F.E.aux_sym_10349 (aux_sym_154 s) := hoff F s hs
  have aux_sym_5734 : F.E.aux_sym_5734 = k * ρ := by
    simp only [aux_sym_10033.AuxStruct29.aux_sym_5734, F.range, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul]
  refine ⟨aux_sym_279.aux_lem_29929 F.E.toAuxStruct29 F.E.fin (aux_sym_154 s), ?_, ?_, ?_⟩
  · have h := AuxNs4796.aux_lem_3719 F.E off
    rw [aux_sym_5734] at h
    exact h
  · show (F.E.aux_sym_347 (aux_sym_154 s)).aux_sym_181 = k * y.aux_sym_181
    rw [AuxNs4796.sum_eq_lem_765 F.E off]
    have e : ∀ v, (F.E.z v).aux_sym_181 = y.aux_sym_181 := fun v => by
      rw [F.aux_sym_5829 v]
      exact AuxStruct53.aux_eq_lem_14757 A.toAuxStruct53 (F.g v) y
    simp only [e, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  · have h := S.hA.fld_2069 F.E s hs.1 off
    have e : ∀ v, d.D (F.E.z v) = d.D y := fun v => by
      rw [F.aux_sym_5829 v]
      exact d.aux_eq_lem_5493 (F.g v) hy
    simp only [e, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, aux_sym_5734,
        F.aux_sym_7207] at h
    show d.D (F.E.aux_sym_347 (aux_sym_154 s)) ≤ _
    unfold aux_sym_2482.aux_decl_350
    push_cast at h ⊢
    linarith

end aux_sym_5167.E.AuxNs430.aux_sym_8188.NnrealFinsetNs10
