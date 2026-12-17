import Proofs.Measure.MeasureMvpolyPoly12

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace aux_sym_5167.aux_sym_7962.AuxNs362
open AuxNs5459 (AuxStruct22 aux_sym_1914)

namespace AuxNs1075

variable {X : Type} [TopologicalSpace X] {n : ℕ} {U : aux_sym_2191 X n}

theorem of_complex_lem_755 (fl : mvpolyComplexNormDef_6) (hU : U.mvpolyEvalDef_9) {f : X → ℂ} (hf : U.AuxNs3221 f) (h : ∀ x ∈ U.Ω, f x ≠ 0) :
    U.AuxNs3221 f⁻¹ := by
  have hsq : ∀ x, aux_sym_273 (fun _ : Fin 1 => f) x = ‖f x‖ ^ 2 := fun x => by simp [aux_sym_273, aux_sym_1914]
  obtain ⟨a, C, hC, ha⟩ := le_of_complex_lem_78 fl hU (W := fun _ : Fin 1 => f) (fun _ => hf)
    fun x hx => by rw [hsq]; exact pow_pos (norm_pos_iff.2 (h x hx)) 2
  obtain ⟨b, C', -, hb⟩ := norm_le_of_complex_lem_51 (F := fun _ : Fin 1 => f) fun _ => hf
  refine of_complex_norm_lem_16 (aux_lem_14905 hf.1 h) (a := a + b) (C := C * C') fun x hx => ?_
  have hpos : 0 < ‖f x‖ := norm_pos_iff.2 (h x hx)
  have h₁ := ha x hx
  rw [hsq] at h₁
  have hr := pow_nonneg (aux_le_lem_6781 U.Δ (U.p x)) b
  rw [Pi.inv_apply, norm_inv, ← div_eq_mul_inv, div_le_iff₀ hpos, pow_add]
  calc aux_sym_177 U.Δ (U.p x) ^ a * aux_sym_177 U.Δ (U.p x) ^ b ≤ C * ‖f x‖ ^ 2 * aux_sym_177 U.Δ (U.p x) ^ b := by gcongr
    _ = C * (aux_sym_177 U.Δ (U.p x) ^ b * ‖f x‖) * ‖f x‖ := by ring
    _ ≤ C * C' * ‖f x‖ := by gcongr; exact hb 0 x hx

theorem aux_lem_22329 : U.AuxNs670 0 :=
  ⟨1, fun _ _ => 1, fun _ => of_complex_lem_250 1, fun x _ => by simp [aux_sym_273, aux_sym_1914]⟩

theorem aux_lem_6132 : U.AuxNs670 U.α := by
  have hsq : ∀ x, aux_sym_273 (Fin.cons (fun _ => 1) fun i x => U.p x i : Fin (n + 1) → X → ℂ) x = 1 + aux_sym_1914 (U.p x) :=
    fun x => by simp [aux_sym_273, aux_sym_1914, Fin.sum_univ_succ]
  refine ⟨n + 1, Fin.cons (fun _ => 1) fun i x => U.p x i, fun i => ?_, fun x _ => ?_⟩
  · refine Fin.cases (of_complex_lem_250 1) (fun j => ?_) i
    simpa using mvpoly_eval_of_complex_lem_5 (U := U) (MvPolynomial.X j)
  · rw [hsq]
    exact ⟨lt_of_complex_lem_25 _, rfl⟩

theorem aux_lem_23308 {B B' : X → ℝ} (hB : U.AuxNs670 B) (hB' : U.AuxNs670 B') : U.AuxNs670 (B + B') := by
  obtain ⟨r, W, hW, h⟩ := hB
  obtain ⟨r', W', hW', h'⟩ := hB'
  refine ⟨r * r', fun k x => W (finProdFinEquiv.symm k).1 x * W' (finProdFinEquiv.symm k).2 x,
    fun k => aux_lem_8303 (hW _) (hW' _), fun x hx => ?_⟩
  have hsq : aux_sym_273 (fun k x => W (finProdFinEquiv.symm k).1 x * W' (finProdFinEquiv.symm k).2 x) x =
      aux_sym_273 W x * aux_sym_273 W' x := by
    simp only [aux_sym_273, aux_sym_1914, norm_mul, mul_pow]
    rw [finProdFinEquiv.symm.sum_comp fun p : Fin r × Fin r' => ‖W p.1 x‖ ^ 2 * ‖W' p.2 x‖ ^ 2,
      Fintype.sum_prod_type, Finset.sum_mul_sum]
  rw [hsq, Real.log_mul (h x hx).1.ne' (h' x hx).1.ne', Pi.add_apply, (h x hx).2, (h' x hx).2]
  exact ⟨mul_pos (h x hx).1 (h' x hx).1, rfl⟩

end AuxNs1075

end aux_sym_5167.aux_sym_7962.AuxNs362
