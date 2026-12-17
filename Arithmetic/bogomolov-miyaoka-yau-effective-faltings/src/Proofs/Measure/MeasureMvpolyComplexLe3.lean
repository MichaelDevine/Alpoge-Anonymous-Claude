import Proofs.Measure.MeasureMvpolyPoly12
import Proofs.Measure.MeasureMvpolyComplex13
import Proofs.Measure.MeasureComplexDeriv8

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace aux_sym_5167.aux_sym_7962.AuxNs362.AuxNs1479
open AuxNs5459 (AuxStruct22 aux_sym_1914)

theorem mvpoly_complex_le_of_option_lem (Δ : MvPolynomial (Fin 1) ℂ) {b : Option ℂ}
    (hb : ∀ c, b = some c → MvPolynomial.eval (fun _ => c) Δ = 0) {e : ℕ} (he : 0 < e) :
    ∃ c : ℝ, ∀ᶠ s in 𝓝[≠] (0 : ℂ), ‖MvPolynomial.eval (fun _ => complexOptionDef_17 b e s) Δ‖ ≤
      c * ‖s‖ * (1 + ‖complexOptionDef_17 b e s‖ ^ 2) ^ (Δ.totalDegree + 1) := by
  cases b with
  | none =>
    obtain ⟨C, hC, h⟩ := norm_eval_le_of_complex_lem Δ
    refine ⟨C, ?_⟩
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds (0 : ℂ) one_pos)]
      with s hs hs₁
    have hs₀ : 0 < ‖s‖ := norm_pos_iff.2 hs
    have h₁ : 1 ≤ ‖s‖ * ‖complexOptionDef_17 none e s‖ := by
      change 1 ≤ ‖s‖ * ‖(s ^ e)⁻¹‖
      rw [norm_inv, norm_pow, ← div_eq_mul_inv, one_le_div (pow_pos hs₀ e)]
      exact pow_le_of_le_one hs₀.le (mem_closedBall_zero_iff.1 hs₁) he.ne'
    have h₂ : 1 ≤ ‖s‖ * (1 + ‖complexOptionDef_17 none e s‖ ^ 2) :=
      h₁.trans (mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (‖complexOptionDef_17 none e s‖ - 1)]) hs₀.le)
    have h₃ := h fun _ => complexOptionDef_17 none e s
    rw [AuxNs329.norm_eq_lem_50] at h₃
    refine h₃.trans ?_
    calc _ = C * (1 + ‖complexOptionDef_17 none e s‖ ^ 2) ^ Δ.totalDegree * 1 := (mul_one _).symm
      _ ≤ C * (1 + ‖complexOptionDef_17 none e s‖ ^ 2) ^ Δ.totalDegree * (‖s‖ * (1 + ‖complexOptionDef_17 none e s‖ ^ 2)) := by gcongr
      _ = _ := by ring
  | some c =>
    have hd : DifferentiableAt ℂ (fun s : ℂ => MvPolynomial.eval (fun _ => c + s ^ e) Δ) 0 :=
      (complex_deriv_of_mvpoly_lem_6 Δ _).comp 0 (f := fun (s : ℂ) (_ : Fin 1) => c + s ^ e) (by fun_prop)
    obtain ⟨C, hC, h⟩ := hd.isBigO_sub.exists_pos
    refine ⟨C, ?_⟩
    filter_upwards [mem_nhdsWithin_of_mem_nhds h.bound] with s hs
    simp only [zero_pow he.ne', add_zero, hb c rfl, sub_zero] at hs
    refine hs.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ ?_))
    exact le_add_of_nonneg_right (by positivity)

theorem of_complex_option_lem_9 (sh : mvpolyComplexDerivDef_4) {X : Type} [TopologicalSpace X] {C : aux_sym_2191 X 1}
    (hC : C.mvpolyEvalDef_9) {k : ℕ} {β : Fin k → Option ℂ} {e : Fin k → ℕ} {σ : Fin k → ℂ → X} {r : ℝ}
    (h : C.mvpolyComplexContinuousDef β e σ r) {f : X → ℂ} (hf : C.aux_sym_8435 f) (hm : ∀ i, MeromorphicAt (f ∘ σ i) 0) : C.AuxNs3221 f := by
  obtain ⟨N, hN⟩ := (eventually_all.2 fun i => complex_eventually_le_lem (hm i)).exists
  have hp : ContinuousOn C.p C.Ω := (sh 1 X C hC).1
  have hρ : Continuous (aux_sym_177 C.Δ) :=
    (complex_deriv_of_mvpoly_lem_6 C.Δ).continuous.norm.div ((continuous_const.add continuous_lem_26).pow _)
      fun ξ => (pow_pos (lt_of_complex_lem_25 ξ) _).ne'
  have hG : ContinuousOn (fun x => aux_sym_177 C.Δ (C.p x) ^ N * ‖f x‖) C.Ω :=
    ((hρ.comp_continuousOn hp).pow N).mul ((sh 1 X C hC).2.2.2.2.2.1 f hf).norm
  obtain ⟨c, hc⟩ := AuxNs329.le_of_complex_eventually_lem_4 sh hC h hG fun i => by
    obtain ⟨he, hβ, -⟩ := h.2.2.1 i
    obtain ⟨a, ha⟩ := mvpoly_complex_le_of_option_lem C.Δ hβ he
    obtain ⟨b, hb⟩ := hN i
    refine ⟨|a| ^ N * b, ?_⟩
    filter_upwards [ha, hb, AuxNs329.complex_nhds_ne_lem he h.1] with s hsa aux_sym_8090 hs
    have h₁ : aux_sym_177 C.Δ (C.p (σ i s)) ≤ |a| * ‖s‖ := by
      rw [AuxNs329.eq_of_complex_lem_60 h i hs, aux_sym_177, div_le_iff₀ (pow_pos (lt_of_complex_lem_25 _) _), AuxNs329.norm_eq_lem_50]
      refine hsa.trans ?_
      gcongr
      exact le_abs_self a
    calc _ ≤ (|a| * ‖s‖) ^ N * ‖f (σ i s)‖ := by
          gcongr
          exact aux_le_lem_6781 _ _
      _ = |a| ^ N * (‖s‖ ^ N * ‖(f ∘ σ i) s‖) := by rw [mul_pow, mul_assoc, Function.comp_apply]
      _ ≤ _ := by gcongr
  exact of_complex_norm_lem_16 hf hc

end aux_sym_5167.aux_sym_7962.AuxNs362.AuxNs1479
