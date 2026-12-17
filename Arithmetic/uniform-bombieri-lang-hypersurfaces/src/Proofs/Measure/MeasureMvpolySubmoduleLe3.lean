import Proofs.Measure.MeasureMvpolyPoly12

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace aux_sym_5167.aux_sym_7962.AuxNs362
open AuxNs5459 (AuxStruct22 aux_sym_1914)

namespace AuxNs3003

theorem submodule_complex_le_lem {X : Type} {A B : Set (X → ℂ)} {Ω : Set X} {h : X → ℂ} (hh : ∀ x ∈ Ω, h x ≠ 0)
    (hA : ∀ f ∈ A, ∀ x ∉ Ω, f x = 0) (hAB : ∀ f ∈ A, (fun x => h x * f x) ∈ B)
    (hB : Module.Finite ℂ (Submodule.span ℂ B)) : Module.Finite ℂ (Submodule.span ℂ A) ∧ dim A ≤ dim B := by
  have aux_sym_5060 : ∀ f ∈ Submodule.span ℂ A, LinearMap.mulLeft ℂ h f ∈ Submodule.span ℂ B := fun f hf =>
    (Submodule.span_le (p := (Submodule.span ℂ B).comap (LinearMap.mulLeft ℂ h))).2
      (fun g hg => Submodule.subset_span (hAB g hg)) hf
  have aux_sym_6647 : ∀ f ∈ Submodule.span ℂ A, ∀ x ∉ Ω, f x = 0 := fun f hf x hx =>
    (Submodule.span_le (p := LinearMap.ker (LinearMap.proj (R := ℂ) (φ := fun _ : X => ℂ) x))).2
      (fun g hg => hA g hg x hx) hf
  have hinj : Function.Injective ((LinearMap.mulLeft ℂ h).restrict aux_sym_5060) := by
    rw [injective_iff_map_eq_zero]
    intro f hf
    refine Subtype.ext (funext fun x => ?_)
    by_cases hx : x ∈ Ω
    · exact (mul_eq_zero.1 (congrFun (congrArg Subtype.val hf) x)).resolve_left (hh x hx)
    · exact aux_sym_6647 f.1 f.2 x hx
  exact ⟨Module.Finite.of_injective _ hinj, LinearMap.finrank_le_finrank_of_injective hinj⟩

variable {X : Type} [TopologicalSpace X] {n : ℕ} {U : aux_sym_2191 X n}

theorem mvpoly_eval_le_lem (aux_sym_1403 : mvpolyPolyComplexDef_9) (hU : U.mvpolyEvalDef_9) {φ : X → ℝ} (hφ : U.AuxNs627 φ) :
    ∃ a b : ℕ, ∀ (s : ℝ) (k c : ℕ), 0 ≤ s → s ≤ k → ∀ f ∈ U.aux_decl_379 (s • φ + (c : ℝ) • U.α),
      (fun x => MvPolynomial.eval (U.p x) U.Δ ^ (a * k) * f x) ∈ U.aux_decl_379 (((b * k + c : ℕ) : ℝ) • U.α) := by
  obtain ⟨-, a, C₀, h₀⟩ := (aux_sym_1403 n X U hU).2.2.2.2.2.2.2.2 φ hφ
  obtain ⟨K, hK, hb⟩ := norm_eval_le_of_complex_lem U.Δ
  refine ⟨a, a * (2 * U.Δ.totalDegree + 1), fun s k c hs hk f ⟨hf, hz, C, hC⟩ =>
    ⟨aux_sym_8660 (aux_lem_31749 (eval_of_mvpoly_complex_lem_15 _) _) hf, fun x hx => by simp [hz x hx],
      C * Real.exp (2 * a * k * Real.log K - s * a * Real.log K + s * C₀), fun x hx => ?_⟩⟩
  have hΔ : 0 < ‖MvPolynomial.eval (U.p x) U.Δ‖ := norm_pos_iff.2 (hU.2.1 x hx)
  have hα := aux_le_lem_10145 U x
  have hl : Real.log ‖MvPolynomial.eval (U.p x) U.Δ‖ ≤ Real.log K + U.Δ.totalDegree * U.α x := by
    have := Real.log_le_log hΔ (hb (U.p x))
    rwa [Real.log_mul hK.ne' (pow_pos (lt_of_complex_lem_25 _) _).ne', Real.log_pow] at this
  have hx₀ := h₀ x hx
  have hfx := hC x hx
  have aux_sym_9176 : 0 ≤ C := nonneg_of_mul_nonneg_left ((sq_nonneg _).trans hfx) (Real.exp_pos _)
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hfx hx₀ ⊢
  rw [norm_mul, mul_pow, norm_pow, ← pow_mul, ← Real.exp_log hΔ, ← Real.exp_nat_mul]
  refine (mul_le_mul_of_nonneg_left hfx (Real.exp_pos _).le).trans ?_
  rw [mul_left_comm, mul_assoc C, ← Real.exp_add, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) aux_sym_9176
  have h1 := mul_le_mul_of_nonneg_left hx₀ hs
  have h2 : 0 ≤ (U.Δ.totalDegree + 1) * U.α x - Real.log ‖MvPolynomial.eval (U.p x) U.Δ‖ + Real.log K := by
    linarith
  have h3 := mul_le_mul_of_nonneg_right hk (mul_nonneg (Nat.cast_nonneg a) h2)
  have h4 := mul_le_mul_of_nonneg_left hl (by positivity : (0 : ℝ) ≤ a * k)
  push_cast
  linarith

theorem of_mvpoly_complex_lem_86 {f : X → ℂ} (hf : U.aux_sym_8435 f) {a m : ℕ}
    (h : (fun x => MvPolynomial.eval (U.p x) U.Δ ^ a * f x) ∈ U.aux_decl_379 ((m : ℝ) • U.α)) : U.AuxNs3221 f := by
  obtain ⟨-, -, C, hC⟩ := h
  refine of_mvpoly_norm_lem hf (a := a) (m := m) (C := max C 1) fun x hx => ?_
  have h := hC x hx
  have h1 : 1 ≤ (1 + aux_sym_1914 (U.p x)) ^ m := one_le_pow₀ (aux_le_lem_1620 _)
  simp only [Pi.smul_apply, smul_eq_mul, exp_eq_lem_40, norm_mul, norm_pow] at h
  have h2 : 1 ≤ max C 1 * (1 + aux_sym_1914 (U.p x)) ^ m := one_le_mul_of_one_le_of_one_le (le_max_right _ _) h1
  have h3 : C * (1 + aux_sym_1914 (U.p x)) ^ m ≤ max C 1 * (1 + aux_sym_1914 (U.p x)) ^ m := by
    gcongr
    exact le_max_left _ _
  exact le_of_sq_le_sq (h.trans (h3.trans (by nlinarith))) (zero_le_one.trans h2)

end AuxNs3003

end aux_sym_5167.aux_sym_7962.AuxNs362
