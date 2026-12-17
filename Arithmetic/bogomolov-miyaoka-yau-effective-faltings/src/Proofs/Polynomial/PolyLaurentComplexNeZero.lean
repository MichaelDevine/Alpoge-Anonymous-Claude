import Proofs.Polynomial.PolyLaurentSubmoduleEq2

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace aux_sym_5167.aux_sym_7962.AuxNs5282
open AuxNs3968

theorem aux_sym_7059 (cl : AuxNs2638) (aux_sym_8801 : polyLaurentRingHomDef) (fa : AuxNs409) {g k : ℕ} (d : ℕ) {C : ℂ → AuxStruct209 ℂ g} {r : ℝ}
    (hr : (0 : ℂ) ∈ ball 0 r) (hd : ∀ j w, DifferentiableOn ℂ (fun s => (C s).c j w) (ball 0 r))
    (aux_sym_6589 : ∀ s ∈ ball (0 : ℂ) r, (C s).aux_sym_7455 = (C 0).aux_sym_7455 ∧ (C s).AuxNs91) (hk₀ : 0 < k) (hk : 2 * g ≤ k) (a : Fin k → ℂ)
    (h : Fin k → (C 0).ring) : ∃ (χ E : ℂ × ℂ → ℂ) (P : Fin k → Fin k → ℂ × ℂ → ℂ) (H : ℂ → Fin k → ℂ⸨X⸩),
      (∀ z : ℂ × ℂ, z.1 ∈ ball (0 : ℂ) r → AnalyticAt ℂ χ z ∧ AnalyticAt ℂ E z ∧ ∀ i j, AnalyticAt ℂ (P i j) z) ∧
      (∀ i, H 0 i = (h i).1) ∧ ∀ s ∈ ball (0 : ℂ) r, (∀ i, H s i ∈ (C s).ring) ∧
        ∀ (φ f : (C s).ring) (h' : Fin k → (C s).ring) (u : AuxNs1909 k d), φ.1 = shift (C s) k a →
          f.1 = (C s).f (k + 1) → (∀ i, (h' i).1 = H s i) → AuxNs3650 φ f u → ∀ T, (u.F T).Separable →
            aux_decl_156 φ h' T = (aux_decl_332 u.2).eval T * χ (s, T) ^ 2 ∧ E (s, T) ≠ 0 ∧
              ∀ x ∈ aux_sym_8060 φ T, ∀ i, E (s, T) * x (h' i) = ∑ j, P i j (s, T) * x f ^ (j : ℕ) := by
  classical
  obtain ⟨C₀, φ₀, f₀, h₀, hC₀, hφ, hf, h_step_5502, hmf, hh, aux_sym_5060, aux_sym_6647⟩ := aux_lem_477 cl fa hr hd aux_sym_6589 hk a h
  obtain ⟨c, -, hc⟩ := aux_sym_8801 g k d hk₀
  obtain ⟨I, E, P, hI⟩ := hc _ C₀ φ₀ f₀ h₀ hC₀ hφ hf h_step_5502 hmf hh
  obtain ⟨aux_sym_6952, h_step_37741, h_step_33568⟩ := complex_analytic_eq_lem_6 I
  obtain ⟨aux_sym_7771, hGE, h_step_29642⟩ := complex_analytic_eq_lem_6 E
  choose GP h_step_15831 h_step_21589 using fun i j => complex_analytic_eq_lem_6 (P i j)
  refine ⟨fun z => c * aux_sym_6952 z, aux_sym_7771, GP,
    fun s i => if hs : s ∈ ball (0 : ℂ) r then (h₀ i).map (auxDef_7241 ⟨s, hs⟩) else 0,
    fun z hz => ⟨analyticAt_const.mul (h_step_37741 z hz), hGE z hz, fun i j => h_step_15831 i j z hz⟩,
    fun i => (dite_eq_left hr).trans (aux_sym_6647 i), fun s hs => ?_⟩
  obtain ⟨hC, h_step_22458, aux_sym_6822⟩ := aux_sym_5060 ⟨s, hs⟩
  have hIs := hI (auxDef_7241 ⟨s, hs⟩)
  have hmem := ((cl g _ C₀ hC₀).2.2.2.2 ℂ (auxDef_7241 ⟨s, hs⟩)).2
  rw [hC] at hIs hmem
  simp only [dite_eq_left hs]
  refine ⟨fun i => hmem _ (hh i), fun φ f h' u e₁ e₂ e₃ hu T hT => ?_⟩
  simp only [h_step_33568 ⟨s, hs⟩, h_step_29642 ⟨s, hs⟩, fun i j => h_step_21589 i j ⟨s, hs⟩]
  exact hIs φ f h' u (e₁.trans h_step_22458.symm) (e₂.trans aux_sym_6822.symm) e₃ hu T hT

end aux_sym_5167.aux_sym_7962.AuxNs5282
