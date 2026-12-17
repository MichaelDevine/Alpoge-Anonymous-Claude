import Proofs.MvPolynomial.MvpolyPolyLaurent

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace aux_sym_5167.aux_sym_7962.AuxNs5282
open AuxNs3968

variable {g k d : ℕ}

theorem complex_analytic_ne_of_deriv_lem_2 (pf : AuxNs3069) (hk : 0 < k) (hg : 2 * g ≤ k) (hd : d + 1 = 2 * g + k)
    {C : ℂ → AuxStruct209 ℂ g} {r : ℝ} (hr : 0 < r) (hc : ∀ j w, DifferentiableOn ℂ (fun s => (C s).c j w) (ball 0 r))
    (hC : ∀ s ∈ ball (0 : ℂ) r, (C s).aux_sym_7455 = (C 0).aux_sym_7455 ∧ (C s).AuxNs91) (a : Fin k → ℂ) :
    ∃ u : ℂ → AuxNs1909 k d, AnalyticAt ℂ u 0 ∧ (∀ s ∈ ball (0 : ℂ) r, AuxNs6060 (C s) a 0 (u s)) ∧
      ∀ s₀ ∈ ball (0 : ℂ) r, (aux_decl_332 (u s₀).2).Separable → ∀ᶠ s in 𝓝[≠] (0 : ℂ), (aux_decl_332 (u s).2).Separable := by
  let S : Subalgebra ℂ (ℂ → ℂ) :=
    { carrier := {F | DifferentiableOn ℂ F (ball 0 r)}
      mul_mem' := fun h h' => DifferentiableOn.mul h h'
      add_mem' := fun h h' => DifferentiableOn.add h h'
      algebraMap_mem' := fun c => differentiableOn_const c }
  obtain ⟨u, h₁, h₂, h₃, h₄⟩ := pf.aux_lem_3492 (O := ball (0 : ℂ) r) ⟨0, mem_ball_self hr⟩ S
    (fun F hF F' h => DifferentiableOn.congr hF fun s hs => (h hs).symm) (G := (C 0).aux_sym_7455) (C := C)
    (a := fun _ => a) (a' := fun _ => 0) hk hg hd (fun s hs => (hC s hs).symm) hc
    (fun j => differentiableOn_const (a j)) fun _ => differentiableOn_const 0
  have han : ∀ F ∈ S, AnalyticOnNhd ℂ F (ball 0 r) := fun F hF => DifferentiableOn.analyticOnNhd hF isOpen_ball
  refine ⟨u, ?_, h₄, fun s₀ hs₀ hsep => ?_⟩
  · exact AnalyticAt.prod (f := fun s => (u s).1) (g := fun s => (u s).2)
      (analyticAt_pi_iff.2 fun i => han _ (h₁ i) 0 (mem_ball_self hr))
      (analyticAt_pi_iff.2 fun i => han _ (h₂ i) 0 (mem_ball_self hr))
  · by_contra hno
    have hfr : ∃ᶠ s in 𝓝[≠] (0 : ℂ), (aux_decl_332 (u s).2).discr = 0 :=
      (not_eventually.1 hno).mono fun s hs => by simpa [iff_of_complex_lem_90] using hs
    exact (iff_of_complex_lem_90 _).1 hsep ((han _ h₃).eqOn_zero_of_preconnected_of_frequently_eq_zero
      (convex_ball 0 r).isPreconnected (mem_ball_self hr) hfr hs₀)

theorem complex_analytic_ne_of_deriv_lem (cl : AuxNs2638) (aux_sym_8265 : laurentSubalgebraComplexDef_3) (pf : AuxNs3069) (sp : AuxNs2341) (aux_sym_1945 : AuxNs3719)
    (hg : 2 * g + 2 ≤ k) (hd : d + 1 = 2 * g + k) {C : ℂ → AuxStruct209 ℂ g} {r : ℝ} (hr : 0 < r)
    (hc : ∀ j w, DifferentiableOn ℂ (fun s => (C s).c j w) (ball 0 r))
    (hC : ∀ s ∈ ball (0 : ℂ) r, (C s).aux_sym_7455 = (C 0).aux_sym_7455 ∧ (C s).AuxNs91) (hb : ¬ (C 0).aux_sym_9380) {s₀ : ℂ}
    (hs₀ : s₀ ∈ ball (0 : ℂ) r) {α : Fin k → ℂ} {α' : Fin (k + 1) → ℂ} {v : AuxNs1909 k d} (aux_sym_6589 : AuxNs6060 (C s₀) α α' v)
    (hsep : (aux_decl_332 v.2).Separable) : ∃ (a : Fin k → ℂ) (u : ℂ → AuxNs1909 k d), AnalyticAt ℂ u 0 ∧ ¬ AuxNs1909.complexDef_341 u ∧
      (∀ s ∈ ball (0 : ℂ) r, AuxNs6060 (C s) a 0 (u s)) ∧ ∀ᶠ s in 𝓝[≠] (0 : ℂ), (aux_decl_332 (u s).2).Separable := by
  have hk : 0 < k := by omega
  have hg' : 2 * g ≤ k := by omega
  have h₀ := (hC 0 (mem_ball_self hr)).2
  obtain ⟨B, -, hB, -⟩ := (aux_sym_8265.2 _ g (aux_sym_8265.1 g _ h₀)).2.2.2
  obtain ⟨Q₂, hQ₂, hinj⟩ := sp g k (C 0) B h₀ hB hg
  obtain ⟨Q₁, hQ₁⟩ := complex_eval_iff_lem_2 cl pf (hC s₀ hs₀).2 hk hg' hd
  have aux_sym_8036 : Q₁ ≠ 0 := by
    rintro rfl
    exact (hQ₁ α α' v aux_sym_6589).1 hsep (map_zero _)
  obtain ⟨a, ha⟩ : ∃ a, MvPolynomial.eval a (Q₁ * Q₂) ≠ 0 := by
    by_contra! h
    exact mul_ne_zero aux_sym_8036 hQ₂ (MvPolynomial.funext fun a => by rw [h a, map_zero])
  rw [map_mul, mul_ne_zero_iff] at ha
  obtain ⟨u, hu, aux_sym_7039, hs⟩ := complex_analytic_ne_of_deriv_lem_2 pf hk hg' hd hr hc hC a
  refine ⟨a, u, hu, fun hcusp => hb ?_, aux_sym_7039, hs s₀ hs₀ ((hQ₁ a 0 _ (aux_sym_7039 s₀ hs₀)).2 ha.1)⟩
  refine aux_sym_1945 g k d C a u B hk hg' hd ⟨r, hr, hc, fun s hs => ⟨(hC s hs).1, (hC s hs).2, fun φ f hφ hf => ?_⟩⟩ hB
    (fun φ hφ => hinj a φ ha.2 hφ) hcusp
  exact aux_sym_7039 s hs φ f hφ (hf.trans (aux_lem_18303 _ _).symm)

end aux_sym_5167.aux_sym_7962.AuxNs5282
