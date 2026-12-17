import Proofs.MvPolynomial.MvpolyPolyLaurent

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace aux_sym_5167.aux_sym_7962.AuxNs5282
open AuxNs3968

theorem of_complex_lem_793 (aux_sym_8265 : laurentSubalgebraComplexDef_3) {g : ℕ} {C : AuxStruct209 ℂ g} (hg : 0 < g) (hC : C.AuxNs91)
    (hn : IsIntegrallyClosed C.ring) : ¬ C.aux_sym_9380 := by
  rintro ⟨T, hT, aux_sym_5406⟩
  have h_step_26686 := aux_sym_8265.1 g C hC
  obtain ⟨B, -, hB, -, -, -, hBA⟩ := (aux_sym_8265.2 C.ring g h_step_26686).2.2.2
  have hint : IsIntegral C.ring T :=
    IsIntegral.of_pow (n := 2 * g) (by omega) (isIntegral_algebraMap (x := (⟨_, aux_sym_5406 _ le_rfl⟩ : C.ring)))
  have hmem : T ∈ C.ring := hBA.1 hn ▸ (hB T).2 ⟨hint, _, aux_sym_5406 _ le_rfl, pow_ne_zero _ hT.aux_sym_356,
    pow_succ T (2 * g) ▸ aux_sym_5406 _ (Nat.le_succ _)⟩
  have hempty : {j : ℕ | ∀ y ∈ C.ring, y.order ≠ -j} = ∅ := eq_empty_of_forall_notMem fun j hj =>
    hj _ (pow_mem hmem j) (by simpa using (hT.pow j).aux_lem_301)
  have h := h_step_26686.2
  rw [hempty, encard_empty] at h
  exact hg.ne (Nat.cast_injective (R := ℕ∞) h)

theorem aux_lem_1364 : auxDef_7776 := by
  intro cl aux_sym_8265 pf mm aux_sym_4045 aux_sym_8248 g R _ _ _ _ C hg hC hs
  have hd : (4 * g + 3) + 2 + 1 = 2 * g + (2 * g + 6) := by ring
  obtain ⟨a, h, hh, h_step_52168⟩ := aux_sym_4045 g (2 * g + 6) ((4 * g + 3) + 2) R C hC hs le_rfl hd
  refine ⟨h, hh, fun n X _ U ρ ψ θ hρ h_step_9996 hU aux_sym_3024 => ?_⟩
  have aux_sym_1515 : ∀ x, (C.map (ρ x)).AuxNs91 := fun x => ((cl g R C hC).2.2.2.2 ℂ (ρ x)).1
  obtain ⟨y, hy₁, hy₂, -, hy⟩ := pf g (2 * g + 6) ((4 * g + 3) + 2) X continuousSubalgebra C.aux_sym_7455
    (fun x => C.map (ρ x)) (fun _ j => a j) (fun _ => 0) (by omega) (by omega) hd (fun x => ⟨aux_sym_1515 x, rfl⟩)
    (fun j w => hρ (C.c j w)) (fun _ => continuous_const) fun _ => continuous_const
  have h_step_46747 : ∀ x (φ f : (C.map (ρ x)).ring), φ.1 = shift (C.map (ρ x)) (2 * g + 6) (fun j => a j) →
      f.1 = (C.map (ρ x)).f (2 * g + 6 + 1) → AuxNs3650 φ f (y x) := fun x φ f hφ hf =>
    (hy x φ f hφ (hf.trans (aux_lem_18303 _ _).symm) _).2 rfl
  have hyg : ∀ x, (y x).aux_sym_8606 := fun x => by
    obtain ⟨φ, hφ, -⟩ := cl.aux_lem_3381 (aux_sym_1515 x) (k := 2 * g + 6) (by omega) fun j => a j
    obtain ⟨f, hf, -⟩ := cl.aux_lem_3381 (aux_sym_1515 x) (k := 2 * g + 6 + 1) (by omega) 0
    exact h_step_52168 (ρ x) φ f (y x) (h_step_9996 x) hφ (h_step_46747 x φ f hφ (hf.trans (aux_lem_18303 _ _)))
  refine aux_sym_8248 n (2 * g + 6) (4 * g + 3) X U y ψ θ (by omega) (by omega) hU
    ((continuous_pi hy₁).prodMk (continuous_pi hy₂)) hyg fun σ hσ => ?_
  have hmm := fun N e C' hm hb => mm g (2 * g + 6) ((4 * g + 3) + 2) N e ((fun x => C.map (ρ x)) ∘ σ) C'
    (fun j => a j) (y ∘ σ) (by omega) hd hm hb fun s => ⟨aux_sym_1515 _, hyg _, h_step_46747 _⟩
  obtain ⟨⟨N, e, C', hm, hb, hψ, hθ⟩, h_step_23956⟩ := aux_sym_3024 σ hσ
  constructor
  · obtain ⟨u, hu, hc, hn⟩ := hmm N e C' hm hb
    exact ⟨N, -e, u, hu, hc, by simpa using hψ, fun he h₀ => hθ (neg_eq_zero.1 he) (hn.1 h₀)⟩
  · intro h₀
    obtain ⟨N, C', hm, hn⟩ := h_step_23956 h₀
    obtain ⟨r, hr, -, aux_sym_6589, -⟩ := hm.2
    obtain ⟨u, hu, hc, hn'⟩ := hmm N 0 C' hm
      (of_complex_lem_793 aux_sym_8265 hg (aux_sym_6589 0 (mem_ball_self hr)).2 hn)
    exact ⟨N, u, by simpa using hu, hc, hn'.2 hn⟩

end aux_sym_5167.aux_sym_7962.AuxNs5282
