import Proofs.LinearRecurrence.LinearRecurrenceNs130LinearRecurrenceNs156

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace Arithmetic2.MilnorWood.LinearRecurrenceNs130
open Genus

theorem core_arithmetic_not_lem_22 (convexMeasureDef_662 : IsSubmoduleCoeffIffPred2) {g : ℕ} {C : CoreArithmeticNs2430 ℂ g} (hg : 0 < g) (hC : C.CoreArithmeticModelNs)
    (hn : IsIntegrallyClosed C.ring) : ¬ C.ArtinGaloisNs2700 := by
  rintro ⟨T, hT, deriv_coeff_nat_deg_le_lem_6⟩
  have h_step_hyp_30238 := convexMeasureDef_662.1 g C hC
  obtain ⟨B, -, hB, -, -, -, hBA⟩ := (convexMeasureDef_662.2 C.ring g h_step_hyp_30238).2.2.2
  have hint : IsIntegral C.ring T :=
    IsIntegral.of_pow (n := 2 * g) (by omega) (isIntegral_algebraMap (x := (⟨_, deriv_coeff_nat_deg_le_lem_6 _ le_rfl⟩ : C.ring)))
  have hmem : T ∈ C.ring := hBA.1 hn ▸ (hB T).2 ⟨hint, _, deriv_coeff_nat_deg_le_lem_6 _ le_rfl, pow_ne_zero _ hT.matrix_linear_ne_zero_lem_18,
    pow_succ T (2 * g) ▸ deriv_coeff_nat_deg_le_lem_6 _ (Nat.le_succ _)⟩
  have hempty : {j : ℕ | ∀ y ∈ C.ring, y.order ≠ -j} = ∅ := eq_empty_of_forall_notMem fun j hj =>
    hj _ (pow_mem hmem j) (by simpa using (hT.pow j).core_arithmetic_eq_zero_of_coeff_lem)
  have h := h_step_hyp_30238.2
  rw [hempty, encard_empty] at h
  exact hg.ne (Nat.cast_injective (R := ℕ∞) h)

theorem polynomial_rings_eq_lem_262 : IsArtinGaloisEqPred1200 := by
  intro cl convexMeasureDef_662 pf mm convexMeasureDef_320 absDef_436 g R _ _ _ _ C hg hC hs
  have hd : (4 * g + 3) + 2 + 1 = 2 * g + (2 * g + 6) := by ring
  obtain ⟨a, h, hh, h_step_hyp_58940⟩ := convexMeasureDef_320 g (2 * g + 6) ((4 * g + 3) + 2) R C hC hs le_rfl hd
  refine ⟨h, hh, fun n X _ U ρ ψ θ hρ h_step_hyp_11380 hU absDef_164 => ?_⟩
  have zmodDef_48 : ∀ x, (C.map (ρ x)).CoreArithmeticModelNs := fun x => ((cl g R C hC).2.2.2.2 ℂ (ρ x)).1
  obtain ⟨y, hy₁, hy₂, -, hy⟩ := pf g (2 * g + 6) ((4 * g + 3) + 2) X continuousSubalgebra C.card_le_of_prime_lem_16
    (fun x => C.map (ρ x)) (fun _ j => a j) (fun _ => 0) (by omega) (by omega) hd (fun x => ⟨zmodDef_48 x, rfl⟩)
    (fun j w => hρ (C.c j w)) (fun _ => continuous_const) fun _ => continuous_const
  have h_step_hyp_52800 : ∀ x (φ f : (C.map (ρ x)).ring), φ.1 = shift (C.map (ρ x)) (2 * g + 6) (fun j => a j) →
      f.1 = (C.map (ρ x)).f (2 * g + 6 + 1) → MatrixLinearNs1476 φ f (y x) := fun x φ f hφ hf =>
    (hy x φ f hφ (hf.trans (convex_measure_eq_lem_4136 _ _).symm) _).2 rfl
  have hyg : ∀ x, (y x).CoreArithmeticNs3170 := fun x => by
    obtain ⟨φ, hφ, -⟩ := cl.log_sum_ne_zero_lem (zmodDef_48 x) (k := 2 * g + 6) (by omega) fun j => a j
    obtain ⟨f, hf, -⟩ := cl.log_sum_ne_zero_lem (zmodDef_48 x) (k := 2 * g + 6 + 1) (by omega) 0
    exact h_step_hyp_58940 (ρ x) φ f (y x) (h_step_hyp_11380 x) hφ (h_step_hyp_52800 x φ f hφ (hf.trans (convex_measure_eq_lem_4136 _ _)))
  refine absDef_436 n (2 * g + 6) (4 * g + 3) X U y ψ θ (by omega) (by omega) hU
    ((continuous_pi hy₁).prodMk (continuous_pi hy₂)) hyg fun σ hσ => ?_
  have hmm := fun N e C' hm hb => mm g (2 * g + 6) ((4 * g + 3) + 2) N e ((fun x => C.map (ρ x)) ∘ σ) C'
    (fun j => a j) (y ∘ σ) (by omega) hd hm hb fun s => ⟨zmodDef_48 _, hyg _, h_step_hyp_52800 _⟩
  obtain ⟨⟨N, e, C', hm, hb, hψ, hθ⟩, h_step_hyp_27092⟩ := absDef_164 σ hσ
  constructor
  · obtain ⟨u, hu, hc, hn⟩ := hmm N e C' hm hb
    exact ⟨N, -e, u, hu, hc, by simpa using hψ, fun he h₀ => hθ (neg_eq_zero.1 he) (hn.1 h₀)⟩
  · intro h₀
    obtain ⟨N, C', hm, hn⟩ := h_step_hyp_27092 h₀
    obtain ⟨r, hr, -, core_arithmetic_eq_lem_15176, -⟩ := hm.2
    obtain ⟨u, hu, hc, hn'⟩ := hmm N 0 C' hm
      (core_arithmetic_not_lem_22 convexMeasureDef_662 hg (core_arithmetic_eq_lem_15176 0 (mem_ball_self hr)).2 hn)
    exact ⟨N, u, by simpa using hu, hc, hn'.2 hn⟩

end Arithmetic2.MilnorWood.LinearRecurrenceNs130
