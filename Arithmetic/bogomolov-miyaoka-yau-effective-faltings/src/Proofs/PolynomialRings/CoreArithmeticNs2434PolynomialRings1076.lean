import Proofs.LinearRecurrence.CoreArithmeticNs2434LinearRecurrenceEq
import Proofs.CoreArithmetic.LinearRecurrenceNs130CoreArithmeticNot

noncomputable section

open Set Filter Topology Metric

namespace Arithmetic2.MilnorWood.CoreArithmeticNs2162.CoreArithmeticNs2434
open Genus

private def polynomialRingsDef_1076 (l : CoreArithmeticNs134) {X : Type} [TopologicalSpace X] {m : ℕ} (U : MatrixLinearNs626 X m)
    (hU : U.IsMvpolyPolyAbsNeZeroPred2) : Subalgebra ℂ (X → ℂ) where
  carrier := {f | Continuous f ∧ U.MatrixLinearNs1264 f}
  mul_mem' := fun hf hg => ⟨hf.1.mul hg.1, ((l.matrix_linear_prop_of_norm_lem_16 m X U hU).2.1 _ _ hf.2 hg.2).2⟩
  add_mem' := fun hf hg => ⟨hf.1.add hg.1, ((l.matrix_linear_prop_of_norm_lem_16 m X U hU).2.1 _ _ hf.2 hg.2).1⟩
  algebraMap_mem' := fun c => ⟨continuous_const, by
    have hc := (l.matrix_linear_prop_of_norm_lem_16 m X U hU).1 (MvPolynomial.C c)
    simp only [MvPolynomial.eval_C] at hc
    exact hc⟩

theorem polynomial_rings_eq_lem_262 : IsArtinGaloisEqPred1200 := by
  intro l al matrix_linear_eq_lem_13958 polynomial_rings_prop_lem_664 mm convexMeasureDef_320 absDef_436 g n R _ _ _ _ M hg hM hs hinj
  have hd : (4 * g + 3) + 2 + 1 = 2 * g + (2 * g + 6) := by ring
  obtain ⟨a, a', h, hh, h_step_hyp_58940⟩ := convexMeasureDef_320 g n (2 * g + 6) ((4 * g + 3) + 2) R M hM hs hinj le_rfl hd
  refine ⟨h, hh, fun m X _ U ρ ψ θ hρ h_step_hyp_11380 hU absDef_164 matrix_linear_mem_lem_1300 => ?_⟩
  let S := polynomialRingsDef_1076 l U hU.1
  have hS : ∀ r : R, (fun x => ρ x r) ∈ S := fun r => ⟨hρ r, absDef_164 r⟩
  have zmodDef_48 : ∀ x, (M.map (ρ x)).CoreArithmeticModelNs := fun x =>
    ⟨((matrix_linear_eq_lem_13958.val_fld_2524 g R M.toCoreArithmeticNs2430 hM.1).2.2.2.2 ℂ (ρ x)).1,
      fun i => ((matrix_linear_eq_lem_13958.points R g M.toCoreArithmeticNs2430 hM.1).2 _ (hM.2 i)).2.2.2.2.1 ℂ (ρ x) |>.1⟩
  obtain ⟨y, _, _, hy₁, hy₂, h_ne_zero_hyp_1500, hy⟩ := polynomial_rings_prop_lem_664 g n (2 * g + 6) ((4 * g + 3) + 2) X S M.card_le_of_prime_lem_16 (fun x => M.map (ρ x))
    (fun _ j => a j) (fun _ j => a' j) (by omega) (by omega) hd (fun x => ⟨zmodDef_48 x, rfl⟩)
    (fun q => by rcases q with ⟨j, w⟩ | ⟨i, j⟩ <;> exact hS _) (fun _ => S.algebraMap_mem _)
    fun _ => S.algebraMap_mem _
  have h_eq_hyp_2950 : ∀ x, IsLinearRecurrenceEqPred242 (M.map (ρ x)) (fun j => a j) (fun j => a' j) (y x) := fun x => ((hy x).1 _).2 rfl
  have hyg : ∀ x, (y x).CoreArithmeticNs3170 ∧ Function.Injective fun i => ((y x).2 i).2 := fun x => h_step_hyp_58940 (ρ x) (y x) (h_step_hyp_11380 x) (h_eq_hyp_2950 x)
  refine absDef_436 m (2 * g + 6) (4 * g + 3) n X U y ψ θ (by omega) (by omega) hU.2.isPreconnected
    (((continuous_pi fun i => (hy₁ i).1).prodMk (continuous_pi fun i => (hy₂ i).1)).prodMk
      (continuous_pi fun i => (h_ne_zero_hyp_1500 i).1.1.prodMk (h_ne_zero_hyp_1500 i).2.1)) (fun x => (hyg x).1) fun σ hσ => ?_
  have h_step_hyp_58956 := ((al m X U hU.1).1 σ hσ).1
  have hmm := fun N e M' hm hb => mm g n (2 * g + 6) ((4 * g + 3) + 2) N e ((fun x => M.map (ρ x)) ∘ σ) M'
    (fun j => a j) (fun j => a' j) (y ∘ σ) hg (by omega) hd hm hb
    (fun i => ⟨h_step_hyp_58956 _ (h_ne_zero_hyp_1500 i).1.2, h_step_hyp_58956 _ (h_ne_zero_hyp_1500 i).2.2⟩) fun s => ⟨zmodDef_48 _, h_eq_hyp_2950 _, hyg _⟩
  obtain ⟨⟨N, e, M', hm, hb, hψ, hθ⟩, h_step_hyp_27092⟩ := matrix_linear_mem_lem_1300 σ hσ
  constructor
  · obtain ⟨u, hu, hn⟩ := hmm N e M' hm hb
    exact ⟨N, -e, u, hu, by simpa [neg_div] using hψ, fun he h₀ => hθ (neg_eq_zero.1 he) (hn.1 h₀)⟩
  · intro h₀
    obtain ⟨N, M', hm, hn⟩ := h_step_hyp_27092 h₀
    obtain ⟨r, hr, -, core_arithmetic_eq_lem_15176, -⟩ := hm.2
    have hnb : ¬ (M' 0).ArtinGaloisNs2700 := fun ⟨T, hT, deriv_coeff_nat_deg_le_lem_6⟩ =>
      LinearRecurrenceNs130.core_arithmetic_not_lem_22 matrix_linear_eq_lem_13958.val_fld_2382 hg (core_arithmetic_eq_lem_15176 0 (mem_ball_self hr)).2.1 hn.1
        ⟨T, hT, fun j hj => (deriv_coeff_nat_deg_le_lem_6 j hj).1⟩
    obtain ⟨u, hu, hn'⟩ := hmm N 0 M' hm hnb
    exact ⟨N, u, by simpa using hu, hn'.2 hn⟩

end Arithmetic2.MilnorWood.CoreArithmeticNs2162.CoreArithmeticNs2434
