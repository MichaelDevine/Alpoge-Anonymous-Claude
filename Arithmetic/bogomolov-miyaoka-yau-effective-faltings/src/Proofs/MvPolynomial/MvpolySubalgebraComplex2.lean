import Proofs.MvPolynomial.MvpolyPolyLaurent5
import Proofs.Polynomial.PolyLaurentComplex

noncomputable section

open Set Filter Topology Metric

namespace aux_sym_5167.aux_sym_7962.AuxNs3697.AuxNs4165
open AuxNs3968

private def mvpolySubalgebraComplexDef_6 (l : AuxNs263) {X : Type} [TopologicalSpace X] {m : ℕ} (U : aux_sym_2191 X m)
    (hU : U.mvpolyEvalDef_9) : Subalgebra ℂ (X → ℂ) where
  carrier := {f | Continuous f ∧ U.AuxNs3221 f}
  mul_mem' := fun hf hg => ⟨hf.1.mul hg.1, ((l.aux_sym_11016 m X U hU).2.1 _ _ hf.2 hg.2).2⟩
  add_mem' := fun hf hg => ⟨hf.1.add hg.1, ((l.aux_sym_11016 m X U hU).2.1 _ _ hf.2 hg.2).1⟩
  algebraMap_mem' := fun c => ⟨continuous_const, by
    have hc := (l.aux_sym_11016 m X U hU).1 (MvPolynomial.C c)
    simp only [MvPolynomial.eval_C] at hc
    exact hc⟩

theorem aux_lem_1364 : auxDef_7776 := by
  intro l al aux_sym_10896 aux_sym_3724 mm aux_sym_4045 aux_sym_8248 g n R _ _ _ _ M hg hM hs hinj
  have hd : (4 * g + 3) + 2 + 1 = 2 * g + (2 * g + 6) := by ring
  obtain ⟨a, a', h, hh, h_step_52168⟩ := aux_sym_4045 g n (2 * g + 6) ((4 * g + 3) + 2) R M hM hs hinj le_rfl hd
  refine ⟨h, hh, fun m X _ U ρ ψ θ hρ h_step_9996 hU aux_sym_3024 aux_sym_5455 => ?_⟩
  let S := mvpolySubalgebraComplexDef_6 l U hU.1
  have hS : ∀ r : R, (fun x => ρ x r) ∈ S := fun r => ⟨hρ r, aux_sym_3024 r⟩
  have aux_sym_1515 : ∀ x, (M.map (ρ x)).AuxNs91 := fun x =>
    ⟨((aux_sym_10896.fld_1119 g R M.toAuxStruct209 hM.1).2.2.2.2 ℂ (ρ x)).1,
      fun i => ((aux_sym_10896.points R g M.toAuxStruct209 hM.1).2 _ (hM.2 i)).2.2.2.2.1 ℂ (ρ x) |>.1⟩
  obtain ⟨y, _, _, hy₁, hy₂, h_step_41241, hy⟩ := aux_sym_3724 g n (2 * g + 6) ((4 * g + 3) + 2) X S M.aux_sym_7455 (fun x => M.map (ρ x))
    (fun _ j => a j) (fun _ j => a' j) (by omega) (by omega) hd (fun x => ⟨aux_sym_1515 x, rfl⟩)
    (fun q => by rcases q with ⟨j, w⟩ | ⟨i, j⟩ <;> exact hS _) (fun _ => S.algebraMap_mem _)
    fun _ => S.algebraMap_mem _
  have h_step_16954 : ∀ x, complexDef_658 (M.map (ρ x)) (fun j => a j) (fun j => a' j) (y x) := fun x => ((hy x).1 _).2 rfl
  have hyg : ∀ x, (y x).aux_sym_8606 ∧ Function.Injective fun i => ((y x).2 i).2 := fun x => h_step_52168 (ρ x) (y x) (h_step_9996 x) (h_step_16954 x)
  refine aux_sym_8248 m (2 * g + 6) (4 * g + 3) n X U y ψ θ (by omega) (by omega) hU.2.isPreconnected
    (((continuous_pi fun i => (hy₁ i).1).prodMk (continuous_pi fun i => (hy₂ i).1)).prodMk
      (continuous_pi fun i => (h_step_41241 i).1.1.prodMk (h_step_41241 i).2.1)) (fun x => (hyg x).1) fun σ hσ => ?_
  have h_step_52181 := ((al m X U hU.1).1 σ hσ).1
  have hmm := fun N e M' hm hb => mm g n (2 * g + 6) ((4 * g + 3) + 2) N e ((fun x => M.map (ρ x)) ∘ σ) M'
    (fun j => a j) (fun j => a' j) (y ∘ σ) hg (by omega) hd hm hb
    (fun i => ⟨h_step_52181 _ (h_step_41241 i).1.2, h_step_52181 _ (h_step_41241 i).2.2⟩) fun s => ⟨aux_sym_1515 _, h_step_16954 _, hyg _⟩
  obtain ⟨⟨N, e, M', hm, hb, hψ, hθ⟩, h_step_23956⟩ := aux_sym_5455 σ hσ
  constructor
  · obtain ⟨u, hu, hn⟩ := hmm N e M' hm hb
    exact ⟨N, -e, u, hu, by simpa [neg_div] using hψ, fun he h₀ => hθ (neg_eq_zero.1 he) (hn.1 h₀)⟩
  · intro h₀
    obtain ⟨N, M', hm, hn⟩ := h_step_23956 h₀
    obtain ⟨r, hr, -, aux_sym_6589, -⟩ := hm.2
    have hnb : ¬ (M' 0).aux_sym_9380 := fun ⟨T, hT, aux_sym_5406⟩ =>
      AuxNs5282.of_complex_lem_793 aux_sym_10896.aux_sym_4016 hg (aux_sym_6589 0 (mem_ball_self hr)).2.1 hn.1
        ⟨T, hT, fun j hj => (aux_sym_5406 j hj).1⟩
    obtain ⟨u, hu, hn'⟩ := hmm N 0 M' hm hnb
    exact ⟨N, u, by simpa using hu, hn'.2 hn⟩

end aux_sym_5167.aux_sym_7962.AuxNs3697.AuxNs4165
