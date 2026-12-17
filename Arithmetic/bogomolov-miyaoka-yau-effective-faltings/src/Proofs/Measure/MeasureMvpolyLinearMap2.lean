import Proofs.Measure.MeasureMvpolyComplexNeZero4

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace aux_sym_5167.aux_sym_7962.AuxNs362
open AuxNs5459 (AuxStruct22 aux_sym_1914)

namespace AuxNs6048
variable {X : Type} [TopologicalSpace X] {n : ℕ} {U V : aux_sym_2191 X n} {J : X → ℂ}

theorem aux_lem_18645 (sh : mvpolyComplexDerivDef_4) (hU : U.auxDef_10289) : U.Indep (fun i x => U.p x i) fun _ => 1 := by
  intro Q hQ
  obtain ⟨ξ, hξ⟩ := eval_ne_zero_lem_2 (mul_ne_zero hU.1.1 hQ)
  rw [map_mul] at hξ
  obtain ⟨x₀, hx₀⟩ := hU.2.nonempty
  have hcard := (sh n X U hU.1).2.1
  have hpos : 0 < (U.aux_sym_124 ξ).ncard := by
    rw [hcard ξ (left_ne_zero_of_mul hξ), ← hcard _ (hU.1.2.1 x₀ hx₀)]
    exact (ncard_pos (hU.1.2.2.2 _)).2 ⟨x₀, hx₀, rfl⟩
  obtain ⟨x, hx, hp⟩ := nonempty_of_ncard_ne_zero hpos.ne'
  refine ⟨x, hx, one_ne_zero, ?_⟩
  simp only [div_one]
  exact (show U.p x = ξ from hp) ▸ right_ne_zero_of_mul hξ

theorem aux_lem_28534 (h : U.auxDef_8378 V J) (hp : V.p = U.p) : U.auxDef_8378 V 1 := by
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, of_complex_lem_250 1, fun _ _ => one_ne_zero, fun O σ hσ ξ hξ _ => ?_⟩
  have : V.p ∘ σ =ᶠ[𝓝 ξ] id := by
    filter_upwards [hσ.1.mem_nhds hξ] with ζ hζ
    rw [hp]
    exact (hσ.2.2 ζ hζ).2
  rw [this.fderiv_eq, fderiv_id]
  exact LinearMap.det_id

end AuxNs6048

theorem aux_lem_17078 : auxDef_4898 := by
  intro k sh aux_sym_1403 al pa n X _ U g hU hg g₀
  refine ⟨?_, fun f h hf hh hi => ?_⟩
  · obtain ⟨V, J, hV, hp, aux_sym_8036⟩ := AuxNs6048.aux_ne_zero_lem_572 k.aux_sym_4241 sh aux_sym_1403 al pa hU hg g₀
      (fun i => by simpa only [MvPolynomial.eval_X] using mvpoly_eval_of_complex_lem_5 (U := U) (MvPolynomial.X i))
      (of_complex_lem_250 1) (AuxNs6048.aux_lem_18645 sh hU)
    have hp' : V.p = U.p := by simpa only [div_one] using hp
    exact ⟨V, AuxNs6048.aux_lem_28534 hV hp', hp', fun x hx => (aux_sym_8036 x hx).1⟩
  · obtain ⟨V, J, hV, hp, aux_sym_8036⟩ := AuxNs6048.aux_ne_zero_lem_572 k.aux_sym_4241 sh aux_sym_1403 al pa hU hg g₀ hf hh hi
    exact ⟨V, J, hV, fun x hx => ⟨(aux_sym_8036 x hx).1, (aux_sym_8036 x hx).2, fun i => by rw [hp]⟩⟩

end aux_sym_5167.aux_sym_7962.AuxNs362
