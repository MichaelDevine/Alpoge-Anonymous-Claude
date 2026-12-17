module
public import Proofs.Measure.MeasurableMeasureIntegral66
public import Proofs.Topology.ComplexTendstoEventually3
public import Proofs.Topology.ComplexFilterEqZero
public import Proofs.Submodule.SubmoduleSubgroupComplexEq2
public import Proofs.Topology.TendstoEventuallyNhdsExists
public import Proofs.Analytic.ComplexAnalyticDeriv9

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 Real MeasureTheory UpperHalfPlane CongruenceSubgroup Filter Topology
open scoped MatrixGroups ModularForm ENNReal

private lemma continuous_lem_59 (g : SL(2, ℤ)) : Continuous fun τ : ℍ => g • τ :=
  continuous_const_smul (Matrix.SpecialLinearGroup.mapGL ℝ g)

private lemma complex_mem_lem_36 (L : PeriodPair) (x : ℂ) :
    {w : ℂ | x - w ∈ L.lattice}.Countable := by
  refine Set.Countable.mono ?_ ((complex_lem_12 L).image fun l => x - l)
  intro w hw
  exact ⟨x - w, hw, by ring⟩

theorem aux_lem_15986 : auxDef_12801 := by
  intro hE M f a c L hM hc ha hf hP
  have : NeZero M := ⟨by omega⟩
  obtain ⟨-, aux_sym_2511, -, hlim⟩ := hE M f a hM hf
  have hΦ : ∀ τ : ℍ, HasDerivAt (fun z : ℂ => aux_sym_10246 a (ofComplex z))
      (2 * π * Complex.I * (f : ℍ → ℂ) τ) τ := by
    intro τ
    simpa using aux_sym_2511 1 τ
  have hcont : Continuous (aux_sym_10246 a) := continuous_of_complex_deriv_lem_6 hΦ
  choose l hl using hlim
  have aux_sym_5944 : {τ : ℍ | f τ = 0}.Countable := aux_eq_zero_lem_421 f a hf ha
  have : Fintype (SL(2, ℤ) ⧸ Gamma0 M) := Subgroup.fintypeQuotientOfFiniteIndex
  have hc0 : (c : ℂ) ≠ 0 := by exact_mod_cast (show c ≠ 0 by omega)
  refine ⟨(⋃ q : SL(2, ℤ) ⧸ Gamma0 M, {w | (c : ℂ) * l (q.out⁻¹) - w ∈ L.lattice}) ∪
    ⋃ z ∈ {τ : ℍ | f τ = 0}, {w | (c : ℂ) * aux_sym_10246 a z - w ∈ L.lattice}, ?_, ?_⟩
  · exact (Set.countable_iUnion fun q => complex_mem_lem_36 L _).union
      (aux_sym_5944.biUnion fun z _ => complex_mem_lem_36 L _)
  intro k w hw
  by_contra hcon
  obtain ⟨U, hSU, h_step_46199⟩ := mem_closure_iff_ultrafilter.1 hw
  have hxw : Tendsto (fun x : ℂ => x) (U : Filter ℂ) (𝓝 w) := tendsto_id'.2 h_step_46199
  have hwit : ∀ x ∈ {w | complexDef_462 M a c L k w}, ∃ (q : Fin k → SL(2, ℤ) ⧸ Gamma0 M) (ρ : Fin k → ℍ),
      (∀ i, ρ i ∈ ModularGroup.fd) ∧ (∀ i, (c : ℂ) * aux_sym_10246 a ((q i).out⁻¹ • ρ i) - x ∈ L.lattice) ∧
      ∀ i j, ∀ γ ∈ Gamma0 M, γ • ((q i).out⁻¹ • ρ i) = (q j).out⁻¹ • ρ j → i = j :=
    fun x hx => eq_of_complex_lem_261 hP hx
  choose! q ρ h_step_54404 h_step_33061 h_step_25996 using hwit
  have hq : ∀ i, ∃ q₀, ∀ᶠ x in (U : Filter ℂ), q x i = q₀ := by
    intro i
    obtain ⟨q₀, hq₀⟩ := (U.map fun x => q x i).eq_pure_of_finite
    refine ⟨q₀, ?_⟩
    have hmem : ({q₀} : Set _) ∈ U.map fun x => q x i := by
      rw [hq₀]
      exact Ultrafilter.mem_pure.2 rfl
    exact Ultrafilter.mem_map.1 hmem
  choose q₀ hq₀ using hq
  have h_step_52168 : ∀ᶠ x in (U : Filter ℂ), x ∈ {w | complexDef_462 M a c L k w} ∧ ∀ i, q x i = q₀ i :=
    (show ∀ᶠ x in (U : Filter ℂ), x ∈ {w | complexDef_462 M a c L k w} from hSU).and
      (Filter.eventually_all.2 hq₀)
  have h_step_50986 : ∀ i, ∃ τ₀ : ℍ, Tendsto (fun x => ρ x i) (U : Filter ℂ) (𝓝 τ₀) := by
    intro i
    rcases aux_sym_2844 U (ρ := fun x => ρ x i)
        (h_step_52168.mono fun x hx => h_step_54404 x hx.1 i) with h | h
    · exact h
    · exfalso
      have h1 : Tendsto (fun x => (c : ℂ) * aux_sym_10246 a ((q₀ i).out⁻¹ • ρ x i) - x) (U : Filter ℂ)
          (𝓝 ((c : ℂ) * l (q₀ i).out⁻¹ - w)) :=
        (((hl _).comp h).const_mul _).sub hxw
      have h2 : (c : ℂ) * l (q₀ i).out⁻¹ - w ∈ (L.lattice : Set ℂ) :=
        L.isClosed_lattice.mem_of_tendsto h1 (h_step_52168.mono fun x hx => by
          simpa [hx.2 i] using h_step_33061 x hx.1 i)
      exact hcon (Or.inl (Or.inl (Set.mem_iUnion.2 ⟨q₀ i, h2⟩)))
  choose τ₀ h_step_13602 using h_step_50986
  have h_step_40128 : ∀ i, Tendsto (fun x => (q x i).out⁻¹ • ρ x i) (U : Filter ℂ)
      (𝓝 ((q₀ i).out⁻¹ • τ₀ i)) := by
    intro i
    refine ((continuous_lem_59 _).continuousAt.tendsto.comp (h_step_13602 i)).congr' ?_
    exact h_step_52168.mono fun x hx => by simp [hx.2 i]
  have h_step_23817 : ∀ i, (c : ℂ) * aux_sym_10246 a ((q₀ i).out⁻¹ • τ₀ i) - w ∈ L.lattice := by
    intro i
    exact L.isClosed_lattice.mem_of_tendsto
      ((((hcont.tendsto _).comp (h_step_40128 i)).const_mul (c : ℂ)).sub hxw)
      (h_step_52168.mono fun x hx => h_step_33061 x hx.1 i)
  refine hcon (Or.inr ⟨fun i => (q₀ i).out⁻¹ • τ₀ i, h_step_23817, ?_⟩)
  intro i j γ hγ h_step_25772
  by_cases hz : f ((q₀ j).out⁻¹ • τ₀ j) = 0
  · exact (hcon (Or.inl (Or.inr (Set.mem_biUnion (show _ ∈ {τ : ℍ | f τ = 0} from hz)
      (show w ∈ {w | (c : ℂ) * aux_sym_10246 a _ - w ∈ L.lattice} from h_step_23817 j))))).elim
  obtain ⟨V, hV, hinj⟩ := nhds_mem_of_complex_deriv_lem hΦ
    (τ₀ := (q₀ j).out⁻¹ • τ₀ j)
    (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.2 Real.pi_ne_zero))
      Complex.I_ne_zero) hz)
  have h_step_15023 : Tendsto (fun x => γ • ((q x i).out⁻¹ • ρ x i)) (U : Filter ℂ)
      (𝓝 ((q₀ j).out⁻¹ • τ₀ j)) := by
    have h_step_24809 : γ • ((q₀ i).out⁻¹ • τ₀ i) = (q₀ j).out⁻¹ • τ₀ j := h_step_25772
    have := (continuous_lem_59 γ).continuousAt.tendsto.comp (h_step_40128 i)
    rw [h_step_24809] at this
    exact this
  have hd : ∀ᶠ x in (U : Filter ℂ), (c : ℂ) * aux_sym_10246 a (γ • ((q x i).out⁻¹ • ρ x i)) -
      (c : ℂ) * aux_sym_10246 a ((q x j).out⁻¹ • ρ x j) ∈ L.lattice := h_step_52168.mono fun x hx => by
    have h1 := hP γ hγ ((q x i).out⁻¹ • ρ x i)
    have h2 := h_step_33061 x hx.1 i
    have h3 := h_step_33061 x hx.1 j
    have := L.lattice.sub_mem (L.lattice.add_mem h1 h2) h3
    convert this using 1
    ring
  have h_step_34166 : Tendsto (fun x => (c : ℂ) * aux_sym_10246 a (γ • ((q x i).out⁻¹ • ρ x i)) -
      (c : ℂ) * aux_sym_10246 a ((q x j).out⁻¹ • ρ x j)) (U : Filter ℂ) (𝓝 0) := by
    have := (((hcont.tendsto _).comp h_step_15023).const_mul (c : ℂ)).sub
      (((hcont.tendsto _).comp (h_step_40128 j)).const_mul (c : ℂ))
    simpa using this
  have h0 := eventually_eq_zero_of_complex_tendsto_lem L hd h_step_34166
  obtain ⟨x, hx, h0x, h_step_1174, h_step_1482⟩ := (h_step_52168.and (h0.and ((h_step_15023.eventually_mem hV).and ((h_step_40128 j).eventually_mem hV)))).exists
  have heq : γ • ((q x i).out⁻¹ • ρ x i) = (q x j).out⁻¹ • ρ x j :=
    hinj h_step_1174 h_step_1482 (mul_left_cancel₀ hc0 (sub_eq_zero.1 h0x))
  exact h_step_25996 x hx.1 i j γ hγ heq

end AuxNs3019
