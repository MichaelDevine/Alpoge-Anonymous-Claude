module
public import Proofs.ConvexMeasure.CorollariesNormIntegral
public import Proofs.CoreArithmetic.CorollariesComplexAnalyticEq
public import Proofs.ComplexAnalytic.CorollariesAbsEqZero
public import Proofs.MatrixLinear.CorollariesMatrixLinearExistsPart3
public import Proofs.TensorLiouville.CorollariesTendstoExists20
public import Proofs.CoreArithmetic.CorollariesContDeriv

@[expose] public section

namespace Corollaries

open AbcStatement Real MeasureTheory UpperHalfPlane CongruenceSubgroup Filter Topology
open scoped MatrixGroups ModularForm ENNReal

private lemma matrix_abs_mem_of_cont_lem (g : SL(2, ℤ)) : Continuous fun τ : ℍ => g • τ :=
  continuous_const_smul (Matrix.SpecialLinearGroup.mapGL ℝ g)

private lemma abs_mem_lem_192 (L : PeriodPair) (x : ℂ) :
    {w : ℂ | x - w ∈ L.lattice}.Countable := by
  refine Set.Countable.mono ?_ ((complex_analytic_eq_lem_28 L).image fun l => x - l)
  intro w hw
  exact ⟨x - w, hw, by ring⟩

theorem tensor_liouville_eq_lem_456 : IsConvexMeasureEqPred222 := by
  intro hE M f a c L hM hc ha hf hP
  have : NeZero M := ⟨by omega⟩
  obtain ⟨-, diff_deriv_eq_lem_12, -, hlim⟩ := hE M f a hM hf
  have hΦ : ∀ τ : ℍ, HasDerivAt (fun z : ℂ => abelianHeightsDef_800 a (ofComplex z))
      (2 * π * Complex.I * (f : ℍ → ℂ) τ) τ := by
    intro τ
    simpa using diff_deriv_eq_lem_12 1 τ
  have hcont : Continuous (abelianHeightsDef_800 a) := cont_prop_of_has_deriv_lem hΦ
  choose l hl using hlim
  have IsConvexMeasureExistsPred82 : {τ : ℍ | f τ = 0}.Countable := abs_eq_zero_lem_66 f a hf ha
  have : Fintype (SL(2, ℤ) ⧸ Gamma0 M) := Subgroup.fintypeQuotientOfFiniteIndex
  have hc0 : (c : ℂ) ≠ 0 := by exact_mod_cast (show c ≠ 0 by omega)
  refine ⟨(⋃ q : SL(2, ℤ) ⧸ Gamma0 M, {w | (c : ℂ) * l (q.out⁻¹) - w ∈ L.lattice}) ∪
    ⋃ z ∈ {τ : ℍ | f τ = 0}, {w | (c : ℂ) * abelianHeightsDef_800 a z - w ∈ L.lattice}, ?_, ?_⟩
  · exact (Set.countable_iUnion fun q => abs_mem_lem_192 L _).union
      (IsConvexMeasureExistsPred82.biUnion fun z _ => abs_mem_lem_192 L _)
  intro k w hw
  by_contra hcon
  obtain ⟨U, hSU, h_eq_hyp_8038⟩ := mem_closure_iff_ultrafilter.1 hw
  have hxw : Tendsto (fun x : ℂ => x) (U : Filter ℂ) (𝓝 w) := tendsto_id'.2 h_eq_hyp_8038
  have hwit : ∀ x ∈ {w | IsConvexMeasureExistsPred116 M a c L k w}, ∃ (q : Fin k → SL(2, ℤ) ⧸ Gamma0 M) (ρ : Fin k → ℍ),
      (∀ i, ρ i ∈ ModularGroup.fd) ∧ (∀ i, (c : ℂ) * abelianHeightsDef_800 a ((q i).out⁻¹ • ρ i) - x ∈ L.lattice) ∧
      ∀ i j, ∀ γ ∈ Gamma0 M, γ • ((q i).out⁻¹ • ρ i) = (q j).out⁻¹ • ρ j → i = j :=
    fun x hx => matrix_linear_exists_lem_376 hP hx
  choose! q ρ h_step_hyp_61484 h_step_hyp_37446 h_inj_hyp_162 using hwit
  have hq : ∀ i, ∃ q₀, ∀ᶠ x in (U : Filter ℂ), q x i = q₀ := by
    intro i
    obtain ⟨q₀, hq₀⟩ := (U.map fun x => q x i).eq_pure_of_finite
    refine ⟨q₀, ?_⟩
    have hmem : ({q₀} : Set _) ∈ U.map fun x => q x i := by
      rw [hq₀]
      exact Ultrafilter.mem_pure.2 rfl
    exact Ultrafilter.mem_map.1 hmem
  choose q₀ hq₀ using hq
  have h_step_hyp_58940 : ∀ᶠ x in (U : Filter ℂ), x ∈ {w | IsConvexMeasureExistsPred116 M a c L k w} ∧ ∀ i, q x i = q₀ i :=
    (show ∀ᶠ x in (U : Filter ℂ), x ∈ {w | IsConvexMeasureExistsPred116 M a c L k w} from hSU).and
      (Filter.eventually_all.2 hq₀)
  have h_exists_hyp_388 : ∀ i, ∃ τ₀ : ℍ, Tendsto (fun x => ρ x i) (U : Filter ℂ) (𝓝 τ₀) := by
    intro i
    rcases tendsto_exists_lem_20 U (ρ := fun x => ρ x i)
        (h_step_hyp_58940.mono fun x hx => h_step_hyp_61484 x hx.1 i) with h | h
    · exact h
    · exfalso
      have h1 : Tendsto (fun x => (c : ℂ) * abelianHeightsDef_800 a ((q₀ i).out⁻¹ • ρ x i) - x) (U : Filter ℂ)
          (𝓝 ((c : ℂ) * l (q₀ i).out⁻¹ - w)) :=
        (((hl _).comp h).const_mul _).sub hxw
      have h2 : (c : ℂ) * l (q₀ i).out⁻¹ - w ∈ (L.lattice : Set ℂ) :=
        L.isClosed_lattice.mem_of_tendsto h1 (h_step_hyp_58940.mono fun x hx => by
          simpa [hx.2 i] using h_step_hyp_37446 x hx.1 i)
      exact hcon (Or.inl (Or.inl (Set.mem_iUnion.2 ⟨q₀ i, h2⟩)))
  choose τ₀ h_step_hyp_15398 using h_exists_hyp_388
  have h_tendsto_hyp_106 : ∀ i, Tendsto (fun x => (q x i).out⁻¹ • ρ x i) (U : Filter ℂ)
      (𝓝 ((q₀ i).out⁻¹ • τ₀ i)) := by
    intro i
    refine ((matrix_abs_mem_of_cont_lem _).continuousAt.tendsto.comp (h_step_hyp_15398 i)).congr' ?_
    exact h_step_hyp_58940.mono fun x hx => by simp [hx.2 i]
  have h_step_hyp_26934 : ∀ i, (c : ℂ) * abelianHeightsDef_800 a ((q₀ i).out⁻¹ • τ₀ i) - w ∈ L.lattice := by
    intro i
    exact L.isClosed_lattice.mem_of_tendsto
      ((((hcont.tendsto _).comp (h_tendsto_hyp_106 i)).const_mul (c : ℂ)).sub hxw)
      (h_step_hyp_58940.mono fun x hx => h_step_hyp_37446 x hx.1 i)
  refine hcon (Or.inr ⟨fun i => (q₀ i).out⁻¹ • τ₀ i, h_step_hyp_26934, ?_⟩)
  intro i j γ hγ h_step_hyp_29162
  by_cases hz : f ((q₀ j).out⁻¹ • τ₀ j) = 0
  · exact (hcon (Or.inl (Or.inr (Set.mem_biUnion (show _ ∈ {τ : ℍ | f τ = 0} from hz)
      (show w ∈ {w | (c : ℂ) * abelianHeightsDef_800 a _ - w ∈ L.lattice} from h_step_hyp_26934 j))))).elim
  obtain ⟨V, hV, hinj⟩ := core_arithmetic_exists_of_has_deriv_lem hΦ
    (τ₀ := (q₀ j).out⁻¹ • τ₀ j)
    (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.2 Real.pi_ne_zero))
      Complex.I_ne_zero) hz)
  have h_tendsto_hyp_32 : Tendsto (fun x => γ • ((q x i).out⁻¹ • ρ x i)) (U : Filter ℂ)
      (𝓝 ((q₀ j).out⁻¹ • τ₀ j)) := by
    have h_step_hyp_28060 : γ • ((q₀ i).out⁻¹ • τ₀ i) = (q₀ j).out⁻¹ • τ₀ j := h_step_hyp_29162
    have := (matrix_abs_mem_of_cont_lem γ).continuousAt.tendsto.comp (h_tendsto_hyp_106 i)
    rw [h_step_hyp_28060] at this
    exact this
  have hd : ∀ᶠ x in (U : Filter ℂ), (c : ℂ) * abelianHeightsDef_800 a (γ • ((q x i).out⁻¹ • ρ x i)) -
      (c : ℂ) * abelianHeightsDef_800 a ((q x j).out⁻¹ • ρ x j) ∈ L.lattice := h_step_hyp_58940.mono fun x hx => by
    have h1 := hP γ hγ ((q x i).out⁻¹ • ρ x i)
    have h2 := h_step_hyp_37446 x hx.1 i
    have h3 := h_step_hyp_37446 x hx.1 j
    have := L.lattice.sub_mem (L.lattice.add_mem h1 h2) h3
    convert this using 1
    ring
  have h_tendsto_hyp_86 : Tendsto (fun x => (c : ℂ) * abelianHeightsDef_800 a (γ • ((q x i).out⁻¹ • ρ x i)) -
      (c : ℂ) * abelianHeightsDef_800 a ((q x j).out⁻¹ • ρ x j)) (U : Filter ℂ) (𝓝 0) := by
    have := (((hcont.tendsto _).comp h_tendsto_hyp_32).const_mul (c : ℂ)).sub
      (((hcont.tendsto _).comp (h_tendsto_hyp_106 j)).const_mul (c : ℂ))
    simpa using this
  have h0 := core_arithmetic_eventually_of_tendsto_lem_2 L hd h_tendsto_hyp_86
  obtain ⟨x, hx, h0x, h_witt_ne_hyp, h_ideal_eq_hyp⟩ := (h_step_hyp_58940.and (h0.and ((h_tendsto_hyp_32.eventually_mem hV).and ((h_tendsto_hyp_106 j).eventually_mem hV)))).exists
  have heq : γ • ((q x i).out⁻¹ • ρ x i) = (q x j).out⁻¹ • ρ x j :=
    hinj h_witt_ne_hyp h_ideal_eq_hyp (mul_left_cancel₀ hc0 (sub_eq_zero.1 h0x))
  exact h_inj_hyp_162 x hx.1 i j γ hγ heq

end Corollaries
