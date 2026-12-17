module

public import Proofs.Measure.MeasurableMeasureIntegrable8
public import Proofs.Measure.MeasureEventuallyFilterLe18

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs1425
open aux_sym_10020 AuxNs355
variable {K : Type} [Field K] {M N : aux_sym_3844.{0} K}

section auxDef_4178
variable {d : aux_sym_3844.AuxStruct334 M N} {V : M.F} {V' : N.F} (h : aux_sym_3844.AuxNs2751 d V V')
include h

theorem aux_eq_lem_2206 (x : M.F) : (d.aux_sym_4638 x ⊞₂ V').aux_decl_3 = measureDef_9 x V := by
  have pair : aux_sym_6440.aux_decl_825 (d.aux_sym_4638 x) (d.aux_sym_4638 V) = aux_sym_6440.aux_decl_825 x V := aux_sym_6440.aux_eq_lem_3696 _ _ _ (h.aux_sym_4277 x).le
  have back : d.aux_sym_4638 V ⊞₂ (d.aux_sym_4638 x ⊞₂ V') = d.aux_sym_4638 x := by
    rw [aux_sym_7494]; exact h.aux_sym_2786.symm.aux_eq_lem_8972 (h.aux_sym_10934 x).symm
  have sum := aux_sym_6440.aux_eq_lem_11724 (d.aux_sym_4638 V) (d.aux_sym_4638 x ⊞₂ V')
  rw [back] at sum
  rw [measureDef_9, ← pair, aux_sym_6440.aux_eq_lem_4314, sum, ← aux_sym_6440.aux_eq_lem_6242 (d.aux_sym_4638 V), Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext q
  simp

theorem dist_eq_lem_27 (x y : M.F) : dist (d.aux_sym_4638 x ⊞₂ V') (d.aux_sym_4638 y ⊞₂ V') = distNnrealIInfDef V x y := by
  rw [h.aux_sym_2786.symm.dist_lem_19 (h.aux_sym_10934 x).symm (h.aux_sym_10934 y).symm, aux_eq_lem_4816 h]

theorem aux_eq_lem_7155 (u : M.F) : d.aux_sym_4638 (u ⊞₂ V) ⊞₂ V' = d.aux_sym_4638 u := by
  rw [d.aux_eq_lem_15705 (h.aux_sym_4277 u), h.aux_sym_2786.aux_eq_lem_8972 (h.aux_sym_10934 u)]

theorem integral_dist_le_lem_4 (x : M.F) (A : ℝ) :
    dist (d.aux_sym_4638 x ⊞₂ V') ((d.aux_sym_4638 x ⊞₂ V').aux_decl_133 A.toNNReal) ^ 2 ≤ ∫ t, (max (|t| - A) 0) ^ 2 ∂measureDef_9 x V := by
  rw [aux_sym_6440.integral_dist_eq_of_nnreal_lem, aux_eq_lem_2206 h]
  refine integral_mono (integrable_lem_8 (aux_lem_2067 x V) _) (integrable_lem_8 (aux_lem_2067 x V) _) fun t => ?_
  exact pow_le_pow_left₀ (le_max_right _ _) (max_le_max_right _ (by linarith [Real.le_coe_toNNReal A])) 2
end auxDef_4178

theorem eventually_filter_eq_of_subgroup_lem {I : Type} {𝒰 : Ultrafilter I} {P : I → aux_sym_3844.{0} K} (U : aux_sym_3844.AuxNs398 𝒰 P N)
    {Γ : Type} [Group Γ] (H : I → Subgroup Γ) (hH : ∀ g, ∀ᶠ i in (𝒰 : Filter I), g ∈ H i)
    (b : ∀ i, aux_sym_3844.AuxStruct247 (H i) (P i)) : ∃ (B : aux_sym_3844.AuxStruct247 Γ N) (π : Γ → ∀ i, H i),
      (∀ g, ∀ᶠ i in (𝒰 : Filter I), (π g i : Γ) = g) ∧
      ∀ g ι [Fintype ι] S, (B.hom g).app ι (U.aux_sym_205 S) = U.aux_sym_205 fun i => ((b i).hom (π g i)).app ι (S i) := by
  classical
  obtain ⟨B, hB⟩ := U.aux_lem_23046 b
  let π : Γ → ∀ i, H i := fun g i => if h : g ∈ H i then ⟨g, h⟩ else 1
  have hπ : ∀ g, ∀ᶠ i in (𝒰 : Filter I), (π g i : Γ) = g := fun g => (hH g).mono fun i hi => by simp [π, hi]
  have germ : ∀ {σ τ : ∀ i, H i}, (∀ᶠ i in (𝒰 : Filter I), σ i = τ i) →
      ∀ ι [Fintype ι] S, (B.hom σ).app ι S = (B.hom τ).app ι S := fun e ι _ S => by
    obtain ⟨S, rfl⟩ := U.aux_surjective_lem_46 S
    rw [hB, hB]
    exact U.aux_eq_lem_16480 (e.mono fun i hi => by rw [hi])
  refine ⟨⟨⟨fun g => B.hom (π g), fun ι _ S => ?_, fun g g' ι _ S => ?_⟩, fun g => B.aux_sym_6360 (π g)⟩, π, hπ,
    fun g => hB (π g)⟩
  · exact (germ ((hπ 1).mono fun i hi => Subtype.ext hi) ι S).trans (B.one ι S)
  · refine (germ ?_ ι S).trans (B.mul (π g) (π g') ι S)
    filter_upwards [hπ g, hπ g', hπ (g * g')] with i h₁ h₂ h₃
    exact Subtype.ext (by rw [h₃, Pi.mul_apply, Subgroup.coe_mul, h₁, h₂])

end aux_sym_4249.aux_sym_1256.AuxNs1425
