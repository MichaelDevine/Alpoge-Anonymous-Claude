module

public import Proofs.Measure.MeasureIntegrableIntegralLe36
public import Proofs.Measure.MeasureTendstoEventuallyEq3

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_4249.aux_sym_1256.AuxNs1425

open aux_sym_10020 AuxNs355

variable {K : Type} [Field K] {M N : aux_sym_3844.{0} K}

private theorem aux_eq_lem_1559 {L : Type} [aux_sym_7861 L] (z : aux_sym_6440 L) :
    z.aux_decl_3 = (aux_sym_6440.aux_decl_825 z 0).map fun q => q.1 - q.2 := by
  have e := congrArg (Measure.map fun q : ℝ × ℝ => 2 * q.1 - q.2) (aux_sym_6440.aux_eq_lem_11724 z 0)
  rw [aux_sym_4274, aux_sym_6440.aux_eq_lem_8437, Measure.map_map, Measure.map_map] at e
  · simpa only [Function.comp_def, two_mul, add_sub_cancel_right, add_sub_add_left_eq_sub,
      Measure.map_id'] using e
  all_goals fun_prop

section auxDef_4178

variable {d : aux_sym_3844.AuxStruct334 M N} {V : M.F} {V' : N.F} (h : aux_sym_3844.AuxNs2751 d V V')
include h

theorem aux_eq_lem_2206 (x : M.F) : (d.aux_sym_4638 x ⊞₂ V').aux_decl_3 = measureDef_9 x V := by
  have e := aux_eq_lem_11394 V' (d.aux_sym_4638 x) (d.aux_sym_4638 V)
    (h.aux_sym_2786.symm.aux_eq_lem_12972 (h.aux_sym_10934 x).symm (h.aux_sym_10934 V).symm)
  rw [h.aux_sym_2786] at e
  rw [aux_eq_lem_1559, ← measureDef_9, e, measureDef_9, measureDef_9]
  exact congrArg _ (aux_sym_6440.aux_eq_lem_3696 _ _ _ (h.aux_sym_4277 x).le)

theorem dist_eq_lem_27 (x y : M.F) : dist (d.aux_sym_4638 x ⊞₂ V') (d.aux_sym_4638 y ⊞₂ V') = distNnrealIInfDef V x y := by
  rw [h.aux_sym_2786.symm.dist_lem_19 (h.aux_sym_10934 x).symm (h.aux_sym_10934 y).symm, h.dist_nnreal_eq_lem_3]
  rfl

theorem aux_eq_lem_7155 (u : M.F) : d.aux_sym_4638 (u ⊞₂ V) ⊞₂ V' = d.aux_sym_4638 u := by
  rw [d.aux_eq_lem_15705 (h.aux_sym_4277 u), h.aux_sym_2786.aux_eq_lem_8972 (h.aux_sym_10934 u)]

theorem integral_dist_le_lem_4 (x : M.F) (A : ℝ) : dist (d.aux_sym_4638 x ⊞₂ V') ((d.aux_sym_4638 x ⊞₂ V').aux_decl_133 A.toNNReal) ^ 2
    ≤ ∫ t, (max (|t| - A) 0) ^ 2 ∂measureDef_9 x V := by
  rw [aux_sym_6440.integral_dist_eq_of_nnreal_lem, aux_eq_lem_2206 h]
  exact integral_mono (integrable_lem_8 (aux_lem_2067 _ _) _)
    (integrable_lem_8 (aux_lem_2067 _ _) A) fun t => by gcongr; exact Real.le_coe_toNNReal A

end auxDef_4178

theorem eventually_filter_eq_of_subgroup_lem {I : Type} {𝒰 : Ultrafilter I} {P : I → aux_sym_3844.{0} K}
    (U : aux_sym_3844.AuxNs398 𝒰 P N) {Γ : Type} [Group Γ] (H : I → Subgroup Γ)
    (hH : ∀ g, ∀ᶠ i in (𝒰 : Filter I), g ∈ H i) (b : ∀ i, aux_sym_3844.AuxStruct247 (H i) (P i)) :
    ∃ (B : aux_sym_3844.AuxStruct247 Γ N) (π : Γ → ∀ i, H i), (∀ g, ∀ᶠ i in (𝒰 : Filter I), (π g i : Γ) = g) ∧
      ∀ g ι [Fintype ι] S, (B.hom g).app ι (U.aux_sym_205 S) =
        U.aux_sym_205 fun i => ((b i).hom (π g i)).app ι (S i) := by
  classical
  obtain ⟨c, hc⟩ := U.aux_lem_23046 b
  let π : Γ → ∀ i, H i := fun g i => if h : g ∈ H i then ⟨g, h⟩ else 1
  have hπ : ∀ g, ∀ᶠ i in (𝒰 : Filter I), (π g i : Γ) = g := fun g =>
    (hH g).mono fun i h => by simp [π, h]
  have mul : ∀ g h, c.hom (π (g * h)) = c.hom (π g * π h) := fun g h => AuxStruct26.Hom.ext fun ι _ A => by
    obtain ⟨S, rfl⟩ := U.aux_surjective_lem_46 A
    rw [hc, hc]
    refine U.aux_eq_lem_16480 ((((hπ g).and (hπ h)).and (hπ (g * h))).mono fun i e => ?_)
    rw [(Subtype.ext (by rw [e.2, Pi.mul_apply, Subgroup.coe_mul, e.1.1, e.1.2]) :
      π (g * h) i = (π g * π h) i)]
  refine ⟨⟨⟨fun g => c.hom (π g), fun ι _ A => ?_,
    fun g h ι _ A => by rw [mul]; exact c.mul _ _ ι A⟩, fun g => c.aux_sym_6360 (π g)⟩, π, hπ,
    fun g ι _ S => hc (π g) ι S⟩
  rw [show π 1 = 1 from funext fun i => Subtype.ext (by simp [π])]; exact c.one ι A

end aux_sym_4249.aux_sym_1256.AuxNs1425
