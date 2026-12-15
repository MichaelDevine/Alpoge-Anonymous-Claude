import Proofs.CoreArithmetic.CoreArithmeticNs2042CmfieldProperties

namespace Arithmetic2.MilnorWood.CoreArithmeticNs2162.CoreArithmeticNs2042
open Arithmetic2.MilnorWood.Order Arithmetic2.MilnorWood.CoreArithmeticNs52

section
variable {d : ℕ} {V : Type}

private theorem core_arithmetic_eq_lem_5416 (i : Fin d) : gen i * gen i = (1 : Order.CoreArithmeticNs212 d) := by
  have h := PresentedGroup.one_of_mem
    (rels := Set.range fun i : Fin d => FreeGroup.of i * FreeGroup.of i) (Set.mem_range_self i)
  rwa [map_mul] at h

private theorem core_arithmetic_eq_lem_11158 (i : Fin d) : (gen i)⁻¹ = (gen i : Order.CoreArithmeticNs212 d) :=
  inv_eq_of_mul_eq_one_right (core_arithmetic_eq_lem_5416 i)

private theorem abs_mem_lem_142 [DecidableEq V] {e : Sym2 V} (he : e.IsDiag) (w : V) : matrix_lt_lem e w = w := by
  induction e using Sym2.ind with
  | h a b =>
    rw [Sym2.mk_isDiag_iff] at he
    subst he
    simp [CoreArithmeticNs52.matrix_lt_lem]

private theorem core_arithmetic_eq_lem_17182 {e : Sym2 V} (he : e.IsDiag) {u w : V} (hu : u ∈ e) (hw : w ∈ e) :
    u = w := by
  induction e using Sym2.ind with
  | h a b =>
    rw [Sym2.mk_isDiag_iff] at he
    subst he
    rw [Sym2.mem_iff, or_self] at hu hw
    rw [hu, hw]

private theorem core_arithmetic_mem_lem_654 (S : Finset (Fin d)) : coreArithmeticDef_36 S ∈ core_arithmetic_prop_lem_12 S := by
  unfold coreArithmeticDef_36 abs_sum_exists_of_deg_lem
  apply Subgroup.list_prod_mem
  intro x hx
  simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hx
  obtain ⟨i, hi, rfl⟩ := hx
  exact Subgroup.subset_closure ⟨i, hi, rfl⟩

variable [DecidableEq V] [Fintype V] (hW : IsCombinatoricsGraphMemPred) (ε : Fin (d + 2) → Sym2 V)
include hW

private theorem core_arithmetic_eq_lem_14152 (v : V) (g h : Order.CoreArithmeticNs212 (d + 2)) : combinatoricsGraphDef_16 ε v (g * h) = combinatoricsGraphDef_16 ε (combinatoricsGraphDef_16 ε v g) h :=
  (((hW d V ε v).2.2.2.2 g).1 h).1

private theorem core_arithmetic_eq_lem_3216 (v : V) (g h : Order.CoreArithmeticNs212 (d + 2)) :
    derivDef_8 ε v (g * h) = derivDef_8 ε v g * derivDef_8 ε (combinatoricsGraphDef_16 ε v g) h :=
  (((hW d V ε v).2.2.2.2 g).1 h).2

private theorem core_arithmetic_eq_lem_22938 (v : V) : combinatoricsGraphDef_16 ε v 1 = v := (hW d V ε v).2.1

private theorem core_arithmetic_eq_lem_8886 (v : V) : derivDef_8 ε v 1 = 1 := (hW d V ε v).2.2.1

private theorem core_arithmetic_mem_lem_68 (v : V) (i : Fin (d + 2)) : combinatoricsGraphDef_16 ε v (gen i) = CoreArithmeticNs52.matrix_lt_lem (ε i) v :=
  ((hW d V ε v).2.2.2.1 i).1

private theorem core_arithmetic_mem_lem_166 (v : V) (i : Fin (d + 2)) :
    derivDef_8 ε v (gen i) = if v ∈ ε i then gen i else 1 :=
  ((hW d V ε v).2.2.2.1 i).2

private theorem card_dvd_lem_6 (v : V) (g : Order.CoreArithmeticNs212 (d + 2)) : combinatoricsGraphDef_16 ε v (derivDef_8 ε v g) = combinatoricsGraphDef_16 ε v g :=
  ((hW d V ε v).2.2.2.2 g).2.1

private theorem core_arithmetic_eq_lem_21880 (hS : IsCoreArithmeticMemPred12) (hε : ∀ i, ¬(ε i).IsDiag) {T : Finset (Fin (d + 2))}
    (hT : ∀ v, Closed2 ε T v) (w : V) {g g' : Order.CoreArithmeticNs212 (d + 2)} (hg : g ∈ core_arithmetic_prop_lem_12 T) (hg' : g' ∈ core_arithmetic_prop_lem_12 T)
    (h : combinatoricsGraphDef_16 ε w g = combinatoricsGraphDef_16 ε w g') : derivDef_8 ε w g = derivDef_8 ε w g' := by
  have mvpoly_poly_tot_deg_le_lem_206 : g' = g * (g⁻¹ * g') := by group
  have IsTensorLiouvillePropPred10 : combinatoricsGraphDef_16 ε (combinatoricsGraphDef_16 ε w g) (g⁻¹ * g') = combinatoricsGraphDef_16 ε w g := by
    rw [← core_arithmetic_eq_lem_14152 hW, ← mvpoly_poly_tot_deg_le_lem_206, h]
  have matrix_linear_le_lem_796 := hS d V ε T (combinatoricsGraphDef_16 ε w g) hε (hT _) (g⁻¹ * g') (mul_mem (inv_mem hg) hg') IsTensorLiouvillePropPred10
  rw [mvpoly_poly_tot_deg_le_lem_206, core_arithmetic_eq_lem_3216 hW, matrix_linear_le_lem_796, mul_one]

private theorem core_arithmetic_eq_lem_23078 (hS : IsCoreArithmeticMemPred12) (hε : ∀ i, ¬(ε i).IsDiag) {T : Finset (Fin (d + 2))}
    (hT : ∀ v, Closed2 ε T v) (w : V) : ((fun g => derivDef_8 ε w g) '' (core_arithmetic_prop_lem_12 T : Set (Order.CoreArithmeticNs212 (d + 2)))).Finite := by
  apply Set.Finite.of_finite_image (f := combinatoricsGraphDef_16 ε w) (Set.toFinite _)
  rintro _ ⟨g, hg, rfl⟩ _ ⟨g', hg', rfl⟩ h
  simp only [card_dvd_lem_6 hW] at h
  exact core_arithmetic_eq_lem_21880 hW ε hS hε hT w hg hg' h

end

theorem core_arithmetic_eq_lem_2948 : IsCoreArithmeticEqPred648 := by
  intro IsCombinatoricsGraphIffPred16 erase val_fld_4240
  unfold IsAbsMemPred2 IsCoreArithmeticPropPred38
  intro d D V _ _ j ε ε' schemes_curves_eq_lem_3492 S hclosed h_eq_hyp_1346 v
  have hW := IsCombinatoricsGraphIffPred16.val_fld_4346
  set T : Finset (Fin (d + 2)) := {i | j i ∈ S} with h_step_hyp_60652
  have hε : ∀ i, ¬(ε i).IsDiag := fun i => (schemes_curves_eq_lem_3492.1 i).2
  obtain ⟨π, σ, hgen, -, -, h_eq_hyp_3342⟩ := erase d D V j ε ε' schemes_curves_eq_lem_3492
  have h_log_height_hyp_40 : ∀ g ∈ core_arithmetic_prop_lem_12 T, σ g ∈ core_arithmetic_prop_lem_12 S := by
    intro g hg
    refine (Subgroup.closure_le ((core_arithmetic_prop_lem_12 S).comap σ)).2 ?_ hg
    rintro _ ⟨i, hi, rfl⟩
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, h_step_hyp_60652] at hi
    simp only [SetLike.mem_coe, Subgroup.mem_comap, (hgen i).2]
    exact Subgroup.subset_closure ⟨j i, hi, rfl⟩
  let Inv : Order.CoreArithmeticNs212 (D + 2) → Prop := fun h =>
    (∃ g ∈ core_arithmetic_prop_lem_12 T, combinatoricsGraphDef_16 ε v g = combinatoricsGraphDef_16 ε' v h ∧ derivDef_8 ε' v h = σ (derivDef_8 ε v g)) ∨
    ∃ p ∈ S, p ∉ Set.range j ∧ ∃ u ∈ ε' p, ∃ g ∈ core_arithmetic_prop_lem_12 T, combinatoricsGraphDef_16 ε v g = u ∧ ∃ g' ∈ core_arithmetic_prop_lem_12 T,
      combinatoricsGraphDef_16 ε u g' = combinatoricsGraphDef_16 ε' v h ∧ derivDef_8 ε' v h = σ (derivDef_8 ε v g) * gen p * σ (derivDef_8 ε u g')
  have step : ∀ h, Inv h → ∀ i ∈ S, Inv (h * gen i) := by
    intro h hh i hi
    have hdm := core_arithmetic_eq_lem_14152 hW ε' v h (gen i)
    have hlm := core_arithmetic_eq_lem_3216 hW ε' v h (gen i)
    by_cases hr : i ∈ Set.range j
    · obtain ⟨k, rfl⟩ := hr
      have hk : gen k ∈ core_arithmetic_prop_lem_12 T := Subgroup.subset_closure ⟨k, by simpa [h_step_hyp_60652] using hi, rfl⟩
      have core_arithmetic_eq_lem_3242 : combinatoricsGraphDef_16 ε' (combinatoricsGraphDef_16 ε' v h) (gen (j k)) = combinatoricsGraphDef_16 ε (combinatoricsGraphDef_16 ε' v h) (gen k) := by
        rw [← (hgen k).2]; exact ((h_eq_hyp_3342 _).2 _).1
      have val_fld_1682 : derivDef_8 ε' (combinatoricsGraphDef_16 ε' v h) (gen (j k)) = σ (derivDef_8 ε (combinatoricsGraphDef_16 ε' v h) (gen k)) := by
        rw [← (hgen k).2]; exact ((h_eq_hyp_3342 _).2 _).2
      rcases hh with ⟨g, hg, hd, hx⟩ | ⟨p, hp, hpr, u, hu, g, hg, hgu, g', hg', hd, hx⟩
      · refine Or.inl ⟨g * gen k, mul_mem hg hk, ?_, ?_⟩
        · rw [core_arithmetic_eq_lem_14152 hW, hdm, core_arithmetic_eq_lem_3242, hd]
        · rw [hlm, val_fld_1682, core_arithmetic_eq_lem_3216 hW, map_mul, hx, hd]
      · refine Or.inr ⟨p, hp, hpr, u, hu, g, hg, hgu, g' * gen k, mul_mem hg' hk, ?_, ?_⟩
        · rw [core_arithmetic_eq_lem_14152 hW, hdm, core_arithmetic_eq_lem_3242, hd]
        · rw [hlm, val_fld_1682, core_arithmetic_eq_lem_3216 hW, map_mul, hx, hd]
          simp only [mul_assoc]
    · have hdiag := schemes_curves_eq_lem_3492.2 i hr
      have core_arithmetic_eq_lem_3242 : combinatoricsGraphDef_16 ε' (combinatoricsGraphDef_16 ε' v h) (gen i) = combinatoricsGraphDef_16 ε' v h := by
        rw [core_arithmetic_mem_lem_68 hW, abs_mem_lem_142 hdiag]
      by_cases hm : combinatoricsGraphDef_16 ε' v h ∈ ε' i
      · have val_fld_1682 : derivDef_8 ε' (combinatoricsGraphDef_16 ε' v h) (gen i) = gen i := by simp [core_arithmetic_mem_lem_166 hW, hm]
        rcases hh with ⟨g, hg, hd, hx⟩ | ⟨p, hp, hpr, u, hu, g,           hg, hgu, g', hg', hd, hx⟩
        · refine Or.inr ⟨i, hi, hr, combinatoricsGraphDef_16 ε' v h, hm, g, hg, hd,        1, one_mem _, ?_, ?_⟩
          · rw [core_arithmetic_eq_lem_22938 hW, hdm, core_arithmetic_eq_lem_3242]
          · rw [hlm, val_fld_1682, hx, core_arithmetic_eq_lem_8886 hW, map_one, mul_one]
        · have hpi : p = i := h_eq_hyp_1346 p hp i hi hpr hr u hu (σ g')        (h_log_height_hyp_40 g' hg')
            (by rw [((h_eq_hyp_3342 u).2 g').1, hd]; exact hm)
          subst hpi
          have hud : u = combinatoricsGraphDef_16 ε' v h := core_arithmetic_eq_lem_17182 hdiag                  hu hm
          have matrix_linear_le_lem_796 : derivDef_8 ε u g' = 1 := val_fld_4240 d V ε T u hε (hclosed u) g' hg' (by rw [hd, hud])
          refine Or.inl ⟨g, hg, ?_, ?_⟩
          · rw [hgu, hdm, core_arithmetic_eq_lem_3242, hud]
          · rw [hlm, val_fld_1682, hx, matrix_linear_le_lem_796, map_one, mul_one, mul_assoc,   core_arithmetic_eq_lem_5416, mul_one]
      · have val_fld_1682 : derivDef_8 ε' (combinatoricsGraphDef_16 ε' v h) (gen i) = 1 := by simp [core_arithmetic_mem_lem_166 hW, hm]
        have he : derivDef_8 ε' v (h * gen i) = derivDef_8 ε' v h := by rw  [hlm, val_fld_1682, mul_one]
        have hd' : combinatoricsGraphDef_16 ε' v (h * gen i) = combinatoricsGraphDef_16 ε' v h := by    rw [hdm, core_arithmetic_eq_lem_3242]
        rcases hh with ⟨g, hg, hd, hx⟩ | ⟨p, hp, hpr, u, hu,          g, hg, hgu, g', hg', hd, hx⟩
        · exact Or.inl ⟨g, hg, by rw [hd', hd], by rw [he,            hx]⟩
        · exact Or.inr ⟨p, hp, hpr, u, hu, g, hg, hgu, g',            hg', by rw [hd', hd], by rw [he, hx]⟩
  have hinv : ∀ h ∈ core_arithmetic_prop_lem_12 S, Inv h := by
    intro h hh
    refine Subgroup.closure_induction_right (p := fun h _ => Inv h) ?_ ?_ ?_ hh
    · exact Or.inl ⟨1, one_mem _, by rw [core_arithmetic_eq_lem_22938 hW, core_arithmetic_eq_lem_22938 hW],
        by rw [core_arithmetic_eq_lem_8886 hW, core_arithmetic_eq_lem_8886 hW, map_one]⟩
    · rintro x - _ ⟨i, hi, rfl⟩ hx
      exact step x hx i hi
    · rintro x - _ ⟨i, hi, rfl⟩ hx
      rw [core_arithmetic_eq_lem_11158]
      exact step x hx i hi
  have hF : (σ '' ((fun g => derivDef_8 ε v g) '' (core_arithmetic_prop_lem_12 T : Set (Order.CoreArithmeticNs212 (d + 2)))) ∪
      ⋃ p : Fin (D + 2), ⋃ u : V, Set.image2 (fun a b => σ a * gen p * σ b)
        ((fun g => derivDef_8 ε v g) '' (core_arithmetic_prop_lem_12 T : Set (Order.CoreArithmeticNs212 (d + 2))))
        ((fun g => derivDef_8 ε u g) '' (core_arithmetic_prop_lem_12 T : Set (Order.CoreArithmeticNs212 (d + 2))))).Finite :=
    ((core_arithmetic_eq_lem_23078 hW ε val_fld_4240 hε hclosed v).image σ).union
      (Set.finite_iUnion fun _ => Set.finite_iUnion fun u =>
        (core_arithmetic_eq_lem_23078 hW ε val_fld_4240 hε hclosed v).image2 _ (core_arithmetic_eq_lem_23078 hW ε val_fld_4240 hε hclosed u))
  by_contra hnc
  refine Set.infinite_range_of_injective ((IsCombinatoricsGraphIffPred16.chain D V ε' S v).1 hnc).1 (hF.subset ?_)
  rintro _ ⟨n, rfl⟩
  rcases hinv _ (zpow_mem (core_arithmetic_mem_lem_654 S) n) with
    ⟨g, hg, -, hx⟩ | ⟨p, -, -, u, -, g, hg, rfl, g', hg', -, hx⟩
  · exact Or.inl ⟨_, ⟨g, hg, rfl⟩, hx.symm⟩
  · exact Or.inr (Set.mem_iUnion.2 ⟨p, Set.mem_iUnion.2 ⟨combinatoricsGraphDef_16 ε v g,
      ⟨_, ⟨g, hg, rfl⟩, _, ⟨g', hg', rfl⟩, hx.symm⟩⟩⟩)

end Arithmetic2.MilnorWood.CoreArithmeticNs2162.CoreArithmeticNs2042
