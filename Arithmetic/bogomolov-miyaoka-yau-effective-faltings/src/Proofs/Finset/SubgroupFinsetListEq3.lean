import Proofs.General.AuxDefs44

namespace aux_sym_5167.aux_sym_7962.AuxNs3697.AuxNs3501
open aux_sym_5167.aux_sym_7962.Order aux_sym_5167.aux_sym_7962.AuxNs102

section
variable {d : ℕ} {V : Type}

private theorem aux_sym_2502 (i : Fin d) : gen i * gen i = (1 : Order.aux_sym_348 d) := by
  have h := PresentedGroup.one_of_mem
    (rels := Set.range fun i : Fin d => FreeGroup.of i * FreeGroup.of i) (Set.mem_range_self i)
  rwa [map_mul] at h

private theorem aux_eq_lem_7166 (i : Fin d) : (gen i)⁻¹ = (gen i : Order.aux_sym_348 d) :=
  inv_eq_of_mul_eq_one_right (aux_sym_2502 i)

private theorem aux_eq_lem_5398 [DecidableEq V] {e : Sym2 V} (he : e.IsDiag) (w : V) : aux_sym_159 e w = w := by
  induction e using Sym2.ind with
  | h a b =>
    rw [Sym2.mk_isDiag_iff] at he
    subst he
    simp [AuxNs102.aux_sym_159]

private theorem aux_eq_lem_11096 {e : Sym2 V} (he : e.IsDiag) {u w : V} (hu : u ∈ e) (hw : w ∈ e) :
    u = w := by
  induction e using Sym2.ind with
  | h a b =>
    rw [Sym2.mk_isDiag_iff] at he
    subst he
    rw [Sym2.mem_iff, or_self] at hu hw
    rw [hu, hw]

private theorem aux_sym_5626 (S : Finset (Fin d)) : aux_sym_160 S ∈ aux_sym_60 S := by
  unfold aux_sym_160 aux_sym_133
  apply Subgroup.list_prod_mem
  intro x hx
  simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hx
  obtain ⟨i, hi, rfl⟩ := hx
  exact Subgroup.subset_closure ⟨i, hi, rfl⟩

variable [DecidableEq V] [Fintype V] (hW : cardDef_3) (ε : Fin (d + 2) → Sym2 V)
include hW

private theorem aux_eq_lem_9116 (v : V) (g h : Order.aux_sym_348 (d + 2)) : auxDef_106 ε v (g * h) = auxDef_106 ε (auxDef_106 ε v g) h :=
  (((hW d V ε v).2.2.2.2 g).1 h).1

private theorem aux_eq_lem_2196 (v : V) (g h : Order.aux_sym_348 (d + 2)) :
    aux_sym_310 ε v (g * h) = aux_sym_310 ε v g * aux_sym_310 ε (auxDef_106 ε v g) h :=
  (((hW d V ε v).2.2.2.2 g).1 h).2

private theorem aux_eq_lem_14782 (v : V) : auxDef_106 ε v 1 = v := (hW d V ε v).2.1

private theorem aux_eq_lem_5705 (v : V) : aux_sym_310 ε v 1 = 1 := (hW d V ε v).2.2.1

private theorem aux_eq_lem_628 (v : V) (i : Fin (d + 2)) : auxDef_106 ε v (gen i) = AuxNs102.aux_sym_159 (ε i) v :=
  ((hW d V ε v).2.2.2.1 i).1

private theorem aux_eq_lem_1863 (v : V) (i : Fin (d + 2)) :
    aux_sym_310 ε v (gen i) = if v ∈ ε i then gen i else 1 :=
  ((hW d V ε v).2.2.2.1 i).2

private theorem aux_eq_lem_2851 (v : V) (g : Order.aux_sym_348 (d + 2)) : auxDef_106 ε v (aux_sym_310 ε v g) = auxDef_106 ε v g :=
  ((hW d V ε v).2.2.2.2 g).2.1

private theorem eq_of_finset_lem_383 (hS : auxDef_3966) (hε : ∀ i, ¬(ε i).IsDiag) {T : Finset (Fin (d + 2))}
    (hT : ∀ v, aux_sym_223 ε T v) (w : V) {g g' : Order.aux_sym_348 (d + 2)} (hg : g ∈ aux_sym_60 T) (hg' : g' ∈ aux_sym_60 T)
    (h : auxDef_106 ε w g = auxDef_106 ε w g') : aux_sym_310 ε w g = aux_sym_310 ε w g' := by
  have aux_sym_8200 : g' = g * (g⁻¹ * g') := by group
  have aux_sym_9899 : auxDef_106 ε (auxDef_106 ε w g) (g⁻¹ * g') = auxDef_106 ε w g := by
    rw [← aux_eq_lem_9116 hW, ← aux_sym_8200, h]
  have aux_sym_3753 := hS d V ε T (auxDef_106 ε w g) hε (hT _) (g⁻¹ * g') (mul_mem (inv_mem hg) hg') aux_sym_9899
  rw [aux_sym_8200, aux_eq_lem_2196 hW, aux_sym_3753, mul_one]

private theorem of_finset_lem_364 (hS : auxDef_3966) (hε : ∀ i, ¬(ε i).IsDiag) {T : Finset (Fin (d + 2))}
    (hT : ∀ v, aux_sym_223 ε T v) (w : V) : ((fun g => aux_sym_310 ε w g) '' (aux_sym_60 T : Set (Order.aux_sym_348 (d + 2)))).Finite := by
  apply Set.Finite.of_finite_image (f := auxDef_106 ε w) (Set.toFinite _)
  rintro _ ⟨g, hg, rfl⟩ _ ⟨g', hg', rfl⟩ h
  simp only [aux_eq_lem_2851 hW] at h
  exact eq_of_finset_lem_383 hW ε hS hε hT w hg hg' h

end

theorem aux_lem_3900 : auxDef_3081 := by
  intro aux_sym_4681 erase aux_sym_7064
  unfold auxDef_1177 auxDef_4724
  intro d D V _ _ j ε ε' aux_sym_9549 S hclosed h_step_7790 v
  have hW := aux_sym_4681.aux_sym_7177
  set T : Finset (Fin (d + 2)) := {i | j i ∈ S} with h_step_53689
  have hε : ∀ i, ¬(ε i).IsDiag := fun i => (aux_sym_9549.1 i).2
  obtain ⟨π, σ, hgen, -, -, h_step_18992⟩ := erase d D V j ε ε' aux_sym_9549
  have h_step_23319 : ∀ g ∈ aux_sym_60 T, σ g ∈ aux_sym_60 S := by
    intro g hg
    refine (Subgroup.closure_le ((aux_sym_60 S).comap σ)).2 ?_ hg
    rintro _ ⟨i, hi, rfl⟩
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, h_step_53689] at hi
    simp only [SetLike.mem_coe, Subgroup.mem_comap, (hgen i).2]
    exact Subgroup.subset_closure ⟨j i, hi, rfl⟩
  let Inv : Order.aux_sym_348 (D + 2) → Prop := fun h =>
    (∃ g ∈ aux_sym_60 T, auxDef_106 ε v g = auxDef_106 ε' v h ∧ aux_sym_310 ε' v h = σ (aux_sym_310 ε v g)) ∨
    ∃ p ∈ S, p ∉ Set.range j ∧ ∃ u ∈ ε' p, ∃ g ∈ aux_sym_60 T, auxDef_106 ε v g = u ∧ ∃ g' ∈ aux_sym_60 T,
      auxDef_106 ε u g' = auxDef_106 ε' v h ∧ aux_sym_310 ε' v h = σ (aux_sym_310 ε v g) * gen p * σ (aux_sym_310 ε u g')
  have step : ∀ h, Inv h → ∀ i ∈ S, Inv (h * gen i) := by
    intro h hh i hi
    have hdm := aux_eq_lem_9116 hW ε' v h (gen i)
    have hlm := aux_eq_lem_2196 hW ε' v h (gen i)
    by_cases hr : i ∈ Set.range j
    · obtain ⟨k, rfl⟩ := hr
      have hk : gen k ∈ aux_sym_60 T := Subgroup.subset_closure ⟨k, by simpa [h_step_53689] using hi, rfl⟩
      have aux_sym_1538 : auxDef_106 ε' (auxDef_106 ε' v h) (gen (j k)) = auxDef_106 ε (auxDef_106 ε' v h) (gen k) := by
        rw [← (hgen k).2]; exact ((h_step_18992 _).2 _).1
      have aux_sym_2961 : aux_sym_310 ε' (auxDef_106 ε' v h) (gen (j k)) = σ (aux_sym_310 ε (auxDef_106 ε' v h) (gen k)) := by
        rw [← (hgen k).2]; exact ((h_step_18992 _).2 _).2
      rcases hh with ⟨g, hg, hd, hx⟩ | ⟨p, hp, hpr, u, hu, g, hg, hgu, g', hg', hd, hx⟩
      · refine Or.inl ⟨g * gen k, mul_mem hg hk, ?_, ?_⟩
        · rw [aux_eq_lem_9116 hW, hdm, aux_sym_1538, hd]
        · rw [hlm, aux_sym_2961, aux_eq_lem_2196 hW, map_mul, hx, hd]
      · refine Or.inr ⟨p, hp, hpr, u, hu, g, hg, hgu, g' * gen k, mul_mem hg' hk, ?_, ?_⟩
        · rw [aux_eq_lem_9116 hW, hdm, aux_sym_1538, hd]
        · rw [hlm, aux_sym_2961, aux_eq_lem_2196 hW, map_mul, hx, hd]
          simp only [mul_assoc]
    · have hdiag := aux_sym_9549.2 i hr
      have aux_sym_1538 : auxDef_106 ε' (auxDef_106 ε' v h) (gen i) = auxDef_106 ε' v h := by
        rw [aux_eq_lem_628 hW, aux_eq_lem_5398 hdiag]
      by_cases hm : auxDef_106 ε' v h ∈ ε' i
      · have aux_sym_2961 : aux_sym_310 ε' (auxDef_106 ε' v h) (gen i) = gen i := by simp [aux_eq_lem_1863 hW, hm]
        rcases hh with ⟨g, hg, hd, hx⟩ | ⟨p, hp, hpr, u, hu, g,           hg, hgu, g', hg', hd, hx⟩
        · refine Or.inr ⟨i, hi, hr, auxDef_106 ε' v h, hm, g, hg, hd,        1, one_mem _, ?_, ?_⟩
          · rw [aux_eq_lem_14782 hW, hdm, aux_sym_1538]
          · rw [hlm, aux_sym_2961, hx, aux_eq_lem_5705 hW, map_one, mul_one]
        · have hpi : p = i := h_step_7790 p hp i hi hpr hr u hu (σ g')        (h_step_23319 g' hg')
            (by rw [((h_step_18992 u).2 g').1, hd]; exact hm)
          subst hpi
          have hud : u = auxDef_106 ε' v h := aux_eq_lem_11096 hdiag                  hu hm
          have aux_sym_3753 : aux_sym_310 ε u g' = 1 := aux_sym_7064 d V ε T u hε (hclosed u) g' hg' (by rw [hd, hud])
          refine Or.inl ⟨g, hg, ?_, ?_⟩
          · rw [hgu, hdm, aux_sym_1538, hud]
          · rw [hlm, aux_sym_2961, hx, aux_sym_3753, map_one, mul_one, mul_assoc,   aux_sym_2502, mul_one]
      · have aux_sym_2961 : aux_sym_310 ε' (auxDef_106 ε' v h) (gen i) = 1 := by simp [aux_eq_lem_1863 hW, hm]
        have he : aux_sym_310 ε' v (h * gen i) = aux_sym_310 ε' v h := by rw  [hlm, aux_sym_2961, mul_one]
        have hd' : auxDef_106 ε' v (h * gen i) = auxDef_106 ε' v h := by    rw [hdm, aux_sym_1538]
        rcases hh with ⟨g, hg, hd, hx⟩ | ⟨p, hp, hpr, u, hu,          g, hg, hgu, g', hg', hd, hx⟩
        · exact Or.inl ⟨g, hg, by rw [hd', hd], by rw [he,            hx]⟩
        · exact Or.inr ⟨p, hp, hpr, u, hu, g, hg, hgu, g',            hg', by rw [hd', hd], by rw [he, hx]⟩
  have hinv : ∀ h ∈ aux_sym_60 S, Inv h := by
    intro h hh
    refine Subgroup.closure_induction_right (p := fun h _ => Inv h) ?_ ?_ ?_ hh
    · exact Or.inl ⟨1, one_mem _, by rw [aux_eq_lem_14782 hW, aux_eq_lem_14782 hW],
        by rw [aux_eq_lem_5705 hW, aux_eq_lem_5705 hW, map_one]⟩
    · rintro x - _ ⟨i, hi, rfl⟩ hx
      exact step x hx i hi
    · rintro x - _ ⟨i, hi, rfl⟩ hx
      rw [aux_eq_lem_7166]
      exact step x hx i hi
  have hF : (σ '' ((fun g => aux_sym_310 ε v g) '' (aux_sym_60 T : Set (Order.aux_sym_348 (d + 2)))) ∪
      ⋃ p : Fin (D + 2), ⋃ u : V, Set.image2 (fun a b => σ a * gen p * σ b)
        ((fun g => aux_sym_310 ε v g) '' (aux_sym_60 T : Set (Order.aux_sym_348 (d + 2))))
        ((fun g => aux_sym_310 ε u g) '' (aux_sym_60 T : Set (Order.aux_sym_348 (d + 2))))).Finite :=
    ((of_finset_lem_364 hW ε aux_sym_7064 hε hclosed v).image σ).union
      (Set.finite_iUnion fun _ => Set.finite_iUnion fun u =>
        (of_finset_lem_364 hW ε aux_sym_7064 hε hclosed v).image2 _ (of_finset_lem_364 hW ε aux_sym_7064 hε hclosed u))
  by_contra hnc
  refine Set.infinite_range_of_injective ((aux_sym_4681.chain D V ε' S v).1 hnc).1 (hF.subset ?_)
  rintro _ ⟨n, rfl⟩
  rcases hinv _ (zpow_mem (aux_sym_5626 S) n) with
    ⟨g, hg, -, hx⟩ | ⟨p, -, -, u, -, g, hg, rfl, g', hg', -, hx⟩
  · exact Or.inl ⟨_, ⟨g, hg, rfl⟩, hx.symm⟩
  · exact Or.inr (Set.mem_iUnion.2 ⟨p, Set.mem_iUnion.2 ⟨auxDef_106 ε v g,
      ⟨_, ⟨g, hg, rfl⟩, _, ⟨g', hg', rfl⟩, hx.symm⟩⟩⟩)

end aux_sym_5167.aux_sym_7962.AuxNs3697.AuxNs3501
