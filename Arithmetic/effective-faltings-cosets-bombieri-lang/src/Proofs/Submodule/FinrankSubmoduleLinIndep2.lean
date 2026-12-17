module

public import Proofs.Measure.MeasureMatrixDet7

@[expose] public section

open Filter Module Submodule
noncomputable section
namespace aux_sym_4249.aux_sym_1256.Top
variable {p : ℕ} [Fact p.Prime]

abbrev aux_sym_5458 (p : ℕ) [Fact p.Prime] := Submodule (ZMod p) (auxDef_270 p)
abbrev aux_sym_215 (d : auxDef_270 p) : aux_sym_5458 p := span (ZMod p) {d}
abbrev aux_sym_271 (p : ℕ) [Fact p.Prime] (s : Finset ℕ) : aux_sym_5458 p := Finsupp.supported (ZMod p) (ZMod p) (s : Set ℕ)
abbrev A (p : ℕ) [Fact p.Prime] (n : ℕ) : aux_sym_5458 p := aux_sym_271 p (Finset.range n)

theorem iff_of_finset_lem_58 {s : Finset ℕ} {v : auxDef_270 p} : v ∈ aux_sym_271 p s ↔ ∀ i ∉ s, v i = 0 := by
  simp [Finsupp.mem_supported']
theorem aux_lem_27003 {n : ℕ} {v : auxDef_270 p} : v ∈ A p n ↔ ∀ i ≥ n, v i = 0 := by simp [iff_of_finset_lem_58]
theorem aux_eq_lem_7351 (i : ℕ) (v : auxDef_270 p) : finsuppDef_53 p i v = v i := rfl
instance (s : Finset ℕ) : FiniteDimensional (ZMod p) (aux_sym_271 p s) := by
  rw [aux_sym_271, Finsupp.supported_eq_span_single]
  exact FiniteDimensional.span_of_finite _ (s.finite_toSet.image _)
theorem aux_eq_lem_14583 : aux_sym_271 p ∅ = ⊥ := by simp [aux_sym_271]
theorem eq_of_finset_lem_252 (i : ℕ) (s : Finset ℕ) : aux_sym_271 p (insert i s) = aux_sym_215 (e p i) ⊔ aux_sym_271 p s := by
  rw [aux_sym_271, aux_sym_271, Finsupp.supported_eq_span_single, Finsupp.supported_eq_span_single, Finset.coe_insert,
    Set.image_insert_eq, span_insert]
  rfl
theorem iff_of_finset_lem_22 {i : ℕ} {s : Finset ℕ} : e p i ∈ aux_sym_271 p s ↔ i ∈ s := by
  refine ⟨fun h => by_contra fun hi => ?_, fun h => iff_of_finset_lem_58.2 fun j hj => ?_⟩
  · simpa [e] using iff_of_finset_lem_58.1 h i hi
  · exact Finsupp.single_eq_of_ne (ne_of_mem_of_not_mem h hj).symm
theorem linear_map_eq_of_finset_lem (s : Finset ℕ) (i : ℕ) : aux_sym_271 p s ⊓ LinearMap.ker (finsuppDef_53 p i) = aux_sym_271 p (s.erase i) := by
  ext v
  simp only [mem_inf, iff_of_finset_lem_58, LinearMap.mem_ker, aux_eq_lem_7351, Finset.mem_erase]
  grind

theorem eventually_filter_mem_lem_8 (v : auxDef_270 p) : ∀ᶠ n in atTop, v ∈ A p n := by
  filter_upwards [eventually_gt_atTop (v.support.sup id)] with n hn
  refine aux_lem_27003.2 fun i hi => by_contra fun h => ?_
  exact (Finset.le_sup (f := id) (Finsupp.mem_support_iff.2 h)).not_gt (hn.trans_le hi)
theorem eventually_filter_le_of_zmod_lem (B : aux_sym_5458 p) [FiniteDimensional (ZMod p) B] : ∀ᶠ n in atTop, B ≤ A p n := by
  obtain ⟨s, rfl⟩ := (Submodule.fg_iff_finiteDimensional B).2 inferInstance
  filter_upwards [(eventually_all_finset s).2 fun v _ => eventually_filter_mem_lem_8 v] with n hn using span_le.2 hn

theorem finrank_zmod_eq_lem_7 {B : aux_sym_5458 p} [FiniteDimensional (ZMod p) B] {d : auxDef_270 p} (hd : d ∉ B) :
    (finrank (ZMod p) ↥(aux_sym_215 d ⊔ B) : ℝ) = finrank (ZMod p) B + 1 := by
  have sum := finrank_sup_add_finrank_inf_eq (aux_sym_215 d) B
  rw [(disjoint_span_singleton_of_notMem hd).symm.eq_bot, finrank_bot,
    finrank_span_singleton fun h : d = 0 => hd (h ▸ B.zero_mem)] at sum
  exact_mod_cast sum.trans (add_comm _ _)
theorem linear_map_eq_lem_23 {B : aux_sym_5458 p} {d : auxDef_270 p} {φ : AuxNs781 p} (hd : d ∈ B) (h : φ d ≠ 0) :
    aux_sym_215 d ⊔ B ⊓ LinearMap.ker φ = B := by
  refine le_antisymm (sup_le ((span_singleton_le_iff_mem _ _).2 hd) inf_le_left) fun v aux_sym_6589 => ?_
  refine mem_sup.2 ⟨(φ v / φ d) • d, smul_mem _ _ (mem_span_singleton_self d), v - (φ v / φ d) • d,
    ⟨sub_mem aux_sym_6589 (smul_mem _ _ hd), ?_⟩, add_sub_cancel _ _⟩
  simp [h]
theorem finrank_linear_map_eq_lem_5 {B : aux_sym_5458 p} [FiniteDimensional (ZMod p) B] {d : auxDef_270 p} {φ : AuxNs781 p} (hd : d ∈ B) (h : φ d ≠ 0) :
    (finrank (ZMod p) B : ℝ) = finrank (ZMod p) ↥(B ⊓ LinearMap.ker φ) + 1 := by
  rw [← finrank_zmod_eq_lem_7 (d := d) fun h' => h (mem_inf.1 h').2, linear_map_eq_lem_23 hd h]
theorem aux_lem_30864 {C : aux_sym_5458 p} {u v : auxDef_270 p} (hu : u ∉ C) (aux_sym_6589 : v ∉ aux_sym_215 u ⊔ C) : u ∉ aux_sym_215 v ⊔ C := by
  intro h
  obtain ⟨_, hw, c, hc, e⟩ := mem_sup.1 h
  obtain ⟨r, rfl⟩ := mem_span_singleton.1 hw
  obtain rfl | hr := eq_or_ne r 0
  · exact hu (by simpa [← e] using hc)
  · refine aux_sym_6589 (((aux_sym_215 u ⊔ C).smul_mem_iff hr).1 ?_)
    rw [eq_sub_of_add_eq e]
    exact sub_mem (mem_sup_left (mem_span_singleton_self u)) (mem_sup_right hc)
theorem aux_lem_4651 {P : aux_sym_5458 p → Prop} {C B : aux_sym_5458 p} [FiniteDimensional (ZMod p) B] (le : C ≤ B) (base : P C)
    (step : ∀ D d, D ≤ B → d ∈ B → d ∉ D → P D → P (aux_sym_215 d ⊔ D)) : P B := by
  classical
  obtain ⟨s, hs⟩ := (Submodule.fg_iff_finiteDimensional B).2 inferInstance
  have all : ∀ t : Finset (auxDef_270 p), (t : Set (auxDef_270 p)) ⊆ B → P (span (ZMod p) t ⊔ C) := fun t => by
    induction t using Finset.induction_on with
    | empty => simpa using base
    | insert d t _ ih =>
      intro sub
      rw [Finset.coe_insert, Set.insert_subset_iff] at sub
      rw [Finset.coe_insert, span_insert, sup_assoc]
      by_cases hd : d ∈ span (ZMod p) (t : Set (auxDef_270 p)) ⊔ C
      · rw [sup_eq_right.2 ((span_singleton_le_iff_mem _ _).2 hd)]
        exact ih sub.2
      · exact step _ d (sup_le (span_le.2 sub.2) le) sub.1 hd (ih sub.2)
  simpa only [hs, sup_eq_left.2 le] using all s (hs ▸ subset_span)

theorem aux_sym_3218 {B : aux_sym_5458 p} [FiniteDimensional (ZMod p) B] {d : auxDef_270 p} (hd : d ∉ B) :
    ∃ φ : AuxNs781 p, AuxNs5229 p φ ∧ φ d = 1 ∧ ∀ v ∈ B, φ v = 0 := by
  obtain ⟨ψ, h₁, h₂⟩ := exists_dual_map_eq_bot_of_notMem hd inferInstance
  obtain ⟨n, hB, hn⟩ := ((eventually_filter_le_of_zmod_lem B).and (eventually_filter_mem_lem_8 d)).exists
  let φ : AuxNs781 p := (ψ d)⁻¹ • ψ ∘ₗ (A p n).subtype ∘ₗ Finsupp.restrictDom _ _ (Finset.range n : Set ℕ)
  have on : ∀ v ∈ A p n, φ v = (ψ d)⁻¹ * ψ v := fun v aux_sym_6589 => by
    have : Finsupp.restrictDom (ZMod p) (ZMod p) (Finset.range n : Set ℕ) v = ⟨v, aux_sym_6589⟩ :=
      LinearMap.congr_fun (Finsupp.restrictDom_comp_subtype (R := ZMod p) (Finset.range n : Set ℕ)) ⟨v, aux_sym_6589⟩
    simp [φ, this]
  have one : φ d = 1 := by rw [on d hn, inv_mul_cancel₀ h₁]
  refine ⟨φ, ⟨fun h => by simp [h] at one, ?_⟩, one, fun v aux_sym_6589 => ?_⟩
  · filter_upwards [eventually_ge_atTop n] with m hm
    simp [φ, e, Finsupp.restrictDom_apply, Finsupp.filter_single_of_neg, hm]
  · rw [on v (hB aux_sym_6589), show ψ v = 0 from (mem_bot _).1 (h₂ ▸ mem_map_of_mem aux_sym_6589), mul_zero]
theorem aux_lem_3416 {B : aux_sym_5458 p} [FiniteDimensional (ZMod p) B] {d : auxDef_270 p} (hd : d ∉ B) : ∃ g : AuxNs6406 p,
    g.1 (e p 0) = d ∧ ∀ᶠ n in atTop, ∀ v ∈ B.map (g⁻¹).1.toLinearMap, (primeDef_163 p 0 n).1 v = v := by
  obtain ⟨φ, hφ, h₁, h₂⟩ := aux_sym_3218 hd
  obtain ⟨g, hg⟩ := AuxNs6406.aux_lem_30523 ![d] ![φ] (by simpa using hφ) (by simpa using h₁)
  refine ⟨g, (hg 0).1, ?_⟩
  filter_upwards [eventually_filter_le_of_zmod_lem (B.map (g⁻¹).1.toLinearMap)] with n hn v aux_sym_6589
  have aux_sym_3399 : v n = 0 := aux_lem_27003.1 (hn aux_sym_6589) n le_rfl
  have aux_sym_3679 : v 0 = 0 := by
    obtain ⟨w, hw, rfl⟩ := aux_sym_6589
    exact (LinearMap.congr_fun (hg 0).2 w).trans (h₂ w hw)
  ext i
  change v ((Equiv.swap 0 n).symm i) = v i
  rw [Equiv.symm_swap, Equiv.swap_apply_def]
  split_ifs <;> simp_all
theorem aux_lem_5438 {u v : auxDef_270 p} (aux_sym_6589 : v ≠ 0) (hu : u ∉ aux_sym_215 v) :
    ∃ g : AuxNs6406 p, g.1 (e p 0) = u ∧ g.1 (e p 1) = v := by
  have ind : LinearIndependent (ZMod p) ![u, v] :=
    LinearIndependent.pair_symm_iff.1 ((LinearIndependent.pair_iff' aux_sym_6589).2 fun r h => hu (mem_span_singleton.2 ⟨r, h⟩))
  obtain ⟨φ, hφ, h⟩ := aux_lem_29244 _ ind
  obtain ⟨g, hg⟩ := AuxNs6406.aux_lem_30523 _ φ hφ h
  exact ⟨g, (hg 0).1, (hg 1).1⟩

def aux_sym_472 (B : aux_sym_5458 p) : Subgroup (AuxNs6406 p) where
  carrier := {g | ∀ v, g.1 v ∈ B ↔ v ∈ B}
  mul_mem' hg hh v := (hg _).trans (hh v)
  one_mem' _ := Iff.rfl
  inv_mem' {g} hg v := by simpa using (hg ((g⁻¹).1 v)).symm
theorem eventually_filter_mem_lem_10 (g : AuxNs6406 p) : ∀ᶠ n in atTop, g ∈ aux_sym_472 (A p n) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (AuxNs6406.eventually_filter_eq_lem_18 g)
  filter_upwards [eventually_ge_atTop N] with n hn v
  refine aux_lem_27003.trans (.trans (forall₂_congr fun i hi => ?_) aux_lem_27003.symm)
  have := LinearMap.congr_fun (hN i (hn.trans hi)) (g.1 v)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, aux_eq_lem_7351] at this
  rw [this]
theorem aux_lem_903 {B : aux_sym_5458 p} {g : AuxNs6406 p} (hg : g ∈ aux_sym_472 B) (φ : AuxNs781 p) :
    (B ⊓ LinearMap.ker φ).map g.1.toLinearMap = B ⊓ LinearMap.ker (aux_decl_593 g φ) := by
  ext v
  obtain ⟨v, rfl⟩ := g.1.surjective v
  simp [hg v]
theorem aux_eq_lem_10433 {B : aux_sym_5458 p} {g : AuxNs6406 p} (hg : g ∈ aux_sym_472 B) : B.map g.1.toLinearMap = B := by
  simpa using aux_lem_903 hg 0

end aux_sym_4249.aux_sym_1256.Top
