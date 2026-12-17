module

public import Proofs.Measure.MeasureMatrixDet27

@[expose] public section

open Filter Module Submodule
noncomputable section
namespace aux_sym_4249.aux_sym_1256.Top
variable {p : ℕ} [Fact p.Prime]

abbrev aux_sym_5458 (p : ℕ) [Fact p.Prime] := Submodule (ZMod p) (auxDef_270 p)
abbrev aux_sym_215 (d : auxDef_270 p) : aux_sym_5458 p := span (ZMod p) {d}
abbrev aux_sym_271 (p : ℕ) [Fact p.Prime] (s : Finset ℕ) : aux_sym_5458 p :=
  Finsupp.supported (ZMod p) (ZMod p) (s : Set ℕ)
abbrev A (p : ℕ) [Fact p.Prime] (n : ℕ) : aux_sym_5458 p := aux_sym_271 p (Finset.range n)

theorem iff_of_finset_lem_58 {s : Finset ℕ} {v : auxDef_270 p} : v ∈ aux_sym_271 p s ↔ ∀ i ∉ s, v i = 0 :=
  Finsupp.mem_supported' _ _
theorem aux_lem_27003 {n : ℕ} {v : auxDef_270 p} : v ∈ A p n ↔ ∀ i ≥ n, v i = 0 := by simp [iff_of_finset_lem_58]
theorem aux_eq_lem_7351 (i : ℕ) (v : auxDef_270 p) : finsuppDef_53 p i v = v i := rfl
instance (s : Finset ℕ) : FiniteDimensional (ZMod p) (aux_sym_271 p s) := by
  rw [aux_sym_271, Finsupp.supported_eq_span_single]
  exact FiniteDimensional.span_of_finite _ (s.finite_toSet.image _)
theorem aux_eq_lem_14583 : aux_sym_271 p ∅ = ⊥ := by rw [aux_sym_271, Finset.coe_empty, Finsupp.supported_empty]
theorem eq_of_finset_lem_252 (i : ℕ) (s : Finset ℕ) :
    aux_sym_271 p (insert i s) = aux_sym_215 (e p i) ⊔ aux_sym_271 p s := by
  rw [aux_sym_271, aux_sym_271, Finset.coe_insert, Set.insert_eq, Finsupp.supported_union]
  congr 1
  rw [Finsupp.supported_eq_span_single, Set.image_singleton]
  rfl
theorem iff_of_finset_lem_22 {i : ℕ} {s : Finset ℕ} : e p i ∈ aux_sym_271 p s ↔ i ∈ s := by
  simp [iff_of_finset_lem_58, e, Finsupp.single_apply]; grind
theorem linear_map_eq_of_finset_lem (s : Finset ℕ) (i : ℕ) :
    aux_sym_271 p s ⊓ LinearMap.ker (finsuppDef_53 p i) = aux_sym_271 p (s.erase i) := by
  ext v; simp [iff_of_finset_lem_58, aux_eq_lem_7351]; grind
theorem eventually_filter_mem_lem_8 (v : auxDef_270 p) : ∀ᶠ n in atTop, v ∈ A p n :=
  ((eventually_all_finset v.support).2 fun i _ => eventually_gt_atTop i).mono fun _ hn =>
    aux_lem_27003.2 fun i hi => by_contra fun h => (hn i (Finsupp.mem_support_iff.2 h)).not_ge hi
theorem eventually_filter_le_of_zmod_lem (B : aux_sym_5458 p) [FiniteDimensional (ZMod p) B] : ∀ᶠ n in atTop, B ≤ A p n := by
  obtain ⟨S, hS⟩ := Module.Finite.iff_fg.1 ‹FiniteDimensional (ZMod p) B›
  filter_upwards [(eventually_all_finset S).2 fun v _ => eventually_filter_mem_lem_8 v] with n hn
  exact hS ▸ span_le.2 fun v aux_sym_6589 => hn v aux_sym_6589

theorem finrank_zmod_eq_lem_7 {B : aux_sym_5458 p} [FiniteDimensional (ZMod p) B] {d : auxDef_270 p} (hd : d ∉ B) :
    (finrank (ZMod p) ↥(aux_sym_215 d ⊔ B) : ℝ) = finrank (ZMod p) B + 1 := by
  have h0 : d ≠ 0 := fun h => hd (h ▸ B.zero_mem)
  have := Submodule.finrank_sup_add_finrank_inf_eq (aux_sym_215 d) B
  rw [disjoint_iff.1 ((disjoint_span_singleton' h0).2 hd).symm, finrank_bot,
    finrank_span_singleton h0] at this
  norm_cast; omega
theorem linear_map_eq_lem_23 {B : aux_sym_5458 p} {d : auxDef_270 p} {φ : AuxNs781 p} (hd : d ∈ B) (h : φ d ≠ 0) :
    aux_sym_215 d ⊔ B ⊓ LinearMap.ker φ = B := by
  refine le_antisymm (sup_le ((span_singleton_le_iff_mem _ _).2 hd) inf_le_left) fun v aux_sym_6589 => ?_
  have hw : v - (φ v / φ d) • d ∈ B ⊓ LinearMap.ker φ :=
    mem_inf.2 ⟨B.sub_mem aux_sym_6589 (B.smul_mem _ hd), by simp [div_mul_cancel₀ _ h]⟩
  simpa using add_mem (mem_sup_left (smul_mem _ (φ v / φ d) (mem_span_singleton_self d)))
    (mem_sup_right hw)
theorem finrank_linear_map_eq_lem_5 {B : aux_sym_5458 p} [FiniteDimensional (ZMod p) B] {d : auxDef_270 p} {φ : AuxNs781 p}
    (hd : d ∈ B) (h : φ d ≠ 0) :
    (finrank (ZMod p) B : ℝ) = finrank (ZMod p) ↥(B ⊓ LinearMap.ker φ) + 1 := by
  have := finrank_zmod_eq_lem_7 (B := B ⊓ LinearMap.ker φ) (d := d) fun h' => h (mem_inf.1 h').2
  rwa [linear_map_eq_lem_23 hd h] at this
theorem aux_lem_30864 {C : aux_sym_5458 p} {u v : auxDef_270 p} (hu : u ∉ C) (aux_sym_6589 : v ∉ aux_sym_215 u ⊔ C) :
    u ∉ aux_sym_215 v ⊔ C := fun h => aux_sym_6589 <| by
  have key (w : auxDef_270 p) : aux_sym_215 w ⊔ C = span (ZMod p) (insert w (C : Set (auxDef_270 p))) := by
    rw [span_insert, span_eq]
  rw [key] at h ⊢
  exact mem_span_insert_exchange h (by rwa [span_eq])
theorem aux_lem_4651 {P : aux_sym_5458 p → Prop} {C B : aux_sym_5458 p} [FiniteDimensional (ZMod p) B] (le : C ≤ B)
    (base : P C) (step : ∀ D d, D ≤ B → d ∈ B → d ∉ D → P D → P (aux_sym_215 d ⊔ D)) : P B := by
  suffices H : ∀ n D, D ≤ B → P D → finrank (ZMod p) B - finrank (ZMod p) D = n → P B from
    H _ C le base rfl
  intro n
  induction n with
  | zero => exact fun D hD hP hn => eq_of_le_of_finrank_le hD (by omega) ▸ hP
  | succ n ih =>
    intro D hD hP hn
    have := finiteDimensional_of_le hD
    obtain ⟨d, h_step_33835, h_step_45764⟩ := SetLike.exists_of_lt (lt_of_le_of_ne hD fun h => by subst h; omega)
    have hle := sup_le ((span_singleton_le_iff_mem _ _).2 h_step_33835) hD
    have h2 := finrank_zmod_eq_lem_7 h_step_45764
    norm_cast at h2
    have h3 : finrank (ZMod p) ↥(aux_sym_215 d ⊔ D) ≤ finrank (ZMod p) B := finrank_mono hle
    exact ih _ hle (step D d hD h_step_33835 h_step_45764 hP) (by rw [h2] at h3 ⊢; omega)

theorem aux_sym_3218 {B : aux_sym_5458 p} [FiniteDimensional (ZMod p) B] {d : auxDef_270 p} (hd : d ∉ B) :
    ∃ φ : AuxNs781 p, AuxNs5229 p φ ∧ φ d = 1 ∧ ∀ v ∈ B, φ v = 0 := by
  let b := Module.finBasis (ZMod p) B
  have h_step_26873 : span (ZMod p) (Set.range fun i => (b i : auxDef_270 p)) = B := by
    have := congrArg (Submodule.map B.subtype) b.span_eq
    rwa [map_span, ← Set.range_comp, Submodule.map_top, range_subtype] at this
  have hw : LinearIndependent (ZMod p) (Fin.cons d fun i => (b i : auxDef_270 p) :
      Fin (finrank (ZMod p) B + 1) → auxDef_270 p) :=
    linearIndependent_finCons.2 ⟨b.linearIndependent.map' B.subtype B.ker_subtype, by rwa [h_step_26873]⟩
  obtain ⟨φ, hφ, h⟩ := aux_lem_29244 _ hw
  have hB : span (ZMod p) (Set.range fun i => (b i : auxDef_270 p)) ≤ LinearMap.ker (φ 0) :=
    span_le.2 <| by rintro _ ⟨i, rfl⟩; simpa [(Fin.succ_ne_zero i).symm] using h 0 i.succ
  exact ⟨φ 0, hφ 0, by simpa using h 0 0, fun v aux_sym_6589 => hB (by rwa [h_step_26873])⟩
theorem aux_lem_3416 {B : aux_sym_5458 p} [FiniteDimensional (ZMod p) B] {d : auxDef_270 p} (hd : d ∉ B) :
    ∃ g : AuxNs6406 p, g.1 (e p 0) = d ∧
      ∀ᶠ n in atTop, ∀ v ∈ B.map (g⁻¹).1.toLinearMap, (primeDef_163 p 0 n).1 v = v := by
  obtain ⟨φ, hφ, h_step_20666, h_step_30491⟩ := aux_sym_3218 hd
  obtain ⟨g, hg⟩ := AuxNs6406.aux_lem_30523 ![d] ![φ] (by simpa using hφ) (by simpa using h_step_20666)
  simp at hg
  refine ⟨g, hg.1, ?_⟩
  filter_upwards [eventually_filter_le_of_zmod_lem (B.map (g⁻¹).1.toLinearMap)] with n hn v aux_sym_6589
  have aux_sym_10642 : v 0 = 0 := by
    obtain ⟨w, hw, rfl⟩ := mem_map.1 aux_sym_6589
    exact (hg.2 ▸ h_step_30491 w hw : aux_decl_593 g (finsuppDef_53 p 0) w = 0)
  have h_step_48820 : v n = 0 := aux_lem_27003.1 (hn aux_sym_6589) n le_rfl
  ext j; simp [primeDef_163, aux_sym_4116, Equiv.swap_apply_def]; grind
theorem aux_lem_5438 {u v : auxDef_270 p} (aux_sym_6589 : v ≠ 0) (hu : u ∉ aux_sym_215 v) :
    ∃ g : AuxNs6406 p, g.1 (e p 0) = u ∧ g.1 (e p 1) = v := by
  obtain ⟨φ, hφ, h_step_35907⟩ := aux_lem_29244 ![u, v] <| linearIndependent_fin2.2 ⟨by simpa using aux_sym_6589,
    fun a h => hu (by simp at h; exact h ▸ smul_mem _ a (mem_span_singleton_self v))⟩
  obtain ⟨g, hg⟩ := AuxNs6406.aux_lem_30523 _ φ hφ h_step_35907
  simp [Fin.forall_fin_two] at hg
  exact ⟨g, hg.1.1, hg.2.1⟩

def aux_sym_472 (B : aux_sym_5458 p) : Subgroup (AuxNs6406 p) where
  carrier := {g | ∀ v, g.1 v ∈ B ↔ v ∈ B}
  mul_mem' hg hh v := (hg _).trans (hh v)
  one_mem' _ := Iff.rfl
  inv_mem' {g} hg v := by simpa using (hg ((g⁻¹).1 v)).symm
private theorem eventually_filter_le_lem_54 (g : AuxNs6406 p) :
    ∀ᶠ n in atTop, A p n ≤ (A p n).comap g.1.toLinearMap := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (show ∀ᶠ n in atTop, g.1 (e p n) = e p n from g.2)
  filter_upwards [eventually_filter_le_of_zmod_lem ((A p N).map g.1.toLinearMap)] with n hn
  conv_lhs => rw [A, aux_sym_271, Finsupp.supported_eq_span_single]
  refine span_le.2 ?_
  rintro _ ⟨i, hi, rfl⟩
  show g.1 (e p i) ∈ A p n
  rcases lt_or_ge i N with aux_sym_11024 | aux_sym_11024
  · exact hn (mem_map_of_mem (iff_of_finset_lem_22.2 (Finset.mem_range.2 aux_sym_11024)))
  · rw [hN i aux_sym_11024]; exact iff_of_finset_lem_22.2 hi
theorem eventually_filter_mem_lem_10 (g : AuxNs6406 p) : ∀ᶠ n in atTop, g ∈ aux_sym_472 (A p n) := by
  filter_upwards [eventually_filter_le_lem_54 g, eventually_filter_le_lem_54 g⁻¹] with n h₁ h₂
  exact fun v => ⟨fun aux_sym_6589 => g.1.symm_apply_apply v ▸ h₂ aux_sym_6589, fun aux_sym_6589 => h₁ aux_sym_6589⟩
theorem aux_eq_lem_10433 {B : aux_sym_5458 p} {g : AuxNs6406 p} (hg : g ∈ aux_sym_472 B) : B.map g.1.toLinearMap = B :=
  le_antisymm (map_le_iff_le_comap.2 fun v => (hg v).2) fun v aux_sym_6589 =>
    mem_map.2 ⟨g.1.symm v, (hg _).1 (by simpa using aux_sym_6589), by simp⟩
theorem aux_lem_903 {B : aux_sym_5458 p} {g : AuxNs6406 p} (hg : g ∈ aux_sym_472 B) (φ : AuxNs781 p) :
    (B ⊓ LinearMap.ker φ).map g.1.toLinearMap = B ⊓ LinearMap.ker (aux_decl_593 g φ) := by
  rw [map_inf _ g.1.injective, aux_eq_lem_10433 hg, map_equiv_eq_comap_symm, aux_decl_593, LinearMap.ker_comp]

end aux_sym_4249.aux_sym_1256.Top
