import Proofs.IntermediateField.IntermediateFieldValuationPoly30

noncomputable section

open Filter
open scoped Classical Pointwise

namespace aux_sym_5167.AuxNs6225.aux_sym_170.SubfieldEventuallyNs2

variable (hS : eventuallyFinsetDef) {K : Type} [Field K] (A : Subfield K)
include hS

theorem le_of_finset_lem_94 (τ : AuxNs147 K) (S : Finset K) : 0 ≤ τ.aux_decl_213 S := ((hS K S S).1 τ).1

theorem eq_of_finset_lem_7 (τ : AuxNs147 K) (S T : Finset K) : τ.aux_decl_213 (S ∪ T) = max (τ.aux_decl_213 S) (τ.aux_decl_213 T) :=
  ((hS K S T).1 τ).2.1

theorem aux_eq_lem_166 (τ : AuxNs147 K) (a : K) : τ.aux_decl_213 {a} = τ.v (τ.φ a) :=
  ((hS K {a} {a}).1 τ).2.2.2.1 a

theorem eventually_eq_of_finset_lem_3 (S T : Finset K) : ∀ᶠ τ in gen K, τ.aux_decl_213 (S * T) = τ.aux_decl_213 S * τ.aux_decl_213 T :=
  (hS K S T).2.mono fun _ h => h.1

theorem eventually_lt_of_finset_lem {T : Finset K} (hT : ∃ t ∈ T, t ≠ 0) : ∀ᶠ τ in gen K, 0 < τ.aux_decl_213 T :=
  (hS K T T).2.mono fun _ h => h.2.2 hT

theorem eventually_eq_zero_of_finset_lem {T : Finset K} (hT : ¬∃ t ∈ T, t ≠ 0) : ∀ᶠ τ in gen K, τ.aux_decl_213 T = 0 :=
  (hS K T T).2.mono fun τ h => le_antisymm (not_lt.1 fun h' => hT (h.2.1 h')) (le_of_finset_lem_94 hS τ T)

omit hS in
theorem finset_subset_lem {S T : Finset K} (hS' : (S : Set K) ⊆ A) (hT : (T : Set K) ⊆ A) :
    ((S * T : Finset K) : Set K) ⊆ A := by
  intro x hx
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_mul.1 (Finset.mem_coe.1 hx)
  exact A.mul_mem (hS' ha) (hT hb)

omit hS in
theorem finset_subset_lem_2 {S T : Finset K} (hS' : (S : Set K) ⊆ A) (hT : (T : Set K) ⊆ A) :
    ((S ∪ T : Finset K) : Set K) ⊆ A := by
  rw [Finset.coe_union]
  exact Set.union_subset hS' hT

omit hS in
theorem ne_zero_of_finset_lem_33 {T T' : Finset K} (hT : ∃ t ∈ T, t ≠ 0) (hT' : ∃ t ∈ T', t ≠ 0) :
    ∃ t ∈ T * T', t ≠ 0 := by
  obtain ⟨t, ht, h0⟩ := hT
  obtain ⟨t', ht', h_step_51736⟩ := hT'
  exact ⟨t * t', Finset.mul_mem_mul ht ht', mul_ne_zero h0 h_step_51736⟩

omit hS in
theorem aux_lem_16172 {f g : AuxNs147 K → ℝ} (hf : aux_sym_87 A f) (h : ∀ᶠ τ in gen K, f τ = g τ) : aux_sym_87 A g := by
  obtain ⟨S, T, hS', hT, ht, hf⟩ := hf
  exact ⟨S, T, hS', hT, ht, (hf.and h).mono fun τ h => h.2 ▸ h.1⟩

theorem eventually_le_lem_31 {f : AuxNs147 K → ℝ} (hf : aux_sym_87 A f) : ∀ᶠ τ in gen K, 0 ≤ f τ := by
  obtain ⟨S, T, -, -, -, hf⟩ := hf
  exact hf.mono fun τ h => h ▸ div_nonneg (le_of_finset_lem_94 hS τ S) (le_of_finset_lem_94 hS τ T)

theorem aux_sym_3901 : ∀ᶠ τ in gen K, τ.aux_decl_213 {1} = 1 :=
  aux_lem_5260.one.mono fun τ h => by rw [aux_eq_lem_166 hS, h, map_one]

theorem aux_lem_19835 (f : ∀ τ : AuxNs147 K, τ.k) (hf : aux_sym_9507 A f) : aux_sym_87 A fun τ => τ.v (f τ) := by
  obtain ⟨a, ha, hf⟩ := hf
  refine ⟨{a}, {1}, by simp [ha], by simp, ⟨1, Finset.mem_singleton_self _, one_ne_zero⟩, ?_⟩
  filter_upwards [hf, aux_sym_3901 hS] with τ h1 h2
  rw [h2, div_one, aux_eq_lem_166 hS, h1]

theorem aux_lem_11527 : aux_sym_87 A fun _ => (0 : ℝ) := by
  refine ⟨{0}, {1}, by simp, by simp,
    ⟨1, Finset.mem_singleton_self _, one_ne_zero⟩, ?_⟩
  filter_upwards [eventually_eq_zero_of_finset_lem hS (T := {0}) (by simp)] with τ h
  rw [h, zero_div]

theorem aux_lem_28698 : aux_sym_87 A fun _ => (1 : ℝ) := by
  refine ⟨{1}, {1}, by simp, by simp,
    ⟨1, Finset.mem_singleton_self _, one_ne_zero⟩, ?_⟩
  filter_upwards [aux_sym_3901 hS] with τ h
  rw [h, div_one]

theorem aux_lem_15800 {f g : AuxNs147 K → ℝ} (hf : aux_sym_87 A f) (hg : aux_sym_87 A g) : aux_sym_87 A fun τ => f τ * g τ := by
  obtain ⟨S, T, hSA, h_step_8167, ht, hf⟩ := hf
  obtain ⟨S', T', h_step_16524, h_step_35624, ht', hg⟩ := hg
  refine ⟨S * S', T * T', finset_subset_lem A hSA h_step_16524, finset_subset_lem A h_step_8167 h_step_35624, ne_zero_of_finset_lem_33 ht ht', ?_⟩
  filter_upwards [hf, hg, eventually_eq_of_finset_lem_3 hS S S', eventually_eq_of_finset_lem_3 hS T T'] with τ h1 h2 h3 h4
  rw [h1, h2, h3, h4, div_mul_div_comm]

theorem aux_lem_26928 {f : AuxNs147 K → ℝ} (hf : aux_sym_87 A f) : aux_sym_87 A fun τ => (f τ)⁻¹ := by
  obtain ⟨S, T, hSA, h_step_8167, ht, hf'⟩ := hf
  by_cases hs : ∃ s ∈ S, s ≠ 0
  · exact ⟨T, S, h_step_8167, hSA, hs, hf'.mono fun τ h => by show (f τ)⁻¹ = _; rw [h, inv_div]⟩
  · refine aux_lem_16172 A (aux_lem_11527 hS A) ?_
    filter_upwards [hf', eventually_eq_zero_of_finset_lem hS hs] with τ h1 h2
    rw [h1, h2, zero_div, inv_zero]

theorem aux_lem_9720 {f g : AuxNs147 K → ℝ} (hf : aux_sym_87 A f) (hg : aux_sym_87 A g) :
    aux_sym_87 A fun τ => max (f τ) (g τ) := by
  obtain ⟨S, T, hSA, h_step_8167, ht, hf⟩ := hf
  obtain ⟨S', T', h_step_16524, h_step_35624, ht', hg⟩ := hg
  refine ⟨S * T' ∪ S' * T, T * T', finset_subset_lem_2 A (finset_subset_lem A hSA h_step_35624) (finset_subset_lem A h_step_16524 h_step_8167),
    finset_subset_lem A h_step_8167 h_step_35624, ne_zero_of_finset_lem_33 ht ht', ?_⟩
  filter_upwards [hf, hg, eventually_eq_of_finset_lem_3 hS S T', eventually_eq_of_finset_lem_3 hS S' T, eventually_eq_of_finset_lem_3 hS T T',
    eventually_lt_of_finset_lem hS ht, eventually_lt_of_finset_lem hS ht'] with τ h1 h2 h3 h4 h5 hb hd
  rw [h1, h2, eq_of_finset_lem_7 hS, h3, h4, h5, ← max_div_div_right (mul_pos hb hd).le,
    mul_div_mul_right _ _ hd.ne', mul_comm (τ.aux_decl_213 T) (τ.aux_decl_213 T'), mul_div_mul_right _ _ hb.ne']

omit hS in
theorem aux_eq_lem_14827 {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : min a b = (max a⁻¹ b⁻¹)⁻¹ := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, max_eq_left (inv_anti₀ ha h), inv_inv]
  · rw [min_eq_right h, max_eq_right (inv_anti₀ hb h), inv_inv]

theorem aux_lem_4791 {f g : AuxNs147 K → ℝ} (hf : aux_sym_87 A f) (hg : aux_sym_87 A g) :
    aux_sym_87 A fun τ => min (f τ) (g τ) := by
  obtain ⟨S, T, hSA, h_step_8167, ht, hf'⟩ := id hf
  obtain ⟨S', T', h_step_16524, h_step_35624, ht', hg'⟩ := id hg
  by_cases hs : ∃ s ∈ S, s ≠ 0
  · by_cases hs' : ∃ s ∈ S', s ≠ 0
    · refine aux_lem_16172 A (aux_lem_26928 hS A (aux_lem_9720 hS A (aux_lem_26928 hS A hf) (aux_lem_26928 hS A hg))) ?_
      filter_upwards [hf', hg', eventually_lt_of_finset_lem hS hs, eventually_lt_of_finset_lem hS hs', eventually_lt_of_finset_lem hS ht,
        eventually_lt_of_finset_lem hS ht'] with τ h1 h2 p1 p2 aux_sym_838 aux_sym_2364
      rw [aux_eq_lem_14827 (h1 ▸ div_pos p1 aux_sym_838) (h2 ▸ div_pos p2 aux_sym_2364)]
    · refine aux_lem_16172 A (aux_lem_11527 hS A) ?_
      filter_upwards [hg', eventually_eq_zero_of_finset_lem hS hs', eventually_le_lem_31 hS A hf] with τ h1 h2 h3
      rw [h1, h2, zero_div, min_eq_right h3]
  · refine aux_lem_16172 A (aux_lem_11527 hS A) ?_
    filter_upwards [hf', eventually_eq_zero_of_finset_lem hS hs, eventually_le_lem_31 hS A hg] with τ h1 h2 h3
    rw [h1, h2, zero_div, min_eq_left h3]

theorem aux_lem_22803 {f : AuxNs147 K → ℝ} (hf : aux_sym_87 A f) (n : ℕ) : aux_sym_87 A fun τ => f τ ^ n := by
  induction n with
  | zero => exact aux_lem_16172 A (aux_lem_28698 hS A) (Eventually.of_forall fun τ => (pow_zero _).symm)
  | succ n ih => exact aux_lem_16172 A (aux_lem_15800 hS A ih hf) (Eventually.of_forall fun τ => (pow_succ _ _).symm)

theorem prod_lem_5 (ι : Type) (s : Finset ι) (f : ι → AuxNs147 K → ℝ) (hf : ∀ i ∈ s, aux_sym_87 A (f i)) :
    aux_sym_87 A fun τ => ∏ i ∈ s, f i τ := by
  induction s using Finset.induction_on with
  | empty => exact aux_lem_16172 A (aux_lem_28698 hS A) (Eventually.of_forall fun τ => Finset.prod_empty.symm)
  | insert a s ha ih =>
    refine aux_lem_16172 A (aux_lem_15800 hS A (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))) ?_
    exact Eventually.of_forall fun τ => by rw [Finset.prod_insert ha]

theorem i_sup_lem (ι : Type) [Finite ι] (f : ι → AuxNs147 K → ℝ) (hf : ∀ i, aux_sym_87 A (f i)) :
    aux_sym_87 A fun τ => ⨆ i, f i τ := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact aux_lem_16172 A (aux_lem_11527 hS A) (Eventually.of_forall fun τ => (Real.iSup_of_isEmpty _).symm)
  · have : Fintype ι := Fintype.ofFinite ι
    have key : ∀ (s : Finset ι) (hs : s.Nonempty), aux_sym_87 A fun τ => s.sup' hs fun i => f i τ := by
      intro s hs
      induction hs using Finset.Nonempty.cons_induction with
      | singleton a => exact aux_lem_16172 A (hf a) (Eventually.of_forall fun τ => (Finset.sup'_singleton _).symm)
      | cons a s ha hs ih =>
        refine aux_lem_16172 A (aux_lem_9720 hS A (hf a) ih) (Eventually.of_forall fun τ => ?_)
        rw [Finset.sup'_cons hs]
    exact aux_lem_16172 A (key Finset.univ Finset.univ_nonempty)
      (Eventually.of_forall fun τ => Finset.sup'_univ_eq_ciSup _)

theorem i_inf_lem_2 (ι : Type) [Finite ι] (f : ι → AuxNs147 K → ℝ) (hf : ∀ i, aux_sym_87 A (f i)) :
    aux_sym_87 A fun τ => ⨅ i, f i τ := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact aux_lem_16172 A (aux_lem_11527 hS A) (Eventually.of_forall fun τ => (Real.iInf_of_isEmpty _).symm)
  · have : Fintype ι := Fintype.ofFinite ι
    have key : ∀ (s : Finset ι) (hs : s.Nonempty), aux_sym_87 A fun τ => s.inf' hs fun i => f i τ := by
      intro s hs
      induction hs using Finset.Nonempty.cons_induction with
      | singleton a => exact aux_lem_16172 A (hf a) (Eventually.of_forall fun τ => (Finset.inf'_singleton _).symm)
      | cons a s ha hs ih =>
        refine aux_lem_16172 A (aux_lem_4791 hS A (hf a) ih) (Eventually.of_forall fun τ => ?_)
        rw [Finset.inf'_cons hs]
    exact aux_lem_16172 A (key Finset.univ Finset.univ_nonempty)
      (Eventually.of_forall fun τ => Finset.inf'_univ_eq_ciInf _)

end aux_sym_5167.AuxNs6225.aux_sym_170.SubfieldEventuallyNs2

namespace aux_sym_5167.AuxNs6225.aux_sym_170

open SubfieldEventuallyNs2 in
theorem aux_sym_8580 : auxDef_5689 := fun hS _ _ A =>
  { congr := fun _ _ hf h => aux_lem_16172 A hf h
    atom := aux_lem_19835 hS A
    zero := aux_lem_11527 hS A
    one := aux_lem_28698 hS A
    mul := fun _ _ => aux_lem_15800 hS A
    inv := fun _ => aux_lem_26928 hS A
    pow := fun _ n hf => aux_lem_22803 hS A hf n
    max := fun _ _ => aux_lem_9720 hS A
    min := fun _ _ => aux_lem_4791 hS A
    prod := prod_lem_5 hS A
    sup := i_sup_lem hS A
    inf := i_inf_lem_2 hS A }

end aux_sym_5167.AuxNs6225.aux_sym_170
