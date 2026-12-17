module
public import Proofs.IntermediateField.IntermediateFieldFinrankSubmoduleEq9

@[expose] public section

noncomputable section

open aux_sym_6463.V IntermediateField
open scoped WithZero

namespace AuxNs4718

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [aux_sym_6047 k F]

private theorem aux_eq_lem_11689 {W D : aux_sym_4569 k F} (hW : AuxNs171 W) (P : aux_sym_360 k F)
    (hD : (W - D + aux_sym_283 P).degree < 0) : aux_sym_284 (D - aux_sym_283 P) + 1 = aux_sym_284 D := by
  have aux_sym_2202 : (aux_sym_283 P).degree = 1 := by simp
  have e1 : aux_sym_284 (W - D) = 0 := by
    rw [aux_sym_284, aux_eq_lem_15831 ?_, finrank_bot]
    rw [map_add, aux_sym_2202] at hD
    omega
  have e2 : aux_sym_284 (W - (D - aux_sym_283 P)) = 0 := by
    rw [aux_sym_284, aux_eq_lem_15831 ?_, finrank_bot]
    rwa [sub_sub_eq_add_sub, add_sub_right_comm]
  have h1 := hW D
  have h2 := hW (D - aux_sym_283 P)
  rw [e1] at h1
  rw [e2, map_sub, aux_sym_2202] at h2
  omega

omit [IsAlgClosed k] [aux_sym_6047 k F] in
private theorem aux_eq_lem_894 {D : aux_sym_4569 k F} {P : aux_sym_360 k F} {f : F} (hf : f ∈ aux_sym_2217 D)
    (hP : f ∉ aux_sym_2217 (D - aux_sym_283 P)) : P.aux_sym_61 f = -D P := by
  have aux_sym_1305 : f ≠ 0 := by
    rintro rfl
    exact hP (zero_mem _)
  rw [aux_iff_lem_1910 aux_sym_1305] at hf
  by_contra aux_sym_8036
  refine hP ((aux_iff_lem_1910 aux_sym_1305).2 fun Q => ?_)
  by_cases hQ : Q = P
  · subst hQ
    have := hf Q
    simp
    omega
  · simpa [Finsupp.single_apply, Ne.symm hQ] using hf Q

private theorem aux_mem_lem_1858 {D : aux_sym_4569 k F} {P : aux_sym_360 k F} {f : F} (aux_sym_1305 : f ≠ 0)
    (h : f ∈ aux_sym_2217 (D - aux_sym_283 P)) : P ∈ (aux_sym_3308 k f + D).support := by
  rw [Finsupp.mem_support_iff, Finsupp.add_apply, aux_eq_lem_1001]
  have := (aux_iff_lem_1910 aux_sym_1305).1 h P
  simp at this
  omega

theorem aux_ne_zero_lem_140 {x : F} (hx : auxDef_12956 k x) {n : ℕ} (hn : 2 ≤ n)
    (hg : 2 ≤ aux_sym_2928 k F) :
    ∃ s ∈ submoduleDef_147 k x n, ∃ s' ∈ submoduleDef_147 k x n, s ≠ 0 ∧ s' ≠ 0 ∧
      ∀ P : aux_sym_360 k F, P.aux_sym_61 s = -((n : ℤ) • aux_sym_10661 k x) P ∨ P.aux_sym_61 s' = -((n : ℤ) • aux_sym_10661 k x) P := by
  have hW := aux_lem_10546 hx
  obtain ⟨aux_sym_8921, -⟩ := hW.aux_sym_377
  set W := aux_sym_10661 k x
  set D : aux_sym_4569 k F := (n : ℤ) • W with hD
  have hneg (P : aux_sym_360 k F) : (W - D + aux_sym_283 P).degree < 0 := by
    have e : (W - D + aux_sym_283 P).degree = (1 - (n : ℤ)) * W.degree + 1 := by
      simp [D, map_sub]
      ring
    rw [e, aux_sym_8921]
    have h1 : (2 : ℤ) ≤ n := by exact_mod_cast hn
    have h2 : (2 : ℤ) ≤ aux_sym_2928 k F := by exact_mod_cast hg
    nlinarith
  have h_step_1732 (P : aux_sym_360 k F) : ¬ aux_sym_2217 D ≤ aux_sym_2217 (D - aux_sym_283 P) := fun h => by
    have a := Submodule.finrank_mono h
    have b := aux_eq_lem_11689 hW P (hneg P)
    unfold aux_sym_284 at b
    omega
  obtain ⟨P₀⟩ := (inferInstance : Nonempty (aux_sym_360 k F))
  have hbot : aux_sym_2217 D ≠ ⊥ := fun h => h_step_1732 P₀ (h ▸ bot_le)
  obtain ⟨s, hs, hs0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
  let p : Option (aux_sym_3308 k s + D).support → Submodule k (aux_sym_2217 D) := fun i =>
    i.elim ⊥ fun P => (aux_sym_2217 (D - aux_sym_283 P.1)).comap (aux_sym_2217 D).subtype
  have hcov : ⋃ i, (p i : Set (aux_sym_2217 D)) ≠ Set.univ := fun h => by
    obtain ⟨i, hi⟩ := Subspace.exists_eq_top_of_iUnion_eq_univ h
    rcases i with _ | P
    · have : (⟨s, hs⟩ : aux_sym_2217 D) ∈ (⊥ : Submodule k (aux_sym_2217 D)) := by
        simp only [p, Option.elim] at hi
        rw [hi]
        trivial
      exact hs0 (by simpa using this)
    · exact h_step_1732 P.1 (Submodule.comap_subtype_eq_top.1 hi)
  obtain ⟨v, aux_sym_6589⟩ := (Set.ne_univ_iff_exists_notMem _).1 hcov
  simp only [Set.mem_iUnion, not_exists, SetLike.mem_coe] at aux_sym_6589
  have aux_sym_10642 : (v : F) ≠ 0 := fun h => aux_sym_6589 none (by simp [p, Subtype.ext_iff, h])
  refine ⟨s, hs, v, v.2, hs0, aux_sym_10642, fun P => ?_⟩
  by_cases h : s ∈ aux_sym_2217 (D - aux_sym_283 P)
  · right
    refine aux_eq_lem_894 v.2 fun hv' => aux_sym_6589 (some ⟨P, aux_mem_lem_1858 hs0 h⟩) ?_
    simpa [p] using hv'
  · exact Or.inl (aux_eq_lem_894 hs h)

theorem submodule_eq_lem_30 {x : F} (hx : auxDef_12956 k x) {n m : ℕ} (hn : 2 ≤ n) (hm : n + 2 ≤ m)
    (hg : 2 ≤ aux_sym_2928 k F) :
    Submodule.span k (Set.image2 (· * ·) (submoduleDef_147 k x n : Set F) (submoduleDef_147 k x m)) = submoduleDef_147 k x (n + m) := by
  obtain ⟨s, hs, s', hs', hs0, h_step_52723, h_step_31574⟩ := aux_ne_zero_lem_140 hx hn hg
  have hW := aux_lem_10546 hx
  obtain ⟨aux_sym_8921, -⟩ := hW.aux_sym_377
  set W := aux_sym_10661 k x
  have hsum : (m : ℤ) • W + (n : ℤ) • W = ((n + m : ℕ) : ℤ) • W := by
    push_cast
    rw [← add_smul, add_comm (m : ℤ)]
  have h_step_17180 : aux_sym_284 (W - (m : ℤ) • W + (n : ℤ) • W) = 0 := by
    rw [aux_sym_284, aux_eq_lem_15831 ?_, finrank_bot]
    have e : (W - (m : ℤ) • W + (n : ℤ) • W).degree = (1 - (m : ℤ) + n) * W.degree := by
      simp [map_sub]
      ring
    rw [e, aux_sym_8921]
    have h1 : (n : ℤ) + 2 ≤ m := by exact_mod_cast hm
    have h2 : (2 : ℤ) ≤ aux_sym_2928 k F := by exact_mod_cast hg
    nlinarith
  have key := linear_map_eq_lem_22 (D := (m : ℤ) • W) (D' := (n : ℤ) • W) hW hs hs' hs0 h_step_52723 h_step_31574 h_step_17180
  rw [hsum] at key
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨a, ha, b, hb, rfl⟩
    have := aux_mem_lem_1376 ha hb
    rwa [add_comm, hsum] at this
  · change aux_sym_2217 _ ≤ _
    rw [key]
    refine sup_le ?_ ?_
    · rintro _ ⟨b, hb, rfl⟩
      exact Submodule.subset_span ⟨s, hs, b, hb, rfl⟩
    · rintro _ ⟨b, hb, rfl⟩
      exact Submodule.subset_span ⟨s', hs', b, hb, rfl⟩

end AuxNs4718
