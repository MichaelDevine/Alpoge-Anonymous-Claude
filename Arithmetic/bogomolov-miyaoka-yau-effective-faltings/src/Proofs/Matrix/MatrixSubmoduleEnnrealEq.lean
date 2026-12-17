module

public import Proofs.Measure.MeasureMatrixFilter4

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
namespace aux_sym_279
namespace AuxNs4840
variable {A : aux_sym_279} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

omit [Fintype ι] in
theorem aux_eq_lem_3783 {S S' : A.M.Sub ι} (h : ∀ x, x ∈ S.1 ↔ x ∈ S'.1) : S = S' :=
  Subtype.ext (Submodule.ext h)

omit [Fintype κ] in
theorem aux_sym_9294 (t : Matrix κ ι ℚ) (x : ι → A.M.W) (k : κ) : aux_sym_47 A.M.W t x k = ∑ i, t k i • x i := rfl

theorem aux_sym_206 (t : Matrix κ ι ℚ) (S : A.M.Sub ι) (x : κ → A.M.W) :
    x ∈ (AuxStruct26.Sub.map t S).1 ↔ ∃ y ∈ S.1, aux_sym_47 A.M.W t y = x := Submodule.mem_map

theorem iff_of_matrix_lem (t : Matrix κ ι ℚ) (S : A.M.Sub κ) (x : ι → A.M.W) :
    x ∈ (AuxStruct26.Sub.aux_sym_254 t S).1 ↔ aux_sym_47 A.M.W t x ∈ S.1 := Submodule.mem_comap

theorem aux_iff_lem_229 (S : A.M.Sub ι) (S' : A.M.Sub κ) (x : ι ⊕ κ → A.M.W) :
    x ∈ (aux_decl_764 S S').1 ↔ (fun i => x (.inl i)) ∈ S.1 ∧ (fun k => x (.inr k)) ∈ S'.1 := Iff.rfl

theorem aux_sym_46 {J : Type} [Fintype J] (S : J → A.M.Sub ι) (x : ι × J → A.M.W) :
    x ∈ (AuxStruct26.Sub.aux_decl_151 S : A.M.Sub (ι × J)).1 ↔ ∀ j, (fun i => x (i, j)) ∈ (S j).1 :=
  Submodule.mem_iInf _

theorem aux_sym_334 (x : ι → A.M.W) : x ∈ (⊥ : A.M.Sub ι).1 ↔ x = 0 := Submodule.mem_bot ℚ

theorem aux_iff_lem_49 (S S' : A.M.Sub ι) (x : ι → A.M.W) : x ∈ (S ⊓ S').1 ↔ x ∈ S.1 ∧ x ∈ S'.1 := Iff.rfl

omit [Fintype κ] in
theorem aux_eq_lem_9130 (e : ι ≃ κ) (x : ι → A.M.W) : aux_sym_47 A.M.W (aux_sym_2775 ℚ e) x = fun k => x (e.symm k) := by
  ext k
  rw [aux_sym_9294, Finset.sum_eq_single (e.symm k)]
  · simp [aux_sym_2775]
  · intro i _ hi
    have : e i ≠ k := fun h => hi (by simp [← h])
    simp [aux_sym_2775, this]
  · simp

theorem aux_eq_lem_11123 (x : ι ⊕ κ → A.M.W) : aux_sym_47 A.M.W (aux_sym_9362 ℚ (aux_sym_2340 ι κ)) x = fun i => x (.inl i) := by
  classical
  ext i
  simp [aux_sym_9294, aux_sym_2340, apply_ite (Int.cast (R := ℚ))]

omit [Fintype ι] in
theorem aux_eq_lem_13923 (x : κ → A.M.W) : aux_sym_47 A.M.W (aux_sym_9362 ℚ (aux_sym_8832 ι κ)) x = Sum.elim (fun _ => 0) x := by
  classical
  ext (i | k) <;> simp [aux_sym_9294, aux_sym_8832, apply_ite (Int.cast (R := ℚ))]

theorem aux_iff_lem_1709 (e : ι ≃ κ) (S : A.M.Sub ι) (x : κ → A.M.W) : x ∈ (aux_decl_290 e S).1 ↔ (fun i => x (e i)) ∈ S.1 := by
  rw [aux_sym_206]
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa [aux_eq_lem_9130] using hy
  · intro h
    exact ⟨_, h, by simp [aux_eq_lem_9130]⟩

theorem aux_iff_lem_293 (S : A.M.Sub (ι ⊕ κ)) (x : ι → A.M.W) : x ∈ (aux_sym_8652 S).1 ↔ ∃ z, Sum.elim x z ∈ S.1 := by
  rw [aux_sym_206]
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨fun k => y (.inr k), ?_⟩
    convert hy using 1
    ext (i | k) <;> simp [aux_eq_lem_11123]
  · rintro ⟨z, hz⟩
    exact ⟨_, hz, by simp [aux_eq_lem_11123]⟩

theorem aux_iff_lem_1693 (S : A.M.Sub (ι ⊕ κ)) (x : κ → A.M.W) : x ∈ (flat S).1 ↔ Sum.elim (fun _ => 0) x ∈ S.1 := by
  rw [iff_of_matrix_lem, aux_eq_lem_13923]

open Classical in
theorem aux_eq_lem_10495 (j : ι) (x : ι → A.M.W) :
    aux_sym_47 A.M.W (fun (_ : Unit) i => if i = j then (1 : ℚ) else 0) x = fun _ => x j := by
  ext u
  change ∑ i, (if i = j then (1 : ℚ) else 0) • x i = x j
  simp

theorem aux_eq_lem_5026 (U : ι → A.M.Sub Unit) : aux_sym_10033.aux_sym_3244 U = aux_decl_290 (Equiv.uniqueProd ι Unit) (AuxStruct26.Sub.aux_decl_151 U) := by
  refine le_antisymm (fun x hx => ?_) (le_iInf fun j x hx => ?_)
  · rw [aux_iff_lem_1709, aux_sym_46]
    intro j
    have := (iff_of_matrix_lem _ _ _).1 ((iInf_le _ j : aux_sym_10033.aux_sym_3244 U ≤ _) hx)
    rwa [aux_eq_lem_10495] at this
  · rw [aux_iff_lem_1709, aux_sym_46] at hx
    refine (iff_of_matrix_lem _ _ _).2 ?_
    rw [aux_eq_lem_10495]
    exact hx j

theorem aux_iff_lem_857 (U : ι → A.M.Sub Unit) (x : ι → A.M.W) : x ∈ (aux_sym_10033.aux_sym_3244 U).1 ↔ ∀ j, (fun _ => x j) ∈ (U j).1 := by
  rw [aux_eq_lem_5026, aux_iff_lem_1709, aux_sym_46]
  rfl

end AuxNs4840
end aux_sym_279
end aux_sym_4249
