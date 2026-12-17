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
theorem aux_eq_lem_3783 {S S' : A.M.Sub ι} (h : ∀ x, x ∈ S.1 ↔ x ∈ S'.1) : S = S' := AuxStruct26.Sub.ext h

omit [Fintype κ] in
theorem aux_sym_9294 (t : Matrix κ ι ℚ) (x : ι → A.M.W) (k : κ) : aux_sym_47 A.M.W t x k = ∑ i, t k i • x i := rfl

theorem aux_sym_206 (t : Matrix κ ι ℚ) (S : A.M.Sub ι) (x : κ → A.M.W) :
    x ∈ (AuxStruct26.Sub.map t S).1 ↔ ∃ y ∈ S.1, aux_sym_47 A.M.W t y = x := Iff.rfl

theorem iff_of_matrix_lem (t : Matrix κ ι ℚ) (S : A.M.Sub κ) (x : ι → A.M.W) :
    x ∈ (AuxStruct26.Sub.aux_sym_254 t S).1 ↔ aux_sym_47 A.M.W t x ∈ S.1 := Iff.rfl

theorem aux_iff_lem_229 (S : A.M.Sub ι) (S' : A.M.Sub κ) (x : ι ⊕ κ → A.M.W) :
    x ∈ (aux_decl_764 S S').1 ↔ (fun i => x (.inl i)) ∈ S.1 ∧ (fun k => x (.inr k)) ∈ S'.1 := Iff.rfl

theorem aux_sym_46 {J : Type} [Fintype J] (S : J → A.M.Sub ι) (x : ι × J → A.M.W) :
    x ∈ (AuxStruct26.Sub.aux_decl_151 S : A.M.Sub (ι × J)).1 ↔ ∀ j, (fun i => x (i, j)) ∈ (S j).1 :=
  AuxStruct26.Sub.aux_sym_46

theorem aux_sym_334 (x : ι → A.M.W) : x ∈ (⊥ : A.M.Sub ι).1 ↔ x = 0 := Submodule.mem_bot _

theorem aux_iff_lem_49 (S S' : A.M.Sub ι) (x : ι → A.M.W) : x ∈ (S ⊓ S').1 ↔ x ∈ S.1 ∧ x ∈ S'.1 := Iff.rfl

omit [Fintype κ] in
theorem aux_eq_lem_9130 (e : ι ≃ κ) (x : ι → A.M.W) : aux_sym_47 A.M.W (aux_sym_2775 ℚ e) x = fun k => x (e.symm k) := by
  funext k
  rw [aux_sym_9294, Finset.sum_eq_single (e.symm k)]
  · simp [aux_sym_2775]
  · intro i _ hi
    have : e i ≠ k := fun h => hi (by rw [← h, Equiv.symm_apply_apply])
    simp [aux_sym_2775, this]
  · simp

theorem aux_eq_lem_11123 (x : ι ⊕ κ → A.M.W) : aux_sym_47 A.M.W (aux_sym_9362 ℚ (aux_sym_2340 ι κ)) x = fun i => x (.inl i) := by
  funext i
  simp [aux_sym_9294, aux_sym_9362, aux_sym_2340]

omit [Fintype ι] in
theorem aux_eq_lem_13923 (x : κ → A.M.W) : aux_sym_47 A.M.W (aux_sym_9362 ℚ (aux_sym_8832 ι κ)) x = Sum.elim (fun _ => 0) x := by
  funext j
  cases j with
  | inl i => simp [aux_sym_9294, aux_sym_9362, aux_sym_8832]
  | inr k =>
    rw [aux_sym_9294, Finset.sum_eq_single k]
    · simp [aux_sym_9362, aux_sym_8832]
    · intro i _ hik
      have : (Sum.inr k : ι ⊕ κ) ≠ .inr i := fun h => hik (Sum.inr_injective h).symm
      simp [aux_sym_9362, aux_sym_8832, this]
    · simp

theorem aux_iff_lem_1709 (e : ι ≃ κ) (S : A.M.Sub ι) (x : κ → A.M.W) : x ∈ (aux_decl_290 e S).1 ↔ (fun i => x (e i)) ∈ S.1 := by
  change (∃ y ∈ S.1, aux_sym_47 A.M.W (aux_sym_2775 ℚ e) y = x) ↔ _
  simp only [aux_eq_lem_9130]
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa using hy
  · intro h
    exact ⟨_, h, funext fun k => by simp⟩

theorem aux_iff_lem_293 (S : A.M.Sub (ι ⊕ κ)) (x : ι → A.M.W) : x ∈ (aux_sym_8652 S).1 ↔ ∃ z, Sum.elim x z ∈ S.1 := by
  change (∃ y ∈ S.1, aux_sym_47 A.M.W (aux_sym_9362 ℚ (aux_sym_2340 ι κ)) y = x) ↔ _
  simp only [aux_eq_lem_11123]
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨fun k => y (.inr k), ?_⟩
    convert hy using 1
    funext j; cases j <;> rfl
  · rintro ⟨z, hz⟩
    exact ⟨_, hz, rfl⟩

theorem aux_iff_lem_1693 (S : A.M.Sub (ι ⊕ κ)) (x : κ → A.M.W) : x ∈ (flat S).1 ↔ Sum.elim (fun _ => 0) x ∈ S.1 := by
  change aux_sym_47 A.M.W (aux_sym_9362 ℚ (aux_sym_8832 ι κ)) x ∈ S.1 ↔ _
  rw [aux_eq_lem_13923]

open Classical in
theorem aux_eq_lem_10495 (j : ι) (x : ι → A.M.W) :
    aux_sym_47 A.M.W (fun (_ : Unit) i => if i = j then (1 : ℚ) else 0) x = fun _ => x j := by
  funext u
  show (∑ i, (if i = j then (1 : ℚ) else 0) • x i) = x j
  simp

theorem aux_eq_lem_5026 (U : ι → A.M.Sub Unit) : aux_sym_10033.aux_sym_3244 U = aux_decl_290 (Equiv.uniqueProd ι Unit) (AuxStruct26.Sub.aux_decl_151 U) := by
  refine le_antisymm (AuxStruct26.Sub.aux_iff_lem_16.2 fun x hx => ?_) ?_
  · rw [aux_iff_lem_1709, aux_sym_46]
    intro j
    have hle : aux_sym_10033.aux_sym_3244 U ≤ _ := iInf_le _ j
    have hj := AuxStruct26.Sub.aux_iff_lem_16.1 hle hx
    change aux_sym_47 A.M.W _ x ∈ (U j).1 at hj
    rw [aux_eq_lem_10495] at hj
    simpa using hj
  · unfold aux_sym_10033.aux_sym_3244
    refine le_iInf fun j => AuxStruct26.Sub.aux_iff_lem_16.2 fun x hx => ?_
    change aux_sym_47 A.M.W _ x ∈ (U j).1
    rw [aux_eq_lem_10495]
    rw [aux_iff_lem_1709, aux_sym_46] at hx
    simpa using hx j

theorem aux_iff_lem_857 (U : ι → A.M.Sub Unit) (x : ι → A.M.W) : x ∈ (aux_sym_10033.aux_sym_3244 U).1 ↔ ∀ j, (fun _ => x j) ∈ (U j).1 := by
  rw [aux_eq_lem_5026, aux_iff_lem_1709, aux_sym_46]
  simp

end AuxNs4840
end aux_sym_279
end aux_sym_4249
