module

public import Proofs.Matrix.MatrixDetSubmoduleEq

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
namespace AuxNs6649
open aux_sym_279
variable {A : aux_sym_279} {ι ι' κ μ : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype μ]

theorem aux_lem_6353 {n : ℕ} (h : Fintype.card ι = n + 1) : Nonempty (Option (Fin n) ≃ ι) :=
  ⟨Fintype.equivOfCardEq (by rw [Fintype.card_option, Fintype.card_fin, h])⟩

theorem aux_lem_33068 (α : ℝ) (n : ℕ) : ∀ (ι : Type) [Fintype ι], Fintype.card ι = n → ∀ S : A.M.Sub ι,
    ∃ X, A.AuxNs2679 ι S (fun _ => α) 0 X (α * aux_sym_3844.aux_sym_6360 S) := by
  induction n with
  | zero =>
    intro ι _ hι S
    have := Fintype.card_eq_zero_iff.1 hι
    refine ⟨0, ?_⟩
    rw [aux_eq_lem_14459 S, aux_sym_3844.aux_eq_zero_lem_1398, mul_zero]
    exact AuxNs2679.nil ι _ _ _
  | succ n ih =>
    intro ι _ hι S
    obtain ⟨e⟩ := aux_lem_6353 hι
    obtain ⟨X, hX⟩ := ih (Fin n) (Fintype.card_fin n) (aux_sym_4418 (aux_sym_2148 e 0) S)
    have aux_sym_5024 := AuxNs2679.step e 0 S (fun _ => α) 0 X _ (fun j hj => absurd rfl hj) hX
    refine ⟨A.auxDef_10820 (aux_sym_2148 e 0) S + X, ?_⟩
    convert aux_sym_5024 using 1
    simp
    ring

def auxDef_1875 (g : Matrix κ ι ℤ) (k : κ) : ℕ := ∑ i, if g k i = 0 then 0 else 1

open Classical in
def matrixDef_332 {ι κ : Type} (g : Matrix κ ι ℤ) : Matrix κ (ι ⊕ κ) ℤ := Matrix.fromCols g (1 : Matrix κ κ ℤ)

def aux_sym_9879 {ι ι' : Type} (e : Option ι' ≃ ι) (κ : Type) : Option (ι' ⊕ κ) ≃ ι ⊕ κ where
  toFun o := o.elim (.inl (e none)) (Sum.map (fun i => e (some i)) id)
  invFun := Sum.elim (fun i => (e.symm i).map .inl) fun k => some (.inr k)
  left_inv o := by rcases o with _ | i | k <;> simp
  right_inv j := by
    rcases j with i | k
    · obtain ⟨o, rfl⟩ := e.surjective i
      cases o <;> simp
    · simp

omit [Fintype ι] in
theorem eq_of_matrix_option_lem (e : Option ι' ≃ ι) (g : Matrix κ ι ℤ) :
    matrixDef_332 (g.submatrix id fun i => e (some i)) *
      aux_sym_2148 (aux_sym_9879 e κ) (Sum.elim 0 fun k => -g k (e none)) = matrixDef_332 g := by
  classical
  ext k j
  rcases j with i | k'
  · obtain ⟨o, rfl⟩ := e.surjective i
    cases o <;> simp [Matrix.mul_apply, matrixDef_332, aux_sym_2148, aux_sym_9879, Matrix.one_apply]
  · simp [Matrix.mul_apply, matrixDef_332, aux_sym_2148, aux_sym_9879, Matrix.one_apply]

omit [Fintype κ] in
theorem eq_zero_of_matrix_option_lem (e : Option ι' ≃ ι) (g : Matrix κ ι ℤ) (k : κ) :
    auxDef_1875 g k = (if g k (e none) = 0 then 0 else 1) + auxDef_1875 (g.submatrix id fun i => e (some i)) k := by
  rw [auxDef_1875, ← e.sum_comp, Fintype.sum_option]
  rfl

theorem matrix_log_ne_zero_of_ennreal_lem {b : κ → ℝ} {X : ℝ≥0∞} {y : ℝ} (n : ℕ) :
    ∀ (ι : Type) [Fintype ι], Fintype.card ι = n → ∀ (g : Matrix κ ι ℤ) (S : A.M.Sub (ι ⊕ κ)) (a : ι → ℝ)
      (c : κ → ℕ), (∀ k i, g k i ≠ 0 → Real.log |(g k i : ℝ)| ≤ a i - b k) →
      aux_sym_3844.aux_sym_6360 (aux_sym_4418 (matrixDef_332 g) S) = aux_sym_3844.aux_sym_6360 S →
      A.AuxNs2679 κ (aux_sym_4418 (matrixDef_332 g) S) b (fun k => c k + auxDef_1875 g k) X y →
      ∃ X', X + A.auxDef_10820 (matrixDef_332 g) S ≤ X' ∧ A.AuxNs2679 (ι ⊕ κ) S (Sum.elim a b) (Sum.elim 0 c) X' y := by
  induction n with
  | zero =>
    intro ι _ hι g S a c _ _ h
    have := Fintype.card_eq_zero_iff.1 hι
    have ht : matrixDef_332 g = aux_sym_2775 ℤ (Equiv.emptySum ι κ).symm.symm := by
      ext k j
      rcases j with i | k'
      · exact isEmptyElim i
      · by_cases hk : k = k' <;> simp [matrixDef_332, aux_sym_2775, hk, eq_comm]
    obtain ⟨h0, h_step_51110⟩ := eq_zero_of_matrix_lem_50 (Equiv.emptySum ι κ).symm ht h
    refine ⟨X, by simp [h0], ?_⟩
    convert h_step_51110 using 1 <;> funext j <;> rcases j with i | k
    exacts [isEmptyElim i, rfl, isEmptyElim i, by simp [auxDef_1875]]
  | succ n ih =>
    intro ι _ hι g S a c hab hlg h
    obtain ⟨e⟩ := aux_lem_6353 hι
    set p := aux_sym_2148 (aux_sym_9879 e κ) (Sum.elim 0 fun k => -g k (e none)) with hp
    set g' := g.submatrix id fun i => e (some i) with hg'
    have hmul : matrixDef_332 g' * p = matrixDef_332 g := eq_of_matrix_option_lem e g
    have h_step_5657 : aux_sym_4418 (matrixDef_332 g') (aux_sym_4418 p S) = aux_sym_4418 (matrixDef_332 g) S := by rw [eq_of_matrix_lem_770, hmul]
    have h_step_29987 : aux_sym_3844.aux_sym_6360 (aux_sym_4418 p S) = aux_sym_3844.aux_sym_6360 S := by
      refine le_antisymm (le_of_matrix_lem_64 _ S) ?_
      rw [← hlg, ← h_step_5657]
      exact le_of_matrix_lem_64 _ _
    obtain ⟨X₁, hX, h_step_51110⟩ := ih (Fin n) (Fintype.card_fin n) g' (aux_sym_4418 p S) (fun i => a (e (some i)))
      (fun k => c k + if g k (e none) = 0 then 0 else 1) (fun k i => hab k _) (by rw [h_step_5657, hlg, h_step_29987])
      (by
        rw [h_step_5657]
        convert h using 2 with k
        rw [eq_zero_of_matrix_option_lem e g k, add_assoc])
    have aux_sym_5024 := AuxNs2679.step (aux_sym_9879 e κ) (Sum.elim 0 fun k => -g k (e none)) S (Sum.elim a b)
      (Sum.elim 0 c) X₁ y
      (by rintro (i | k) hj
          · exact absurd rfl hj
          · simpa [aux_sym_9879] using hab k (e none) (by simpa using hj))
      (by convert h_step_51110 using 1 <;> funext j <;> cases j <;> simp [aux_sym_9879])
    refine ⟨A.auxDef_10820 p S + X₁, ?_, ?_⟩
    · calc X + A.auxDef_10820 (matrixDef_332 g) S
          ≤ X + (A.auxDef_10820 (matrixDef_332 g') (aux_sym_4418 p S) + A.auxDef_10820 p S) := by
            rw [← hmul]
            exact add_le_add_right (le_of_matrix_lem_170 _ _ S) _
        _ = A.auxDef_10820 p S + (X + A.auxDef_10820 (matrixDef_332 g') (aux_sym_4418 p S)) := by ring
        _ ≤ _ := add_le_add_right hX _
    · rw [← hp, h_step_29987] at aux_sym_5024
      simpa [aux_sym_9879] using aux_sym_5024

open Classical in
def aux_sym_6245 (ι κ μ : Type) : Matrix (ι ⊕ (κ ⊕ μ)) (ι ⊕ μ) ℤ := Matrix.fromBlocks 1 0 0 (aux_sym_8832 κ μ)

omit [Fintype κ] in
theorem aux_lem_12237 (x : ι ⊕ μ → A.M.W) : aux_sym_47 A.M.W (aux_sym_9362 ℚ (aux_sym_6245 ι κ μ)) x =
    Sum.elim (fun i => x (.inl i)) (Sum.elim (fun _ => 0) fun m => x (.inr m)) := by
  classical
  funext j
  rcases j with i | k | m <;> simp [aux_sym_9294, aux_sym_6245, aux_sym_8832, Matrix.one_apply]

theorem matrix_eq_lem_274 [DecidableEq ι] [DecidableEq μ] : (aux_sym_6245 ι κ μ).transpose * aux_sym_6245 ι κ μ = 1 := by
  classical
  ext j j'
  rcases j with i | m <;> rcases j' with i' | m' <;>
    simp [Matrix.mul_apply, aux_sym_6245, aux_sym_8832, Matrix.one_apply, eq_comm]

theorem matrix_eq_lem_56 [DecidableEq μ] (g : Matrix κ ι ℤ) :
    matrixDef_332 (Matrix.fromRows g (0 : Matrix μ ι ℤ)) * aux_sym_6245 ι κ μ = Matrix.fromBlocks g 0 0 (1 : Matrix μ μ ℤ) := by
  classical
  ext j j'
  rcases j with k | m <;> rcases j' with i' | m' <;>
    simp [Matrix.mul_apply, matrixDef_332, aux_sym_6245, aux_sym_8832, Matrix.one_apply, eq_comm]

theorem aux_eq_lem_8194 (S : A.M.Sub ι) (S' : A.M.Sub μ) :
    aux_sym_4418 (aux_sym_6245 ι κ μ) (aux_decl_764 S S') = aux_decl_764 S (aux_decl_764 (⊥ : A.M.Sub κ) S') := by
  refine aux_eq_lem_3783 fun z => ?_
  simp only [aux_sym_206, aux_iff_lem_1132, aux_sym_334, aux_lem_12237]
  constructor
  · rintro ⟨x, ⟨hx, hx'⟩, rfl⟩
    exact ⟨hx, rfl, hx'⟩
  · rintro ⟨hz, h0, hz'⟩
    refine ⟨Sum.elim (fun i => z (.inl i)) fun m => z (.inr (.inr m)), ⟨hz, hz'⟩, funext fun j => ?_⟩
    rcases j with i | k | m
    exacts [rfl, (congrFun h0 k).symm, rfl]

theorem matrix_eq_lem_195 [DecidableEq μ] (g : Matrix κ ι ℤ) (S : A.M.Sub ι) (S' : A.M.Sub μ) :
    aux_sym_4418 (Matrix.fromBlocks g 0 0 1) (aux_decl_764 S S') = aux_decl_764 (aux_sym_4418 g S) S' := by
  have hact : ∀ x : ι ⊕ μ → A.M.W, aux_sym_47 A.M.W (aux_sym_9362 ℚ (Matrix.fromBlocks g 0 0 (1 : Matrix μ μ ℤ))) x =
      Sum.elim (aux_sym_47 A.M.W (aux_sym_9362 ℚ g) fun i => x (.inl i)) fun m => x (.inr m) := by
    intro x
    funext j
    cases j <;> simp [aux_sym_9294, Matrix.one_apply]
  refine aux_eq_lem_3783 fun z => ?_
  simp only [aux_sym_206, aux_iff_lem_1132, hact]
  constructor
  · rintro ⟨x, ⟨hx, hx'⟩, rfl⟩
    exact ⟨⟨_, hx, rfl⟩, hx'⟩
  · rintro ⟨⟨x, hx, e⟩, hz'⟩
    refine ⟨Sum.elim x fun m => z (.inr m), ⟨hx, hz'⟩, funext fun j => ?_⟩
    rcases j with k | m
    exacts [congrFun e k, rfl]

theorem aux_eq_lem_11392 (S : A.M.Sub ι) (T : A.M.Sub κ) (S' : A.M.Sub μ) :
    aux_decl_290 (Equiv.sumAssoc ι κ μ).symm (aux_decl_764 S (aux_decl_764 T S')) = aux_decl_764 (aux_decl_764 S T) S' := by
  have hact : ∀ x : ι ⊕ (κ ⊕ μ) → A.M.W, aux_sym_47 A.M.W (aux_sym_2775 ℚ (Equiv.sumAssoc ι κ μ).symm) x =
      fun j => x (Equiv.sumAssoc ι κ μ j) := by
    classical
    intro x
    funext j
    simp only [aux_sym_9294, aux_sym_2775, Equiv.symm_apply_eq, ite_smul, one_smul, zero_smul]
    simp
  refine aux_eq_lem_3783 fun z => ?_
  simp only [aux_sym_206, aux_iff_lem_1132, hact]
  constructor
  · rintro ⟨x, ⟨h₁, h₂, h₃⟩, rfl⟩
    exact ⟨⟨h₁, h₂⟩, h₃⟩
  · rintro ⟨⟨h₁, h₂⟩, h₃⟩
    exact ⟨fun j => z ((Equiv.sumAssoc ι κ μ).symm j), ⟨h₁, h₂, h₃⟩, funext fun j => by simp⟩

theorem matrix_log_eq_lem_4 (g : Matrix κ ι ℤ) :
    ∑ j : κ ⊕ μ, Real.log (1 + auxDef_1875 (Matrix.fromRows g (0 : Matrix μ ι ℤ)) j) = matrixLogFinsetDef g := by
  simp [matrixLogFinsetDef, auxDef_1875, Fintype.sum_sum_type, Finset.card_filter, ite_not]
  congr!

theorem aux_decl_172 {g : Matrix κ ι ℤ} (hg : Function.Injective g.mulVec) {S : A.M.Sub ι} {S' : A.M.Sub μ}
    {a : ι → ℝ} {b : κ → ℝ} {a' : μ → ℝ} (hab : ∀ k i, g k i ≠ 0 → Real.log |(g k i : ℝ)| ≤ a i - b k) {X y}
    (h : A.AuxNs2679 (κ ⊕ μ) (aux_decl_764 (aux_sym_4418 g S) S') (Sum.elim b a') 0 X y) :
    ∃ X' y', X + A.auxDef_10820 g S ≤ X' ∧ y - matrixLogFinsetDef g ≤ y' ∧
      A.AuxNs2679 ((ι ⊕ κ) ⊕ μ) (aux_decl_764 (aux_decl_764 S ⊥) S') (Sum.elim (Sum.elim a b) a') 0 X' y' := by
  classical
  set t : Matrix (κ ⊕ μ) (ι ⊕ (κ ⊕ μ)) ℤ := matrixDef_332 (Matrix.fromRows g 0) with ht
  have hnew : aux_sym_4418 t (aux_decl_764 S (aux_decl_764 ⊥ S')) = aux_decl_764 (aux_sym_4418 g S) S' := by
    rw [← aux_eq_lem_8194, eq_of_matrix_lem_770, matrix_eq_lem_56, matrix_eq_lem_195]
  have hlg : aux_sym_3844.aux_sym_6360 (aux_sym_4418 t (aux_decl_764 S (aux_decl_764 ⊥ S'))) = aux_sym_3844.aux_sym_6360 (aux_decl_764 S (aux_decl_764 (⊥ : A.M.Sub κ) S')) := by
    rw [hnew, aux_sym_3844.aux_eq_lem_431, aux_sym_3844.aux_eq_lem_431, aux_sym_3844.aux_eq_lem_431, aux_sym_3844.aux_eq_zero_lem_1398, zero_add, eq_of_matrix_lem_586 hg]
  have h_step_13495 : A.auxDef_10820 g S ≤ A.auxDef_10820 t (aux_decl_764 S (aux_decl_764 ⊥ S')) := by
    calc A.auxDef_10820 g S = A.auxDef_10820 (t * aux_sym_6245 ι κ μ) (aux_decl_764 S S') := by
          simp [ht, matrix_eq_lem_56, auxDef_10820, matrix_eq_lem_135, eq_zero_of_matrix_lem_19 _ (Matrix.one_mul 1)]
      _ ≤ _ := le_of_matrix_lem_170 _ _ _
      _ = _ := by rw [eq_zero_of_matrix_lem_7 matrix_eq_lem_274, add_zero, aux_eq_lem_8194]
  obtain ⟨y', hy, h_step_40890⟩ := h.aux_decl_297 (auxDef_1875 (Matrix.fromRows g 0))
  rw [matrix_log_eq_lem_4] at hy
  rw [← hnew] at h_step_40890
  obtain ⟨X', hX, h_step_51110⟩ := matrix_log_ne_zero_of_ennreal_lem _ ι rfl (Matrix.fromRows g 0) _ a 0
    (by rintro (k | m) i hi
        exacts [hab k i hi, absurd rfl hi]) hlg h_step_40890
  refine ⟨X', y', (add_le_add_right h_step_13495 _).trans hX, hy, ?_⟩
  have := h_step_51110.aux_decl_290 (Equiv.sumAssoc ι κ μ).symm
  rw [aux_eq_lem_11392] at this
  convert this using 1 <;> funext j <;> rcases j with (i | k) | m <;> rfl

end AuxNs6649
end aux_sym_4249
