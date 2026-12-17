module
public import Proofs.Matrix.MatrixSubmoduleLinIndepEq5

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
namespace AuxNs6649
open aux_sym_279
variable {A : aux_sym_279} {ι ι' κ μ : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype μ]

theorem aux_lem_6353 {n : ℕ} (h : Fintype.card ι = n + 1) : Nonempty (Option (Fin n) ≃ ι) :=
  ⟨(finSuccEquiv n).symm.trans (Fintype.equivFinOfCardEq h).symm⟩

private theorem aux_lem_24358 (n : ℕ) : ∀ (ι : Type) [Fintype ι], Fintype.card ι = n → ∀ S : A.M.Sub ι,
    ∃ X, A.AuxNs2679 ι S (fun _ => 0) 0 X 0 := by
  induction n with
  | zero =>
    intro ι _ hι S
    have : IsEmpty ι := Fintype.card_eq_zero_iff.mp hι
    exact ⟨0, AuxNs2679.nil ι S _ _⟩
  | succ n ih =>
    intro ι _ hι S
    obtain ⟨e⟩ := aux_lem_6353 hι
    obtain ⟨X, hX⟩ := ih (Fin n) (Fintype.card_fin n) (aux_sym_4418 (aux_sym_2148 e 0) S)
    have hX' : A.AuxNs2679 (Fin n) (aux_sym_4418 (aux_sym_2148 e 0) S) (fun j => (fun _ => (0 : ℝ)) (e (some j)))
        (fun j => (0 : ι → ℕ) (e (some j)) + if (0 : Fin n → ℤ) j = 0 then 0 else 1) X 0 := by
      convert hX using 1
      funext j
      simp
    have hs := AuxNs2679.step e 0 S (fun _ => (0 : ℝ)) 0 X 0 (fun j hj => absurd rfl hj) hX'
    exact ⟨_, by convert hs using 1; simp⟩

theorem aux_lem_33068 (α : ℝ) (n : ℕ) : ∀ (ι : Type) [Fintype ι], Fintype.card ι = n → ∀ S : A.M.Sub ι,
    ∃ X, A.AuxNs2679 ι S (fun _ => α) 0 X (α * aux_sym_3844.aux_sym_6360 S) := by
  intro ι _ hι S
  obtain ⟨X, hX⟩ := aux_lem_24358 (A := A) n ι hι S
  exact ⟨X, by simpa using hX.shift α⟩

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
  ext k x
  rcases x with i | k'
  · obtain ⟨o, rfl⟩ := e.surjective i
    cases o <;> simp [matrixDef_332, aux_sym_2148, aux_sym_9879, Matrix.mul_apply, Matrix.one_apply]
  · simp [matrixDef_332, aux_sym_2148, aux_sym_9879, Matrix.mul_apply, Matrix.one_apply]

omit [Fintype κ] in
theorem eq_zero_of_matrix_option_lem (e : Option ι' ≃ ι) (g : Matrix κ ι ℤ) (k : κ) :
    auxDef_1875 g k = (if g k (e none) = 0 then 0 else 1) + auxDef_1875 (g.submatrix id fun i => e (some i)) k := by
  unfold auxDef_1875
  rw [← Equiv.sum_comp e, Fintype.sum_option]
  rfl

theorem matrix_log_ne_zero_of_ennreal_lem {b : κ → ℝ} {X : ℝ≥0∞} {y : ℝ} (n : ℕ) :
    ∀ (ι : Type) [Fintype ι], Fintype.card ι = n → ∀ (g : Matrix κ ι ℤ) (S : A.M.Sub (ι ⊕ κ)) (a : ι → ℝ)
      (c : κ → ℕ), (∀ k i, g k i ≠ 0 → Real.log |(g k i : ℝ)| ≤ a i - b k) →
      aux_sym_3844.aux_sym_6360 (aux_sym_4418 (matrixDef_332 g) S) = aux_sym_3844.aux_sym_6360 S →
      A.AuxNs2679 κ (aux_sym_4418 (matrixDef_332 g) S) b (fun k => c k + auxDef_1875 g k) X y →
      ∃ X', X + A.auxDef_10820 (matrixDef_332 g) S ≤ X' ∧ A.AuxNs2679 (ι ⊕ κ) S (Sum.elim a b) (Sum.elim 0 c) X' y := by
  classical
  induction n with
  | zero =>
    intro ι _ hι g S a c _ _ h
    have : IsEmpty ι := Fintype.card_eq_zero_iff.mp hι
    have ht : matrixDef_332 g = aux_sym_2775 ℤ (Equiv.emptySum ι κ).symm.symm := by
      ext k j
      rcases j with i | k'
      · exact isEmptyElim i
      · simp [matrixDef_332, aux_sym_2775, Matrix.one_apply, eq_comm]
    obtain ⟨h0, h1⟩ := eq_zero_of_matrix_lem_50 (Equiv.emptySum ι κ).symm ht h
    refine ⟨X, by simp [h0], ?_⟩
    convert h1 using 1
    · funext j
      rcases j with i | k
      · exact isEmptyElim i
      · rfl
    · funext j
      rcases j with i | k
      · exact isEmptyElim i
      · simp [auxDef_1875]
  | succ n ih =>
    intro ι _ hι g S a c hab hlg h
    obtain ⟨e⟩ := aux_lem_6353 hι
    have h_step_5657 : aux_sym_4418 (matrixDef_332 (g.submatrix id fun i => e (some i)))
        (aux_sym_4418 (aux_sym_2148 (aux_sym_9879 e κ) (Sum.elim 0 fun k => -g k (e none))) S) = aux_sym_4418 (matrixDef_332 g) S := by
      rw [eq_of_matrix_lem_770, eq_of_matrix_option_lem]
    have h_step_22516 := le_of_matrix_lem_64 (aux_sym_9362 ℚ (matrixDef_332 (g.submatrix id fun i => e (some i))))
      (aux_sym_4418 (aux_sym_2148 (aux_sym_9879 e κ) (Sum.elim 0 fun k => -g k (e none))) S)
    have h_step_22545 := le_of_matrix_lem_64 (aux_sym_9362 ℚ (aux_sym_2148 (aux_sym_9879 e κ) (Sum.elim 0 fun k => -g k (e none)))) S
    have h_step_16273 : aux_sym_3844.aux_sym_6360 (aux_sym_4418 (aux_sym_2148 (aux_sym_9879 e κ) (Sum.elim 0 fun k => -g k (e none))) S) = aux_sym_3844.aux_sym_6360 S := by
      change aux_sym_3844.aux_sym_6360 (aux_sym_4418 _ _) ≤ _ at h_step_22516
      rw [h_step_5657, hlg] at h_step_22516
      exact le_antisymm h_step_22545 h_step_22516
    have h_step_51110 : A.AuxNs2679 κ (aux_sym_4418 (matrixDef_332 (g.submatrix id fun i => e (some i)))
        (aux_sym_4418 (aux_sym_2148 (aux_sym_9879 e κ) (Sum.elim 0 fun k => -g k (e none))) S)) b
        (fun k => (c k + if g k (e none) = 0 then 0 else 1) + auxDef_1875 (g.submatrix id fun i => e (some i)) k) X y := by
      rw [h_step_5657]
      convert h using 1
      funext k
      rw [eq_zero_of_matrix_option_lem e g k]
      ring
    obtain ⟨X₁, hX₁, h₁⟩ := ih (Fin n) (Fintype.card_fin n) (g.submatrix id fun i => e (some i))
      (aux_sym_4418 (aux_sym_2148 (aux_sym_9879 e κ) (Sum.elim 0 fun k => -g k (e none))) S) (fun i => a (e (some i)))
      (fun k => c k + if g k (e none) = 0 then 0 else 1)
      (fun k i hki => hab k _ hki) (by rw [h_step_5657, hlg, h_step_16273]) h_step_51110
    have h_step_28198 : ∀ j, (Sum.elim (0 : Fin n → ℤ) fun k => -g k (e none)) j ≠ 0 →
        Real.log |((Sum.elim (0 : Fin n → ℤ) fun k => -g k (e none)) j : ℝ)| ≤
          Sum.elim a b (aux_sym_9879 e κ none) - Sum.elim a b (aux_sym_9879 e κ (some j)) := by
      rintro (i | k) hj
      · simp at hj
      · have hk : g k (e none) ≠ 0 := by simpa using hj
        simpa [aux_sym_9879, abs_neg] using hab k (e none) hk
    have hsub : A.AuxNs2679 (Fin n ⊕ κ) (aux_sym_4418 (aux_sym_2148 (aux_sym_9879 e κ) (Sum.elim 0 fun k => -g k (e none))) S)
        (fun j => Sum.elim a b (aux_sym_9879 e κ (some j)))
        (fun j => Sum.elim (0 : ι → ℕ) c (aux_sym_9879 e κ (some j)) +
          if (Sum.elim (0 : Fin n → ℤ) fun k => -g k (e none)) j = 0 then 0 else 1) X₁ y := by
      convert h₁ using 1
      · funext j
        rcases j with i | k <;> simp [aux_sym_9879]
      · funext j
        rcases j with i | k <;> simp [aux_sym_9879]
    have hs := AuxNs2679.step (aux_sym_9879 e κ) _ S (Sum.elim a b) (Sum.elim 0 c) X₁ y h_step_28198 hsub
    refine ⟨A.auxDef_10820 (aux_sym_2148 (aux_sym_9879 e κ) (Sum.elim 0 fun k => -g k (e none))) S + X₁, ?_, ?_⟩
    · calc X + A.auxDef_10820 (matrixDef_332 g) S
          = X + A.auxDef_10820 (matrixDef_332 (g.submatrix id fun i => e (some i)) *
              aux_sym_2148 (aux_sym_9879 e κ) (Sum.elim 0 fun k => -g k (e none))) S := by rw [eq_of_matrix_option_lem]
        _ ≤ X + (A.auxDef_10820 (matrixDef_332 (g.submatrix id fun i => e (some i)))
              (aux_sym_4418 (aux_sym_2148 (aux_sym_9879 e κ) (Sum.elim 0 fun k => -g k (e none))) S) +
            A.auxDef_10820 (aux_sym_2148 (aux_sym_9879 e κ) (Sum.elim 0 fun k => -g k (e none))) S) := by
          gcongr
          exact le_of_matrix_lem_170 _ _ _
        _ ≤ X₁ + A.auxDef_10820 (aux_sym_2148 (aux_sym_9879 e κ) (Sum.elim 0 fun k => -g k (e none))) S := by
          rw [← add_assoc]
          gcongr
        _ = _ := add_comm _ _
    · convert hs using 1
      rw [h_step_16273]
      simp [aux_sym_9879]

open Classical in
def aux_sym_6245 (ι κ μ : Type) : Matrix (ι ⊕ (κ ⊕ μ)) (ι ⊕ μ) ℤ := Matrix.fromBlocks 1 0 0 (aux_sym_8832 κ μ)

omit [Fintype κ] in
theorem aux_lem_12237 (x : ι ⊕ μ → A.M.W) : aux_sym_47 A.M.W (aux_sym_9362 ℚ (aux_sym_6245 ι κ μ)) x =
    Sum.elim (fun i => x (.inl i)) (Sum.elim (fun _ => 0) fun m => x (.inr m)) := by
  classical
  funext j
  rcases j with i | k | m <;>
    simp [aux_sym_4249.aux_sym_9294, aux_sym_6245, aux_sym_9362, aux_sym_8832, Fintype.sum_sum_type, Matrix.one_apply]

theorem matrix_eq_lem_274 [DecidableEq ι] [DecidableEq μ] : (aux_sym_6245 ι κ μ).transpose * aux_sym_6245 ι κ μ = 1 := by
  ext a b
  rcases a with i | m <;> rcases b with i' | m' <;>
    simp [Matrix.mul_apply, aux_sym_6245, aux_sym_8832, Matrix.one_apply, Fintype.sum_sum_type] <;>
    simp [eq_comm]

theorem matrix_eq_lem_56 [DecidableEq μ] (g : Matrix κ ι ℤ) :
    matrixDef_332 (Matrix.fromRows g (0 : Matrix μ ι ℤ)) * aux_sym_6245 ι κ μ = Matrix.fromBlocks g 0 0 (1 : Matrix μ μ ℤ) := by
  classical
  ext a b
  rcases a with k | m <;> rcases b with i | m' <;>
    simp [matrixDef_332, aux_sym_6245, aux_sym_8832, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]

theorem aux_eq_lem_8194 (S : A.M.Sub ι) (S' : A.M.Sub μ) :
    aux_sym_4418 (aux_sym_6245 ι κ μ) (aux_decl_764 S S') = aux_decl_764 S (aux_decl_764 (⊥ : A.M.Sub κ) S') := by
  apply aux_eq_lem_3783
  intro x
  simp only [aux_sym_206, aux_iff_lem_1132, aux_sym_334, aux_lem_12237]
  constructor
  · rintro ⟨z, ⟨h1, h2⟩, rfl⟩
    exact ⟨h1, rfl, h2⟩
  · rintro ⟨h1, h0, h2⟩
    refine ⟨Sum.elim (fun i => x (.inl i)) (fun m => x (.inr (.inr m))), ⟨h1, h2⟩, ?_⟩
    funext j
    rcases j with i | k | m
    · rfl
    · exact (congrFun h0 k).symm
    · rfl

omit [Fintype κ] in
private theorem aux_sym_5362 [DecidableEq μ] (g : Matrix κ ι ℤ) (z : ι ⊕ μ → A.M.W) :
    aux_sym_47 A.M.W (aux_sym_9362 ℚ (Matrix.fromBlocks g 0 0 (1 : Matrix μ μ ℤ))) z =
      Sum.elim (aux_sym_47 A.M.W (aux_sym_9362 ℚ g) fun i => z (.inl i)) fun m => z (.inr m) := by
  funext j
  rcases j with k | m <;> simp [aux_sym_4249.aux_sym_9294, Fintype.sum_sum_type, Matrix.one_apply]

theorem matrix_eq_lem_195 [DecidableEq μ] (g : Matrix κ ι ℤ) (S : A.M.Sub ι) (S' : A.M.Sub μ) :
    aux_sym_4418 (Matrix.fromBlocks g 0 0 1) (aux_decl_764 S S') = aux_decl_764 (aux_sym_4418 g S) S' := by
  apply aux_eq_lem_3783
  intro x
  simp only [aux_sym_206, aux_iff_lem_1132, aux_sym_5362]
  constructor
  · rintro ⟨z, ⟨h1, h2⟩, rfl⟩
    exact ⟨⟨_, h1, rfl⟩, h2⟩
  · rintro ⟨⟨w, hw, hwx⟩, h2⟩
    refine ⟨Sum.elim w (fun m => x (.inr m)), ⟨hw, h2⟩, ?_⟩
    funext j
    rcases j with k | m
    · exact congrFun hwx k
    · rfl

private theorem aux_eq_lem_9130 {ι κ : Type} [Fintype ι] (e : ι ≃ κ) (x : ι → A.M.W) :
    aux_sym_47 A.M.W (aux_sym_2775 ℚ e) x = fun k => x (e.symm k) := by
  funext k
  rw [aux_sym_4249.aux_sym_9294, Finset.sum_eq_single (e.symm k)]
  · simp [aux_sym_2775]
  · intro i _ hi
    have hk : e i ≠ k := fun h => hi (by rw [← h]; simp)
    simp [aux_sym_2775, hk]
  · simp

theorem aux_eq_lem_11392 (S : A.M.Sub ι) (T : A.M.Sub κ) (S' : A.M.Sub μ) :
    aux_decl_290 (Equiv.sumAssoc ι κ μ).symm (aux_decl_764 S (aux_decl_764 T S')) = aux_decl_764 (aux_decl_764 S T) S' := by
  apply aux_eq_lem_3783
  intro x
  simp only [aux_sym_206, aux_iff_lem_1132, aux_eq_lem_9130]
  constructor
  · rintro ⟨z, ⟨h1, h2, h3⟩, rfl⟩
    exact ⟨⟨h1, h2⟩, h3⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨fun j => x ((Equiv.sumAssoc ι κ μ).symm j), ⟨h1, h2, h3⟩, ?_⟩
    funext j
    simp

theorem matrix_log_eq_lem_4 (g : Matrix κ ι ℤ) :
    ∑ j : κ ⊕ μ, Real.log (1 + auxDef_1875 (Matrix.fromRows g (0 : Matrix μ ι ℤ)) j) = matrixLogFinsetDef g := by
  simp [matrixLogFinsetDef, auxDef_1875, Fintype.sum_sum_type, Finset.card_filter]
  congr!

theorem aux_decl_172 {g : Matrix κ ι ℤ} (hg : Function.Injective g.mulVec) {S : A.M.Sub ι} {S' : A.M.Sub μ}
    {a : ι → ℝ} {b : κ → ℝ} {a' : μ → ℝ} (hab : ∀ k i, g k i ≠ 0 → Real.log |(g k i : ℝ)| ≤ a i - b k) {X y}
    (h : A.AuxNs2679 (κ ⊕ μ) (aux_decl_764 (aux_sym_4418 g S) S') (Sum.elim b a') 0 X y) :
    ∃ X' y', X + A.auxDef_10820 g S ≤ X' ∧ y - matrixLogFinsetDef g ≤ y' ∧
      A.AuxNs2679 ((ι ⊕ κ) ⊕ μ) (aux_decl_764 (aux_decl_764 S ⊥) S') (Sum.elim (Sum.elim a b) a') 0 X' y' := by
  classical
  have hsplit : (aux_sym_6245 ι κ μ).transpose * aux_sym_6245 ι κ μ = 1 := matrix_eq_lem_274
  have h_step_31655 : Function.Injective (aux_sym_6245 ι κ μ).mulVec := by
    intro x x' hx
    have := congrArg (aux_sym_6245 ι κ μ).transpose.mulVec hx
    simpa [Matrix.mulVec_mulVec, hsplit] using this
  have hinj : Function.Injective (Matrix.fromBlocks g 0 0 (1 : Matrix μ μ ℤ)).mulVec := by
    intro x x' hx
    have h1 : g.mulVec (fun i => x (.inl i)) = g.mulVec (fun i => x' (.inl i)) := by
      funext k
      have := congrFun hx (.inl k)
      simpa [Matrix.fromBlocks_mulVec, Function.comp_def] using this
    funext j
    rcases j with i | m
    · exact congrFun (hg h1) i
    · have := congrFun hx (.inr m)
      simpa [Matrix.fromBlocks_mulVec, Function.comp_def] using this
  have hA : aux_sym_4418 (matrixDef_332 (Matrix.fromRows g (0 : Matrix μ ι ℤ))) (aux_decl_764 S (aux_decl_764 (⊥ : A.M.Sub κ) S')) =
      aux_sym_4418 (Matrix.fromBlocks g 0 0 (1 : Matrix μ μ ℤ)) (aux_decl_764 S S') := by
    rw [← aux_eq_lem_8194, eq_of_matrix_lem_770, matrix_eq_lem_56]
  have hlg : aux_sym_3844.aux_sym_6360 (aux_sym_4418 (matrixDef_332 (Matrix.fromRows g (0 : Matrix μ ι ℤ))) (aux_decl_764 S (aux_decl_764 (⊥ : A.M.Sub κ) S'))) =
      aux_sym_3844.aux_sym_6360 (aux_decl_764 S (aux_decl_764 (⊥ : A.M.Sub κ) S')) := by
    rw [hA, eq_of_matrix_lem_586 hinj, ← aux_eq_lem_8194, eq_of_matrix_lem_586 h_step_31655]
  have hfb : A.auxDef_10820 (Matrix.fromBlocks g 0 0 (1 : Matrix μ μ ℤ)) (aux_decl_764 S S') = A.auxDef_10820 g S := by
    unfold aux_sym_279.auxDef_10820
    congr 1
    funext ℓ
    rw [matrix_eq_lem_135, eq_zero_of_matrix_lem_19 ℓ (s := 1) (Matrix.one_mul (1 : Matrix μ μ ℤ)), add_zero]
  have h_step_13495 : A.auxDef_10820 g S ≤
      A.auxDef_10820 (matrixDef_332 (Matrix.fromRows g (0 : Matrix μ ι ℤ))) (aux_decl_764 S (aux_decl_764 (⊥ : A.M.Sub κ) S')) := by
    rw [← hfb, ← matrix_eq_lem_56, ← aux_eq_lem_8194]
    exact (le_of_matrix_lem_170 _ _ _).trans_eq (by rw [eq_zero_of_matrix_lem_7 hsplit, add_zero])
  obtain ⟨y₁, hy₁, h₁⟩ := h.aux_decl_297 (auxDef_1875 (Matrix.fromRows g (0 : Matrix μ ι ℤ)))
  have hab' : ∀ j i, Matrix.fromRows g (0 : Matrix μ ι ℤ) j i ≠ 0 →
      Real.log |((Matrix.fromRows g (0 : Matrix μ ι ℤ) j i : ℤ) : ℝ)| ≤ a i - Sum.elim b a' j := by
    rintro (k | m) i hki
    · simpa using hab k i (by simpa using hki)
    · simp at hki
  obtain ⟨X', hX', h_step_51110⟩ := matrix_log_ne_zero_of_ennreal_lem (b := Sum.elim b a') (X := X) (y := y₁) (Fintype.card ι) ι rfl
    (Matrix.fromRows g (0 : Matrix μ ι ℤ)) (aux_decl_764 S (aux_decl_764 (⊥ : A.M.Sub κ) S')) a 0 hab' hlg
    (by rw [hA, matrix_eq_lem_195]; exact h₁)
  have hp := h_step_51110.aux_decl_290 (Equiv.sumAssoc ι κ μ).symm
  rw [aux_eq_lem_11392] at hp
  refine ⟨X', y₁, (add_le_add le_rfl h_step_13495).trans hX', ?_, ?_⟩
  · rw [← matrix_log_eq_lem_4 g (μ := μ)]
    exact hy₁
  · convert hp using 1
    · funext j
      rcases j with (i | k) | m <;> rfl
    · funext j
      rcases j with (i | k) | m <;> rfl

end AuxNs6649
end aux_sym_4249
