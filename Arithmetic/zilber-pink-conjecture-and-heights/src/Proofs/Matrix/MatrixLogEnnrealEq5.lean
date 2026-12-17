module
public import Proofs.General.EnnrealNnrealDefs2
public import Proofs.Measure.MeasureMatrixFilterDefs9

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.AuxNs5466
open aux_sym_279

variable {A : aux_sym_279} {ι κ μ ι' κ' : Type} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ι'] [Fintype κ']

theorem eq_of_matrix_lem_451 {q : ℤ} (hq : q ≠ 0) (g : Matrix κ ι ℤ) : matrixLogFinsetDef (q • g) = matrixLogFinsetDef g := by
  simp only [matrixLogFinsetDef, Matrix.smul_apply, smul_eq_mul, ne_eq, mul_eq_zero, hq, false_or]

theorem eq_of_matrix_lem_16 (g : Matrix κ ι ℤ) (f : κ' ≃ κ) : matrixLogFinsetDef (g.submatrix f id) = matrixLogFinsetDef g :=
  Fintype.sum_equiv f _ _ fun _ => rfl

theorem eq_of_matrix_lem_752 (g : Matrix κ ι ℤ) (g' : Matrix κ' ι ℤ) :
    matrixLogFinsetDef (Matrix.fromRows g g') = matrixLogFinsetDef g + matrixLogFinsetDef g' := by
  simp only [matrixLogFinsetDef, Fintype.sum_sum_type]
  rfl

private theorem finset_card_eq_lem_29 {p : ι ⊕ ι' → Prop} {q : ι → Prop} {dp : DecidablePred p} {dq : DecidablePred q}
    (hl : ∀ i, p (.inl i) ↔ q i) (hr : ∀ i, ¬ p (.inr i)) :
    (@Finset.filter _ p dp Finset.univ).card = (@Finset.filter _ q dq Finset.univ).card := by
  have e : @Finset.filter _ p dp Finset.univ = (@Finset.filter _ q dq Finset.univ).map Function.Embedding.inl := by
    ext j
    rcases j with i | i <;> simp [hl, hr]
  rw [e, Finset.card_map]

private theorem finset_card_eq_lem_27 {p : ι' ⊕ ι → Prop} {q : ι → Prop} {dp : DecidablePred p} {dq : DecidablePred q}
    (hl : ∀ i, ¬ p (.inl i)) (hr : ∀ i, p (.inr i) ↔ q i) :
    (@Finset.filter _ p dp Finset.univ).card = (@Finset.filter _ q dq Finset.univ).card := by
  have e : @Finset.filter _ p dp Finset.univ = (@Finset.filter _ q dq Finset.univ).map Function.Embedding.inr := by
    ext j
    rcases j with i | i <;> simp [hl, hr]
  rw [e, Finset.card_map]

theorem matrix_eq_lem_336 (g : Matrix κ ι ℤ) (g' : Matrix κ' ι' ℤ) :
    matrixLogFinsetDef (Matrix.fromBlocks g 0 0 g') = matrixLogFinsetDef g + matrixLogFinsetDef g' := by
  simp only [matrixLogFinsetDef, Fintype.sum_sum_type]
  congr 1 <;> refine Finset.sum_congr rfl fun k _ => ?_
  · exact congrArg (fun n : ℕ => Real.log (1 + (n : ℝ)))
      (finset_card_eq_lem_29 (fun i => by exact Iff.rfl) (fun i => by simp))
  · exact congrArg (fun n : ℕ => Real.log (1 + (n : ℝ)))
      (finset_card_eq_lem_27 (fun i => by simp) (fun i => by exact Iff.rfl))

theorem matrix_log_eq_lem_2 [DecidableEq ι] : matrixLogFinsetDef (1 : Matrix ι ι ℤ) = Fintype.card ι * Real.log 2 := by
  have e : ∀ k : ι, ({i | (1 : Matrix ι ι ℤ) k i ≠ 0} : Finset ι) = {k} := fun k => by
    ext i; simp [Matrix.one_apply, eq_comm]
  simp only [matrixLogFinsetDef, e, Finset.card_singleton, Nat.cast_one, one_add_one_eq_two, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]

theorem matrix_injective_lem_15 [DecidableEq ι] : Function.Injective (1 : Matrix ι ι ℤ).mulVec := fun x y h => by
  simpa only [Matrix.one_mulVec] using h

omit [Fintype κ] [Fintype κ'] in
private theorem matrix_injective_lem_22 {g : Matrix κ ι ℤ} (hg : Function.Injective g.mulVec) (f : κ' ≃ κ) :
    Function.Injective (g.submatrix f id).mulVec := fun x y h => hg <| funext fun k => by
  simpa [Matrix.mulVec, dotProduct] using congrFun h (f.symm k)

structure AuxNs207 (A : aux_sym_279) : Type 1 where
  {ι : Type}
  {κ₁ : Type}
  {κ₂ : Type}
  [fin : Fintype ι]
  [aux_sym_4056 : Fintype κ₁]
  [aux_sym_2722 : Fintype κ₂]
  S : A.M.Sub ι
  word : A.AuxNs457 S
  g : Matrix (κ₁ ⊕ κ₂) ι ℤ
  inj : Function.Injective g.mulVec
  R : ℕ
  one_le : 1 ≤ R
  bound : ∀ k i, (g k i).natAbs ≤ R
attribute [instance] AuxNs207.fin AuxNs207.aux_sym_4056 AuxNs207.aux_sym_2722

namespace AuxNs207
variable (p p' : AuxNs207 A)

theorem aux_lem_15226 : A.AuxNs457 (aux_sym_4418 p.g p.S) := of_matrix_lem_316 _ p.word
def auxDef_184 : AuxNs199 A := aux_sym_205 p.S p.word
def auxDef_179 : AuxNs199 A :=
  aux_sym_205 (aux_sym_8652 (aux_sym_4418 p.g p.S)) (of_matrix_lem_316 _ p.aux_lem_15226) + aux_sym_205 (flat (aux_sym_4418 p.g p.S)) (of_matrix_lem_107 _ p.aux_lem_15226)
def val : ℝ := A.aux_sym_358 p.g p.S + A.aux_sym_358 (aux_sym_2340 p.κ₁ p.κ₂) (aux_sym_4418 p.g p.S) - aux_sym_3844.aux_sym_6360 p.S * Real.log p.R - matrixLogFinsetDef p.g

def aux_sym_226 (q : ℕ) (hq : 1 ≤ q) : AuxNs207 A where
  S := p.S
  word := p.word
  g := (q : ℤ) • p.g
  inj x y h := p.inj <| smul_right_injective _ (show (q : ℤ) ≠ 0 by omega) <| by
    simpa only [Matrix.smul_mulVec] using h
  R := q * p.R
  one_le := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by have := p.one_le; omega))
  bound k i := by
    simpa only [Matrix.smul_apply, smul_eq_mul, Int.natAbs_mul, Int.natAbs_natCast] using
      Nat.mul_le_mul_left q (p.bound k i)

private theorem aux_eq_lem_14760 {X : A.M.Sub (p.κ₁ ⊕ p.κ₂)} (e : aux_sym_4418 p.g p.S = X) (h : A.AuxNs457 X) :
    p.auxDef_179 = aux_sym_205 (aux_sym_8652 X) (of_matrix_lem_316 _ h) + aux_sym_205 (flat X) (of_matrix_lem_107 _ h) := by
  subst e; rfl

theorem aux_eq_lem_4117 (q : ℕ) (hq : 1 ≤ q) : (p.aux_sym_226 q hq).auxDef_179 = p.auxDef_179 :=
  ((p.aux_sym_226 q hq).aux_eq_lem_14760 (eq_of_matrix_lem_485 (show (q : ℤ) ≠ 0 by omega) p.g p.S) p.aux_lem_15226).trans rfl

theorem aux_eq_lem_4565 (q : ℕ) (hq : 1 ≤ q) : (p.aux_sym_226 q hq).val = p.val := by
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  have hR : (p.R : ℝ) ≠ 0 := by exact_mod_cast (show p.R ≠ 0 by have := p.one_le; omega)
  show A.aux_sym_358 ((q : ℤ) • p.g) p.S + A.aux_sym_358 (aux_sym_2340 p.κ₁ p.κ₂) (aux_sym_4418 ((q : ℤ) • p.g) p.S) -
      aux_sym_3844.aux_sym_6360 p.S * Real.log ((q * p.R : ℕ) : ℝ) - matrixLogFinsetDef ((q : ℤ) • p.g) = p.val
  rw [log_eq_of_matrix_lem hq p.inj p.word, eq_of_matrix_lem_485 (show (q : ℤ) ≠ 0 by omega), eq_of_matrix_lem_451 (show (q : ℤ) ≠ 0 by omega),
    Nat.cast_mul, Real.log_mul hq' hR, val]
  ring

abbrev aux_sym_6674 : (p.κ₁ ⊕ p.κ₂) ⊕ p'.κ₁ ⊕ p'.κ₂ ≃ (p.κ₁ ⊕ p'.κ₁) ⊕ p.κ₂ ⊕ p'.κ₂ := .sumSumSumComm _ _ _ _

theorem aux_lem_18421 : Function.Injective ((Matrix.fromBlocks p.g 0 0 p'.g).submatrix (p.aux_sym_6674 p').symm id).mulVec := by
  intro x y h
  have h₁ := matrix_injective_lem_22 (g := Matrix.fromBlocks p.g 0 0 p'.g) (fun x y h => ?_) (p.aux_sym_6674 p').symm h
  · exact h₁
  rw [Matrix.fromBlocks_mulVec, Matrix.fromBlocks_mulVec] at h
  simp only [Matrix.zero_mulVec, Matrix.zero_mulVec, add_zero, zero_add] at h
  have l : x ∘ Sum.inl = y ∘ Sum.inl := p.inj (funext fun k => congrFun h (Sum.inl k))
  have r : x ∘ Sum.inr = y ∘ Sum.inr := p'.inj (funext fun k => congrFun h (Sum.inr k))
  funext j
  cases j with
  | inl i => exact congrFun l i
  | inr i => exact congrFun r i

def add (h : p'.R = p.R) : AuxNs207 A where
  S := aux_decl_764 p.S p'.S
  word := aux_lem_33532 p.word p'.word
  g := (Matrix.fromBlocks p.g 0 0 p'.g).submatrix (p.aux_sym_6674 p').symm id
  inj := p.aux_lem_18421 p'
  R := p.R
  one_le := p.one_le
  bound k i := by
    simp only [Matrix.submatrix_apply, id]
    generalize (p.aux_sym_6674 p').symm k = k'
    rcases k' with k' | k' <;> rcases i with i | i
    · exact p.bound k' i
    · simp
    · simp
    · exact h ▸ p'.bound k' i

theorem aux_eq_lem_16578 (h : p'.R = p.R) :
    aux_sym_4418 (p.add p' h).g (p.add p' h).S = aux_decl_290 (p.aux_sym_6674 p') (aux_decl_764 (aux_sym_4418 p.g p.S) (aux_sym_4418 p'.g p'.S)) := by
  show aux_sym_4418 ((Matrix.fromBlocks p.g 0 0 p'.g).submatrix (p.aux_sym_6674 p').symm id) (aux_decl_764 p.S p'.S) = _
  rw [eq_of_matrix_lem_444, matrix_eq_lem_195]

theorem aux_eq_lem_11336 (h : p'.R = p.R) : (p.add p' h).auxDef_179 = p.auxDef_179 + p'.auxDef_179 := by
  have e₁ : aux_sym_8652 (aux_sym_4418 (p.add p' h).g (p.add p' h).S) = aux_decl_764 (aux_sym_8652 (aux_sym_4418 p.g p.S)) (aux_sym_8652 (aux_sym_4418 p'.g p'.S)) :=
    (congrArg aux_sym_8652 (p.aux_eq_lem_16578 p' h)).trans (aux_eq_lem_9592 _ _)
  have e₂ : flat (aux_sym_4418 (p.add p' h).g (p.add p' h).S) = aux_decl_764 (flat (aux_sym_4418 p.g p.S)) (flat (aux_sym_4418 p'.g p'.S)) :=
    (congrArg flat (p.aux_eq_lem_16578 p' h)).trans (aux_eq_lem_10357 _ _)
  calc (p.add p' h).auxDef_179
      = aux_sym_205 (aux_decl_764 (aux_sym_8652 (aux_sym_4418 p.g p.S)) (aux_sym_8652 (aux_sym_4418 p'.g p'.S)))
          (aux_lem_33532 (of_matrix_lem_316 _ p.aux_lem_15226) (of_matrix_lem_316 _ p'.aux_lem_15226)) +
        aux_sym_205 (aux_decl_764 (flat (aux_sym_4418 p.g p.S)) (flat (aux_sym_4418 p'.g p'.S)))
          (aux_lem_33532 (of_matrix_lem_107 _ p.aux_lem_15226) (of_matrix_lem_107 _ p'.aux_lem_15226)) :=
        congrArg₂ (· + ·) (aux_eq_lem_16480 e₁ _ _) (aux_eq_lem_16480 e₂ _ _)
    _ = p.auxDef_179 + p'.auxDef_179 := by
        rw [aux_eq_lem_9884 (of_matrix_lem_316 _ p.aux_lem_15226) (of_matrix_lem_316 _ p'.aux_lem_15226),
          aux_eq_lem_9884 (of_matrix_lem_107 _ p.aux_lem_15226) (of_matrix_lem_107 _ p'.aux_lem_15226)]
        exact add_add_add_comm _ _ _ _

theorem matrix_lem_16 : aux_sym_2340 (p.κ₁ ⊕ p'.κ₁) (p.κ₂ ⊕ p'.κ₂) =
    (Matrix.fromBlocks (aux_sym_2340 p.κ₁ p.κ₂) 0 0 (aux_sym_2340 p'.κ₁ p'.κ₂)).submatrix (Equiv.refl _).symm (p.aux_sym_6674 p').symm := by
  ext i j
  rcases i with i | i <;> rcases j with (j | j) | (j | j) <;>
    simp [aux_sym_2340, Equiv.sumSumSumComm, Matrix.fromBlocks] <;> split_ifs <;> simp_all

theorem aux_lem_530 (h : p'.R = p.R) : (p.add p' h).val = p.val + p'.val := by
  have t₁ : A.aux_sym_358 (p.add p' h).g (p.add p' h).S = A.aux_sym_358 p.g p.S + A.aux_sym_358 p'.g p'.S := by
    have e := eq_of_matrix_lem_182 (Equiv.refl _) (p.aux_sym_6674 p') (Matrix.fromBlocks p.g 0 0 p'.g) (aux_decl_764 p.S p'.S)
    rw [aux_eq_lem_1975, matrix_eq_lem_49 _ _ p.word p'.word] at e
    exact e
  have t₂ : A.aux_sym_358 (aux_sym_2340 (p.add p' h).κ₁ (p.add p' h).κ₂) (aux_sym_4418 (p.add p' h).g (p.add p' h).S) =
      A.aux_sym_358 (aux_sym_2340 p.κ₁ p.κ₂) (aux_sym_4418 p.g p.S) + A.aux_sym_358 (aux_sym_2340 p'.κ₁ p'.κ₂) (aux_sym_4418 p'.g p'.S) := by
    have e := eq_of_matrix_lem_182 (p.aux_sym_6674 p') (Equiv.refl _)
      (Matrix.fromBlocks (aux_sym_2340 p.κ₁ p.κ₂) 0 0 (aux_sym_2340 p'.κ₁ p'.κ₂)) (aux_decl_764 (aux_sym_4418 p.g p.S) (aux_sym_4418 p'.g p'.S))
    rw [matrix_eq_lem_49 _ _ p.aux_lem_15226 p'.aux_lem_15226, ← matrix_lem_16, ← aux_eq_lem_16578 p p' h] at e
    exact e
  have l : aux_sym_3844.aux_sym_6360 (p.add p' h).S = aux_sym_3844.aux_sym_6360 p.S + aux_sym_3844.aux_sym_6360 p'.S := aux_sym_3844.aux_eq_lem_431 p.S p'.S
  have m : matrixLogFinsetDef (p.add p' h).g = matrixLogFinsetDef p.g + matrixLogFinsetDef p'.g :=
    (eq_of_matrix_lem_16 _ (p.aux_sym_6674 p').symm).trans (matrix_eq_lem_336 _ _)
  have r : ((p.add p' h).R : ℝ) = p.R := rfl
  simp only [val, t₁, t₂, l, m, r, h]
  ring

end AuxNs207

def AuxNs231 (a b : AuxNs199 A) (v : ℝ) : Prop := ∃ p : AuxNs207 A, p.auxDef_184 = a ∧ p.auxDef_179 = b ∧ v ≤ p.val

theorem AuxNs231.mono {a b : AuxNs199 A} {v v' : ℝ} (h : AuxNs231 a b v) (aux_sym_6589 : v' ≤ v) : AuxNs231 a b v' :=
  let ⟨p, h₁, h₂, h₃⟩ := h
  ⟨p, h₁, h₂, aux_sym_6589.trans h₃⟩

theorem AuxNs231.add {a b a' b' : AuxNs199 A} {v v' : ℝ} (h : AuxNs231 a b v) (h' : AuxNs231 a' b' v') : AuxNs231 (a + a') (b + b') (v + v') := by
  obtain ⟨p, rfl, rfl, aux_sym_6589⟩ := h
  obtain ⟨p', rfl, rfl, hv'⟩ := h'
  have hR : (p'.aux_sym_226 p.R p.one_le).R = (p.aux_sym_226 p'.R p'.one_le).R := Nat.mul_comm _ _
  refine ⟨(p.aux_sym_226 p'.R p'.one_le).add (p'.aux_sym_226 p.R p.one_le) hR, ?_, ?_, ?_⟩
  · exact aux_eq_lem_9884 p.word p'.word _
  · rw [AuxNs207.aux_eq_lem_11336, AuxNs207.aux_eq_lem_4117, AuxNs207.aux_eq_lem_4117]
  · rw [AuxNs207.aux_lem_530, AuxNs207.aux_eq_lem_4565, AuxNs207.aux_eq_lem_4565]
    linarith

private theorem log_eq_lem_87 (n : ℕ) : Real.log ((max 1 n : ℕ) : ℝ) = Real.log n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [max_eq_right hn]

theorem AuxNs231.aux_sym_4418 {g : Matrix κ ι ℤ} (hg : Function.Injective g.mulVec) {S : A.M.Sub ι} (h : A.AuxNs457 S) :
    AuxNs231 (aux_sym_205 S h) (aux_sym_205 (aux_sym_279.aux_sym_4418 g S) (of_matrix_lem_316 _ h)) (A.aux_sym_358 g S - aux_sym_3844.aux_sym_6360 S * Real.log (aux_sym_109 g) - matrixLogFinsetDef g) := by
  let f : κ ⊕ Empty ≃ κ := Equiv.sumEmpty κ Empty
  let p : AuxNs207 A :=
    { S := S
      word := h
      g := g.submatrix f id
      inj := matrix_injective_lem_22 hg f
      R := max 1 (aux_sym_109 g)
      one_le := le_max_left _ _
      bound := fun k i => le_max_of_le_right
        (Finset.le_sup (f := fun q : κ × ι => (g q.1 q.2).natAbs) (Finset.mem_univ (f k, i))) }
  have hI : aux_sym_279.aux_sym_4418 p.g p.S = aux_decl_290 f.symm (aux_sym_279.aux_sym_4418 g S) := eq_of_matrix_lem_444 g f.symm S
  have e₁ : aux_sym_8652 (aux_sym_279.aux_sym_4418 p.g p.S) = aux_sym_279.aux_sym_4418 g S := by
    rw [hI]
    refine aux_eq_lem_3783 fun y => ?_
    rw [aux_iff_lem_293]
    constructor
    · rintro ⟨z, hz⟩
      exact (aux_iff_lem_1709.1 hz : _)
    · intro hy
      exact ⟨isEmptyElim, aux_iff_lem_1709.2 hy⟩
  refine ⟨p, rfl, ?_, ?_⟩
  · show aux_sym_205 (aux_sym_8652 (aux_sym_279.aux_sym_4418 p.g p.S)) _ + aux_sym_205 (flat (aux_sym_279.aux_sym_4418 p.g p.S)) _ = _
    rw [aux_eq_zero_lem_1107 (of_matrix_lem_107 _ p.aux_lem_15226), add_zero, aux_eq_lem_16480 e₁ _ (of_matrix_lem_316 _ h)]
  · have t : A.aux_sym_358 p.g p.S = A.aux_sym_358 g S := by
      have e := eq_of_matrix_lem_182 (Equiv.refl ι) f.symm g S
      rw [aux_eq_lem_1975] at e
      exact e
    have hn : 0 ≤ A.aux_sym_358 (aux_sym_2340 κ Empty) (aux_sym_279.aux_sym_4418 p.g p.S) := aux_le_lem_8962 _ p.aux_lem_15226
    show _ ≤ A.aux_sym_358 p.g p.S + A.aux_sym_358 (aux_sym_2340 κ Empty) (aux_sym_279.aux_sym_4418 p.g p.S) - aux_sym_3844.aux_sym_6360 S * Real.log ((max 1 (aux_sym_109 g) : ℕ) : ℝ) -
      matrixLogFinsetDef (g.submatrix f id)
    rw [t, log_eq_lem_87, eq_of_matrix_lem_16]
    linarith

theorem AuxNs231.aux_sym_23 {S : A.M.Sub (ι ⊕ κ)} (h : A.AuxNs457 S) :
    AuxNs231 (aux_sym_205 S h) (aux_sym_205 (flat S) (of_matrix_lem_107 _ h) + aux_sym_205 (aux_sym_8652 S) (of_matrix_lem_316 _ h))
      (A.aux_sym_358 (aux_sym_2340 ι κ) S - Fintype.card (ι ⊕ κ) * Real.log 2) := by
  classical
  let p : AuxNs207 A :=
    { S := S
      word := h
      g := (1 : Matrix (ι ⊕ κ) (ι ⊕ κ) ℤ)
      inj := matrix_injective_lem_15
      R := 1
      one_le := le_rfl
      bound := fun k i => by
        rw [Matrix.one_apply]
        split_ifs <;> simp }
  have e : aux_sym_279.aux_sym_4418 p.g p.S = S := aux_eq_lem_16298 S
  refine ⟨p, rfl, ?_, ?_⟩
  · rw [p.aux_eq_lem_14760 e h]
    exact add_comm _ _
  · have t := aux_le_lem_8962 (1 : Matrix (ι ⊕ κ) (ι ⊕ κ) ℤ) h
    show _ ≤ A.aux_sym_358 (1 : Matrix (ι ⊕ κ) (ι ⊕ κ) ℤ) S + A.aux_sym_358 (aux_sym_2340 ι κ) (aux_sym_279.aux_sym_4418 p.g p.S) -
      aux_sym_3844.aux_sym_6360 S * Real.log ((1 : ℕ) : ℝ) - matrixLogFinsetDef (1 : Matrix (ι ⊕ κ) (ι ⊕ κ) ℤ)
    rw [e, matrix_log_eq_lem_2, Nat.cast_one, Real.log_one, mul_zero, sub_zero]
    linarith

theorem AuxNs231.aux_sym_169 (c : AuxNs199 A) : ∃ w, AuxNs231 c c w := by
  classical
  induction c using AuxNs199.aux_sym_294 with
  | h ι S h =>
    have o := AuxNs231.aux_sym_4418 (matrix_injective_lem_15 (ι := ι)) h
    rw [aux_eq_lem_16480 (aux_eq_lem_16298 S) _ h] at o
    exact ⟨_, o⟩

theorem AuxNs231.aux_sym_256 : AuxNs231 (0 : AuxNs199 A) 0 0 := by
  have o := AuxNs231.aux_sym_4418 (g := (0 : Matrix Empty Empty ℤ)) (fun x y _ => Subsingleton.elim x y) (aux_sym_9692 (A := A))
  rw [aux_eq_zero_lem_1107 (of_matrix_lem_316 _ aux_sym_9692)] at o
  refine o.mono ?_
  have t := aux_le_lem_8962 (0 : Matrix Empty Empty ℤ) (aux_sym_9692 (A := A))
  simp only [aux_sym_109, matrixLogFinsetDef, Finset.univ_eq_empty, Finset.sup_empty, Finset.sum_empty, Nat.bot_eq_zero,
    Nat.cast_zero, Real.log_zero, mul_zero, sub_zero]
  exact t

theorem AuxNs231.aux_lem_143 {a b : AuxNs199 A} {v : ℝ} (h : AuxNs231 a b v) (n : ℕ) : AuxNs231 (n • a) (n • b) (n * v) := by
  induction n with
  | zero => simpa using (AuxNs231.aux_sym_256 : AuxNs231 (0 : AuxNs199 A) 0 0)
  | succ n ih =>
    rw [succ_nsmul, succ_nsmul]
    exact (ih.add h).mono (by push_cast; linarith)

end aux_sym_4249.AuxNs5466
