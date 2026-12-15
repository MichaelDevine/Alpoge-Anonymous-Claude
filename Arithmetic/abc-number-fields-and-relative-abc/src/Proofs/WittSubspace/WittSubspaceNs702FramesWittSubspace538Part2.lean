import Proofs.WittSubspace.WittSubspaceNs702MatrixZmod6Part2

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs702
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs1650 Arithmetic2.AllDegreesForm
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6 IsSubmoduleIffPred42 MatrixLinearNs806 convexMeasureDef_40 primeZmodDef_40 ConvexMeasureNs90 Core)

namespace WittSubspaceFramesNs

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : primeZmodDef_40 p} {n : ℕ}

def wittSubspaceDef_538 {ρ : Type} (j : Fin n) (c : ρ → ℝ≥0) : ρ × Fin n → ℝ≥0 :=
  fun q => if q.2 = j then c q.1 else 0

theorem sum_lt_lem_140 {ρ : Type} (j : Fin n) (t : ℝ≥0) (c : ρ → ℝ≥0) : wittSubspaceDef_538 j (t • c) =
    t • wittSubspaceDef_538 j c := by
  funext q
  simp only [wittSubspaceDef_538, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> simp

theorem sum_eq_lem_750 {ρ : Type} [Fintype ρ] [DecidableEq ρ] (κ : ℝ) (j : Fin n) (c d : ρ → ℝ≥0) :
    ∑ x, ∑ y, (wittSubspaceDef_538 j c x : ℝ) * Heights.matrixMatrixDef_4 ρ n κ x y * wittSubspaceDef_538 j d y =
      ((j : ℕ) + 1) * κ * ∑ r, (c r : ℝ) * d r := by
  rw [Finset.mul_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_eq_single j (fun j' _ h => by simp [wittSubspaceDef_538, h]) (by simp), Fintype.sum_prod_type,
    Finset.sum_eq_single r (fun r' _ h => by simp [Heights.matrixMatrixDef_4, Ne.symm h]) (by simp),
    Finset.sum_eq_single j (fun j' _ h => by simp [wittSubspaceDef_538, h]) (by simp)]
  simp [wittSubspaceDef_538, Heights.matrixMatrixDef_4]
  ring

omit [Fact p.Prime] in
theorem witt_subspace_eq_of_zmod_lem_32 {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (Z : A → towerBound → ZMod (p ^ n)) (V : B → towerBound → ZMod (p ^ n))
    (hU : MatrixLinearNs1134 fun ω α => Sum.elim Z V α ω) : MatrixLinearNs1134 fun ω α => Z α ω := by
  let f : (A ⊕ B → ZMod (p ^ n)) →+ (A → ZMod (p ^ n)) :=
    { toFun := fun g a => g (Sum.inl a), map_zero' := rfl, map_add' := fun _ _ => rfl }
  exact hU.comp (MatrixLinearNs370.convex_measure_prop_of_surj_lem_8 f fun g => ⟨Sum.elim g 0, rfl⟩)

omit [NeZero p] in
theorem witt_subspace_prop_of_matrix_prime_lem {A σ : Type} [Fintype σ] [DecidableEq σ] {w : Matrix σ A (WittSubspaceNs46 p)}
    {α γ : σ}
    (hαγ : α ≠ γ) (s : WittSubspaceNs46 p) (hw : IsFrame w) : IsFrame (w.updateRow α (w α + s • w γ)) := by
  rw [IsFrame, Fintype.linearIndependent_iff] at hw ⊢
  intro g hg
  have row : ∀ x l, ((w.updateRow α (w α + s • w γ)) x l).coeff 0 =
      (w x l).coeff 0 + if x = α then s.coeff 0 * (w γ l).coeff 0 else 0 := fun x l => by
    by_cases hx : x = α
    · subst hx
      simp [WittVector.add_coeff_zero, WittVector.mul_coeff_zero]
    · simp [hx]
  have key := hw (g + Pi.single γ (g α * s.coeff 0)) (by
    rw [← hg]
    funext l
    simp only [row, Finset.sum_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, add_mul, mul_add,
      Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
          Pi.single_apply,
      ite_mul, zero_mul]
    ring)
  have hα : g α = 0 := by simpa [Pi.single_apply, hαγ] using key α
  intro x
  by_cases hx : x = γ
  · subst hx
    simpa [hα] using key x
  · simpa [Pi.single_apply, hx] using key x

variable {ζ : SchemesCurvesNs758 W n} {ξ : MatrixZmodStruct10 W n} {κ : ℝ}

theorem abelian_heights_eq_zero_lem_126 (hξ : MatrixSumZmodStruct8 ζ ξ κ) {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ]
    (Z : A → towerBound → ZMod (p ^ n)) (w : Matrix σ A (WittSubspaceNs46 p)) (hU : MatrixLinearNs1134 fun ω α => Z α ω)
    (hw : IsFrame w) :
    ξ Z w 0 = 0 := by
  simpa using hξ.smul Z w 0 0 hU hw

theorem sum_mem_of_matrix_zmod_lem_20 (hξ : MatrixSumZmodStruct8 ζ ξ κ) {A σ ι : Type} [Fintype A] [DecidableEq A] [Fintype σ]
    (Z : A → towerBound → ZMod (p ^ n)) (w : Matrix σ A (WittSubspaceNs46 p)) (hU : MatrixLinearNs1134 fun ω α => Z α ω)
    (hw : IsFrame w)
    (s : Finset ι) (g : ι → σ × Fin n → ℝ≥0) :
    MatrixLinearNs370.core_arithmetic_prop_lem_1546 s (fun x => ξ Z w (g x)) = ξ Z w (∑ x ∈ s, g x) := by
  have key : ∀ l : List ι, (l.map fun x => ξ Z w (g x)).foldr (· ⊞₂ ·) 0 = ξ Z w (l.map g).sum := by
    intro l
    induction l with
    | nil => exact (abelian_heights_eq_zero_lem_126 hξ Z w hU hw).symm
    | cons x l ih => rw [List.map_cons, List.foldr_cons, ih, List.map_cons, List.sum_cons,
                       hξ.add Z w _ _ hU hw]
  rw [MatrixLinearNs370.core_arithmetic_prop_lem_1546, key, Finset.sum_map_toList]

theorem witt_subspace_eq_of_matrix_zmod_lem_6 (hξ : MatrixSumZmodStruct8 ζ ξ κ) {A ρ : Type} [Fintype A] [DecidableEq A] [Fintype ρ]
    [DecidableEq ρ]
    (Z : A → towerBound → ZMod (p ^ n)) (M : Matrix ρ A (WittSubspaceNs46 p)) (hU : MatrixLinearNs1134 fun ω α => Z α ω)
    (hM : IsFrame M) (j : Fin n)
    (r : ρ) {v : A → WittSubspaceNs46 p} (core_arithmetic_eq_lem_15176 : M r = v) :
    ξ Z M (wittSubspaceDef_538 j (Pi.single r 1)) = ξ Z (matrixDef_364 v) (Pi.single ((), j) 1) := by
  rw [hξ.sub Z M ⟨fun _ : Unit => r, fun _ _ _ => rfl⟩ _ hU hM ?_]
  · subst core_arithmetic_eq_lem_15176
    congr 1
    funext q
    obtain ⟨⟨⟩, j'⟩ := q
    show wittSubspaceDef_538 j (Pi.single r 1) (r, j') =
        (Pi.single ((), j) (1 : ℝ≥0) : Unit × Fin n → ℝ≥0) ((), j')
    simp [wittSubspaceDef_538, Pi.single_apply]
  · rintro ⟨r', j'⟩ hr
    have : r' ≠ r := fun h => hr ⟨(), h.symm⟩
    simp [wittSubspaceDef_538, this]

theorem matrix_eq_of_zmod_lem_10 (hξ : MatrixSumZmodStruct8 ζ ξ κ) {A B σ : Type} [Fintype A] [DecidableEq A] [Fintype B]
    [DecidableEq B]
    [Fintype σ] (Z : A → towerBound → ZMod (p ^ n)) (V : B → towerBound → ZMod (p ^ n)) (w : Matrix σ A (WittSubspaceNs46 p))
    (a : σ × Fin n → ℝ≥0) (hU : MatrixLinearNs1134 fun ω α => Sum.elim Z V α ω) (hw : IsFrame w) :
    ξ Z w a = ξ (Sum.elim Z V) (Matrix.of fun s => Sum.elim (w s) 0) a := by
  let P : Matrix A (A ⊕ B) ℤ := Matrix.of fun α β => if β = Sum.inl α then 1 else 0
  have e : ∀ α ω, ∑ β, (P α β : ZMod (p ^ n)) * Sum.elim Z V β ω = Z α ω := fun α ω => by
    simp [P]
  have h := hξ.pull (Sum.elim Z V) P w a hU (by simp only [e]; exact witt_subspace_eq_of_zmod_lem_32 Z V hU) hw
  simp only [e] at h
  rw [h]
  congr 1
  ext s β
  cases β <;> simp [P, Matrix.mul_apply]

theorem sum_mem_of_matrix_zmod_lem_12 (hξ : MatrixSumZmodStruct8 ζ ξ κ) {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ]
    [DecidableEq σ]
    (Z : A → towerBound → ZMod (p ^ n)) (w : Matrix σ A (WittSubspaceNs46 p)) (a : σ × Fin n → ℝ≥0) (α : σ)
    (χ : σ → WittSubspaceNs46 p)
    (hU : MatrixLinearNs1134 fun ω α => Z α ω) (hw : IsFrame w)
    (h_step_hyp_24042 : ∀ γ m, core_arithmetic_eq_of_matrix_lem_476 (fun j => a (α, j)) m ≤ core_arithmetic_eq_of_matrix_lem_476 (fun j => a (γ, j)) m) (s : Finset σ)
    (hs : α ∉ s) :
    IsFrame (w.updateRow α (w α + ∑ γ ∈ s, χ γ • w γ)) ∧
      ξ Z (w.updateRow α (w α + ∑ γ ∈ s, χ γ • w γ)) a = ξ Z w a := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, add_zero, Matrix.updateRow_eq_self]
    exact ⟨hw, rfl⟩
  | @insert γ s hγ ih =>
    have coeff_ne_zero_of_val_lem : α ≠ γ := fun h => hs (h ▸ Finset.mem_insert_self _ _)
    obtain ⟨hf, he⟩ := ih fun h => hs (Finset.mem_insert_of_mem h)
    have eq : w.updateRow α (w α + ∑ x ∈ insert γ s, χ x • w x) =
        (w.updateRow α (w α + ∑ x ∈ s, χ x • w x)).updateRow α
          ((w.updateRow α (w α + ∑ x ∈ s, χ x • w x)) α +
            ((p : WittSubspaceNs46 p) ^ 0 * χ γ) • (w.updateRow α (w α + ∑ x ∈ s, χ x • w x)) γ) := by
      ext r x
      by_cases hr : r = α
      · subst hr
        simp [Finset.sum_insert hγ, Matrix.updateRow_ne coeff_ne_zero_of_val_lem.symm, Finset.sum_apply]
        ring_nf
      · simp [Matrix.updateRow_ne hr]
    rw [eq]
    refine ⟨?_, (hξ.wittSubspaceDef_454 Z _ a α γ 0 (χ γ) coeff_ne_zero_of_val_lem hU hf fun m => by simpa using h_step_hyp_24042 γ m).trans he⟩
    simpa using witt_subspace_prop_of_matrix_prime_lem coeff_ne_zero_of_val_lem (χ γ) hf

def wittSubspaceDef_1060 {A N L : Type} [DecidableEq N] (i : N) : A ⊕ N × L → WittSubspaceNs46 p :=
  Sum.elim 0 fun q => if q.1 = i then 1 else 0

def absDef_2 {A N L : Type} [DecidableEq A] [DecidableEq N] [DecidableEq L] (k : L → A) (c : L → ℕ)
    (t : L → AlgClosureLoc6 p)
    (i : N) (l : L) : A ⊕ N × L → WittSubspaceNs46 p :=
  Sum.elim (Pi.single (k l) ((p : WittSubspaceNs46 p) ^ c l * WittVector.teichmuller p (t l)))
      (Pi.single (i, l) 1)

section Frames

variable {A : Type} [DecidableEq A] {L : ℕ} (k : Fin (L + 1) → A) (c : Fin (L + 1) → ℕ)
  (t : Fin (L + 1) → AlgClosureLoc6 p)

def matrixDef_660 (N : ℕ) : Matrix (Option (Fin (N + 1) × Fin (L + 1))) (A ⊕ Fin (N + 1) × Fin (L + 1))
    (WittSubspaceNs46 p) :=
  Matrix.of fun r => r.elim (Sum.elim (wittTeichmullerSumDef k c t) 0) fun q =>
    if q.2 = Fin.last L then wittSubspaceDef_1060 q.1 else absDef_2 k c t q.1 q.2

def IsCoreArithmeticExistsPred22 {N : ℕ} (i : Fin (N + 1)) (r : Option (Fin (L + 1))) :
    Option (Fin (N + 1) × Fin (L + 1)) :=
  r.elim (some (i, Fin.last L)) fun l => if l = Fin.last L then none else some (i, l)

omit [Fact p.Prime] [NeZero p] in
theorem matrix_inj_abs_lt_lem_2 {N : ℕ} (i : Fin (N + 1)) : Function.Injective (IsCoreArithmeticExistsPred22 (L := L) i) := by
  rintro (_ | l) (_ | l') h
  · rfl
  · simp only [IsCoreArithmeticExistsPred22, Option.elim] at h
    split_ifs at h with h1
    simp_all
  · simp only [IsCoreArithmeticExistsPred22, Option.elim] at h
    split_ifs at h with h1
    simp_all
  · simp only [IsCoreArithmeticExistsPred22, Option.elim] at h
    split_ifs at h with h1 h2 <;> simp_all

def matrixDef_58 {N : ℕ} (i : Fin (N + 1)) :
    Matrix (Option (Fin (L + 1))) (A ⊕ Fin (N + 1) × Fin (L + 1)) (WittSubspaceNs46 p) :=
  Matrix.of fun r => r.elim (wittSubspaceDef_1060 i) fun l => if l =
      Fin.last L then Sum.elim (wittTeichmullerSumDef k c t) 0 else absDef_2 k c t i l

def matrixDef_266 {N : ℕ} (i : Fin (N + 1)) :
    Matrix (Option (Fin (L + 1))) (A ⊕ Fin (N + 1) × Fin (L + 1)) (WittSubspaceNs46 p) :=
  Matrix.of fun r => r.elim (wittSubspaceDef_1060 i) (absDef_2 k c t i)

def polynomial_rings_le_lem_1496 (r : Option (Fin (L + 1))) : WittSubspaceNs46 p :=
  r.elim 1 fun l => if l = Fin.last L then 0 else -1

omit [NeZero p] in
theorem abs_sum_lt_lem_6 {N : ℕ} (i : Fin (N + 1)) : matrixDef_58 k c t i =
    (matrixDef_660 k c t N).submatrix (IsCoreArithmeticExistsPred22 i) id := by
  ext r x : 2
  rcases r with _ | l
  · simp [matrixDef_58, matrixDef_660, IsCoreArithmeticExistsPred22]
  · by_cases hl : l = Fin.last L <;> simp [matrixDef_58, matrixDef_660, IsCoreArithmeticExistsPred22, hl]

omit [NeZero p] in
theorem sum_mem_lem_2084 {N : ℕ} (i : Fin (N + 1)) : matrixDef_266 k c t i =
    (matrixDef_58 k c t i).updateRow (some (Fin.last L))
    (matrixDef_58 k c t i (some (Fin.last L)) +
      ∑ γ ∈ Finset.univ.erase (some (Fin.last L)),
          (polynomial_rings_le_lem_1496 γ : WittSubspaceNs46 p) • matrixDef_58 k c t i γ) := by
  rw [Finset.sum_erase _ (by simp [polynomial_rings_le_lem_1496])]
  have coeff_ne_zero_of_val_lem : ∀ m : Fin L, Fin.last L ≠ m.castSucc := fun m => (Fin.castSucc_ne_last m).symm
  ext r x : 2
  rcases r with _ | l
  · simp [matrixDef_266, matrixDef_58, Matrix.updateRow_apply]
  · by_cases hl : l = Fin.last L
    · subst hl
      rcases x with a | ⟨i', l'⟩
      · simp [matrixDef_266, matrixDef_58, polynomial_rings_le_lem_1496, absDef_2, wittSubspaceDef_1060, wittTeichmullerSumDef, Fintype.sum_option,
            Finset.sum_apply,
          Fin.sum_univ_castSucc]
      · simp [matrixDef_266, matrixDef_58, polynomial_rings_le_lem_1496, absDef_2, wittSubspaceDef_1060, Fintype.sum_option, Finset.sum_apply,
          Fin.sum_univ_castSucc, Pi.single_apply]
        by_cases hi : i' = i
        · subst hi
          induction l' using Fin.lastCases with
          | last => simp [coeff_ne_zero_of_val_lem]
          | cast m => simp [Fin.castSucc_inj, Finset.filter_eq, Fin.castSucc_ne_last]
        · simp [hi]
    · simp [matrixDef_266, matrixDef_58, hl, Matrix.updateRow_apply]

omit [NeZero p] in
theorem abs_ne_lem_2 (N : ℕ) (hw : IsFrame (matrixDef_364 (wittTeichmullerSumDef k c t))) :
    IsFrame (matrixDef_660 k c t N) := by
  have hw0 := LinearIndependent.ne_zero () hw
  unfold IsFrame
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have ev : ∀ x, ∑ r, g r * (matrixDef_660 k c t N r x).coeff 0 = 0 := fun x => by
    simpa [Finset.sum_apply] using congrFun hg x
  have h_closed_hyp_32 : ∀ i, g (some (i, Fin.last L)) = 0 := fun i => by
    have := ev (Sum.inr (i, Fin.last L))
    rw [Fintype.sum_eq_single (some (i, Fin.last L))] at this
    · simpa [matrixDef_660, wittSubspaceDef_1060] using this
    · rintro (_ | ⟨i', l'⟩) hr
      · simp [matrixDef_660]
      · by_cases hl : l' = Fin.last L
        · subst hl
          have hi : i' ≠ i := fun h => hr (h ▸ rfl)
          simp [matrixDef_660, wittSubspaceDef_1060, Ne.symm hi]
        · simp [matrixDef_660, absDef_2, hl]
  have h_not_hyp_146 : ∀ i (m : Fin L), g (some (i, m.castSucc)) = 0 := fun i m => by
    have := ev (Sum.inr (i, m.castSucc))
    rw [Fintype.sum_eq_single (some (i, m.castSucc))] at this
    · simpa [matrixDef_660, absDef_2, Fin.castSucc_ne_last] using this
    · rintro (_ | ⟨i', l'⟩) hr
      · simp [matrixDef_660]
      · by_cases hl : l' = Fin.last L
        · subst hl
          by_cases hi : i' = i
          · subst hi
            simp [h_closed_hyp_32]
          · simp [matrixDef_660, wittSubspaceDef_1060, Ne.symm hi]
        · have hq : (i, m.castSucc) ≠ (i', l') := fun h => hr (h ▸ rfl)
          simp [matrixDef_660, absDef_2, hl, Pi.single_eq_of_ne hq]
  have hsome : ∀ q, g (some q) = 0 := by
    rintro ⟨i, l⟩
    induction l using Fin.lastCases with
    | last => exact h_closed_hyp_32 i
    | cast m => exact h_not_hyp_146 i m
  have hnone : g none = 0 := by
    by_contra h
    refine hw0 (funext fun a => ?_)
    have := ev (Sum.inl a)
    simpa [Fintype.sum_option, hsome, matrixDef_660, matrixDef_364, h] using this
  rintro (_ | q)
  · exact hnone
  · exact hsome q

def wittSubspaceDef_776 (N : ℕ) (i : Fin (N + 1)) : Option (Fin (N + 1) × Fin (L + 1)) → ℝ≥0 :=
  fun r => r.elim 1 fun q => if q.1 = i then 1 else 0

def primeSumDef_2 (N : ℕ) : Option (Fin (N + 1) × Fin (L + 1)) → ℝ≥0 :=
  fun r => r.elim 1 fun _ => ((N + 1 : ℕ) : ℝ≥0)⁻¹

omit [Fact p.Prime] [NeZero p] in
theorem sum_prop_lem_70 (N : ℕ) (j : Fin n) :
    ∑ i, wittSubspaceDef_538 j (((N + 1 : ℕ) : ℝ≥0)⁻¹ • wittSubspaceDef_776 (L := L) N i) = wittSubspaceDef_538 j (primeSumDef_2 N) := by
  funext ⟨r, j'⟩
  simp only [wittSubspaceDef_538, Finset.sum_apply]
  by_cases h : j' = j
  · rcases r with _ | ⟨i', l⟩
    · simp [h, wittSubspaceDef_776, primeSumDef_2]
    · simp [h, wittSubspaceDef_776, primeSumDef_2]
  · simp [h]

variable {ζ : SchemesCurvesNs758 W n} {ξ : MatrixZmodStruct10 W n} {κ : ℝ}

theorem witt_subspace_eq_of_zmod_lem_36 (hξ : MatrixSumZmodStruct8 ζ ξ κ) [Fintype A] (Z : A → towerBound → ZMod (p ^ n)) {N : ℕ}
    (V : Fin (N + 1) × Fin (L + 1) → towerBound → ZMod (p ^ n)) (j : Fin n)
    (hU : MatrixLinearNs1134 fun ω α => Sum.elim Z V α ω)
    (hw : IsFrame (matrixDef_364 (wittTeichmullerSumDef k c t))) (i : Fin (N + 1)) :
    zmodDef_390 ξ Z V k c t j i = ξ (Sum.elim Z V) (matrixDef_660 k c t N) (wittSubspaceDef_538 j (wittSubspaceDef_776 N i)) := by
  have hB := abs_ne_lem_2 k c t N hw
  have hF : IsFrame (matrixDef_58 k c t i) := by
    rw [abs_sum_lt_lem_6]
    exact hB.comp _ (matrix_inj_abs_lt_lem_2 i)
  obtain ⟨hG, h_step_hyp_26470⟩ := sum_mem_of_matrix_zmod_lem_12 hξ (Sum.elim Z V) (matrixDef_58 k c t i) (wittSubspaceDef_538 j 1)
      (some (Fin.last L)) polynomial_rings_le_lem_1496
    hU hF (fun _ _ => by simp [wittSubspaceDef_538]) (Finset.univ.erase (some (Fin.last L)))
        (Finset.notMem_erase _ _)
  rw [← sum_mem_lem_2084] at hG h_step_hyp_26470
  have artin_galois_le_lem_3434 : (fun l => ξ (Sum.elim Z V) (matrixDef_364 (absDef_2 k c t i l)) (Pi.single ((), j) 1)) =
      fun l => ξ (Sum.elim Z V) (matrixDef_266 k c t i) (wittSubspaceDef_538 j (Pi.single (some l) 1)) :=
    funext fun l => (witt_subspace_eq_of_matrix_zmod_lem_6 hξ _ _ hU hG j (some l) (v := absDef_2 k c t i l) rfl).symm
  change ξ (Sum.elim Z V) (matrixDef_364 (wittSubspaceDef_1060 i)) (Pi.single ((), j) 1) ⊞₂
    MatrixLinearNs370.core_arithmetic_prop_lem_1546 Finset.univ (fun l =>
        ξ (Sum.elim Z V) (matrixDef_364 (absDef_2 k c t i l)) (Pi.single ((), j) 1)) = _
  rw [artin_galois_le_lem_3434, ← witt_subspace_eq_of_matrix_zmod_lem_6 hξ _ _ hU hG j none (v := wittSubspaceDef_1060 i) rfl, sum_mem_of_matrix_zmod_lem_20 hξ _ _ hU hG,
      ← hξ.add _ _ _ _ hU hG]
  have hsum : wittSubspaceDef_538 j (Pi.single none 1) + ∑ l, wittSubspaceDef_538 j (Pi.single (some l) 1) =
      wittSubspaceDef_538 j (1 : Option (Fin (L + 1)) → ℝ≥0) := by
    funext ⟨r, j'⟩
    simp only [wittSubspaceDef_538, Pi.add_apply, Finset.sum_apply]
    by_cases h : j' = j
    · rcases r with _ | l <;> simp [h, Pi.single_apply]
    · simp [h]
  rw [hsum, h_step_hyp_26470, hξ.sub _ (matrixDef_660 k c t N) ⟨IsCoreArithmeticExistsPred22 i, matrix_inj_abs_lt_lem_2 i⟩ _ hU hB ?_]
  · congr 1
    · exact abs_sum_lt_lem_6 k c t i
    funext ⟨r, j'⟩
    show wittSubspaceDef_538 j 1 (r, j') = wittSubspaceDef_538 j (wittSubspaceDef_776 N i) (IsCoreArithmeticExistsPred22 i r, j')
    by_cases h : j' = j
    · rcases r with _ | l
      · simp [wittSubspaceDef_538, wittSubspaceDef_776, IsCoreArithmeticExistsPred22, h]
      · by_cases hl : l = Fin.last L <;> simp [wittSubspaceDef_538, wittSubspaceDef_776, IsCoreArithmeticExistsPred22, h, hl]
    · simp [wittSubspaceDef_538, h]
  · rintro ⟨r, j'⟩ hr
    rcases r with _ | ⟨i', l⟩
    · exact absurd ⟨some (Fin.last L), by simp [IsCoreArithmeticExistsPred22]⟩ hr
    · by_cases hi : i' = i
      · subst hi
        by_cases hl : l = Fin.last L
        · exact absurd ⟨none, by simp [IsCoreArithmeticExistsPred22, hl]⟩ hr
        · exact absurd ⟨some l, by simp [IsCoreArithmeticExistsPred22, hl]⟩ hr
      · simp [wittSubspaceDef_538, wittSubspaceDef_776, hi]

end Frames

end WittSubspaceFramesNs

open WittSubspaceFramesNs in
theorem witt_subspace_exists_lem_102 : WittSubspaceFramesNs := by
  intro p _ _ W n ζ ξ κ hξ A _ _ Z N L V k c t j hU hw
  obtain ⟨L, rfl⟩ : ∃ L', L = L' + 1 := by
    rcases L with _ | L
    · exact absurd (funext fun a => by simp [matrixDef_364, wittTeichmullerSumDef]) (LinearIndependent.ne_zero () hw)
    · exact ⟨L, rfl⟩
  have hB := abs_ne_lem_2 k c t N hw
  have h_eq_hyp_9734 : (fun i => ((N + 1 : ℕ) : ℝ≥0)⁻¹ • zmodDef_390 ξ Z V k c t j i) =
      fun i => ξ (Sum.elim Z V) (matrixDef_660 k c t N) (wittSubspaceDef_538 j (((N + 1 : ℕ) : ℝ≥0)⁻¹ • wittSubspaceDef_776 N i)) :=
    funext fun i => by rw [witt_subspace_eq_of_zmod_lem_36 k c t hξ Z V j hU hw i, sum_lt_lem_140, hξ.smul _ _ _ _ hU hB]
  rw [h_eq_hyp_9734, sum_mem_of_matrix_zmod_lem_20 hξ _ _ hU hB, sum_prop_lem_70,
    (matrix_eq_of_zmod_lem_10 hξ Z V _ _ hU hw).trans (witt_subspace_eq_of_matrix_zmod_lem_6 hξ _ _ hU hB j none
        (v := Sum.elim (wittTeichmullerSumDef k c t) 0) rfl).symm,
    abs_le_lem_16, ← convex_measure_eq_zero_lem_266, ← convex_measure_eq_zero_lem_266, hξ.gram _ _ _ _ hU hB, hξ.gram _ _ _ _ hU hB,
        hξ.gram _ _ _ _ hU hB,
    sum_eq_lem_750, sum_eq_lem_750, sum_eq_lem_750]
  apply le_of_eq
  simp [Fintype.sum_option, primeSumDef_2, Pi.single_apply]
  field_simp
  ring

end Arithmetic2.AllDegreesForm.WittSubspaceNs702
