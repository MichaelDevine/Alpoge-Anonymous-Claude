module

public import Proofs.Measure.MeasureMatrixFilterLe7
public import Proofs.Polynomial.PolyMatrixDet49
public import Proofs.Prime.PrimeCoprimeLogEq5
import Proofs.Matrix.MatrixSubmoduleRingHomEq9
import Proofs.Matrix.MatrixSubmoduleEnnrealEq7
import Proofs.Matrix.MatrixSubmoduleEnnrealEq11

@[expose] public section

open scoped BigOperators
noncomputable section
namespace aux_sym_4249
namespace AuxNs2728
open aux_sym_279 AuxStruct26.Sub Matrix
variable {A : aux_sym_279} (d : AuxNs273 A) {ι ι' κ J : Type} [Fintype ι] [Fintype ι'] [Fintype κ]
  [Fintype J] [DecidableEq J]

omit [Fintype ι] [Fintype κ] [Fintype J] in
theorem matrix_eq_lem_108 (t : J → Matrix κ ι ℤ) :
    aux_sym_9362 ℚ (blockDiagonal t) = blockDiagonal fun j => aux_sym_9362 ℚ (t j) :=
  blockDiagonal_map _ _ Int.cast_zero

private theorem matrix_sum_eq_lem_4 : ∀ (I : Type) [Fintype I] [DecidableEq I] (S : I → A.M.Sub ι),
    (∀ j, A.AuxNs457 (S j)) → ∀ t : I → Matrix κ ι ℚ,
      d.matrixLogDef_4 (AuxStruct26.Sub.aux_decl_151 S) (blockDiagonal t) = ∑ j, d.matrixLogDef_4 (S j) (t j) := by
  intro I _
  refine Fintype.induction_empty_option (P := fun I _ => ∀ [DecidableEq I] (S : I → A.M.Sub ι),
    (∀ j, A.AuxNs457 (S j)) → ∀ t : I → Matrix κ ι ℚ,
      d.matrixLogDef_4 (AuxStruct26.Sub.aux_decl_151 S) (blockDiagonal t) = ∑ j, d.matrixLogDef_4 (S j) (t j)) ?_ ?_ ?_ I
  · intro I I' _ e ih _ S hS t
    let := Fintype.ofEquiv I' e.symm
    classical
    rw [← e.sum_comp, ← ih (fun j => S (e j)) (fun j => hS (e j)) (fun j => t (e j)),
      ← d.eq_of_matrix_lem_158 ((Equiv.refl ι).prodCongr e) ((Equiv.refl κ).prodCongr e)
        (aux_lem_31152 fun j => hS (e j))]
    congr 1
    · exact aux_sym_10005.aux_eq_lem_3783 fun x => by
        rw [aux_sym_10005.aux_iff_lem_1709, aux_sym_46, aux_sym_46]; exact e.forall_congr_right.symm
    · ext ⟨k, j⟩ ⟨i, j'⟩
      by_cases h : j = j' <;> simp [blockDiagonal_apply, h]
  · intro _ S hS t
    simp [d.eq_zero_of_matrix_lem_27 (aux_lem_31152 hS) (aux_sym_10005.aux_eq_lem_13290 _ _)]
  · intro I _ ih _ S hS t
    classical
    let e (X : Type) : X ⊕ X × I ≃ X × Option I :=
      ⟨Sum.elim (·, none) fun p => (p.1, some p.2),
        fun p => p.2.elim (.inl p.1) fun j => .inr (p.1, j),
        by rintro (_ | _) <;> rfl, by rintro ⟨_, _ | _⟩ <;> rfl⟩
    have hS' j : A.AuxNs457 (S (some j)) := hS _
    rw [Fintype.sum_option, ← ih _ hS' fun j => t (some j), ← d.matrix_eq_lem_246 (hS none) (aux_lem_31152 hS'),
      ← d.eq_of_matrix_lem_158 (e ι) (e κ) (aux_lem_33532 (hS none) (aux_lem_31152 hS'))]
    congr 1
    · exact aux_sym_10005.aux_eq_lem_3783 fun x => by rw [aux_sym_10005.aux_iff_lem_1709, aux_iff_lem_1132, aux_sym_46, aux_sym_46, Option.forall]; rfl
    · ext ⟨k, _ | j⟩ ⟨i, _ | j'⟩ <;> simp [e, blockDiagonal_apply, fromBlocks]

theorem matrix_sum_eq_lem_23 {S : J → A.M.Sub ι} (hS : ∀ j, A.AuxNs457 (S j)) (t : J → Matrix κ ι ℤ) :
    d.aux_sym_10069 (AuxStruct26.Sub.aux_decl_151 S) (blockDiagonal t) = ∑ j, d.aux_sym_10069 (S j) (t j) := by
  rw [← d.eq_of_matrix_lem_790 (aux_lem_31152 hS), matrix_eq_lem_108, matrix_sum_eq_lem_4 d J S hS]
  simp [d.eq_of_matrix_lem_790 (hS _)]
theorem matrix_sum_eq_lem_9 {S : J → A.M.Sub ι} (hS : ∀ j, A.AuxNs457 (S j)) (t : J → Matrix κ ι ℚ) :
    d.matrixLogDef_4 (AuxStruct26.Sub.aux_decl_151 S) (blockDiagonal t) = ∑ j, d.matrixLogDef_4 (S j) (t j) :=
  matrix_sum_eq_lem_4 d J S hS t
variable {S₀ : A.M.Sub ι} {t : Matrix Unit ι ℚ}

theorem log_card_le_lem_6 (h₀ : A.AuxNs457 S₀) (ht : (S₀.map t : A.M.Sub Unit) = ⊤) {U : A.M.Sub Unit}
    (hU : A.AuxNs457 U) {c q : ℚ} (hc : 0 < c) (hq : 0 < q) (hn : matrixDef_16 t (q / c : ℚ)) :
    d.matrixLogDef_4 (aux_decl_764 S₀ U) (fromCols (c • t) (q • 1)) ≤ (1 - aux_sym_3844.aux_sym_6360 U) * Real.log c +
      aux_sym_3844.aux_sym_6360 U * Real.log q + d.matrixLogDef_4 S₀ t - d.aux_decl_785 S₀ t U + 3 * aux_sym_9945 (2 * Fintype.card ι + 1) := by
  have e1 : fromCols (c • t) (q • 1) = c • fromCols t ((q / c) • (1 : Matrix Unit Unit ℚ)) := by
    ext k (i | u) <;> simp [smul_smul, mul_div_cancel₀ q hc.ne']
  have key := (abs_le.1 (d.log_card_le_lem_99 h₀ ht hU (div_pos hq hc) hn)).2
  rw [Rat.cast_div, Real.log_div (Rat.cast_ne_zero.2 hq.ne') (Rat.cast_ne_zero.2 hc.ne')] at key
  rw [e1, d.log_eq_of_matrix_lem_2 (aux_lem_33532 h₀ hU) _ hc.ne', matrix_eq_lem_72, ht, top_sup_eq, aux_sym_3844.aux_eq_lem_930, A.mass,
    abs_of_pos (Rat.cast_pos.2 hc), Fintype.card_unit, Nat.cast_one, mul_one, one_mul]
  linear_combination key
theorem card_sum_le_of_matrix_lem {Γ : A.M.Sub ι'} (hΓ : A.AuxNs457 Γ) (h₀ : A.AuxNs457 S₀)
    (ht : (S₀.map t : A.M.Sub Unit) = ⊤) {U : J → A.M.Sub Unit} (hU : ∀ j, A.AuxNs457 (U j))
    {r : Matrix J ι' ℚ} {g : J → Matrix ι ι' ℚ} {c : J → ℚ} {q : ℚ} (hc : ∀ j, c j ≠ 0)
    (hg : ∀ j, matrixDef_16 (g j) 1) (aux_sym_5060 : ∀ j, (Γ.map (g j) : A.M.Sub ι) ≤ S₀)
    (hr : ∀ j i, r j i = c j * (t * g j) () i)
    (top : ((aux_decl_764 Γ (aux_sym_10033.aux_sym_3244 U)).map (fromCols r (q • 1)) : A.M.Sub J) = ⊤) :
    d.matrixLogDef_4 (aux_decl_764 Γ (aux_sym_10033.aux_sym_3244 U)) (fromCols r (q • 1)) ≤
      ∑ j, d.matrixLogDef_4 (aux_decl_764 S₀ (U j)) (fromCols (c j • t) (q • 1)) +
      3 * aux_sym_9945 ((Fintype.card ι + 1) * Fintype.card J + (Fintype.card ι' + Fintype.card J)) := by
  let T : Matrix J ((ι ⊕ Unit) × J) ℚ := fun j =>
    blockDiagonal (fun j => fromCols (c j • t) (q • 1)) ((), j)
  let G : Matrix ((ι ⊕ Unit) × J) (ι' ⊕ J) ℚ := fun p a =>
    Sum.elim (fun i => fromCols (g p.2) 0 i a) (fun _ => fromCols 0 1 p.2 a) p.1
  have hw j : A.AuxNs457 (aux_decl_764 S₀ (U j)) := aux_lem_33532 h₀ (hU j)
  have hT : fromCols r (q • 1) = T * G := by
    ext j (i' | j') <;> simp only [Matrix.mul_apply] <;> simp [T, G, Matrix.mul_apply,
      Fintype.sum_prod_type, Fintype.sum_sum_type, blockDiagonal_apply, hr, Finset.mul_sum,
      mul_assoc, ite_mul]
  have hG : matrixDef_16 G 1 := by
    rintro ⟨i | u, j⟩ (i' | j') <;> simp [G]
    · exact hg j i i'
    · rw [Matrix.one_apply]; split_ifs <;> simp
  have h₁ : ((aux_decl_764 Γ (aux_sym_10033.aux_sym_3244 U)).map G : A.M.Sub _) ≤ AuxStruct26.Sub.aux_decl_151 fun j => aux_decl_764 S₀ (U j) := by
    rintro _ ⟨x, hx, rfl⟩
    refine aux_sym_46.2 fun j => aux_iff_lem_1132.2 ⟨?_, ?_⟩
    · convert aux_sym_5060 j ⟨_, (aux_iff_lem_1132.1 hx).1, rfl⟩ using 1
      funext i; rw [aux_sym_9294, aux_sym_9294]; simp [G, Fintype.sum_sum_type]
    · convert aux_sym_10005.aux_iff_lem_857.1 (aux_iff_lem_1132.1 hx).2 j using 1
      funext u; rw [aux_sym_9294]; simp [G, Fintype.sum_sum_type, Matrix.one_apply]
  have le := aux_lem_91 T h₁
  rw [AuxStruct26.Sub.aux_eq_lem_195, ← hT, top] at le
  have key := d.aux_sym_176 (aux_lem_31152 hw) (aux_lem_33532 hΓ (aux_lem_25029 hU)) one_pos hG h₁ (by simp [hT])
    (top.trans (top_unique le).symm)
  have aux_sym_6589 := matrix_sum_eq_lem_9 d hw fun j => fromCols (c j • t) (q • 1)
  rw [← d.eq_of_matrix_lem_158 (Equiv.refl _) (Equiv.punitProd J) (aux_lem_31152 hw), aux_sym_10005.aux_eq_lem_1975] at aux_sym_6589
  erw [aux_sym_6589] at key
  simpa using key
omit [DecidableEq J] in
theorem aux_lem_4866 (t : Matrix Unit ι ℚ) {c : J → ℚ} (hc : ∀ j, 0 < c j) :
    ∃ q : ℚ, 0 < q ∧ ∀ j, matrixDef_16 t (q / c j : ℚ) := by
  obtain ⟨q, hq, h⟩ := ((Filter.eventually_gt_atTop 0).and (Filter.eventually_all.2 fun j =>
    Filter.eventually_all.2 fun k => Filter.eventually_all.2 fun i =>
      Filter.eventually_ge_atTop (|t k i| * c j))).exists
  exact ⟨q, hq, fun j k i => by exact_mod_cast (le_div_iff₀ (hc j)).2 (h j k i)⟩
end AuxNs2728
end aux_sym_4249
