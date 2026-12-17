import Proofs.IntermediateField.IntermediateFieldMvpolyPoly108
noncomputable section
namespace aux_sym_5167.aux_sym_7037
namespace AuxNs3005
open MvPolynomial V.aux_sym_956 AuxNs5782

theorem aux_eq_lem_49 {R : Type} (a : R) (x : ℕ → R) : aux_decl_83 a x 0 = a := rfl

theorem aux_eq_lem_70 {R : Type} (a : R) (x : ℕ → R) (n : ℕ) : aux_decl_83 a x (n + 1) = x n := rfl

theorem list_eq_lem_22 {β : Type} (n i : ℕ) (f : ℕ → β) (d : β) (hi : i < n) :
    ((List.range n).map f).getD i d = f i := by
  simp [List.getD_eq_getElem?_getD, hi]

theorem list_eq_lem_10 (n i : ℕ) (f : ℕ → AuxNs44) (hi : ¬i < n) : ((List.range n).map f).getD i [] = [] := by
  simp [List.getD_eq_getElem?_getD, hi]

end AuxNs3005
open MvPolynomial V.aux_sym_956 AuxNs5782 AuxNs3005

theorem aux_sym_10439 : auxDef_12469 := by
  intro aux_sym_6476 aux_sym_4070 out E x hs
  classical
  obtain ⟨n, D, aux_sym_1448, R, hD, h_step_52168⟩ := aux_decl_173 aux_sym_4070 E x hs
  let h := aux_sym_6476.code
  let aux_sym_2598 : ℕ → MvPolynomial ℕ ℤ := fun j => X (2 * j)
  let e1 : MvPolynomial ℕ ℤ := rename (2 * ·) D * X 1 - 1
  let e2 : MvPolynomial ℕ ℤ := rename (2 * ·) D * X 3 ^ (n + 1) +
    ∑ k ∈ Finset.range (n + 1), rename (2 * ·) (aux_sym_1448 k) * X 3 ^ k
  let V : ℕ → MvPolynomial ℕ ℤ := aux_sym_4537 aux_sym_2598 fun i => if i < aux_sym_4440 E then aeval (aux_decl_83 (X 3) aux_sym_2598) (R i) * X 1 else 0
  let aux_sym_7858 : MvPolynomial ℕ ℤ := ∑ l ∈ Finset.range E.length, (E.getD l []).val V * X (2 * (l + 3) + 1) - 1
  let EB : List AuxNs44 := [mvpolyDef_8 h e1, mvpolyDef_8 h e2, mvpolyDef_8 h aux_sym_7858]
  let h_step_48222 : (ℕ → ℂ) → (ℕ → ℂ) → AuxNs44 → ℂ := fun x' y c =>
    c.val (aux_sym_4537 x' fun i => if i < aux_sym_4440 E then aeval (aux_decl_83 (y 1) x') (R i) * y 0 else 0)
  have key : ∀ x' y : ℕ → ℂ, (∀ c ∈ EB, c.val (aux_sym_4646 x' y) = 0) ↔
      (aeval x' D * y 0 - 1 = 0 ∧
        aeval x' D * y 1 ^ (n + 1) + ∑ k ∈ Finset.range (n + 1), aeval x' (aux_sym_1448 k) * y 1 ^ k = 0 ∧
        ∑ l ∈ Finset.range E.length, h_step_48222 x' y (E.getD l []) * y (l + 3) - 1 = 0) := by
    intro x' y
    have hdb : ∀ P : MvPolynomial ℕ ℤ, aeval (aux_sym_4646 x' y) (rename (2 * ·) P) = aeval x' P := fun P => by
      have e : (aux_sym_4646 x' y ∘ fun j => 2 * j) = x' := funext fun j => eq_of_complex_lem_674 x' y j
      rw [aeval_rename, e]
    have h1 : aux_sym_4646 x' y 1 = y 0 := eq_of_complex_lem_369 x' y 0
    have h3 : aux_sym_4646 x' y 3 = y 1 := eq_of_complex_lem_369 x' y 1
    have hcons : (fun i => aeval (aux_sym_4646 x' y) (aux_decl_83 (X 3) aux_sym_2598 i)) = aux_decl_83 (y 1) x' := by
      funext s
      cases s with
      | zero => simp only [aux_eq_lem_49, aeval_X, h3]
      | succ s => simp only [aux_eq_lem_70, aux_sym_2598, aeval_X, eq_of_complex_lem_674]
    have hh : ∀ p : MvPolynomial ℕ ℤ, aeval (aux_sym_4646 x' y) (aeval (aux_decl_83 (X 3) aux_sym_2598) p) = aeval (aux_decl_83 (y 1) x') p := by
      intro p
      induction p using MvPolynomial.induction_on with
      | C a => simp
      | add p q hp hq => simp only [map_add, hp, hq]
      | mul_X p i hp =>
        simp only [map_mul, hp, aeval_X]
        exact congrArg _ (congrFun hcons i)
    have hV : ∀ t, aeval (aux_sym_4646 x' y) (V t) =
        aux_sym_4537 x' (fun i => if i < aux_sym_4440 E then aeval (aux_decl_83 (y 1) x') (R i) * y 0 else 0) t := by
      intro t
      simp only [V, aux_sym_4537]
      split_ifs with ht hi
      · simp only [aux_sym_2598, aeval_X, eq_of_complex_lem_674]
      · rw [map_mul, aeval_X, h1]
        rw [hh]
      · simp
    have hc : ∀ c : AuxNs44, aeval (aux_sym_4646 x' y) (c.val V) = h_step_48222 x' y c := fun c => by
      rw [← aux_eq_lem_13763 (aeval (R := ℤ) (aux_sym_4646 x' y))]
      exact congrArg (fun v => c.val v) (funext hV)
    simp only [EB, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, aeval_eq_of_mvpoly_lem_68]
    simp only [e1, e2, aux_sym_7858, map_sub, map_add, map_mul, map_pow, map_sum, map_one, aeval_X, hdb, h1, h3,
      eq_of_complex_lem_369, hc]
  obtain ⟨A, d2, hA, aux_sym_5488, h_step_26491⟩ := out EB x (by
    rintro ⟨y, hy⟩
    obtain ⟨aux_sym_5336, aux_sym_5555, aux_sym_3657⟩ := (key x y).mp hy
    have hy0 : y 0 = (aeval x D)⁻¹ := by
      exact eq_inv_of_mul_eq_one_right (sub_eq_zero.mp aux_sym_5336)
    have hE := h_step_52168 (y 1) aux_sym_5555
    have hz : ∀ l ∈ Finset.range E.length, h_step_48222 x y (E.getD l []) * y (l + 3) = 0 := by
      intro l hl
      have hmem : E.getD l [] ∈ E := by
        rw [List.getD_eq_getElem _ _ (Finset.mem_range.mp hl)]
        exact List.getElem_mem _
      have := hE _ hmem
      rw [show h_step_48222 x y (E.getD l []) = 0 from ?_, zero_mul]
      rw [← this, aux_lem_23003]
      simp only [h_step_48222, hy0, div_eq_mul_inv]
    rw [Finset.sum_eq_zero hz, zero_sub] at aux_sym_3657
    exact one_ne_zero (neg_eq_zero.mp aux_sym_3657))
  let aux_sym_523 : MvPolynomial ℕ ℤ := d2.val X
  have h_step_48940 : ∀ v : ℕ → ℂ, d2.val v = aeval v aux_sym_523 := fun v => aeval_eq_lem_120 v d2
  refine ⟨A, (List.range (n + 1)).map (fun k => mvpolyDef_8 h (aux_sym_1448 k * aux_sym_523)),
    (List.range (aux_sym_4440 E)).map (fun i => mvpolyDef_8 h (R i * rename Nat.succ aux_sym_523)), mvpolyDef_8 h (D * aux_sym_523), n, hA, ?_, ?_⟩
  · rw [aeval_eq_of_mvpoly_lem_68, map_mul, ← h_step_48940]
    exact mul_ne_zero hD aux_sym_5488
  intro x' hA' hd' θ hθ c hc
  rw [aeval_eq_of_mvpoly_lem_68, map_mul] at hd'
  have hD' : aeval x' D ≠ 0 := left_ne_zero_of_mul hd'
  have h_step_54728 : aeval x' aux_sym_523 ≠ 0 := right_ne_zero_of_mul hd'
  have aux_sym_8159 : aeval x' D * θ ^ (n + 1) + ∑ k ∈ Finset.range (n + 1), aeval x' (aux_sym_1448 k) * θ ^ k = 0 := by
    rw [aeval_eq_of_mvpoly_lem_68, map_mul, sum_aux] at hθ
    have e : ∑ i ∈ Finset.range (n + 1),
        (((List.range (n + 1)).map fun k => mvpolyDef_8 h (aux_sym_1448 k * aux_sym_523)).getD i []).val x' * θ ^ i =
          aeval x' aux_sym_523 * ∑ k ∈ Finset.range (n + 1), aeval x' (aux_sym_1448 k) * θ ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [list_eq_lem_22 _ _ _ _ (Finset.mem_range.mp hi), aeval_eq_of_mvpoly_lem_68, map_mul]
      ring
    rw [e] at hθ
    have : aeval x' aux_sym_523 * (aeval x' D * θ ^ (n + 1) + ∑ k ∈ Finset.range (n + 1), aeval x' (aux_sym_1448 k) * θ ^ k) = 0 := by
      rw [← hθ]; ring
    exact (mul_eq_zero.mp this).resolve_left h_step_54728
  have h_step_55675 : (fun i => (((List.range (aux_sym_4440 E)).map fun i => mvpolyDef_8 h (R i * rename Nat.succ aux_sym_523)).getD i []).val
      (aux_decl_83 θ x') / (mvpolyDef_8 h (D * aux_sym_523)).val x') =
        fun i => if i < aux_sym_4440 E then aeval (aux_decl_83 θ x') (R i) * (aeval x' D)⁻¹ else 0 := by
    funext i
    by_cases hi : i < aux_sym_4440 E
    · simp only [hi, ↓reduceIte]
      rw [list_eq_lem_22 _ _ _ _ hi, aeval_eq_of_mvpoly_lem_68, aeval_eq_of_mvpoly_lem_68, map_mul, map_mul, aeval_rename]
      have e : (aux_decl_83 θ x' ∘ Nat.succ) = x' := rfl
      rw [e]
      field_simp
    · simp only [hi, ↓reduceIte]
      rw [list_eq_lem_10 _ _ _ hi]
      simp [AuxNs44.val]
  rw [h_step_55675]
  by_contra aux_sym_8036
  obtain ⟨l, hl, hlc⟩ := List.mem_iff_getElem.mp hc
  let aux_sym_3836 : ℂ := c.val (aux_sym_4646 x' fun i => if i < aux_sym_4440 E then aeval (aux_decl_83 θ x') (R i) * (aeval x' D)⁻¹ else 0)
  let y : ℕ → ℂ := fun t => if t = 0 then (aeval x' D)⁻¹ else if t = 1 then θ else if t = l + 3 then aux_sym_3836⁻¹ else 0
  have hy0 : y 0 = (aeval x' D)⁻¹ := by simp [y]
  have hy1 : y 1 = θ := by simp [y]
  have aux_sym_1515 : ∀ l', h_step_48222 x' y (E.getD l' []) = (E.getD l' []).val
      (aux_sym_4646 x' fun i => if i < aux_sym_4440 E then aeval (aux_decl_83 θ x') (R i) * (aeval x' D)⁻¹ else 0) := by
    intro l'
    simp only [h_step_48222, hy0, hy1, aux_lem_23003]
  refine h_step_26491 x' hA' ?_ ⟨y, (key x' y).mpr ⟨?_, ?_, ?_⟩⟩
  · rw [← h_step_48940] at h_step_54728
    exact h_step_54728
  · rw [hy0, mul_inv_cancel₀ hD', sub_self]
  · rw [hy1]; exact aux_sym_8159
  · rw [Finset.sum_eq_single l]
    · rw [aux_sym_1515, List.getD_eq_getElem _ _ hl, hlc]
      have h_step_40754 : y (l + 3) = aux_sym_3836⁻¹ := by simp [y]
      rw [h_step_40754, mul_inv_cancel₀ aux_sym_8036, sub_self]
    · intro l' _ hl'
      have h_step_40754 : y (l' + 3) = 0 := by simp [y, hl']
      rw [h_step_40754, mul_zero]
    · intro hl'
      exact absurd (Finset.mem_range.mpr hl) hl'

end aux_sym_5167.aux_sym_7037
