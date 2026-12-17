import Proofs.Galois.GaloisMvpolyMatrixDefs
import Proofs.MvPolynomial.MvpolyMatrixDetLe20

noncomputable section
open Matrix MvPolynomial Function
namespace aux_sym_7646.K
namespace aux_sym_5021
variable {E L ι σ Λ : Type} [Field E] [Field L] [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ] {m : ℕ}
theorem aux_sym_2477 (A : RingHomLogSumStruct E L) (x : E) : (support fun p => Real.log (A.v p (A.e p x))).Finite := ((A.fin x).union (A.fin x⁻¹)).subset fun p h => by
  rcases lt_trichotomy (A.v p (A.e p x)) 1 with l | l | l
  · refine .inr ?_
    rw [Set.mem_setOf_eq, map_inv₀, map_inv₀]
    exact (one_lt_inv₀ (((A.v p).nonneg _).lt_of_ne' fun z => h ((congrArg Real.log z).trans Real.log_zero))).2 l
  · exact (h ((congrArg Real.log l).trans Real.log_one)).elim
  · exact .inl l
theorem aux_sym_10909 (lo : aux_sym_141) {A : RingHomLogSumStruct E L} {g : A.P → Matrix ι ι L} (aux_sym_2926 : matrixDetDef_26 A g) (x : (Fin m → ι) → E) :
    (support fun p => Real.log (⨆ I, A.v p (aux_sym_47 (g p) (A.e p ∘ x) I))).Finite := (aux_sym_2926.2.union (Set.finite_iUnion fun I => aux_sym_2477 A (x I))).subset fun p h => by
  refine or_iff_not_imp_left.2 fun u => ?_
  rw [mem_support, (((lo L ι ι ι _ (A.aux_sym_2268 p)).1 (g p) 1 1).1 (not_not.1 u)).2.2] at h
  rcases isEmpty_or_nonempty (Fin m → ι) with c | c
  · rw [Real.iSup_of_isEmpty, Real.log_zero] at h
    exact (h rfl).elim
  · obtain ⟨I, e⟩ := exists_eq_ciSup_of_finite (f := fun I => A.v p ((A.e p ∘ x) I))
    rw [← e] at h
    exact Set.mem_iUnion.2 ⟨I, h⟩
theorem aux_sym_302 [CharZero E] [IsAlgClosed L] (lo : aux_sym_141) (dl : aux_decl_817) {A : RingHomLogSumStruct E L} {g k b : A.P → Matrix ι ι L} (aux_sym_2926 : matrixDetDef_26 A g) (e : ∀ p, g p = k p * b p) (u : ∀ p, auxDef_11798 (A.v p) (k p))
    {T : Set ι} {a : ℝ} (sl : auxDef_10132 A g T a) (f : σ → ι) (aux_sym_4494 : Injective f) (aux_sym_3610 : ∀ s, f s ∈ T) (z : ∀ p, ∀ i ∉ Set.range f, ∀ s, b p i (f s) = 0) :
    (support fun p => Real.log (A.v p ((b p).submatrix f f).det)).Finite ∧ -∑ᶠ p, Real.log (A.v p ((b p).submatrix f f).det) ≤ a * Fintype.card σ := by
  let q := (Fintype.equivFin σ).symm
  let S : Matrix ι (Fin (Fintype.card σ)) E := (1 : Matrix ι ι E).submatrix id (f ∘ q)
  have li : LinearIndependent E Sᵀ := (linearIndependent_cols_iff_isUnit.2 (isUnit_one (M := Matrix ι ι E))).comp _ (aux_sym_4494.comp q.injective)
  have h : (fun p => Real.log (aux_sym_2804 (A.v p) (g p * S.map (A.e p)))) = fun p => Real.log (A.v p ((b p).submatrix f f).det) := _root_.funext fun p => by
    have : b p * S.map (A.e p) = (b p).submatrix id (f ∘ q) := Matrix.ext fun i j => by simp [S, mul_apply, one_apply, apply_ite (A.e p)]
    have l := (lo L ι _ ι _ (A.aux_sym_2268 p)).1 (k p) ((b p).submatrix id (f ∘ q)) 1
    rw [e, Matrix.mul_assoc, this, (l.1 (u p)).1, l.2.2.2 (f ∘ q) fun i c => _root_.funext fun s => z p i (by rwa [q.surjective.range_comp] at c) _,
      ← det_submatrix_equiv_self q ((b p).submatrix f f)]
    rfl
  obtain ⟨δ, -, -, d⟩ := dl E L ι A g aux_sym_2926
  rw [← h]
  exact ⟨(d _ S li).2, sl _ S li fun i c => _root_.funext fun s => one_apply_ne fun w => c (Eq.subst (motive := (· ∈ T)) w.symm (aux_sym_3610 _))⟩
end aux_sym_5021
open aux_sym_5021 in
theorem aux_lem_23078 : aux_sym_141 → matrixDetRingHomDef_21 → aux_decl_817 → mvpolyMatrixDetDef_37 := by
  intro lo al dl E L ι _ _ _ _ _ _ A g aux_sym_2926 Λ κ a m d i n x f _ aux_sym_6869 sl d0 i0 aux_sym_4220 hf aux_sym_1305 inv
  classical
  choose k b e u _ aux_sym_1749 t using fun p => (lo L ι ι Λ _ (A.aux_sym_2268 p)).2 ⊤ κ n (g p) (aux_sym_6869 p) fun _ _ => trivial
  have st := fun (s : ℕ) (l : Λ) => aux_sym_302 lo dl aux_sym_2926 e u (sl l) (fun j : {j : {j // s < n j} // κ j = l} => j.1.1) (Subtype.val_injective.comp Subtype.val_injective) (fun j => j.2) fun p r c j => by
    by_cases h : s < n r
    · exact aux_sym_1749 p _ _ fun w => c ⟨⟨⟨r, h⟩, w.trans j.2⟩, rfl⟩
    · exact (t p _ _).2.2 ((not_lt.1 h).trans_lt j.1.2)
  have key := aux_sym_98 ((Finset.range (∑ j, n j)).sigma fun s => Finset.univ.image fun j : {j // s < n j} => κ j) _ _ _ i (i * d : ℕ) (fun s _ => (st s.1 s.2).1)
    (aux_sym_2477 A (aeval (lead d n x) f)) (aux_sym_10909 lo aux_sym_2926 x) fun p => by
    have : CharZero L := (RingHom.charZero_iff (A.e p).injective).1 inferInstance
    let h : Matrix ι ι L := of fun i j => if n i = n j then b p i j else 0
    have hn : aux_sym_788 n h := fun _ _ c => if_neg c
    have h0 : h.det ≠ 0 := (aux_sym_9805 fun i j => (t p i j).2.2).trans_ne (right_ne_zero_of_mul ((det_mul ..).symm.trans_ne (e p ▸ aux_sym_2926.1 p)))
    have l := al L ι m d n (b p) h (A.e p ∘ x)
    obtain ⟨c1, c2⟩ := l.2.2.2.2.2 (fun i j => (t p i j).2.2) fun _ _ => rfl
    have c0 : aux_sym_4076 n (b p) ≠ 0 := c1.trans_ne ((l.2.2.2.1 hn).2.2 (IsUnit.mk0 _ h0)).ne_zero
    have aux_sym_10146 : lead d n (A.e p ∘ x) = fun I => (A.e p).toRatAlgHom (lead d n x I) := _root_.funext fun I => by simp [lead, apply_ite (A.e p)]
    have aux_sym_10046 := inv L h (lead d n (A.e p ∘ x)) (fun i j c => (ite_eq_right_iff.2 fun _ => aux_sym_1749 p i j c)) hn h0
    rw [← (c2 (fun I c => aux_sym_4220 I fun z => c ((congrArg (A.e p) z).trans (map_zero _))) d0).1, aux_sym_10146, ← comp_aeval_apply, ← c1] at aux_sym_10046
    have aux_sym_4544 := bound (A.aux_sym_2268 p) (A.nat p) hf (z := lead d n (aux_sym_47 (b p) (A.e p ∘ x))) (Real.iSup_nonneg fun I => (A.v p).nonneg (aux_sym_47 (b p) (A.e p ∘ x) I)) fun I => by
      refine le_trans ?_ (Finite.le_ciSup _ I)
      rw [lead]
      split_ifs
      exacts [le_rfl, (A.v p).map_zero.trans_le ((A.v p).nonneg _)]
    have n1 := (A.v p).pos c0
    have aux_sym_6544 := (A.v p).pos ((map_ne_zero (A.e p)).2 aux_sym_1305)
    rw [aux_sym_10046, map_mul, map_pow] at aux_sym_4544
    have aux_sym_6327 := Real.log_le_log (mul_pos (pow_pos n1 i) aux_sym_6544) aux_sym_4544
    rw [Real.log_mul (pow_pos n1 i).ne' aux_sym_6544.ne', Real.log_pow, Real.log_pow, aux_sym_4076, aux_sym_17 _ _ _ c0] at aux_sym_6327
    rw [e, (al L ι m d n _ _ _).1, (((lo L ι ι ι _ (A.aux_sym_2268 p)).1 (k p) 1 1).1 (u p)).2.2, Finset.sum_sigma]
    refine le_of_eq_of_le (congrArg₂ (· + ·) (congrArg ((i : ℝ) * ·) (Finset.sum_congr rfl fun s w => ?_)) rfl) aux_sym_6327
    have aux_sym_6317 := aux_sym_7739 (κ := fun j : {j // s < n j} => κ j) (b := (b p).submatrix Subtype.val Subtype.val) fun i j c => aux_sym_1749 p _ _ c
    rw [aux_sym_6317, aux_sym_17 _ _ _ (aux_sym_6317.symm.trans_ne (Finset.prod_ne_zero_iff.1 c0 s w))]
    rfl
  rw [A.prod _ aux_sym_1305, add_zero, Nat.cast_mul, mul_assoc, mul_le_mul_iff_right₀ (Nat.cast_pos.2 i0), Finset.sum_sigma] at key
  rw [aux_decl_830, mul_neg, ← aux_decl_297]
  refine (neg_le_neg key).trans ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun s _ => ?_
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_le_sum fun l _ => (st s l).2
end aux_sym_7646.K
