module
public import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyDefs3

public section

namespace aux_sym_5167.V.aux_sym_7037.AuxNs32
open MvPolynomial

private def coeffSumDef_11 {σ : Type} (P : MvPolynomial σ ℤ) : ℕ :=
  ∑ a ∈ P.support, (P.coeff a).natAbs

private theorem coeff_sum_eq_of_finset_lem_12 {σ : Type} {P : MvPolynomial σ ℤ} {s : Finset (σ →₀ ℕ)}
    (h : P.support ⊆ s) : coeffSumDef_11 P = ∑ a ∈ s, (P.coeff a).natAbs :=
  Finset.sum_subset h fun _ _ ha ↦ by simp [notMem_support_iff.mp ha]

private theorem le_of_mvpoly_lem_113 {σ : Type} (P Q : MvPolynomial σ ℤ) :
    coeffSumDef_11 (P + Q) ≤ coeffSumDef_11 P + coeffSumDef_11 Q := by
  classical
  rw [coeff_sum_eq_of_finset_lem_12 support_add, coeff_sum_eq_of_finset_lem_12 Finset.subset_union_left,
    coeff_sum_eq_of_finset_lem_12 Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ ↦ by simpa using Int.natAbs_add_le (P.coeff a) (Q.coeff a)

private theorem sum_le_of_mvpoly_finset_lem_5 {σ ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    coeffSumDef_11 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, coeffSumDef_11 (f i) :=
  Finset.le_sum_of_subadditive coeffSumDef_11 (by simp [coeffSumDef_11]) le_of_mvpoly_lem_113 s f

private theorem aux_lem_20747 {σ : Type} (a : σ →₀ ℕ) (c : ℤ) :
    coeffSumDef_11 (monomial a c) = c.natAbs := by
  classical
  by_cases hc : c = 0 <;> simp [coeffSumDef_11, support_monomial, hc]

private theorem eq_of_mvpoly_lem_291 {σ : Type} (P : MvPolynomial σ ℤ) : coeffSumDef_11 (-P) = coeffSumDef_11 P := by
  simp [coeffSumDef_11]

private theorem eq_of_mvpoly_lem_155 {σ : Type} (P : MvPolynomial σ ℤ) (j : σ) :
    coeffSumDef_11 (P * X j) = coeffSumDef_11 P := by
  simp [coeffSumDef_11, Finset.sum_map]

private theorem eq_of_mvpoly_lem_15 {σ τ : Type} {f : σ → τ} (hf : Function.Injective f)
    (P : MvPolynomial σ ℤ) : coeffSumDef_11 (rename f P) = coeffSumDef_11 P := by
  classical
  rw [coeffSumDef_11, support_rename_of_injective hf,
    Finset.sum_image fun a _ b _ h ↦ Finsupp.mapDomain_injective hf h]
  simp [coeffSumDef_11, coeff_rename_mapDomain f hf]

private theorem mvpoly_le_lem_106 {σ : Type} (P : MvPolynomial σ ℤ) (i : σ) :
    (pderiv i P).totalDegree ≤ P.totalDegree ∧
      coeffSumDef_11 (pderiv i P) ≤ P.totalDegree * coeffSumDef_11 P := by
  have hP : pderiv i P = ∑ a ∈ P.support, monomial (a - Finsupp.single i 1) (P.coeff a * a i) := by
    conv_lhs => rw [P.as_sum]
    rw [map_sum]
    exact Finset.sum_congr rfl fun a _ ↦ pderiv_monomial
  rw [hP]
  refine ⟨(totalDegree_finsetSum _ _).trans (Finset.sup_le fun a ha ↦ ?_),
    (sum_le_of_mvpoly_finset_lem_5 _ _).trans ?_⟩
  · exact (totalDegree_monomial_le _ _).trans
      ((Finsupp.degree_mono tsub_le_self).trans (le_totalDegree ha))
  · rw [coeffSumDef_11, Finset.mul_sum]
    refine Finset.sum_le_sum fun a ha ↦ ?_
    rw [aux_lem_20747, Int.natAbs_mul, Int.natAbs_natCast, mul_comm]
    exact Nat.mul_le_mul_right _ ((monomial_le_degreeOf i ha).trans (degreeOf_le_totalDegree P i))

private theorem aeval_eq_of_derivation_lem_3 {σ K : Type} [Fintype σ] [Field K] [CharZero K]
    (D : Derivation ℚ K K) (v : σ → K) (P : MvPolynomial σ ℤ) :
    D (aeval v P) = ∑ j, aeval v (pderiv j P) * D (v j) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p n hp =>
    simp only [map_mul, aeval_X, Derivation.leibniz, hp, pderiv_X, smul_eq_mul, map_add,
      add_mul, Finset.sum_add_distrib]
    have h_step_13455 : ∑ j, aeval v p * aeval v ((Pi.single j 1 : σ → MvPolynomial σ ℤ) n) * D (v j) =
        aeval v p * D (v n) := by
      rw [Finset.sum_eq_single n (fun j _ hj ↦ by simp [Ne.symm hj])
        (fun h ↦ absurd (Finset.mem_univ n) h)]
      simp
    rw [h_step_13455, Finset.mul_sum]
    exact congrArg _ (Finset.sum_congr rfl fun j _ ↦ by ring)

private theorem aux_sym_6714 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : aux_sym_388 g P) : aux_sym_388 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

private theorem aux_sym_10705 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ}
    (h : g ≤ g') (hx : aux_sym_9536 g y x) : aux_sym_9536 g' y x :=
  let ⟨H, hH, hb, hz⟩ := hx
  ⟨H, hH, aux_sym_6714 h hb, hz⟩

private theorem aux_sym_3933 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (b : ℕ) : b < G b :=
  (Nat.lt_add_of_pos_right two_pos).trans_le ((Nat.le_self_pow (by omega) _).trans (hG.2 b))

theorem aux_lem_675 : auxDef_7993 := by
  intro G G' hL hA hR hS E g D x hy hx
  obtain ⟨hτ, -, h_step_12033⟩ := hy
  obtain ⟨P, hPb, hP0, hPx⟩ := hS E g x hx
  have h_step_49795 : coeffSumDef_11 P ≤ 2 ^ G g := hPb.2
  set N := G g
  set v : Option E.τ → E.K := fun o ↦ o.elim x E.y
  have hchain := aeval_eq_of_derivation_lem_3 D v P
  rw [hP0, D.map_zero, Fintype.sum_option] at hchain
  have h_step_48820 : v none = x := rfl
  have hvs : ∀ i, v (some i) = E.y i := fun _ ↦ rfl
  simp only [h_step_48820, hvs] at hchain
  have h_step_26496 : g ≤ N := (aux_sym_3933 hL.1 g).le
  have hN2 : N ≤ 2 ^ N := (Nat.lt_two_pow_self).le
  have aux_sym_4271 : 1 ≤ N := by
    have := aux_sym_3933 hL.1 g
    omega
  set b : MvPolynomial (Option E.τ ⊕ E.τ) ℤ := rename Sum.inl (pderiv none P) with hb
  set a : MvPolynomial (Option E.τ ⊕ E.τ) ℤ :=
    -∑ i, rename Sum.inl (pderiv (some i) P) * X (Sum.inr i) with ha
  set w : Option E.τ ⊕ E.τ → E.K := Sum.elim v fun i ↦ D (E.y i) with hw
  have hcoeff : ∀ o, coeffSumDef_11 (pderiv o P) ≤ 2 ^ N * 2 ^ N := fun o ↦
    (mvpoly_le_lem_106 P o).2.trans (Nat.mul_le_mul (hPb.1.trans hN2) h_step_49795)
  have h_step_12549 : aux_sym_388 (3 * N) b := by
    refine ⟨(totalDegree_rename_le _ _).trans ((mvpoly_le_lem_106 P none).1.trans
      (hPb.1.trans (by omega))), ?_⟩
    change coeffSumDef_11 b ≤ _
    rw [hb, eq_of_mvpoly_lem_15 Sum.inl_injective]
    refine (hcoeff none).trans ?_
    rw [← pow_add]
    exact Nat.pow_le_pow_right two_pos (by omega)
  have h_step_13424 : aux_sym_388 (3 * N) a := by
    refine ⟨?_, ?_⟩
    · rw [ha, totalDegree_neg]
      refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ ↦ ?_)
      refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_X]
      have := (totalDegree_rename_le (Sum.inl : Option E.τ → Option E.τ ⊕ E.τ)
        (pderiv (some i) P)).trans
        ((mvpoly_le_lem_106 P (some i)).1.trans hPb.1)
      omega
    · change coeffSumDef_11 a ≤ _
      rw [ha, eq_of_mvpoly_lem_291]
      refine (sum_le_of_mvpoly_finset_lem_5 _ _).trans ?_
      simp only [eq_of_mvpoly_lem_155, eq_of_mvpoly_lem_15 Sum.inl_injective]
      refine (Finset.sum_le_sum fun i _ ↦ hcoeff (some i)).trans ?_
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, show 3 * N = N + N + N by ring,
        pow_add, pow_add]
      rw [mul_assoc]
      exact Nat.mul_le_mul_right _ ((hτ.trans h_step_26496).trans hN2)
  have hwB : ∀ l, aux_sym_9536 (3 * N) E.y (w l)
    | .inl none => aux_sym_10705 (by omega) hx
    | .inl (some i) => aux_sym_10705 (by omega) ((hA E g x x hx hx).2.2.2.2.1 i)
    | .inr i => aux_sym_10705 (by omega) (h_step_12033 i)
  have hq : AuxNs6360 (3 * N) w (D x) := by
    refine ⟨a, b, h_step_13424, h_step_12549, ?_, ?_⟩
    · simpa [hb, hw, aeval_rename, Sum.elim_comp_inl] using hPx
    · simp only [ha, hb, hw, map_neg, map_sum, map_mul, aeval_rename, aeval_X, Sum.elim_comp_inl,
        Sum.elim_inr]
      linear_combination -hchain
  refine aux_sym_10705 ?_ ((hR E (3 * N) _).1 w (D x) hwB hq)
  have aux_sym_8526 : id ≤ G := fun b' ↦ (aux_sym_3933 hL.1 b').le
  have h_step_41074 : 3 * N ≤ G N := by
    have h1 := Nat.pow_le_pow_right (n := N + 2) (by omega) (show 2 ≤ N + 2 by omega)
    have h2 := hL.1.2 N
    nlinarith
  calc G (3 * N) ≤ G^[3] g := hL.1.1 h_step_41074
    _ ≤ G^[99] g := Function.monotone_iterate_of_id_le aux_sym_8526 (by norm_num) g
    _ ≤ G' g := hL.2 g

end aux_sym_5167.V.aux_sym_7037.AuxNs32
