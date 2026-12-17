module
public import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyDefs3

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.aux_sym_7037
namespace AuxNs32
open MvPolynomial

variable {G : ℕ → ℕ}

private lemma aux_sym_6714 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : aux_sym_388 g P) :
    aux_sym_388 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private lemma aux_sym_10705 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : aux_sym_9536 g y x) : aux_sym_9536 g' y x := by
  obtain ⟨H, hH, hb, he⟩ := hx
  exact ⟨H, hH, aux_sym_6714 h hb, he⟩

private lemma aux_lem_23777 {τ K : Type} [CommRing K] (y : τ → K) {k : ℕ} (m : ℤ) (hk : 1 ≤ k)
    (hm : m.natAbs + 1 ≤ 2 ^ k) : aux_sym_9536 k y (m : K) := by
  classical
  refine ⟨X none - C m, ?_, ⟨?_, ?_⟩, by simp⟩
  · intro h
    have := congrArg (fun p : MvPolynomial (Option τ) ℤ => p.coeff (Finsupp.single none 1)) h
    simp only [coeff_sub, coeff_X, coeff_C] at this
    simp [(Finsupp.single_ne_zero.mpr one_ne_zero).symm] at this
  · exact (totalDegree_sub _ _).trans (max_le (by rw [totalDegree_X]; exact hk) (by rw [totalDegree_C]; omega))
  · have hs0 : (Finsupp.single none 1 : Option τ →₀ ℕ) ≠ 0 := Finsupp.single_ne_zero.mpr one_ne_zero
    have hs : (X none - C m : MvPolynomial (Option τ) ℤ).support ⊆ {Finsupp.single none 1, 0} := by
      intro a ha
      rw [mem_support_iff, coeff_sub, coeff_X, coeff_C] at ha
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_contra hc
      simp only [not_or] at hc
      exact ha (by simp [Ne.symm hc.1, Ne.symm hc.2])
    refine (Finset.sum_le_sum_of_subset hs).trans ?_
    rw [Finset.sum_pair hs0]
    simp only [coeff_sub, coeff_X, coeff_C]
    simpa [hs0, hs0.symm, add_comm] using hm

private lemma aux_le_lem_2123 (hG : aux_sym_8606 G) (b : ℕ) : b + 2 ≤ G b :=
  (Nat.le_self_pow (by omega) _).trans (hG.2 b)

private lemma aux_lem_192 (hG : aux_sym_8606 G) {k k' : ℕ} (h : k ≤ k') (g : ℕ) : G^[k] g ≤ G^[k'] g :=
  hG.1.monotone_iterate_of_le_map ((Nat.le_add_right g 2).trans (aux_le_lem_2123 hG g)) h

private lemma aux_lem_7427 {E : AuxNs1828} (hG : aux_sym_8606 G) {g k k' : ℕ} {x : E.K} (h : k ≤ k')
    (hx : aux_sym_9536 (G^[k] g) E.y x) : aux_sym_9536 (G^[k'] g) E.y x :=
  aux_sym_10705 (aux_lem_192 hG h g) hx

private lemma aux_lem_10809 (hA : AuxNs2804 G) {E : AuxNs1828} {g k : ℕ} {a b : E.K} (ha : aux_sym_9536 (G^[k] g) E.y a)
    (hb : aux_sym_9536 (G^[k] g) E.y b) : aux_sym_9536 (G^[k + 1] g) E.y (a + b) := by
  rw [Function.iterate_succ_apply']
  exact (hA E _ a b ha hb).1

private lemma aux_lem_16789 (hA : AuxNs2804 G) {E : AuxNs1828} {g k : ℕ} {a b : E.K} (ha : aux_sym_9536 (G^[k] g) E.y a)
    (hb : aux_sym_9536 (G^[k] g) E.y b) : aux_sym_9536 (G^[k + 1] g) E.y (a * b) := by
  rw [Function.iterate_succ_apply']
  exact (hA E _ a b ha hb).2.1

private lemma aux_lem_26714 (hA : AuxNs2804 G) {E : AuxNs1828} {g k : ℕ} {a : E.K} (ha : aux_sym_9536 (G^[k] g) E.y a) :
    aux_sym_9536 (G^[k + 1] g) E.y a⁻¹ := by
  rw [Function.iterate_succ_apply']
  exact (hA E _ a a ha ha).2.2.2.1

private lemma aux_lem_2028 (hG : aux_sym_8606 G) (E : AuxNs1828) {g : ℕ} (m : ℤ) (hm : m.natAbs ≤ 2 ^ g) :
    aux_sym_9536 (G^[1] g) E.y (m : E.K) := by
  have h := aux_le_lem_2123 hG g
  refine aux_lem_23777 E.y m (by simp; omega) ?_
  have : 2 ^ (g + 2) ≤ 2 ^ G g := Nat.pow_le_pow_right (by norm_num) h
  simp only [Function.iterate_one]
  rw [pow_add] at this
  have := Nat.one_le_two_pow (n := g)
  omega

private lemma card_multiset_lem (hA : AuxNs2804 G) (hG : aux_sym_8606 G) {E : AuxNs1828} {g : ℕ} {ι : Type} (w : ι → E.K)
    (hw : ∀ l, aux_sym_9536 g E.y (w l)) (S : Multiset ι) :
    aux_sym_9536 (G^[Multiset.card S + 1] g) E.y (S.map w).prod := by
  induction S using Multiset.induction_on with
  | empty => simpa using aux_lem_2028 hG E (g := g) 1 Nat.one_le_two_pow
  | cons a S ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons]
    exact aux_lem_16789 hA (aux_lem_7427 hG (k := 0) (by omega) (hw a)) ih

private lemma card_sum_mem_of_finset_lem (hA : AuxNs2804 G) (hG : aux_sym_8606 G) {E : AuxNs1828} {g T : ℕ} (hT : 1 ≤ T) {α : Type}
    (s : Finset α) (f : α → E.K) (hf : ∀ a ∈ s, aux_sym_9536 (G^[T] g) E.y (f a)) :
    aux_sym_9536 (G^[T + s.card] g) E.y (∑ a ∈ s, f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using aux_lem_7427 hG hT (aux_lem_2028 hG E (g := g) 0 (by simp))
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, ← add_assoc]
    exact aux_lem_10809 hA (aux_lem_7427 hG (by omega) (hf a (by simp)))
      (ih fun b hb => hf b (by simp [hb]))

private lemma aeval_of_mvpoly_lem_95 (hA : AuxNs2804 G) (hG : aux_sym_8606 G) {E : AuxNs1828} {g : ℕ} {ι : Type} (w : ι → E.K)
    (hw : ∀ l, aux_sym_9536 g E.y (w l)) (P : MvPolynomial ι ℤ) (hP : aux_sym_388 g P) :
    aux_sym_9536 (G^[g + 2 + 2 ^ g] g) E.y (aeval w P) := by
  classical
  have hcard : P.support.card ≤ 2 ^ g := by
    have := Finset.card_nsmul_le_sum P.support (fun a => (P.coeff a).natAbs) 1
      (fun a ha => Int.natAbs_pos.mpr (mem_support_iff.mp ha))
    simp only [smul_eq_mul, mul_one] at this
    exact this.trans hP.2
  rw [aeval_def, eval₂_eq]
  refine aux_lem_7427 hG (by omega) (card_sum_mem_of_finset_lem hA hG (T := g + 2) (by omega) _ _ fun d hd => ?_)
  have aux_sym_8200 : ∏ i ∈ d.support, w i ^ d i = (d.toMultiset.map w).prod := by
    rw [Finset.prod_multiset_map_count, Finsupp.toFinset_toMultiset]
    simp [Finsupp.count_toMultiset]
  have aux_sym_8921 : Multiset.card d.toMultiset ≤ g := by
    rw [Finsupp.card_toMultiset]
    exact (le_totalDegree hd).trans hP.1
  have hc : (P.coeff d).natAbs ≤ 2 ^ g :=
    (Finset.single_le_sum (f := fun a => (P.coeff a).natAbs) (fun _ _ => Nat.zero_le _) hd).trans hP.2
  rw [aux_sym_8200, eq_intCast]
  exact aux_lem_16789 hA (k := g + 1) (aux_lem_7427 hG (by omega) (aux_lem_2028 hG E _ hc))
    (aux_lem_7427 hG (by omega) (card_multiset_lem hA hG w hw _))

private lemma det_of_matrix_card_lem_3 (hA : AuxNs2804 G) (hG : aux_sym_8606 G) {E : AuxNs1828} {g : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι E.K) (hcard : Fintype.card ι ≤ g) (hM : ∀ i j, aux_sym_9536 g E.y (M i j)) :
    aux_sym_9536 (G^[g + 2 + g.factorial] g) E.y M.det := by
  rw [Matrix.det_apply']
  refine aux_lem_7427 hG ?_ (card_sum_mem_of_finset_lem hA hG (T := g + 2) (by omega) _ _ fun σ _ => ?_)
  · rw [Finset.card_univ, Fintype.card_perm]
    exact Nat.add_le_add_left (Nat.factorial_le hcard) _
  · have hs : ((Equiv.Perm.sign σ : ℤ)).natAbs ≤ 2 ^ g := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h, Nat.one_le_two_pow]
    rw [Finset.prod_eq_multiset_prod]
    refine aux_lem_16789 hA (k := g + 1) (aux_lem_7427 hG (by omega) (aux_lem_2028 hG E _ hs))
      (aux_lem_7427 hG ?_ (card_multiset_lem hA hG (fun i => M (σ i) i) (fun i => hM _ _) _))
    show Finset.univ.card + 1 ≤ g + 1
    rw [Finset.card_univ]
    omega

private lemma aux_le_lem_100 (hG : aux_sym_8606 G) (g : ℕ) : g + 4 + 2 ^ g ≤ G^[99] g ∧ g + 2 + g.factorial ≤ G^[99] g := by
  have h2 : G (G g) ≤ G^[99] g := aux_lem_192 hG (k := 2) (by norm_num) g
  have h1 := aux_le_lem_2123 hG (G g)
  have h0 := hG.2 g
  have hq : (g + 2) ^ (g + 2) = (g + 2) ^ g * (g + 2) ^ 2 := pow_add _ _ _
  have hp : 2 ^ g ≤ (g + 2) ^ g := Nat.pow_le_pow_left (by omega) _
  have hf : g.factorial ≤ (g + 2) ^ g := (Nat.factorial_le_pow g).trans (Nat.pow_le_pow_left (by omega) _)
  have hg := Nat.lt_two_pow_self (n := g)
  have hB : 1 ≤ (g + 2) ^ g := Nat.one_le_pow _ _ (by omega)
  have aux_sym_6640 : (g + 2) ^ 2 ≤ (g + 2) ^ g * (g + 2) ^ 2 := Nat.le_mul_of_pos_left _ hB
  have aux_sym_969 : (g + 2) ^ g * 4 ≤ (g + 2) ^ g * (g + 2) ^ 2 := Nat.mul_le_mul_left _ (by nlinarith)
  generalize (g + 2) ^ g * (g + 2) ^ 2 = U at *
  generalize (g + 2) ^ g = B at *
  generalize 2 ^ g = T at *
  constructor <;> nlinarith

theorem aux_lem_28764 : auxDef_13418 := by
  intro G G' aux_sym_5952 hA
  have hG : aux_sym_8606 G := aux_sym_5952.1
  have hfin : ∀ {E : AuxNs1828} {g k : ℕ} {x : E.K}, k ≤ G^[99] g → aux_sym_9536 (G^[k] g) E.y x →
      aux_sym_9536 (G' g) E.y x :=
    fun hk hx => aux_sym_10705 ((aux_lem_192 hG hk _).trans (aux_sym_5952.2 _)) hx
  intro E g ι
  constructor
  · rintro w x hw ⟨a, b, ha, hb, aux_sym_989, hab⟩
    have hx : x = aeval w a * (aeval w b)⁻¹ := by
      rw [← hab, mul_comm, ← mul_assoc, inv_mul_cancel₀ aux_sym_989, one_mul]
    rw [hx]
    refine hfin (k := g + 2 + 2 ^ g + 2) (by have := (aux_le_lem_100 hG g).1; omega) ?_
    exact aux_lem_16789 hA (aux_lem_7427 hG (by omega) (aeval_of_mvpoly_lem_95 hA hG w hw a ha))
      (aux_lem_26714 hA (aeval_of_mvpoly_lem_95 hA hG w hw b hb))
  · intro _ _ M hcard hM
    exact hfin (aux_le_lem_100 hG g).2 (det_of_matrix_card_lem_3 hA hG M hcard hM)

end AuxNs32
end aux_sym_5167.V.aux_sym_7037
