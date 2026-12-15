module
public import Proofs.ArtinGalois.EffectiveFormArtinGaloisNs758

@[expose] public section

noncomputable section
namespace Arithmetic2.V.EffectiveForm
namespace PolynomialRingsNs10
open MvPolynomial

variable {G : ℕ → ℕ}

private lemma witt_subspace_prop_of_mvpoly_poly_lem_190 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : Bounded2 g P) :
    Bounded2 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private lemma artin_galois_prop_lem_3028 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : AlgOfSize g y x) : AlgOfSize g' y x := by
  obtain ⟨H, hH, hb, he⟩ := hx
  exact ⟨H, hH, witt_subspace_prop_of_mvpoly_poly_lem_190 h hb, he⟩

private lemma combinatorics_graph_prop_lem_1144 {τ K : Type} [CommRing K] (y : τ → K) {k : ℕ} (m : ℤ) (hk : 1 ≤ k)
    (hm : m.natAbs + 1 ≤ 2 ^ k) : AlgOfSize k y (m : K) := by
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

private lemma witt_subspace_le_lem_236 (hG : CoreArithmeticNs3170 G) (b : ℕ) : b + 2 ≤ G b :=
  (Nat.le_self_pow (by omega) _).trans (hG.2 b)

private lemma mono_eq_lem (hG : CoreArithmeticNs3170 G) {k k' : ℕ} (h : k ≤ k') (g : ℕ) : G^[k] g ≤ G^[k'] g :=
  hG.1.monotone_iterate_of_le_map ((Nat.le_add_right g 2).trans (witt_subspace_le_lem_236 hG g)) h

private lemma polynomial_rings_prop_lem_456 {E : ArtinGaloisNs758} (hG : CoreArithmeticNs3170 G) {g k k' : ℕ} {x : E.K} (h : k ≤ k')
    (hx : AlgOfSize (G^[k] g) E.y x) : AlgOfSize (G^[k'] g) E.y x :=
  artin_galois_prop_lem_3028 (mono_eq_lem hG h g) hx

private lemma polynomial_rings_le_lem_634 (hA : CoreArithmeticNs1630 G) {E : ArtinGaloisNs758} {g k : ℕ} {a b : E.K} (ha : AlgOfSize (G^[k] g) E.y a)
    (hb : AlgOfSize (G^[k] g) E.y b) : AlgOfSize (G^[k + 1] g) E.y (a + b) := by
  rw [Function.iterate_succ_apply']
  exact (hA E _ a b ha hb).1

private lemma polynomial_rings_le_lem_982 (hA : CoreArithmeticNs1630 G) {E : ArtinGaloisNs758} {g k : ℕ} {a b : E.K} (ha : AlgOfSize (G^[k] g) E.y a)
    (hb : AlgOfSize (G^[k] g) E.y b) : AlgOfSize (G^[k + 1] g) E.y (a * b) := by
  rw [Function.iterate_succ_apply']
  exact (hA E _ a b ha hb).2.1

private lemma combinatorics_graph_prop_lem_1302 (hA : CoreArithmeticNs1630 G) {E : ArtinGaloisNs758} {g k : ℕ} {a : E.K} (ha : AlgOfSize (G^[k] g) E.y a) :
    AlgOfSize (G^[k + 1] g) E.y a⁻¹ := by
  rw [Function.iterate_succ_apply']
  exact (hA E _ a a ha ha).2.2.2.1

private lemma combinatorics_graph_prop_lem_62 (hG : CoreArithmeticNs3170 G) (E : ArtinGaloisNs758) {g : ℕ} (m : ℤ) (hm : m.natAbs ≤ 2 ^ g) :
    AlgOfSize (G^[1] g) E.y (m : E.K) := by
  have h := witt_subspace_le_lem_236 hG g
  refine combinatorics_graph_prop_lem_1144 E.y m (by simp; omega) ?_
  have : 2 ^ (g + 2) ≤ 2 ^ G g := Nat.pow_le_pow_right (by norm_num) h
  simp only [Function.iterate_one]
  rw [pow_add] at this
  have := Nat.one_le_two_pow (n := g)
  omega

private lemma card_prop_lem_40 (hA : CoreArithmeticNs1630 G) (hG : CoreArithmeticNs3170 G) {E : ArtinGaloisNs758} {g : ℕ} {ι : Type} (w : ι → E.K)
    (hw : ∀ l, AlgOfSize g E.y (w l)) (S : Multiset ι) :
    AlgOfSize (G^[Multiset.card S + 1] g) E.y (S.map w).prod := by
  induction S using Multiset.induction_on with
  | empty => simpa using combinatorics_graph_prop_lem_62 hG E (g := g) 1 Nat.one_le_two_pow
  | cons a S ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons]
    exact polynomial_rings_le_lem_982 hA (polynomial_rings_prop_lem_456 hG (k := 0) (by omega) (hw a)) ih

private lemma card_sum_mem_lem (hA : CoreArithmeticNs1630 G) (hG : CoreArithmeticNs3170 G) {E : ArtinGaloisNs758} {g T : ℕ} (hT : 1 ≤ T) {α : Type}
    (s : Finset α) (f : α → E.K) (hf : ∀ a ∈ s, AlgOfSize (G^[T] g) E.y (f a)) :
    AlgOfSize (G^[T + s.card] g) E.y (∑ a ∈ s, f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using polynomial_rings_prop_lem_456 hG hT (combinatorics_graph_prop_lem_62 hG E (g := g) 0 (by simp))
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, ← add_assoc]
    exact polynomial_rings_le_lem_634 hA (polynomial_rings_prop_lem_456 hG (by omega) (hf a (by simp)))
      (ih fun b hb => hf b (by simp [hb]))

private lemma combinatorics_graph_prop_of_mvpoly_poly_lem_150 (hA : CoreArithmeticNs1630 G) (hG : CoreArithmeticNs3170 G) {E : ArtinGaloisNs758} {g : ℕ} {ι : Type} (w : ι → E.K)
    (hw : ∀ l, AlgOfSize g E.y (w l)) (P : MvPolynomial ι ℤ) (hP : Bounded2 g P) :
    AlgOfSize (G^[g + 2 + 2 ^ g] g) E.y (aeval w P) := by
  classical
  have hcard : P.support.card ≤ 2 ^ g := by
    have := Finset.card_nsmul_le_sum P.support (fun a => (P.coeff a).natAbs) 1
      (fun a ha => Int.natAbs_pos.mpr (mem_support_iff.mp ha))
    simp only [smul_eq_mul, mul_one] at this
    exact this.trans hP.2
  rw [aeval_def, eval₂_eq]
  refine polynomial_rings_prop_lem_456 hG (by omega) (card_sum_mem_lem hA hG (T := g + 2) (by omega) _ _ fun d hd => ?_)
  have mvpoly_poly_tot_deg_le_lem_206 : ∏ i ∈ d.support, w i ^ d i = (d.toMultiset.map w).prod := by
    rw [Finset.prod_multiset_map_count, Finsupp.toFinset_toMultiset]
    simp [Finsupp.count_toMultiset]
  have IsPolyCoeffNatDegLePred6 : Multiset.card d.toMultiset ≤ g := by
    rw [Finsupp.card_toMultiset]
    exact (le_totalDegree hd).trans hP.1
  have hc : (P.coeff d).natAbs ≤ 2 ^ g :=
    (Finset.single_le_sum (f := fun a => (P.coeff a).natAbs) (fun _ _ => Nat.zero_le _) hd).trans hP.2
  rw [mvpoly_poly_tot_deg_le_lem_206, eq_intCast]
  exact polynomial_rings_le_lem_982 hA (k := g + 1) (polynomial_rings_prop_lem_456 hG (by omega) (combinatorics_graph_prop_lem_62 hG E _ hc))
    (polynomial_rings_prop_lem_456 hG (by omega) (card_prop_lem_40 hA hG w hw _))

private lemma det_prop_of_matrix_card_lem_4 (hA : CoreArithmeticNs1630 G) (hG : CoreArithmeticNs3170 G) {E : ArtinGaloisNs758} {g : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι E.K) (hcard : Fintype.card ι ≤ g) (hM : ∀ i j, AlgOfSize g E.y (M i j)) :
    AlgOfSize (G^[g + 2 + g.factorial] g) E.y M.det := by
  rw [Matrix.det_apply']
  refine polynomial_rings_prop_lem_456 hG ?_ (card_sum_mem_lem hA hG (T := g + 2) (by omega) _ _ fun σ _ => ?_)
  · rw [Finset.card_univ, Fintype.card_perm]
    exact Nat.add_le_add_left (Nat.factorial_le hcard) _
  · have hs : ((Equiv.Perm.sign σ : ℤ)).natAbs ≤ 2 ^ g := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h, Nat.one_le_two_pow]
    rw [Finset.prod_eq_multiset_prod]
    refine polynomial_rings_le_lem_982 hA (k := g + 1) (polynomial_rings_prop_lem_456 hG (by omega) (combinatorics_graph_prop_lem_62 hG E _ hs))
      (polynomial_rings_prop_lem_456 hG ?_ (card_prop_lem_40 hA hG (fun i => M (σ i) i) (fun i => hM _ _) _))
    show Finset.univ.card + 1 ≤ g + 1
    rw [Finset.card_univ]
    omega

private lemma matrix_linear_prop_of_poly_inj_lem (hG : CoreArithmeticNs3170 G) (g : ℕ) : g + 4 + 2 ^ g ≤ G^[99] g ∧ g + 2 + g.factorial ≤ G^[99] g := by
  have h2 : G (G g) ≤ G^[99] g := mono_eq_lem hG (k := 2) (by norm_num) g
  have h1 := witt_subspace_le_lem_236 hG (G g)
  have h0 := hG.2 g
  have hq : (g + 2) ^ (g + 2) = (g + 2) ^ g * (g + 2) ^ 2 := pow_add _ _ _
  have hp : 2 ^ g ≤ (g + 2) ^ g := Nat.pow_le_pow_left (by omega) _
  have hf : g.factorial ≤ (g + 2) ^ g := (Nat.factorial_le_pow g).trans (Nat.pow_le_pow_left (by omega) _)
  have hg := Nat.lt_two_pow_self (n := g)
  have hB : 1 ≤ (g + 2) ^ g := Nat.one_le_pow _ _ (by omega)
  have schemes_curves_mem_lem_272 : (g + 2) ^ 2 ≤ (g + 2) ^ g * (g + 2) ^ 2 := Nat.le_mul_of_pos_left _ hB
  have core_arithmetic_eq_lem_1694 : (g + 2) ^ g * 4 ≤ (g + 2) ^ g * (g + 2) ^ 2 := Nat.mul_le_mul_left _ (by nlinarith)
  generalize (g + 2) ^ g * (g + 2) ^ 2 = U at *
  generalize (g + 2) ^ g = B at *
  generalize 2 ^ g = T at *
  constructor <;> nlinarith

theorem combinatorics_graph_le_lem_2680 : IsArtinGaloisEqPred2130 := by
  intro G G' matrix_eq_zero_lem_168 hA
  have hG : CoreArithmeticNs3170 G := matrix_eq_zero_lem_168.1
  have hfin : ∀ {E : ArtinGaloisNs758} {g k : ℕ} {x : E.K}, k ≤ G^[99] g → AlgOfSize (G^[k] g) E.y x →
      AlgOfSize (G' g) E.y x :=
    fun hk hx => artin_galois_prop_lem_3028 ((mono_eq_lem hG hk _).trans (matrix_eq_zero_lem_168.2 _)) hx
  intro E g ι
  constructor
  · rintro w x hw ⟨a, b, ha, hb, polynomial_rings_eq_lem_496, hab⟩
    have hx : x = aeval w a * (aeval w b)⁻¹ := by
      rw [← hab, mul_comm, ← mul_assoc, inv_mul_cancel₀ polynomial_rings_eq_lem_496, one_mul]
    rw [hx]
    refine hfin (k := g + 2 + 2 ^ g + 2) (by have := (matrix_linear_prop_of_poly_inj_lem hG g).1; omega) ?_
    exact polynomial_rings_le_lem_982 hA (polynomial_rings_prop_lem_456 hG (by omega) (combinatorics_graph_prop_of_mvpoly_poly_lem_150 hA hG w hw a ha))
      (combinatorics_graph_prop_lem_1302 hA (combinatorics_graph_prop_of_mvpoly_poly_lem_150 hA hG w hw b hb))
  · intro _ _ M hcard hM
    exact hfin (matrix_linear_prop_of_poly_inj_lem hG g).2 (det_prop_of_matrix_card_lem_4 hA hG M hcard hM)

end PolynomialRingsNs10
end Arithmetic2.V.EffectiveForm
