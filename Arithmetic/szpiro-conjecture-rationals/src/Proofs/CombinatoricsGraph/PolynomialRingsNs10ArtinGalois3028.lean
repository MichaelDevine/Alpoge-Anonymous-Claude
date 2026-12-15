module
public import Proofs.ArtinGalois.EffectiveFormArtinGaloisNs758

@[expose] public section

namespace Arithmetic2.V.EffectiveForm.PolynomialRingsNs10
open MvPolynomial

variable {E : ArtinGaloisNs758} {G : ℕ → ℕ}

private theorem artin_galois_prop_lem_3028 {g g' : ℕ} {x : E.K} (h : g ≤ g') (hx : AlgOfSize g E.y x) :
    AlgOfSize g' E.y x := by
  obtain ⟨H, hH, hb, hx⟩ := hx
  exact ⟨H, hH, ⟨hb.1.trans h, hb.2.trans (Nat.pow_le_pow_right two_pos h)⟩, hx⟩

private theorem combinatorics_graph_prop_lem_1144 {g : ℕ} {m : ℤ} (hm : m.natAbs ≤ 2 ^ g) :
    AlgOfSize (g + 1) E.y (m : E.K) := by
  classical
  set H : MvPolynomial (Option E.τ) ℤ := X none - C m
  refine ⟨H, fun h => ?_, ⟨?_, ?_⟩, by simp [H]⟩
  · have := congrArg (fun p => p.coeff (Finsupp.single none 1)) h
    rw [coeff_sub, coeff_X, coeff_C] at this
    simp [(Finsupp.single_ne_zero.mpr one_ne_zero).symm] at this
  · exact (totalDegree_sub _ _).trans (by rw [totalDegree_X, totalDegree_C]; omega)
  · calc ∑ a ∈ H.support, (H.coeff a).natAbs
        ≤ ∑ a ∈ {Finsupp.single none 1, 0}, (H.coeff a).natAbs := by
          refine Finset.sum_le_sum_of_subset ((support_sub _ _ _).trans ?_)
          rw [support_X, C_apply]
          exact Finset.union_subset (by simp) (support_monomial_subset.trans (by simp))
      _ = 1 + m.natAbs := by
          rw [Finset.sum_pair (Finsupp.single_ne_zero.mpr one_ne_zero)]
          rw [coeff_sub, coeff_sub, coeff_X, coeff_X, coeff_C, coeff_C]
          simp [(Finsupp.single_ne_zero.mpr one_ne_zero).symm]
      _ ≤ 2 ^ (g + 1) := by rw [pow_succ]; have := Nat.one_le_two_pow (n := g); omega

section CoreArithmeticNs908

variable (hG : ∀ b, b ≤ G b) (hA : CoreArithmeticNs1630 G) (h : ℕ)
include hG

private theorem combinatorics_graph_prop_lem_632 {n m : ℕ} {x : E.K} (hnm : n ≤ m)
    (hx : AlgOfSize (G^[n] h) E.y x) : AlgOfSize (G^[m] h) E.y x :=
  artin_galois_prop_lem_3028 (Function.monotone_iterate_of_id_le hG hnm h) hx

include hA

private theorem combinatorics_graph_prop_lem_212 {n n' m : ℕ} {a b : E.K} (hn : n ≤ m) (hn' : n' ≤ m)
    (ha : AlgOfSize (G^[n] h) E.y a) (hb : AlgOfSize (G^[n'] h) E.y b) :
    AlgOfSize (G^[m + 1] h) E.y (a + b) ∧ AlgOfSize (G^[m + 1] h) E.y (a * b) := by
  have := hA E _ a b (combinatorics_graph_prop_lem_632 hG h hn ha) (combinatorics_graph_prop_lem_632 hG h hn' hb)
  rw [Function.iterate_succ_apply']
  exact ⟨this.1, this.2.1⟩

private theorem card_sum_mem_lem_58 {ι : Type} (s : Finset ι) (f : ι → E.K) {k : ℕ}
    (h0 : AlgOfSize h E.y 0) (hf : ∀ i ∈ s, AlgOfSize (G^[k] h) E.y (f i)) :
    AlgOfSize (G^[k + s.card] h) E.y (∑ i ∈ s, f i) := by
  induction s using Finset.cons_induction with
  | empty => exact combinatorics_graph_prop_lem_632 hG h (Nat.zero_le _) h0
  | cons a s ha ih =>
    rw [Finset.sum_cons, Finset.card_cons, ← add_assoc]
    exact (combinatorics_graph_prop_lem_212 hG hA h (Nat.le_add_right _ _) le_rfl (hf a (by simp))
      (ih fun i hi => hf i (by simp [hi]))).1

private theorem card_prod_mem_lem_56 {ι : Type} (s : Finset ι) (f : ι → E.K) {k : ℕ}
    (h1 : AlgOfSize h E.y 1) (hf : ∀ i ∈ s, AlgOfSize (G^[k] h) E.y (f i)) :
    AlgOfSize (G^[k + s.card] h) E.y (∏ i ∈ s, f i) := by
  induction s using Finset.cons_induction with
  | empty => exact combinatorics_graph_prop_lem_632 hG h (Nat.zero_le _) h1
  | cons a s ha ih =>
    rw [Finset.prod_cons, Finset.card_cons, ← add_assoc]
    exact (combinatorics_graph_prop_lem_212 hG hA h (Nat.le_add_right _ _) le_rfl (hf a (by simp))
      (ih fun i hi => hf i (by simp [hi]))).2

private theorem artin_galois_prop_of_mvpoly_poly_lem_342 {ι : Type} {g : ℕ} (w : ι → E.K) {P : MvPolynomial ι ℤ}
    (hP : Bounded2 g P) (hw : ∀ l, AlgOfSize h E.y (w l))
    (hc : ∀ m : ℤ, m.natAbs ≤ 2 ^ g → AlgOfSize h E.y (m : E.K)) :
    AlgOfSize (G^[2 * g + 1 + 2 ^ g] h) E.y (aeval w P) := by
  have h1 : AlgOfSize h E.y 1 := by exact_mod_cast hc 1 (by simp [Nat.one_le_two_pow])
  have hcard : P.support.card ≤ 2 ^ g := by
    refine le_trans ?_ hP.2
    rw [Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum fun d hd => Int.natAbs_pos.mpr (mem_support_iff.mp hd)
  rw [aeval_def, eval₂_eq]
  refine combinatorics_graph_prop_lem_632 hG h (n := 2 * g + 1 + P.support.card) (by omega)
    (card_sum_mem_lem_58 hG hA h _ _ (by exact_mod_cast hc 0 (by simp)) fun d hd => ?_)
  have IsPolyCoeffNatDegLePred6 : (d.sum fun _ e => e) ≤ g := (le_totalDegree hd).trans hP.1
  have hsupp : d.support.card ≤ g := by
    refine le_trans ?_ IsPolyCoeffNatDegLePred6
    rw [Finset.card_eq_sum_ones, Finsupp.sum]
    exact Finset.sum_le_sum fun l hl => Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hl)
  have deriv_coeff_nat_deg_le_lem_6 : ∀ l ∈ d.support, AlgOfSize (G^[g] h) E.y (w l ^ d l) := fun l hl => by
    have hl : d l ≤ g := (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hl).trans IsPolyCoeffNatDegLePred6
    simpa using combinatorics_graph_prop_lem_632 hG h (by simpa using hl)
      (card_prod_mem_lem_56 hG hA h (Finset.range (d l)) (fun _ => w l) (k := 0) h1
        fun _ _ => by simpa using hw l)
  have hcoeff : AlgOfSize (G^[0] h) E.y (algebraMap ℤ E.K (P.coeff d)) := by
    simpa using hc _
      ((Finset.single_le_sum (fun a _ => Nat.zero_le (P.coeff a).natAbs) hd).trans hP.2)
  exact (combinatorics_graph_prop_lem_212 hG hA h (m := 2 * g) (Nat.zero_le _) (by omega) hcoeff
    (card_prod_mem_lem_56 hG hA h _ _ h1 deriv_coeff_nat_deg_le_lem_6)).2

end CoreArithmeticNs908

private theorem abelian_heights_le_lem_1150 {G' : ℕ → ℕ} (matrix_eq_zero_lem_168 : CoreArithmeticNs78 1 G G') {g n : ℕ}
    (hn : n ≤ (g + 2) ^ (g + 2) + 1) : G^[n] g ≤ G' g := by
  have hlt : ∀ b, b + 2 ≤ G b := fun b => (Nat.le_self_pow (by omega) (b + 2)).trans (matrix_eq_zero_lem_168.1.2 b)
  have hG : id ≤ G := fun b => by have := hlt b; simp only [id]; omega
  have h_step_hyp_53004 : n ≤ G^[99] g := calc
    n ≤ G g + 1 := hn.trans (by have := matrix_eq_zero_lem_168.1.2 g; omega)
    _ ≤ G^[2] g := by have := hlt (G g); simp only [Function.iterate_succ_apply',
        Function.iterate_zero_apply]; omega
    _ ≤ G^[99] g := Function.monotone_iterate_of_id_le hG (by norm_num) g
  exact (Function.monotone_iterate_of_id_le hG h_step_hyp_53004 g).trans (matrix_eq_zero_lem_168.2 g)

private theorem combinatorics_graph_le_lem_90 {g n : ℕ} (hn : n ≤ (g + 2) ^ g) :
    2 * g + 3 + n ≤ (g + 2) ^ (g + 2) := by
  have h1 : 1 ≤ (g + 2) ^ g := Nat.one_le_pow _ _ (by omega)
  have h2 : (g + 2) ^ g * (2 * g + 4) ≤ (g + 2) ^ g * (g + 2) ^ 2 :=
    Nat.mul_le_mul_left _ (by nlinarith)
  rw [pow_add]
  nlinarith

theorem combinatorics_graph_le_lem_2680 : IsArtinGaloisEqPred2130 := by
  intro G G' matrix_eq_zero_lem_168 hA E g ι
  have hlt : ∀ b, b + 2 ≤ G b := fun b => (Nat.le_self_pow (by omega) (b + 2)).trans (matrix_eq_zero_lem_168.1.2 b)
  have hG : ∀ b, b ≤ G b := fun b => by have := hlt b; omega
  have hc : ∀ m : ℤ, m.natAbs ≤ 2 ^ g → AlgOfSize (G g) E.y (m : E.K) := fun m hm =>
    artin_galois_prop_lem_3028 (by have := hlt g; omega) (combinatorics_graph_prop_lem_1144 hm)
  have hlift : ∀ x : E.K, AlgOfSize g E.y x → AlgOfSize (G^[0] (G g)) E.y x :=
    fun x hx => artin_galois_prop_lem_3028 (hG g) hx
  have hfin : ∀ (n : ℕ) (x : E.K), n + 1 ≤ (g + 2) ^ (g + 2) + 1 →
      AlgOfSize (G^[n] (G g)) E.y x → AlgOfSize (G' g) E.y x := fun n x hn hx =>
    artin_galois_prop_lem_3028 (by rw [← Function.iterate_succ_apply]; exact abelian_heights_le_lem_1150 matrix_eq_zero_lem_168 hn) hx
  have hp : 1 ≤ 2 ^ g := Nat.one_le_two_pow
  refine ⟨fun w x hw ⟨a, b, ha, hb, polynomial_rings_eq_lem_496, hx⟩ => ?_, fun M hcard hM => ?_⟩
  · have hva := artin_galois_prop_of_mvpoly_poly_lem_342 hG hA (G g) w ha (fun l => hlift _ (hw l)) hc
    have hvb := artin_galois_prop_of_mvpoly_poly_lem_342 hG hA (G g) w hb (fun l => hlift _ (hw l)) hc
    have hinv : AlgOfSize (G^[2 * g + 1 + 2 ^ g + 1] (G g)) E.y (aeval w b)⁻¹ := by
      rw [Function.iterate_succ_apply']
      exact (hA E _ _ _ hvb hvb).2.2.2.1
    have hx' : x = aeval w a * (aeval w b)⁻¹ := by
      rw [← div_eq_mul_inv]
      exact eq_div_of_mul_eq polynomial_rings_eq_lem_496 (by rw [mul_comm, hx])
    rw [hx']
    refine hfin _ _ ?_ (combinatorics_graph_prop_lem_212 hG hA (G g) (Nat.le_succ _) le_rfl hva hinv).2
    have := combinatorics_graph_le_lem_90 (Nat.pow_le_pow_left (show 2 ≤ g + 2 by omega) g)
    omega
  · have mvpoly_poly_tot_deg_le_lem_206 : ∀ σ : Equiv.Perm ι, AlgOfSize (G^[g] (G g)) E.y (∏ i, M (σ i) i) := fun σ =>
      combinatorics_graph_prop_lem_632 hG (G g) (by simpa using hcard)
        (card_prod_mem_lem_56 hG hA (G g) _ _ (k := 0) (by exact_mod_cast hc 1 (by simp [hp]))
          fun i _ => hlift _ (hM _ _))
    have h_step_hyp_63322 : ∀ σ : Equiv.Perm ι, AlgOfSize (G^[0] (G g)) E.y ((σ.sign : ℤ) : E.K) :=
      fun σ => hc _ (by simp [hp])
    rw [Matrix.det_apply']
    have hfac : (Fintype.card ι).factorial ≤ (g + 2) ^ g :=
      (Nat.factorial_le hcard).trans
        ((Nat.factorial_le_pow g).trans (Nat.pow_le_pow_left (by omega) g))
    refine hfin (g + 1 + (Fintype.card ι).factorial) _ ?_ ?_
    · have := combinatorics_graph_le_lem_90 hfac
      omega
    · simpa [Fintype.card_perm] using card_sum_mem_lem_58 hG hA (G g) Finset.univ _
        (by exact_mod_cast hc 0 (by simp)) fun σ _ =>
          (combinatorics_graph_prop_lem_212 hG hA (G g) (Nat.zero_le g) le_rfl (h_step_hyp_63322 σ) (mvpoly_poly_tot_deg_le_lem_206 σ)).2

end Arithmetic2.V.EffectiveForm.PolynomialRingsNs10
