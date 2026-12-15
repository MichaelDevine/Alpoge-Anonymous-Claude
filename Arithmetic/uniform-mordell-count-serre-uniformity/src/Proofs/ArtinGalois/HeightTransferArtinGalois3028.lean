module

public import Proofs.PolynomialRings.HeightTransferNcardAbsStruct10
import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe

@[expose] public section

noncomputable section
namespace Arithmetic2.V.MatrixLinearNs768.HeightTransfer
open Arithmetic2.V.EffectiveForm

namespace ArtinGaloisNs2460

theorem artin_galois_prop_lem_3028 {g g' : ℕ} (h : g ≤ g') {τ K : Type} [CommRing K] {y : τ → K} {x : K}
    (hx : AlgOfSize g y x) : AlgOfSize g' y x := by
  obtain ⟨H, hH, ⟨hd, hs⟩, he⟩ := hx
  exact ⟨H, hH, ⟨hd.trans h, hs.trans (Nat.pow_le_pow_right two_pos h)⟩, he⟩

theorem artin_galois_prop_lem_1888 {E : ArtinGaloisNs758} {g g' : ℕ} (h : g ≤ g') {ι : Type} [Fintype ι] {w : ι → E.K} (hw : E.ConvexMeasureNs1988 g w) :
    E.ConvexMeasureNs1988 g' w :=
  ⟨hw.1.trans h, hw.2.1.trans h, fun l => artin_galois_prop_lem_3028 h (hw.2.2 l)⟩

theorem mvpoly_poly_prop_lem_302 {σ : Type} (j : σ) {i g : ℕ} (h : i ≤ g) :
    Bounded2 g (MvPolynomial.X j ^ i : MvPolynomial σ ℤ) := by
  classical
  rw [MvPolynomial.X_pow_eq_monomial]
  refine ⟨?_, ?_⟩
  · rw [MvPolynomial.totalDegree_monomial _ one_ne_zero]
    simpa using h
  · simp only [MvPolynomial.support_monomial, one_ne_zero, ↓reduceIte, Finset.sum_singleton,
      MvPolynomial.coeff_monomial, Int.natAbs_one]
    exact Nat.one_le_two_pow

theorem mvpoly_poly_eq_lem_34 {σ : Type} (g : ℕ) : Bounded2 g (1 : MvPolynomial σ ℤ) := by
  classical
  refine ⟨by simp, ?_⟩
  rw [← MvPolynomial.C_1]
  simp only [MvPolynomial.support_C, one_ne_zero, ↓reduceIte, Finset.sum_singleton, MvPolynomial.coeff_C,
    Int.natAbs_one]
  exact Nat.one_le_two_pow

theorem nat_deg_abs_le_lem_2 {G : ℕ → ℕ} (hL : PolynomialRingsNs10.CoreArithmeticNs134 G) (E : ArtinGaloisNs758) (g : ℕ) {γ : Type} [Fintype γ] {c : γ → E.K}
    {x : E.K} (hc : E.ConvexMeasureNs1988 g c) (hx : AlgOfSize g E.y x) (halg : IsAlgebraic (gen c) x) :
    (minpoly (gen c) x).natDegree ≤ G g := by
  let z : Empty → E.K := fun e => e.elim
  have hz : E.ConvexMeasureNs1988 g z := ⟨hc.1, by simp, fun l => l.elim⟩
  have hint : IsIntegral (Algebra.adjoin (gen c) (Set.range z)) x := halg.isIntegral.tower_top
  obtain ⟨W, h_step_hyp_18768, IsPolyCoeffNatDegLePred6, -, hW⟩ := hL.2.2.2.2.2.2.2.2.2.2.1 E g γ Empty c z x hc hz hx hint
  let e : MvPolynomial Empty (gen c) →+* gen c := (MvPolynomial.isEmptyAlgEquiv (gen c) Empty).toRingHom
  have he : (algebraMap (gen c) E.K).comp e = (MvPolynomial.aeval z).toRingHom :=
    MvPolynomial.ringHom_ext (fun r => by simp [e]) (fun i => i.elim)
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : Polynomial.aeval x (W.map e) = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, he]
    exact hW
  have h_eq_hyp_6784 : (W.map e).Monic := h_step_hyp_18768.map e
  calc (minpoly (gen c) x).natDegree ≤ (W.map e).natDegree :=
        Polynomial.natDegree_le_of_dvd (minpoly.dvd _ x witt_subspace_prop_of_mvpoly_poly_lem_138) h_eq_hyp_6784.ne_zero
    _ = W.natDegree := h_step_hyp_18768.natDegree_map e
    _ ≤ G g := IsPolyCoeffNatDegLePred6

theorem coeff_nat_deg_eq_of_sum_lem {F K : Type} [Field F] [Field K] [Algebra F K] {x : K} (hx : IsIntegral F x) :
    ∑ i : Fin (minpoly F x).natDegree, (minpoly F x).coeff i • x ^ (i : ℕ) = -x ^ (minpoly F x).natDegree := by
  have h := minpoly.aeval F x
  rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ, (minpoly.monic hx).coeff_natDegree, one_smul] at h
  rw [Fin.sum_univ_eq_sum_range (fun i => (minpoly F x).coeff i • x ^ i)]
  exact eq_neg_of_add_eq_zero_left h

end ArtinGaloisNs2460

open ArtinGaloisNs2460 in
theorem artin_galois_eq_lem_380 : IsPolynomialRingsEqPred382 := by
  intro G G' h_step_hyp_40434 hL E g γ _ c x hc hx halg
  have hG : CoreArithmeticNs3170 G := h_step_hyp_40434.1
  have hint : IsIntegral (gen c) x := halg.isIntegral
  have hn : (minpoly (gen c) x).natDegree ≤ G g := nat_deg_abs_le_lem_2 hL E g hc hx halg
  have hsum := coeff_nat_deg_eq_of_sum_lem hint
  set n := (minpoly (gen c) x).natDegree with h_step_hyp_57984
  have hg1 : g ≤ G g := (hG.core_arithmetic_le_lem_36 g).le
  have hg2 : G g ≤ G (G g) := (hG.core_arithmetic_le_lem_36 (G g)).le
  have h_le_hyp_2820 : G g ≤ G' g := h_step_hyp_40434.le (i := 1) le_rfl (by norm_num)
  refine ⟨hn.trans h_le_hyp_2820, ?_⟩
  have deriv_coeff_nat_deg_le_lem_6 : ∀ i ≤ n, AlgOfSize (G (G g)) E.y (x ^ i) := by
    intro i hi
    refine (hL.2.1 E (G g) (Fin 1)).1 ![x] (x ^ i) (fun l => ?_) ?_
    · fin_cases l
      exact artin_galois_prop_lem_3028 hg1 hx
    · refine ⟨MvPolynomial.X 0 ^ i, 1, mvpoly_poly_prop_lem_302 0 (hi.trans hn), mvpoly_poly_eq_lem_34 _, by simp, by simp⟩
  have hmem : x ^ n ∈ Submodule.span (gen c) (Set.range fun i : Fin n => x ^ (i : ℕ)) := by
    refine (Submodule.mem_span_range_iff_exists_fun _).2 ⟨fun i => -(minpoly (gen c) x).coeff i, ?_⟩
    simp only [neg_smul, Finset.sum_neg_distrib, hsum, neg_neg]
  have hzf : E.ConvexMeasureNs1988 (G (G g)) (fun i : Fin n => x ^ (i : ℕ)) :=
    ⟨hc.1.trans (hg1.trans hg2), by simpa using hn.trans hg2, fun l => deriv_coeff_nat_deg_le_lem_6 l l.2.le⟩
  obtain ⟨a, ha, hxa⟩ := hL.2.2.2.2.2.1 E (G (G g)) γ (Fin n) c (fun i : Fin n => x ^ (i : ℕ)) (x ^ n)
    (artin_galois_prop_lem_1888 (hg1.trans hg2) hc) hzf (deriv_coeff_nat_deg_le_lem_6 n le_rfl) hmem
  have hcoeff : ∀ i : Fin n, ((minpoly (gen c) x).coeff i : E.K) = -a i := by
    intro i
    have hb : ∑ j : Fin n, (⟨a j, (ha j).1⟩ : gen c) • x ^ (j : ℕ) = x ^ n := by
      rw [hxa]
      rfl
    have h0 := Fintype.linearIndependent_iff.1 (linearIndependent_pow (K := gen c) x)
      (fun j => (minpoly (gen c) x).coeff j + ⟨a j, (ha j).1⟩)
      (by rw [Finset.sum_congr rfl fun j _ => add_smul _ _ _, Finset.sum_add_distrib, hsum, hb, neg_add_cancel]) i
    have h1 := congrArg (fun t : gen c => (t : E.K)) h0
    simp only [IntermediateField.coe_add, IntermediateField.coe_zero] at h1
    exact eq_neg_of_add_eq_zero_left h1
  have h_step_hyp_42642 : ∀ f : E.K, AlgOfSize (G (G (G (G g)))) E.y f → AlgOfSize (G' g) E.y f :=
    fun f hf => artin_galois_prop_lem_3028 (h_step_hyp_40434.le (i := 4) le_rfl (by norm_num)) hf
  have hconst : ∀ m : ℤ, m.natAbs ≤ 1 → AlgOfSize (G' g) E.y (m : E.K) := fun m hm =>
    artin_galois_prop_lem_3028 (h_le_hyp_2820)
      ((hL.1 E g x x hx hx).2.2.2.2.2 m (hm.trans Nat.one_le_two_pow))
  intro k
  rcases lt_trichotomy k n with hk | rfl | hk
  · have := hcoeff ⟨k, hk⟩
    simp only at this
    rw [this]
    exact h_step_hyp_42642 _ ((hL.1 E _ _ _ (ha ⟨k, hk⟩).2 (ha ⟨k, hk⟩).2).2.2.1)
  · rw [(minpoly.monic hint).coeff_natDegree]
    simpa using hconst 1 le_rfl
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hk]
    simpa using hconst 0 (by norm_num)

end Arithmetic2.V.MatrixLinearNs768.HeightTransfer
