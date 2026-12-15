module
public import Proofs.PolynomialRings.PolynomialRingsNs2062PolynomialRings26
public import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe
public import Proofs.CombinatoricsGraph.EffectiveFormMvpolyPolySuppPart2

@[expose] public section

noncomputable section
namespace Arithmetic2.ArtinGaloisNs1256.PolynomialRingsNs1762
open MvPolynomial Arithmetic2.V.EffectiveForm

namespace PolynomialRingsNs2062

section Bounds
variable {σ : Type}

theorem mvpoly_poly_le_lem_296 {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : Bounded2 g P) : Bounded2 g' P :=
  (combinatorics_graph_eq_lem_6106 σ σ g g' P P).1 h hP

theorem mvpoly_poly_le_lem_74 {g : ℕ} {m : ℤ} (hm : m.natAbs ≤ 2 ^ g) : Bounded2 g (C m : MvPolynomial σ ℤ) :=
  (combinatorics_graph_eq_lem_6106 σ σ g g 0 0).2.2.2.1 m hm

theorem mvpoly_poly_eq_lem_1722 {N e b : ℕ} (h : N ^ e ≤ b) : Bounded2 b (C ((N : ℤ) ^ e) : MvPolynomial σ ℤ) := by
  refine mvpoly_poly_le_lem_74 ?_
  rw [Int.natAbs_pow, Int.natAbs_natCast]
  exact h.trans (Nat.lt_two_pow_self).le

theorem mvpoly_poly_eq_lem_34 (g : ℕ) : Bounded2 g (1 : MvPolynomial σ ℤ) := by
  have h := mvpoly_poly_le_lem_74 (σ := σ) (g := g) (m := 1) (by simpa using Nat.one_le_two_pow)
  rwa [C_1] at h

theorem mvpoly_poly_le_lem_90 (g : ℕ) : Bounded2 g (0 : MvPolynomial σ ℤ) := (combinatorics_graph_eq_lem_6106 σ σ g g 0 0).2.1

theorem mvpoly_poly_tot_deg_eq_lem_20 {g : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded2 g P) : Bounded2 g (-P) :=
  (combinatorics_graph_eq_lem_6106 σ σ g g P P).2.2.2.2.1 hP

theorem polynomial_rings_prop_of_mvpoly_poly_lem_300 {g g' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : Bounded2 g P) (hQ : Bounded2 g' Q) :
    Bounded2 (g + g') (P * Q) :=
  (combinatorics_graph_eq_lem_6106 σ σ g g' P Q).2.2.2.2.2.2.1 hP hQ

theorem polynomial_rings_prop_of_mvpoly_poly_lem_318 {g : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded2 g P) (k : ℕ) : Bounded2 (k * g) (P ^ k) :=
  (combinatorics_graph_eq_lem_6106 σ σ g g P P).2.2.2.2.2.2.2.1 hP k

end Bounds

theorem artin_galois_prop_lem_278 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : AlgOfSize g y x) : AlgOfSize g' y x := by
  obtain ⟨H, hH, hb, he⟩ := hx
  exact ⟨H, hH, mvpoly_poly_le_lem_296 h hb, he⟩

theorem artin_galois_prop_lem_1916 {E : ArtinGaloisNs758} {ι : Type} [Fintype ι] {w : ι → E.K} {g g' : ℕ} (h : g ≤ g') (hw : E.ConvexMeasureNs1988 g w) :
    E.ConvexMeasureNs1988 g' w :=
  ⟨hw.1.trans h, hw.2.1.trans h, fun l => artin_galois_prop_lem_278 h (hw.2.2 l)⟩

theorem artin_galois_prop_of_mvpoly_poly_lem_342 {G : ℕ → ℕ} (hS : ConvexMeasureNs2232 G) (E : ArtinGaloisNs758) {ι : Type} (w : ι → E.K) {g' : ℕ}
    (hw : ∀ l, AlgOfSize g' E.y (w l)) {q : MvPolynomial ι ℤ} (hq : Bounded2 g' q) :
    AlgOfSize (G g') E.y (aeval w q) :=
  (hS.1.2.1 E g' ι).1 w _ hw ⟨q, 1, hq, mvpoly_poly_eq_lem_34 g', by simp, by simp⟩

theorem artin_galois_eq_of_mvpoly_poly_lem_140 {K ι σ : Type} [CommRing K] (w : ι → K) (base : σ → MvPolynomial ι ℤ)
    (Q : MvPolynomial σ ℤ) : aeval w (aeval base Q) = aeval (fun j => aeval w (base j)) Q := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ => simp only [map_add, hP, hQ]
  | mul_X P j hP => simp only [map_mul, hP, aeval_X]

theorem artin_galois_eq_of_mvpoly_poly_lem_80 {K ι σ : Type} [CommRing K] (w : ι → K) (base : σ → MvPolynomial ι ℤ)
    (x : MvPolynomial ι ℤ) (q : Polynomial (MvPolynomial σ ℤ)) :
    aeval w (q.eval₂ (aeval base).toRingHom x) =
      q.eval₂ (aeval fun j => aeval w (base j)).toRingHom (aeval w x) := by
  rw [Polynomial.eval₂_eq_sum_range, Polynomial.eval₂_eq_sum_range, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, map_pow]
  congr 1
  exact artin_galois_eq_of_mvpoly_poly_lem_140 w base _

theorem artin_galois_mem_of_mvpoly_poly_lem_2 {K ι : Type} [Field K] [CharZero K] (c : ι → K) (Q : MvPolynomial ι ℤ) :
    aeval c Q ∈ matrixLinearDef_1596 c := by
  induction Q using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C, algebraMap_int_eq, eq_intCast]
    exact intCast_mem _ a
  | add P Q hP hQ => rw [map_add]; exact add_mem hP hQ
  | mul_X P j hP => rw [map_mul, aeval_X]; exact mul_mem hP (Algebra.subset_adjoin ⟨j, rfl⟩)

section convexMeasureDef_66
variable {σ : Type}

def mvpolyPolyNatDegDef_6 (D N : ℕ) (A : Fin D → MvPolynomial σ ℤ) : Polynomial (MvPolynomial σ ℤ) :=
  Polynomial.X ^ D - ∑ i : Fin D, Polynomial.C (C ((N : ℤ) ^ (D - 1 - (i : ℕ))) * A i) * Polynomial.X ^ (i : ℕ)

theorem nat_deg_eq_of_mvpoly_poly_lem_16 (D N : ℕ) (A : Fin D → MvPolynomial σ ℤ) :
    (mvpolyPolyNatDegDef_6 D N A).Monic ∧ (mvpolyPolyNatDegDef_6 D N A).natDegree = D := by
  have hlt : (∑ i : Fin D, Polynomial.C (C ((N : ℤ) ^ (D - 1 - (i : ℕ))) * A i) *
      Polynomial.X ^ (i : ℕ)).degree < (Polynomial.X ^ D : Polynomial (MvPolynomial σ ℤ)).degree := by
    rw [Polynomial.degree_X_pow]
    exact Polynomial.degree_sum_fin_lt _
  refine ⟨(Polynomial.monic_X_pow D).sub_of_left hlt, ?_⟩
  apply Polynomial.natDegree_eq_of_degree_eq_some
  rw [mvpolyPolyNatDegDef_6, Polynomial.degree_sub_eq_left_of_degree_lt hlt, Polynomial.degree_X_pow]

theorem coeff_prop_of_mvpoly_poly_lem_54 {D N b : ℕ} {A : Fin D → MvPolynomial σ ℤ}
    (hA : ∀ i : Fin D, Bounded2 b (C ((N : ℤ) ^ (D - 1 - (i : ℕ))) * A i)) (k : ℕ) :
    Bounded2 b ((mvpolyPolyNatDegDef_6 D N A).coeff k) := by
  rw [mvpolyPolyNatDegDef_6, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  by_cases hk : k < D
  · rw [Finset.sum_eq_single ⟨k, hk⟩ (fun j _ hj => by simp only [ite_eq_right_iff]; intro h; exact absurd (Fin.ext h.symm) hj)
      (by simp)]
    have h_le_hyp_5516 : k ≠ D := by omega
    simp only [h_le_hyp_5516, ↓reduceIte, zero_sub]
    exact mvpoly_poly_tot_deg_eq_lem_20 (hA ⟨k, hk⟩)
  · rw [Finset.sum_eq_zero (fun j _ => by simp only [ite_eq_right_iff]; intro h; omega), sub_zero]
    split_ifs
    · exact mvpoly_poly_eq_lem_34 b
    · exact mvpoly_poly_le_lem_90 b

theorem artin_galois_eq_zero_of_mvpoly_poly_lem_54 {K : Type} [CommRing K] (φ : MvPolynomial σ ℤ →+* K) {D N : ℕ} {A : Fin D → MvPolynomial σ ℤ}
    {a : Fin D → K} (hA : ∀ i, (N : K) * a i = φ (A i)) {p : K} (hp : p ^ D = ∑ i : Fin D, a i * p ^ (i : ℕ)) :
    (mvpolyPolyNatDegDef_6 D N A).eval₂ φ ((N : K) * p) = 0 := by
  have hC : ∀ e : ℕ, φ (C ((N : ℤ) ^ e)) = (N : K) ^ e := by
    intro e
    rw [map_pow C, map_pow φ, map_natCast C, map_natCast φ]
  have h_abs_hyp_36 : ∀ i : Fin D, φ (C ((N : ℤ) ^ (D - 1 - (i : ℕ))) * A i) * ((N : K) * p) ^ (i : ℕ) =
      (N : K) ^ D * (a i * p ^ (i : ℕ)) := by
    intro i
    rw [map_mul, hC, ← hA, mul_pow]
    have hD : (N : K) ^ D = (N : K) ^ (D - 1 - (i : ℕ)) * (N : K) * (N : K) ^ (i : ℕ) := by
      rw [← pow_succ, ← pow_add]
      congr 1
      omega
    rw [hD]
    ring
  rw [mvpolyPolyNatDegDef_6, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_finsetSum]
  simp only [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow]
  rw [Finset.sum_congr rfl fun i _ => h_abs_hyp_36 i, ← Finset.mul_sum, ← hp, mul_pow, sub_self]

def IsMvpolyPolyCoeffLePred2 (e N : ℕ) (q : Polynomial (MvPolynomial σ ℤ)) : Polynomial (MvPolynomial σ ℤ) :=
  ∑ i ∈ Finset.range (e + 1), Polynomial.C (C ((N : ℤ) ^ (e - i)) * q.coeff i) * Polynomial.X ^ i

theorem artin_galois_eq_of_mvpoly_poly_lem_124 {K : Type} [CommRing K] (φ : MvPolynomial σ ℤ →+* K) {e : ℕ} (N : ℕ)
    {q : Polynomial (MvPolynomial σ ℤ)} (hq : q.natDegree ≤ e) (x : K) :
    (IsMvpolyPolyCoeffLePred2 e N q).eval₂ φ ((N : K) * x) = (N : K) ^ e * q.eval₂ φ x := by
  rw [IsMvpolyPolyCoeffLePred2, Polynomial.eval₂_finsetSum, Polynomial.eval₂_eq_sum_range' φ (Nat.lt_succ_of_le hq),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ e := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow, map_mul, map_pow C, map_pow φ,
    map_natCast C, map_natCast φ, mul_pow]
  have he : (N : K) ^ e = (N : K) ^ (e - i) * (N : K) ^ i := by
    rw [← pow_add]
    congr 1
    omega
  rw [he]
  ring

end convexMeasureDef_66
end PolynomialRingsNs2062

open PolynomialRingsNs2062 in
theorem mvpoly_poly_exists_lem_288 (G : ℕ → ℕ) (hG : CoreArithmeticNs3170 G) (hS : ConvexMeasureNs2232 G) (hM : ConvexMeasureNs34 G) (E : ArtinGaloisNs758) (g : ℕ) (ι : Type)
    [Fintype ι] (w : ι → E.K) (u : MvPolynomial ι ℤ) (hw : E.ConvexMeasureNs1988 g w) (hu : Bounded2 g u)
    (hζ : IsAlgebraic ℚ (aeval w u)) (M : ArtinGaloisNs80 (G g) w) :
    ∃ (N : ℕ) (W : Polynomial (MvPolynomial (Option (Fin M.dim)) ℤ)) (den : MvPolynomial (Fin M.dim) ℤ)
      (num : ι → Polynomial (MvPolynomial (Fin M.dim) ℤ)),
      0 < N ∧ N ≤ G^[40] g ∧ PolynomialRingsNs1488 (G^[40] g) W ∧ Bounded2 (G^[40] g) den ∧ den ≠ 0 ∧
      IsMvpolyPolyPropPred206 (aeval w u) (fun j => aeval w (M.base j)) ((N : E.K) * aeval w M.prim) W ∧
      ∀ l, aeval (fun j => aeval w (M.base j)) den * w l =
        (num l).eval₂ (aeval fun j => aeval w (M.base j)).toRingHom ((N : E.K) * aeval w M.prim) := by
  classical
  obtain ⟨hτ, -, hwl⟩ := hw
  obtain ⟨hdim, -, hbase, hprim, hnum, artin_galois_exists_of_submodule_matrix_lem, hden⟩ := M.size
  have hg1 : g ≤ G g := (hG.core_arithmetic_le_lem_36 g).le
  have hw1 : ∀ l, AlgOfSize (G g) E.y (w l) := fun l => artin_galois_prop_lem_278 hg1 (hwl l)
  set t : Fin M.dim → E.K := fun j => aeval w (M.base j) with ht
  set p : E.K := aeval w M.prim with hp
  set ζ : E.K := aeval w u with h_step_hyp_40152
  have hqp : M.minimal.eval₂ (aeval t).toRingHom p = 0 := by
    have h := (M.mvpoly_poly_fld_12 M.minimal).2 dvd_rfl
    rw [RingHom.mem_ker, artin_galois_eq_of_mvpoly_poly_lem_80] at h
    exact h
  obtain ⟨D, β, hD0, h_prod_le_hyp_10, hβ, h_sum_hyp_100, hind⟩ := sum_lt_of_mvpoly_poly_lem hζ M.indep M.minimal M.val_fld_4892 hqp
  have h_le_hyp_8456 : D ≤ G g := h_prod_le_hyp_10.trans artin_galois_exists_of_submodule_matrix_lem.1
  have hβ' : ∀ i, β i ∈ gen (fun o : Option (Fin M.dim) => o.elim ζ t) :=
    fun i => IntermediateField.algebra_adjoin_le_adjoin ℚ _ (hβ i)
  have norm_le_lem_26 : ∀ o : Option (Fin M.dim), AlgOfSize (G^[2] g) E.y (o.elim ζ t) := by
    intro o
    cases o with
    | none => exact artin_galois_prop_of_mvpoly_poly_lem_342 hS E w hw1 (mvpoly_poly_le_lem_296 hg1 hu)
    | some j => exact artin_galois_prop_of_mvpoly_poly_lem_342 hS E w hw1 (hbase j)
  have deriv_coeff_nat_deg_le_lem_6 : ∀ i ≤ D, AlgOfSize (G^[3] g) E.y (p ^ i) := by
    intro i hi
    have hb : Bounded2 (G^[2] g) (M.prim ^ i) :=
      mvpoly_poly_le_lem_296 (hG.tensor_liouville_le_lem_8 (i := 1) (hi.trans h_le_hyp_8456) le_rfl) (polynomial_rings_prop_of_mvpoly_poly_lem_318 hprim i)
    have h := artin_galois_prop_of_mvpoly_poly_lem_342 hS E w (fun l => artin_galois_prop_lem_278 (hG.core_arithmetic_le_lem_262 2 g) (hwl l)) hb
    rw [map_pow] at h
    exact h
  have hcF : E.ConvexMeasureNs1988 (G^[3] g) (fun o : Option (Fin M.dim) => o.elim ζ t) := by
    refine ⟨hτ.trans (hG.core_arithmetic_le_lem_262 3 g), ?_, fun o => artin_galois_prop_lem_278 (hG.core_arithmetic_le_lem_2330 (by norm_num) le_rfl) (norm_le_lem_26 o)⟩
    rw [Fintype.card_option, Fintype.card_fin]
    exact (Nat.succ_le_of_lt (lt_of_le_of_lt hdim (hG.core_arithmetic_le_lem_36 (G g)))).trans (hG.core_arithmetic_le_lem_2330 (i := 2) (by norm_num) le_rfl)
  have h_step_hyp_12176 : E.ConvexMeasureNs1988 (G^[3] g) (fun i : Fin D => p ^ (i : ℕ)) :=
    ⟨hτ.trans (hG.core_arithmetic_le_lem_262 3 g), by rw [Fintype.card_fin]; exact h_le_hyp_8456.trans (hG.core_arithmetic_le_lem_2330 (i := 1) (by norm_num) le_rfl),
      fun i => deriv_coeff_nat_deg_le_lem_6 i i.2.le⟩
  have h_mem_hyp_2074 : p ^ D ∈ Submodule.span (gen fun o : Option (Fin M.dim) => o.elim ζ t)
      (Set.range fun i : Fin D => p ^ (i : ℕ)) := by
    have h : p ^ D = ∑ i : Fin D, (⟨-β i, neg_mem (hβ' i)⟩ : gen fun o : Option (Fin M.dim) => o.elim ζ t) •
        p ^ (i : ℕ) := by
      rw [eq_neg_of_add_eq_zero_left h_sum_hyp_100, Finset.sum_range (fun i => β i * p ^ i), ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      change -(β i * p ^ (i : ℕ)) = (-β i) * p ^ (i : ℕ)
      ring
    rw [h]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  obtain ⟨a, ha, hpa⟩ := hS.1.2.2.2.2.2.1 E (G^[3] g) (Option (Fin M.dim)) (Fin D)
    (fun o : Option (Fin M.dim) => o.elim ζ t) (fun i : Fin D => p ^ (i : ℕ)) (p ^ D) hcF h_step_hyp_12176 (deriv_coeff_nat_deg_le_lem_6 D le_rfl) h_mem_hyp_2074
  have h_step_hyp_41164 : ∀ j : Fin D, a j = -β j := by
    have h0 := hind (fun i => if h : i < D then a ⟨i, h⟩ + β i else 0)
      (fun i hi => by simp only [hi, ↓reduceDIte]; exact add_mem (ha _).1 (hβ' i)) (by
        rw [Finset.sum_range (fun i => (if h : i < D then a ⟨i, h⟩ + β i else 0) * p ^ i)]
        simp only [Fin.is_lt, ↓reduceDIte, Fin.eta, add_mul, Finset.sum_add_distrib]
        rw [← hpa, ← Finset.sum_range (fun i => β i * p ^ i)]
        exact h_sum_hyp_100)
    intro j
    have h := h0 j j.2
    simp only [Fin.is_lt, ↓reduceDIte, Fin.eta] at h
    exact eq_neg_of_add_eq_zero_left h
  have h1 : AlgOfSize (G^[2] g) E.y (1 : E.K) := by
    have h := artin_galois_prop_of_mvpoly_poly_lem_342 hS E w hw1 (mvpoly_poly_eq_lem_34 (G g))
    rw [map_one] at h
    exact h
  have h0 : AlgOfSize (G^[2] g) E.y (0 : E.K) := by
    have h := artin_galois_prop_of_mvpoly_poly_lem_342 hS E w hw1 (mvpoly_poly_le_lem_90 (G g))
    rw [map_zero] at h
    exact h
  have h_le_hyp_12202 : G^[2] g ≤ G^[4] g := hG.core_arithmetic_le_lem_2330 (by norm_num) le_rfl
  have h_le_hyp_3528 : D ≤ G^[4] g := h_le_hyp_8456.trans (hG.core_arithmetic_le_lem_2330 (i := 1) (by norm_num) le_rfl)
  have h_step_hyp_31844 : E.ConvexMeasureNs1988 (G^[4] g) (fun prodDef_92 : Fin D × Fin D => if prodDef_92.1 = prodDef_92.2 then (1 : E.K) else 0) := by
    refine ⟨hτ.trans (hG.core_arithmetic_le_lem_262 4 g), ?_, fun prodDef_92 => ?_⟩
    · rw [Fintype.card_prod, Fintype.card_fin]
      exact (hG.tensor_liouville_le_lem_8 (i := 1) h_le_hyp_8456 h_le_hyp_8456).trans h_le_hyp_12202
    · show AlgOfSize (G^[4] g) E.y (if prodDef_92.1 = prodDef_92.2 then (1 : E.K) else 0)
      split_ifs
      · exact artin_galois_prop_lem_278 h_le_hyp_12202 h1
      · exact artin_galois_prop_lem_278 h_le_hyp_12202 h0
  have haF : E.ConvexMeasureNs1988 (G^[4] g) a :=
    ⟨hτ.trans (hG.core_arithmetic_le_lem_262 4 g), by rw [Fintype.card_fin]; exact h_le_hyp_3528, fun j => (ha j).2⟩
  obtain ⟨N, A, val_fld_4070, h_abs_le_hyp_192, h_log_hyp_526, h_mem_hyp_2742⟩ := hM E (G^[4] g) (Option (Fin M.dim)) (Fin D) (Fin D)
    (fun o : Option (Fin M.dim) => o.elim ζ t) (fun prodDef_92 : Fin D × Fin D => if prodDef_92.1 = prodDef_92.2 then (1 : E.K) else 0) a
    (artin_galois_prop_lem_1916 (hG.core_arithmetic_le_lem_2330 (by norm_num) le_rfl) hcF) h_step_hyp_31844 haF (by rw [Fintype.card_fin]; exact h_le_hyp_3528)
    ⟨fun j => ⟨-β j, neg_mem (hβ j)⟩, fun s => by simp [h_step_hyp_41164 s]⟩
  have hA' : ∀ s, (N : E.K) * a s = (aeval fun o : Option (Fin M.dim) => o.elim ζ t).toRingHom (A s) := by
    intro s
    rw [h_mem_hyp_2742 s]
    simp
  have val_fld_3076 : N ≤ G^[5] g := h_abs_le_hyp_192
  have h_exp_hyp_102 : ∀ e ≤ G^[5] g, N ^ e ≤ G^[6] g := fun e he => hG.artin_galois_le_of_nat_deg_lem val_fld_3076 he
  have val_fld_802 : D ≤ G^[5] g := h_le_hyp_8456.trans (hG.core_arithmetic_le_lem_2330 (i := 1) (by norm_num) le_rfl)
  have val_fld_3692 : G g ≤ G^[5] g := hG.core_arithmetic_le_lem_2330 (i := 1) (by norm_num) le_rfl
  have h_le_hyp_11184 : ∀ x y, x ≤ G^[6] g → y ≤ G^[6] g → x + y ≤ G^[40] g :=
    fun x y hx hy => hG.up (hG.log_le_lem_14 hx hy) (by norm_num)
  obtain ⟨h_step_hyp_59764, h_nat_deg_eq_hyp⟩ := nat_deg_eq_of_mvpoly_poly_lem_16 D N A
  refine ⟨N, mvpolyPolyNatDegDef_6 D N A, C ((N : ℤ) ^ G g) * M.den, fun l => IsMvpolyPolyCoeffLePred2 (G g) N (M.num l), val_fld_4070,
    hG.up val_fld_3076 (by norm_num), ⟨?_, fun k => ?_⟩, ?_, ?_, ⟨h_step_hyp_59764, by rw [h_nat_deg_eq_hyp]; exact hD0, ?_, ?_⟩, fun l => ?_⟩
  · rw [h_nat_deg_eq_hyp]
    exact h_le_hyp_8456.trans (hG.core_arithmetic_le_lem_2330 (i := 1) (by norm_num) le_rfl)
  · refine coeff_prop_of_mvpoly_poly_lem_54 (fun i => ?_) k
    refine mvpoly_poly_le_lem_296 (h_le_hyp_11184 _ _ le_rfl le_rfl) (polynomial_rings_prop_of_mvpoly_poly_lem_300 (mvpoly_poly_eq_lem_1722 ?_) (mvpoly_poly_le_lem_296 ?_ (h_log_hyp_526 i)))
    · exact (Nat.pow_le_pow_right val_fld_4070 (by omega)).trans (h_exp_hyp_102 D val_fld_802)
    · exact hG.core_arithmetic_le_lem_2330 (i := 5) (by norm_num) le_rfl
  · refine mvpoly_poly_le_lem_296 (h_le_hyp_11184 _ _ le_rfl le_rfl) (polynomial_rings_prop_of_mvpoly_poly_lem_300 (mvpoly_poly_eq_lem_1722 (h_exp_hyp_102 _ val_fld_3692)) (mvpoly_poly_le_lem_296 ?_ hden))
    exact hG.core_arithmetic_le_lem_2330 (i := 1) (by norm_num) le_rfl
  · refine mul_ne_zero ?_ M.den_ne_zero
    rw [Ne, C_eq_zero]
    exact pow_ne_zero _ (Nat.cast_ne_zero.2 val_fld_4070.ne')
  · exact artin_galois_eq_zero_of_mvpoly_poly_lem_54 _ hA' hpa
  · intro R hR h_step_hyp_58844 k _ ω hω
    rw [h_nat_deg_eq_hyp] at hR
    have h_step_hyp_40776 : ∀ i < D, aeval (fun o : Option (Fin M.dim) => o.elim ζ t) (R.coeff i) = 0 := by
      have h := hind (fun i => aeval (fun o : Option (Fin M.dim) => o.elim ζ t) (R.coeff i) * (N : E.K) ^ i)
        (fun i _ => mul_mem (IntermediateField.algebra_adjoin_le_adjoin ℚ _ (artin_galois_mem_of_mvpoly_poly_lem_2 _ _))
          (pow_mem (natCast_mem _ N) i)) (by
          have hR' := h_step_hyp_58844
          unfold abelianHeightsDef_36 at hR'
          rw [Polynomial.eval₂_eq_sum_range' _ hR] at hR'
          rw [← hR']
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [mul_pow]
          simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
          ring)
      intro i hi
      exact (mul_eq_zero.1 (h i hi)).resolve_right (pow_ne_zero _ (Nat.cast_ne_zero.2 val_fld_4070.ne'))
    refine Polynomial.ext fun i => ?_
    rw [Polynomial.coeff_map, Polynomial.coeff_zero]
    by_cases hi : i < D
    · exact polynomial_rings_eq_zero_of_mvpoly_poly_lem_198 hζ M.indep (h_step_hyp_40776 i hi) k ω hω
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), map_zero]
  · have hdl := M.den_mul l
    rw [RingHom.mem_ker, map_sub, map_mul, artin_galois_eq_of_mvpoly_poly_lem_140, aeval_X, artin_galois_eq_of_mvpoly_poly_lem_80, sub_eq_zero] at hdl
    rw [artin_galois_eq_of_mvpoly_poly_lem_124 _ N (hnum l).2.1 p, ← hdl, map_mul, aeval_C]
    simp only [algebraMap_int_eq, eq_intCast, Int.cast_pow, Int.cast_natCast]
    ring

end Arithmetic2.ArtinGaloisNs1256.PolynomialRingsNs1762
