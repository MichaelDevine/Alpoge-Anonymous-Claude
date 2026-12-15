module
public import Proofs.PolynomialRings.FieldSized2
public import Proofs.ArtinGalois.ArtinGaloisNs3096ArtinGaloisNe
public import Proofs.PolynomialRings.ArtinGaloisNs2960PolynomialRingsLePart3
public import Proofs.WittSubspace.IsValidWittAuxiliaryPolyDegreeWittSubspaceLt

@[expose] public section

noncomputable section
namespace Arithmetic2.V.EffectiveForm.Field
open MvPolynomial Module Arithmetic2.V.ArtinGaloisNs3096
open Arithmetic2.WittSubspaceWeightNs10.Core (ArtinGaloisNs80)
open Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960 (mvpolyPolySuppDef_48 mvpoly_poly_le_lem_272 prod_le_of_mvpoly_poly_lem_6 sum_le_of_mvpoly_poly_lem_54 mvpoly_poly_supp_eq_zero_lem_6 mvpoly_poly_prod_le_lem_10)
open Fintype (card)

namespace ArtinGaloisNs532

theorem artin_galois_le_lem_2630 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {a b : ℕ} (h : a ≤ 4 * b + 4) : a ≤ G b := by
  have h2 : (b + 2) ^ 2 ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have := hG.2 b
  nlinarith

theorem artin_galois_le_lem_1792 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {a c b : ℕ} (ha : a ≤ b) (hc : c ≤ b) : a * c ≤ G b := by
  have h2 : (b + 2) ^ 2 ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have := hG.2 b
  nlinarith [Nat.mul_le_mul ha hc]

theorem combinatorics_graph_le_lem_1586 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {i j : ℕ} (h : i ≤ j) (b : ℕ) : G^[i] b ≤ G^[j] b := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  rw [add_comm, Function.iterate_add_apply]
  induction d with
  | zero => exact le_rfl
  | succ d ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (artin_galois_le_lem_2630 hG (by omega))

theorem polynomial_rings_le_lem_506 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {a k b : ℕ} (h : a ≤ 4 * G^[k] b + 4) : a ≤ G^[k + 1] b := by
  rw [Function.iterate_succ_apply']
  exact artin_galois_le_lem_2630 hG h

theorem core_arithmetic_le_lem_6196 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {a c k b : ℕ} (ha : a ≤ G^[k] b) (hc : c ≤ G^[k] b) :
    a * c ≤ G^[k + 1] b := by
  rw [Function.iterate_succ_apply']
  exact artin_galois_le_lem_1792 hG ha hc

theorem witt_subspace_prop_of_mvpoly_poly_lem_190 {σ : Type} {a b : ℕ} {P : MvPolynomial σ ℤ} (h : a ≤ b) (hP : Bounded2 a P) : Bounded2 b P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

theorem artin_galois_prop_lem_3028 {τ K : Type} [CommRing K] {y : τ → K} {a b : ℕ} {x : K} (h : a ≤ b)
    (hx : AlgOfSize a y x) : AlgOfSize b y x := by
  obtain ⟨H, h0, hb, he⟩ := hx
  exact ⟨H, h0, witt_subspace_prop_of_mvpoly_poly_lem_190 h hb, he⟩

theorem mvpoly_poly_eq_lem_34 {σ : Type} (k : ℕ) : Bounded2 k (1 : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  show mvpolyPolySuppDef_48 (1 : MvPolynomial σ ℤ) ≤ 2 ^ k
  rw [mvpoly_poly_prod_le_lem_10]
  exact Nat.one_le_two_pow

theorem mvpoly_poly_le_lem_90 {σ : Type} (k : ℕ) : Bounded2 k (0 : MvPolynomial σ ℤ) := ⟨by simp, by simp⟩

theorem polynomial_rings_prop_of_mvpoly_poly_lem_300 {σ : Type} {a b : ℕ} {P Q : MvPolynomial σ ℤ} (hP : Bounded2 a P) (hQ : Bounded2 b Q) :
    Bounded2 (a + b) (P * Q) :=
  ⟨(totalDegree_mul P Q).trans (add_le_add hP.1 hQ.1),
    (mvpoly_poly_le_lem_272 P Q).trans (by rw [pow_add]; exact Nat.mul_le_mul hP.2 hQ.2)⟩

theorem prod_mem_of_mvpoly_poly_lem_12 {σ ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) {k : ℕ} (hf : ∀ i ∈ s, Bounded2 k (f i)) :
    Bounded2 (s.card * k) (∏ i ∈ s, f i) := by
  refine ⟨(totalDegree_finsetProd s f).trans ?_, (prod_le_of_mvpoly_poly_lem_6 s f).trans ?_⟩
  · simpa using Finset.sum_le_card_nsmul s _ k fun i hi => (hf i hi).1
  · refine (Finset.prod_le_pow_card s _ (2 ^ k) fun i hi => (hf i hi).2).trans (le_of_eq ?_)
    rw [← pow_mul, mul_comm]

theorem deriv_tot_deg_le_of_mvpoly_poly_lem_8 {σ : Type} (i : σ) (P : MvPolynomial σ ℤ) : mvpolyPolySuppDef_48 (pderiv i P) ≤ P.totalDegree * mvpolyPolySuppDef_48 P := by
  classical
  conv_lhs => rw [P.as_sum, map_sum]
  refine (sum_le_of_mvpoly_poly_lem_54 _ _).trans ?_
  rw [show mvpolyPolySuppDef_48 P = ∑ m ∈ P.support, (P.coeff m).natAbs from rfl, Finset.mul_sum]
  refine Finset.sum_le_sum fun m hm => ?_
  rw [pderiv_monomial, mvpoly_poly_supp_eq_zero_lem_6, Int.natAbs_mul, Int.natAbs_natCast, mul_comm]
  exact Nat.mul_le_mul_right _ ((Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960.polynomial_rings_le_lem_1352 m i).trans (le_totalDegree hm))

theorem deriv_prop_of_mvpoly_poly_lem_30 {σ : Type} {k : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded2 k P) (i : σ) :
    Bounded2 (2 * k) (pderiv i P) := by
  refine ⟨(Arithmetic2.WittSubspaceWeightNs10.IsValidWittAuxiliaryPolynomial.WittSubspaceDegreeNs2.deriv_tot_deg_le_of_mvpoly_poly_lem_30 i P).trans (hP.1.trans (by omega)), ?_⟩
  refine (deriv_tot_deg_le_of_mvpoly_poly_lem_8 i P).trans ?_
  rw [two_mul, pow_add]
  exact Nat.mul_le_mul (hP.1.trans (Nat.lt_two_pow_self).le) hP.2

theorem mvpoly_poly_supp_le_lem_30 {σ τ : Type} (f : σ → τ) (P : MvPolynomial σ ℤ) : mvpolyPolySuppDef_48 (rename f P) ≤ mvpolyPolySuppDef_48 P := by
  classical
  conv_lhs => rw [P.as_sum, map_sum]
  refine (sum_le_of_mvpoly_poly_lem_54 _ _).trans (le_of_eq (Finset.sum_congr rfl fun m _ => ?_))
  rw [rename_monomial, mvpoly_poly_supp_eq_zero_lem_6]


theorem witt_subspace_prop_of_mvpoly_poly_lem_18 {σ : Type} {a b : ℕ} {p : Polynomial (MvPolynomial σ ℤ)} (h : a ≤ b) (hp : PolynomialRingsNs1488 a p) :
    PolynomialRingsNs1488 b p :=
  ⟨hp.1.trans h, fun k => witt_subspace_prop_of_mvpoly_poly_lem_190 h (hp.2 k)⟩

theorem matrix_linear_eq_of_mvpoly_poly_lem_506 {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S) (Θ : S)
    (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) {n : ℕ} (hn : a.natDegree < n) :
    mvpolyPolyDef_1352 c x Θ a = aeval (fun o : Option (γ ⊕ ι) => o.elim Θ (Sum.elim c x))
      (∑ k ∈ Finset.range n, rename some (a.coeff k) * X none ^ k) := by
  rw [mvpolyPolyDef_1352, Polynomial.eval₂_eq_sum_range' _ hn, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul, map_pow, aeval_X, aeval_rename, polynomial_rings_eq_of_mvpoly_poly_lem_400]
  rfl

theorem mvpoly_poly_coeff_mem_lem_82 {σ : Type} (a : Polynomial (MvPolynomial σ ℤ)) (n b : ℕ) (ha : ∀ k, Bounded2 b (a.coeff k)) :
    Bounded2 (b + 2 * n) (∑ k ∈ Finset.range n, rename some (a.coeff k) * X none ^ k : MvPolynomial (Option σ) ℤ) := by
  refine ⟨(totalDegree_finsetSum _ _).trans (Finset.sup_le fun k hk => ?_), (sum_le_of_mvpoly_poly_lem_54 _ _).trans ?_⟩
  · refine (totalDegree_mul _ _).trans (add_le_add ((totalDegree_rename_le _ _).trans (ha k).1) ?_)
    rw [totalDegree_X_pow]
    have := Finset.mem_range.1 hk
    omega
  · calc ∑ k ∈ Finset.range n, mvpolyPolySuppDef_48 (rename some (a.coeff k) * X none ^ k : MvPolynomial (Option σ) ℤ)
        ≤ ∑ _k ∈ Finset.range n, 2 ^ b := Finset.sum_le_sum fun k _ => (mvpoly_poly_le_lem_272 _ _).trans (by
          rw [X_pow_eq_monomial, mvpoly_poly_supp_eq_zero_lem_6, Int.natAbs_one, mul_one]
          exact (mvpoly_poly_supp_le_lem_30 _ _).trans (ha k).2)
      _ = n * 2 ^ b := by simp
      _ ≤ 2 ^ (b + 2 * n) := by
        rw [pow_add, mul_comm]
        exact Nat.mul_le_mul_left _ ((Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_right two_pos (by omega)))

theorem poly_deriv_prop_of_mvpoly_lem_6 {σ : Type} {b : ℕ} {W : Polynomial (MvPolynomial σ ℤ)} (hW : PolynomialRingsNs1488 b W)
    (k : ℕ) : Bounded2 (2 * b) ((Polynomial.derivative W).coeff k) := by
  rw [Polynomial.coeff_derivative]
  by_cases h : W.coeff (k + 1) = 0
  · rw [h, zero_mul]
    exact mvpoly_poly_le_lem_90 _
  have hk : k + 1 ≤ b := (Polynomial.le_natDegree_of_ne_zero h).trans hW.1
  have hC : ((k : MvPolynomial σ ℤ) + 1) = C ((k + 1 : ℕ) : ℤ) := by simp
  have hQ : Bounded2 b ((k : MvPolynomial σ ℤ) + 1) := by
    rw [hC]
    refine ⟨by rw [totalDegree_C]; exact Nat.zero_le _, ?_⟩
    show mvpolyPolySuppDef_48 (C ((k + 1 : ℕ) : ℤ) : MvPolynomial σ ℤ) ≤ 2 ^ b
    rw [C_apply, mvpoly_poly_supp_eq_zero_lem_6, Int.natAbs_natCast]
    exact hk.trans Nat.lt_two_pow_self.le
  rw [two_mul]
  exact polynomial_rings_prop_of_mvpoly_poly_lem_300 (hW.2 (k + 1)) hQ

theorem polynomial_rings_prop_lem_1226 {g g' : ℕ} {X : PolynomialRingsNs44} {τ γ ι : Type} [Fintype τ] [Fintype γ] [Fintype ι] {y : τ → X.K}
    {c : γ → X.K} {w : ι → X.K} (h : g ≤ g') (hS : Sized2 g X y c w) : Sized2 g' X y c w :=
  ⟨hS.indep, hS.base, hS.top, hS.card_le.trans h, fun j => artin_galois_prop_lem_3028 h (hS.size.1 j),
    fun l => artin_galois_prop_lem_3028 h (hS.size.2.1 l), fun i => artin_galois_prop_lem_3028 h (hS.size.2.2 i)⟩

variable {G : ℕ → ℕ}

theorem polynomial_rings_prop_of_mvpoly_poly_lem_354 (witt_subspace_eq_of_mvpoly_poly_lem_350 : PolynomialRingsNs10.CoreArithmeticNs134 G) (E : ArtinGaloisNs758) {ι : Type} (w : ι → E.K) {k : ℕ}
    (hw : ∀ l, AlgOfSize k E.y (w l)) {P : MvPolynomial ι ℤ} (hP : Bounded2 k P) : AlgOfSize (G k) E.y (aeval w P) :=
  (witt_subspace_eq_of_mvpoly_poly_lem_350.2.1 E k ι).1 w _ hw ⟨P, 1, hP, mvpoly_poly_eq_lem_34 k, by simp, by simp⟩

theorem core_arithmetic_eq_lem_18248 (hG : CoreArithmeticNs3170 G) (witt_subspace_eq_of_mvpoly_poly_lem_350 : PolynomialRingsNs10.CoreArithmeticNs134 G) (deriv : IsPolynomialRingsEqPred1040 G) {g : ℕ} {X : PolynomialRingsNs44} {τ γ ι : Type}
    [Fintype τ] [Fintype γ] [Fintype ι] {y : τ → X.K} {c : γ → X.K} {w : ι → X.K} (hS : Sized2 g X y c w)
    (hs : 0 < X.s) (u : Fin X.s → X.K) (hu : ∀ i, AlgOfSize g y (u i)) :
    AlgOfSize (G^[4] g) y (abelianHeightsDef_608 X.D u) := by
  let E : ArtinGaloisNs758 := { K := X.K, τ := τ, y := y, indep := hS.indep }
  have hg : g ≤ G g := artin_galois_le_lem_2630 hG (by omega)
  have val_fld_2864 : AlgOfSize g y (X.T ⟨0, hs⟩) := hS.size.2.2 _
  have hconst : ∀ m : ℤ, m.natAbs ≤ 2 ^ g → AlgOfSize (G g) y (m : X.K) := fun m hm =>
    (witt_subspace_eq_of_mvpoly_poly_lem_350.1 E g _ _ val_fld_2864 val_fld_2864).2.2.2.2.2 m hm
  have h0 : AlgOfSize (G g) y (0 : X.K) := by simpa using hconst 0 (by simp)
  have h1 : AlgOfSize (G g) y (1 : X.K) := by simpa using hconst 1 (by simpa using Nat.one_le_two_pow)
  have hD : ∀ a x, AlgOfSize (G g) y x → AlgOfSize (G (G g)) y (X.D a x) := fun a x hx =>
    deriv (G g) X τ γ ι y c w (X.D a) (polynomial_rings_prop_lem_1226 hg hS)
      (fun j => by
        rw [X.vertical a (c j) (by rw [hS.base]; exact IntermediateField.subset_adjoin ℚ _ ⟨j, rfl⟩)]
        exact h0)
      (fun i => by
        rw [X.dual a i]
        split_ifs
        · exact h1
        · exact h0) x hx
  have hgg : G g ≤ G (G g) := artin_galois_le_lem_2630 hG (by omega)
  have hentry : ∀ a i, AlgOfSize (G (G (G g))) y (X.D a (u i) / u i) := fun a i => by
    rw [div_eq_mul_inv]
    exact (witt_subspace_eq_of_mvpoly_poly_lem_350.1 E _ _ _ (hD a _ (artin_galois_prop_lem_3028 hg (hu i)))
      (artin_galois_prop_lem_3028 hgg (witt_subspace_eq_of_mvpoly_poly_lem_350.1 E _ _ _ (hu i) (hu i)).2.2.2.1)).2.1
  have hcard : Fintype.card (Fin X.s) ≤ G (G (G g)) := by
    have := hS.card_le
    have h3 : G (G g) ≤ G (G (G g)) := artin_galois_le_lem_2630 hG (by omega)
    simp only [Fintype.card_fin]
    omega
  exact (witt_subspace_eq_of_mvpoly_poly_lem_350.2.1 E _ (Fin X.s)).2 _ hcard fun a i => hentry a i

end ArtinGaloisNs532

open ArtinGaloisNs532 in
theorem deriv_eq_lem_318 : ArtinGaloisNs532 := by
  intro free cover identities tree G G' hL witt_subspace_eq_of_mvpoly_poly_lem_350 deriv generator exchange g X τ γ ι _ _ _ y c w hS hs B _ ξ hB h_step_hyp_62314 hξ
  classical
  have hG := hL.1
  let E : ArtinGaloisNs758 := { K := X.K, τ := τ, y := y, indep := hS.indep }
  have lv : ∀ i j, i ≤ j → G^[i] g ≤ G^[j] g := fun i j h => combinatorics_graph_le_lem_1586 hG h g
  have up : ∀ {i j : ℕ} {x : X.K}, i ≤ j → AlgOfSize (G^[i] g) y x → AlgOfSize (G^[j] g) y x :=
    fun h hx => artin_galois_prop_lem_3028 (lv _ _ h) hx
  have core_arithmetic_le_lem_5026 : ∀ {j : ℕ} {x : X.K}, AlgOfSize g y x → AlgOfSize (G^[j] g) y x :=
    fun hx => artin_galois_prop_lem_3028 (lv 0 _ (Nat.zero_le _)) hx
  have hsg : X.s ≤ g := by have := hS.card_le; omega
  have h_step_hyp_10646 : card γ ≤ g := by have := hS.card_le; omega
  obtain ⟨B', _, η, root, par, rk, pos, hcard, h_step_hyp_1538, witt_subspace_prop_of_mvpoly_poly_lem_138, hT, hη, hrk, core_arithmetic_exists_lem_630, h_step_hyp_34904⟩ := tree X hs B ξ hξ
  have h_step_hyp_56530 : ∀ β i, AlgOfSize g y (η β i) := fun β i => by
    rcases h_step_hyp_1538 β i with h | ⟨β', i', h⟩
    · rw [h]
      exact hS.size.2.2 i
    · rw [h]
      exact h_step_hyp_62314 β' i'
  have val_fld_2864 : AlgOfSize g y (X.T ⟨0, hs⟩) := hS.size.2.2 _
  have matrix_linear_le_lem_796 : AlgOfSize (G^[1] g) y (1 : X.K) := by
    simpa using (witt_subspace_eq_of_mvpoly_poly_lem_350.1 E g _ _ val_fld_2864 val_fld_2864).2.2.2.2.2 1 (by simpa using Nat.one_le_two_pow)
  obtain ⟨ϑ, W, h_step_hyp_8928, h_step_hyp_44912, h_step_hyp_59764, hW, hW', artin_galois_exists_of_submodule_matrix_lem, hgen⟩ := generator g X τ γ ι y c w hS
  have hex : ∀ β, ∃ (P : MvPolynomial (γ ⊕ Option (Fin X.s)) ℤ) (n m : X.K), Bounded2 (G g) P ∧ n ≠ 0 ∧ m ≠ 0 ∧
      AlgOfSize (G^[3] g) y n ∧ AlgOfSize (G^[3] g) y m ∧ (β ≠ root →
      abelianHeightsDef_36 c (fun o : Option (Fin X.s) => o.elim (η (par β) (pos β)) (η β)) P = 0 ∧
      abelianHeightsDef_36 c (fun o : Option (Fin X.s) => o.elim (η (par β) (pos β)) (η β)) (pderiv (.inr none) P) = n ∧
      abelianHeightsDef_36 c (fun o : Option (Fin X.s) => o.elim (η (par β) (pos β)) (η β)) (pderiv (.inr (some (pos β))) P) = m ∧
      abelianHeightsDef_608 X.D (η (par β)) * η (par β) (pos β) * n = -(abelianHeightsDef_608 X.D (η β) * η β (pos β) * m)) := by
    intro β
    by_cases h : β = root
    · exact ⟨0, 1, 1, mvpoly_poly_le_lem_90 _, one_ne_zero, one_ne_zero, up (by norm_num) matrix_linear_le_lem_796, up (by norm_num) matrix_linear_le_lem_796,
        fun h' => absurd h h'⟩
    · obtain ⟨P, hPb, h0, h1, h2, h3⟩ := exchange g X τ γ ι y c w hS (η β) (η (par β)) (pos β)
        (fun i => ⟨h_step_hyp_56530 β i, h_step_hyp_56530 (par β) i⟩) (hη β).1 (hη (par β)).1 (core_arithmetic_exists_lem_630 β h).2
      have zmodDef_48 : ∀ Q : MvPolynomial (γ ⊕ Option (Fin X.s)) ℤ, Bounded2 (G^[2] g) Q → AlgOfSize (G^[3] g) y
          (abelianHeightsDef_36 c (fun o : Option (Fin X.s) => o.elim (η (par β) (pos β)) (η β)) Q) := fun Q hQ => by
        rw [polynomial_rings_eq_of_mvpoly_poly_lem_400]
        refine polynomial_rings_prop_of_mvpoly_poly_lem_354 witt_subspace_eq_of_mvpoly_poly_lem_350 E _ (fun l => ?_) hQ
        rcases l with j | (_ | i)
        · exact core_arithmetic_le_lem_5026 (j := 2) (hS.size.1 j)
        · exact core_arithmetic_le_lem_5026 (j := 2) (h_step_hyp_56530 _ _)
        · exact core_arithmetic_le_lem_5026 (j := 2) (h_step_hyp_56530 _ _)
      have hd : ∀ i, Bounded2 (G^[2] g) (pderiv i P) := fun i =>
        witt_subspace_prop_of_mvpoly_poly_lem_190 (polynomial_rings_le_lem_506 hG (k := 1) (b := g) (by simp only [Function.iterate_one]; omega))
          (deriv_prop_of_mvpoly_poly_lem_30 hPb i)
      exact ⟨P, _, _, hPb, h1, h2, zmodDef_48 _ (hd _), zmodDef_48 _ (hd _), fun _ => ⟨h0, rfl, rfl, h3⟩⟩
  choose P du h_step_hyp_4438 hPb h_step_hyp_31706 h_step_hyp_35884 h_step_hyp_48124 h_step_hyp_53268 hP using hex
  have hlj : ∀ β, AlgOfSize (G^[4] g) y (abelianHeightsDef_608 X.D (η β)) := fun β =>
    core_arithmetic_eq_lem_18248 hG witt_subspace_eq_of_mvpoly_poly_lem_350 deriv hS hs (η β) (h_step_hyp_56530 β)
  have h_step_hyp_45812 : AlgOfSize (G^[2] g) y ϑ := up (i := 1) (by norm_num) h_step_hyp_8928
  obtain ⟨a₀, h_ne_zero_hyp_1068, ha₀, ha₀', hsub, h_step_hyp_35556, h_step_hyp_33470⟩ : ∃ a₀ h_ne_zero_hyp_1068 : X.K, a₀ ≠ 0 ∧ h_ne_zero_hyp_1068 ≠ 0 ∧ a₀ - h_ne_zero_hyp_1068 = ϑ ∧
      AlgOfSize (G^[3] g) y a₀ ∧ AlgOfSize (G^[3] g) y h_ne_zero_hyp_1068 := by
    by_cases h : ϑ = 0
    · exact ⟨1, 1, one_ne_zero, one_ne_zero, by rw [h, sub_self], up (by norm_num) matrix_linear_le_lem_796, up (by norm_num) matrix_linear_le_lem_796⟩
    · refine ⟨ϑ + ϑ, ϑ, by rw [← two_mul]; exact mul_ne_zero two_ne_zero h, h, by ring,
        (witt_subspace_eq_of_mvpoly_poly_lem_350.1 E _ _ _ h_step_hyp_45812 h_step_hyp_45812).1, up (by norm_num) h_step_hyp_45812⟩
  have h_subset_hyp_32 : AlgOfSize (G^[3] g) y (mvpolyPolyDef_1352 c X.T ϑ (Polynomial.derivative W)) := by
    have hn : (Polynomial.derivative W).natDegree < W.natDegree + 1 :=
      (Polynomial.natDegree_derivative_le W).trans_lt (by omega)
    rw [matrix_linear_eq_of_mvpoly_poly_lem_506 c X.T ϑ _ hn]
    refine polynomial_rings_prop_of_mvpoly_poly_lem_354 witt_subspace_eq_of_mvpoly_poly_lem_350 E _ (fun o => ?_)
      (witt_subspace_prop_of_mvpoly_poly_lem_190 ?_ (mvpoly_poly_coeff_mem_lem_82 _ _ _ (poly_deriv_prop_of_mvpoly_lem_6 h_step_hyp_44912)))
    · rcases o with _ | j | i
      · exact h_step_hyp_45812
      · exact core_arithmetic_le_lem_5026 (j := 2) (hS.size.1 j)
      · exact core_arithmetic_le_lem_5026 (j := 2) (hS.size.2.2 i)
    · have := h_step_hyp_44912.1
      exact polynomial_rings_le_lem_506 hG (k := 1) (b := g) (by simp only [Function.iterate_one]; omega)
  let artinGaloisDef_162 : Finset X.K := (Finset.univ.image fun p : B' × Fin X.s => η p.1 p.2) ∪
    Finset.univ.image (fun β => abelianHeightsDef_608 X.D (η β)) ∪ Finset.univ.image du ∪ Finset.univ.image h_step_hyp_4438 ∪
      {mvpolyPolyDef_1352 c X.T ϑ (Polynomial.derivative W), a₀, h_ne_zero_hyp_1068}
  have h_step_hyp_53932 : ∀ x ∈ artinGaloisDef_162, x ≠ 0 ∧ AlgOfSize (G^[4] g) y x := by
    intro x hx
    simp only [artinGaloisDef_162, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton] at hx
    rcases hx with (((⟨p, rfl⟩ | ⟨β, rfl⟩) | ⟨β, rfl⟩) | ⟨β, rfl⟩) | rfl | rfl | rfl
    · exact ⟨(hη p.1).2.1 p.2, core_arithmetic_le_lem_5026 (h_step_hyp_56530 _ _)⟩
    · exact ⟨(hη β).1, hlj β⟩
    · exact ⟨h_step_hyp_31706 β, up (by norm_num) (h_step_hyp_48124 β)⟩
    · exact ⟨h_step_hyp_35884 β, up (by norm_num) (h_step_hyp_53268 β)⟩
    · exact ⟨hW', up (by norm_num) h_subset_hyp_32⟩
    · exact ⟨ha₀, up (by norm_num) h_step_hyp_35556⟩
    · exact ⟨ha₀', up (by norm_num) h_step_hyp_33470⟩
  let F₀ : Finset X.K := artinGaloisDef_162 ∪ artinGaloisDef_162.image (·⁻¹)
  have hF₀ : ∀ x ∈ F₀, x ≠ 0 ∧ x⁻¹ ∈ F₀ ∧ AlgOfSize (G^[5] g) y x := by
    intro x hx
    rcases Finset.mem_union.1 hx with h | h
    · exact ⟨(h_step_hyp_53932 x h).1, Finset.mem_union_right _ (Finset.mem_image_of_mem _ h), up (by norm_num) (h_step_hyp_53932 x h).2⟩
    · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 h
      refine ⟨inv_ne_zero (h_step_hyp_53932 z hz).1, by rw [inv_inv]; exact Finset.mem_union_left _ hz, ?_⟩
      exact (witt_subspace_eq_of_mvpoly_poly_lem_350.1 E _ _ _ (h_step_hyp_53932 z hz).2 (h_step_hyp_53932 z hz).2).2.2.2.1
  have h_mem_hyp_238 : ∀ x ∈ artinGaloisDef_162, x ∈ F₀ := fun x h => Finset.mem_union_left _ h
  have h_mem_hyp_2312 : ∀ β i, η β i ∈ F₀ := fun β i => h_mem_hyp_238 _ (Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ (β, i)))))))
  have h_step_hyp_51392 : ∀ β, (abelianHeightsDef_608 X.D (η β))⁻¹ ∈ F₀ := fun β => (hF₀ _ (h_mem_hyp_238 _ (Finset.mem_union_left _
    (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem _ (Finset.mem_univ β)))))))).2.1
  have h_step_hyp_14126 : ∀ β, (du β)⁻¹ ∈ F₀ := fun β => (hF₀ _ (h_mem_hyp_238 _ (Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ β))))))).2.1
  have h_step_hyp_24282 : ∀ β, (h_step_hyp_4438 β)⁻¹ ∈ F₀ := fun β => (hF₀ _ (h_mem_hyp_238 _ (Finset.mem_union_left _
    (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ β)))))).2.1
  have h_poly_deriv_mem_hyp : (mvpolyPolyDef_1352 c X.T ϑ (Polynomial.derivative W))⁻¹ ∈ F₀ :=
    (hF₀ _ (h_mem_hyp_238 _ (Finset.mem_union_right _ (Finset.mem_insert_self _ _)))).2.1
  have h_mem_hyp_3114 : a₀ ∈ F₀ :=
    h_mem_hyp_238 _ (Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
  have h_mem_hyp_1122 : h_ne_zero_hyp_1068 ∈ F₀ := h_mem_hyp_238 _ (Finset.mem_union_right _
    (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))))
  have h_val_hyp_114 : card B' ≤ G^[3] g := by
    have h1 : X.s + 1 ≤ G^[1] g := polynomial_rings_le_lem_506 hG (k := 0) (b := g) (by simp only [Function.iterate_zero_apply]; omega)
    have h2 : card B ≤ G^[1] g := polynomial_rings_le_lem_506 hG (k := 0) (b := g) (by simp only [Function.iterate_zero_apply]; omega)
    have h3 : (X.s + 1) * card B ≤ G^[2] g := core_arithmetic_le_lem_6196 hG h1 h2
    exact hcard.trans (polynomial_rings_le_lem_506 hG (k := 2) (b := g) (by omega))
  have h_card_le_hyp_70 : artinGaloisDef_162.card ≤ G^[5] g := by
    have h_le_hyp_13608 : X.s ≤ G^[3] g := hsg.trans (lv 0 3 (by norm_num))
    have h4 : card B' * X.s ≤ G^[4] g := core_arithmetic_le_lem_6196 hG h_val_hyp_114 h_le_hyp_13608
    have complex_analytic_lt_lem_12 := lv 3 4 (by norm_num)
    have hc : artinGaloisDef_162.card ≤ card B' * X.s + card B' + card B' + card B' + 3 := by
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ (Finset.card_le_three))
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ (Finset.card_image_le.trans (by simp)))
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ (Finset.card_image_le.trans (by simp)))
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ (Finset.card_image_le.trans (by simp)))
      exact Finset.card_image_le.trans (by simp)
    exact hc.trans (polynomial_rings_le_lem_506 hG (k := 4) (b := g) (by omega))
  have h_le_hyp_4490 : F₀.card ≤ G^[6] g := by
    have : F₀.card ≤ artinGaloisDef_162.card + artinGaloisDef_162.card := (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _)
    exact this.trans (polynomial_rings_le_lem_506 hG (k := 5) (b := g) (by omega))
  have hrep : ∀ f : {x // x ∈ F₀}, ∃ (q : MvPolynomial (γ ⊕ Fin X.s) ℤ)
      (a : Polynomial (MvPolynomial (γ ⊕ Fin X.s) ℤ)), Bounded2 (G^[6] g) q ∧ PolynomialRingsNs1488 (G^[6] g) a ∧
        abelianHeightsDef_36 c X.T q ≠ 0 ∧ abelianHeightsDef_36 c X.T q * f.1 = mvpolyPolyDef_1352 c X.T ϑ a :=
    fun f => hgen (G^[5] g) (lv 0 5 (by norm_num)) f.1 (hF₀ f.1 f.2).2.2
  choose q num hqb h_step_hyp_7644 hq hnum using hrep
  have h_step_hyp_46576 : ∀ p r, mvpolyPolyDef_1352 c X.T ϑ (p * Polynomial.C r) = mvpolyPolyDef_1352 c X.T ϑ p * abelianHeightsDef_36 c X.T r := fun p r => by
    simp only [mvpolyPolyDef_1352, Polynomial.eval₂_mul, Polynomial.eval₂_C]
  have h_dvd_hyp_186 : F₀.card * G^[6] g ≤ G^[7] g := core_arithmetic_le_lem_6196 hG h_le_hyp_4490 le_rfl
  obtain ⟨dl, h_step_hyp_33048, h_step_hyp_31108, h_step_hyp_4116⟩ : ∃ dl : MvPolynomial (γ ⊕ Fin X.s) ℤ, Bounded2 (G^[7] g) dl ∧
      abelianHeightsDef_36 c X.T dl ≠ 0 ∧ ∀ f : {x // x ∈ F₀}, ∃ p, PolynomialRingsNs1488 (G^[8] g) p ∧
        abelianHeightsDef_36 c X.T dl * f.1 = mvpolyPolyDef_1352 c X.T ϑ p := by
    refine ⟨∏ f' : {x // x ∈ F₀}, q f', ?_, ?_,
      fun f => ⟨num f * Polynomial.C (∏ f' ∈ Finset.univ.erase f, q f'), ?_, ?_⟩⟩
    · refine witt_subspace_prop_of_mvpoly_poly_lem_190 ?_ (prod_mem_of_mvpoly_poly_lem_12 Finset.univ q fun i _ => hqb i)
      simpa using h_dvd_hyp_186
    · rw [map_prod]
      exact Finset.prod_ne_zero_iff.2 fun f' _ => hq f'
    · have he : (Finset.univ.erase f).card * G^[6] g ≤ G^[7] g :=
        (Nat.mul_le_mul_right _ (Finset.card_erase_le.trans (by simp))).trans h_dvd_hyp_186
      have h_le_hyp_11184 := lv 6 7 (by norm_num)
      have h_dvd_hyp_98 : G^[6] g + (Finset.univ.erase f).card * G^[6] g ≤ G^[8] g :=
        polynomial_rings_le_lem_506 hG (k := 7) (b := g) (by omega)
      refine ⟨(Polynomial.natDegree_mul_C_le _ _).trans ((h_step_hyp_7644 f).1.trans (h_le_hyp_11184.trans (lv 7 8 (by norm_num)))),
        fun k => ?_⟩
      rw [Polynomial.coeff_mul_C]
      exact witt_subspace_prop_of_mvpoly_poly_lem_190 h_dvd_hyp_98 (polynomial_rings_prop_of_mvpoly_poly_lem_300 ((h_step_hyp_7644 f).2 k) (prod_mem_of_mvpoly_poly_lem_12 _ _ fun i _ => hqb i))
    · rw [map_prod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ f), h_step_hyp_46576, ← hnum, map_prod]
      ring
  have hcases : ∀ x ∈ F₀ ∪ {abelianHeightsDef_36 c X.T dl, (abelianHeightsDef_36 c X.T dl)⁻¹},
      x ∈ F₀ ∨ x = abelianHeightsDef_36 c X.T dl ∨ x = (abelianHeightsDef_36 c X.T dl)⁻¹ := fun x hx =>
    (Finset.mem_union.1 hx).imp_right fun h => (Finset.mem_insert.1 h).imp_right Finset.mem_singleton.1
  obtain ⟨F, h_mem_hyp_2550, h_step_hyp_15900, h_mem_hyp_482, hF0, h_cont_hyp_136, hFc⟩ : ∃ F : Finset X.K, (∀ x ∈ F₀, x ∈ F) ∧
      (abelianHeightsDef_36 c X.T dl)⁻¹ ∈ F ∧ (∀ x ∈ F, x ∈ F₀ ∨ x = abelianHeightsDef_36 c X.T dl ∨ x = (abelianHeightsDef_36 c X.T dl)⁻¹) ∧
      (∀ x ∈ F, x ≠ 0) ∧ (∀ x ∈ F, x⁻¹ ∈ F) ∧ F.card ≤ F₀.card + 2 := by
    refine ⟨F₀ ∪ {abelianHeightsDef_36 c X.T dl, (abelianHeightsDef_36 c X.T dl)⁻¹}, fun x hx => Finset.mem_union_left _ hx,
      Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)), hcases, ?_, ?_,
      (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_le_two _)⟩
    · intro x hx
      rcases hcases x hx with h | rfl | rfl
      · exact (hF₀ x h).1
      · exact h_step_hyp_31108
      · exact inv_ne_zero h_step_hyp_31108
    · intro x hx
      rcases hcases x hx with h | rfl | rfl
      · exact Finset.mem_union_left _ (hF₀ x h).2.1
      · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      · rw [inv_inv]
        exact Finset.mem_union_right _ (Finset.mem_insert_self _ _)
  have h_eq_hyp_7878 := lv 7 8 (by norm_num)
  have h_le_hyp_4608 : ∀ f : {x // x ∈ F}, ∃ p, PolynomialRingsNs1488 (G^[8] g) p ∧ abelianHeightsDef_36 c X.T dl * f.1 = mvpolyPolyDef_1352 c X.T ϑ p := by
    intro f
    rcases h_mem_hyp_482 f.1 f.2 with h | h | h
    · exact h_step_hyp_4116 ⟨f.1, h⟩
    · refine ⟨Polynomial.C (dl * dl), ⟨by rw [Polynomial.natDegree_C]; exact Nat.zero_le _, fun k => ?_⟩, ?_⟩
      · rw [Polynomial.coeff_C]
        split_ifs
        · exact witt_subspace_prop_of_mvpoly_poly_lem_190 (polynomial_rings_le_lem_506 hG (k := 7) (b := g) (by omega)) (polynomial_rings_prop_of_mvpoly_poly_lem_300 h_step_hyp_33048 h_step_hyp_33048)
        · exact mvpoly_poly_le_lem_90 _
      · rw [h]
        show _ = Polynomial.eval₂ (abelianHeightsDef_36 c X.T) ϑ (Polynomial.C (dl * dl))
        rw [Polynomial.eval₂_C, map_mul]
    · refine ⟨1, ⟨by simp, fun k => ?_⟩, ?_⟩
      · rw [Polynomial.coeff_one]
        split_ifs
        · exact mvpoly_poly_eq_lem_34 _
        · exact mvpoly_poly_le_lem_90 _
      · rw [h, mul_inv_cancel₀ h_step_hyp_31108]
        simp only [mvpolyPolyDef_1352, Polynomial.eval₂_one]
  choose el h_step_hyp_30542 h_le_hyp_4608 using h_le_hyp_4608
  have h_step_hyp_25918 : AlgOfSize (G^[8] g) y (abelianHeightsDef_36 c X.T dl) := by
    rw [polynomial_rings_eq_of_mvpoly_poly_lem_400]
    refine polynomial_rings_prop_of_mvpoly_poly_lem_354 witt_subspace_eq_of_mvpoly_poly_lem_350 E _ (fun l => ?_) h_step_hyp_33048
    rcases l with j | i
    · exact core_arithmetic_le_lem_5026 (j := 7) (hS.size.1 j)
    · exact core_arithmetic_le_lem_5026 (j := 7) (hS.size.2.2 i)
  have h_step_hyp_41462 : AlgOfSize (G^[9] g) y (abelianHeightsDef_36 c X.T dl)⁻¹ := (witt_subspace_eq_of_mvpoly_poly_lem_350.1 E _ _ _ h_step_hyp_25918 h_step_hyp_25918).2.2.2.1
  have h_eq_hyp_6070 : G^[9] g ≤ G' g := (lv 9 99 (by norm_num)).trans (hL.2 g)
  have hFs : ∀ x ∈ F, AlgOfSize (G' g) y x := by
    intro x hx
    refine artin_galois_prop_lem_3028 h_eq_hyp_6070 ?_
    rcases h_mem_hyp_482 x hx with h | rfl | rfl
    · exact up (by norm_num) (hF₀ x h).2.2
    · exact up (by norm_num) h_step_hyp_25918
    · exact h_step_hyp_41462
  let 𝓜 : ArtinGaloisNs80 γ X.s {x // x ∈ F} B' :=
    { dl := dl
      W := W
      el := el
      mp := fun _ => Polynomial.X
      inv := fun f => ⟨f.1⁻¹, h_cont_hyp_136 f.1 f.2⟩
      fr := fun β i => ⟨η β i, h_mem_hyp_2550 _ (h_mem_hyp_2312 β i)⟩
      root := root
      par := par
      rk := rk
      pos := pos
      P := P
      u := fun β => ⟨(du β)⁻¹, h_mem_hyp_2550 _ (h_step_hyp_14126 β)⟩
      u' := fun β => ⟨(h_step_hyp_4438 β)⁻¹, h_mem_hyp_2550 _ (h_step_hyp_24282 β)⟩
      absDef_232 := fun β => ⟨(abelianHeightsDef_608 X.D (η β))⁻¹, h_mem_hyp_2550 _ (h_step_hyp_51392 β)⟩
      monic := ⟨h_step_hyp_59764, fun _ => Polynomial.monic_X⟩
      finrank_le_lem_280 := fun β => (hη β).2.2
      nat_deg_prop_of_poly_coeff_lem_2 := hrk
      step := fun β h => ⟨(core_arithmetic_exists_lem_630 β h).1, fun i hi => Subtype.ext ((core_arithmetic_exists_lem_630 β h).2 i hi)⟩ }
  have hmb : PolynomialRingsNs1628 (G' g) 𝓜 := by
    have h_step_hyp_41014 := lv 1 8 (by norm_num)
    have h_le_hyp_30 := lv 8 9 (by norm_num)
    refine ⟨?_, witt_subspace_prop_of_mvpoly_poly_lem_190 (h_eq_hyp_7878.trans (h_le_hyp_30.trans h_eq_hyp_6070)) h_step_hyp_33048,
      witt_subspace_prop_of_mvpoly_poly_lem_18 ((show G g ≤ G^[8] g from h_step_hyp_41014).trans (h_le_hyp_30.trans h_eq_hyp_6070)) h_step_hyp_44912,
      fun f => witt_subspace_prop_of_mvpoly_poly_lem_18 (h_le_hyp_30.trans h_eq_hyp_6070) (h_step_hyp_30542 f),
      fun β => witt_subspace_prop_of_mvpoly_poly_lem_190 ((show G g ≤ G^[8] g from h_step_hyp_41014).trans (h_le_hyp_30.trans h_eq_hyp_6070)) (hPb β)⟩
    have hΦ : Fintype.card {x // x ∈ F} = F.card := Fintype.card_coe F
    have h_eq_hyp_7046 := lv 0 6 (by norm_num)
    have h_eq_hyp_8478 := lv 3 6 (by norm_num)
    have h7 : X.s + card γ + F.card + card B' ≤ G^[7] g := polynomial_rings_le_lem_506 hG (k := 6) (b := g) (by
      simp only [Function.iterate_zero_apply] at h_eq_hyp_7046
      omega)
    show X.s + card γ + Fintype.card {x // x ∈ F} + card B' ≤ G' g
    rw [hΦ]
    exact h7.trans ((lv 7 9 (by norm_num)).trans h_eq_hyp_6070)
  let e : {x // x ∈ F} := ⟨_, h_mem_hyp_2550 _ h_poly_deriv_mem_hyp⟩
  have coreArithmeticDef_2274 : ArtinGaloisHelpersNs 𝓜 e c X.T ϑ Subtype.val := by
    refine ⟨inv_mul_cancel₀ hW', fun f => mul_inv_cancel₀ (hF0 f.1 f.2), fun i => congrFun witt_subspace_prop_of_mvpoly_poly_lem_138 i, ?_, ?_⟩
    · show (abelianHeightsDef_608 X.D (η root))⁻¹ = ∏ i, X.T i
      rw [witt_subspace_prop_of_mvpoly_poly_lem_138]
      exact inv_eq_of_mul_eq_one_right hT
    · intro β hβ
      obtain ⟨h0, h1, h2, h3⟩ := hP β hβ
      refine ⟨h0, ?_, ?_, artin_galois_eq_lem_280 (hη β).1 (hη (par β)).1 (h_step_hyp_31706 β) (h_step_hyp_35884 β) h3⟩
      · show (du β)⁻¹ * abelianHeightsDef_36 c (fun o : Option (Fin X.s) => o.elim (η (par β) (pos β)) (η β))
          (pderiv (.inr none) (P β)) = 1
        rw [h1]
        exact inv_mul_cancel₀ (h_step_hyp_31706 β)
      · show (h_step_hyp_4438 β)⁻¹ * abelianHeightsDef_36 c (fun o : Option (Fin X.s) => o.elim (η (par β) (pos β)) (η β))
          (pderiv (.inr (some (pos β))) (P β)) = 1
        rw [h2]
        exact inv_mul_cancel₀ (h_step_hyp_35884 β)
  have h_mem_hyp_1262 : ∀ j, c j ∈ X.κ := fun j => by
    rw [hS.base]
    exact IntermediateField.subset_adjoin ℚ _ ⟨j, rfl⟩
  have hspec : ∀ (S : Type) [CommRing S] (c' : γ → S) (T' : Fin X.s → S) (Θ : S) (v' : {x // x ∈ F} → S),
      MatrixLinearNs402 (primePrimeDef c) c' → IsUnit (abelianHeightsDef_36 c' T' 𝓜.dl) → mvpolyPolyDef_1352 c' T' Θ 𝓜.W = 0 →
      (∀ f, abelianHeightsDef_36 c' T' 𝓜.dl * v' f = mvpolyPolyDef_1352 c' T' Θ (𝓜.el f)) →
      MatrixLinearNs402 (primePrimeDef (mvpolyPolyDef_278 c X.T ϑ Subtype.val)) (mvpolyPolyDef_278 c' T' Θ v') :=
    fun S _ c' T' Θ v' hc' hunit hΘ hv' => cover X.K S γ (Fin X.s) {x // x ∈ F} 𝓜.dl W 𝓜.el c X.T ϑ Subtype.val c'
      T' Θ v' h_step_hyp_59764 artin_galois_exists_of_submodule_matrix_lem hW h_le_hyp_4608 (free X.K X.κ γ (Fin X.s) c X.T h_mem_hyp_1262 X.basis.1 S c' T' hc') hunit hΘ hv'
  let polynomialRingsDef_692 : {x // x ∈ F} := ⟨a₀, h_mem_hyp_2550 _ h_mem_hyp_3114⟩
  let sa' : {x // x ∈ F} := ⟨h_ne_zero_hyp_1068, h_mem_hyp_2550 _ h_mem_hyp_1122⟩
  let artin_galois_le_lem_2234 : {x // x ∈ F} := ⟨(abelianHeightsDef_36 c X.T dl)⁻¹, h_step_hyp_15900⟩
  refine ⟨{x // x ∈ F}, B', inferInstance, inferInstance, 𝓜, ϑ, Subtype.val, hmb,
    artin_galois_prop_lem_3028 ((lv 1 9 (by norm_num)).trans h_eq_hyp_6070) h_step_hyp_8928, fun f => hFs f.1 f.2, ?_, ?_, h_step_hyp_31108, hW, h_le_hyp_4608, ?_, ?_⟩
  · intro S _ c' T' Θ v' hc' hunit hΘ hv'
    have hS' := identities X.K S γ {x // x ∈ F} B' X.s 𝓜 e c X.T ϑ Subtype.val c' T' Θ v'
      (hspec S c' T' Θ v' hc' hunit hΘ hv') coreArithmeticDef_2274
    exact ⟨⟨⟨_, _, (mul_comm _ _).trans hS'.1, hS'.1⟩, rfl⟩, hS'.2⟩
  · refine ⟨polynomialRingsDef_692, sa', artin_galois_le_lem_2234, e, ?_⟩
    intro S _ c' T' Θ v' hc' hunit hΘ hv'
    have h_exists_hyp_278 := hspec S c' T' Θ v' hc' hunit hΘ hv'
    have h1 := h_exists_hyp_278 (MvPolynomial.X (Sum.inr (some polynomialRingsDef_692)) - MvPolynomial.X (Sum.inr (some sa')) -
      MvPolynomial.X (Sum.inr none)) (by
        simp only [primePrimeDef, RingHom.mem_ker, map_sub, aeval_X, mvpolyPolyDef_278, Sum.elim_inr, Option.elim_some,
          Option.elim_none]
        exact sub_eq_zero.2 hsub)
    have h2 := h_exists_hyp_278 (MvPolynomial.X (Sum.inr (some artin_galois_le_lem_2234)) *
        rename (Sum.inl : γ ⊕ Fin X.s → (γ ⊕ Fin X.s) ⊕ Option {x // x ∈ F}) 𝓜.dl - 1) (by
      simp only [primePrimeDef, RingHom.mem_ker, map_sub, map_mul, map_one, aeval_X, aeval_rename, mvpolyPolyDef_278,
        Sum.elim_inr, Sum.elim_comp_inl, Option.elim_some, ← polynomial_rings_eq_of_mvpoly_poly_lem_400]
      exact sub_eq_zero.2 (inv_mul_cancel₀ h_step_hyp_31108))
    simp only [map_sub, map_mul, map_one, aeval_X, aeval_rename, mvpolyPolyDef_278, Sum.elim_inr, Sum.elim_comp_inl,
      Option.elim_some, Option.elim_none, ← polynomial_rings_eq_of_mvpoly_poly_lem_400] at h1 h2
    exact ⟨sub_eq_zero.1 h1, sub_eq_zero.1 h2,
      (identities X.K S γ {x // x ∈ F} B' X.s 𝓜 e c X.T ϑ Subtype.val c' T' Θ v' h_exists_hyp_278 coreArithmeticDef_2274).1⟩
  · intro β'
    exact inv_mul_cancel₀ (hη β').1
  · intro β
    obtain ⟨β', π, h⟩ := h_step_hyp_34904 β
    exact ⟨β', π, h⟩

end Arithmetic2.V.EffectiveForm.Field
