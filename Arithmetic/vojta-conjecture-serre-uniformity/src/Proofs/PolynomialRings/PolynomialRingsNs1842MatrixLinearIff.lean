import Proofs.PolynomialRings.PolynomialRingsNs1842AbelianHeightsLe
import Proofs.MatrixLinear.SharpFormPointPolynomialRingsLe
import Proofs.PolynomialRings.SharpFormPolynomialRingsLePart2
import Proofs.PolynomialRings.SharpFormSimpleMvpolyPolyProd
import Proofs.PolynomialRings.PolynomialRingsNs10MvpolyPolySuppPart5
import Proofs.AbelianHeights.AbelianHeightsNs390BoundsWittSubspaceMvpoly
import Proofs.PolynomialRings.ArtinGaloisNs2960CoeffSumMemPart2

noncomputable section
namespace Arithmetic2.PolynomialRingsNs1842
open MvPolynomial Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.SharpForm Arithmetic2.PolynomialRingsNs264.AbelianHeightsNs390
open Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960 (ConvexMeasurePermNs mvpolyPolySuppDef_48)
open Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960.PolynomialRingsNs506 (mvpoly_poly_supp_le_lem_90 mvpoly_poly_supp_le_lem_46 sum_le_of_mvpoly_poly_lem_54 mvpoly_poly_le_lem_272 prod_le_of_mvpoly_poly_lem_6
  mvpoly_poly_supp_eq_zero_lem_6)
open Fintype (card)

namespace PolynomialRingsNs578

theorem matrix_linear_iff_lem_304 {L : ℕ} {τ K : Type} [CommRing K] {y : τ → K} {x : K} :
    AlgOfSize (size L) y x ↔ Sized2 2 L y x := Iff.rfl

theorem polynomial_rings_prop_of_mvpoly_poly_lem_112 {g b : ℕ} {σ : Type} {P : MvPolynomial σ ℤ} (hgb : g ≤ b) (h : Bounded2 g P) :
    ConvexMeasurePermNs 2 b P :=
  ⟨h.1.trans hgb, h.2.trans (Nat.pow_le_pow_right (by norm_num) hgb)⟩

theorem polynomial_rings_prop_lem_950 {g L : ℕ} {τ K : Type} [CommRing K] {y : τ → K} {x : K} (hg : g ≤ size L)
    (h : AlgOfSize g y x) : Sized2 2 L y x :=
  matrix_linear_iff_lem_304.1 (artin_galois_prop_lem_3028 hg h)

theorem convex_measure_prop_of_log_lem_56 (L c : ℕ) : size (L + c) = size L ^ 2 ^ c := by
  unfold size
  rw [pow_add, pow_mul]

theorem abs_le_lem_1544 {g L : ℕ} (h : ∀ k < L, ¬ g ≤ size k) : size L ≤ (g + 2) ^ 2 := by
  cases L with
  | zero =>
    have h0 : size 0 = 2 := by simp [size]
    rw [h0]
    exact (by norm_num : 2 ≤ 2 ^ 2).trans (Nat.pow_le_pow_left (by omega) 2)
  | succ k =>
    have hk := h k (Nat.lt_succ_self k)
    rw [PolynomialRingsNs926.polynomial_rings_le_lem_1286]
    have hk' : size k ≤ g + 2 := by omega
    nlinarith

theorem schemes_curves_exists_of_scheme_lem_6 (g : ℕ) : ∃ L, g ≤ size L ∧ size L ≤ (g + 2) ^ 2 := by
  classical
  have ex : ∃ L, g ≤ size L := ⟨g, abelian_heights_le_lem_18 g⟩
  exact ⟨Nat.find ex, Nat.find_spec ex, abs_le_lem_1544 fun k hk => Nat.find_min ex hk⟩

theorem polynomial_rings_le_lem_1908 {a g L c : ℕ} (hL : size L ≤ (g + 2) ^ 2) (hc : c ≤ 3000 * (a + 4)) :
    size (L + c) ≤ abelian_heights_le_lem_190 a g := by
  have h5 : (10 : ℕ) ^ 5 = 100000 := by norm_num
  have hc' : c + 1 ≤ 10 ^ 5 * (a + 1) := by rw [h5]; omega
  rw [convex_measure_prop_of_log_lem_56, abelian_heights_le_lem_190]
  calc size L ^ 2 ^ c ≤ ((g + 2) ^ 2) ^ 2 ^ c := Nat.pow_le_pow_left hL _
    _ = (g + 2) ^ 2 ^ (c + 1) := by rw [← pow_mul, ← pow_succ']
    _ ≤ (g + 2) ^ 2 ^ (10 ^ 5 * (a + 1)) :=
      Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right (by norm_num) hc')

theorem polynomial_rings_prop_lem_836 {a g L c : ℕ} {τ K : Type} [CommRing K] {y : τ → K} {x : K}
    (hL : size L ≤ (g + 2) ^ 2) (hc : c ≤ 3000 * (a + 4)) (h : Sized2 2 (L + c) y x) :
    AlgOfSize (abelian_heights_le_lem_190 a g) y x :=
  artin_galois_prop_lem_3028 (polynomial_rings_le_lem_1908 hL hc) (matrix_linear_iff_lem_304.2 h)

theorem polynomial_rings_le_lem_1142 (a : ℕ) : sumDef_256 (a + 3) 1 = 1000 * (a + 4) := by
  unfold sumDef_256
  ring

theorem abs_le_lem_1366 (a : ℕ) : (a + 2) ^ 2 + 4 ≤ 2 ^ (a + 3) := by
  induction a with
  | zero => norm_num
  | succ k ih =>
    rw [show k + 1 + 3 = (k + 3) + 1 by omega, pow_succ 2 (k + 3)]
    nlinarith [ih]

theorem abs_le_lem_304 {m a : ℕ} (h : m ≤ (a + 2) ^ 2) : m ≤ 2 ^ (a + 3) :=
  h.trans ((Nat.le_add_right _ 4).trans (abs_le_lem_1366 a))

theorem mvpoly_poly_matrix_le_lem_12 {ι : Type} (i : ι) : mvpolyPolySuppDef_48 (X i : MvPolynomial ι ℤ) = 1 := by
  rw [X, mvpoly_poly_supp_eq_zero_lem_6]
  rfl

theorem polynomial_rings_eq_of_mvpoly_poly_lem_108 {σ τ : Type} {f : σ → τ} (hf : Function.Injective f) (P : MvPolynomial σ ℤ) :
    mvpolyPolySuppDef_48 (rename f P) = mvpolyPolySuppDef_48 P := by
  classical
  unfold mvpolyPolySuppDef_48
  rw [support_rename_of_injective hf, Finset.sum_image fun x _ y _ hxy => Finsupp.mapDomain_injective hf hxy]
  exact Finset.sum_congr rfl fun m _ => by rw [coeff_rename_mapDomain f hf]

theorem tot_deg_eq_of_mvpoly_poly_lem {ι : Type} (u : ℤˣ) (P : MvPolynomial ι ℤ) :
    mvpolyPolySuppDef_48 (u • P) = mvpolyPolySuppDef_48 P ∧ (u • P).totalDegree = P.totalDegree := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simp
  · rw [Units.neg_smul, one_smul, mvpoly_poly_supp_le_lem_90, totalDegree_neg]
    exact ⟨rfl, rfl⟩

theorem det_tot_deg_le_of_mvpoly_poly_lem_8 {ι n : Type} [Fintype n] [DecidableEq n] (M : Matrix n n (MvPolynomial ι ℤ))
    (h : ∀ i j, mvpolyPolySuppDef_48 (M i j) ≤ 1 ∧ (M i j).totalDegree ≤ 1) :
    mvpolyPolySuppDef_48 M.det ≤ (card n).factorial ∧ M.det.totalDegree ≤ card n := by
  rw [Matrix.det_apply]
  constructor
  · refine (sum_le_of_mvpoly_poly_lem_54 _ _).trans ?_
    calc ∑ σ : Equiv.Perm n, mvpolyPolySuppDef_48 (Equiv.Perm.sign σ • ∏ i, M (σ i) i) ≤ ∑ _σ : Equiv.Perm n, 1 := by
          refine Finset.sum_le_sum fun σ _ => ?_
          rw [(tot_deg_eq_of_mvpoly_poly_lem _ _).1]
          exact (prod_le_of_mvpoly_poly_lem_6 _ _).trans (Finset.prod_le_one fun i _ => (h _ _).1)
      _ = (card n).factorial := by simp [Fintype.card_perm]
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun σ _ => ?_)
    rw [(tot_deg_eq_of_mvpoly_poly_lem _ _).2]
    refine (totalDegree_finsetProd _ _).trans ?_
    calc ∑ i, (M (σ i) i).totalDegree ≤ ∑ _i : n, 1 := Finset.sum_le_sum fun i _ => (h _ _).2
      _ = card n := by simp

theorem polynomial_rings_prop_lem_338 {L s : ℕ} {K : Type} [CommRing K] (T : Fin s → K) (i : Fin s) : Sized2 2 L T (T i) := by
  refine ⟨X none - X (some i), ?_, ⟨?_, ?_⟩, by simp⟩
  · refine sub_ne_zero.mpr fun h => (Option.some_ne_none i).symm ?_
    exact X_injective (σ := Option (Fin s)) (R := ℤ) h
  · have h1 : (X none - X (some i) : MvPolynomial (Option (Fin s)) ℤ).totalDegree ≤ 1 :=
      (totalDegree_sub _ _).trans (max_le (totalDegree_X _).le (totalDegree_X _).le)
    exact h1.trans ((by norm_num : 1 ≤ 2).trans (polynomial_rings_le_lem_734 L))
  · rw [sub_eq_add_neg]
    refine (mvpoly_poly_supp_le_lem_46 _ _).trans ?_
    rw [mvpoly_poly_supp_le_lem_90, mvpoly_poly_matrix_le_lem_12, mvpoly_poly_matrix_le_lem_12]
    exact (Nat.pow_le_pow_right (by norm_num) (polynomial_rings_le_lem_734 L)).trans' (by norm_num)

theorem polynomial_rings_prop_lem_550 {L : ℕ} {τ K : Type} [Field K] {y : τ → K} {v : K} (h : Sized2 2 L y v) :
    Sized2 2 (L + 1) y v⁻¹ := by
  refine matrix_linear_iff_lem_304.1 (artin_galois_prop_lem_3028 ?_ (PolynomialRingsNs10.PolynomialRingsNs930.witt_subspace_prop_lem_806 y (size L) v (matrix_linear_iff_lem_304.2 h)))
  rw [PolynomialRingsNs926.polynomial_rings_le_lem_1286]
  exact Nat.mul_le_mul_right _ (polynomial_rings_le_lem_734 L)

theorem polynomial_rings_prop_of_mvpoly_poly_lem_1052 (hS : IsMatrixLinearLePred80) {a L s : ℕ} {K ι : Type} [Field K] [CharZero K] [Fintype ι] {T : Fin s → K}
    (hT : IsTranscendenceBasis ℚ T) (hs : s ≤ a) (ha : 1 ≤ a) (h_lt_hyp_154 : a ≤ L) (hι : card ι ≤ 2 ^ a) {w : ι → K}
    (hw : ∀ l, Sized2 2 L T (w l)) {A B : MvPolynomial ι ℤ} (hA : ConvexMeasurePermNs 2 (size L) A) (hB : ConvexMeasurePermNs 2 (size L) B)
    (hB0 : aeval w B ≠ 0) {x : K} (hx : aeval w B * x = aeval w A) :
    Sized2 2 (L + 2 * sumDef_256 a 1 + 1) T x := by
  have law := hS a 2 L s K ι T w hT hs h_lt_hyp_154 le_rfl hι hw
  have hu := law.1 A hA
  have core_arithmetic_eq_lem_15176 := polynomial_rings_prop_lem_550 (law.1 B hB)
  let v : Fin 2 → K := ![aeval w A, (aeval w B)⁻¹]
  have hv' : ∀ l, Sized2 2 (L + sumDef_256 a 1 + 1) T (v l) := by
    intro l
    fin_cases l
    · exact PolynomialRingsNs926.polynomial_rings_prop_lem_1226 (by norm_num) (by omega) hu
    · exact core_arithmetic_eq_lem_15176
  have h2 : card (Fin 2) ≤ 2 ^ a := by
    rw [Fintype.card_fin]
    exact (Nat.pow_le_pow_right (by norm_num) ha).trans' (by norm_num)
  have matrix_linear_le_lem_2468 := hS a 2 (L + sumDef_256 a 1 + 1) s K (Fin 2) T v hT hs (by omega) le_rfl h2 hv'
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 : ConvexMeasurePermNs 2 (size (L + sumDef_256 a 1 + 1)) (X 0 * X 1 : MvPolynomial (Fin 2) ℤ) := by
    constructor
    · refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_X, totalDegree_X]
      exact polynomial_rings_le_lem_734 _
    · refine (mvpoly_poly_le_lem_272 _ _).trans ?_
      rw [mvpoly_poly_matrix_le_lem_12, mvpoly_poly_matrix_le_lem_12]
      exact Nat.one_le_two_pow
  have h := matrix_linear_le_lem_2468.1 _ polynomial_rings_eq_of_mvpoly_poly_lem_560
  have he : aeval v (X 0 * X 1 : MvPolynomial (Fin 2) ℤ) = x := by
    simp only [map_mul, aeval_X, v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    rw [← hx, mul_comm (aeval w B) x, mul_assoc, mul_inv_cancel₀ hB0, mul_one]
  rw [he] at h
  exact PolynomialRingsNs926.polynomial_rings_prop_lem_1226 (by norm_num) (by omega) h

end PolynomialRingsNs578

open PolynomialRingsNs578 in
theorem polynomial_rings_eq_lem_4238 : PolynomialRingsNs1842.PolynomialRingsNs578 := by
  intro hS a K _ _ n z hz hn
  refine ⟨?_, ?_, ?_, ?_⟩
  ·
    intro g ι _ w x hι hw ⟨A, B, hA, hB, hB0, hx⟩
    obtain ⟨h_eq_hyp_7516, hg, h_le_hyp_4022⟩ := schemes_curves_exists_of_scheme_lem_6 g
    have h_ideal_mem_hyp_64 : g ≤ size (h_eq_hyp_7516 + (a + 3)) := hg.trans (polynomial_rings_le_lem_1326 (by omega))
    have h := polynomial_rings_prop_of_mvpoly_poly_lem_1052 hS hz (by omega : n ≤ a + 3) (by omega) (by omega : a + 3 ≤ h_eq_hyp_7516 + (a + 3))
      (abs_le_lem_304 hι) (fun l => polynomial_rings_prop_lem_950 h_ideal_mem_hyp_64 (hw l)) (polynomial_rings_prop_of_mvpoly_poly_lem_112 h_ideal_mem_hyp_64 hA)
      (polynomial_rings_prop_of_mvpoly_poly_lem_112 h_ideal_mem_hyp_64 hB) hB0 hx
    rw [polynomial_rings_le_lem_1142, show h_eq_hyp_7516 + (a + 3) + 2 * (1000 * (a + 4)) + 1 = h_eq_hyp_7516 + (a + 4 + 2000 * (a + 4)) by ring] at h
    exact polynomial_rings_prop_lem_836 h_le_hyp_4022 (by omega) h
  ·
    intro g ι _ y x hy hyg hx halg
    obtain ⟨h_eq_hyp_7516, hg, h_le_hyp_4022⟩ := schemes_curves_exists_of_scheme_lem_6 g
    have h_ideal_mem_hyp_64 : g ≤ size (h_eq_hyp_7516 + (a + 3)) := hg.trans (polynomial_rings_le_lem_1326 (by omega))
    have hc := PolynomialRingsSimpleNs2.card_le_of_matrix_lem_2 hz hy
    have law := hS (a + 3) 2 (h_eq_hyp_7516 + (a + 3)) n K ι z y hz (by omega) (by omega) le_rfl
      (abs_le_lem_304 (by nlinarith)) (fun l => polynomial_rings_prop_lem_950 h_ideal_mem_hyp_64 (hyg l))
    have h := law.2 x (polynomial_rings_prop_lem_950 h_ideal_mem_hyp_64 hx) hy halg
    rw [polynomial_rings_le_lem_1142, show h_eq_hyp_7516 + (a + 3) + 1000 * (a + 4) = h_eq_hyp_7516 + (a + 3 + 1000 * (a + 4)) by ring] at h
    exact polynomial_rings_prop_lem_836 h_le_hyp_4022 (by omega) h
  ·
    intro g M hM
    obtain ⟨h_eq_hyp_7516, hg, h_le_hyp_4022⟩ := schemes_curves_exists_of_scheme_lem_6 g
    have h_ideal_mem_hyp_64 : g ≤ size (h_eq_hyp_7516 + (a + 3)) := hg.trans (polynomial_rings_le_lem_1326 (by omega))
    let P : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n × Fin n) ℤ) := Matrix.of fun i j => X (i, j)
    have hb := det_tot_deg_le_of_mvpoly_poly_lem_8 P fun i j => by simp only [P, Matrix.of_apply, mvpoly_poly_matrix_le_lem_12, totalDegree_X, le_refl, and_self]
    have hnn : n * n ≤ size (h_eq_hyp_7516 + (a + 3)) :=
      calc n * n ≤ size n * size n := Nat.mul_le_mul (abelian_heights_le_lem_18 n) (abelian_heights_le_lem_18 n)
        _ = size (n + 1) := (PolynomialRingsNs926.polynomial_rings_le_lem_1286 n).symm
        _ ≤ size (h_eq_hyp_7516 + (a + 3)) := polynomial_rings_le_lem_1326 (by omega)
    have polynomial_rings_eq_of_mvpoly_poly_lem_560 : ConvexMeasurePermNs 2 (size (h_eq_hyp_7516 + (a + 3))) P.det := by
      rw [Fintype.card_fin] at hb
      refine ⟨hb.2.trans ((abelian_heights_le_lem_18 n).trans (polynomial_rings_le_lem_1326 (by omega))), hb.1.trans ?_⟩
      calc n.factorial ≤ n ^ n := Nat.factorial_le_pow n
        _ ≤ (2 ^ n) ^ n := Nat.pow_le_pow_left Nat.lt_two_pow_self.le n
        _ = 2 ^ (n * n) := by rw [← pow_mul]
        _ ≤ 2 ^ size (h_eq_hyp_7516 + (a + 3)) := Nat.pow_le_pow_right (by norm_num) hnn
    have hcard : card (Fin n × Fin n) ≤ 2 ^ (a + 3) := by
      rw [Fintype.card_prod, Fintype.card_fin]
      exact abs_le_lem_304 ((Nat.mul_le_mul (by omega : n ≤ a + 2) (by omega : n ≤ a + 2)).trans_eq (sq _).symm)
    have law := hS (a + 3) 2 (h_eq_hyp_7516 + (a + 3)) n K (Fin n × Fin n) z (fun p => M p.1 p.2) hz (by omega) (by omega)
      le_rfl hcard (fun p => polynomial_rings_prop_lem_950 h_ideal_mem_hyp_64 (hM p.1 p.2))
    have h := law.1 _ polynomial_rings_eq_of_mvpoly_poly_lem_560
    have he : aeval (fun p : Fin n × Fin n => M p.1 p.2) P.det = M.det := by
      rw [AlgHom.map_det]
      congr 1
      ext i j
      simp [P]
    rw [he, polynomial_rings_le_lem_1142, show h_eq_hyp_7516 + (a + 3) + 1000 * (a + 4) = h_eq_hyp_7516 + (a + 3 + 1000 * (a + 4)) by ring] at h
    exact polynomial_rings_prop_lem_836 h_le_hyp_4022 (by omega) h
  ·
    intro g D x hDz hx
    obtain ⟨h_eq_hyp_7516, hg, h_le_hyp_4022⟩ := schemes_curves_exists_of_scheme_lem_6 g
    have h_ideal_mem_hyp_64 : g ≤ size (h_eq_hyp_7516 + (a + 3)) := hg.trans (polynomial_rings_le_lem_1326 (by omega))
    obtain ⟨Q, hQ, h_ne_zero_hyp_604, h_step_hyp_9322⟩ := PolynomialRingsNs926.mvpoly_poly_deriv_ne_zero_lem_2 hz.1 (le_refl 2) (polynomial_rings_prop_lem_950 h_ideal_mem_hyp_64 hx)
    set S := size (h_eq_hyp_7516 + (a + 3) + 1) with h_step_hyp_43226
    have hS2 : 2 ≤ S := polynomial_rings_le_lem_734 _
    have hnS : n ≤ S := (by omega : n ≤ h_eq_hyp_7516 + (a + 3) + 1).trans (abelian_heights_le_lem_18 _)
    have hR : ∀ o, (pderiv o Q).totalDegree ≤ S ∧ mvpolyPolySuppDef_48 (pderiv o Q) ≤ S * 2 ^ S := fun o => by
      simpa using PolynomialRingsNs926.deriv_tot_deg_le_of_mvpoly_poly_lem_44 o hQ 1
    let u : Option (Fin n) ⊕ Fin n → K := Sum.elim (fun o => o.elim x z) fun i => D (z i)
    let B : MvPolynomial (Option (Fin n) ⊕ Fin n) ℤ := rename Sum.inl (pderiv none Q)
    let A : MvPolynomial (Option (Fin n) ⊕ Fin n) ℤ :=
      -∑ i, rename Sum.inl (pderiv (some i) Q) * X (Sum.inr i)
    have huB : aeval u B = aeval (fun o : Option (Fin n) => o.elim x z) (pderiv none Q) := by
      simp only [B, aeval_rename]
      rfl
    have h_abs_le_hyp_170 : aeval u A =
        -∑ i, aeval (fun o : Option (Fin n) => o.elim x z) (pderiv (some i) Q) * D (z i) := by
      simp only [A, map_neg, map_sum, map_mul, aeval_rename, aeval_X]
      rfl
    have hchain := PolynomialRingsNs926.deriv_eq_of_mvpoly_poly_lem_214 D (fun o : Option (Fin n) => o.elim x z) Q
    rw [h_ne_zero_hyp_604, map_zero, Fintype.sum_option] at hchain
    simp only [Option.elim_none, Option.elim_some] at hchain
    have hrel : aeval u B * D x = aeval u A := by
      rw [h_abs_le_hyp_170, huB]
      linear_combination -hchain
    have hw : ∀ j, Sized2 2 (h_eq_hyp_7516 + (a + 3) + 1 + 1) z (u j) := by
      rintro ((_ | i) | i)
      · exact polynomial_rings_prop_lem_950 (h_ideal_mem_hyp_64.trans (polynomial_rings_le_lem_1326 (by omega))) hx
      · exact polynomial_rings_prop_lem_338 z i
      · exact polynomial_rings_prop_lem_950 (h_ideal_mem_hyp_64.trans (polynomial_rings_le_lem_1326 (by omega))) (hDz i)
    have hBs : ConvexMeasurePermNs 2 (size (h_eq_hyp_7516 + (a + 3) + 1 + 1)) B := by
      refine PolynomialRingsNs926.polynomial_rings_prop_of_mvpoly_poly_lem_816 ⟨(hR none).1.trans (polynomial_rings_le_lem_1326 (by omega)), (hR none).2.trans ?_⟩
        Sum.inl_injective
      simpa using PolynomialRingsNs926.polynomial_rings_le_lem_1388 (L := h_eq_hyp_7516 + (a + 3) + 1) (k := 1) (le_refl 2) (by omega)
    have hAs : ConvexMeasurePermNs 2 (size (h_eq_hyp_7516 + (a + 3) + 1 + 1)) A := by
      refine ⟨?_, ?_⟩
      · rw [totalDegree_neg, PolynomialRingsNs926.polynomial_rings_le_lem_1286 (h_eq_hyp_7516 + (a + 3) + 1)]
        refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => ?_)
        refine (totalDegree_mul _ _).trans ?_
        rw [totalDegree_X]
        have := (totalDegree_rename_le (Sum.inl : Option (Fin n) → Option (Fin n) ⊕ Fin n)
          (pderiv (some i) Q)).trans (hR (some i)).1
        nlinarith
      · rw [mvpoly_poly_supp_le_lem_90]
        refine (sum_le_of_mvpoly_poly_lem_54 _ _).trans ?_
        calc ∑ i, mvpolyPolySuppDef_48 (rename Sum.inl (pderiv (some i) Q) * X (Sum.inr i))
            ≤ ∑ _i : Fin n, S * 2 ^ S :=
              Finset.sum_le_sum fun i _ => (mvpoly_poly_le_lem_272 _ _).trans (by
                rw [mvpoly_poly_matrix_le_lem_12, mul_one, polynomial_rings_eq_of_mvpoly_poly_lem_108 Sum.inl_injective]
                exact (hR _).2)
          _ = n * (S * 2 ^ S) := by simp
          _ ≤ S ^ 2 * 2 ^ S := by
              rw [sq, mul_assoc]
              exact Nat.mul_le_mul_right _ hnS
          _ ≤ 2 ^ size (h_eq_hyp_7516 + (a + 3) + 1 + 1) := PolynomialRingsNs926.polynomial_rings_le_lem_1388 (le_refl 2) hS2
    have hcard : card (Option (Fin n) ⊕ Fin n) ≤ 2 ^ (a + 3) := by
      rw [Fintype.card_sum, Fintype.card_option, Fintype.card_fin]
      exact abs_le_lem_304 (by nlinarith)
    have hB0 : aeval u B ≠ 0 := by
      rw [huB]
      exact h_step_hyp_9322
    have h := polynomial_rings_prop_of_mvpoly_poly_lem_1052 hS hz (by omega : n ≤ a + 3) (by omega) (by omega : a + 3 ≤ h_eq_hyp_7516 + (a + 3) + 1 + 1)
      hcard hw hAs hBs hB0 hrel
    rw [polynomial_rings_le_lem_1142, show h_eq_hyp_7516 + (a + 3) + 1 + 1 + 2 * (1000 * (a + 4)) + 1 = h_eq_hyp_7516 + (a + 6 + 2000 * (a + 4)) by ring]
      at h
    exact polynomial_rings_prop_lem_836 h_le_hyp_4022 (by omega) h

end Arithmetic2.PolynomialRingsNs1842
