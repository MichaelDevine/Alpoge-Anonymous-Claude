module
public import Proofs.WittSubspace.WittSubspaceNs48WittSubspacePred52

@[expose] public section

noncomputable section
namespace Arithmetic2.V.WittSubspaceNs48
namespace WittSubspaceNs704

open Arithmetic2.WittSubspaceWeightNs10.Core (PolynomialRingsNs1582)

variable {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A]

theorem witt_iff_lem {n : ℕ} {a b : WittVector p A} :
    PolynomialRingsNs1582 n a b ↔ WittVector.truncate n a = WittVector.truncate n b := by
  constructor
  · intro h
    exact TruncatedWittVector.ext fun i => by
      rw [WittVector.coeff_truncate, WittVector.coeff_truncate]; exact h i i.isLt
  · intro h i hi
    have := congrArg (fun x => TruncatedWittVector.coeff ⟨i, hi⟩ x) h
    simpa only [WittVector.coeff_truncate] using this

theorem witt_subspace_prop_of_witt_poly_lem_16 (f : Polynomial (WittVector p A)) {m : ℕ} {a b : WittVector p A} (h : PolynomialRingsNs1582 m a b) :
    PolynomialRingsNs1582 m (f.eval a) (f.eval b) := by
  rw [witt_iff_lem] at h ⊢
  rw [← Polynomial.eval₂_hom, ← Polynomial.eval₂_hom, h]

theorem witt_eq_of_prime_lem_18 (j : ℕ) (u w : WittVector p A) :
    (⇑(WittVector.verschiebung (p := p) (R := A)))^[j] (u + w) =
      (⇑(WittVector.verschiebung (p := p) (R := A)))^[j] u +
        (⇑(WittVector.verschiebung (p := p) (R := A)))^[j] w := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply', ih, map_add]

theorem witt_coeff_eq_lem_120 [CharP A p] (j : ℕ) (d : WittVector p A) :
    ((⇑(WittVector.frobenius (p := p) (R := A)))^[j] d).coeff 0 = d.coeff 0 ^ p ^ j := by
  induction j with
  | zero => simp
  | succ j ih => rw [Function.iterate_succ_apply', WittVector.coeff_frobenius_charP, ih, ← pow_mul, pow_succ]

theorem witt_prop_of_poly_lem (g : Polynomial (WittVector p A)) (j : ℕ) (θ t : WittVector p A)
    (h0 : ∀ i < j, (g.eval θ).coeff i = 0) : ∃ k : WittVector p A,
    g.eval (θ + (⇑(WittVector.verschiebung (p := p) (R := A)))^[j] t) =
      (⇑(WittVector.verschiebung (p := p) (R := A)))^[j] ((g.eval θ).shift j +
        t * (⇑(WittVector.frobenius (p := p) (R := A)))^[j] ((Polynomial.derivative g).eval θ) +
        t * (⇑(WittVector.frobenius (p := p) (R := A)))^[j]
          ((⇑(WittVector.verschiebung (p := p) (R := A)))^[j] t) *
          (⇑(WittVector.frobenius (p := p) (R := A)))^[j] k) := by
  obtain ⟨k, hk⟩ := Polynomial.binomExpansion g θ ((⇑(WittVector.verschiebung (p := p) (R := A)))^[j] t)
  refine ⟨k, ?_⟩
  rw [hk, witt_eq_of_prime_lem_18, witt_eq_of_prime_lem_18, ← WittVector.eq_iterate_verschiebung h0,
    ← WittVector.iterate_verschiebung_mul_left, ← WittVector.iterate_verschiebung_mul_left,
    ← WittVector.iterate_verschiebung_mul_left]
  ring

def matrix_linear_eq_lem_192 (g : Polynomial (WittVector p A)) (j : ℕ) (θ : WittVector p A) : WittVector p A :=
  θ + (⇑(WittVector.verschiebung (p := p) (R := A)))^[j] (WittVector.teichmuller p
    (-(g.eval θ).coeff j * Ring.inverse (((Polynomial.derivative g).eval θ).coeff 0) ^ p ^ j))

theorem witt_subspace_prop_of_witt_poly_lem_4 [CharP A p] (g : Polynomial (WittVector p A)) {j : ℕ} (hj : 0 < j) {θ : WittVector p A}
    (h0 : PolynomialRingsNs1582 j (g.eval θ) 0) (hu : IsUnit (((Polynomial.derivative g).eval θ).coeff 0)) :
    PolynomialRingsNs1582 (j + 1) (g.eval (matrix_linear_eq_lem_192 g j θ)) 0 ∧ PolynomialRingsNs1582 j (matrix_linear_eq_lem_192 g j θ) θ := by
  have h_deriv_hyp_28 : ∀ i < j, (g.eval θ).coeff i = 0 := fun i hi => (h0 i hi).trans (by simp)
  obtain ⟨k, hk⟩ := witt_prop_of_poly_lem g j θ (WittVector.teichmuller p
    (-(g.eval θ).coeff j * Ring.inverse (((Polynomial.derivative g).eval θ).coeff 0) ^ p ^ j)) h_deriv_hyp_28
  refine ⟨fun i hi => ?_, ?_⟩
  · rw [matrix_linear_eq_lem_192, hk, WittVector.zero_coeff]
    rcases Nat.lt_or_ge i j with hij | hij
    · exact WittVector.iterate_verschiebung_coeff_eq_zero _ hij
    · obtain rfl : i = j := by omega
      have hc := WittVector.iterate_verschiebung_coeff (p := p) (R := A) ((g.eval θ).shift i +
        WittVector.teichmuller p (-(g.eval θ).coeff i *
          Ring.inverse (((Polynomial.derivative g).eval θ).coeff 0) ^ p ^ i) *
          (⇑(WittVector.frobenius (p := p) (R := A)))^[i] ((Polynomial.derivative g).eval θ) +
        WittVector.teichmuller p (-(g.eval θ).coeff i *
          Ring.inverse (((Polynomial.derivative g).eval θ).coeff 0) ^ p ^ i) *
          (⇑(WittVector.frobenius (p := p) (R := A)))^[i]
            ((⇑(WittVector.verschiebung (p := p) (R := A)))^[i] (WittVector.teichmuller p
              (-(g.eval θ).coeff i * Ring.inverse (((Polynomial.derivative g).eval θ).coeff 0) ^ p ^ i))) *
          (⇑(WittVector.frobenius (p := p) (R := A)))^[i] k) i 0
      rw [zero_add] at hc
      rw [hc, WittVector.add_coeff_zero, WittVector.add_coeff_zero, WittVector.mul_coeff_zero,
        WittVector.mul_coeff_zero, WittVector.mul_coeff_zero, WittVector.shift_coeff, add_zero,
        WittVector.teichmuller_coeff_zero, witt_coeff_eq_lem_120, witt_coeff_eq_lem_120,
        WittVector.iterate_verschiebung_coeff_eq_zero _ hj, zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero),
        mul_zero, zero_mul, add_zero, mul_assoc, ← mul_pow, Ring.inverse_mul_cancel _ hu, one_pow]
      ring
  · have hz : PolynomialRingsNs1582 j ((⇑(WittVector.verschiebung (p := p) (R := A)))^[j] (WittVector.teichmuller p
        (-(g.eval θ).coeff j * Ring.inverse (((Polynomial.derivative g).eval θ).coeff 0) ^ p ^ j))) 0 :=
      fun i hi => by rw [WittVector.iterate_verschiebung_coeff_eq_zero _ hi, WittVector.zero_coeff]
    rw [witt_iff_lem] at hz ⊢
    rw [matrix_linear_eq_lem_192, map_add, hz, map_zero, add_zero]

def abs_le_lem_10 (g : Polynomial (WittVector p A)) (n : ℕ) (θ : WittVector p A) : ℕ → WittVector p A
  | 0 => θ
  | k + 1 => matrix_linear_eq_lem_192 g (n + k) (abs_le_lem_10 g n θ k)

theorem poly_deriv_eq_of_witt_lem [CharP A p] (g : Polynomial (WittVector p A)) {n : ℕ} (hn : 0 < n) {θ : WittVector p A}
    (h0 : PolynomialRingsNs1582 n (g.eval θ) 0) (hu : IsUnit (((Polynomial.derivative g).eval θ).coeff 0)) (k : ℕ) :
    PolynomialRingsNs1582 (n + k) (g.eval (abs_le_lem_10 g n θ k)) 0 ∧ PolynomialRingsNs1582 n (abs_le_lem_10 g n θ k) θ ∧
      ((Polynomial.derivative g).eval (abs_le_lem_10 g n θ k)).coeff 0 = ((Polynomial.derivative g).eval θ).coeff 0 := by
  induction k with
  | zero => exact ⟨h0, fun _ _ => rfl, rfl⟩
  | succ k ih =>
    obtain ⟨ih1, ih2, ih3⟩ := ih
    obtain ⟨s1, s2⟩ := witt_subspace_prop_of_witt_poly_lem_4 g (j := n + k) (by omega) ih1 (ih3 ▸ hu)
    refine ⟨by rw [← add_assoc]; exact s1, fun i hi => (s2 i (by omega)).trans (ih2 i hi), ?_⟩
    rw [← ih3]
    exact witt_subspace_prop_of_witt_poly_lem_16 (Polynomial.derivative g) (fun i hi => s2 i (by omega)) 0 Nat.one_pos

theorem witt_subspace_prop_of_witt_poly_lem_12 [CharP A p] (g : Polynomial (WittVector p A)) {n : ℕ} (hn : 0 < n) {θ : WittVector p A}
    (h0 : PolynomialRingsNs1582 n (g.eval θ) 0) (hu : IsUnit (((Polynomial.derivative g).eval θ).coeff 0)) {k l : ℕ}
    (artin_galois_exists_lem_838 : k ≤ l) : PolynomialRingsNs1582 (n + k) (abs_le_lem_10 g n θ l) (abs_le_lem_10 g n θ k) := by
  induction l, artin_galois_exists_lem_838 using Nat.le_induction with
  | base => exact fun _ _ => rfl
  | succ l artin_galois_exists_lem_838 ih =>
    have s := (witt_subspace_prop_of_witt_poly_lem_4 g (j := n + l) (by omega) (poly_deriv_eq_of_witt_lem g hn h0 hu l).1
      ((poly_deriv_eq_of_witt_lem g hn h0 hu l).2.2 ▸ hu)).2
    exact fun i hi => (s i (by omega)).trans (ih i hi)

theorem nat_deg_eq_lem_72 : Arithmetic2.V.WittSubspaceNs48.WittSubspaceNs704 := by
  intro p _ A _ _ n g θ hn h0 hu
  refine ⟨WittVector.mk p fun i => (abs_le_lem_10 g n θ (i + 1)).coeff i, ?_, fun i hi => ?_⟩
  · have hθ : ∀ m, PolynomialRingsNs1582 (m + 1) (WittVector.mk p fun i => (abs_le_lem_10 g n θ (i + 1)).coeff i) (abs_le_lem_10 g n θ (m + 1)) :=
      fun m i hi => ((witt_subspace_prop_of_witt_poly_lem_12 g hn h0 hu (k := i + 1) (l := m + 1) (by omega)) i (by omega)).symm
    refine WittVector.ext fun i => ?_
    rw [witt_subspace_prop_of_witt_poly_lem_16 g (hθ i) i (Nat.lt_succ_self i), (poly_deriv_eq_of_witt_lem g hn h0 hu (i + 1)).1 i (by omega)]
  · exact (poly_deriv_eq_of_witt_lem g hn h0 hu (i + 1)).2.1 i hi

end WittSubspaceNs704
end Arithmetic2.V.WittSubspaceNs48
