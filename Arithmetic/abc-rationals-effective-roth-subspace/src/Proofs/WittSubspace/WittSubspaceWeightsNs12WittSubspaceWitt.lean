import Proofs.WittSubspace.WittSubspaceWeightsNs12EvaluationPrime202

noncomputable section

namespace ExplicitBounds.WittSubspaceWeightsNs12
open WittVector

variable {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A]

private theorem witt_subspace_prop_of_witt_poly_lem_16 (f : Polynomial (WittVector p A)) {m : ℕ} {a b : WittVector p A}
    (h : WittSubspaceNs940.IsCoeffWittLtPred m a b) : WittSubspaceNs940.IsCoeffWittLtPred m (f.eval a) (f.eval b) := by
  rw [witt_iff_lem] at h ⊢
  rw [← Polynomial.eval₂_hom, ← Polynomial.eval₂_hom, h]

private theorem witt_subspace_prop_of_witt_lem_10 {j : ℕ} (θ t : WittVector p A) :
    WittSubspaceNs940.IsCoeffWittLtPred j (θ + verschiebung^[j] t) θ := by
  have hz : WittSubspaceNs940.IsCoeffWittLtPred j (verschiebung^[j] t) 0 := fun i hi => by
    rw [iterate_verschiebung_coeff_eq_zero _ hi, zero_coeff]
  rw [witt_iff_lem] at hz ⊢
  rw [map_add, hz, map_zero, add_zero]

private theorem poly_deriv_eq_of_witt_lem_4 [CharP A p] (g : Polynomial (WittVector p A))
    {j : ℕ} (hj : 0 < j) {θ : WittVector p A} (h0 : WittSubspaceNs940.IsCoeffWittLtPred j (g.eval θ) 0) (t :
        WittVector p A) :
    (g.eval (θ + verschiebung^[j] t)).coeff j =
      (g.eval θ).coeff j + t.coeff 0 * ((Polynomial.derivative g).eval θ).coeff 0 ^ p ^ j := by
  obtain ⟨k, hk⟩ := g.binomExpansion θ (verschiebung^[j] t)
  have hs := eq_iterate_verschiebung (x := g.eval θ) fun i hi => (h0 i hi).trans (zero_coeff _ _ _)
  have he : g.eval (θ + verschiebung^[j] t) = verschiebung^[j] ((g.eval θ).shift j +
      t * frobenius^[j] ((Polynomial.derivative g).eval θ) +
      t * frobenius^[j] (verschiebung^[j] t * k)) := by
    rw [hk, iterate_map_add, iterate_map_add, ← iterate_verschiebung_mul_left,
      ← iterate_verschiebung_mul_left, ← hs]
    ring
  have hc := iterate_verschiebung_coeff (p := p) ((g.eval θ).shift j +
      t * frobenius^[j] ((Polynomial.derivative g).eval θ) +
      t * frobenius^[j] (verschiebung^[j] t * k)) j 0
  rw [zero_add] at hc
  rw [he, hc]
  simp only [add_coeff_zero, mul_coeff_zero, iterate_frobenius_coeff, shift_coeff, add_zero,
    iterate_verschiebung_coeff_eq_zero _ hj, zero_mul, mul_zero,
    zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)]

private def wittWittPolyDef (g : Polynomial (WittVector p A)) (j : ℕ) (θ : WittVector p A) :
    WittVector p A :=
  θ + verschiebung^[j] (teichmuller p
    (-(g.eval θ).coeff j * Ring.inverse (((Polynomial.derivative g).eval θ).coeff 0) ^ p ^ j))

private theorem witt_subspace_prop_of_witt_poly_lem_6 [CharP A p] (g : Polynomial (WittVector p A)) {j : ℕ} (hj : 0 < j)
    {θ : WittVector p A} (h0 : WittSubspaceNs940.IsCoeffWittLtPred j (g.eval θ) 0)
    (hu : IsUnit (((Polynomial.derivative g).eval θ).coeff 0)) :
    WittSubspaceNs940.IsCoeffWittLtPred (j + 1) (g.eval (wittWittPolyDef g j θ)) 0 ∧ WittSubspaceNs940.IsCoeffWittLtPred j (wittWittPolyDef g j θ)
        θ := by
  refine ⟨fun i hi => ?_, witt_subspace_prop_of_witt_lem_10 _ _⟩
  rcases Nat.lt_or_ge i j with hij | hij
  · exact witt_subspace_prop_of_witt_poly_lem_16 g (witt_subspace_prop_of_witt_lem_10 _ _) i hij |>.trans (h0 i hij)
  · obtain rfl : i = j := by omega
    rw [wittWittPolyDef, poly_deriv_eq_of_witt_lem_4      g hj h0, teichmuller_coeff_zero, mul_assoc,
      ← mul_pow, Ring.inverse_mul_cancel _ hu, one_pow, zero_coeff]
    ring

private def polyIdealDef_2 (g : Polynomial (WittVector p A)) (n : ℕ) (θ : WittVector p A) :
    ℕ → WittVector p A
  | 0 => θ
  | k + 1 => wittWittPolyDef g (n + k) (polyIdealDef_2 g n θ k)

private theorem poly_deriv_eq_of_witt_lem_6 [CharP A p] (g : Polynomial (WittVector p A)) {n : ℕ} (hn : 0 < n)
    {θ : WittVector p A} (h0 : WittSubspaceNs940.IsCoeffWittLtPred n (g.eval θ) 0)
    (hu : IsUnit (((Polynomial.derivative g).eval θ).coeff 0)) (k : ℕ) :
    WittSubspaceNs940.IsCoeffWittLtPred (n + k) (g.eval (polyIdealDef_2 g n θ k)) 0 ∧ WittSubspaceNs940.IsCoeffWittLtPred n (polyIdealDef_2 g n
        θ k) θ ∧
      ((Polynomial.derivative g).eval (polyIdealDef_2 g n θ k)).coeff 0 =
        ((Polynomial.derivative g).eval θ).coeff 0 := by
  induction k with
  | zero => exact ⟨h0, fun _ _ => rfl, rfl⟩
  | succ k ih =>
    obtain ⟨ih1, ih2, ih3⟩ := ih
    obtain ⟨s1, s2⟩ := witt_subspace_prop_of_witt_poly_lem_6 g (by omega) ih1 (ih3 ▸ hu)
    refine ⟨s1, fun i hi => (s2 i (by omega)).trans (ih2 i hi), ?_⟩
    rw [← ih3]
    exact witt_subspace_prop_of_witt_poly_lem_16 _ (fun i hi => s2 i (by omega)) 0 one_pos

private theorem witt_subspace_prop_of_witt_poly_lem_10 [CharP A p] (g : Polynomial (WittVector p A)) {n : ℕ}
    (hn : 0 < n) {θ : WittVector p A} (h0 : WittSubspaceNs940.IsCoeffWittLtPred n (g.eval θ) 0)
    (hu : IsUnit (((Polynomial.derivative g).eval θ).coeff 0)) {k l : ℕ} (artin_galois_exists_lem_838 : k ≤ l) :
    WittSubspaceNs940.IsCoeffWittLtPred (n + k) (polyIdealDef_2 g n θ l) (polyIdealDef_2 g n θ k) := by
  induction l, artin_galois_exists_lem_838 using Nat.le_induction with
  | base => exact fun _ _ => rfl
  | succ l artin_galois_exists_lem_838 ih =>
    obtain ⟨h1, -, h3⟩ := poly_deriv_eq_of_witt_lem_6 g hn h0 hu l
    have s := (witt_subspace_prop_of_witt_poly_lem_6 g (by omega) h1 (h3 ▸ hu)).2
    exact fun i hi => (s i (by omega)).trans (ih i hi)

theorem witt_eq_lem_212 : IsWittPolyDerivExistsPred4 := by
  intro p _ A _ _ n g θ hn h0 hu
  set θ' : WittVector p A := WittVector.mk p fun i => (polyIdealDef_2 g n θ (i + 1)).coeff i
  have h_step_hyp_27092 (m : ℕ) : WittSubspaceNs940.IsCoeffWittLtPred (m + 1) θ' (polyIdealDef_2 g n θ (m + 1)) := fun i hi =>
    (witt_subspace_prop_of_witt_poly_lem_10 g hn h0 hu (k := i + 1) (by omega) i (by omega)).symm
  refine ⟨θ', WittVector.ext fun i => ?_, fun i hi => ?_⟩
  · rw [witt_subspace_prop_of_witt_poly_lem_16 g (h_step_hyp_27092 i) i i.lt_succ_self, (poly_deriv_eq_of_witt_lem_6 g hn h0 hu (i + 1)).1 i (by omega)]
  · exact (poly_deriv_eq_of_witt_lem_6 g hn h0 hu (i + 1)).2.1 i hi

end ExplicitBounds.WittSubspaceWeightsNs12
