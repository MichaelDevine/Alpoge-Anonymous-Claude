import Proofs.WittVector.WittMvpolyRingHom38

noncomputable section

namespace aux_sym_4781.AuxNs6637
open WittVector

variable {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A]

private theorem eval_of_witt_poly_lem_3 (f : Polynomial (WittVector p A)) {m : ℕ} {a b : WittVector p A}
    (h : aux_sym_8528.wittCoeffDef_15 m a b) : aux_sym_8528.wittCoeffDef_15 m (f.eval a) (f.eval b) := by
  rw [witt_iff_lem_2] at h ⊢
  rw [← Polynomial.eval₂_hom, ← Polynomial.eval₂_hom, h]

private theorem of_witt_lem_5 {j : ℕ} (θ t : WittVector p A) :
    aux_sym_8528.wittCoeffDef_15 j (θ + verschiebung^[j] t) θ := by
  have hz : aux_sym_8528.wittCoeffDef_15 j (verschiebung^[j] t) 0 := fun i hi => by
    rw [iterate_verschiebung_coeff_eq_zero _ hi, zero_coeff]
  rw [witt_iff_lem_2] at hz ⊢
  rw [map_add, hz, map_zero, add_zero]

private theorem poly_coeff_of_witt_lem_4 [CharP A p] (g : Polynomial (WittVector p A))
    {j : ℕ} (hj : 0 < j) {θ : WittVector p A} (h0 : aux_sym_8528.wittCoeffDef_15 j (g.eval θ) 0) (t :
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

private def wittPolyCoeffDef_3 (g : Polynomial (WittVector p A)) (j : ℕ) (θ : WittVector p A) :
    WittVector p A :=
  θ + verschiebung^[j] (teichmuller p
    (-(g.eval θ).coeff j * Ring.inverse (((Polynomial.derivative g).eval θ).coeff 0) ^ p ^ j))

private theorem eval_of_witt_poly_lem [CharP A p] (g : Polynomial (WittVector p A)) {j : ℕ} (hj : 0 < j)
    {θ : WittVector p A} (h0 : aux_sym_8528.wittCoeffDef_15 j (g.eval θ) 0)
    (hu : IsUnit (((Polynomial.derivative g).eval θ).coeff 0)) :
    aux_sym_8528.wittCoeffDef_15 (j + 1) (g.eval (wittPolyCoeffDef_3 g j θ)) 0 ∧ aux_sym_8528.wittCoeffDef_15 j (wittPolyCoeffDef_3 g j θ)
        θ := by
  refine ⟨fun i hi => ?_, of_witt_lem_5 _ _⟩
  rcases Nat.lt_or_ge i j with hij | hij
  · exact eval_of_witt_poly_lem_3 g (of_witt_lem_5 _ _) i hij |>.trans (h0 i hij)
  · obtain rfl : i = j := by omega
    rw [wittPolyCoeffDef_3, poly_coeff_of_witt_lem_4      g hj h0, teichmuller_coeff_zero, mul_assoc,
      ← mul_pow, Ring.inverse_mul_cancel _ hu, one_pow, zero_coeff]
    ring

private def polyDef_36 (g : Polynomial (WittVector p A)) (n : ℕ) (θ : WittVector p A) :
    ℕ → WittVector p A
  | 0 => θ
  | k + 1 => wittPolyCoeffDef_3 g (n + k) (polyDef_36 g n θ k)

private theorem poly_coeff_of_witt_lem_5 [CharP A p] (g : Polynomial (WittVector p A)) {n : ℕ} (hn : 0 < n)
    {θ : WittVector p A} (h0 : aux_sym_8528.wittCoeffDef_15 n (g.eval θ) 0)
    (hu : IsUnit (((Polynomial.derivative g).eval θ).coeff 0)) (k : ℕ) :
    aux_sym_8528.wittCoeffDef_15 (n + k) (g.eval (polyDef_36 g n θ k)) 0 ∧ aux_sym_8528.wittCoeffDef_15 n (polyDef_36 g n
        θ k) θ ∧
      ((Polynomial.derivative g).eval (polyDef_36 g n θ k)).coeff 0 =
        ((Polynomial.derivative g).eval θ).coeff 0 := by
  induction k with
  | zero => exact ⟨h0, fun _ _ => rfl, rfl⟩
  | succ k ih =>
    obtain ⟨ih1, ih2, ih3⟩ := ih
    obtain ⟨s1, s2⟩ := eval_of_witt_poly_lem g (by omega) ih1 (ih3 ▸ hu)
    refine ⟨s1, fun i hi => (s2 i (by omega)).trans (ih2 i hi), ?_⟩
    rw [← ih3]
    exact eval_of_witt_poly_lem_3 _ (fun i hi => s2 i (by omega)) 0 one_pos

private theorem of_witt_poly_lem [CharP A p] (g : Polynomial (WittVector p A)) {n : ℕ}
    (hn : 0 < n) {θ : WittVector p A} (h0 : aux_sym_8528.wittCoeffDef_15 n (g.eval θ) 0)
    (hu : IsUnit (((Polynomial.derivative g).eval θ).coeff 0)) {k l : ℕ} (aux_sym_8910 : k ≤ l) :
    aux_sym_8528.wittCoeffDef_15 (n + k) (polyDef_36 g n θ l) (polyDef_36 g n θ k) := by
  induction l, aux_sym_8910 using Nat.le_induction with
  | base => exact fun _ _ => rfl
  | succ l aux_sym_8910 ih =>
    obtain ⟨h1, -, h3⟩ := poly_coeff_of_witt_lem_5 g hn h0 hu l
    have s := (eval_of_witt_poly_lem g (by omega) h1 (h3 ▸ hu)).2
    exact fun i hi => (s i (by omega)).trans (ih i hi)

theorem aux_lem_27002 : wittPolyPrimeDef_15 := by
  intro p _ A _ _ n g θ hn h0 hu
  set θ' : WittVector p A := WittVector.mk p fun i => (polyDef_36 g n θ (i + 1)).coeff i
  have h_step_23956 (m : ℕ) : aux_sym_8528.wittCoeffDef_15 (m + 1) θ' (polyDef_36 g n θ (m + 1)) := fun i hi =>
    (of_witt_poly_lem g hn h0 hu (k := i + 1) (by omega) i (by omega)).symm
  refine ⟨θ', WittVector.ext fun i => ?_, fun i hi => ?_⟩
  · rw [eval_of_witt_poly_lem_3 g (h_step_23956 i) i i.lt_succ_self, (poly_coeff_of_witt_lem_5 g hn h0 hu (i + 1)).1 i (by omega)]
  · exact (poly_coeff_of_witt_lem_5 g hn h0 hu (i + 1)).2.1 i hi

end aux_sym_4781.AuxNs6637
