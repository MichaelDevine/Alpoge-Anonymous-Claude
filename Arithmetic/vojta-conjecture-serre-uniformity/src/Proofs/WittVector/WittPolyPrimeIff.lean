module
public import Proofs.WittVector.WittMvpolyPoly4

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.AuxNs272
namespace AuxNs4139

open aux_sym_5167.aux_sym_10678.Core (AuxNs4661)

variable {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A]

theorem witt_iff_lem_2 {n : ℕ} {a b : WittVector p A} :
    AuxNs4661 n a b ↔ WittVector.truncate n a = WittVector.truncate n b := by
  constructor
  · intro h
    exact TruncatedWittVector.ext fun i => by
      rw [WittVector.coeff_truncate, WittVector.coeff_truncate]; exact h i i.isLt
  · intro h i hi
    have := congrArg (fun x => TruncatedWittVector.coeff ⟨i, hi⟩ x) h
    simpa only [WittVector.coeff_truncate] using this

theorem eval_of_witt_poly_lem_3 (f : Polynomial (WittVector p A)) {m : ℕ} {a b : WittVector p A} (h : AuxNs4661 m a b) :
    AuxNs4661 m (f.eval a) (f.eval b) := by
  rw [witt_iff_lem_2] at h ⊢
  rw [← Polynomial.eval₂_hom, ← Polynomial.eval₂_hom, h]

theorem witt_lem_62 (j : ℕ) (u w : WittVector p A) :
    (⇑(WittVector.verschiebung (p := p) (R := A)))^[j] (u + w) =
      (⇑(WittVector.verschiebung (p := p) (R := A)))^[j] u +
        (⇑(WittVector.verschiebung (p := p) (R := A)))^[j] w := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply', ih, map_add]

theorem witt_coeff_eq_lem_44 [CharP A p] (j : ℕ) (d : WittVector p A) :
    ((⇑(WittVector.frobenius (p := p) (R := A)))^[j] d).coeff 0 = d.coeff 0 ^ p ^ j := by
  induction j with
  | zero => simp
  | succ j ih => rw [Function.iterate_succ_apply', WittVector.coeff_frobenius_charP, ih, ← pow_mul, pow_succ]

theorem witt_poly_exists_of_coeff_lem (g : Polynomial (WittVector p A)) (j : ℕ) (θ t : WittVector p A)
    (h0 : ∀ i < j, (g.eval θ).coeff i = 0) : ∃ k : WittVector p A,
    g.eval (θ + (⇑(WittVector.verschiebung (p := p) (R := A)))^[j] t) =
      (⇑(WittVector.verschiebung (p := p) (R := A)))^[j] ((g.eval θ).shift j +
        t * (⇑(WittVector.frobenius (p := p) (R := A)))^[j] ((Polynomial.derivative g).eval θ) +
        t * (⇑(WittVector.frobenius (p := p) (R := A)))^[j]
          ((⇑(WittVector.verschiebung (p := p) (R := A)))^[j] t) *
          (⇑(WittVector.frobenius (p := p) (R := A)))^[j] k) := by
  obtain ⟨k, hk⟩ := Polynomial.binomExpansion g θ ((⇑(WittVector.verschiebung (p := p) (R := A)))^[j] t)
  refine ⟨k, ?_⟩
  rw [hk, witt_lem_62, witt_lem_62, ← WittVector.eq_iterate_verschiebung h0,
    ← WittVector.iterate_verschiebung_mul_left, ← WittVector.iterate_verschiebung_mul_left,
    ← WittVector.iterate_verschiebung_mul_left]
  ring

def aux_sym_302 (g : Polynomial (WittVector p A)) (j : ℕ) (θ : WittVector p A) : WittVector p A :=
  θ + (⇑(WittVector.verschiebung (p := p) (R := A)))^[j] (WittVector.teichmuller p
    (-(g.eval θ).coeff j * Ring.inverse (((Polynomial.derivative g).eval θ).coeff 0) ^ p ^ j))

theorem aux_lem_9464 [CharP A p] (g : Polynomial (WittVector p A)) {j : ℕ} (hj : 0 < j) {θ : WittVector p A}
    (h0 : AuxNs4661 j (g.eval θ) 0) (hu : IsUnit (((Polynomial.derivative g).eval θ).coeff 0)) :
    AuxNs4661 (j + 1) (g.eval (aux_sym_302 g j θ)) 0 ∧ AuxNs4661 j (aux_sym_302 g j θ) θ := by
  have h_step_51736 : ∀ i < j, (g.eval θ).coeff i = 0 := fun i hi => (h0 i hi).trans (by simp)
  obtain ⟨k, hk⟩ := witt_poly_exists_of_coeff_lem g j θ (WittVector.teichmuller p
    (-(g.eval θ).coeff j * Ring.inverse (((Polynomial.derivative g).eval θ).coeff 0) ^ p ^ j)) h_step_51736
  refine ⟨fun i hi => ?_, ?_⟩
  · rw [aux_sym_302, hk, WittVector.zero_coeff]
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
        WittVector.teichmuller_coeff_zero, witt_coeff_eq_lem_44, witt_coeff_eq_lem_44,
        WittVector.iterate_verschiebung_coeff_eq_zero _ hj, zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero),
        mul_zero, zero_mul, add_zero, mul_assoc, ← mul_pow, Ring.inverse_mul_cancel _ hu, one_pow]
      ring
  · have hz : AuxNs4661 j ((⇑(WittVector.verschiebung (p := p) (R := A)))^[j] (WittVector.teichmuller p
        (-(g.eval θ).coeff j * Ring.inverse (((Polynomial.derivative g).eval θ).coeff 0) ^ p ^ j))) 0 :=
      fun i hi => by rw [WittVector.iterate_verschiebung_coeff_eq_zero _ hi, WittVector.zero_coeff]
    rw [witt_iff_lem_2] at hz ⊢
    rw [aux_sym_302, map_add, hz, map_zero, add_zero]

def aux_decl_214 (g : Polynomial (WittVector p A)) (n : ℕ) (θ : WittVector p A) : ℕ → WittVector p A
  | 0 => θ
  | k + 1 => aux_sym_302 g (n + k) (aux_decl_214 g n θ k)

theorem poly_coeff_of_witt_lem [CharP A p] (g : Polynomial (WittVector p A)) {n : ℕ} (hn : 0 < n) {θ : WittVector p A}
    (h0 : AuxNs4661 n (g.eval θ) 0) (hu : IsUnit (((Polynomial.derivative g).eval θ).coeff 0)) (k : ℕ) :
    AuxNs4661 (n + k) (g.eval (aux_decl_214 g n θ k)) 0 ∧ AuxNs4661 n (aux_decl_214 g n θ k) θ ∧
      ((Polynomial.derivative g).eval (aux_decl_214 g n θ k)).coeff 0 = ((Polynomial.derivative g).eval θ).coeff 0 := by
  induction k with
  | zero => exact ⟨h0, fun _ _ => rfl, rfl⟩
  | succ k ih =>
    obtain ⟨ih1, ih2, ih3⟩ := ih
    obtain ⟨s1, s2⟩ := aux_lem_9464 g (j := n + k) (by omega) ih1 (ih3 ▸ hu)
    refine ⟨by rw [← add_assoc]; exact s1, fun i hi => (s2 i (by omega)).trans (ih2 i hi), ?_⟩
    rw [← ih3]
    exact eval_of_witt_poly_lem_3 (Polynomial.derivative g) (fun i hi => s2 i (by omega)) 0 Nat.one_pos

theorem of_witt_poly_lem_2 [CharP A p] (g : Polynomial (WittVector p A)) {n : ℕ} (hn : 0 < n) {θ : WittVector p A}
    (h0 : AuxNs4661 n (g.eval θ) 0) (hu : IsUnit (((Polynomial.derivative g).eval θ).coeff 0)) {k l : ℕ}
    (aux_sym_8910 : k ≤ l) : AuxNs4661 (n + k) (aux_decl_214 g n θ l) (aux_decl_214 g n θ k) := by
  induction l, aux_sym_8910 using Nat.le_induction with
  | base => exact fun _ _ => rfl
  | succ l aux_sym_8910 ih =>
    have s := (aux_lem_9464 g (j := n + l) (by omega) (poly_coeff_of_witt_lem g hn h0 hu l).1
      ((poly_coeff_of_witt_lem g hn h0 hu l).2.2 ▸ hu)).2
    exact fun i hi => (s i (by omega)).trans (ih i hi)

theorem aux_sym_4325 : aux_sym_5167.V.AuxNs272.AuxNs4139 := by
  intro p _ A _ _ n g θ hn h0 hu
  refine ⟨WittVector.mk p fun i => (aux_decl_214 g n θ (i + 1)).coeff i, ?_, fun i hi => ?_⟩
  · have hθ : ∀ m, AuxNs4661 (m + 1) (WittVector.mk p fun i => (aux_decl_214 g n θ (i + 1)).coeff i) (aux_decl_214 g n θ (m + 1)) :=
      fun m i hi => ((of_witt_poly_lem_2 g hn h0 hu (k := i + 1) (l := m + 1) (by omega)) i (by omega)).symm
    refine WittVector.ext fun i => ?_
    rw [eval_of_witt_poly_lem_3 g (hθ i) i (Nat.lt_succ_self i), (poly_coeff_of_witt_lem g hn h0 hu (i + 1)).1 i (by omega)]
  · exact (poly_coeff_of_witt_lem g hn h0 hu (i + 1)).2.1 i hi

end AuxNs4139
end aux_sym_5167.V.AuxNs272
