module
public import Foundations.Derivation.DerivationMvpolyPoly

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section
namespace aux_sym_6310
open MvPolynomial
open scoped Polynomial

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {k : Type*} [Field k] [CharP k p]

namespace AuxNs6297

theorem aux_lem_3550 {σ : Type*} {δ : Derivation k (MvPolynomial σ k) (MvPolynomial σ k)}
    {s : Set σ} (h : ∀ u ∈ s, δ (X u) ∈ supported k s) {f : MvPolynomial σ k}
    (hf : f ∈ supported k s) : δ f ∈ supported k s := by
  rw [supported_eq_adjoin_X] at hf
  induction hf using Algebra.adjoin_induction with
  | mem x hx => obtain ⟨u, hu, rfl⟩ := hx; exact h u hu
  | algebraMap r => rw [Derivation.map_algebraMap]; exact Subalgebra.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Subalgebra.add_mem _ hx hy
  | mul x y hx' hy' hx hy =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact Subalgebra.add_mem _ (Subalgebra.mul_mem _ hx' hy) (Subalgebra.mul_mem _ hy' hx)

def aux_sym_5807 (i : Fin n) (j : ℕ) : Set (V n) := {v | v.1 ≠ i ∨ v.2 < j}

def mvpolyDef_3 (i : Fin n) (f : MvPolynomial (V n) k) : Prop := ∀ l, pderiv (i, l) f = 0

theorem aux_sym_6693 {i : Fin n} {j j' : ℕ} (h : j ≤ j') :
    supported k (aux_sym_5807 i j) ≤ supported k (aux_sym_5807 i j') :=
  supported_mono fun v aux_sym_6589 => by
    rcases aux_sym_6589 with h1 | h1
    · exact Or.inl h1
    · exact Or.inr (by omega)

theorem mvpoly_mem_lem_2 {i : Fin n} {l j : ℕ} (h : l < j) :
    (X (i, l) : MvPolynomial (V n) k) ∈ supported k (aux_sym_5807 i j) :=
  X_mem_supported.mpr (Or.inr h)

theorem of_mvpoly_lem_7 {i : Fin n} {j l : ℕ} {f : MvPolynomial (V n) k} (hf : f ∈ supported k (aux_sym_5807 i j))
    (hl : j ≤ l) : pderiv (i, l) f = 0 := by
  have := derivation_eqOn_supported (D₁ := pderiv (i, l)) (D₂ := 0) (s := aux_sym_5807 i j)
    (fun u hu => by
      have hu' : u ≠ (i, l) := by
        rintro rfl
        simp [aux_sym_5807] at hu
        omega
      simp [pderiv_X, hu']) hf
  simpa using this

theorem aux_mem_lem_1232 {i : Fin n} {j : ℕ} (l : ℕ) {f : MvPolynomial (V n) k}
    (hf : f ∈ supported k (aux_sym_5807 i j)) : pderiv (i, l) f ∈ supported k (aux_sym_5807 i j) :=
  aux_lem_3550 (fun u _ => by
    rw [pderiv_X, Pi.single_apply]
    split_ifs
    · exact Subalgebra.one_mem _
    · exact Subalgebra.zero_mem _) hf

section Main
variable (i : Fin n) (D : Derivation k (MvPolynomial (V n) k) (MvPolynomial (V n) k))

theorem aux_sym_7896 (hrec : ∀ j, 1 ≤ j → ∑ l ∈ Finset.range (j + 1),
      (X (i, l) : MvPolynomial (V n) k) ^ (p ^ (j - l) - 1) * D (X (i, l)) = 0)
    (j : ℕ) (hj : 1 ≤ j) : D (X (i, j)) =
      -∑ l ∈ Finset.range j, (X (i, l) : MvPolynomial (V n) k) ^ (p ^ (j - l) - 1) * D (X (i, l)) := by
  have := hrec j hj
  simp only [Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul] at this
  rw [eq_neg_iff_add_eq_zero, add_comm]
  exact this

theorem aux_sym_3826 (h0 : D (X (i, 0)) = 1)
    (hrec : ∀ j, 1 ≤ j → ∑ l ∈ Finset.range (j + 1),
      (X (i, l) : MvPolynomial (V n) k) ^ (p ^ (j - l) - 1) * D (X (i, l)) = 0)
    (j : ℕ) : D (X (i, j)) ∈ supported k (aux_sym_5807 i j) := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · rw [h0]; exact Subalgebra.one_mem _
    · rw [aux_sym_7896 i D hrec j hj]
      refine Subalgebra.neg_mem _ (Subalgebra.sum_mem _ fun l hl => ?_)
      have hl : l < j := Finset.mem_range.mp hl
      exact Subalgebra.mul_mem _ (Subalgebra.pow_mem _ (mvpoly_mem_lem_2 hl) _) (aux_sym_6693 hl.le (ih l hl))

theorem aux_lem_24899 (h0 : D (X (i, 0)) = 1)
    (hrec : ∀ j, 1 ≤ j → ∑ l ∈ Finset.range (j + 1),
      (X (i, l) : MvPolynomial (V n) k) ^ (p ^ (j - l) - 1) * D (X (i, l)) = 0)
    (j : ℕ) : ∃ aux_sym_6612 ∈ supported k (aux_sym_5807 i j),
      D (X (i, j + 1)) = -((X (i, j) : MvPolynomial (V n) k) ^ (p - 1) * D (X (i, j))) + aux_sym_6612 := by
  refine ⟨-∑ l ∈ Finset.range j,
    (X (i, l) : MvPolynomial (V n) k) ^ (p ^ (j + 1 - l) - 1) * D (X (i, l)), ?_, ?_⟩
  · refine Subalgebra.neg_mem _ (Subalgebra.sum_mem _ fun l hl => ?_)
    have hl : l < j := Finset.mem_range.mp hl
    exact Subalgebra.mul_mem _ (Subalgebra.pow_mem _ (mvpoly_mem_lem_2 hl) _)
      (aux_sym_6693 hl.le (aux_sym_3826 i D h0 hrec l))
  · rw [aux_sym_7896 i D hrec (j + 1) (by omega), Finset.sum_range_succ, show j + 1 - j = 1 by omega,
      pow_one]
    ring

theorem aux_sym_6734 (aux_sym_8036 : ∀ v : V n, v.1 ≠ i → D (X v) = 0) (h0 : D (X (i, 0)) = 1)
    (hrec : ∀ j, 1 ≤ j → ∑ l ∈ Finset.range (j + 1),
      (X (i, l) : MvPolynomial (V n) k) ^ (p ^ (j - l) - 1) * D (X (i, l)) = 0)
    {j : ℕ} {f : MvPolynomial (V n) k} (hf : f ∈ supported k (aux_sym_5807 i j)) :
    D f ∈ supported k (aux_sym_5807 i j) := by
  refine aux_lem_3550 (fun u hu => ?_) hf
  by_cases h1 : u.1 = i
  · obtain ⟨a, b⟩ := u
    simp only at h1
    subst h1
    have hb : b < j := by simpa [aux_sym_5807] using hu
    exact aux_sym_6693 hb.le (aux_sym_3826 a D h0 hrec b)
  · rw [aux_sym_8036 u h1]; exact Subalgebra.zero_mem _

theorem eq_zero_of_mvpoly_lem_22 {x : MvPolynomial (V n) k} {m : ℕ} (hm : ¬ p ∣ m)
    (h : x * (m : MvPolynomial (V n) k) = 0) : x = 0 := by
  have h_step_10306 : (m : MvPolynomial (V n) k) ≠ 0 := by
    rw [← map_natCast (C : k →+* MvPolynomial (V n) k), Ne, C_eq_zero,
      CharP.cast_eq_zero_iff k p]
    exact hm
  exact (mul_eq_zero.mp h).resolve_right h_step_10306

theorem aux_sym_10209 (aux_sym_8036 : ∀ v : V n, v.1 ≠ i → D (X v) = 0) (h0 : D (X (i, 0)) = 1)
    (hrec : ∀ j, 1 ≤ j → ∑ l ∈ Finset.range (j + 1),
      (X (i, l) : MvPolynomial (V n) k) ^ (p ^ (j - l) - 1) * D (X (i, l)) = 0) :
    ∀ j, ∀ f b : MvPolynomial (V n) k, f ∈ supported k (aux_sym_5807 i j) → b ∈ supported k (aux_sym_5807 i j) →
      mvpolyDef_3 i b → D f = b * D (X (i, j)) → b = 0 ∧ mvpolyDef_3 i f := by
  intro j
  induction j with
  | zero =>
    intro f b hf hb _ hD
    have hD0 : D f = 0 := by
      have := derivation_eqOn_supported (D₁ := D) (D₂ := 0) (s := aux_sym_5807 i 0)
        (fun u hu => by
          have hu' : u.1 ≠ i := by simpa [aux_sym_5807] using hu
          simp [aux_sym_8036 u hu']) hf
      simpa using this
    rw [hD0, h0, mul_one] at hD
    exact ⟨hD.symm, fun l => of_mvpoly_lem_7 hf (Nat.zero_le l)⟩
  | succ j ih =>
    intro f b hf hb hbc hD
    have aux_sym_6589 : ((i, j) : V n) ∉ aux_sym_5807 i j := by simp [aux_sym_5807]
    have h_step_10179 : aux_sym_5807 i (j + 1) \ {((i, j) : V n)} = aux_sym_5807 i j := by
      ext ⟨a, c⟩
      by_cases ha : a = i
      · subst ha; simp [aux_sym_5807]; omega
      · simp [aux_sym_5807, ha]
    have hP : AuxNs4237 (supported k (aux_sym_5807 i j)) (aux_sym_153 (i, j) f) := by
      have := of_mvpoly_lem_406 (k := k) (v := ((i, j) : V n)) hf
      rwa [h_step_10179] at this
    have hB : AuxNs4237 (supported k (aux_sym_5807 i j)) (aux_sym_153 (i, j) b) := by
      have := of_mvpoly_lem_406 (k := k) (v := ((i, j) : V n)) hb
      rwa [h_step_10179] at this
    have hfP : f = (aux_sym_153 (i, j) f).eval (X (i, j)) := (eval_eq_of_mvpoly_lem_51 _ f).symm
    have h_step_12549 : b = (aux_sym_153 (i, j) b).eval (X (i, j)) := (eval_eq_of_mvpoly_lem_51 _ b).symm
    set P := aux_sym_153 (k := k) ((i, j) : V n) f with h_step_45036
    set B := aux_sym_153 (k := k) ((i, j) : V n) b with h_step_18648
    set aux_sym_4629 := D (X (i, j)) with h_step_36267
    have hcj : aux_sym_4629 ∈ supported k (aux_sym_5807 i j) := aux_sym_3826 i D h0 hrec j
    obtain ⟨aux_sym_6612, hr0, hc⟩ := aux_lem_24899 i D h0 hrec j
    rw [← h_step_36267] at hc
    have hBc : ∀ r l, pderiv (i, l) (B.coeff r) = 0 := by
      intro r l
      by_cases hl : j ≤ l
      · exact of_mvpoly_lem_7 (hB r) hl
      · have hne' : ((i, j) : V n) ≠ (i, l) := by
          intro h; simp at h; omega
        have h1 := poly_eval_eq_of_derivation_lem_3 (pderiv (i, l)) B (X (i, j))
        rw [← h_step_12549, hbc l, pderiv_X, Pi.single_apply, if_neg hne', mul_zero, add_zero] at h1
        have h2 := eq_zero_of_eval_lem_2 aux_sym_6589 (fun r => by rw [coeff_eq_of_derivation_poly_lem]; exact aux_mem_lem_1232 l (hB r)) h1.symm
        have h3 := Polynomial.ext_iff.mp h2 r
        rwa [coeff_eq_of_derivation_poly_lem, Polynomial.coeff_zero] at h3
    have h_step_44554 : ∀ r, ¬ p ∣ r → B.coeff r = 0 := by
      have h1 := poly_eval_eq_of_derivation_lem_3 (pderiv ((i, j) : V n)) B (X (i, j))
      rw [← h_step_12549, hbc j, pderiv_X_self, mul_one] at h1
      have hdc : aux_sym_7769 (pderiv ((i, j) : V n)) B = 0 := by
        refine Polynomial.ext fun r => ?_; rw [coeff_eq_of_derivation_poly_lem, Polynomial.coeff_zero]; exact of_mvpoly_lem_7 (hB r) le_rfl
      rw [hdc, Polynomial.eval_zero, zero_add] at h1
      have h2 := eq_zero_of_eval_lem_2 aux_sym_6589 hB.aux_lem_224 h1.symm
      intro r hr
      obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 :=
        ⟨r - 1, by
          have : r ≠ 0 := by rintro rfl; exact hr (dvd_zero p)
          omega⟩
      have h3 := Polynomial.ext_iff.mp h2 r'
      rw [Polynomial.coeff_derivative, Polynomial.coeff_zero] at h3
      exact eq_zero_of_mvpoly_lem_22 hr (by push_cast; exact h3)
    have hQ : (aux_sym_7769 D P + Polynomial.C aux_sym_4629 * Polynomial.derivative P -
        B * (Polynomial.C aux_sym_6612 - Polynomial.X ^ (p - 1) * Polynomial.C aux_sym_4629)).eval (X (i, j)) = 0 := by
      have h1 := poly_eval_eq_of_derivation_lem_3 D P (X (i, j))
      rw [← hfP, ← h_step_36267] at h1
      simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X]
      rw [← h_step_12549]
      have h2 : D f = b * (-((X (i, j) : MvPolynomial (V n) k) ^ (p - 1) * aux_sym_4629) + aux_sym_6612) := by
        rw [hD, hc]
      rw [h1] at h2
      linear_combination h2
    have h_step_9324 : AuxNs4237 (supported k (aux_sym_5807 i j)) (aux_sym_7769 D P) := fun r => by
      rw [coeff_eq_of_derivation_poly_lem]; exact aux_sym_6734 i D aux_sym_8036 h0 hrec (hP r)
    have h_step_17208 := eq_zero_of_eval_lem_2 aux_sym_6589
      ((h_step_9324.add ((AuxNs4237.C hcj).mul hP.aux_lem_224)).aux_sym_60
        (hB.mul ((AuxNs4237.C hr0).aux_sym_60 ((AuxNs4237.aux_lem_139 _).mul (AuxNs4237.C hcj))))) hQ
    have hE : ∀ r, D (P.coeff r) + aux_sym_4629 * (P.coeff (r + 1) * ((r : MvPolynomial (V n) k) + 1)) -
        (B.coeff r * aux_sym_6612 - (if p - 1 ≤ r then B.coeff (r - (p - 1)) else 0) * aux_sym_4629) = 0 := by
      intro r
      have h1 := Polynomial.ext_iff.mp h_step_17208 r
      rw [Polynomial.coeff_zero, Polynomial.coeff_sub, Polynomial.coeff_add, coeff_eq_of_derivation_poly_lem,
        Polynomial.coeff_C_mul, Polynomial.coeff_derivative, mul_sub, Polynomial.coeff_sub,
        Polynomial.coeff_mul_C, ← mul_assoc B, Polynomial.coeff_mul_C,
        Polynomial.coeff_mul_X_pow'] at h1
      linear_combination h1
    have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
    have hB0 : B = 0 := by
      refine Polynomial.ext fun r => ?_
      rw [Polynomial.coeff_zero]
      by_cases hr : p ∣ r
      · obtain ⟨m, rfl⟩ := hr
        have e := hE (p * m + (p - 1))
        have hnd : ¬ p ∣ p * m + (p - 1) := by
          intro h
          have h' := (Nat.dvd_add_right (dvd_mul_right p m)).mp h
          have := Nat.le_of_dvd (by omega) h'
          omega
        have hcast : ((p * m + (p - 1) : ℕ) : MvPolynomial (V n) k) + 1 = 0 := by
          have := (CharP.cast_eq_zero_iff (MvPolynomial (V n) k) p (p * m + (p - 1) + 1)).mpr
            ⟨m + 1, by rw [Nat.mul_succ]; omega⟩
          rwa [Nat.cast_succ] at this
        rw [h_step_44554 _ hnd, if_pos (by omega), show p * m + (p - 1) - (p - 1) = p * m by omega,
          hcast] at e
        have h_step_14152 : D (P.coeff (p * m + (p - 1))) = (-B.coeff (p * m)) * aux_sym_4629 := by
          linear_combination e
        have := ih _ _ (hP _) (Subalgebra.neg_mem _ (hB _))
          (fun l => by rw [map_neg, hBc, neg_zero]) h_step_14152
        exact neg_eq_zero.mp this.1
      · exact h_step_44554 r hr
    have aux_sym_989 : b = 0 := by rw [h_step_12549, hB0, Polynomial.eval_zero]
    have h_step_42058 : ∀ r, D (P.coeff r) = (-(P.coeff (r + 1) * ((r : MvPolynomial (V n) k) + 1))) * aux_sym_4629 := by
      intro r
      have e := hE r
      rw [hB0] at e
      simp only [Polynomial.coeff_zero, ite_self] at e
      linear_combination e
    have hconst : ∀ d r, P.natDegree ≤ r + d →
        mvpolyDef_3 i (P.coeff r) ∧ P.coeff (r + 1) * ((r : MvPolynomial (V n) k) + 1) = 0 := by
      intro d
      induction d with
      | zero =>
        intro r hr
        have hz : P.coeff (r + 1) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        refine ⟨(ih _ 0 (hP r) (Subalgebra.zero_mem _) (fun l => map_zero _)
          (by rw [h_step_42058 r, hz]; ring)).2, by rw [hz, zero_mul]⟩
      | succ d h_step_5647 =>
        intro r hr
        have h1 := (h_step_5647 (r + 1) (by omega)).1
        have := ih _ _ (hP r) (Subalgebra.neg_mem _ (Subalgebra.mul_mem _ (hP _)
          (Subalgebra.add_mem _ (Subalgebra.natCast_mem _ r) (Subalgebra.one_mem _))))
          (fun l => by simp [h1 l]) (h_step_42058 r)
        exact ⟨this.2, neg_eq_zero.mp this.1⟩
    refine ⟨aux_sym_989, fun l => ?_⟩
    have h1 := poly_eval_eq_of_derivation_lem_3 (pderiv (i, l)) P (X (i, j))
    rw [← hfP] at h1
    rw [h1]
    have hdc : aux_sym_7769 (pderiv (i, l)) P = 0 := by
      refine Polynomial.ext fun r => ?_; rw [coeff_eq_of_derivation_poly_lem, Polynomial.coeff_zero]
      exact (hconst P.natDegree r (by omega)).1 l
    have aux_sym_2511 : Polynomial.derivative P = 0 := by
      refine Polynomial.ext fun r => ?_; rw [Polynomial.coeff_derivative, Polynomial.coeff_zero]
      exact (hconst P.natDegree r (by omega)).2
    rw [hdc, aux_sym_2511]
    simp

end Main
end AuxNs6297

open AuxNs6297 in
theorem mvpoly_eq_zero_of_derivation_finset_lem (i : Fin n)
    (D : Derivation k (MvPolynomial (V n) k) (MvPolynomial (V n) k))
    (aux_sym_8036 : ∀ v : V n, v.1 ≠ i → D (X v) = 0) (h0 : D (X (i, 0)) = 1)
    (hrec : ∀ j, 1 ≤ j → ∑ l ∈ Finset.range (j + 1),
      (X (i, l) : MvPolynomial (V n) k) ^ (p ^ (j - l) - 1) * D (X (i, l)) = 0)
    {F : MvPolynomial (V n) k} (hF : D F = 0) (j : ℕ) : pderiv (i, j) F = 0 := by
  have hF' : F ∈ supported k (aux_sym_5807 i (F.vars.sup fun v => v.2 + 1)) := by
    rw [mem_supported]
    intro v aux_sym_6589
    exact Or.inr (Nat.lt_of_lt_of_le (Nat.lt_succ_self _)
      (Finset.le_sup (f := fun v : V n => v.2 + 1) (Finset.mem_coe.mp aux_sym_6589)))
  have := aux_sym_10209 i D aux_sym_8036 h0 hrec _ F 0 hF' (Subalgebra.zero_mem _) (fun l => map_zero _)
    (by rw [hF, zero_mul])
  exact this.2 j

theorem of_mvpoly_lem_170 {σ : Type*} [PerfectRing k p] {F : MvPolynomial σ k}
    (h : ∀ v, pderiv v F = 0) : ¬ Irreducible F := by
  classical
  have hdvd : ∀ m ∈ F.support, ∀ v, p ∣ m v := by
    intro m hm v
    rcases Nat.eq_zero_or_pos (m v) with h0 | hpos
    · rw [h0]; exact dvd_zero p
    have h1 := coeff_pderiv (i := v) F (m - Finsupp.single v 1)
    rw [h v, aux_lem_572] at h1
    have hm' : m - Finsupp.single v 1 + Finsupp.single v 1 = m := by
      ext u
      by_cases hu : u = v
      · subst hu; simp; omega
      · simp [Ne.symm hu]
    rw [hm'] at h1
    have hc : AddMonoidAlgebra.coeff F m ≠ 0 := mem_support_iff.mp hm
    have h2 : (((m - Finsupp.single v 1 : σ →₀ ℕ) v : ℕ) : k) + 1 = 0 := by
      rcases mul_eq_zero.mp h1.symm with h2 | h2
      · exact absurd h2 hc
      · exact h2
    have e : ((m - Finsupp.single v 1 : σ →₀ ℕ) v) + 1 = m v := by simp; omega
    have h3 : ((m v : ℕ) : k) = 0 := by rw [← e]; push_cast; exact h2
    exact (CharP.cast_eq_zero_iff k p _).mp h3
  set G : MvPolynomial σ k := ∑ m ∈ F.support,
    monomial (Finsupp.mapRange (fun x => x / p) (Nat.zero_div p) m)
      ((frobeniusEquiv k p).symm (AddMonoidAlgebra.coeff F m)) with h_step_15761
  have hG : G ^ p = F := by
    rw [h_step_15761, sum_pow_char]
    conv_rhs => rw [← support_sum_monomial_coeff F]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hmm : p • Finsupp.mapRange (fun x => x / p) (Nat.zero_div p) m = m := by
      ext v; simp [Nat.mul_div_cancel' (hdvd m hm v)]
    have hfr := frobenius_apply_frobeniusEquiv_symm k p (AddMonoidAlgebra.coeff F m)
    rw [frobenius_def] at hfr
    rw [monomial_pow, hmm, hfr]
  intro hirr
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  rw [← hG] at hirr
  rcases hirr.isUnit_or_isUnit (a := G ^ (p - 1)) (b := G)
    (by rw [← pow_succ]; congr 1; omega) with hu | hu
  · exact hirr.not_isUnit (by
      have : IsUnit G := (isUnit_pow_iff (by omega)).mp hu
      exact this.pow p)
  · exact hirr.not_isUnit (hu.pow p)

end aux_sym_6310
