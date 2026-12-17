import Proofs.WittVector.WittMvpolyPolyMono

section

namespace aux_sym_4781.aux_sym_5760

open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450

private theorem finsupp_eq_lem_147 {p : ℕ} {ι : Type} {dep : ι → ℕ} (w : aux_sym_384 dep) (e : ℕ) :
    aux_sym_377 p (1 : ι → ℝ) (Finsupp.single w e) = e * aux_sym_3308 p w := by
  simp [aux_sym_377, Finsupp.weight_apply, Finsupp.sum_single_index]

private theorem coeff_finsupp_of_witt_lem_2 {p : ℕ} {K : Type} [Field K] {ι S : Type} [CommRing S]
    [Algebra K S] {dep : ι → ℕ} (z : ι → WittVector p S) (w : aux_sym_384 dep) (e : ℕ) (a : aux_sym_87 dep) :
    ev K dep z (MvPolynomial.monomial (Finsupp.single w e + a) 1) =
      (z w.1.1).coeff w.1.2 ^ e * ev K dep z (MvPolynomial.monomial a 1) := by
  rw [MvPolynomial.monomial_single_add, map_mul, map_pow]
  simp [ev]

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {η S : Type} [CommRing S]
  [Algebra K S]

private theorem witt_mvpoly_mem_lem (x : η → WittVector p S) {v u : S} {c : ℕ}
    (hvu : v * u = 1) (aux_sym_6589 : v ∈ submoduleDef_114 p K n x (c * (p / p ^ n))) (a : aux_sym_87 fun _ : Option η => n)
    (N : ℕ) (hN : aux_sym_377 p 1 a ≤ N * (p / p ^ n)) :
    v ^ N * ev K _ (fun o : Option η => o.elim (WittVector.teichmuller p u) x)
        (MvPolynomial.monomial a 1) ∈ submoduleDef_114 p K n x (c * N * (p / p ^ n) + aux_sym_377 p 1 a) := by
  have hq : (0 : ℝ) < p / p ^ n := by have := (Fact.out : p.Prime).pos; positivity
  induction a using Finsupp.induction generalizing N with
  | zero =>
    have h := aux_lem_4412 aux_sym_6589 N
    rw [show (N : ℝ) * (c * (p / p ^ n)) = c * N * (p / p ^ n) by ring] at h
    simpa [aux_sym_377] using h
  | single_add w e a _ he ih =>
    rw [coeff_finsupp_of_witt_lem_2]
    rw [aux_lem_25787, finsupp_eq_lem_147] at hN ⊢
    have ha : 0 ≤ aux_sym_377 p 1 a := aux_le_lem_931 (fun _ => zero_le_one) a
    obtain ⟨⟨_ | l, j⟩, hj⟩ := w
    · obtain rfl | hj0 := j.eq_zero_or_pos
      swap
      · simp [WittVector.teichmuller_coeff_pos (p := p) u j hj0, zero_pow he]
      have h_step_37899 : aux_sym_3308 (dep := fun _ : Option η => n) p ⟨(none, 0), hj⟩ = p / p ^ n := by simp [aux_sym_3308]
      rw [h_step_37899] at hN ⊢
      have heN : (e : ℝ) * (p / p ^ n) ≤ N * (p / p ^ n) := by linarith
      obtain ⟨N, rfl⟩ := Nat.exists_eq_add_of_le (by exact_mod_cast le_of_mul_le_mul_right heN hq)
      simp only [Option.elim_none, WittVector.teichmuller_coeff_zero]
      rw [pow_add, mul_mul_mul_comm, ← mul_pow, hvu, one_pow, one_mul]
      refine aux_lem_8859 p K n x ?_ (ih N (by push_cast at hN; linarith))
      have : 0 ≤ (c : ℝ) * e * (p / p ^ n) + e * (p / p ^ n) := by positivity
      push_cast
      linarith
    · have h_step_37899 : aux_sym_3308 (dep := fun _ : η => n) p ⟨(l, j), hj⟩ =
          aux_sym_3308 (dep := fun _ : Option η => n) p ⟨(some l, j), hj⟩ := rfl
      have := aux_lt_lem_377 (dep := fun _ : η => n) (p := p) ⟨(l, j), hj⟩
      have hx := aux_lem_4412 (coeff_mem_lem_59 K x (⟨(l, j), hj⟩ : aux_sym_384 fun _ : η => n)) e
      rw [mul_left_comm]
      convert aux_mem_lem_1003 hx (ih N (by nlinarith)) using 2
      · rw [h_step_37899]
        ring
      · rfl

variable (p K n) in
theorem aux_sym_7142 (x : η → WittVector p S) (u : S) (a : aux_sym_87 fun _ : Option η => n) :
    ev K _ (fun o : Option η => o.elim (WittVector.teichmuller p u) x)
        (MvPolynomial.monomial a 1) = 0 ∨
      ∃ (m : ℕ) (b : aux_sym_87 fun _ : η => n),
        ev K _ (fun o : Option η => o.elim (WittVector.teichmuller p u) x)
            (MvPolynomial.monomial a 1) = u ^ m * ev K _ x (MvPolynomial.monomial b 1) ∧
        aux_sym_377 p 1 a = m * ((p : ℝ) / p ^ n) + aux_sym_377 p 1 b := by
  induction a using Finsupp.induction with
  | zero => exact Or.inr ⟨0, 0, by simp, by simp [aux_sym_377]⟩
  | single_add w e a _ he ih =>
    rw [coeff_finsupp_of_witt_lem_2, aux_lem_25787, finsupp_eq_lem_147]
    rcases ih with h | ⟨m, b, h, hd⟩
    · exact Or.inl (by rw [h, mul_zero])
    obtain ⟨⟨_ | l, j⟩, hj⟩ := w
    · obtain rfl | hpos := j.eq_zero_or_pos
      · refine Or.inr ⟨e + m, b, ?_, ?_⟩
        · simp only [Option.elim_none, WittVector.teichmuller_coeff_zero]
          rw [h]
          ring
        · have h_step_37899 : aux_sym_3308 (dep := fun _ : Option η => n) p ⟨(none, 0), hj⟩ = p / p ^ n := by
            simp [aux_sym_3308]
          rw [h_step_37899, hd]
          push_cast
          ring
      · left
        simp [WittVector.teichmuller_coeff_pos (p := p) u j hpos, zero_pow he]
    · have hj' : j < n := hj
      let w : aux_sym_384 fun _ : η => n := ⟨(l, j), hj'⟩
      refine Or.inr ⟨m, Finsupp.single w e + b, ?_, ?_⟩
      · calc _ = (x l).coeff j ^ e * (u ^ m * ev K _ x (MvPolynomial.monomial b 1)) :=
              congrArg (fun t => (x l).coeff j ^ e * t) h
          _ = u ^ m * ((x l).coeff j ^ e * ev K _ x (MvPolynomial.monomial b 1)) := by ring
          _ = _ := congrArg (fun t => u ^ m * t) (coeff_finsupp_of_witt_lem_2 x w e b).symm
      · rw [aux_lem_25787, finsupp_eq_lem_147, hd]
        have h_step_37899 : aux_sym_3308 p w = aux_sym_3308 (dep := fun _ : Option η => n) p ⟨(some l, j), hj⟩ := rfl
        rw [h_step_37899]
        ring

theorem aux_lem_5013 : wittPrimeOptionDef_5 := by
  intro p _ K _ _ n η S _ _ x v u c k hn hvu aux_sym_6589 y hy
  obtain ⟨Q, hQ, rfl⟩ := Submodule.mem_map.1 hy
  have aux_sym_10642 : v ∈ submoduleDef_114 p K n x (c * (p / p ^ n)) := by simpa [mul_div_assoc] using aux_sym_6589 0 hn
  have hk : ((k * p ^ (n - 1) : ℕ) : ℝ) * (p / p ^ n) = k := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_lt hn
    have := (Fact.out : p.Prime).pos
    rw [Nat.add_sub_cancel, Nat.cast_mul, Nat.cast_pow, pow_succ]
    field_simp
  rw [AlgHom.toLinearMap_apply, ← Q.support_sum_monomial_coeff, map_sum, Finset.mul_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  have aux_sym_8921 : aux_sym_377 p 1 a ≤ k := aux_sym_6919.1 hQ a ha
  rw [show MvPolynomial.monomial a (Q.coeff a) = Q.coeff a • MvPolynomial.monomial a 1 by
    rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one], map_smul, mul_smul_comm]
  refine Submodule.smul_mem _ _ (aux_lem_8859 p K n x ?_ (witt_mvpoly_mem_lem x hvu aux_sym_10642 a
    (k * p ^ (n - 1)) (by rwa [hk])))
  rw [mul_assoc, hk]
  push_cast
  linarith

end aux_sym_4781.aux_sym_5760
