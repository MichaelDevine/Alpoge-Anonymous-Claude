import Proofs.WittSubspace.WittSubspaceNs626CharPSubmoduleLe70

section

namespace ExplicitBounds.WittSubspaceNs626

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048

private theorem witt_subspace_eq_lem_2918 {p : ℕ} {ι : Type} {dep : ι → ℕ} (w : ConvexMeasureNs106 dep) (e : ℕ) :
    deg_ne_lem p (1 : ι → ℝ) (Finsupp.single w e) = e * val_iff_lem_160 p w := by
  simp [deg_ne_lem, Finsupp.weight_apply, Finsupp.sum_single_index]

private theorem coeff_eq_of_witt_prime_lem_22 {p : ℕ} {K : Type} [Field K] {ι S : Type} [CommRing S]
    [Algebra K S] {dep : ι → ℕ} (z : ι → WittVector p S) (w : ConvexMeasureNs106 dep) (e : ℕ) (a : CombinatoricsGraphNs4 dep) :
    ev K dep z (MvPolynomial.monomial (Finsupp.single w e + a) 1) =
      (z w.1.1).coeff w.1.2 ^ e * ev K dep z (MvPolynomial.monomial a 1) := by
  rw [MvPolynomial.monomial_single_add, map_mul, map_pow]
  simp [ev]

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {η S : Type} [CommRing S]
  [Algebra K S]

private theorem witt_teichmuller_mvpoly_mem_lem (x : η → WittVector p S) {v u : S} {c : ℕ}
    (hvu : v * u = 1) (core_arithmetic_eq_lem_15176 : v ∈ wittSubmoduleWittDef_2 p K n x (c * (p / p ^ n))) (a : CombinatoricsGraphNs4 fun _ : Option η => n)
    (N : ℕ) (hN : deg_ne_lem p 1 a ≤ N * (p / p ^ n)) :
    v ^ N * ev K _ (fun o : Option η => o.elim (WittVector.teichmuller p u) x)
        (MvPolynomial.monomial a 1) ∈ wittSubmoduleWittDef_2 p K n x (c * N * (p / p ^ n) + deg_ne_lem p 1 a) := by
  have hq : (0 : ℝ) < p / p ^ n := by have := (Fact.out : p.Prime).pos; positivity
  induction a using Finsupp.induction generalizing N with
  | zero =>
    have h := witt_subspace_eq_of_witt_abs_lem core_arithmetic_eq_lem_15176 N
    rw [show (N : ℝ) * (c * (p / p ^ n)) = c * N * (p / p ^ n) by ring] at h
    simpa [deg_ne_lem] using h
  | single_add w e a _ he ih =>
    rw [coeff_eq_of_witt_prime_lem_22]
    rw [witt_subspace_le_lem_1044, witt_subspace_eq_lem_2918] at hN ⊢
    have ha : 0 ≤ deg_ne_lem p 1 a := witt_subspace_le_lem_98 (fun _ => zero_le_one) a
    obtain ⟨⟨_ | l, j⟩, hj⟩ := w
    · obtain rfl | hj0 := j.eq_zero_or_pos
      swap
      · simp [WittVector.teichmuller_coeff_pos (p := p) u j hj0, zero_pow he]
      have h_step_hyp_42908 : val_iff_lem_160 (dep := fun _ : Option η => n) p ⟨(none, 0), hj⟩ = p / p ^ n := by simp [val_iff_lem_160]
      rw [h_step_hyp_42908] at hN ⊢
      have heN : (e : ℝ) * (p / p ^ n) ≤ N * (p / p ^ n) := by linarith
      obtain ⟨N, rfl⟩ := Nat.exists_eq_add_of_le (by exact_mod_cast le_of_mul_le_mul_right heN hq)
      simp only [Option.elim_none, WittVector.teichmuller_coeff_zero]
      rw [pow_add, mul_mul_mul_comm, ← mul_pow, hvu, one_pow, one_mul]
      refine submodule_le_lem_70 p K n x ?_ (ih N (by push_cast at hN; linarith))
      have : 0 ≤ (c : ℝ) * e * (p / p ^ n) + e * (p / p ^ n) := by positivity
      push_cast
      linarith
    · have h_step_hyp_42908 : val_iff_lem_160 (dep := fun _ : η => n) p ⟨(l, j), hj⟩ =
          val_iff_lem_160 (dep := fun _ : Option η => n) p ⟨(some l, j), hj⟩ := rfl
      have := witt_subspace_le_lem_354 (dep := fun _ : η => n) (p := p) ⟨(l, j), hj⟩
      have hx := witt_subspace_eq_of_witt_abs_lem (witt_subspace_prop_of_witt_mvpoly_lem_86 K x (⟨(l, j), hj⟩ : ConvexMeasureNs106 fun _ : η => n)) e
      rw [mul_left_comm]
      convert witt_subspace_mem_lem_228 hx (ih N (by nlinarith)) using 2
      · rw [h_step_hyp_42908]
        ring
      · rfl

variable (p K n) in
theorem witt_teichmuller_exists_of_prime_lem (x : η → WittVector p S) (u : S) (a : CombinatoricsGraphNs4 fun _ : Option η => n) :
    ev K _ (fun o : Option η => o.elim (WittVector.teichmuller p u) x)
        (MvPolynomial.monomial a 1) = 0 ∨
      ∃ (m : ℕ) (b : CombinatoricsGraphNs4 fun _ : η => n),
        ev K _ (fun o : Option η => o.elim (WittVector.teichmuller p u) x)
            (MvPolynomial.monomial a 1) = u ^ m * ev K _ x (MvPolynomial.monomial b 1) ∧
        deg_ne_lem p 1 a = m * ((p : ℝ) / p ^ n) + deg_ne_lem p 1 b := by
  induction a using Finsupp.induction with
  | zero => exact Or.inr ⟨0, 0, by simp, by simp [deg_ne_lem]⟩
  | single_add w e a _ he ih =>
    rw [coeff_eq_of_witt_prime_lem_22, witt_subspace_le_lem_1044, witt_subspace_eq_lem_2918]
    rcases ih with h | ⟨m, b, h, hd⟩
    · exact Or.inl (by rw [h, mul_zero])
    obtain ⟨⟨_ | l, j⟩, hj⟩ := w
    · obtain rfl | hpos := j.eq_zero_or_pos
      · refine Or.inr ⟨e + m, b, ?_, ?_⟩
        · simp only [Option.elim_none, WittVector.teichmuller_coeff_zero]
          rw [h]
          ring
        · have h_step_hyp_42908 : val_iff_lem_160 (dep := fun _ : Option η => n) p ⟨(none, 0), hj⟩ = p / p ^ n := by
            simp [val_iff_lem_160]
          rw [h_step_hyp_42908, hd]
          push_cast
          ring
      · left
        simp [WittVector.teichmuller_coeff_pos (p := p) u j hpos, zero_pow he]
    · have hj' : j < n := hj
      let w : ConvexMeasureNs106 fun _ : η => n := ⟨(l, j), hj'⟩
      refine Or.inr ⟨m, Finsupp.single w e + b, ?_, ?_⟩
      · calc _ = (x l).coeff j ^ e * (u ^ m * ev K _ x (MvPolynomial.monomial b 1)) :=
              congrArg (fun t => (x l).coeff j ^ e * t) h
          _ = u ^ m * ((x l).coeff j ^ e * ev K _ x (MvPolynomial.monomial b 1)) := by ring
          _ = _ := congrArg (fun t => u ^ m * t) (coeff_eq_of_witt_prime_lem_22 x w e b).symm
      · rw [witt_subspace_le_lem_1044, witt_subspace_eq_lem_2918, hd]
        have h_step_hyp_42908 : val_iff_lem_160 p w = val_iff_lem_160 (dep := fun _ : Option η => n) p ⟨(some l, j), hj⟩ := rfl
        rw [h_step_hyp_42908]
        ring

theorem witt_subspace_eq_lem_498 : IsWittTeichmullerPrimeLtPred := by
  intro p _ K _ _ n η S _ _ x v u c k hn hvu core_arithmetic_eq_lem_15176 y hy
  obtain ⟨Q, hQ, rfl⟩ := Submodule.mem_map.1 hy
  have abs_sum_le_lem_246 : v ∈ wittSubmoduleWittDef_2 p K n x (c * (p / p ^ n)) := by simpa [mul_div_assoc] using core_arithmetic_eq_lem_15176 0 hn
  have hk : ((k * p ^ (n - 1) : ℕ) : ℝ) * (p / p ^ n) = k := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_lt hn
    have := (Fact.out : p.Prime).pos
    rw [Nat.add_sub_cancel, Nat.cast_mul, Nat.cast_pow, pow_succ]
    field_simp
  rw [AlgHom.toLinearMap_apply, ← Q.support_sum_monomial_coeff, map_sum, Finset.mul_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  have IsPolyCoeffNatDegLePred6 : deg_ne_lem p 1 a ≤ k := supp_iff_lem_50.1 hQ a ha
  rw [show MvPolynomial.monomial a (Q.coeff a) = Q.coeff a • MvPolynomial.monomial a 1 by
    rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one], map_smul, mul_smul_comm]
  refine Submodule.smul_mem _ _ (submodule_le_lem_70 p K n x ?_ (witt_teichmuller_mvpoly_mem_lem x hvu abs_sum_le_lem_246 a
    (k * p ^ (n - 1)) (by rwa [hk])))
  rw [mul_assoc, hk]
  push_cast
  linarith

end ExplicitBounds.WittSubspaceNs626
