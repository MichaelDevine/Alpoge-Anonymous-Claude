module
public import Proofs.WittSubspace.CombinatoricsGraphNs30WittSubmoduleWitt

@[expose] public section

noncomputable section
namespace Arithmetic2.V.CombinatoricsGraphNs30
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

theorem witt_subspace_eq_lem_2918 {ι : Type} {dep : ι → ℕ} (p : ℕ) (w : ConvexMeasureNs106 dep) (e : ℕ) :
    deg_ne_lem p (1 : ι → ℝ) (Finsupp.single w e) = e * val_iff_lem_160 p w := by
  simp [deg_ne_lem, Finsupp.weight_apply, Finsupp.sum_single_index]

theorem coeff_eq_of_witt_prime_lem_22 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι S : Type} [CommRing S] [Algebra K S]
    {dep : ι → ℕ} (z : ι → WittVector p S) (w : ConvexMeasureNs106 dep) (e : ℕ) (a : CombinatoricsGraphNs4 dep) :
    ev K dep z (monomial (Finsupp.single w e + a) 1) = (z w.1.1).coeff w.1.2 ^ e * ev K dep z (monomial a 1) := by
  rw [show monomial (Finsupp.single w e + a) (1 : K) = monomial (Finsupp.single w e) 1 * monomial a 1 by
    rw [monomial_mul_monomial, one_mul], map_mul, ← X_pow_eq_monomial, map_pow]
  simp only [ev, aeval_X]

theorem witt_teichmuller_exists_of_prime_lem (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) {η S : Type} [CommRing S]
    [Algebra K S] (x : η → WittVector p S) (u : S) (a : CombinatoricsGraphNs4 fun _ : Option η => n) :
    ev K _ (fun o : Option η => o.elim (WittVector.teichmuller p u) x) (monomial a 1) = 0 ∨
      ∃ (m : ℕ) (b : CombinatoricsGraphNs4 fun _ : η => n),
        ev K _ (fun o : Option η => o.elim (WittVector.teichmuller p u) x) (monomial a 1) =
          u ^ m * ev K _ x (monomial b 1) ∧
        deg_ne_lem p 1 a = m * ((p : ℝ) / p ^ n) + deg_ne_lem p 1 b := by
  induction a using Finsupp.induction
  · exact Or.inr ⟨0, 0, by simp, by simp [deg_ne_lem]⟩
  next w e a _ he ih =>
    rw [coeff_eq_of_witt_prime_lem_22, witt_subspace_le_lem_1044, witt_subspace_eq_lem_2918]
    rcases ih with h | ⟨m, b, h, hd⟩
    · exact Or.inl (by rw [h, mul_zero])
    obtain ⟨⟨o, j⟩, hj⟩ := w
    have hj' : j < n := hj
    cases o with
    | none =>
      rcases Nat.eq_zero_or_pos j with rfl | hpos
      · refine Or.inr ⟨e + m, b, ?_, ?_⟩
        · show (WittVector.teichmuller p u).coeff 0 ^ e *
              ev K _ (fun o : Option η => o.elim (WittVector.teichmuller p u) x) (monomial a 1) =
            u ^ (e + m) * ev K _ x (monomial b 1)
          rw [h, WittVector.teichmuller_coeff_zero]
          ring
        · show (e : ℝ) * val_iff_lem_160 (dep := fun _ : Option η => n) p ⟨(none, 0), hj'⟩ + deg_ne_lem p 1 a =
            ((e + m : ℕ) : ℝ) * ((p : ℝ) / p ^ n) + deg_ne_lem p 1 b
          rw [hd]
          simp only [val_iff_lem_160, zero_add, pow_one]
          push_cast
          ring
      · left
        show (WittVector.teichmuller p u).coeff j ^ e *
            ev K _ (fun o : Option η => o.elim (WittVector.teichmuller p u) x) (monomial a 1) = 0
        rw [WittVector.teichmuller_coeff_pos (p := p) u j hpos, zero_pow he, zero_mul]
    | some l =>
      refine Or.inr ⟨m, Finsupp.single (@id (ConvexMeasureNs106 fun _ : η => n) ⟨(l, j), hj'⟩) e + b, ?_, ?_⟩
      · calc _ = (x l).coeff j ^ e * (u ^ m * ev K _ x (monomial b 1)) :=
              congrArg (fun t => (x l).coeff j ^ e * t) h
          _ = u ^ m * ((x l).coeff j ^ e * ev K _ x (monomial b 1)) := by ring
          _ = _ := congrArg (fun t => u ^ m * t) (coeff_eq_of_witt_prime_lem_22 p K x ⟨(l, j), hj'⟩ e b).symm
      · rw [witt_subspace_le_lem_1044, witt_subspace_eq_lem_2918, hd]
        simp only [val_iff_lem_160, id]
        ring

theorem witt_subspace_eq_lem_498 : IsWittTeichmullerPrimeLtPred := by
  intro p _ K _ _ n η S _ _ x v u c k hn hvu core_arithmetic_eq_lem_15176 y hy
  obtain ⟨Q, hQ, rfl⟩ := Submodule.mem_map.1 hy
  obtain ⟨P, hP, h_step_hyp_25710⟩ := Submodule.mem_map.1 (core_arithmetic_eq_lem_15176 0 hn)
  rw [AlgHom.toLinearMap_apply, WittVector.teichmuller_coeff_zero] at h_step_hyp_25710
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have hq : (0 : ℝ) < (p : ℝ) / p ^ n := div_pos hp (pow_pos hp n)
  have h_dvd_hyp_224 : ((k * p ^ (n - 1) : ℕ) : ℝ) * ((p : ℝ) / p ^ n) = k := by
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    rw [Nat.add_sub_cancel]
    push_cast
    rw [pow_succ]
    field_simp
  rw [AlgHom.toLinearMap_apply, ← Q.support_sum_monomial_coeff, map_sum, Finset.mul_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  have IsPolyCoeffNatDegLePred6 : deg_ne_lem p 1 a ≤ k := (supp_iff_lem_50.1 hQ) a ha
  rw [show monomial a (Q.coeff a) = Q.coeff a • monomial a (1 : K) by rw [smul_monomial, smul_eq_mul, mul_one],
    map_smul, mul_smul_comm]
  refine Submodule.smul_mem _ _ ?_
  rcases witt_teichmuller_exists_of_prime_lem p K n x u a with h | ⟨m, b, h, hd⟩
  · rw [h, mul_zero]
    exact Submodule.zero_mem _
  have hb : 0 ≤ deg_ne_lem p 1 b := witt_subspace_le_lem_98 (fun _ => zero_le_one) b
  have matrix_linear_iff_lem_194 : 0 ≤ (m : ℝ) * ((p : ℝ) / p ^ n) := mul_nonneg (Nat.cast_nonneg m) hq.le
  have hm : m ≤ k * p ^ (n - 1) := by
    have : (m : ℝ) * ((p : ℝ) / p ^ n) ≤ ((k * p ^ (n - 1) : ℕ) : ℝ) * ((p : ℝ) / p ^ n) := by
      rw [h_dvd_hyp_224]
      linarith
    exact_mod_cast le_of_mul_le_mul_right this hq
  rw [h, show v ^ (k * p ^ (n - 1)) * (u ^ m * ev K _ x (monomial b 1)) =
      v ^ (k * p ^ (n - 1) - m) * ev K _ x (monomial b 1) by
    conv_lhs => rw [← Nat.sub_add_cancel hm, pow_add]
    rw [mul_assoc, ← mul_assoc (v ^ m), ← mul_pow, hvu, one_pow, one_mul]]
  have h_step_hyp_18768 : monomial b (1 : K) ∈ IsSubmoduleAbsLePred p (fun _ : η => n) K 1 (deg_ne_lem p 1 b) := supp_iff_lem_50.2 fun a' ha' => by
    rw [Finset.mem_singleton.1 (support_monomial_subset ha')]
  refine Submodule.mem_map.2 ⟨P ^ (k * p ^ (n - 1) - m) * monomial b 1, supp_iff_lem_50.2 fun a' ha' => ?_, by
    rw [AlgHom.toLinearMap_apply, map_mul, map_pow, h_step_hyp_25710]⟩
  refine (supp_iff_lem_50.1 (witt_subspace_mem_lem_190 (abs_mem_lem_232 hP (k * p ^ (n - 1) - m)) h_step_hyp_18768) a' ha').trans ?_
  have e1 : (c : ℝ) * (p : ℝ) ^ (0 + 1) / p ^ n = c * ((p : ℝ) / p ^ n) := by
    rw [zero_add, pow_one, mul_div_assoc]
  have e2 : (((k * p ^ (n - 1) : ℕ) : ℝ) - m) * (c * ((p : ℝ) / p ^ n)) =
      c * k - c * (m * ((p : ℝ) / p ^ n)) := by
    rw [← h_dvd_hyp_224]
    ring
  have matrix_linear_eq_lem_9940 : (((c + 1) * k : ℕ) : ℝ) = c * k + k := by
    push_cast
    ring
  rw [e1, Nat.cast_sub hm, e2, matrix_linear_eq_lem_9940]
  nlinarith [mul_nonneg (Nat.cast_nonneg c : (0 : ℝ) ≤ c) matrix_linear_iff_lem_194]

end Arithmetic2.V.CombinatoricsGraphNs30
