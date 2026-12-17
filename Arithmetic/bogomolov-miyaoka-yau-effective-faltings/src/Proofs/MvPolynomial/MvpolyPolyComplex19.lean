import Proofs.Measure.MeasureMvpolyLinIndep

noncomputable section

open Filter Topology

namespace aux_sym_5167.aux_sym_7962.aux_sym_116.MvpolyPolyNs35
open AuxNs5459 (AuxStruct22)

def finsetDef_396 (d N : ℕ) : Finset (Fin d →₀ ℕ) :=
  (Finset.range N).biUnion fun t => Finset.univ.finsuppAntidiag t

theorem sum_iff_lem_11 {d N : ℕ} (α : Fin d →₀ ℕ) : α ∈ finsetDef_396 d N ↔ ∑ i, α i < N := by
  simp [finsetDef_396, Finset.mem_finsuppAntidiag]

theorem card_lem_171 (d N : ℕ) :
    (finsetDef_396 d N).card = ∑ t ∈ Finset.range N, d.multichoose t := by
  unfold finsetDef_396
  rw [Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.card_finsuppAntidiag_nat_eq_multichoose, Finset.card_univ, Fintype.card_fin]
  · intro t _ t' _ htt'
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro α h h'
    rw [Finset.mem_finsuppAntidiag] at h h'
    exact htt' (h.1.symm.trans h'.1)

theorem card_le_lem_275 (d N : ℕ) (hd : 0 < d) :
    N ^ d ≤ d.factorial * (finsetDef_396 d N).card := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
  rcases N with _ | M
  · simp
  rw [card_lem_171]
  have hsum : ∑ t ∈ Finset.range (M + 1), (k + 1).multichoose t = (M + k + 1).choose (k + 1) := by
    rw [← Nat.sum_range_add_choose]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Nat.multichoose_eq, show k + 1 + t - 1 = t + k by omega, Nat.choose_symm_add]
  rw [hsum, show M + k + 1 = M + (k + 1) by omega, ← Nat.ascFactorial_eq_factorial_mul_choose]
  exact Nat.pow_succ_le_ascFactorial (M + 1) (k + 1)

def auxDef_2078 {d : ℕ} (α : Fin d →₀ ℕ) (z : AuxStruct22 d) : ℂ := ∏ i, z i ^ α i

theorem sum_eq_of_complex_lem_90 {d : ℕ} (α : Fin d →₀ ℕ) (t : ℂ) (v : AuxStruct22 d) :
    auxDef_2078 α (t • v) = t ^ (∑ i, α i) * auxDef_2078 α v := by
  simp only [auxDef_2078, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]

theorem eq_zero_of_complex_sum_lem_8 {d N : ℕ} (c : (Fin d →₀ ℕ) → ℂ)
    (hc : ∀ z : AuxStruct22 d, ∑ α ∈ finsetDef_396 d N, c α * auxDef_2078 α z = 0) :
    ∀ α ∈ finsetDef_396 d N, c α = 0 := by
  classical
  set P : MvPolynomial (Fin d) ℂ := ∑ α ∈ finsetDef_396 d N, MvPolynomial.monomial α (c α) with hP
  have aux_sym_398 : ∀ z : AuxStruct22 d, MvPolynomial.eval z P = ∑ α ∈ finsetDef_396 d N, c α * auxDef_2078 α z := by
    intro z
    rw [hP, map_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
    rfl
  have hP0 : P = 0 := MvPolynomial.funext fun z => by rw [aux_sym_398, hc, map_zero]
  intro α hα
  have h1 : P.coeff α = c α := by
    rw [hP, MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_monomial]
    rw [Finset.sum_ite_eq']
    simp [hα]
  rw [← h1, hP0]
  simp

theorem eq_zero_of_poly_complex_lem_5 {ι : Type} [Fintype ι] [DecidableEq ι] (N : ℕ) (q : ι → Polynomial ℂ)
    (hq : ∀ a d, N ≤ d → (q a).coeff d = 0) (h : ι → ℂ → ℂ) (E : ι → ι → ℂ → ℂ)
    (hh : ∀ b, ContinuousAt (h b) 0) (aux_sym_8602 : ∀ b, h b 0 ≠ 0) (hE : ∀ a b, ContinuousAt (E a b) 0)
    (h_step_4308 : ∀ a b, E a b 0 = if a = b then 1 else 0)
    (hb : ∀ b, ∃ C : ℝ, ∀ᶠ t in 𝓝 (0 : ℂ), ‖h b t * ∑ a, E a b t * (q a).eval t‖ ≤ C * ‖t‖ ^ N) :
    ∀ a, q a = 0 := by
  have key : ∀ d, ∀ a, (q a).coeff d = 0 := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
    by_cases h_step_27621 : N ≤ d
    · exact fun a => hq a d h_step_27621
    push Not at h_step_27621
    have hdvd : ∀ a, Polynomial.X ^ d ∣ q a := fun a =>
      Polynomial.X_pow_dvd_iff.mpr fun d' hd' => ih d' hd' a
    choose r hr using hdvd
    have hcoeff : ∀ a, (q a).coeff d = (r a).eval 0 := by
      intro a
      rw [hr a, Polynomial.coeff_X_pow_mul']
      simp [Polynomial.coeff_zero_eq_eval_zero]
    intro b
    rw [hcoeff b]
    obtain ⟨C, hC⟩ := hb b
    set S : ℂ → ℂ := fun t => ∑ a, E a b t * (r a).eval t with hS
    have h_step_55836 : Tendsto S (𝓝 0) (𝓝 (S 0)) :=
      tendsto_finsetSum _ fun a _ => (hE a b).tendsto.mul ((r a).continuous.tendsto 0)
    have hS0 : S 0 = (r b).eval 0 := by
      simp only [hS, h_step_4308]
      simp
    have h_step_17064 : Tendsto (fun t => h b t * S t) (𝓝[≠] (0 : ℂ)) (𝓝 (h b 0 * S 0)) :=
      ((hh b).tendsto.mul h_step_55836).mono_left nhdsWithin_le_nhds
    have hpos : 0 < N - d := Nat.sub_pos_of_lt h_step_27621
    have h_step_12333 : Tendsto (fun t => h b t * S t) (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun t : ℂ => C * ‖t‖ ^ (N - d)) ?_ ?_
      · filter_upwards [nhdsWithin_le_nhds hC, self_mem_nhdsWithin] with t ht aux_sym_9449
        have h_step_47576 : (t : ℂ) ≠ 0 := aux_sym_9449
        have hnt : 0 < ‖t‖ ^ d := pow_pos (norm_pos_iff.mpr h_step_47576) d
        have heq : h b t * ∑ a, E a b t * (q a).eval t = (h b t * S t) * t ^ d := by
          simp only [hS, hr, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
          rw [mul_assoc, Finset.sum_mul]
          congr 1
          refine Finset.sum_congr rfl fun a _ => ?_
          ring
        rw [heq, norm_mul, norm_pow] at ht
        have hsplit : C * ‖t‖ ^ N = (C * ‖t‖ ^ (N - d)) * ‖t‖ ^ d := by
          rw [mul_assoc, ← pow_add, Nat.sub_add_cancel h_step_27621.le]
        rw [hsplit] at ht
        exact le_of_mul_le_mul_right ht hnt
      · have : Tendsto (fun t : ℂ => C * ‖t‖ ^ (N - d)) (𝓝 0) (𝓝 (C * ‖(0 : ℂ)‖ ^ (N - d))) :=
          ((continuous_norm.pow _).const_mul C).tendsto 0 |>.mono_right le_rfl
        rw [norm_zero, zero_pow hpos.ne', mul_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
    have huniq := tendsto_nhds_unique h_step_17064 h_step_12333
    rw [← hS0]
    exact (mul_eq_zero.mp huniq).resolve_left (aux_sym_8602 b)
  intro a
  ext d
  rw [key d a, Polynomial.coeff_zero]

end aux_sym_5167.aux_sym_7962.aux_sym_116.MvpolyPolyNs35
