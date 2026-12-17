import Proofs.MvPolynomial.MvpolyPolyMatrix68
import Proofs.Derivation.DerivationMvpolyMatrix43
import Proofs.MvPolynomial.MvpolySubmoduleIdeal3
import Proofs.MvPolynomial.MvpolyPolySubmoduleEqZero3
import Proofs.Measure.MeasureIntegralFinrank2

namespace AuxNs4304.AuxNs98.AuxNs6780

open MvPolynomial AuxNs2092.K

variable {g : ℕ} {β : Type}

theorem eval_eq_zero_of_mvpoly_complex_lem_17 {σ : Type} {v : σ → ℂ} {Q : MvPolynomial σ ℂ}
    (h : ∀ c : ℂ, eval (c • v) Q = 0) (n : ℕ) : eval v (homogeneousComponent n Q) = 0 := by
  have key : (∑ d ∈ Finset.range (Q.totalDegree + 1),
      Polynomial.monomial d (eval v (homogeneousComponent d Q))) = 0 := Polynomial.funext fun c => by
    rw [Polynomial.eval_finsetSum, Polynomial.eval_zero, ← h c]
    conv_rhs => rw [← sum_homogeneousComponent Q, map_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Polynomial.eval_monomial, AuxNs4304.eval_eq_lem_43 (homogeneousComponent_isHomogeneous d Q),
      mul_comm]
  by_cases hn : n ≤ Q.totalDegree
  · simpa [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Nat.lt_succ_iff.2 hn] using
      congrArg (·.coeff n) key
  · rw [homogeneousComponent_eq_zero _ _ (not_le.1 hn), map_zero]

theorem eval_of_mvpoly_lem_11 {σ : Type} {v : σ → ℂ} {Q : MvPolynomial σ ℂ}
    (h : ∀ n, eval v (homogeneousComponent n Q) = 0) (c : ℂ) : eval (c • v) Q = 0 := by
  rw [← sum_homogeneousComponent Q, map_sum]
  exact Finset.sum_eq_zero fun n _ => by
    rw [AuxNs4304.eval_eq_lem_43 (homogeneousComponent_isHomogeneous n Q), h, mul_zero]

theorem aux_lem_4896 [Fintype β] {x : (Fin g → ℂ) → Option β → ℂ}
    (aux_sym_5420 : ∀ i, AnalyticOnNhd ℂ (fun u => x u i) Set.univ)
    {S : Finset (MvPolynomial (Σ _ : Unit, Option β) ℂ)}
    (hS : ∀ P : Unit → Option β → ℂ, (∀ j, P j ≠ 0) →
      (aux_sym_7044 (RingHom.id ℂ) S P ↔ ∃ u ∈ Set.univ, ∀ j, ∃ c : ℂ, P j = c • x u))
    (nz : ∀ u, ∃ μ, x u (some μ) ≠ 0) :
    ∃ (d : ℕ) (Q : ℕ → MvPolynomial β ℂ), ∀ u (c : ℂ), (c * x u none) ^ d +
      ∑ k ∈ Finset.range d, eval (c • fun μ => x u (some μ)) (Q k) * (c * x u none) ^ k = 0 := by
  classical
  let p : (Fin g → ℂ) × ℂ → Option β → ℂ := fun v => v.2 • x v.1
  have h_step_21417 (i : Option β) : AnalyticOnNhd ℂ (fun v => p v i) Set.univ := fun v _ =>
    analyticAt_snd.mul ((aux_sym_5420 i v.1 trivial).comp analyticAt_fst)
  have h_step_1134 (R : MvPolynomial (Option β) ℂ) : AnalyticOnNhd ℂ (fun v => eval (p v) R) Set.univ :=
    complex_eval_of_mvpoly_lem_5 (RingHom.id ℂ) h_step_21417 R
  have prime : ∀ Q Q' : MvPolynomial (Option β) ℂ, (∀ v, eval (p v) (Q * Q') = 0) →
      (∀ v, eval (p v) Q = 0) ∨ ∀ v, eval (p v) Q' = 0 := fun Q Q' h => by
    by_contra! H
    obtain ⟨⟨v, aux_sym_6589⟩, v', hv'⟩ := H
    exact hv' (aux_sym_1701.eq_zero_of_complex_lem_126 isOpen_univ isPreconnected_univ (h_step_1134 Q) (h_step_1134 Q') (Set.mem_univ v) aux_sym_6589
      (fun w _ hw => (mul_eq_zero.1 ((eval_mul ..).symm.trans (h w))).resolve_left hw) v' trivial)
  obtain ⟨R, _, _, _, y, ε, -, hy, ext⟩ := alg_hom_complex_eq_zero_of_mvpoly_lem_2 ((0 : Fin g → ℂ), (1 : ℂ)) prime
  have value {κ : Type} (w : κ → R) (Q : MvPolynomial κ ℂ) (v) :
      ε v (aeval w Q) = eval (fun k => ε v (w k)) Q := AlgHom.congr_fun (comp_aeval w (ε v)) Q
  have aux_sym_1016 (w) : x w ≠ 0 := fun h0 => (nz w).elim fun μ hμ => hμ (congrFun h0 _)
  have aux_sym_7026 (m) (hm : m ∈ S) (c : ℂ) (z : Option β → ℂ) :
      eval (c • z) (rename Sigma.snd m) = eval₂ (RingHom.id ℂ) (fun i => c * z i.2) m := by
    rw [eval_rename]
    rfl
  have cone (m) (hm : m ∈ S) (n : ℕ) : aeval y (homogeneousComponent n (rename Sigma.snd m)) = 0 := by
    refine ext _ fun v => ?_
    rw [value]
    simp only [hy]
    show eval (v.2 • x v.1) _ = 0
    rw [AuxNs4304.eval_eq_lem_43 (homogeneousComponent_isHomogeneous _ _)]
    refine mul_eq_zero_of_right _ (eval_eq_zero_of_mvpoly_complex_lem_17 (fun c => ?_) n)
    rw [aux_sym_7026 m hm]
    exact (hS (fun _ => x v.1) fun _ => aux_sym_1016 v.1).2 ⟨v.1, trivial, fun _ => ⟨1, (one_smul _ _).symm⟩⟩
      (fun _ => c) m hm
  have hl : ∀ z : Option β → ℂ, (∀ (Q : MvPolynomial (Option β) ℂ) d, Q.IsHomogeneous d → aeval y Q = 0 →
      eval z Q = 0) → (∀ μ, (Pi.single (some μ) (1 : ℂ) : Option β → ℂ) ⬝ᵥ z = 0) → z = 0 := fun z hz hl => by
    by_contra z₀
    have aux_sym_7331 : aux_sym_7044 (RingHom.id ℂ) S (fun _ => z) := fun c m hm => by
      change eval₂ (RingHom.id ℂ) (fun i => c () * z i.2) m = 0
      rw [← aux_sym_7026 m hm]
      exact eval_of_mvpoly_lem_11 (fun n => hz _ n (homogeneousComponent_isHomogeneous n _) (cone m hm n)) (c ())
    obtain ⟨w, -, hw⟩ := (hS _ fun _ => z₀).1 aux_sym_7331
    obtain ⟨c₀, hc⟩ := hw ()
    obtain ⟨μ, hμ⟩ := nz w
    have h1 : z (some μ) = 0 := by simpa [dotProduct, Pi.single_apply] using hl μ
    have h_step_29083 : c₀ ≠ 0 := fun h => z₀ (by rw [hc, h, zero_smul])
    rw [hc, Pi.smul_apply, smul_eq_mul] at h1
    exact hμ ((mul_eq_zero.1 h1).resolve_left h_step_29083)
  have int := aux_sym_10868 y (fun μ : β => (Pi.single (some μ) (1 : ℂ) : Option β → ℂ)) hl none
  have single (μ : β) : (∑ i, (Pi.single (some μ) (1 : ℂ) : Option β → ℂ) i • y i) = y (some μ) := by
    simp [Pi.single_apply]
  rw [show (fun μ : β => ∑ i, (Pi.single (some μ) (1 : ℂ) : Option β → ℂ) i • y i) = fun μ => y (some μ) from
    funext single] at int
  obtain ⟨P, monic, root⟩ := int
  have mem (b : Algebra.adjoin ℂ (Set.range fun μ => y (some μ))) :
      ∃ Q : MvPolynomial β ℂ, (b : R) = aeval (fun μ => y (some μ)) Q := by
    obtain ⟨Q, hQ⟩ := (Algebra.adjoin_range_eq_range_aeval ℂ fun μ => y (some μ)).le b.2
    exact ⟨Q, hQ.symm⟩
  choose Q hQ using fun k => mem (P.coeff k)
  refine ⟨P.natDegree, Q, fun u c => ?_⟩
  have hy0 : ε (u, c) (y none) = c * x u none := (hy _ _).trans (by simp [p])
  have h_step_36023 (k) : ε (u, c) (algebraMap _ R (P.coeff k)) = eval (c • fun μ => x u (some μ)) (Q k) := by
    rw [show algebraMap _ R (P.coeff k) = (P.coeff k : R) from rfl, hQ, value]
    refine congrArg (fun f => eval f (Q k)) (funext fun μ => ?_)
    rw [hy]
    simp [p]
  have e1 := congrArg (ε (u, c)) root
  rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, monic.coeff_natDegree, map_one, one_mul, map_add,
    map_sum, map_zero] at e1
  simp only [map_mul, map_pow, h_step_36023, hy0] at e1
  rw [add_comm]
  exact e1

theorem eq_zero_of_mvpoly_complex_lem_5 [Fintype β] {F : (Fin g → ℂ) → ℂ} {M : (Fin g → ℂ) → β → ℂ}
    (hF : Differentiable ℂ F) (hM : Differentiable ℂ M)
    (transfer : ∀ (Q : MvPolynomial β ℂ) d, Q.IsHomogeneous d → (∀ u, F u = 0 → eval (M u) Q = 0) →
      ∀ u, eval (M u) Q = 0)
    {d : ℕ} {Q : ℕ → MvPolynomial β ℂ}
    (rel : ∀ u (c : ℂ), (c * F u) ^ d + ∑ k ∈ Finset.range d, eval (c • M u) (Q k) * (c * F u) ^ k = 0) :
    F = 0 := by
  by_contra F₀
  obtain ⟨u₀, h_step_22970⟩ := Function.ne_iff.1 F₀
  have h_step_30026 (i) : AnalyticOnNhd ℂ (fun v : (Fin g → ℂ) × ℂ => v.2 * M v.1 i) Set.univ :=
    complex_of_deriv_lem_4 isOpen_univ
      (differentiable_snd.mul ((differentiable_pi.1 hM i).comp differentiable_fst)).differentiableOn
  have h_step_32884 (R : MvPolynomial β ℂ) : AnalyticOnNhd ℂ (fun v : (Fin g → ℂ) × ℂ => eval (v.2 • M v.1) R) Set.univ :=
    complex_eval_of_mvpoly_lem_5 (RingHom.id ℂ) h_step_30026 R
  have h_step_48696 : AnalyticOnNhd ℂ (fun v : (Fin g → ℂ) × ℂ => v.2 * F v.1) Set.univ :=
    complex_of_deriv_lem_4 isOpen_univ (differentiable_snd.mul (hF.comp differentiable_fst)).differentiableOn
  induction d generalizing Q with
  | zero => simpa using rel u₀ 1
  | succ d ih =>
    have zero (n) (u) : eval (M u) (homogeneousComponent n (Q 0)) = 0 := by
      refine transfer _ n (homogeneousComponent_isHomogeneous n _)
        (fun w hw => eval_eq_zero_of_mvpoly_complex_lem_17 (fun c => ?_) n) u
      simpa [hw, Finset.sum_range_succ'] using rel w c
    have h0 (u) (c : ℂ) : eval (c • M u) (Q 0) = 0 := eval_of_mvpoly_lem_11 (fun n => zero n u) c
    have split (v : (Fin g → ℂ) × ℂ) : v.2 * F v.1 * ((v.2 * F v.1) ^ d +
        ∑ k ∈ Finset.range d, eval (v.2 • M v.1) (Q (k + 1)) * (v.2 * F v.1) ^ k) = 0 := by
      have := rel v.1 v.2
      rw [Finset.sum_range_succ', pow_zero, mul_one, h0, add_zero] at this
      rw [← this, mul_add, Finset.mul_sum, pow_succ]
      congr 1
      · ring
      · exact Finset.sum_congr rfl fun k _ => by ring
    refine ih (Q := fun k => Q (k + 1)) fun u c => ?_
    have h_step_55816 : AnalyticOnNhd ℂ (fun v : (Fin g → ℂ) × ℂ => (v.2 * F v.1) ^ d +
        ∑ k ∈ Finset.range d, eval (v.2 • M v.1) (Q (k + 1)) * (v.2 * F v.1) ^ k) Set.univ := fun v aux_sym_6589 => by
      have := ((h_step_48696 v aux_sym_6589).pow d).add (Finset.analyticAt_sum (Finset.range d) fun k _ =>
        (h_step_32884 (Q (k + 1)) v aux_sym_6589).mul ((h_step_48696 v aux_sym_6589).pow k))
      convert this using 1
      funext w
      simp [Finset.sum_apply]
    exact aux_sym_1701.eq_zero_of_complex_lem_126 isOpen_univ isPreconnected_univ h_step_48696 h_step_55816
      (v := (u₀, 1)) trivial (by simpa using h_step_22970) (fun v _ aux_sym_6589 => (mul_eq_zero.1 (split v)).resolve_left aux_sym_6589)
      (u, c) trivial

end AuxNs4304.AuxNs98.AuxNs6780
