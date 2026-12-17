import Proofs.MvPolynomial.MvpolyIdealComplexLe2
import Proofs.Polynomial.PolyLocalRingRingHomNeZero

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.M.AuxNs3119
open Polynomial aux_sym_4729.K AuxNs924
variable {κ : Type} [Fintype κ] {R : ℕ} {g : MvPolynomial (κ ⊕ Unit) ℂ}
theorem mvpoly_complex_lem_22 (κ : Type) [Fintype κ] (R : ℕ) : {P : MvPolynomial κ ℂ | AuxNs30 R P}.Finite := by
  classical
  exact ((Set.Finite.pi' fun _ : aux_sym_5412 κ R => aux_sym_4970.aux_lem_8175 (K := ℂ) R).image aux_sym_9551).subset fun P h => ⟨_, fun _ => h.2 _, coeff_eq_of_mvpoly_lem_9 h.1⟩
def aux_decl_187 (ζ : κ → ℂ) : MvPolynomial (κ ⊕ Unit) ℂ →ₐ[ℂ] ℂ[X] := MvPolynomial.aeval (Sum.elim (fun i => C (ζ i)) fun _ => X)
omit [Fintype κ] in
theorem mvpoly_eval_eq_of_complex_lem_16 (ζ : κ → ℂ) (t : ℂ) (g) : (aux_decl_187 ζ g).eval t = MvPolynomial.eval (Sum.elim ζ fun _ => t) g :=
  (MvPolynomial.comp_aeval_apply _ (aeval t) g).trans (congrArg (MvPolynomial.eval · g) (funext (Sum.rec (by simp) (by simp))))
def aux_sym_6071 (d : ℕ) (g : MvPolynomial (κ ⊕ Unit) ℂ) : Prop := ∀ (s : ℂ) ζ, aux_decl_187 (s • ζ) g = C (s ^ d) * aux_decl_187 ζ g
theorem aux_decl_365 (h : AuxNs30 R g) {h_step_10285} (n : aux_decl_187 h_step_10285 g ≠ 0) : ∃ d ≤ R, ∃ g', AuxNs30 R g' ∧ aux_decl_187 h_step_10285 g' ≠ 0 ∧ aux_sym_6071 d g' ∧
    ∀ ζ t, (∀ s : ℂ, s ≠ 0 → (aux_decl_187 (s • ζ) g).eval t = 0) → (aux_decl_187 ζ g').eval t = 0 := by
  classical
  let w : κ ⊕ Unit → ℕ := Sum.elim 1 0
  let c := fun d => MvPolynomial.weightedHomogeneousComponent w d g
  have co := fun d => MvPolynomial.coeff_weightedHomogeneousComponent (w := w) d g
  have e : g = ∑ d ∈ Finset.range (R + 1), c d := MvPolynomial.ext _ _ fun μ => by
    simp only [MvPolynomial.coeff_sum, c, co, Finset.sum_ite_eq, Finset.mem_range]
    refine (ite_eq_left_iff.2 fun z => by_contra fun q => z (Nat.lt_succ_of_le (le_trans ?_
      ((MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.2 (Ne.symm q))).trans h.1)))).symm
    exact Finset.sum_le_sum fun i _ => by cases i <;> simp [w]
  have hg : ∀ d, aux_sym_6071 d (c d) := fun d s ζ => by
    rw [(c d).as_sum, map_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ m => ?_
    rw [← MvPolynomial.weightedHomogeneousComponent_isWeightedHomogeneous d g (MvPolynomial.mem_support_iff.1 m)]
    simp [aux_decl_187, MvPolynomial.aeval_monomial, Finsupp.weight_apply, Finsupp.sum_fintype, w, mul_pow, Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum, mul_left_comm, mul_assoc]
  obtain ⟨d, m, n⟩ := Finset.exists_ne_zero_of_sum_ne_zero ((map_sum (aux_decl_187 h_step_10285) c _).symm.trans_ne (e ▸ n))
  refine ⟨d, Nat.le_of_lt_succ (Finset.mem_range.1 m), c d, ⟨(MvPolynomial.totalDegree_le_of_support_subset fun μ => ?_).trans h.1, fun μ => ?_⟩,
    n, hg d, fun ζ t z => ?_⟩
  · simp +contextual [c, co]
  · rw [co]; split_ifs; exacts [h.2 μ, aux_sym_738 (aux_lem_863 (h.2 μ))]
  have := congrArg (coeff · d) (eq_zero_of_infinite_isRoot (∑ k ∈ Finset.range (R + 1), monomial k ((aux_decl_187 ζ (c k)).eval t))
    ((Set.finite_singleton 0).infinite_compl.mono fun s q => Eq.trans (by
      conv_rhs => rw [e]
      simp [eval_finset_sum, hg _ s ζ, mul_comm]) (z s q)))
  simpa [coeff_monomial, Finset.mem_range.1 m] using this
theorem aux_lem_19969 {σ : Type} [Fintype σ] {P : MvPolynomial σ ℂ} (n : Fintype.card σ ≤ R) (h : AuxNs30 R P) {e : ℕ} (l : e ≤ R) : AuxNs30 (aux_sym_9569^[8] R) (P ^ e) := by
  simpa using prod_mem_lem_28 n (s := Finset.range e) (by simpa) fun _ _ => h
def auxDef_241 (R : ℕ) (u : (κ → ℂ) × ℂ) : Prop := ∃ (g : {g : MvPolynomial (κ ⊕ Unit) ℂ // AuxNs30 R g}) (i j : Fin (R + 1)) (p h : Fin (R + 1) → ℂ),
  (∀ t, (∑ k, p k * t ^ k.1) * ∑ k, h k * t ^ k.1 = MvPolynomial.eval (Sum.elim u.1 fun _ => t) g.1) ∧ u.2 = p i * h j
theorem of_complex_lem_784 (ζ : κ → ℂ) : {c | auxDef_241 R (ζ, c)}.Finite := by
  haveI := (mvpoly_complex_lem_22 (κ ⊕ Unit) R).to_subtype
  refine (Set.finite_iUnion fun v : {g : MvPolynomial (κ ⊕ Unit) ℂ | AuxNs30 R g} × Fin (R + 1) × Fin (R + 1) => coeff_eq_of_poly_complex_lem_3 (aux_decl_187 ζ v.1) v.2.1 v.2.2).subset
    fun c ⟨g, i, j, p, h, e, q⟩ => Set.mem_iUnion_of_mem (g, i, j) ⟨∑ k, monomial k.1 (p k), ∑ k, monomial k.1 (h k), Polynomial.funext fun t => ?_, ?_⟩
  · simpa [eval_finset_sum, mvpoly_eval_eq_of_complex_lem_16] using e t
  · simpa [coeff_monomial, Fin.val_inj] using q
omit [Fintype κ] in
theorem coeff_lem_62 (k : AuxNs30 R g) {ζ p h} (n : aux_decl_187 ζ g ≠ 0) (e : p * h = aux_decl_187 ζ g) {i j} (l : i ≤ R) (l' : h.coeff j ≠ 0) : auxDef_241 R (ζ, p.coeff i * h.coeff j) := by
  have d : (aux_decl_187 ζ g).natDegree ≤ R := (MvPolynomial.aeval_natDegree_le (n := 1) _ k.1 _ (Sum.rec (by simp) (by simp))).trans_eq (mul_one R)
  have d1 := Nat.lt_succ_of_le ((natDegree_le_of_dvd ⟨_, e.symm⟩ n).trans d)
  have d2 := Nat.lt_succ_of_le ((natDegree_le_of_dvd (Dvd.intro_left _ e) n).trans d)
  exact ⟨⟨g, k⟩, ⟨i, Nat.lt_succ_of_le l⟩, ⟨j, (le_natDegree_of_ne_zero l').trans_lt d2⟩, fun k => p.coeff k, fun k => h.coeff k, fun t => by
    rw [← mvpoly_eval_eq_of_complex_lem_16, ← e, eval_mul, eval_eq_sum_range' d1, eval_eq_sum_range' d2, Finset.sum_range, Finset.sum_range], rfl⟩
set_option synthInstance.maxSize 9999 in
set_option synthInstance.maxHeartbeats 400000 in
theorem of_card_lem_52 (B : aux_sym_6058 R) (n : Fintype.card κ ≤ R) : aux_sym_7604 (A 1 R) (auxDef_241 (κ := κ) R) := by
  classical
  rintro w a w' a' e ⟨g, i, j, k⟩
  refine ⟨g, i, j, (?_ : aux_sym_7604 (A 1 R) fun u : (κ → ℂ) × ℂ => ∃ p h : Fin (R + 1) → ℂ, (∀ t, (∑ k, p k * t ^ k.1) * ∑ k, h k * t ^ k.1 =
    MvPolynomial.eval (Sum.elim u.1 fun _ => t) g.1) ∧ u.2 = p i * h j) w a w' a' e k⟩
  have : aux_sym_2733 (aux_sym_4813 B) (Fintype.card κ) 0 := ⟨n⟩
  have := aux_sym_360.aux_sym_1783 (s := aux_sym_4813 B) g.2
  exact aux_lem_3209 B
end aux_sym_4729.M.AuxNs3119
