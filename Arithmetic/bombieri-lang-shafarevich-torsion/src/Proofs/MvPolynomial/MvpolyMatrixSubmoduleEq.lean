module
public import Proofs.MvPolynomial.MvpolyMatrixDet93
public import Proofs.MvPolynomial.MvpolyMatrixFinrank2

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open MvPolynomial Module

section h_step_23099

variable {κ S : Type}

private lemma aeval_eval_eq_of_mvpoly_lem_43 (w : κ → S → ℂ) (G : MvPolynomial κ ℂ) (z : S) :
    aeval w G z = eval (fun c => w c z) G := by
  induction G using MvPolynomial.induction_on with
  | C a => simp [Pi.algebraMap_apply]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

private lemma eval_eq_of_mvpoly_complex_lem_29 {G : MvPolynomial κ ℂ} {n : ℕ} (hG : G.IsHomogeneous n)
    (r : ℂ) (x : κ → ℂ) : eval (r • x) G = r ^ n * eval x G := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have aux_sym_8921 : ∑ i ∈ d.support, d i = n := by
    have := hG (mem_support_iff.1 hd)
    simpa only [Finsupp.weight_apply, Finsupp.sum, Pi.one_apply, smul_eq_mul, mul_one] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, aux_sym_8921]
  ring

private def mvpolySumDef_27 (b : κ) (e : ℕ) (P : MvPolynomial κ ℂ) : MvPolynomial κ ℂ :=
  ∑ j ∈ Finset.range (e + 1), homogeneousComponent j P * X b ^ (e - j)

private lemma of_mvpoly_lem_171 (b : κ) (e : ℕ) (P : MvPolynomial κ ℂ) :
    (mvpolySumDef_27 b e P).IsHomogeneous e := by
  refine IsHomogeneous.sum _ _ _ fun j hj => ?_
  have hj' : j ≤ e := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have h := (homogeneousComponent_isHomogeneous j P).mul (isHomogeneous_X_pow b (e - j))
  rwa [Nat.add_sub_cancel' hj'] at h

private lemma finset_sum_eq_of_mvpoly_lem_2 (P : MvPolynomial κ ℂ) {e : ℕ}
    (hP : P.totalDegree ≤ e) :
    ∑ j ∈ Finset.range (e + 1), homogeneousComponent j P = P := by
  conv_rhs => rw [← sum_homogeneousComponent P]
  symm
  apply Finset.sum_subset
  · intro d hd
    exact Finset.mem_range.mpr
      (lt_of_lt_of_le (Finset.mem_range.mp hd) (Nat.succ_le_succ hP))
  · intro d _ hnd
    simp only [Finset.mem_range, not_lt] at hnd
    exact homogeneousComponent_eq_zero _ _ (by omega)

private lemma eval_eq_of_mvpoly_complex_lem_23 (b : κ) {e : ℕ} (P : MvPolynomial κ ℂ) (hP : P.totalDegree ≤ e)
    (x : κ → ℂ) (hx : x b ≠ 0) :
    eval x (mvpolySumDef_27 b e P) = x b ^ e * eval (fun c => x c / x b) P := by
  have hxy : x = x b • fun c => x c / x b := by
    funext c
    simp [mul_div_cancel₀ _ hx]
  conv_rhs => rw [← finset_sum_eq_of_mvpoly_lem_2 P hP]
  rw [mvpolySumDef_27, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j ≤ e := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have h1 : eval x (homogeneousComponent j P) =
      x b ^ j * eval (fun c => x c / x b) (homogeneousComponent j P) := by
    rw [← eval_eq_of_mvpoly_complex_lem_29 (homogeneousComponent_isHomogeneous j P), ← hxy]
  rw [eval_mul, eval_pow, eval_X, h1, ← pow_mul_pow_sub (x b) hj']
  ring

private lemma complex_lem_321 [Finite κ] (d : ℕ) :
    FiniteDimensional ℂ (homogeneousSubmodule κ ℂ d) :=
  have := Fintype.ofFinite κ
  Submodule.finiteDimensional_of_le (S₂ := restrictTotalDegree κ ℂ d) fun _ hp =>
    (mem_restrictTotalDegree _ _ _).mpr ((mem_homogeneousSubmodule _ _).mp hp).totalDegree_le

private lemma mvpoly_lin_indep_lem_2 (n m : ℕ) :
    LinearIndependent ℂ (fun α : Fin n → Fin (m + 1) =>
      (monomial (Finsupp.equivFunOnFinite.symm fun i => (α i : ℕ)) 1 :
        MvPolynomial (Fin n) ℂ)) := by
  refine (basisMonomials (Fin n) ℂ).linearIndependent.comp _ ?_
  intro α β h
  funext i
  exact Fin.ext (congrFun (Finsupp.equivFunOnFinite.symm.injective h) i)

end h_step_23099

private lemma aux_lem_18583 (n e N : ℕ) :
    ((n + 1) * e * ((n + 1) * e * N ^ 2) ^ n * N ^ 2) ^ n <
      (((n + 1) * e * N ^ 2) ^ n + 1) ^ (n + 1) := by
  have h : (n + 1) * e * ((n + 1) * e * N ^ 2) ^ n * N ^ 2 =
      ((n + 1) * e * N ^ 2) * ((n + 1) * e * N ^ 2) ^ n := by ring
  rw [h, mul_pow, ← pow_succ']
  exact Nat.pow_lt_pow_left (Nat.lt_succ_self _) (Nat.succ_ne_zero n)

variable {g M : ℕ}

private lemma aeval_lem_21 (τ : Matrix (Fin g) (Fin g) ℂ) (b : aux_sym_10374 g M)
    (a : matrixSubalgebraComplexDef M τ b) :
    ∃ P : MvPolynomial (aux_sym_10374 g M) ℂ,
      aeval (matrixComplexDef_53 M τ b) P = (a : auxDef_10777 M τ b → ℂ) := by
  have ha : (a : auxDef_10777 M τ b → ℂ) ∈
      Algebra.adjoin ℂ (Set.range (matrixComplexDef_53 M τ b)) := a.2
  rw [Algebra.adjoin_range_eq_range_aeval] at ha
  exact (AlgHom.mem_range _).mp ha

private lemma complex_of_matrix_lem_47 (hM : 0 < M) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : AuxNs1421 τ) (b : aux_sym_10374 g M) (v : Fin (g + 1) → matrixSubalgebraComplexDef M τ b) :
    ¬ AlgebraicIndependent ℂ v := by
  classical
  choose P hP using fun i => aeval_lem_21 τ b (v i)
  set e := Finset.univ.sup (fun i => (P i).totalDegree) + 1 with he
  have hPe : ∀ i, (P i).totalDegree ≤ e := fun i =>
    (Finset.le_sup (f := fun i => (P i).totalDegree) (Finset.mem_univ i)).trans (Nat.le_succ _)
  set m := ((g + 1) * e * M ^ 2) ^ g with hm
  set k := (g + 1) * e * m with hk
  have he1 : 0 < e := by omega
  have hm1 : 0 < m := pow_pos (Nat.mul_pos (Nat.mul_pos (Nat.succ_pos g) he1) (pow_pos hM 2)) g
  have aux_sym_6640 : 0 < k := Nat.mul_pos (Nat.mul_pos (Nat.succ_pos g) he1) hm1
  let H : Fin (g + 1) → MvPolynomial (aux_sym_10374 g M) ℂ := fun i => mvpolySumDef_27 b e (P i)
  let G : (Fin (g + 1) → Fin (m + 1)) → MvPolynomial (aux_sym_10374 g M) ℂ := fun α =>
    ∏ i, H i ^ (α i : ℕ) * X b ^ (e * (m - α i))
  have hG : ∀ α, (G α).IsHomogeneous k := by
    intro α
    have h := IsHomogeneous.prod Finset.univ (fun i => H i ^ (α i : ℕ) * X b ^ (e * (m - α i)))
      (fun _ => e * m) fun i _ => by
        have hα : (α i : ℕ) ≤ m := Nat.lt_succ_iff.mp (α i).isLt
        have h := ((of_mvpoly_lem_171 b e (P i)).pow (α i : ℕ)).mul
          (isHomogeneous_X_pow b (e * (m - α i)))
        rwa [← Nat.mul_add, Nat.add_sub_cancel' hα] at h
    simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, hk, mul_assoc] using h
  have h_step_7652 : ∀ α, ∀ z : auxDef_10777 M τ b,
      eval (matrixComplexDef_77 M τ z) (G α) =
        aux_sym_3667 M τ z b ^ k * ∏ i, ((v i : matrixSubalgebraComplexDef M τ b) :
          auxDef_10777 M τ b → ℂ) z ^ (α i : ℕ) := by
    intro α z
    have h_step_21811 : ∀ i, eval (matrixComplexDef_77 M τ z) (H i) =
        aux_sym_3667 M τ z b ^ e * ((v i : matrixSubalgebraComplexDef M τ b) : auxDef_10777 M τ b → ℂ) z := by
      intro i
      change eval _ (mvpolySumDef_27 b e (P i)) = _
      rw [eval_eq_of_mvpoly_complex_lem_23 b (P i) (hPe i) (matrixComplexDef_77 M τ z) z.2, ← hP i,
        aeval_eval_eq_of_mvpoly_lem_43]
      rfl
    have hfac : ∀ i, (aux_sym_3667 M τ z b ^ e *
        ((v i : matrixSubalgebraComplexDef M τ b) : auxDef_10777 M τ b → ℂ) z) ^ (α i : ℕ) *
          matrixComplexDef_77 M τ z b ^ (e * (m - α i)) = aux_sym_3667 M τ z b ^ (e * m) *
            ((v i : matrixSubalgebraComplexDef M τ b) : auxDef_10777 M τ b → ℂ) z ^ (α i : ℕ) := by
      intro i
      have hα : (α i : ℕ) ≤ m := Nat.lt_succ_iff.mp (α i).isLt
      unfold matrixComplexDef_77
      rw [mul_pow, ← pow_mul, mul_right_comm, ← pow_add, ← Nat.mul_add, Nat.add_sub_cancel' hα]
    simp only [G, map_prod, map_mul, map_pow, eval_X, h_step_21811]
    rw [Finset.prod_congr rfl fun i _ => hfac i, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, ← pow_mul, hk]
    ring
  let f : (Fin (g + 1) → Fin (m + 1)) → (Fin g → ℂ) → ℂ := fun α z =>
    eval (matrixComplexDef_77 M τ z) (G α)
  let Φ := Fintype.linearCombination ℂ f
  set T := Submodule.span ℂ {f : (Fin g → ℂ) → ℂ |
    ∃ G : MvPolynomial (aux_sym_10374 g M) ℂ, G.IsHomogeneous k ∧
      f = fun z => eval (matrixComplexDef_77 M τ z) G} with hT
  have h_step_24761 : T ≤ (homogeneousSubmodule _ ℂ k).map
      (aeval fun c (z : Fin g → ℂ) => aux_sym_3667 M τ z c).toLinearMap := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨G, hG, rfl⟩
    exact ⟨G, (mem_homogeneousSubmodule _ _).mpr hG,
      funext fun z => by
        change aeval (fun c (z : Fin g → ℂ) => aux_sym_3667 M τ z c) G z = _
        rw [aeval_eval_eq_of_mvpoly_lem_43]
        rfl⟩
  have := complex_lem_321 (κ := aux_sym_10374 g M) k
  have : FiniteDimensional ℂ T := Submodule.finiteDimensional_of_le h_step_24761
  have hrange : LinearMap.range Φ ≤ T := by
    rw [Fintype.range_linearCombination]
    exact Submodule.span_le.mpr (Set.range_subset_iff.mpr fun α =>
      Submodule.subset_span ⟨G α, hG α, rfl⟩)
  have h_step_28787 : ¬ Function.Injective Φ := by
    intro hinj
    have h1 := LinearMap.finrank_range_of_inj hinj
    have h2 := (Submodule.finrank_mono hrange).trans (aux_lem_11827 g M k τ hM aux_sym_6640 hτ)
    rw [h1, Module.finrank_fintype_fun_eq_card, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_fin] at h2
    exact absurd h2 (not_le.mpr (aux_lem_18583 g e M))
  obtain ⟨c, hc0, hc⟩ : ∃ c, Φ c = 0 ∧ c ≠ 0 := by
    by_contra aux_sym_8036
    simp only [not_exists, not_and, not_not] at aux_sym_8036
    exact h_step_28787 ((injective_iff_map_eq_zero Φ).mpr aux_sym_8036)
  set Q : MvPolynomial (Fin (g + 1)) ℂ := ∑ α, c α •
    (monomial (Finsupp.equivFunOnFinite.symm fun i => (α i : ℕ)) 1) with hQ
  have h_step_17208 : Q ≠ 0 := by
    intro h
    exact hc (funext (Fintype.linearIndependent_iff.mp (mvpoly_lin_indep_lem_2 _ m) c h))
  have hQz : ∀ y : Fin (g + 1) → ℂ, eval y Q = ∑ α, c α * ∏ i, y i ^ (α i : ℕ) := by
    intro y
    simp [hQ, map_sum, eval_monomial, Finsupp.prod_fintype]
  intro aux_sym_6589
  apply h_step_17208
  refine (algebraicIndependent_iff.mp aux_sym_6589) Q ?_
  apply Subtype.ext
  funext z
  have aux_sym_1515 : ((aeval v Q : matrixSubalgebraComplexDef M τ b) : auxDef_10777 M τ b → ℂ) =
      aeval (fun i => ((v i : matrixSubalgebraComplexDef M τ b) : auxDef_10777 M τ b → ℂ)) Q := by
    change (matrixSubalgebraComplexDef M τ b).val (aeval v Q) = _
    rw [← AlgHom.comp_apply, comp_aeval]
    rfl
  have h_step_1519 := congrFun hc0 (z : Fin g → ℂ)
  rw [Fintype.linearCombination_apply, Finset.sum_apply] at h_step_1519
  simp only [Pi.smul_apply, smul_eq_mul, f, h_step_7652 _ z, Pi.zero_apply] at h_step_1519
  have hsum : aux_sym_3667 M τ z b ^ k * eval
      (fun i => ((v i : matrixSubalgebraComplexDef M τ b) : auxDef_10777 M τ b → ℂ) z) Q = 0 := by
    rw [hQz, Finset.mul_sum]
    rw [← h_step_1519]
    refine Finset.sum_congr rfl fun α _ => ?_
    ring
  rw [aux_sym_1515, aeval_eval_eq_of_mvpoly_lem_43]
  simpa using (mul_eq_zero.mp hsum).resolve_left (pow_ne_zero _ z.2)

theorem aux_lem_4902 : matrixComplexCardDef_2 := by
  intro g
  refine ⟨1, one_pos, fun M hM _ τ hτ b => ?_⟩
  rw [Algebra.trdeg]
  refine ciSup_le' fun s => ?_
  by_contra hlt
  rw [not_le, Fintype.card_fin] at hlt
  have hle : Cardinal.mk (Fin (g + 1)) ≤ Cardinal.mk s.1 := by
    have h := Order.succ_le_of_lt hlt
    rw [Cardinal.succ_natCast] at h
    rw [Cardinal.mk_fin]
    exact_mod_cast h
  obtain ⟨φ⟩ := Cardinal.le_def _ _ |>.mp hle
  exact complex_of_matrix_lem_47 hM hτ b _ (s.2.comp φ φ.injective)

end aux_sym_5167.aux_sym_6953
