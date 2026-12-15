module
public import Proofs.PolynomialRings.AbelianHeightsMatrix746
public import Proofs.MatrixLinear.AbelianHeightsSum390

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open MvPolynomial Module

section h_step_hyp_26134

variable {κ S : Type}

private lemma matrix_linear_eq_of_mvpoly_poly_lem_310 (w : κ → S → ℂ) (G : MvPolynomial κ ℂ) (z : S) :
    aeval w G z = eval (fun c => w c z) G := by
  induction G using MvPolynomial.induction_on with
  | C a => simp [Pi.algebraMap_apply]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

private lemma matrix_linear_eq_of_mvpoly_poly_lem_512 {G : MvPolynomial κ ℂ} {n : ℕ} (hG : G.IsHomogeneous n)
    (r : ℂ) (x : κ → ℂ) : eval (r • x) G = r ^ n * eval x G := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have IsPolyCoeffNatDegLePred6 : ∑ i ∈ d.support, d i = n := by
    have := hG (mem_support_iff.1 hd)
    simpa only [Finsupp.weight_apply, Finsupp.sum, Pi.one_apply, smul_eq_mul, mul_one] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, IsPolyCoeffNatDegLePred6]
  ring

private def mvpolyPolySumDef_48 (b : κ) (e : ℕ) (P : MvPolynomial κ ℂ) : MvPolynomial κ ℂ :=
  ∑ j ∈ Finset.range (e + 1), homogeneousComponent j P * X b ^ (e - j)

private lemma matrix_linear_prop_of_mvpoly_poly_lem_218 (b : κ) (e : ℕ) (P : MvPolynomial κ ℂ) :
    (mvpolyPolySumDef_48 b e P).IsHomogeneous e := by
  refine IsHomogeneous.sum _ _ _ fun j hj => ?_
  have hj' : j ≤ e := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have h := (homogeneousComponent_isHomogeneous j P).mul (isHomogeneous_X_pow b (e - j))
  rwa [Nat.add_sub_cancel' hj'] at h

private lemma sum_mem_of_mvpoly_poly_lem_4 (P : MvPolynomial κ ℂ) {e : ℕ}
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

private lemma matrix_linear_eq_of_mvpoly_poly_lem_438 (b : κ) {e : ℕ} (P : MvPolynomial κ ℂ) (hP : P.totalDegree ≤ e)
    (x : κ → ℂ) (hx : x b ≠ 0) :
    eval x (mvpolyPolySumDef_48 b e P) = x b ^ e * eval (fun c => x c / x b) P := by
  have hxy : x = x b • fun c => x c / x b := by
    funext c
    simp [mul_div_cancel₀ _ hx]
  conv_rhs => rw [← sum_mem_of_mvpoly_poly_lem_4 P hP]
  rw [mvpolyPolySumDef_48, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j ≤ e := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have h1 : eval x (homogeneousComponent j P) =
      x b ^ j * eval (fun c => x c / x b) (homogeneousComponent j P) := by
    rw [← matrix_linear_eq_of_mvpoly_poly_lem_512 (homogeneousComponent_isHomogeneous j P), ← hxy]
  rw [eval_mul, eval_pow, eval_X, h1, ← pow_mul_pow_sub (x b) hj']
  ring

private lemma submodule_finite_lem_10 [Finite κ] (d : ℕ) :
    FiniteDimensional ℂ (homogeneousSubmodule κ ℂ d) :=
  have := Fintype.ofFinite κ
  Submodule.finiteDimensional_of_le (S₂ := restrictTotalDegree κ ℂ d) fun _ hp =>
    (mem_restrictTotalDegree _ _ _).mpr ((mem_homogeneousSubmodule _ _).mp hp).totalDegree_le

private lemma mvpoly_poly_lin_indep_eq_lem_2 (n m : ℕ) :
    LinearIndependent ℂ (fun α : Fin n → Fin (m + 1) =>
      (monomial (Finsupp.equivFunOnFinite.symm fun i => (α i : ℕ)) 1 :
        MvPolynomial (Fin n) ℂ)) := by
  refine (basisMonomials (Fin n) ℂ).linearIndependent.comp _ ?_
  intro α β h
  funext i
  exact Fin.ext (congrFun (Finsupp.equivFunOnFinite.symm.injective h) i)

end h_step_hyp_26134

private lemma matrix_linear_lt_lem_260 (n e N : ℕ) :
    ((n + 1) * e * ((n + 1) * e * N ^ 2) ^ n * N ^ 2) ^ n <
      (((n + 1) * e * N ^ 2) ^ n + 1) ^ (n + 1) := by
  have h : (n + 1) * e * ((n + 1) * e * N ^ 2) ^ n * N ^ 2 =
      ((n + 1) * e * N ^ 2) * ((n + 1) * e * N ^ 2) ^ n := by ring
  rw [h, mul_pow, ← pow_succ']
  exact Nat.pow_lt_pow_left (Nat.lt_succ_self _) (Nat.succ_ne_zero n)

variable {g M : ℕ}

private lemma mvpoly_poly_eq_of_matrix_lem_10 (τ : Matrix (Fin g) (Fin g) ℂ) (b : CoreArithmeticNs3768 g M)
    (a : matrixDef_570 M τ b) :
    ∃ P : MvPolynomial (CoreArithmeticNs3768 g M) ℂ,
      aeval (matrixDef_276 M τ b) P = (a : matrixDef_746 M τ b → ℂ) := by
  have ha : (a : matrixDef_746 M τ b → ℂ) ∈
      Algebra.adjoin ℂ (Set.range (matrixDef_276 M τ b)) := a.2
  rw [Algebra.adjoin_range_eq_range_aeval] at ha
  exact (AlgHom.mem_range _).mp ha

private lemma matrix_linear_not_of_matrix_lem (hM : 0 < M) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : Siegel τ) (b : CoreArithmeticNs3768 g M) (v : Fin (g + 1) → matrixDef_570 M τ b) :
    ¬ AlgebraicIndependent ℂ v := by
  classical
  choose P hP using fun i => mvpoly_poly_eq_of_matrix_lem_10 τ b (v i)
  set e := Finset.univ.sup (fun i => (P i).totalDegree) + 1 with he
  have hPe : ∀ i, (P i).totalDegree ≤ e := fun i =>
    (Finset.le_sup (f := fun i => (P i).totalDegree) (Finset.mem_univ i)).trans (Nat.le_succ _)
  set m := ((g + 1) * e * M ^ 2) ^ g with hm
  set k := (g + 1) * e * m with hk
  have he1 : 0 < e := by omega
  have hm1 : 0 < m := pow_pos (Nat.mul_pos (Nat.mul_pos (Nat.succ_pos g) he1) (pow_pos hM 2)) g
  have schemes_curves_mem_lem_272 : 0 < k := Nat.mul_pos (Nat.mul_pos (Nat.succ_pos g) he1) hm1
  let H : Fin (g + 1) → MvPolynomial (CoreArithmeticNs3768 g M) ℂ := fun i => mvpolyPolySumDef_48 b e (P i)
  let G : (Fin (g + 1) → Fin (m + 1)) → MvPolynomial (CoreArithmeticNs3768 g M) ℂ := fun α =>
    ∏ i, H i ^ (α i : ℕ) * X b ^ (e * (m - α i))
  have hG : ∀ α, (G α).IsHomogeneous k := by
    intro α
    have h := IsHomogeneous.prod Finset.univ (fun i => H i ^ (α i : ℕ) * X b ^ (e * (m - α i)))
      (fun _ => e * m) fun i _ => by
        have hα : (α i : ℕ) ≤ m := Nat.lt_succ_iff.mp (α i).isLt
        have h := ((matrix_linear_prop_of_mvpoly_poly_lem_218 b e (P i)).pow (α i : ℕ)).mul
          (isHomogeneous_X_pow b (e * (m - α i)))
        rwa [← Nat.mul_add, Nat.add_sub_cancel' hα] at h
    simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, hk, mul_assoc] using h
  have h_step_hyp_8710 : ∀ α, ∀ z : matrixDef_746 M τ b,
      eval (matrixMatrixDef_128 M τ z) (G α) =
        matrixDef_362 M τ z b ^ k * ∏ i, ((v i : matrixDef_570 M τ b) :
          matrixDef_746 M τ b → ℂ) z ^ (α i : ℕ) := by
    intro α z
    have h_step_hyp_24646 : ∀ i, eval (matrixMatrixDef_128 M τ z) (H i) =
        matrixDef_362 M τ z b ^ e * ((v i : matrixDef_570 M τ b) : matrixDef_746 M τ b → ℂ) z := by
      intro i
      change eval _ (mvpolyPolySumDef_48 b e (P i)) = _
      rw [matrix_linear_eq_of_mvpoly_poly_lem_438 b (P i) (hPe i) (matrixMatrixDef_128 M τ z) z.2, ← hP i,
        matrix_linear_eq_of_mvpoly_poly_lem_310]
      rfl
    have hfac : ∀ i, (matrixDef_362 M τ z b ^ e *
        ((v i : matrixDef_570 M τ b) : matrixDef_746 M τ b → ℂ) z) ^ (α i : ℕ) *
          matrixMatrixDef_128 M τ z b ^ (e * (m - α i)) = matrixDef_362 M τ z b ^ (e * m) *
            ((v i : matrixDef_570 M τ b) : matrixDef_746 M τ b → ℂ) z ^ (α i : ℕ) := by
      intro i
      have hα : (α i : ℕ) ≤ m := Nat.lt_succ_iff.mp (α i).isLt
      unfold matrixMatrixDef_128
      rw [mul_pow, ← pow_mul, mul_right_comm, ← pow_add, ← Nat.mul_add, Nat.add_sub_cancel' hα]
    simp only [G, map_prod, map_mul, map_pow, eval_X, h_step_hyp_24646]
    rw [Finset.prod_congr rfl fun i _ => hfac i, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, ← pow_mul, hk]
    ring
  let f : (Fin (g + 1) → Fin (m + 1)) → (Fin g → ℂ) → ℂ := fun α z =>
    eval (matrixMatrixDef_128 M τ z) (G α)
  let Φ := Fintype.linearCombination ℂ f
  set T := Submodule.span ℂ {f : (Fin g → ℂ) → ℂ |
    ∃ G : MvPolynomial (CoreArithmeticNs3768 g M) ℂ, G.IsHomogeneous k ∧
      f = fun z => eval (matrixMatrixDef_128 M τ z) G} with hT
  have h_le_hyp_6890 : T ≤ (homogeneousSubmodule _ ℂ k).map
      (aeval fun c (z : Fin g → ℂ) => matrixDef_362 M τ z c).toLinearMap := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨G, hG, rfl⟩
    exact ⟨G, (mem_homogeneousSubmodule _ _).mpr hG,
      funext fun z => by
        change aeval (fun c (z : Fin g → ℂ) => matrixDef_362 M τ z c) G z = _
        rw [matrix_linear_eq_of_mvpoly_poly_lem_310]
        rfl⟩
  have := submodule_finite_lem_10 (κ := CoreArithmeticNs3768 g M) k
  have : FiniteDimensional ℂ T := Submodule.finiteDimensional_of_le h_le_hyp_6890
  have hrange : LinearMap.range Φ ≤ T := by
    rw [Fintype.range_linearCombination]
    exact Submodule.span_le.mpr (Set.range_subset_iff.mpr fun α =>
      Submodule.subset_span ⟨G α, hG α, rfl⟩)
  have h_inj_not_hyp : ¬ Function.Injective Φ := by
    intro hinj
    have h1 := LinearMap.finrank_range_of_inj hinj
    have h2 := (Submodule.finrank_mono hrange).trans (matrix_linear_ne_zero_lem_318 g M k τ hM schemes_curves_mem_lem_272 hτ)
    rw [h1, Module.finrank_fintype_fun_eq_card, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_fin] at h2
    exact absurd h2 (not_le.mpr (matrix_linear_lt_lem_260 g e M))
  obtain ⟨c, hc0, hc⟩ : ∃ c, Φ c = 0 ∧ c ≠ 0 := by
    by_contra coeff_ne_zero_of_val_lem
    simp only [not_exists, not_and, not_not] at coeff_ne_zero_of_val_lem
    exact h_inj_not_hyp ((injective_iff_map_eq_zero Φ).mpr coeff_ne_zero_of_val_lem)
  set Q : MvPolynomial (Fin (g + 1)) ℂ := ∑ α, c α •
    (monomial (Finsupp.equivFunOnFinite.symm fun i => (α i : ℕ)) 1) with hQ
  have h_ne_zero_hyp_604 : Q ≠ 0 := by
    intro h
    exact hc (funext (Fintype.linearIndependent_iff.mp (mvpoly_poly_lin_indep_eq_lem_2 _ m) c h))
  have hQz : ∀ y : Fin (g + 1) → ℂ, eval y Q = ∑ α, c α * ∏ i, y i ^ (α i : ℕ) := by
    intro y
    simp [hQ, map_sum, eval_monomial, Finsupp.prod_fintype]
  intro core_arithmetic_eq_lem_15176
  apply h_ne_zero_hyp_604
  refine (algebraicIndependent_iff.mp core_arithmetic_eq_lem_15176) Q ?_
  apply Subtype.ext
  funext z
  have zmodDef_48 : ((aeval v Q : matrixDef_570 M τ b) : matrixDef_746 M τ b → ℂ) =
      aeval (fun i => ((v i : matrixDef_570 M τ b) : matrixDef_746 M τ b → ℂ)) Q := by
    change (matrixDef_570 M τ b).val (aeval v Q) = _
    rw [← AlgHom.comp_apply, comp_aeval]
    rfl
  have h_eq_hyp_240 := congrFun hc0 (z : Fin g → ℂ)
  rw [Fintype.linearCombination_apply, Finset.sum_apply] at h_eq_hyp_240
  simp only [Pi.smul_apply, smul_eq_mul, f, h_step_hyp_8710 _ z, Pi.zero_apply] at h_eq_hyp_240
  have hsum : matrixDef_362 M τ z b ^ k * eval
      (fun i => ((v i : matrixDef_570 M τ b) : matrixDef_746 M τ b → ℂ) z) Q = 0 := by
    rw [hQz, Finset.mul_sum]
    rw [← h_eq_hyp_240]
    refine Finset.sum_congr rfl fun α _ => ?_
    ring
  rw [zmodDef_48, matrix_linear_eq_of_mvpoly_poly_lem_310]
  simpa using (mul_eq_zero.mp hsum).resolve_left (pow_ne_zero _ z.2)

theorem card_le_lem_182 : IsMatrixCardExistsPred6 := by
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
  exact matrix_linear_not_of_matrix_lem hM hτ b _ (s.2.comp φ φ.injective)

end Arithmetic2.AbelianHeights
