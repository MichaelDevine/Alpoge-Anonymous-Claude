module
public import Proofs.PolynomialRings.LogCotangentPolynomialRingsEqPart11
public import Proofs.CombinatoricsGraph.EffectiveFormMvpolyPolySuppPart2

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.PolynomialRingsNs1326
open MvPolynomial Arithmetic2.V.EffectiveForm

variable (S : MatrixLinearNs708)

private theorem combinatorics_graph_prop_of_mvpoly_poly_lem_82 {σ τ : Type} {a b : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded2 a P)
    (f : σ → MvPolynomial τ ℤ) (hf : ∀ i, Bounded2 b (f i)) : Bounded2 (a + a * b) (aeval f P) :=
  (combinatorics_graph_eq_lem_6106 σ τ a b P P).2.2.2.2.2.2.2.2.2.2.2.1 hP f hf

private theorem witt_subspace_prop_of_mvpoly_poly_lem_190 {σ : Type} {a b : ℕ} {P : MvPolynomial σ ℤ} (hab : a ≤ b) (hP : Bounded2 a P) :
    Bounded2 b P :=
  (combinatorics_graph_eq_lem_6106 σ σ a b P P).1 hab hP

private theorem mvpoly_poly_inj_le_lem_8 {σ : Type} {b : ℕ} (hb : 1 ≤ b) (i : σ) : Bounded2 b (X i : MvPolynomial σ ℤ) :=
  witt_subspace_prop_of_mvpoly_poly_lem_190 hb ((combinatorics_graph_eq_lem_6106 σ σ b b (X i) (X i)).2.2.1 i)

private theorem artin_galois_eq_of_mvpoly_poly_lem_160 {σ τ B : Type} [CommRing B] (F : σ → MvPolynomial τ ℤ) (y : τ → B)
    (P : MvPolynomial σ ℤ) : aeval y (aeval F P) = aeval (fun i => aeval y (F i)) P := by
  rw [← AlgHom.comp_apply, comp_aeval]

theorem polynomial_rings_eq_of_mvpoly_poly_lem_168 {R : Type} [CommRing R] [Algebra S.k R] {θ : S.k} {j : Fin S.G.n} {l : Fin (S.r + 1)}
    {q : MvPolynomial (Option (Fin (S.r + 1) ⊕ Fin (S.r + 1))) ℤ}
    (hq : aeval (fun o : Option (Fin (S.r + 1) ⊕ Fin (S.r + 1)) => o.elim (C θ) X) q = S.G.law j l)
    (u v : Fin (S.r + 1) → R) :
    aeval (Sum.elim u v) (S.G.law j l) = aeval (fun o => Option.elim o (algebraMap S.k R θ) (Sum.elim u v)) q := by
  rw [← hq]
  have h := congrArg (fun φ : MvPolynomial (Option (Fin (S.r + 1) ⊕ Fin (S.r + 1))) ℤ →ₐ[ℤ] R => φ q)
    (MvPolynomial.comp_aeval (R := ℤ) (fun o : Option (Fin (S.r + 1) ⊕ Fin (S.r + 1)) => o.elim (C θ) X)
      ((aeval (Sum.elim u v) : MvPolynomial (Fin (S.r + 1) ⊕ Fin (S.r + 1)) S.k →ₐ[S.k] R).restrictScalars ℤ))
  simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply] at h
  rw [h]
  refine congrArg (fun f => aeval f q) (funext fun o => ?_)
  rcases o with _ | o <;> simp

theorem artin_galois_eq_zero_lem_168 {g M : ℕ} {θ : S.k} (hS : S.PolynomialRingsNs1340 g θ) (h_le_hyp_15442 : g ≤ M) (hM : 1 ≤ M) {κ : Type}
    (c : κ → S.E) (A : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1) ⊕ κ) ℤ) (hA : ∀ l, Bounded2 M (A l))
    (j₀ j₁ j₂ : Fin S.G.n) (tot_deg_exists_of_mvpoly_poly_lem_8 e matrix_linear_prop_of_prime_lem_26 v : Fin (S.r + 1) → S.E)
    (h_le_hyp_2628 : ∀ i, matrix_linear_prop_of_prime_lem_26 i = aeval (Sum.elim e tot_deg_exists_of_mvpoly_poly_lem_8) (S.G.law j₀ i))
    (core_arithmetic_eq_lem_15176 : ∀ m, v m = aeval (Sum.elim (fun l' => aeval (Sum.elim e matrix_linear_prop_of_prime_lem_26) (S.G.law j₁ l')) c) (A m))
    (W : Option (κ ⊕ (Fin (S.r + 1) ⊕ Fin (S.r + 1))) → S.E)
    (hW : ∀ p, W p = Option.elim p (algebraMap S.k S.E θ) (Sum.elim c (Sum.elim tot_deg_exists_of_mvpoly_poly_lem_8 e))) :
    ∃ U : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1) ⊕ Option (κ ⊕ (Fin (S.r + 1) ⊕ Fin (S.r + 1)))) ℤ,
      (∀ l, Bounded2 (5 * M ^ 4) (U l)) ∧
      (∀ l, ∃ PolynomialRingsNs654 : MvPolynomial (Option (κ ⊕ (Fin (S.r + 1) ⊕ Fin (S.r + 1)))) ℤ, Bounded2 (5 * M ^ 4) PolynomialRingsNs654 ∧
        aeval W PolynomialRingsNs654 = aeval (Sum.elim e W) (U l)) ∧
      ∀ (R : Type) [CommRing R] [Algebra S.k R] [Algebra S.E R] [IsScalarTower S.k S.E R]
        (x : Fin (S.r + 1) → R) l,
        aeval (Sum.elim x fun p => algebraMap S.E R (W p)) (U l) =
          aeval (Sum.elim (fun m => aeval (Sum.elim (fun l' =>
            aeval (Sum.elim x fun i => algebraMap S.E R (matrix_linear_prop_of_prime_lem_26 i)) (S.G.law j₁ l')) fun i => algebraMap S.E R (c i))
              (A m)) fun m => algebraMap S.E R (v m)) (S.G.law j₂ l) := by
  classical
  obtain ⟨_, -, hL⟩ := hS
  choose q hq h_step_hyp_14030 using hL
  let CoreArithmeticNs4006 : Option (κ ⊕ (Fin (S.r + 1) ⊕ Fin (S.r + 1))) →
      MvPolynomial (Fin (S.r + 1) ⊕ Option (κ ⊕ (Fin (S.r + 1) ⊕ Fin (S.r + 1)))) ℤ := fun p => X (Sum.inr p)
  let h_step_hyp_82 : Fin S.G.n → Fin (S.r + 1) →
      (Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1) ⊕ Option (κ ⊕ (Fin (S.r + 1) ⊕ Fin (S.r + 1)))) ℤ) →
      (Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1) ⊕ Option (κ ⊕ (Fin (S.r + 1) ⊕ Fin (S.r + 1)))) ℤ) →
      MvPolynomial (Fin (S.r + 1) ⊕ Option (κ ⊕ (Fin (S.r + 1) ⊕ Fin (S.r + 1)))) ℤ :=
    fun j l u w => aeval (fun o => Option.elim o (CoreArithmeticNs4006 none) (Sum.elim u w)) (q j l)
  let combinatoricsGraphDef_120 : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1) ⊕ Option (κ ⊕ (Fin (S.r + 1) ⊕ Fin (S.r + 1)))) ℤ :=
    fun l => CoreArithmeticNs4006 (some (Sum.inr (Sum.inr l)))
  let xU : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1) ⊕ Option (κ ⊕ (Fin (S.r + 1) ⊕ Fin (S.r + 1)))) ℤ :=
    fun l => CoreArithmeticNs4006 (some (Sum.inr (Sum.inl l)))
  let h_step_hyp_17012 : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1) ⊕ Option (κ ⊕ (Fin (S.r + 1) ⊕ Fin (S.r + 1)))) ℤ :=
    fun l => h_step_hyp_82 j₀ l combinatoricsGraphDef_120 xU
  let core_arithmetic_ne_zero_lem_572 : (Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1) ⊕ Option (κ ⊕ (Fin (S.r + 1) ⊕ Fin (S.r + 1)))) ℤ) →
      Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1) ⊕ Option (κ ⊕ (Fin (S.r + 1) ⊕ Fin (S.r + 1)))) ℤ :=
    fun u m => aeval (Sum.elim u fun i => CoreArithmeticNs4006 (some (Sum.inl i))) (A m)
  let artinGaloisDef_1546 := core_arithmetic_ne_zero_lem_572 fun l => h_step_hyp_82 j₁ l combinatoricsGraphDef_120 h_step_hyp_17012
  let U : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1) ⊕ Option (κ ⊕ (Fin (S.r + 1) ⊕ Fin (S.r + 1)))) ℤ :=
    fun l => h_step_hyp_82 j₂ l (core_arithmetic_ne_zero_lem_572 fun l' => h_step_hyp_82 j₁ l' (fun i => X (Sum.inl i)) h_step_hyp_17012) artinGaloisDef_1546
  have hq' : ∀ j l, Bounded2 M (q j l) := fun j l => witt_subspace_prop_of_mvpoly_poly_lem_190 h_le_hyp_15442 (hq j l)
  have h_step_hyp_28838 : ∀ {b : ℕ}, 1 ≤ b → ∀ j l u w, (∀ i, Bounded2 b (u i)) → (∀ i, Bounded2 b (w i)) →
      Bounded2 (M + M * b) (h_step_hyp_82 j l u w) := by
    intro b hb j l u w hu hw
    refine combinatorics_graph_prop_of_mvpoly_poly_lem_82 (hq' j l) _ fun o => ?_
    rcases o with _ | (i | i)
    · exact mvpoly_poly_inj_le_lem_8 hb _
    · exact hu i
    · exact hw i
  have haU : ∀ {b : ℕ}, 1 ≤ b → ∀ u, (∀ i, Bounded2 b (u i)) → ∀ m, Bounded2 (M + M * b) (core_arithmetic_ne_zero_lem_572 u m) := by
    intro b hb u hu m
    refine combinatorics_graph_prop_of_mvpoly_poly_lem_82 (hA m) _ fun o => ?_
    rcases o with i | i
    · exact hu i
    · exact mvpoly_poly_inj_le_lem_8 hb _
  have h_step_hyp_32510 : ∀ i, Bounded2 (M + M * 1) (h_step_hyp_17012 i) := fun i =>
    h_step_hyp_28838 le_rfl j₀ i combinatoricsGraphDef_120 xU (fun _ => mvpoly_poly_inj_le_lem_8 le_rfl _) fun _ => mvpoly_poly_inj_le_lem_8 le_rfl _
  have hb1 : 1 ≤ M + M * 1 := by omega
  have h1 : ∀ i, Bounded2 (M + M * (M + M * 1)) (h_step_hyp_82 j₁ i combinatoricsGraphDef_120 h_step_hyp_17012) := fun i =>
    h_step_hyp_28838 hb1 j₁ i combinatoricsGraphDef_120 h_step_hyp_17012 (fun _ => mvpoly_poly_inj_le_lem_8 hb1 _) h_step_hyp_32510
  have h_eq_hyp_8490 : ∀ i, Bounded2 (M + M * (M + M * 1)) (h_step_hyp_82 j₁ i (fun i => X (Sum.inl i)) h_step_hyp_17012) := fun i =>
    h_step_hyp_28838 hb1 j₁ i _ h_step_hyp_17012 (fun _ => mvpoly_poly_inj_le_lem_8 hb1 _) h_step_hyp_32510
  have hb2 : 1 ≤ M + M * (M + M * 1) := by omega
  have h2 : ∀ m, Bounded2 (M + M * (M + M * (M + M * 1))) (artinGaloisDef_1546 m) := haU hb2 _ h1
  have h2' : ∀ m, Bounded2 (M + M * (M + M * (M + M * 1))) (core_arithmetic_ne_zero_lem_572 (fun l' => h_step_hyp_82 j₁ l' (fun i => X (Sum.inl i)) h_step_hyp_17012) m) :=
    haU hb2 _ h_eq_hyp_8490
  have h_mem_hyp_4052 : 1 ≤ M + M * (M + M * (M + M * 1)) := by omega
  have h3 : ∀ l, Bounded2 (M + M * (M + M * (M + M * (M + M * 1)))) (U l) := fun l => h_step_hyp_28838 h_mem_hyp_4052 j₂ l _ _ h2' h2
  have hle : M + M * (M + M * (M + M * (M + M * 1))) ≤ 5 * M ^ 4 := by
    have h2 : M ≤ M ^ 2 := by nlinarith
    have h3 : M ^ 2 ≤ M ^ 3 := by nlinarith
    have h4 : M ^ 3 ≤ M ^ 4 := by nlinarith
    nlinarith
  refine ⟨U, fun l => witt_subspace_prop_of_mvpoly_poly_lem_190 hle (h3 l), fun l => ?_, fun R _ _ _ _ x l => ?_⟩
  · refine ⟨rename (Sum.elim (fun i => some (Sum.inr (Sum.inr i))) id) (U l),
      (combinatorics_graph_eq_lem_6106 _ _ _ 0 (U l) (U l)).2.2.2.2.2.2.2.2.2.1 (witt_subspace_prop_of_mvpoly_poly_lem_190 hle (h3 l)) _, ?_⟩
    rw [aeval_rename]
    refine congrArg (fun f => aeval f (U l)) (funext fun s => ?_)
    rcases s with i | p
    · simp [hW]
    · rfl
  · set h_eq_hyp_8020 := (aeval (Sum.elim x fun p => algebraMap S.E R (W p)) :
      MvPolynomial (Fin (S.r + 1) ⊕ Option (κ ⊕ (Fin (S.r + 1) ⊕ Fin (S.r + 1)))) ℤ →ₐ[ℤ] R)
    have hθ : h_eq_hyp_8020 (CoreArithmeticNs4006 none) = algebraMap S.k R θ := by
      simp [h_eq_hyp_8020, CoreArithmeticNs4006, hW, IsScalarTower.algebraMap_apply S.k S.E R]
    have hF : ∀ j l u w,
        h_eq_hyp_8020 (h_step_hyp_82 j l u w) = aeval (Sum.elim (fun i => h_eq_hyp_8020 (u i)) fun i => h_eq_hyp_8020 (w i)) (S.G.law j l) := by
      intro j l u w
      rw [polynomial_rings_eq_of_mvpoly_poly_lem_168 S (h_step_hyp_14030 j l)]
      change h_eq_hyp_8020 (aeval _ (q j l)) = _
      rw [artin_galois_eq_of_mvpoly_poly_lem_160]
      refine congrArg (fun f => aeval f (q j l)) (funext fun o => ?_)
      rcases o with _ | (i | i)
      · exact hθ
      · rfl
      · rfl
    have haF : ∀ u m, h_eq_hyp_8020 (core_arithmetic_ne_zero_lem_572 u m) = aeval (Sum.elim (fun i => h_eq_hyp_8020 (u i)) fun i => algebraMap S.E R (c i)) (A m) := by
      intro u m
      change h_eq_hyp_8020 (aeval _ (A m)) = _
      rw [artin_galois_eq_of_mvpoly_poly_lem_160]
      refine congrArg (fun f => aeval f (A m)) (funext fun o => ?_)
      rcases o with i | i
      · rfl
      · simp [h_eq_hyp_8020, CoreArithmeticNs4006, hW]
    have hE : ∀ j l (u w : Fin (S.r + 1) → S.E), aeval (Sum.elim (fun i => algebraMap S.E R (u i))
        fun i => algebraMap S.E R (w i)) (S.G.law j l) = algebraMap S.E R (aeval (Sum.elim u w) (S.G.law j l)) := by
      intro j l u w
      rw [← aeval_algebraMap_apply]
      refine congrArg (fun f => aeval f (S.G.law j l)) (funext fun s => ?_)
      rcases s with i | i <;> rfl
    have h_step_hyp_18668 : ∀ i, h_eq_hyp_8020 (h_step_hyp_17012 i) = algebraMap S.E R (matrix_linear_prop_of_prime_lem_26 i) := by
      intro i
      rw [hF, h_le_hyp_2628 i, ← hE]
      refine congrArg (fun f => aeval f (S.G.law j₀ i)) (funext fun s => ?_)
      rcases s with i | i <;> simp [h_eq_hyp_8020, combinatoricsGraphDef_120, xU, CoreArithmeticNs4006, hW]
    have hv' : ∀ m, h_eq_hyp_8020 (artinGaloisDef_1546 m) = algebraMap S.E R (v m) := by
      intro m
      rw [haF, core_arithmetic_eq_lem_15176 m, ← aeval_algebraMap_apply]
      refine congrArg (fun f => aeval f (A m)) (funext fun s => ?_)
      rcases s with i | i
      · simp only [Sum.elim_inl, Function.comp_apply]
        rw [hF, ← hE]
        refine congrArg (fun f => aeval f (S.G.law j₁ i)) (funext fun s => ?_)
        rcases s with i | i
        · simp [h_eq_hyp_8020, combinatoricsGraphDef_120, CoreArithmeticNs4006, hW]
        · exact h_step_hyp_18668 i
      · rfl
    change h_eq_hyp_8020 (h_step_hyp_82 j₂ l _ artinGaloisDef_1546) = _
    rw [hF]
    refine congrArg (fun f => aeval f (S.G.law j₂ l)) (funext fun s => ?_)
    rcases s with m | m
    · simp only [Sum.elim_inl]
      rw [haF]
      refine congrArg (fun f => aeval f (A m)) (funext fun s => ?_)
      rcases s with i | i
      · simp only [Sum.elim_inl]
        rw [hF]
        refine congrArg (fun f => aeval f (S.G.law j₁ i)) (funext fun s => ?_)
        rcases s with i | i
        · simp [h_eq_hyp_8020]
        · exact h_step_hyp_18668 i
      · rfl
    · exact hv' m

end Corollaries.LogCotangent.PolynomialRingsNs1326
