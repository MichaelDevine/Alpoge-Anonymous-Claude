import Proofs.PolynomialRings.CInjCardExists
import Proofs.MatrixLinear.MatrixLinearNs1036MvpolyPolyTot
import Proofs.CoreArithmetic.LPolyCoeffNat
import Proofs.CoreArithmetic.LCoreArithmeticEqPart4

set_option autoImplicit false
noncomputable section
namespace MixedShimuraBounds.C.MatrixLinearNs2458
open Matrix MvPolynomial PureShimura PureShimura.MatrixLinearNs806.MatrixLinearNs1610 MixedShimura MixedShimura.N MixedShimura.CoreArithmeticNs3622
open MatrixLinearNs2372 (ArtinGaloisNs1088 artinGaloisDef_1040)

section
variable {σ m : Type} {a b : ℕ}
def CombinatoricsGraphNs812 (k : ℕ) (f : (σ → ℂ) → ℂ) : Prop := ∃ P : MvPolynomial σ ℂ, P.totalDegree ≤ k ∧ ∀ w, eval w P = f w
def MatrixLinearNs16 (k : ℕ) (M : (σ → ℂ) → Matrix m m ℂ) : Prop := ∀ i j, CombinatoricsGraphNs812 k (M · i j)
variable {f f' : (σ → ℂ) → ℂ} {M N : (σ → ℂ) → Matrix m m ℂ}
theorem CombinatoricsGraphNs812.c (c : ℂ) : CombinatoricsGraphNs812 a fun _ : σ → ℂ => c := ⟨C c, (totalDegree_C c).trans_le a.zero_le, fun _ => eval_C _⟩
theorem CombinatoricsGraphNs812.x (j : σ) : CombinatoricsGraphNs812 1 fun w => w j := ⟨MvPolynomial.X j, (totalDegree_X j).le, fun _ => eval_X _⟩
theorem CombinatoricsGraphNs812.up (h : CombinatoricsGraphNs812 a f) (l : a ≤ b) : CombinatoricsGraphNs812 b f := h.imp fun _ u => ⟨u.1.trans l, u.2⟩
theorem CombinatoricsGraphNs812.add (h : CombinatoricsGraphNs812 a f) (k : CombinatoricsGraphNs812 a f') : CombinatoricsGraphNs812 a fun w => f w + f' w :=
  let ⟨P, p, e⟩ := h; let ⟨Q, q, e'⟩ := k; ⟨P + Q, (totalDegree_add _ _).trans (max_le p q), fun w => by rw [map_add, e, e']⟩
theorem CombinatoricsGraphNs812.mul (h : CombinatoricsGraphNs812 a f) (k : CombinatoricsGraphNs812 b f') : CombinatoricsGraphNs812 (a + b) fun w => f w * f' w :=
  let ⟨P, p, e⟩ := h; let ⟨Q, q, e'⟩ := k; ⟨P * Q, (totalDegree_mul _ _).trans (add_le_add p q), fun w => by rw [map_mul, e, e']⟩
theorem CombinatoricsGraphNs812.core_arithmetic_prop_lem_8 {ι : Type} [Fintype ι] {g : ι → (σ → ℂ) → ℂ} (h : ∀ i, CombinatoricsGraphNs812 a (g i)) : CombinatoricsGraphNs812 a fun w => ∑ i, g i w := by
  choose P p e using h
  exact ⟨∑ i, P i, totalDegree_finsetSum_le fun i _ => p i, fun w => by simp only [map_sum, e]⟩
theorem CombinatoricsGraphNs812.matrix_linear_prop_of_mvpoly_poly_lem_16 [Fintype σ] (φ : (σ → ℂ) →ₗ[ℂ] ℂ) : CombinatoricsGraphNs812 1 φ := by
  classical
  exact (CombinatoricsGraphNs812.core_arithmetic_prop_lem_8 fun j => (CombinatoricsGraphNs812.x j).mul (CombinatoricsGraphNs812.c (a := 0) (φ fun k => if j = k then 1 else 0))).imp fun _ u =>
    ⟨u.1, fun w => (u.2 w).trans (φ.pi_apply_eq_sum_univ w).symm⟩
theorem MatrixLinearNs16.c (A : Matrix m m ℂ) : MatrixLinearNs16 0 fun _ : σ → ℂ => A := fun _ _ => CombinatoricsGraphNs812.c _
theorem MatrixLinearNs16.t (h : MatrixLinearNs16 a M) : MatrixLinearNs16 a fun w => (M w)ᵀ := fun i j => h j i
theorem MatrixLinearNs16.mul [Fintype m] (h : MatrixLinearNs16 a M) (k : MatrixLinearNs16 b N) : MatrixLinearNs16 (a + b) fun w => M w * N w := fun i j => CombinatoricsGraphNs812.core_arithmetic_prop_lem_8 fun l => (h i l).mul (k l j)
variable {D : PolynomialRingsNs280}
theorem polynomial_rings_eq_lem_5042 [Fintype σ] (Z : (σ → ℂ) →ₗ[ℂ] IsPolynomialRingsEqPred490 D.n ℂ) (z : IsPolynomialRingsEqPred490 D.n ℂ) : MatrixLinearNs16 2 fun w => D.e2 (Z w - z) := by
  have h : MatrixLinearNs16 1 fun w => PureShimura.ad D.L ℂ (Z w - z) := fun i j => ((CombinatoricsGraphNs812.matrix_linear_prop_of_mvpoly_poly_lem_16 (entryLinearMap ℂ ℂ i j ∘ₗ ArtinGaloisNs2422.matrixDef_478 D.L ℂ ∘ₗ Z)).add
    (CombinatoricsGraphNs812.c (PureShimura.ad D.L ℂ (-z) i j))).imp fun _ u => ⟨u.1, fun w => (u.2 w).trans (by beta_reduce; rw [sub_eq_add_neg, ArtinGaloisNs2422.matrix_linear_eq_lem_7480]; rfl)⟩
  simp only [PolynomialRingsNs280.e2, sq]
  exact fun i j => ((CombinatoricsGraphNs812.c _).add ((h i j).up one_le_two)).add ((CombinatoricsGraphNs812.c (a := 0) 2⁻¹).mul (h.mul h i j))
theorem abs_ne_zero_lem_140 {M : (σ → ℂ) → CoreArithmeticNs1920 D.n ℂ} (z : IsPolynomialRingsEqPred490 D.n ℝ) (h : MatrixLinearNs16 a M) : ∃ (ι : Type) (Q : ι → MvPolynomial σ ℂ), (∀ l, (Q l).totalDegree ≤ a) ∧
    ∀ w, (∀ l, eval w (Q l) = 0) ↔ D.WittSubspacePointsNs4 (M w) z := by
  choose P p e using ((MatrixLinearNs16.c (D.pm z)).mul h).mul (MatrixLinearNs16.c (1 - D.pm z))
  choose P' p' e' using ((MatrixLinearNs16.c (1 - D.mvpoly_poly_coeff_ne_zero_lem z)).mul h).mul (MatrixLinearNs16.c (D.mvpoly_poly_coeff_ne_zero_lem z))
  refine ⟨Fin D.n × Fin D.n ⊕ Fin D.n × Fin D.n, Sum.elim (fun q => P q.1 q.2) fun q => P' q.1 q.2,
    Sum.rec (fun q => (p _ _).trans (by omega)) fun q => (p' _ _).trans (by omega), fun w => ?_⟩
  simp only [Sum.forall, Sum.elim_inl, Sum.elim_inr, Prod.forall, e, e']
  exact and_congr Matrix.ext_iff Matrix.ext_iff
end

theorem rel : MvpolyPolyStruct108 := fun g r B μ => by
  have artinGaloisDef_260 := PureShimura.L.core_arithmetic_mem_lem_478
  obtain ⟨ι, R, d, hR⟩ := OptimalSubvarieties.MatrixLinearNs1036.MvpolyPolyDerivStruct (g + r) μ.1 μ.2 (artinGaloisDef_1040 (g + r) × artinGaloisDef_1040 (g + r))
  obtain ⟨n, ν⟩ := nu_2 B.sum_prod_eq_lem_184
  obtain ⟨τ₀, t₀, -⟩ := B.sum_prod_eq_lem_184.2.2.2.2.1.2.2 (PureShimura.N.PolynomialRingsNs328.sumDef_200 (D := B.CoreArithmeticNs3580))
  have sumDef_200 := PureShimura.N.PolynomialRingsNs328.sumDef_200 (D := B.D)
  let T : (MatrixLinearNs1568 B r ⊕ OptimalSubvarieties.EuclideanPlaneR2 (g + r) ⊕ Fin B.D.n → ℂ) →ₗ[ℂ] ArtinGaloisNs1088 (g + r) :=
    ⟨⟨fun w => of fun i j => w (.inr (.inl (i, j))), fun _ _ => rfl⟩, fun _ _ => rfl⟩
  let Z := coreArithmeticDef_2656 ℂ B.e ∘ₗ (n ∘ₗ coreArithmeticDef_2468 ∘ₗ T).prod (LinearMap.funLeft ℂ ℂ fun i => Sum.inr (Sum.inr i))
  have p := polynomial_rings_eq_lem_5042 Z (tendstoDef_18 B.e (n τ₀) 0)
  have p' : MatrixLinearNs16 1 fun w : MatrixLinearNs1568 B r ⊕ OptimalSubvarieties.EuclideanPlaneR2 (g + r) ⊕ Fin B.D.n → ℂ => polynomial_rings_eq_lem_7108 fun e => w (.inl e) := fun i j => CombinatoricsGraphNs812.x (Sum.inl (Sum.inr (i, j)))
  obtain ⟨ι', Q, q, hQ⟩ := abs_ne_zero_lem_140 (tendstoDef_18 B.e (B.π τ₀) B.D.y₀) (((((MatrixLinearNs16.c (matrix_linear_mem_lem_2370 B.E.L ℂ)⁻¹).mul p.t).mul (MatrixLinearNs16.c (matrix_linear_mem_lem_2370 B.E.L ℂ))).mul p').mul p)
  refine ⟨ι ⊕ ι', Sum.elim (fun l => rename (Sum.map Sum.inl Sum.inl) (R l)) Q, Sum.rec (fun l => (totalDegree_rename_le _ _).trans
    ((d l).trans (by omega))) fun l => (q l).trans (by omega), fun v x m => Sum.forall.trans (and_congr
      (Iff.trans (forall_congr' fun l => ?_) (hR (fun e => v (.inl e)) x.1).1) ((hQ _).trans ?_))⟩
  · rw [Sum.elim_inl, eval_rename]
    exact Eq.congr_left (congrArg (eval · (R l)) (funext (Sum.rec (fun _ => rfl) fun _ => rfl)))
  have c := ((PureShimura.L.core_arithmetic_eq_lem_4782 B.D).1 _ sumDef_200).2 _ m.2
  have e : B.E.e2 (Z (Sum.elim v (diff_deriv_eq_lem x)) - tendstoDef_18 B.e (n τ₀) 0) =
      matrixLinearDef_962 ℂ B.e (B.CoreArithmeticNs3580.e2 (n (OptimalSubvarieties.tau_2 x.1 - τ₀)), B.D.e2 (B.D.co B.D.y₀ x.2)) := by
    rw [← core_arithmetic_mem_lem_314 B.card_prod_le_lem_40, map_sub, ← sub_zero (B.D.co _ _), ← core_arithmetic_eq_lem_4378]
    rfl
  have a := core_arithmetic_eq_lem_23618 B.card_prod_le_lem_40 ((artinGaloisDef_260 _).1 _ (ν.nil (OptimalSubvarieties.tau_2 x.1 - τ₀))) ((artinGaloisDef_260 _).1 _ (((artinGaloisDef_260 _).2.2 _ sumDef_200).2.1 _ c.1))
  have t := (((artinGaloisDef_260 _).2.2 _ ((core_arithmetic_iff_lem_788 B.card_prod_le_lem_40 _ _).2 ⟨ν.mem _ t₀, sumDef_200⟩)).2.2.2 _ _ a (core_arithmetic_eq_lem_21202 B.card_prod_le_lem_40 (ν.tr _ t₀ _ m.1.2) c.2.1)).2.2 (polynomial_rings_eq_lem_7108 v)
  rw [inv_eq_right_inv (PureShimura.N.CoreArithmeticNs2508.polynomial_rings_prop_lem_12 a), ← e] at t
  exact t.symm

end MixedShimuraBounds.C.MatrixLinearNs2458
