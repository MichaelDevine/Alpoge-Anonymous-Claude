import Proofs.PolynomialRings.PolynomialRingsNs2192AbelianHeightsLe

set_option autoImplicit false
noncomputable section
namespace ProjectiveVarieties.E.PolynomialRingsNs1472
open MvPolynomial PolynomialRingsNs1080 PolynomialRingsNs1080.MatrixLinearNs1998 PolynomialRingsNs1080.PolynomialRingsNs918 SmoothHypersurfaces.EffectiveForm.PolynomialRingsNs2192

variable (K : ArtinGaloisNs206) {Γ Δ : CoreArithmeticNs2664} {σ : Δ.α → Γ.α} {J V : Γ.α → Type} [∀ a, InjTypeclass (J a)] [∀ a, InjTypeclass (V a)] {n e N : Γ.α → ℕ} {Z : Γ.α → Set ℂ} {t : Γ.α → ℂ}
include K
theorem mvpoly_poly_eq_lem_222 (G : ∀ a, J a → MvPolynomial (V a) ℂ) (m : ArtinGaloisNs82 Γ Δ σ) (h : CoreArithmeticNs1462 (Γ.primeDef_258 J) fun z => G z.1 z.2) {j : ∀ b, J (σ b)} (hj : PolynomialRingsNs280 Δ j) : CoreArithmeticNs1462 Δ fun b => G (σ b) (j b) :=
  (polynomial_rings_eq_lem_3520 K (((K.mor Γ J).2.2.2.2.2 Δ σ m).2.1 j hj) h :)
theorem polynomial_rings_le_of_mvpoly_poly_lem_2 (G : ∀ a, J a → MvPolynomial (V a) ℂ) (m : ArtinGaloisNs82 Γ Δ σ) (h : CoreArithmeticNs1462 (Γ.primeDef_258 J) fun z => G z.1 z.2) : CoreArithmeticNs1462 (Δ.primeDef_258 fun b => J (σ b)) fun z => G (σ z.1) z.2 :=
  (mvpoly_poly_eq_lem_222 K G (computable_eq_lem_48 K m (polynomial_rings_eq_lem_68 K Δ fun b => J (σ b))) h (polynomial_rings_eq_lem_96 K Δ fun b => J (σ b)) :)
theorem polynomial_rings_le_lem_1320 (hn : PolynomialRingsNs1072 Γ n) {Φ : Γ.α → ℕ → Prop} (h : ∀ (Δ : CoreArithmeticNs2664) (σ : Δ.α → Γ.α), ArtinGaloisNs82 Γ Δ σ → ∀ m : Δ.α → ℕ, PolynomialRingsNs1072 Δ m → PolynomialRingsNs1076 Δ fun b => Φ (σ b) (m b)) :
    PolynomialRingsNs1076 Γ fun a => ∀ m ≤ n a, Φ a m :=
  polynomial_rings_eq_lem_78 (matrix_linear_not_lem K (polynomial_rings_exists_lem_116 K hn (Φ := fun a m => ¬ Φ a m) fun Δ σ m k hk => matrix_linear_not_lem K (h Δ σ m k hk))) fun _ => by simp
theorem idealDef_4 (h : PolynomialRingsNs1072 Γ n) : PolynomialRingsNs1072 Γ fun a => n a + 1 := (polynomial_rings_eq_lem_2428 K h (IsAbelianHeightsLePred24 1) :)
theorem abs_mem_lem_224 (Γ : CoreArithmeticNs2664) : AbelianHeightsNs16 Γ fun _ => {u : Unit → ℂ | u () ∈ (Set.univ : Set ℂ)} := polynomial_rings_eq_lem_78 (eq K (absDef_12 K _) (absDef_12 K _)) fun _ => by simp
theorem polynomial_rings_mem_of_abs_lem_2 (h : AbelianHeightsNs16 Γ fun a => {u : Unit → ℂ | u () ∈ Z a}) (ht : WittSubspaceNs282 Γ t) : PolynomialRingsNs1076 Γ fun a => t a ∈ Z a :=
  (convex_measure_mem_lem_12 K (polynomial_rings_eq_lem_2682 K Γ) h (x := fun a _ => t a) (mvpolyPolyIdealDef_116 K (polynomial_rings_eq_lem_68 K Γ fun _ => Unit) ht) :)
theorem prod_eq_lem_2 (h : AbelianHeightsNs16 Γ fun a => {u : Unit → ℂ | u () ∈ Z a}) (he : PolynomialRingsNs1072 Γ e) (ht : WittSubspaceNs282 Γ t) :
    PolynomialRingsNs1076 Γ fun a => ∃ c : Fin (e a + 1) → ℂ, (∀ k, c k ∈ Z a) ∧ t a ^ (e a + 1) = ∑ k, c k * t a ^ (k : ℕ) := by
  have e1 := idealDef_4 K he
  refine convexMeasureDef_152 K (artinGaloisDef_1050 K e1) (Φ := fun a c => (∀ k, c k ∈ Z a) ∧ t a ^ (e a + 1) = ∑ k, c k * t a ^ (k : ℕ)) fun Δ σ m c hc => ?_
  have y := artinGaloisDef_1050 K (mvpoly_poly_eq_lem_1152 K m e1)
  have a := polynomial_rings_eq_lem_3548 K y (Φ := fun b k => c b k ∈ Z (σ b)) fun Θ τ m' k hk => polynomial_rings_mem_of_abs_lem_2 K (Z := fun b => Z (σ (τ b))) (pS K (computable_eq_lem_48 K m m') h) (polynomial_rings_eq_lem_1446 K m' hc hk)
  have b := matrix_linear_le_lem_2338 K y (F := fun z => c z.1 z.2 * t (σ z.1) ^ (z.2 : ℕ)) (core_arithmetic_le_lem_90 K hc (tensorPower K (mvpolyPolyIdealDef_116 K (computable_eq_lem_48 K m (polynomial_rings_eq_lem_68 K Δ _)) ht) (polynomial_rings_eq_lem_3844 K (polynomial_rings_eq_lem_96 K Δ _))))
  exact matrix_linear_eq_lem_6810 K a (eq K (tensorPower K (mvpolyPolyIdealDef_116 K m ht) (mvpoly_poly_eq_lem_1152 K m e1)) b)
theorem matrix_linear_nonempty_lem_12 [∀ a, Fintype (J a)] (y : SchemesCurvesNs588 Γ J) (hN : PolynomialRingsNs1072 Γ N) (G : ∀ a, J a → MvPolynomial (Fin (N a)) ℂ) (hG : CoreArithmeticNs1462 (Γ.primeDef_258 J) fun z => G z.1 z.2) (R : Γ.α → ℂ → Prop)
    (hR : ∀ (Δ : CoreArithmeticNs2664) (σ : Δ.α → Γ.α), ArtinGaloisNs82 Γ Δ σ → ∀ t, WittSubspaceNs282 Δ t → PolynomialRingsNs1076 Δ fun b => R (σ b) (t b)) : PolynomialRingsNs1076 Γ fun a => ∃ P P' : Matrix (Fin (N a)) (Fin (N a)) ℂ, P * P' = 1 ∧
      ∀ i, (∀ j, eval (P i) (G a j) = 0) ∧ ∀ j, R a (P i j) ∧ R a (P' i j) := by
  have v := artinGaloisDef_1050 K hN
  refine polynomial_rings_eq_lem_78 (convexMeasureDef_152 K (mvpolyPolyIdealDef_200 K v v) (Φ := fun a p => ∃ p' : Fin (N a) × Fin (N a) → ℂ, ∀ i, (∀ j, eval (fun l => p (i, l)) (G a j) = 0) ∧
    ∀ j, (∑ l, p (i, l) * p' (l, j) = if i = j then 1 else 0) ∧ R a (p (i, j)) ∧ R a (p' (i, j))) fun Δ σ m p hp => ?_) fun a =>
      ⟨fun ⟨P, P', e, h⟩ => ⟨fun u => P u.1 u.2, fun u => P' u.1 u.2, fun i => ⟨(h i).1, fun j => ⟨congrFun (congrFun e i) j, (h i).2 j⟩⟩⟩,
        fun ⟨p, p', h⟩ => ⟨.of fun i j => p (i, j), .of fun i j => p' (i, j), Matrix.ext fun i j => ((h i).2 j).1, fun i => ⟨(h i).1, fun j => ((h i).2 j).2⟩⟩⟩
  refine convexMeasureDef_152 K (polynomial_rings_eq_lem_6492 K m (mvpolyPolyIdealDef_200 K v v)) (Φ := fun b p' => ∀ i, (∀ j, eval (fun l => p b (i, l)) (G (σ b) j) = 0) ∧
    ∀ j, (∑ l, p b (i, l) * p' (l, j) = if i = j then 1 else 0) ∧ R (σ b) (p b (i, j)) ∧ R (σ b) (p' (i, j))) fun Δ₁ σ₁ m₁ p' hp' => ?_
  have m1 := computable_eq_lem_48 K m m₁
  refine polynomial_rings_eq_lem_3548 K (polynomial_rings_eq_lem_6492 K m1 v) (Φ := fun b i => (∀ j, eval (fun l => p (σ₁ b) (i, l)) (G (σ (σ₁ b)) j) = 0) ∧
    ∀ j, (∑ l, p (σ₁ b) (i, l) * p' b (l, j) = if i = j then 1 else 0) ∧ R (σ (σ₁ b)) (p (σ₁ b) (i, j)) ∧ R (σ (σ₁ b)) (p' b (i, j))) fun Δ₂ σ₂ m₂ i hi => ?_
  have log_sum_prod_exists_lem := computable_eq_lem_48 K m1 m₂
  have row := polynomial_rings_ne_zero_lem_414 K (polynomial_rings_eq_lem_934 K (computable_eq_lem_48 K m₁ m₂) hp) hi
  have a := polynomial_rings_eq_lem_3548 K (polynomial_rings_eq_lem_6492 K log_sum_prod_exists_lem y) (Φ := fun b j => eval (fun l => p (σ₁ (σ₂ b)) (i b, l)) (G (σ (σ₁ (σ₂ b))) j) = 0) fun h_step_hyp_23270 σ₃ m₃ j hj =>
    eq K (poly_eq_of_mvpoly_lem_20 K (polynomial_rings_eq_lem_6492 K (computable_eq_lem_48 K log_sum_prod_exists_lem m₃) v) (mvpoly_poly_eq_lem_222 K G (computable_eq_lem_48 K log_sum_prod_exists_lem m₃) hG hj) (polynomial_rings_eq_lem_934 K m₃ row)) (absDef_12 K _)
  refine matrix_linear_eq_lem_6810 K a (polynomial_rings_eq_lem_3548 K (polynomial_rings_eq_lem_6492 K log_sum_prod_exists_lem v) (Φ := fun b j => (∑ l, p (σ₁ (σ₂ b)) (i b, l) * p' (σ₂ b) (l, j) = if i b = j then 1 else 0) ∧
    R (σ (σ₁ (σ₂ b))) (p (σ₁ (σ₂ b)) (i b, j)) ∧ R (σ (σ₁ (σ₂ b))) (p' (σ₂ b) (i b, j))) fun h_step_hyp_23270 σ₃ m₃ j hj => ?_)
  have abelian_heights_eq_lem_2914 := computable_eq_lem_48 K log_sum_prod_exists_lem m₃
  have w := polynomial_rings_eq_lem_68 K h_step_hyp_23270 fun b => Fin (N (σ (σ₁ (σ₂ (σ₃ b)))))
  have b := matrix_linear_le_lem_2338 K (polynomial_rings_eq_lem_6492 K abelian_heights_eq_lem_2914 v) (F := fun z => p (σ₁ (σ₂ (σ₃ z.1))) (i (σ₃ z.1), z.2) * p' (σ₂ (σ₃ z.1)) (z.2, j z.1))
    (core_arithmetic_le_lem_90 K (polynomial_rings_eq_lem_934 K m₃ row) (polynomial_rings_eq_lem_1446 K (computable_eq_lem_48 K (computable_eq_lem_48 K m₂ m₃) w) hp' (coeffDef_30 K (polynomial_rings_eq_lem_96 K h_step_hyp_23270 _) (coeffDef_22 K w hj))))
  have core_arithmetic_le_lem_3670 := coeffDef_22 K m₃ hi
  have c := (K.core_arithmetic_eq_lem_20320.1 h_step_hyp_23270 _ _ (lin_indep_iff_of_mvpoly_poly_lem K h_step_hyp_23270) (absDef_12 K h_step_hyp_23270)).2.2.2.2.2 (fun b => i (σ₃ b) = j b) (IsConvexMeasureEqPred148 K core_arithmetic_le_lem_3670 hj)
  exact matrix_linear_eq_lem_6810 K (eq K b c) (matrix_linear_eq_lem_6810 K (hR _ _ abelian_heights_eq_lem_2914 _ (polynomial_rings_eq_lem_1446 K m₃ row hj)) (hR _ _ abelian_heights_eq_lem_2914 _ (polynomial_rings_eq_lem_1446 K (computable_eq_lem_48 K m₂ m₃) hp' (coeffDef_30 K core_arithmetic_le_lem_3670 hj))))
end ProjectiveVarieties.E.PolynomialRingsNs1472
