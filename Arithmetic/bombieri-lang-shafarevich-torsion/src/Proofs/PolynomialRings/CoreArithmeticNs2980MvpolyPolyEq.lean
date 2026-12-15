import Proofs.PolynomialRings.EMatrixLinearNs466
import Proofs.PolynomialRings.PolynomialRingsNs2262MvpolyPolyEq
set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
namespace ProjectiveVarieties.E.CoreArithmeticNs2980
open MvPolynomial PolynomialRingsNs1080.MatrixLinearNs1998 SmoothHypersurfaces.EffectiveForm.PolynomialRingsNs2262

theorem mvpoly_poly_eq_lem_942 {V : Type} {c : ℕ} (f : MvPolynomial V ℂ) (G : Fin c → MvPolynomial V ℂ) (i : Fin (c + 1)) :
    C (if (i : ℕ) = 0 then 1 else 0) * f + ∑ j : Fin c, C (if (i : ℕ) = j + 1 then 1 else 0) * G j = (Fin.cons f G : Fin (c + 1) → MvPolynomial V ℂ) i := by
  refine Fin.cases ?_ (fun i => ?_) i
  · simp
  · simp [Fin.val_inj, apply_ite C]
theorem matrix_linear_eq_lem_7892 {V : Type} {c : ℕ} (f : MvPolynomial V ℂ) (j : V) (κ : Fin c → V) (i : Fin (c + 1)) :
    (Fin.cons (pderiv j f) fun k => pderiv (κ k) f : Fin (c + 1) → MvPolynomial V ℂ) i = pderiv ((Fin.cons j κ : Fin (c + 1) → V) i) f :=
  Fin.cases rfl (fun _ => rfl) i

variable {Γ Δ : CoreArithmeticNs2664} {σ : Δ.α → Γ.α} {J J' V : Γ.α → Type} [∀ a, InjTypeclass (J a)] [∀ a, InjTypeclass (J' a)] [∀ a, InjTypeclass (V a)] {G : ∀ a, J a → MvPolynomial (V a) ℂ}
  {f g : ∀ a, MvPolynomial (V a) ℂ} {n u c : Γ.α → ℕ} {F : Γ.α → ℂ}
section
variable (K : ArtinGaloisNs206)
include K
theorem matrix_linear_eq_lem_13124 (h : ∀ Δ σ, ArtinGaloisNs82 Γ Δ σ → ∀ i : ∀ b, J (σ b), PolynomialRingsNs280 Δ i → CoreArithmeticNs1462 Δ fun b => G (σ b) (i b)) : CombinatoricsGraphNs812 Γ G := h _ _ (polynomial_rings_eq_lem K) _ (polynomial_rings_eq_lem_7058 K)
theorem primeZmodDef_38 (m : ArtinGaloisNs82 Γ Δ σ) (h : CombinatoricsGraphNs812 Γ G) {i : ∀ b, J (σ b)} (hi : PolynomialRingsNs280 Δ i) : CoreArithmeticNs1462 Δ fun b => G (σ b) (i b) := by
  have a := polynomial_rings_eq_of_mvpoly_poly_lem_1356 K (primeDef_258 K m hi) h
  exact a
theorem polynomial_rings_eq_lem_7040 (h : CombinatoricsGraphNs812 Γ G) {i : ∀ a, J a} (hi : PolynomialRingsNs280 Γ i) : CoreArithmeticNs1462 Γ fun a => G a (i a) := primeZmodDef_38 K (polynomial_rings_eq_lem_5142 K) h hi
theorem polynomial_rings_eq_lem_4242 (m : ArtinGaloisNs82 Γ Δ σ) (h : CombinatoricsGraphNs812 Γ G) : CombinatoricsGraphNs812 Δ fun b => G (σ b) :=
  matrix_linear_eq_lem_13124 K (G := fun b => G (σ b)) fun Θ θ μ i hi => by
    have a := primeZmodDef_38 K (computable_eq_lem_48 K m μ) h hi
    exact a
theorem polynomial_rings_eq_lem_236 (m : ArtinGaloisNs82 Γ Δ σ) {Z : Γ.α → Set ℂ} (h : MatrixLinearNs466 Γ Z) : MatrixLinearNs466 Δ fun b => Z (σ b) := by
  have a := matrix_linear_le_lem_32 K m h
  exact a
theorem polynomial_rings_eq_lem_898 (h : CombinatoricsGraphNs812 Γ G) {ι : ∀ a, Fin (c a) → J a} (hι : PolynomialRingsNs280 Γ ι) : CombinatoricsGraphNs812 Γ fun a => G a ∘ ι a :=
  matrix_linear_eq_lem_13124 K (G := fun a => G a ∘ ι a) fun Δ σ μ i hi => by
    have s := polynomial_rings_eq_lem_3682 K μ hι
    have d := polynomial_rings_eq_lem_4566 K s hi
    have a := primeZmodDef_38 K μ h d
    exact a
theorem polynomial_rings_eq_lem_7328 {v : ∀ a, J a} (h : PolynomialRingsNs280 Γ v) : PolynomialRingsNs280 Γ fun a => (.inr (v a) : J' a ⊕ J a) := ((K.core_arithmetic_eq_lem_18274 Γ J J' fun _ => 0).2.2.2.2.2.2.1 v h).2.2.1
theorem polynomial_rings_eq_lem_3386 : WittSubspaceNs282 Γ fun _ => (0 : ℂ) := polynomial_rings_eq_lem_5966 (K.core_arithmetic_eq_lem_20320.2.1 Γ (fun _ => 0) (supp_coeff_eq_lem_16 (0 : ℤ))) fun _ => Int.cast_zero
theorem polynomial_rings_eq_lem_1354 (h : PolynomialRingsNs1072 Γ n) (h' : PolynomialRingsNs1072 Γ u) : WittSubspaceNs282 Γ fun a => if n a = u a then 1 else 0 :=
  (K.core_arithmetic_eq_lem_20320.1 Γ _ _ (polynomial_rings_eq_lem_4400 K) (polynomial_rings_eq_lem_3386 K)).2.2.2.2.2 (fun a => n a = u a) (polynomial_rings_eq_lem_1208 K (ι := fun _ => ℕ) h h')
theorem mvpoly_poly_eq_lem_2448 (h : PolynomialRingsNs1072 Γ n) (h' : PolynomialRingsNs1072 Γ u) : PolynomialRingsNs1072 Γ fun a => n a - u a := (K.num.1 Γ n u h h').1 _ Primrec.nat_sub
end

variable [∀ a, Fintype (V a)] [∀ a, Fintype (J a)]
section
variable (P : IsMvpolyPolyEqPred120) (t : SchemesCurvesNs588 Γ V)
include P t
theorem polynomialRingsDef_206 {i : ∀ a, V a} (h : PolynomialRingsNs280 Γ i) : CoreArithmeticNs1462 Γ fun a => (X (i a) : MvPolynomial (V a) ℂ) := (P.1 Γ V t).1 i h
theorem mvpoly_poly_eq_lem_1628 (h : WittSubspaceNs282 Γ F) : CoreArithmeticNs1462 Γ fun a => (C (F a) : MvPolynomial (V a) ℂ) := (P.1 Γ V t).2.1 F h
theorem polynomial_rings_eq_lem_2470 (h : CoreArithmeticNs1462 Γ f) (h' : CoreArithmeticNs1462 Γ g) : CoreArithmeticNs1462 Γ fun a => f a + g a := ((P.1 Γ V t).2.2.1 f g h h').1
theorem polynomial_rings_eq_lem_3876 (h : CoreArithmeticNs1462 Γ f) (h' : CoreArithmeticNs1462 Γ g) : CoreArithmeticNs1462 Γ fun a => f a * g a := ((P.1 Γ V t).2.2.1 f g h h').2.1
theorem polynomial_rings_eq_lem_5204 (h : CoreArithmeticNs1462 Γ f) (h' : CoreArithmeticNs1462 Γ g) : CoreArithmeticNs1462 Γ fun a => f a - g a := ((P.1 Γ V t).2.2.1 f g h h').2.2.1
theorem mvpoly_poly_matrix_eq_lem_34 (h : CoreArithmeticNs1462 Γ f) (h' : PolynomialRingsNs1072 Γ n) : CoreArithmeticNs1462 Γ fun a => f a ^ n a := ((P.1 Γ V t).2.2.1 f f h h).2.2.2.1 n h'
theorem matrix_det_eq_of_mvpoly_poly_lem_38 (hn : PolynomialRingsNs1072 Γ n) {A : ∀ a, Fin (n a) × Fin (n a) → MvPolynomial (V a) ℂ} (h : CombinatoricsGraphNs812 Γ A) : CoreArithmeticNs1462 Γ fun a => (Matrix.of fun i j => A a (i, j)).det :=
  (P.1 Γ V t).2.2.2.1 n A hn h
theorem matrix_eq_lem_98 (t' : SchemesCurvesNs588 Γ J) (h : CombinatoricsGraphNs812 Γ G) : CoreArithmeticNs1462 Γ fun a => ∑ j, G a j := ((P.1 Γ V t).2.2.2.2 J G t' h).1
theorem mvpoly_poly_prod_eq_lem_4 (t' : SchemesCurvesNs588 Γ J) (h : CombinatoricsGraphNs812 Γ G) : CoreArithmeticNs1462 Γ fun a => ∏ j, G a j := ((P.1 Γ V t).2.2.2.2 J G t' h).2.1
theorem mvpoly_poly_eq_lem_1774 (t' : SchemesCurvesNs588 Γ J) (h : CombinatoricsGraphNs812 Γ G) {G' : ∀ a, J' a → MvPolynomial (V a) ℂ} (h' : CombinatoricsGraphNs812 Γ G') : CombinatoricsGraphNs812 Γ fun a => Sum.elim (G a) (G' a) :=
  ((P.1 Γ V t).2.2.2.2 J G t' h).2.2.2 J' G' h'
end

variable (K : ArtinGaloisNs206) (P : IsMvpolyPolyEqPred120)
include K P
theorem tensor_liouville_eq_lem_876 (t : SchemesCurvesNs588 Γ V) (hc : PolynomialRingsNs1072 Γ c) (hf : CoreArithmeticNs1462 Γ f) {H : ∀ a, Fin (c a) → MvPolynomial (V a) ℂ} (hH : CombinatoricsGraphNs812 Γ H) {i : ∀ a, Fin (c a + 1)} (hi : PolynomialRingsNs280 Γ i) :
    CoreArithmeticNs1462 Γ fun a => (Fin.cons (f a) (H a) : Fin (c a + 1) → MvPolynomial (V a) ℂ) (i a) := by
  have i₁ : PolynomialRingsNs1072 Γ fun a => (i a).1 := (polynomial_rings_iff_lem_508 K (n := fun a => c a + 1)).1 hi
  have c₁ := polynomial_rings_eq_lem_6518 K hc
  have e₁ := polynomial_rings_eq_lem_1354 K i₁ (IsAbelianHeightsLePred24 0)
  have a1 := polynomial_rings_eq_lem_3876 P t (mvpoly_poly_eq_lem_1628 P t e₁) hf
  have a2 : CombinatoricsGraphNs812 Γ fun a (j : Fin (c a)) => C (if (i a : ℕ) = j + 1 then 1 else 0) * H a j :=
    matrix_linear_eq_lem_13124 K (G := fun a (j : Fin (c a)) => C (if (i a : ℕ) = j + 1 then 1 else 0) * H a j) fun Δ σ μ j hj => by
      have t₂ := polynomial_rings_eq_lem_72 K μ t
      have i₂ := mvpoly_poly_eq_lem_1152 K μ i₁
      have j₁ : PolynomialRingsNs1072 Δ fun b => (j b).1 := (polynomial_rings_iff_lem_508 K (n := fun b => c (σ b))).1 hj
      have e₂ := polynomial_rings_eq_lem_1354 K i₂ (polynomial_rings_eq_lem_4378 j₁)
      have h₂ := primeZmodDef_38 K μ hH hj
      have a := polynomial_rings_eq_lem_3876 P t₂ (mvpoly_poly_eq_lem_1628 P t₂ e₂) h₂
      exact a
  have a := polynomial_rings_eq_lem_2470 P t a1 (matrix_eq_lem_98 P t c₁ a2)
  exact polynomial_rings_eq_of_mvpoly_poly_lem_658 a fun b => mvpoly_poly_eq_lem_942 (f b) (H b) (i b)
theorem deriv_eq_lem_382 (t : SchemesCurvesNs588 Γ V) (hc : PolynomialRingsNs1072 Γ c) (hf : CoreArithmeticNs1462 Γ f) {j : ∀ a, V a} (hj : PolynomialRingsNs280 Γ j) {κ : ∀ a, Fin (c a) → V a} (hκ : PolynomialRingsNs280 Γ κ) {i : ∀ a, Fin (c a + 1)} (hi : PolynomialRingsNs280 Γ i) :
    CoreArithmeticNs1462 Γ fun a => pderiv ((Fin.cons (j a) (κ a) : Fin (c a + 1) → V a) (i a)) (f a) := by
  have a1 := mvpoly_poly_deriv_eq_lem_36 K t hf hj
  have a2 : CombinatoricsGraphNs812 Γ fun a (k : Fin (c a)) => pderiv (κ a k) (f a) :=
    matrix_linear_eq_lem_13124 K (G := fun a (k : Fin (c a)) => pderiv (κ a k) (f a)) fun Δ σ μ k hk => by
      have t₂ := polynomial_rings_eq_lem_72 K μ t
      have f₂ := polynomial_rings_eq_of_mvpoly_poly_lem_1356 K μ hf
      have κ₂ := polynomial_rings_eq_lem_3682 K μ hκ
      have d := polynomial_rings_eq_lem_4566 K κ₂ hk
      have a := mvpoly_poly_deriv_eq_lem_36 K t₂ f₂ d
      exact a
  have a := tensor_liouville_eq_lem_876 K P t hc a1 a2 hi
  exact polynomial_rings_eq_of_mvpoly_poly_lem_658 a fun b => matrix_linear_eq_lem_7892 (f b) (j b) (κ b) (i b)

variable {N : Γ.α → ℕ} (hN : PolynomialRingsNs1072 Γ N) (hc : PolynomialRingsNs1072 Γ c) {H : ∀ a, Fin (c a) → CombinatoricsGraphNs8 (N a) ℂ} (hH : CombinatoricsGraphNs812 Γ H) {κ : ∀ a, Fin (c a) → Fin (N a)} (hκ : PolynomialRingsNs280 Γ κ)
include hN hc hH hκ
theorem polynomial_rings_eq_lem_4552 {j s : ∀ a, Fin (N a)} (hj : PolynomialRingsNs280 Γ j) (hs : PolynomialRingsNs280 Γ s) : CoreArithmeticNs1462 Γ fun a => sum_eq_lem_1670 (H a) (κ a) (j a) (X (s a)) := by
  have t := polynomial_rings_eq_lem_6518 K hN
  have x := polynomialRingsDef_206 P t hs
  have A : CombinatoricsGraphNs812 Γ fun a (q : Fin (c a + 1) × Fin (c a + 1)) => pderiv ((Fin.cons (j a) (κ a) : Fin (c a + 1) → Fin (N a)) q.2)
      ((Fin.cons (X (s a)) (H a) : Fin (c a + 1) → CombinatoricsGraphNs8 (N a) ℂ) q.1) :=
    matrix_linear_eq_lem_13124 K (G := fun a (q : Fin (c a + 1) × Fin (c a + 1)) => pderiv ((Fin.cons (j a) (κ a) : Fin (c a + 1) → Fin (N a)) q.2)
      ((Fin.cons (X (s a)) (H a) : Fin (c a + 1) → CombinatoricsGraphNs8 (N a) ℂ) q.1)) fun Δ σ μ q hq => by
      have d := (polynomial_rings_iff_lem_404 K).1 hq
      have t₂ := polynomial_rings_eq_lem_72 K μ t
      have c₂ := mvpoly_poly_eq_lem_1152 K μ hc
      have x₂ := polynomial_rings_eq_of_mvpoly_poly_lem_1356 K μ x
      have H₂ := polynomial_rings_eq_lem_4242 K μ hH
      have j₂ := polynomial_rings_eq_lem_3682 K μ hj
      have κ₂ := polynomial_rings_eq_lem_3682 K μ hκ
      have b := tensor_liouville_eq_lem_876 K P t₂ c₂ x₂ H₂ d.1
      have a := deriv_eq_lem_382 K P t₂ c₂ b j₂ κ₂ d.2
      exact a
  have a := matrix_det_eq_of_mvpoly_poly_lem_38 P t (polynomial_rings_eq_lem_4378 hc) A
  exact a
theorem matrix_det_prod_eq_lem_38 (hn : PolynomialRingsNs1072 Γ n) (hu : PolynomialRingsNs1072 Γ u) {ν : ∀ a, Fin (n a) → Fin (N a)} (hν : PolynomialRingsNs280 Γ ν) {S : ∀ a, Fin (u a) → Fin (n a) → Fin (N a)} (hS : PolynomialRingsNs280 Γ S) :
    CoreArithmeticNs1462 Γ fun a => ∏ r, (Matrix.of fun i j => sum_eq_lem_1670 (H a) (κ a) (ν a i) (X (S a r j))).det := by
  have t := polynomial_rings_eq_lem_6518 K hN
  have A : CombinatoricsGraphNs812 Γ fun a (r : Fin (u a)) => (Matrix.of fun i j => sum_eq_lem_1670 (H a) (κ a) (ν a i) (X (S a r j))).det :=
    matrix_linear_eq_lem_13124 K (G := fun a (r : Fin (u a)) => (Matrix.of fun i j => sum_eq_lem_1670 (H a) (κ a) (ν a i) (X (S a r j))).det) fun Δ σ μ r hr => by
      have t₂ := polynomial_rings_eq_lem_72 K μ t
      have n₂ := mvpoly_poly_eq_lem_1152 K μ hn
      have S₂ := polynomial_rings_eq_lem_3682 K μ hS
      have S₃ := polynomial_rings_eq_lem_4566 K S₂ hr
      have B : CombinatoricsGraphNs812 Δ fun b (q : Fin (n (σ b)) × Fin (n (σ b))) => sum_eq_lem_1670 (H (σ b)) (κ (σ b)) (ν (σ b) q.1) (X (S (σ b) (r b) q.2)) :=
        matrix_linear_eq_lem_13124 K (G := fun b (q : Fin (n (σ b)) × Fin (n (σ b))) => sum_eq_lem_1670 (H (σ b)) (κ (σ b)) (ν (σ b) q.1) (X (S (σ b) (r b) q.2))) fun Θ θ μ' q hq => by
          have M := computable_eq_lem_48 K μ μ'
          have d := (polynomial_rings_iff_lem_404 K).1 hq
          have N₃ := mvpoly_poly_eq_lem_1152 K M hN
          have c₃ := mvpoly_poly_eq_lem_1152 K M hc
          have H₃ := polynomial_rings_eq_lem_4242 K M hH
          have κ₃ := polynomial_rings_eq_lem_3682 K M hκ
          have h_eq_hyp_5740 := polynomial_rings_eq_lem_3682 K M hν
          have S₄ := polynomial_rings_eq_lem_3682 K μ' S₃
          have j := polynomial_rings_eq_lem_4566 K h_eq_hyp_5740 d.1
          have s := polynomial_rings_eq_lem_4566 K S₄ d.2
          have a := polynomial_rings_eq_lem_4552 K P N₃ c₃ H₃ κ₃ j s
          exact a
      have a := matrix_det_eq_of_mvpoly_poly_lem_38 P t₂ n₂ B
      exact a
  have a := mvpoly_poly_prod_eq_lem_4 P t (polynomial_rings_eq_lem_6518 K hu) A
  exact a
theorem polynomial_rings_eq_lem_5148 (hn : PolynomialRingsNs1072 Γ n) (hu : PolynomialRingsNs1072 Γ u) {e : Γ.α → ℕ} (he : PolynomialRingsNs1072 Γ e) {γ : ∀ a, Fin (N a) × (Fin (u a) → Fin (n a + 1) → Fin (N a)) → CombinatoricsGraphNs8 (N a) ℂ} (hγ : CombinatoricsGraphNs812 Γ γ)
    {ν : ∀ a, Fin (n a + 1) → Fin (N a)} (hν : PolynomialRingsNs280 Γ ν) {v w : ∀ a, Fin (N a) × (Fin (u a) → Fin (n a + 1) → Fin (N a))} (core_arithmetic_eq_lem_15176 : PolynomialRingsNs280 Γ v) (hw : PolynomialRingsNs280 Γ w) :
    CoreArithmeticNs1462 Γ fun a => rel (e a) (fun l S => γ a (l, S)) (H a) (κ a) (ν a) (v a).1 (w a).1 (v a).2 (w a).2 := by
  have t := polynomial_rings_eq_lem_6518 K hN
  have n₁ := polynomial_rings_eq_lem_4378 hn
  have d := (polynomial_rings_iff_lem_404 K).1 core_arithmetic_eq_lem_15176
  have d' := (polynomial_rings_iff_lem_404 K).1 hw
  have p := matrix_det_prod_eq_lem_38 K P hN hc hH hκ n₁ hu hν d.2
  have p' := matrix_det_prod_eq_lem_38 K P hN hc hH hκ n₁ hu hν d'.2
  have x := mvpoly_poly_matrix_eq_lem_34 P t (polynomialRingsDef_206 P t d.1) he
  have x' := mvpoly_poly_matrix_eq_lem_34 P t (polynomialRingsDef_206 P t d'.1) he
  have g₁ := polynomial_rings_eq_lem_7040 K hγ core_arithmetic_eq_lem_15176
  have g₂ := polynomial_rings_eq_lem_7040 K hγ hw
  have a := polynomial_rings_eq_lem_5204 P t (polynomial_rings_eq_lem_3876 P t (polynomial_rings_eq_lem_3876 P t x' p') g₁) (polynomial_rings_eq_lem_3876 P t (polynomial_rings_eq_lem_3876 P t x p) g₂)
  exact a

end ProjectiveVarieties.E.CoreArithmeticNs2980
