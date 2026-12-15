import Proofs.PolynomialRings.CoreArithmeticNs2980MvpolyPolyEq
set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
namespace ProjectiveVarieties.E
open MvPolynomial PolynomialRingsNs1080.MatrixLinearNs1998 SmoothHypersurfaces.EffectiveForm.PolynomialRingsNs2262
namespace CoreArithmeticNs2980

structure MatrixLinearNs2350 (Γ : CoreArithmeticNs2664) (J : Γ.α → Type) [∀ a, InjTypeclass (J a)] (N : Γ.α → ℕ) (G : ∀ a, J a → CombinatoricsGraphNs8 (N a) ℂ) (Z : Γ.α → Set ℂ) (e : Γ.α → ℕ) : Prop where
  t : SchemesCurvesNs588 Γ J
  hN : PolynomialRingsNs1072 Γ N
  hG : CombinatoricsGraphNs812 Γ G
  IsConvexMeasureExistsPred82 : MatrixLinearNs466 Γ Z
  he : PolynomialRingsNs1072 Γ e
def CoreArithmeticNs812 {N c : ℕ} {J : Type} [Fintype J] (Z : Set ℂ) (e : ℕ) (G : J → CombinatoricsGraphNs8 N ℂ) (l : Fin N) (h : (Fin c → J) × (Fin c → Fin N) → CombinatoricsGraphNs8 N ℂ) : Prop :=
  (∀ u, ArtinGaloisNs846 Z e (h u) ∧ ∀ j, IsSumExistsPred2 Z e (G ∘ u.1) (h u * G j)) ∧ ∃ k ≤ e, IsSumExistsPred2 Z e G (X l ^ k - ∑ u, h u * mvpolyPolyMvpolyDef G u.1 u.2)

variable {Γ Δ : CoreArithmeticNs2664} {σ : Δ.α → Γ.α} {J : Γ.α → Type} [∀ a, InjTypeclass (J a)] [∀ a, Fintype (J a)] {N e c n u b e' : Γ.α → ℕ} {G : ∀ a, J a → CombinatoricsGraphNs8 (N a) ℂ} {Z : Γ.α → Set ℂ}
  {f : ∀ a, CombinatoricsGraphNs8 (N a) ℂ} {l : ∀ a, Fin (N a)} (K : ArtinGaloisNs206) (P : IsMvpolyPolyEqPred120) (M : IsMvpolyPolyCoeffEqZeroPred) (D : MatrixLinearNs2350 Γ J N G Z e)
include K D in
theorem polynomial_rings_eq_lem_626 (μ : ArtinGaloisNs82 Γ Δ σ) : MatrixLinearNs2350 Δ (fun z => J (σ z)) (fun z => N (σ z)) (fun z => G (σ z)) (fun z => Z (σ z)) fun z => e (σ z) :=
  ⟨(polynomial_rings_eq_lem_72 K μ D.t :), (mvpoly_poly_eq_lem_1152 K μ D.hN :), (polynomial_rings_eq_lem_4242 K μ D.hG :), (polynomial_rings_eq_lem_236 K μ D.IsConvexMeasureExistsPred82 :), (mvpoly_poly_eq_lem_1152 K μ D.he :)⟩
include M D in
theorem polynomial_rings_eq_lem_6720 (hf : CoreArithmeticNs1462 Γ f) : PolynomialRingsNs1076 Γ fun a => IsSumExistsPred2 (Z a) (e a) (G a) (f a) := M.2.1 Γ J D.t N G D.hN D.hG Z e f D.IsConvexMeasureExistsPred82 D.he hf
include K P M D
theorem polynomial_rings_eq_lem_2938 (hf : CoreArithmeticNs1462 Γ f) : PolynomialRingsNs1076 Γ fun a => ArtinGaloisNs846 (Z a) (e a) (f a) := ((M.1 Γ _ (polynomial_rings_eq_lem_6518 K D.hN)).2 Z f e D.IsConvexMeasureExistsPred82 hf D.he).2.1
theorem polynomial_rings_exists_lem_126 (hf : CoreArithmeticNs1462 Γ f) (hb : PolynomialRingsNs1072 Γ b) : PolynomialRingsNs1076 Γ fun a => (f a).IsHomogeneous (b a) := ((M.1 Γ _ (polynomial_rings_eq_lem_6518 K D.hN)).2 Z f b D.IsConvexMeasureExistsPred82 hf hb).2.2.1
theorem polynomial_rings_exists_lem_676 (hl : PolynomialRingsNs280 Γ l) {Φ : ∀ a, CombinatoricsGraphNs8 (N a) ℂ → CombinatoricsGraphNs8 (N a) ℂ}
    (h : ∀ Δ σ, ArtinGaloisNs82 Γ Δ σ → ∀ q : ∀ z, CombinatoricsGraphNs8 (N (σ z)) ℂ, CoreArithmeticNs1462 Δ q → CoreArithmeticNs1462 Δ fun z => Φ (σ z) (q z)) :
    PolynomialRingsNs1076 Γ fun a => ∃ k ≤ e a, IsSumExistsPred2 (Z a) (e a) (G a) (Φ a (X (l a) ^ k)) :=
  polynomial_rings_exists_lem_118 K D.he (Φ := fun a k => IsSumExistsPred2 (Z a) (e a) (G a) (Φ a (X (l a) ^ k))) fun Δ σ μ k hk => by
    have D' := polynomial_rings_eq_lem_626 K D μ
    have t := polynomial_rings_eq_lem_6518 K D'.hN
    have l' := polynomial_rings_eq_lem_3682 K μ hl
    have x := mvpoly_poly_matrix_eq_lem_34 P t (polynomialRingsDef_206 P t l') hk
    have y := h Δ σ μ _ x
    have a := polynomial_rings_eq_lem_6720 M D' y
    exact a
theorem polynomial_rings_eq_lem_5496 (hc : PolynomialRingsNs1072 Γ c) (hl : PolynomialRingsNs280 Γ l) {h : ∀ a, (Fin (c a) → J a) × (Fin (c a) → Fin (N a)) → CombinatoricsGraphNs8 (N a) ℂ} (hh : CombinatoricsGraphNs812 Γ h) :
    PolynomialRingsNs1076 Γ fun a => CoreArithmeticNs812 (Z a) (e a) (G a) (l a) (h a) := by
  have t := polynomial_rings_eq_lem_6518 K D.hN
  have y := polynomial_rings_eq_lem_5946 K (polynomial_rings_iff_lem_472 K D.t hc) (polynomial_rings_iff_lem_472 K t hc)
  have a1 : PolynomialRingsNs1076 Γ fun a => ∀ v, ArtinGaloisNs846 (Z a) (e a) (h a v) ∧ ∀ j, IsSumExistsPred2 (Z a) (e a) (G a ∘ v.1) (h a v * G a j) :=
    polynomial_rings_exists_lem_342 K y (Φ := fun a v => ArtinGaloisNs846 (Z a) (e a) (h a v) ∧ ∀ j, IsSumExistsPred2 (Z a) (e a) (G a ∘ v.1) (h a v * G a j)) fun Δ σ μ v core_arithmetic_eq_lem_15176 => by
      have D' := polynomial_rings_eq_lem_626 K D μ
      have d := (polynomial_rings_iff_lem_404 K).1 core_arithmetic_eq_lem_15176
      have h₁ := primeZmodDef_38 K μ hh core_arithmetic_eq_lem_15176
      have c₁ := mvpoly_poly_eq_lem_1152 K μ hc
      have g₁ := polynomial_rings_eq_lem_898 K D'.hG d.1
      have E : MatrixLinearNs2350 Δ (fun z => Fin (c (σ z))) (fun z => N (σ z)) (fun z => G (σ z) ∘ (v z).1) (fun z => Z (σ z)) fun z => e (σ z) :=
        ⟨(polynomial_rings_eq_lem_6518 K c₁ :), D'.hN, (g₁ :), D'.IsConvexMeasureExistsPred82, D'.he⟩
      have mvpoly_poly_eq_lem_1986 := polynomial_rings_eq_lem_2938 K P M D' h₁
      have polynomial_rings_eq_lem_4406 : PolynomialRingsNs1076 Δ fun z => ∀ j, IsSumExistsPred2 (Z (σ z)) (e (σ z)) (G (σ z) ∘ (v z).1) (h (σ z) (v z) * G (σ z) j) :=
        polynomial_rings_exists_lem_342 K D'.t (Φ := fun z j => IsSumExistsPred2 (Z (σ z)) (e (σ z)) (G (σ z) ∘ (v z).1) (h (σ z) (v z) * G (σ z) j)) fun Θ θ μ' j hj => by
          have E' := polynomial_rings_eq_lem_626 K E μ'
          have t₂ := polynomial_rings_eq_lem_6518 K E'.hN
          have h₂ := polynomial_rings_eq_of_mvpoly_poly_lem_1356 K μ' h₁
          have g₂ := primeZmodDef_38 K μ' D'.hG hj
          have m := polynomial_rings_eq_lem_3876 P t₂ h₂ g₂
          have a := polynomial_rings_eq_lem_6720 M E' m
          exact a
      have a := matrix_linear_eq_lem_6810 K mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406
      exact a
  have sg : CombinatoricsGraphNs812 Γ fun a => artinGaloisDef_1548 (c a) (G a) := (P.2 Γ J D.t N G D.hN D.hG).2 c hc
  have A : CombinatoricsGraphNs812 Γ fun a (v : (Fin (c a) → J a) × (Fin (c a) → Fin (N a))) => h a v * mvpolyPolyMvpolyDef (G a) v.1 v.2 :=
    matrix_linear_eq_lem_13124 K (G := fun a (v : (Fin (c a) → J a) × (Fin (c a) → Fin (N a))) => h a v * mvpolyPolyMvpolyDef (G a) v.1 v.2) fun Δ σ μ v core_arithmetic_eq_lem_15176 => by
      have t₂ := polynomial_rings_eq_lem_72 K μ t
      have h₁ := primeZmodDef_38 K μ hh core_arithmetic_eq_lem_15176
      have i := polynomial_rings_eq_lem_7328 K (J' := fun z => J (σ z)) core_arithmetic_eq_lem_15176
      have s := primeZmodDef_38 K μ sg i
      have a := polynomial_rings_eq_lem_3876 P t₂ h₁ s
      exact a
  have s := matrix_eq_lem_98 P t y A
  have a2 := polynomial_rings_exists_lem_676 K P M D hl (Φ := fun a q => q - ∑ v, h a v * mvpolyPolyMvpolyDef (G a) v.1 v.2) fun Δ σ μ q hq => by
    have t₂ := polynomial_rings_eq_lem_72 K μ t
    have s₂ := polynomial_rings_eq_of_mvpoly_poly_lem_1356 K μ s
    have a := polynomial_rings_eq_lem_5204 P t₂ hq s₂
    exact a
  have a := matrix_linear_eq_lem_6810 K a1 a2
  exact a
theorem polynomial_rings_eq_lem_7368 (hc : PolynomialRingsNs1072 Γ c) (hl : PolynomialRingsNs280 Γ l) : PolynomialRingsNs1076 Γ fun a => ∃ h : (Fin (c a) → J a) × (Fin (c a) → Fin (N a)) → CombinatoricsGraphNs8 (N a) ℂ, CoreArithmeticNs812 (Z a) (e a) (G a) (l a) h := by
  have y := polynomial_rings_eq_lem_5946 K (polynomial_rings_iff_lem_472 K D.t hc) (polynomial_rings_iff_lem_472 K (polynomial_rings_eq_lem_6518 K D.hN) hc)
  have a := M.2.2 Γ _ y N e (fun a h => CoreArithmeticNs812 (Z a) (e a) (G a) (l a) h) D.hN D.he fun Δ σ q μ hq => by
    have D' := polynomial_rings_eq_lem_626 K D μ
    have c' := mvpoly_poly_eq_lem_1152 K μ hc
    have l' := polynomial_rings_eq_lem_3682 K μ hl
    have a := polynomial_rings_eq_lem_5496 K P M D' c' l' hq
    exact a
  exact polynomial_rings_eq_lem_78 a fun _ => exists_congr fun _ => ⟨fun h => h.2, fun h => ⟨fun v => (h.1 v).1.1, h⟩⟩

variable (hn : PolynomialRingsNs1072 Γ n) (hu : PolynomialRingsNs1072 Γ u) (matrix_linear_eq_zero_lem_1192 : PolynomialRingsNs1072 Γ e') {γ : ∀ a, Fin (N a) × (Fin (u a) → Fin (n a + 1) → Fin (N a)) → CombinatoricsGraphNs8 (N a) ℂ} (hγ : CombinatoricsGraphNs812 Γ γ)
include hn hu matrix_linear_eq_zero_lem_1192 hγ
theorem polynomial_rings_exists_lem_232 (hc : PolynomialRingsNs1072 Γ c) (hl : PolynomialRingsNs280 Γ l) : PolynomialRingsNs1076 Γ fun a => ∀ (ι : Fin (c a) → J a) κ ν l₁ l₂ S S', ∃ k ≤ e a,
    IsSumExistsPred2 (Z a) (e a) (G a) (X (l a) ^ k * rel (e' a) (fun l S => γ a (l, S)) (G a ∘ ι) κ ν l₁ l₂ S S') := by
  have t := polynomial_rings_eq_lem_6518 K D.hN
  have y₁ := polynomial_rings_eq_lem_5946 K (polynomial_rings_iff_lem_472 K D.t hc) (polynomial_rings_iff_lem_472 K t hc)
  have y₂ := polynomial_rings_iff_lem_472 K t (polynomial_rings_eq_lem_4378 hn)
  have y₃ := polynomial_rings_eq_lem_5946 K t (polynomial_rings_iff_lem_472 K y₂ hu)
  have y := polynomial_rings_eq_lem_5946 K (polynomial_rings_eq_lem_5946 K y₁ y₂) (polynomial_rings_eq_lem_5946 K y₃ y₃)
  have a := polynomial_rings_exists_lem_342 K y (Φ := fun a q => ∃ k ≤ e a, IsSumExistsPred2 (Z a) (e a) (G a)
      (X (l a) ^ k * rel (e' a) (fun l S => γ a (l, S)) (G a ∘ q.1.1.1) q.1.1.2 q.1.2 q.2.1.1 q.2.2.1 q.2.1.2 q.2.2.2)) fun Δ σ μ q hq => by
    have D' := polynomial_rings_eq_lem_626 K D μ
    have d := (polynomial_rings_iff_lem_404 K).1 hq
    have d₁ := (polynomial_rings_iff_lem_404 K).1 d.1
    have d₂ := (polynomial_rings_iff_lem_404 K).1 d.2
    have d₃ := (polynomial_rings_iff_lem_404 K).1 d₁.1
    have t' := polynomial_rings_eq_lem_72 K μ t
    have c' := mvpoly_poly_eq_lem_1152 K μ hc
    have n' := mvpoly_poly_eq_lem_1152 K μ hn
    have u' := mvpoly_poly_eq_lem_1152 K μ hu
    have e₁ := mvpoly_poly_eq_lem_1152 K μ matrix_linear_eq_zero_lem_1192
    have l' := polynomial_rings_eq_lem_3682 K μ hl
    have γ' := polynomial_rings_eq_lem_4242 K μ hγ
    have g := polynomial_rings_eq_lem_898 K D'.hG d₃.1
    have r := polynomial_rings_eq_lem_5148 K P D'.hN c' g d₃.2 n' u' e₁ γ' d₁.2 d₂.1 d₂.2
    have a := polynomial_rings_exists_lem_676 K P M D' l' (Φ := fun z p => p * rel (e' (σ z)) (fun l S => γ (σ z) (l, S)) (G (σ z) ∘ (q z).1.1.1) (q z).1.1.2 (q z).1.2
      (q z).2.1.1 (q z).2.2.1 (q z).2.1.2 (q z).2.2.2) fun Θ θ μ' p hp => by
      have t₂ := polynomial_rings_eq_lem_72 K μ' t'
      have r₂ := polynomial_rings_eq_of_mvpoly_poly_lem_1356 K μ' r
      have a := polynomial_rings_eq_lem_3876 P t₂ hp r₂
      exact a
    exact a
  exact polynomial_rings_eq_lem_78 a fun _ => ⟨fun h ι κ ν l₁ l₂ S S' => h (((ι, κ), ν), (l₁, S), (l₂, S')), fun h q => h _ _ _ _ _ _ _⟩
theorem polynomial_rings_eq_lem_6868 (hb : PolynomialRingsNs1072 Γ b) : PolynomialRingsNs1076 Γ fun a => IsSumExistsPred76 (Z a) (n a) (u a) (b a) (e a) (e' a) (G a) fun l S => γ a (l, S) := by
  have t := polynomial_rings_eq_lem_6518 K D.hN
  have y := polynomial_rings_eq_lem_5946 K t (polynomial_rings_iff_lem_472 K (polynomial_rings_iff_lem_472 K t (polynomial_rings_eq_lem_4378 hn)) hu)
  have hc := mvpoly_poly_eq_lem_2448 K D.hN (polynomial_rings_eq_lem_4378 hn)
  have hd := polynomial_rings_eq_lem_4384 K (polynomial_rings_eq_lem_4384 K matrix_linear_eq_zero_lem_1192 (polynomial_rings_eq_lem_2374 K hu (polynomial_rings_eq_lem_4378 hn))) hb
  have a1 : PolynomialRingsNs1076 Γ fun a => ∀ v, (γ a v).IsHomogeneous (e' a + u a * (n a + 1) + b a) ∧ ArtinGaloisNs846 (Z a) (e a) (γ a v) :=
    polynomial_rings_exists_lem_342 K y (Φ := fun a v => (γ a v).IsHomogeneous (e' a + u a * (n a + 1) + b a) ∧ ArtinGaloisNs846 (Z a) (e a) (γ a v)) fun Δ σ μ v core_arithmetic_eq_lem_15176 => by
      have D' := polynomial_rings_eq_lem_626 K D μ
      have g := primeZmodDef_38 K μ hγ core_arithmetic_eq_lem_15176
      have d := mvpoly_poly_eq_lem_1152 K μ hd
      have a := matrix_linear_eq_lem_6810 K (polynomial_rings_exists_lem_126 K P M D' g d) (polynomial_rings_eq_lem_2938 K P M D' g)
      exact a
  have el := mvpoly_poly_eq_lem_1774 P t D.t D.hG hγ
  have E : MatrixLinearNs2350 Γ (fun a => J a ⊕ Fin (N a) × (Fin (u a) → Fin (n a + 1) → Fin (N a))) N (fun a => Sum.elim (G a) (γ a)) Z e :=
    ⟨(matrix_linear_le_lem_2338 K D.t y :), D.hN, (el :), D.IsConvexMeasureExistsPred82, D.he⟩
  have a2 := polynomial_rings_exists_lem_342 K t (Φ := fun a l => (∃ h : (Fin (N a - (n a + 1)) → J a) × (Fin (N a - (n a + 1)) → Fin (N a)) → CombinatoricsGraphNs8 (N a) ℂ, CoreArithmeticNs812 (Z a) (e a) (G a) l h) ∧
      (∃ k ≤ e a, IsSumExistsPred2 (Z a) (e a) (Sum.elim (G a) (γ a)) (X l ^ k)) ∧ ∀ (ι : Fin (N a - (n a + 1)) → J a) κ ν l₁ l₂ S S', ∃ k ≤ e a,
        IsSumExistsPred2 (Z a) (e a) (G a) (X l ^ k * rel (e' a) (fun l S => γ a (l, S)) (G a ∘ ι) κ ν l₁ l₂ S S')) fun Δ σ μ l hl => by
    have D' := polynomial_rings_eq_lem_626 K D μ
    have E' := polynomial_rings_eq_lem_626 K E μ
    have c' := mvpoly_poly_eq_lem_1152 K μ hc
    have n' := mvpoly_poly_eq_lem_1152 K μ hn
    have u' := mvpoly_poly_eq_lem_1152 K μ hu
    have e₁ := mvpoly_poly_eq_lem_1152 K μ matrix_linear_eq_zero_lem_1192
    have γ' := polynomial_rings_eq_lem_4242 K μ hγ
    have mvpoly_poly_eq_lem_1986 := polynomial_rings_eq_lem_7368 K P M D' c' hl
    have polynomial_rings_eq_lem_4406 := polynomial_rings_exists_lem_676 K P M E' hl (Φ := fun _ p => p) fun _ _ _ _ hp => hp
    have polynomial_rings_eq_lem_3516 := polynomial_rings_exists_lem_232 K P M D' n' u' e₁ γ' c' hl
    have a := matrix_linear_eq_lem_6810 K mvpoly_poly_eq_lem_1986 (matrix_linear_eq_lem_6810 K polynomial_rings_eq_lem_4406 polynomial_rings_eq_lem_3516)
    exact a
  exact polynomial_rings_eq_lem_78 (matrix_linear_eq_lem_6810 K a1 a2) fun _ => and_congr Prod.forall Iff.rfl
end CoreArithmeticNs2980
open CoreArithmeticNs2980

theorem polynomial_rings_eq_lem_2816 : PolynomialRingsStruct382 → IsMvpolyPolyCoeffEqZeroPred → IsMvpolyPolyEqPred120 → IsPolynomialRingsExistsPred378 := by
  intro f M P Γ J _ _ t N G hN hG Z n u b e e' IsConvexMeasureExistsPred82 hn hu hb he matrix_linear_eq_zero_lem_1192
  have K := f.toArtinGaloisNs206
  have D : MatrixLinearNs2350 Γ J N G Z e := ⟨t, hN, hG, IsConvexMeasureExistsPred82, he⟩
  have y := polynomial_rings_eq_lem_5946 K (polynomial_rings_eq_lem_6518 K hN) (polynomial_rings_iff_lem_472 K (polynomial_rings_iff_lem_472 K (polynomial_rings_eq_lem_6518 K hN) (polynomial_rings_eq_lem_4378 hn)) hu)
  have a := M.2.2 Γ _ y N e (fun a γ => IsSumExistsPred76 (Z a) (n a) (u a) (b a) (e a) (e' a) (G a) fun l S => γ (l, S)) hN he fun Δ σ q μ hq => by
    have D' := polynomial_rings_eq_lem_626 K D μ
    have n' := mvpoly_poly_eq_lem_1152 K μ hn
    have u' := mvpoly_poly_eq_lem_1152 K μ hu
    have b' := mvpoly_poly_eq_lem_1152 K μ hb
    have e₁ := mvpoly_poly_eq_lem_1152 K μ matrix_linear_eq_zero_lem_1192
    have a := polynomial_rings_eq_lem_6868 K P M D' n' u' e₁ hq b'
    exact a
  exact polynomial_rings_eq_lem_78 a fun _ => ⟨fun ⟨_, h⟩ => ⟨_, h.2⟩, fun ⟨γ, h⟩ => ⟨fun v => γ v.1 v.2, fun v => (h.1 v.1 v.2).2.1, h⟩⟩

end ProjectiveVarieties.E
