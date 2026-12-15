import Proofs.PolynomialRings.PolynomialRingsNs614MatrixLinearNs1854
set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
namespace UniformPoints2.PolynomialRingsNs614
open MvPolynomial PolynomialRingsNs1080.MatrixLinearNs1998 SmoothHypersurfaces.EffectiveForm.PolynomialRingsNs2262
open SmoothHypersurfaces.EffectiveForm (IsArtinGaloisExistsPred460 WittSubspaceNs1056 WittSubspaceNs64 ComplexAnalyticNs2 CoreArithmeticNs1474 matrix_linear_eq_lem_128 matrix_linear_mem_of_mvpoly_poly_lem_134)

theorem mvpoly_poly_iff_lem {σ : Type} (A : MvPolynomial σ ℂ) : (¬ ∀ x, eval x A = 0) ↔ A ≠ 0 :=
  not_congr ⟨fun h => MvPolynomial.funext fun x => (h x).trans (map_zero _).symm, fun h x => by rw [h, map_zero]⟩

variable {Γ : CoreArithmeticNs2664} {n m C N s r u : Γ.α → ℕ} {κ : ∀ a, Fin (C a) → ℂ} {e : Γ.α → ℕ → ℂ} {ξ : ∀ a, Fin (N a) → ℂ} {η : ∀ a, Fin (s a) ⊕ Fin (r a) → ℂ}
  {f : ∀ a, Option (Fin (r a)) → ℂ} (K : PolynomialRingsNs1080.MatrixLinearNs1998.ArtinGaloisNs206)
include K
theorem polynomial_rings_lt_lem_78 (h : PolynomialRingsNs1072 Γ n) (h' : PolynomialRingsNs1072 Γ u) : PolynomialRingsNs1072 Γ fun a => (n a).pair (u a) := (K.num.1 Γ n u h h').1 Nat.pair Primrec₂.natPair
theorem polynomial_rings_lt_lem_226 (hn : PolynomialRingsNs1072 Γ n) {Φ : Γ.α → ℕ → Prop} (h : ∀ Δ σ, ArtinGaloisNs82 Γ Δ σ → ∀ i, PolynomialRingsNs1072 Δ i → PolynomialRingsNs1076 Δ fun z => Φ (σ z) (i z)) : PolynomialRingsNs1076 Γ fun a => ∀ i < n a, Φ a i := by
  refine polynomial_rings_eq_lem_78 (polynomial_rings_eq_lem_2 K (polynomial_rings_exists_lem_118 K hn (Φ := fun a i => i + 1 ≤ n a ∧ ¬ Φ a i) fun Δ σ μ i hi => ?_))
    fun _ => ⟨fun H i l => by_contra fun z => H ⟨i, l.le, l, z⟩, fun H ⟨i, _, l, z⟩ => z (H i l)⟩
  have n₁ := mvpoly_poly_eq_lem_1152 K μ hn
  have a1 := le K (polynomial_rings_eq_lem_4378 hi) n₁
  have a2 := polynomial_rings_eq_lem_2 K (h Δ σ μ i hi)
  exact (matrix_linear_eq_lem_6810 K a1 a2 :)
theorem polynomial_rings_eq_lem_4558 (he : IsPolynomialRingsEqPred490 Γ e) : IsPolynomialRingsEqPred490 Γ fun a => pre (e a) (n a) :=
  polynomial_rings_mem_lem_382 K (x := fun a => pre (e a) (n a)) fun Δ σ μ i hi => by
    have i' : PolynomialRingsNs1072 Δ fun z => (i z).1 := (polynomial_rings_iff_lem_508 K (n := fun z => n (σ z))).1 hi
    have a := polynomial_rings_eq_lem_126 K (ι := fun _ => ℕ) μ he i'
    exact a
theorem polynomial_rings_eq_lem_5782 (hC : PolynomialRingsNs1072 Γ C) (hκ : IsPolynomialRingsEqPred490 Γ κ) (he : IsPolynomialRingsEqPred490 Γ e) (hu : PolynomialRingsNs1072 Γ u) : IsPolynomialRingsEqPred490 Γ fun a => IsConvexMeasureExistsPred2 (N a) (κ a) (e a) (u a) := by
  have y := polynomial_rings_eq_lem_6518 K hC
  refine polynomial_rings_mem_lem_382 K (x := fun a => IsConvexMeasureExistsPred2 (N a) (κ a) (e a) (u a)) fun Δ σ μ j hj => ?_
  have y₁ := polynomial_rings_eq_lem_72 K μ y
  have j' : PolynomialRingsNs1072 Δ fun z => (j z).1 := (polynomial_rings_iff_lem_508 K (n := fun z => N (σ z))).1 hj
  have u₁ := mvpoly_poly_eq_lem_1152 K μ hu
  have w := polynomial_rings_lt_lem_78 K u₁ j'
  refine sum_prod_eq_lem_114 K y₁ (Φ := fun z l => κ (σ z) l * e (σ z) (((u (σ z)).pair (j z)).pair l)) fun Θ θ μ' l hl => ?_
  have M := computable_eq_lem_48 K μ μ'
  have l' : PolynomialRingsNs1072 Θ fun z => (l z).1 := (polynomial_rings_iff_lem_508 K (n := fun z => C (σ (θ z)))).1 hl
  have w₂ := mvpoly_poly_eq_lem_1152 K μ' w
  have w₃ := polynomial_rings_lt_lem_78 K w₂ l'
  have mvpoly_poly_eq_lem_1986 := polynomial_rings_eq_lem_126 K M hκ hl
  have polynomial_rings_eq_lem_4406 := polynomial_rings_eq_lem_126 K (ι := fun _ => ℕ) M he w₃
  exact (polynomial_rings_eq_lem_5404 K mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 :)
theorem polynomial_rings_eq_lem_5492 (hm : PolynomialRingsNs1072 Γ m) (hC : PolynomialRingsNs1072 Γ C) (hN : PolynomialRingsNs1072 Γ N) (hs : PolynomialRingsNs1072 Γ s) (hr : PolynomialRingsNs1072 Γ r) (hκ : IsPolynomialRingsEqPred490 Γ κ) (hξ : IsPolynomialRingsEqPred490 Γ ξ) (hη : IsPolynomialRingsEqPred490 Γ η) (hf : IsPolynomialRingsEqPred490 Γ f) :
    PolynomialRingsNs1076 Γ fun a => PolynomialRingsNs2228 (m a) (κ a) (ξ a) (η a) (f a) := by
  have core_arithmetic_lt_lem_398 := polynomial_rings_eq_lem_6518 K hC
  have coreArithmeticDef_1844 := polynomial_rings_eq_lem_6518 K hN
  have yr := polynomial_rings_eq_lem_6518 K hr
  have ye := matrix_linear_le_lem_2338 K (polynomial_rings_eq_lem_6518 K hs) yr
  have a1 := polynomial_rings_eq_lem_2 K (MatrixLinearSizeNs K (polynomial_rings_eq_lem_6170 K hf (polynomial_rings_eq_lem_7198 K (Γ := Γ) (ι := fun a => Fin (r a)))))
  have a2 := polynomial_rings_eq_lem_6124 K (matrix_linear_le_lem_2338 K core_arithmetic_lt_lem_398 yr) ye hC (linearRecurrenceDef K core_arithmetic_lt_lem_398 hκ (combinatoricsGraphDef_34 K hη)) hη
  have a3 := polynomial_rings_eq_lem_7098 K (matrix_linear_le_lem_2338 K core_arithmetic_lt_lem_398 coreArithmeticDef_1844) ye hC (linearRecurrenceDef K core_arithmetic_lt_lem_398 hκ hξ) hη
  have polynomial_rings_le_lem_1128 := polynomial_rings_eq_lem_7098 K (matrix_linear_le_lem_2338 K core_arithmetic_lt_lem_398 ye) (polynomial_rings_eq_lem_3542 K yr) hC (linearRecurrenceDef K core_arithmetic_lt_lem_398 hκ hη) hf
  have polynomial_rings_le_lem_1056 := polynomial_rings_eq_lem_78 (matrix_linear_eq_lem_6810 K a2 a3) fun _ => forall_and.symm
  have a := matrix_linear_eq_lem_6810 K (polynomial_rings_lt_lem_210 K hr) (matrix_linear_eq_lem_6810 K (polynomial_rings_lt_lem_210 K hm) (matrix_linear_eq_lem_6810 K a1 (matrix_linear_eq_lem_6810 K polynomial_rings_le_lem_1056 polynomial_rings_le_lem_1128)))
  exact a
theorem polynomial_rings_exists_lem_84 {R : ℕ → ℕ → ℕ} (hR : Primrec₂ R) (hn : PolynomialRingsNs1072 Γ n) (he : IsPolynomialRingsEqPred490 Γ e) : PolynomialRingsNs1076 Γ fun a => ∃ b ≤ n a, R (n a) b ≠ 0 ∧ CoreArithmeticNs1946 (R (n a) b - 1) b (n a) (pre (e a) (n a)) := by
  have y := polynomial_rings_eq_lem_6518 K hn
  have p := polynomial_rings_eq_lem_4558 K (n := n) he
  refine polynomial_rings_exists_lem_118 K hn fun Δ σ μ b hb => ?_
  have y₁ := polynomial_rings_eq_lem_72 K μ y
  have n₁ := mvpoly_poly_eq_lem_1152 K μ hn
  have p₁ := polynomialRingsDef_562 K μ p
  have v : PolynomialRingsNs1072 Δ fun z => R (n (σ z)) (b z) := (K.num.1 Δ _ _ n₁ hb).1 R hR
  have w : PolynomialRingsNs1072 Δ fun z => R (n (σ z)) (b z) - 1 := (K.num.1 Δ _ _ v (IsAbelianHeightsLePred24 1)).1 _ Primrec.nat_sub
  have a1 := polynomial_rings_eq_lem_2 K (polynomial_rings_eq_lem_1208 K (ι := fun _ => ℕ) v (IsAbelianHeightsLePred24 0))
  have a2 := polynomial_rings_eq_lem_5914 K y₁ w hb n₁ p₁
  exact (matrix_linear_eq_lem_6810 K a1 a2 :)
section
variable {ι : Γ.α → Type} [∀ a, InjTypeclass (ι a)] [∀ a, Fintype (ι a)] (t : SchemesCurvesNs588 Γ ι) (hn : PolynomialRingsNs1072 Γ n) {y : ∀ a, ι a → ℂ} (hy : IsPolynomialRingsEqPred490 Γ y)
include t hn hy
theorem polynomial_rings_exists_lem_508 (hr : PolynomialRingsNs1072 Γ r) (hf : IsPolynomialRingsEqPred490 Γ f) : PolynomialRingsNs1076 Γ fun a => ∃ A ≠ 0, MatrixLinearNs730 (n a) (y a) A ∧ eval (fun i => f a (some i) / f a none) A = 0 := by
  have yr := polynomial_rings_eq_lem_6518 K hr
  have d := polynomial_rings_eq_lem_6170 K hf (polynomial_rings_eq_lem_7198 K (Γ := Γ) (ι := fun a => Fin (r a)))
  have v : IsPolynomialRingsEqPred490 Γ fun a (i : Fin (r a)) => f a (some i) / f a none :=
    polynomial_rings_mem_lem_382 K (x := fun a (i : Fin (r a)) => f a (some i) / f a none) fun Δ σ μ i hi => by
      have j := polynomial_rings_eq_lem_6412 K hi
      have mvpoly_poly_eq_lem_1986 := polynomial_rings_eq_lem_126 K μ hf j
      have polynomial_rings_eq_lem_4406 := polynomial_rings_eq_lem_48 K μ d
      exact (polynomial_rings_lt_lem_16 K mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 :)
  refine polynomial_rings_eq_lem_78 (polynomial_rings_exists_of_mvpoly_poly_lem_10 K t yr hn hy (Φ := fun a A => (¬ ∀ x, eval x A = 0) ∧ eval (fun i => f a (some i) / f a none) A = 0) fun Δ σ μ A hA => ?_)
    fun _ => exists_congr fun A => ⟨fun h => ⟨(mvpoly_poly_iff_lem A).1 h.2.1, h.1, h.2.2⟩, fun h => ⟨h.2.1, (mvpoly_poly_iff_lem A).2 h.1, h.2.2⟩⟩
  have y₁ := polynomial_rings_eq_lem_72 K μ yr
  have v₁ := polynomialRingsDef_562 K μ v
  have a1 : PolynomialRingsNs1076 Δ fun z => ∀ x, eval x (A z) = 0 :=
    sum_eq_lem_680 K y₁ (Φ := fun z x => eval x (A z) = 0) fun Θ θ μ' x hx => by
      have y₂ := polynomial_rings_eq_lem_72 K μ' y₁
      have A₂ := polynomial_rings_eq_of_mvpoly_poly_lem_1356 K μ' hA
      have b := mvpolyPolyIdealDef_180 K y₂ A₂ hx
      exact (MatrixLinearSizeNs K b :)
  have a2 := MatrixLinearSizeNs K (mvpolyPolyIdealDef_180 K y₁ hA v₁)
  exact (matrix_linear_eq_lem_6810 K (polynomial_rings_eq_lem_2 K a1) a2 :)
theorem polynomial_rings_exists_lem_38 (hm : PolynomialRingsNs1072 Γ m) (hs : PolynomialRingsNs1072 Γ s) (hr : PolynomialRingsNs1072 Γ r) (hη : IsPolynomialRingsEqPred490 Γ η) (hf : IsPolynomialRingsEqPred490 Γ f) : PolynomialRingsNs1076 Γ fun a => ∃ o, PolynomialRingsNs1260 (n a) (y a) (η a) (m a) (f a o) := by
  have yo := polynomial_rings_eq_lem_3542 K (polynomial_rings_eq_lem_6518 K hr)
  refine polynomial_rings_exists_lem_34 K yo (Φ := fun a o => PolynomialRingsNs1260 (n a) (y a) (η a) (m a) (f a o)) fun Δ σ μ o ho => ?_
  have t₁ := polynomial_rings_eq_lem_72 K μ t
  have n₁ := mvpoly_poly_eq_lem_1152 K μ hn
  have m₁ := mvpoly_poly_eq_lem_1152 K μ hm
  have s₁ := mvpoly_poly_eq_lem_1152 K μ hs
  have r₁ := mvpoly_poly_eq_lem_1152 K μ hr
  have y₁ := polynomialRingsDef_562 K μ hy
  have η₁ := polynomialRingsDef_562 K μ hη
  have f₁ := polynomial_rings_eq_lem_126 K μ hf ho
  have a := polynomial_rings_eq_lem_2398 K t₁ n₁ m₁ s₁ r₁ y₁ η₁ f₁
  exact a
theorem polynomial_rings_exists_lem_362 (hC : PolynomialRingsNs1072 Γ C) (hN : PolynomialRingsNs1072 Γ N) (hκ : IsPolynomialRingsEqPred490 Γ κ) (he : IsPolynomialRingsEqPred490 Γ e) (hξ : IsPolynomialRingsEqPred490 Γ ξ) : PolynomialRingsNs1076 Γ fun a => ∃ P, MatrixLinearNs730 (n a) (y a) P ∧
    ((eval (ξ a) P = 0 ∧ ∃ i ≤ n a, eval (IsConvexMeasureExistsPred2 (N a) (κ a) (e a) i) P ≠ 0) ∨ eval (ξ a) P ≠ 0 ∧ ∀ i < (N a + 2) ^ (n a + 1), eval (IsConvexMeasureExistsPred2 (N a) (κ a) (e a) i) P = 0) := by
  have coreArithmeticDef_1844 := polynomial_rings_eq_lem_6518 K hN
  have b : PolynomialRingsNs1072 Γ fun a => (N a + 2) ^ (n a + 1) := (polynomial_rings_eq_lem_6732 K (polynomial_rings_eq_lem_4384 K hN (IsAbelianHeightsLePred24 2)) (polynomial_rings_eq_lem_4378 hn) :)
  refine polynomial_rings_exists_of_mvpoly_poly_lem_10 K t coreArithmeticDef_1844 hn hy fun Δ σ μ P hP => ?_
  have y₁ := polynomial_rings_eq_lem_72 K μ coreArithmeticDef_1844
  have n₁ := mvpoly_poly_eq_lem_1152 K μ hn
  have b₁ := mvpoly_poly_eq_lem_1152 K μ b
  have ξ₁ := polynomialRingsDef_562 K μ hξ
  have a1 := MatrixLinearSizeNs K (mvpolyPolyIdealDef_180 K y₁ hP ξ₁)
  have w : ∀ Θ θ, ArtinGaloisNs82 Δ Θ θ → ∀ i, PolynomialRingsNs1072 Θ i → PolynomialRingsNs1076 Θ fun z => eval (IsConvexMeasureExistsPred2 (N (σ (θ z))) (κ (σ (θ z))) (e (σ (θ z))) (i z)) (P (θ z)) = 0 := fun Θ θ μ' i hi => by
    have M := computable_eq_lem_48 K μ μ'
    have y₂ := polynomial_rings_eq_lem_72 K M coreArithmeticDef_1844
    have C₂ := mvpoly_poly_eq_lem_1152 K M hC
    have κ₂ := polynomialRingsDef_562 K M hκ
    have e₂ := polynomialRingsDef_562 K (ι := fun _ => ℕ) M he
    have P₂ := polynomial_rings_eq_of_mvpoly_poly_lem_1356 K μ' hP
    have x := polynomial_rings_eq_lem_5782 K (N := fun z => N (σ (θ z))) C₂ κ₂ e₂ hi
    have v := mvpolyPolyIdealDef_180 K y₂ P₂ x
    exact (MatrixLinearSizeNs K v :)
  have a2 := polynomial_rings_exists_lem_118 K n₁ (Φ := fun z i => eval (IsConvexMeasureExistsPred2 (N (σ z)) (κ (σ z)) (e (σ z)) i) (P z) ≠ 0) fun Θ θ μ' i hi => polynomial_rings_eq_lem_2 K (w Θ θ μ' i hi)
  have a3 := polynomial_rings_lt_lem_226 K b₁ (Φ := fun z i => eval (IsConvexMeasureExistsPred2 (N (σ z)) (κ (σ z)) (e (σ z)) i) (P z) = 0) w
  have a := polynomial_rings_iff_lem_22 K (matrix_linear_eq_lem_6810 K a1 a2) (matrix_linear_eq_lem_6810 K (polynomial_rings_eq_lem_2 K a1) a3)
  exact a
end
end UniformPoints2.PolynomialRingsNs614

open SmoothHypersurfaces.EffectiveForm.PolynomialRingsNs2262 UniformPoints2.PolynomialRingsNs614 in
theorem UniformPoints2.PolynomialRingsNs614.polynomial_rings_eq_lem_5006 (matrix_linear_eq_lem_7804 : PolynomialRingsNs1080.MatrixLinearNs1998.ArtinGaloisNs206) : UniformPoints2.IsPolynomialRingsEqPred792 := by
  intro Γ R n m C N s r κ e ξ η f hR hn hm hC hN hs hr hκ he hξ hη hf
  have core_arithmetic_lt_lem_398 := polynomial_rings_eq_lem_6518 matrix_linear_eq_lem_7804 hC
  have t := matrix_linear_le_lem_2338 matrix_linear_eq_lem_7804 core_arithmetic_lt_lem_398 (polynomial_rings_eq_lem_6518 matrix_linear_eq_lem_7804 hn)
  have y := linearRecurrenceDef matrix_linear_eq_lem_7804 core_arithmetic_lt_lem_398 hκ (polynomial_rings_eq_lem_4558 matrix_linear_eq_lem_7804 (n := n) he)
  have a0 := polynomial_rings_eq_lem_5492 matrix_linear_eq_lem_7804 hm hC hN hs hr hκ hξ hη hf
  have a1 := polynomial_rings_exists_lem_508 matrix_linear_eq_lem_7804 t hn y hr hf
  have a2 := polynomial_rings_exists_lem_38 matrix_linear_eq_lem_7804 t hn y hm hs hr hη hf
  have a3 := polynomial_rings_exists_lem_362 matrix_linear_eq_lem_7804 t hn y hC hN hκ he hξ
  have polynomial_rings_le_lem_1128 := polynomial_rings_exists_lem_84 matrix_linear_eq_lem_7804 hR hn he
  have a := IsSubmoduleAbsExistsPred2 matrix_linear_eq_lem_7804 a0 (polynomial_rings_iff_lem_22 matrix_linear_eq_lem_7804 a1 (polynomial_rings_iff_lem_22 matrix_linear_eq_lem_7804 a2 (polynomial_rings_iff_lem_22 matrix_linear_eq_lem_7804 a3 polynomial_rings_le_lem_1128)))
  exact a
