import Proofs.PolynomialRings.PolynomialRingsNs614ArtinGaloisNs94
set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
namespace UniformPoints2.PolynomialRingsNs614
open MvPolynomial PolynomialRingsNs1080.MatrixLinearNs1998 SmoothHypersurfaces.EffectiveForm.PolynomialRingsNs2262
open SmoothHypersurfaces.EffectiveForm (IsArtinGaloisExistsPred460 WittSubspaceNs1056 WittSubspaceNs64 ComplexAnalyticNs2 CoreArithmeticNs1474 matrix_linear_eq_lem_128 matrix_linear_mem_of_mvpoly_poly_lem_134)

section IsCombinatoricsGraphIffPred16
variable {ι : Type} [Fintype ι] {s r : ℕ} (n : ℕ) (y : ι → ℂ) (η : Fin s ⊕ Fin r → ℂ) (m : ℕ) (f : ℂ) (a : Fin n → ℂ) (η' q : Option (Fin r) → ℂ)
def MatrixLinearNs1854 (A B : MvPolynomial (Option (Fin r)) ℂ) (i : Fin r) (v : Fin r → Fin r → ℂ) : Prop := q (some i) = 0 ∧
  (∀ j, ∃ v', ComplexAnalyticNs2 n (Sum.elim a (η' ∘ some)) (η (.inr j)) (Sum.elim v' (v · j))) ∧ eval η' B = η' (some i) * eval η' A * f * (Matrix.of v).det ^ m
def BinaryPolynomial : Prop := (∀ l, WittSubspaceNs1056 n y (a l)) ∧ (∀ o, WittSubspaceNs1056 n y (q o)) ∧ (∀ o, IsArtinGaloisExistsPred460 n (Sum.elim a η) (η' o)) ∧ (∀ o, IsArtinGaloisExistsPred460 n (Sum.elim a η') (η o)) ∧
  (∃ χ, MatrixLinearNs730 n y χ ∧ Irreducible χ ∧ eval η' χ = 0 ∧ eval q χ = 0 ∧ eval q (pderiv none χ) ≠ 0) ∧
  ∃ A, MatrixLinearNs730 n y A ∧ ∃ B, MatrixLinearNs730 n y B ∧ eval q B ≠ 0 ∧ ∃ i v, MatrixLinearNs1854 n η m f a η' q A B i v
theorem polynomial_rings_iff_lem_96 : (∃ a η' q, BinaryPolynomial n y η m f a η' q) ↔ PolynomialRingsNs1260 n y η m f :=
  exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
    ⟨fun ⟨h1, h2, h3, h4, ⟨χ, c1, c2, matrix_linear_eq_lem_12938, combinatoricsGraphDef_634, combinatoricsGraphDef_290⟩, A, coreArithmeticDef_2748, B, artinGaloisDef_92, h5, i, v, core_arithmetic_eq_lem_23628⟩ => ⟨χ, A, B, i, v, h1, fun o => ⟨h2 o, h3 o⟩, h4, c1, coreArithmeticDef_2748, artinGaloisDef_92, c2, matrix_linear_eq_lem_12938, combinatoricsGraphDef_634, combinatoricsGraphDef_290, h5, core_arithmetic_eq_lem_23628⟩,
      fun ⟨χ, A, B, i, v, h1, h2, h4, c1, coreArithmeticDef_2748, artinGaloisDef_92, c2, matrix_linear_eq_lem_12938, combinatoricsGraphDef_634, combinatoricsGraphDef_290, h5, core_arithmetic_eq_lem_23628⟩ =>
        ⟨h1, fun o => (h2 o).1, fun o => (h2 o).2, h4, ⟨χ, c1, c2, matrix_linear_eq_lem_12938, combinatoricsGraphDef_634, combinatoricsGraphDef_290⟩, A, coreArithmeticDef_2748, B, artinGaloisDef_92, h5, i, v, core_arithmetic_eq_lem_23628⟩⟩
end IsCombinatoricsGraphIffPred16

structure PolynomialRingsNs1632 (Γ : CoreArithmeticNs2664) (n m s r : Γ.α → ℕ) (η : ∀ a, Fin (s a) ⊕ Fin (r a) → ℂ) (f : Γ.α → ℂ) (c : ∀ a, Fin (n a) → ℂ) (η' q : ∀ a, Option (Fin (r a)) → ℂ) : Prop where
  hn : PolynomialRingsNs1072 Γ n
  hm : PolynomialRingsNs1072 Γ m
  hs : PolynomialRingsNs1072 Γ s
  hr : PolynomialRingsNs1072 Γ r
  hη : IsPolynomialRingsEqPred490 Γ η
  hf : WittSubspaceNs282 Γ f
  hc : IsPolynomialRingsEqPred490 Γ c
  val_fld_128 : IsPolynomialRingsEqPred490 Γ η'
  hq : IsPolynomialRingsEqPred490 Γ q

variable {Γ : CoreArithmeticNs2664} {ι κ : Γ.α → Type} [∀ a, InjTypeclass (ι a)] [∀ a, InjTypeclass (κ a)] [∀ a, Fintype (ι a)] [∀ a, Fintype (κ a)] {n m s r : Γ.α → ℕ} {y : ∀ a, ι a → ℂ}
  {η : ∀ a, Fin (s a) ⊕ Fin (r a) → ℂ} {f : Γ.α → ℂ} {c : ∀ a, Fin (n a) → ℂ} {η' q : ∀ a, Option (Fin (r a)) → ℂ} (K : PolynomialRingsNs1080.MatrixLinearNs1998.ArtinGaloisNs206)
include K
theorem polynomial_rings_exists_of_mvpoly_poly_lem_10 (t : SchemesCurvesNs588 Γ ι) (t' : SchemesCurvesNs588 Γ κ) (hn : PolynomialRingsNs1072 Γ n) (hy : IsPolynomialRingsEqPred490 Γ y) {Φ : ∀ a, MvPolynomial (κ a) ℂ → Prop}
    (h : ∀ Δ σ, ArtinGaloisNs82 Γ Δ σ → ∀ P : ∀ z, MvPolynomial (κ (σ z)) ℂ, CoreArithmeticNs1462 Δ P → PolynomialRingsNs1076 Δ fun z => Φ (σ z) (P z)) : PolynomialRingsNs1076 Γ fun a => ∃ P, MatrixLinearNs730 (n a) (y a) P ∧ Φ a P := by
  have w := polynomial_rings_iff_lem_472 K (polynomial_rings_eq_lem_3542 K t') hn
  refine polynomial_rings_eq_lem_78 (artin_galois_iff_of_mvpoly_poly_lem_62 K w (Φ := fun a x => (∀ l, WittSubspaceNs1056 (n a) (y a) (x l)) ∧ Φ a (mvpolyPolySumDef_2 x)) fun Δ σ μ x hx => ?_)
    fun _ => ⟨fun ⟨x, h1, h2⟩ => ⟨_, ⟨x, h1, rfl⟩, h2⟩, fun ⟨_, ⟨x, h1, e⟩, h2⟩ => ⟨x, h1, e ▸ h2⟩⟩
  have t₁ := polynomial_rings_eq_lem_72 K μ t
  have t₂ := polynomial_rings_eq_lem_72 K μ t'
  have w₁ := polynomial_rings_eq_lem_72 K μ w
  have n₁ := mvpoly_poly_eq_lem_1152 K μ hn
  have y₁ := polynomialRingsDef_562 K μ hy
  have a1 := polynomial_rings_eq_lem_6124 K t₁ w₁ n₁ y₁ hx
  have p := polynomial_rings_eq_lem_680 K t₂ n₁ hx
  have a2 := h Δ σ μ _ p
  exact (matrix_linear_eq_lem_6810 K a1 a2 :)

variable (D : PolynomialRingsNs1632 Γ n m s r η f c η' q)
include D
theorem polynomial_rings_eq_lem_2176 {Δ : CoreArithmeticNs2664} {σ : Δ.α → Γ.α} (μ : ArtinGaloisNs82 Γ Δ σ) : PolynomialRingsNs1632 Δ (fun z => n (σ z)) (fun z => m (σ z)) (fun z => s (σ z)) (fun z => r (σ z)) (fun z => η (σ z))
    (fun z => f (σ z)) (fun z => c (σ z)) (fun z => η' (σ z)) fun z => q (σ z) :=
  ⟨(mvpoly_poly_eq_lem_1152 K μ D.hn :), (mvpoly_poly_eq_lem_1152 K μ D.hm :), (mvpoly_poly_eq_lem_1152 K μ D.hs :), (mvpoly_poly_eq_lem_1152 K μ D.hr :), (polynomialRingsDef_562 K μ D.hη :), (polynomial_rings_eq_lem_48 K μ D.hf :), (polynomialRingsDef_562 K μ D.hc :), (polynomialRingsDef_562 K μ D.val_fld_128 :), (polynomialRingsDef_562 K μ D.hq :)⟩
theorem polynomial_rings_eq_of_mvpoly_poly_lem_1302 {A B : ∀ a, MvPolynomial (Option (Fin (r a))) ℂ} (hA : CoreArithmeticNs1462 Γ A) (hB : CoreArithmeticNs1462 Γ B) {i : ∀ a, Fin (r a)} (hi : PolynomialRingsNs280 Γ i) {v : ∀ a, Fin (r a) → Fin (r a) → ℂ} (core_arithmetic_eq_lem_15176 : CombinatoricsGraphNs978 Γ v) :
    PolynomialRingsNs1076 Γ fun a => MatrixLinearNs1854 (n a) (η a) (m a) (f a) (c a) (η' a) (q a) (A a) (B a) (i a) (v a) := by
  have yr := polynomial_rings_eq_lem_6518 K D.hr
  have matrix_linear_eq_lem_762 := polynomial_rings_eq_lem_6518 K D.hn
  have yo := polynomial_rings_eq_lem_3542 K yr
  have artinGaloisDef_1116 := matrix_linear_le_lem_2338 K matrix_linear_eq_lem_762 yr
  have sum_eq_lem_636 := polynomial_rings_eq_lem_6412 K hi
  have a1 := MatrixLinearSizeNs K (polynomial_rings_eq_lem_6170 K D.hq sum_eq_lem_636)
  have z := linearRecurrenceDef K matrix_linear_eq_lem_762 D.hc (polynomial_rings_eq_lem_2710 K D.val_fld_128)
  have e := combinatoricsGraphDef_34 K D.hη
  have hv' : IsPolynomialRingsEqPred490 Γ fun a (p : Fin (r a) × Fin (r a)) => v a p.1 p.2 := core_arithmetic_eq_lem_15176
  have a2 : PolynomialRingsNs1076 Γ fun a => ∀ j, ∃ v', ComplexAnalyticNs2 (n a) (Sum.elim (c a) (η' a ∘ some)) (η a (.inr j)) (Sum.elim v' (v a · j)) :=
    polynomial_rings_exists_lem_342 K yr (Φ := fun a j => ∃ v', ComplexAnalyticNs2 (n a) (Sum.elim (c a) (η' a ∘ some)) (η a (.inr j)) (Sum.elim v' (v a · j))) fun Δ σ μ j hj => by
      have n₁ := polynomial_rings_eq_lem_72 K μ matrix_linear_eq_lem_762
      refine artin_galois_iff_of_mvpoly_poly_lem_62 K n₁ (Φ := fun w v' => ComplexAnalyticNs2 (n (σ w)) (Sum.elim (c (σ w)) (η' (σ w) ∘ some)) (η (σ w) (.inr (j w))) (Sum.elim v' (v (σ w) · (j w)))) fun Θ θ μ' v' hx => ?_
      have M := computable_eq_lem_48 K μ μ'
      have s₂ := polynomial_rings_eq_lem_72 K M artinGaloisDef_1116
      have y₂ := polynomial_rings_eq_lem_72 K M matrix_linear_eq_lem_762
      have n₂ := mvpoly_poly_eq_lem_1152 K M D.hn
      have z₂ := polynomialRingsDef_562 K M z
      have j₂ := polynomial_rings_eq_lem_3682 K μ' hj
      have e₂ := polynomial_rings_eq_lem_126 K M e j₂
      have v₂ := polynomialRingsDef_562 K M hv'
      have v₃ := polynomial_rings_eq_lem_1906 K v₂ j₂
      have h_eq_hyp_874 := linearRecurrenceDef K y₂ hx v₃
      have a := polynomial_rings_eq_lem_5422 K s₂ n₂ z₂ e₂ h_eq_hyp_874
      exact a
  have d := (SmoothHypersurfaces.EffectiveForm.det_eq_lem_332 K).2.2.2 Γ r (fun a p => v a p.1 p.2) D.hr hv'
  have a3 := polynomial_rings_eq_lem_3544 K (mvpolyPolyIdealDef_180 K yo hB D.val_fld_128) (polynomial_rings_eq_lem_5404 K (polynomial_rings_eq_lem_5404 K (polynomial_rings_eq_lem_5404 K (polynomial_rings_eq_lem_6170 K D.val_fld_128 sum_eq_lem_636) (mvpolyPolyIdealDef_180 K yo hA D.val_fld_128)) D.hf) (polynomial_rings_eq_lem_6250 K d D.hm))
  have a := matrix_linear_eq_lem_6810 K a1 (matrix_linear_eq_lem_6810 K a2 a3)
  exact a
theorem polynomial_rings_exists_of_mvpoly_poly_lem_88 {A B : ∀ a, MvPolynomial (Option (Fin (r a))) ℂ} (hA : CoreArithmeticNs1462 Γ A) (hB : CoreArithmeticNs1462 Γ B) :
    PolynomialRingsNs1076 Γ fun a => ∃ i v, MatrixLinearNs1854 (n a) (η a) (m a) (f a) (c a) (η' a) (q a) (A a) (B a) i v := by
  have yr := polynomial_rings_eq_lem_6518 K D.hr
  refine polynomial_rings_exists_lem_34 K yr fun Δ σ μ i hi => ?_
  have y₁ := polynomial_rings_eq_lem_72 K μ yr
  refine polynomial_rings_exists_lem_846 K y₁ y₁ fun Θ θ μ' v core_arithmetic_eq_lem_15176 => ?_
  have M := computable_eq_lem_48 K μ μ'
  have D' := polynomial_rings_eq_lem_2176 K D M
  have A' := polynomial_rings_eq_of_mvpoly_poly_lem_1356 K M hA
  have B' := polynomial_rings_eq_of_mvpoly_poly_lem_1356 K M hB
  have i' := polynomial_rings_eq_lem_3682 K μ' hi
  have a := polynomial_rings_eq_of_mvpoly_poly_lem_1302 K D' A' B' i' core_arithmetic_eq_lem_15176
  exact a
theorem polynomial_rings_eq_lem_1078 (t : SchemesCurvesNs588 Γ ι) (hy : IsPolynomialRingsEqPred490 Γ y) : PolynomialRingsNs1076 Γ fun a => BinaryPolynomial (n a) (y a) (η a) (m a) (f a) (c a) (η' a) (q a) := by
  have yr := polynomial_rings_eq_lem_6518 K D.hr
  have matrix_linear_eq_lem_762 := polynomial_rings_eq_lem_6518 K D.hn
  have yo := polynomial_rings_eq_lem_3542 K yr
  have ye := matrix_linear_le_lem_2338 K (polynomial_rings_eq_lem_6518 K D.hs) yr
  have a1 := polynomial_rings_eq_lem_6124 K t matrix_linear_eq_lem_762 D.hn hy D.hc
  have a2 := polynomial_rings_eq_lem_6124 K t yo D.hn hy D.hq
  have a3 := polynomial_rings_eq_lem_7098 K (matrix_linear_le_lem_2338 K matrix_linear_eq_lem_762 ye) yo D.hn (linearRecurrenceDef K matrix_linear_eq_lem_762 D.hc D.hη) D.val_fld_128
  have polynomial_rings_le_lem_1128 := polynomial_rings_eq_lem_7098 K (matrix_linear_le_lem_2338 K matrix_linear_eq_lem_762 yo) ye D.hn (linearRecurrenceDef K matrix_linear_eq_lem_762 D.hc D.val_fld_128) D.hη
  have polynomial_rings_le_lem_1056 := polynomial_rings_exists_of_mvpoly_poly_lem_10 K t yo D.hn hy (Φ := fun a χ => Irreducible χ ∧ eval (η' a) χ = 0 ∧ eval (q a) χ = 0 ∧ eval (q a) (pderiv none χ) ≠ 0) fun Δ σ μ χ hχ => by
    have D' := polynomial_rings_eq_lem_2176 K D μ
    have o := polynomial_rings_eq_lem_72 K μ yo
    have mvpoly_poly_eq_lem_1986 := ((K.matrix_linear_eq_of_mvpoly_poly_lem_274 Δ _ o).2 χ hχ).2.2
    have polynomial_rings_eq_lem_4406 := MatrixLinearSizeNs K (mvpolyPolyIdealDef_180 K o hχ D'.val_fld_128)
    have polynomial_rings_eq_lem_3516 := MatrixLinearSizeNs K (mvpolyPolyIdealDef_180 K o hχ D'.hq)
    have d := mvpoly_poly_deriv_eq_lem_36 K o hχ (polynomial_rings_eq_lem_7198 K (Γ := Δ) (ι := fun z => Fin (r (σ z))))
    have polynomial_rings_exists_lem_690 := polynomial_rings_eq_lem_2 K (MatrixLinearSizeNs K (mvpolyPolyIdealDef_180 K o d D'.hq))
    have a := matrix_linear_eq_lem_6810 K mvpoly_poly_eq_lem_1986 (matrix_linear_eq_lem_6810 K polynomial_rings_eq_lem_4406 (matrix_linear_eq_lem_6810 K polynomial_rings_eq_lem_3516 polynomial_rings_exists_lem_690))
    exact a
  have polynomial_rings_exists_lem_148 := polynomial_rings_exists_of_mvpoly_poly_lem_10 K t yo D.hn hy (Φ := fun a A => ∃ B, MatrixLinearNs730 (n a) (y a) B ∧ eval (q a) B ≠ 0 ∧ ∃ i v, MatrixLinearNs1854 (n a) (η a) (m a) (f a) (c a) (η' a) (q a) A B i v) fun Δ σ μ A hA => by
    have t₁ := polynomial_rings_eq_lem_72 K μ t
    have o₁ := polynomial_rings_eq_lem_72 K μ yo
    have n₁ := mvpoly_poly_eq_lem_1152 K μ D.hn
    have y₁ := polynomialRingsDef_562 K μ hy
    have a := polynomial_rings_exists_of_mvpoly_poly_lem_10 K t₁ o₁ n₁ y₁ (Φ := fun z B => eval (q (σ z)) B ≠ 0 ∧
      ∃ i v, MatrixLinearNs1854 (n (σ z)) (η (σ z)) (m (σ z)) (f (σ z)) (c (σ z)) (η' (σ z)) (q (σ z)) (A z) B i v) fun Θ θ μ' B hB => by
      have M := computable_eq_lem_48 K μ μ'
      have D' := polynomial_rings_eq_lem_2176 K D M
      have o := polynomial_rings_eq_lem_72 K M yo
      have A' := polynomial_rings_eq_of_mvpoly_poly_lem_1356 K μ' hA
      have mvpoly_poly_eq_lem_1986 := polynomial_rings_eq_lem_2 K (MatrixLinearSizeNs K (mvpolyPolyIdealDef_180 K o hB D'.hq))
      have polynomial_rings_eq_lem_4406 := polynomial_rings_exists_of_mvpoly_poly_lem_88 K D' A' hB
      have a := matrix_linear_eq_lem_6810 K mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406
      exact a
    exact a
  have a := matrix_linear_eq_lem_6810 K a1 (matrix_linear_eq_lem_6810 K a2 (matrix_linear_eq_lem_6810 K a3 (matrix_linear_eq_lem_6810 K polynomial_rings_le_lem_1128 (matrix_linear_eq_lem_6810 K polynomial_rings_le_lem_1056 polynomial_rings_exists_lem_148))))
  exact a
omit D in
theorem polynomial_rings_eq_lem_2398 (t : SchemesCurvesNs588 Γ ι) (hn : PolynomialRingsNs1072 Γ n) (hm : PolynomialRingsNs1072 Γ m) (hs : PolynomialRingsNs1072 Γ s) (hr : PolynomialRingsNs1072 Γ r) (hy : IsPolynomialRingsEqPred490 Γ y) (hη : IsPolynomialRingsEqPred490 Γ η) (hf : WittSubspaceNs282 Γ f) :
    PolynomialRingsNs1076 Γ fun a => PolynomialRingsNs1260 (n a) (y a) (η a) (m a) (f a) := by
  have matrix_linear_eq_lem_762 := polynomial_rings_eq_lem_6518 K hn
  have yo := polynomial_rings_eq_lem_3542 K (polynomial_rings_eq_lem_6518 K hr)
  refine polynomial_rings_eq_lem_78 ?_ fun a => polynomial_rings_iff_lem_96 (n a) (y a) (η a) (m a) (f a)
  refine artin_galois_iff_of_mvpoly_poly_lem_62 K matrix_linear_eq_lem_762 fun Δ₁ σ₁ m₁ c hc => ?_
  have o₁ := polynomial_rings_eq_lem_72 K m₁ yo
  refine artin_galois_iff_of_mvpoly_poly_lem_62 K o₁ fun Δ₂ σ₂ m₂ η' val_fld_128 => ?_
  have o₂ := polynomial_rings_eq_lem_72 K m₂ o₁
  refine artin_galois_iff_of_mvpoly_poly_lem_62 K o₂ fun Δ σ m₃ q hq => ?_
  have M₂ := computable_eq_lem_48 K m₂ m₃
  have M := computable_eq_lem_48 K m₁ M₂
  have t' := polynomial_rings_eq_lem_72 K M t
  have y' := polynomialRingsDef_562 K M hy
  have D : PolynomialRingsNs1632 Δ (fun z => n (σ₁ (σ₂ (σ z)))) (fun z => m (σ₁ (σ₂ (σ z)))) (fun z => s (σ₁ (σ₂ (σ z)))) (fun z => r (σ₁ (σ₂ (σ z)))) (fun z => η (σ₁ (σ₂ (σ z))))
      (fun z => f (σ₁ (σ₂ (σ z)))) (fun z => c (σ₂ (σ z))) (fun z => η' (σ z)) q :=
    ⟨(mvpoly_poly_eq_lem_1152 K M hn :), (mvpoly_poly_eq_lem_1152 K M hm :), (mvpoly_poly_eq_lem_1152 K M hs :), (mvpoly_poly_eq_lem_1152 K M hr :), (polynomialRingsDef_562 K M hη :), (polynomial_rings_eq_lem_48 K M hf :), (polynomialRingsDef_562 K M₂ hc :), (polynomialRingsDef_562 K m₃ val_fld_128 :), hq⟩
  have a := polynomial_rings_eq_lem_1078 K D t' y'
  exact a
end UniformPoints2.PolynomialRingsNs614

theorem UniformPoints2.PolynomialRingsNs614.polynomial_rings_eq_lem_6466 (matrix_linear_eq_lem_7804 : PolynomialRingsNs1080.MatrixLinearNs1998.ArtinGaloisNs206) : UniformPoints2.IsPolynomialRingsEqPred624 := fun _ _ _ _ t _ _ _ _ _ _ _ hn hm hs hr hy hη hf => UniformPoints2.PolynomialRingsNs614.polynomial_rings_eq_lem_2398 matrix_linear_eq_lem_7804 t hn hm hs hr hy hη hf
