import Proofs.PolynomialRings.PolynomialRingsNs2192AbelianHeightsLe

set_option autoImplicit false
noncomputable section
namespace ProjectiveVarieties.E.PolynomialRingsNs692
open MvPolynomial PolynomialRingsNs1080 PolynomialRingsNs1080.MatrixLinearNs1998 PolynomialRingsNs1080.PolynomialRingsNs918 SmoothHypersurfaces.EffectiveForm.PolynomialRingsNs2192

variable (K : ArtinGaloisNs206) {Γ Δ : CoreArithmeticNs2664} {σ : Δ.α → Γ.α} {J V : Γ.α → Type} [∀ a, InjTypeclass (J a)] [∀ a, InjTypeclass (V a)] {G : ∀ a, J a → MvPolynomial (V a) ℂ}
  {e : Γ.α → ℕ} {x y : ∀ a, V a → ℂ} {S : ∀ a, Set (V a → ℂ)}
include K
theorem polynomialRingsDef_1072 (m : ArtinGaloisNs82 Γ Δ σ) (h : CoreArithmeticNs1462 (Γ.primeDef_258 J) fun z => G z.1 z.2) {j : ∀ b, J (σ b)} (hj : PolynomialRingsNs280 Δ j) : CoreArithmeticNs1462 Δ fun b => G (σ b) (j b) :=
  (polynomial_rings_eq_lem_3520 K (((K.mor Γ J).2.2.2.2.2 Δ σ m).2.1 j hj) h :)
theorem polynomial_rings_eq_lem_2434 (h : CoreArithmeticNs1462 (Γ.primeDef_258 J) fun z => G z.1 z.2) {j : ∀ a, J a} (hj : PolynomialRingsNs280 Γ j) : CoreArithmeticNs1462 Γ fun a => G a (j a) := (polynomialRingsDef_1072 K (K.mor Γ J).1 h hj :)
theorem mvpoly_poly_eq_lem_222 (m : ArtinGaloisNs82 Γ Δ σ) (h : CoreArithmeticNs1462 (Γ.primeDef_258 J) fun z => G z.1 z.2) : CoreArithmeticNs1462 (Δ.primeDef_258 fun b => J (σ b)) fun z => G (σ z.1) z.2 :=
  (polynomialRingsDef_1072 K (computable_eq_lem_48 K m (polynomial_rings_eq_lem_68 K Δ fun b => J (σ b))) h (polynomial_rings_eq_lem_96 K Δ fun b => J (σ b)) :)
theorem IsCoreArithmeticExistsPred526 (h : CoreArithmeticNs1462 (Γ.primeDef_258 J) fun z => G z.1 z.2) {ι : ∀ a, Fin (e a) → J a} (hι : PolynomialRingsNs280 Γ ι) : CoreArithmeticNs1462 (Γ.primeDef_258 fun a => Fin (e a)) fun z => (G z.1 ∘ ι z.1) z.2 :=
  (polynomialRingsDef_1072 K (polynomial_rings_eq_lem_68 K Γ fun a => Fin (e a)) h (complexAnalyticDef_4 K (coeffDef_22 K (polynomial_rings_eq_lem_68 K Γ fun a => Fin (e a)) hι) (polynomial_rings_eq_lem_96 K Γ fun a => Fin (e a))) :)
theorem derivDef_48 {v : ∀ a, V a} (h : PolynomialRingsNs280 Γ v) : PolynomialRingsNs280 Γ fun a => (.inr (v a) : J a ⊕ V a) := ((K.core_arithmetic_eq_lem_18274 Γ V J fun _ => 0).2.2.2.2.2.2.1 v h).2.2.1
theorem mvpoly_poly_abs_mem_lem_22 (Γ : CoreArithmeticNs2664) : AbelianHeightsNs16 Γ fun _ => {u : Unit → ℂ | u () ∈ (Set.univ : Set ℂ)} := polynomial_rings_eq_lem_78 (eq K (absDef_12 K _) (absDef_12 K _)) fun _ => ⟨fun _ => rfl, fun _ => trivial⟩
theorem matrix_linear_eq_lem_3254 (he : PolynomialRingsNs1072 Γ e) (hx : IsPolynomialRingsEqPred490 Γ x) : CoreArithmeticNs1462 (Γ.primeDef_258 fun a => Fin (e a) → V a) fun z => ∏ i, (X (z.2 i) - C (x z.1 (z.2 i)) : MvPolynomial (V z.1) ℂ) := by
  have m := polynomial_rings_eq_lem_68 K Γ fun a => Fin (e a) → V a
  refine ⟨⟨_, mvpoly_poly_eq_lem_1152 K m he, fun z => (totalDegree_finsetProd _ _).trans ((Finset.sum_le_card_nsmul _ _ 1 fun i _ =>
    (totalDegree_sub _ _).trans (max_le (totalDegree_X _).le ((totalDegree_C _).trans_le zero_le_one))).trans (by simp))⟩, ?_⟩
  have m1 := IsMvpolyPolyLtPred22 K (Γ.primeDef_258 fun a => Fin (e a) → V a) fun z => V z.1
  have log_sum_prod_exists_lem := polynomial_rings_eq_lem_68 K ((Γ.primeDef_258 fun a => Fin (e a) → V a).polynomialRingsDef_562 fun z => V z.1) fun z => Fin (e z.1.1)
  have d := complexAnalyticDef_4 K (coeffDef_22 K (computable_eq_lem_48 K m1 log_sum_prod_exists_lem) (polynomial_rings_eq_lem_96 K Γ fun a => Fin (e a) → V a)) (polynomial_rings_eq_lem_96 K ((Γ.primeDef_258 fun a => Fin (e a) → V a).polynomialRingsDef_562 fun z => V z.1) fun z => Fin (e z.1.1))
  have s := mvpoly_poly_ideal_mem_lem_34 K (polynomial_rings_eq_lem_1446 K log_sum_prod_exists_lem (artin_galois_eq_zero_lem K (Γ.primeDef_258 fun a => Fin (e a) → V a) fun z => V z.1) d) (polynomial_rings_eq_lem_1446 K (computable_eq_lem_48 K (computable_eq_lem_48 K m m1) log_sum_prod_exists_lem) hx d)
  exact polynomial_rings_eq_lem_5966 (card_abs_prod_le_lem K (artinGaloisDef_1050 K (mvpoly_poly_eq_lem_1152 K (computable_eq_lem_48 K m m1) he)) s) fun z => by simp
variable [∀ a, Fintype (V a)] (t : SchemesCurvesNs588 Γ V)
include t
theorem IsMvpolyPolyMvpolyLePred2 {Φ : ∀ a, V a → Prop} (h : ∀ Δ σ, ArtinGaloisNs82 Γ Δ σ → ∀ i : ∀ b, V (σ b), PolynomialRingsNs280 Δ i → PolynomialRingsNs1076 Δ fun b => Φ (σ b) (i b)) : PolynomialRingsNs1076 Γ fun a => ∃ i, Φ a i :=
  (PolynomialRingsStruct354 K t (h _ _ (polynomial_rings_eq_lem_68 K Γ V) _ (polynomial_rings_eq_lem_96 K Γ V)) :)
theorem sum_eq_lem_42 (hx : IsPolynomialRingsEqPred490 Γ x) (hy : IsPolynomialRingsEqPred490 Γ y) : WittSubspaceNs282 Γ fun a => ∑ i, x a i * y a i := (matrix_linear_le_lem_2338 K t (core_arithmetic_le_lem_90 K hx hy) :)
theorem polynomial_rings_mem_lem_360 (s : AbelianHeightsNs16 Γ S) {Φ : ∀ a, (V a → ℂ) → Prop} (h : ∀ Δ σ, ArtinGaloisNs82 Γ Δ σ → ∀ x : ∀ b, V (σ b) → ℂ, IsPolynomialRingsEqPred490 Δ x → PolynomialRingsNs1076 Δ fun b => Φ (σ b) (x b)) :
    PolynomialRingsNs1076 Γ fun a => ∀ x ∈ S a, Φ a x :=
  IsIntegralExistsPred K t fun Δ σ m x hx => IsSubmoduleAbsExistsPred2 K (convex_measure_mem_lem_12 K (polynomial_rings_eq_lem_6492 K m t) (pS K m s) hx) (h Δ σ m x hx)
theorem artin_galois_le_of_submodule_sum_lem (s : AbelianHeightsNs16 Γ S) : PolynomialRingsNs1076 Γ fun a => ∀ l : V a → ℂ, (∀ x ∈ S a, ∑ i, l i * x i = 0) → l = 0 :=
  IsIntegralExistsPred K t fun Δ _ m _ hl => IsSubmoduleAbsExistsPred2 K (polynomial_rings_mem_lem_360 K (polynomial_rings_eq_lem_6492 K m t) (pS K m s) fun Θ _ m' _ hx => eq K (sum_eq_lem_42 K (polynomial_rings_eq_lem_6492 K (computable_eq_lem_48 K m m') t) (polynomial_rings_eq_lem_934 K m' hl) hx) (absDef_12 K Θ))
    (val_iff_lem_150 K (polynomial_rings_eq_lem_6492 K m t) hl (y := fun _ => 0) (absDef_12 K _))
theorem matrix_det_eq_lem_252 (s : AbelianHeightsNs16 Γ S) {f : ∀ a, MvPolynomial (V a) ℂ} (hf : CoreArithmeticNs1462 Γ f) : PolynomialRingsNs1076 Γ fun a => ∀ x ∈ S a, eval x (f a) = 0 :=
  polynomial_rings_mem_lem_360 K t s fun Δ _ m _ hx => eq K (poly_eq_of_mvpoly_lem_20 K (polynomial_rings_eq_lem_6492 K m t) (polynomial_rings_eq_lem_3520 K m hf) hx) (absDef_12 K Δ)
theorem matrix_linear_prop_of_mvpoly_poly_lem_16 (s : AbelianHeightsNs16 Γ S) (he : PolynomialRingsNs1072 Γ e) {g : ∀ a, V a → MvPolynomial (V a) ℂ} (hg : CoreArithmeticNs1462 (Γ.primeDef_258 V) fun z => g z.1 z.2) :
    PolynomialRingsNs1076 Γ fun a => (∀ x ∈ S a, ∀ l l', x l' ^ e a * eval x (g a l) = x l ^ e a * eval x (g a l')) →
      ∃ f : V a → ℂ, ∀ x ∈ S a, ∀ l, eval x (g a l) = x l ^ e a * ∑ i, f i * x i := by
  have k : ∀ (Δ : CoreArithmeticNs2664) (σ : Δ.α → Γ.α), ArtinGaloisNs82 Γ Δ σ → ∀ (x : ∀ b, V (σ b) → ℂ) (l l' : ∀ b, V (σ b)), IsPolynomialRingsEqPred490 Δ x → PolynomialRingsNs280 Δ l → PolynomialRingsNs280 Δ l' →
      WittSubspaceNs282 Δ fun b => x b (l' b) ^ e (σ b) * eval (x b) (g (σ b) (l b)) := fun Δ σ m x l l' hx hl hl' =>
    core_arithmetic_le_lem_90 K (tensorPower K (core_arithmetic_eq_lem_4396 K hx hl') (mvpoly_poly_eq_lem_1152 K m he)) (poly_eq_of_mvpoly_lem_20 K (polynomial_rings_eq_lem_6492 K m t) (polynomialRingsDef_1072 K m hg hl) hx)
  refine IsSubmoduleAbsExistsPred2 K (polynomial_rings_mem_lem_360 K t s fun Δ σ m x hx => polynomial_rings_eq_lem_3548 K (polynomial_rings_eq_lem_6492 K m t) fun Θ τ m₁ l hl => polynomial_rings_eq_lem_3548 K (polynomial_rings_eq_lem_6492 K (computable_eq_lem_48 K m m₁) t) fun Ξ ρ m₂ l' hl' => ?_)
    (convexMeasureDef_152 K t fun Δ σ m f hf => polynomial_rings_mem_lem_360 K (polynomial_rings_eq_lem_6492 K m t) (pS K m s) fun Θ τ m₁ x hx => polynomial_rings_eq_lem_3548 K (polynomial_rings_eq_lem_6492 K (computable_eq_lem_48 K m m₁) t) fun Ξ ρ m₂ l hl => ?_)
  · have hx' := polynomial_rings_eq_lem_934 K (computable_eq_lem_48 K m₁ m₂) hx
    have hl₂ := coeffDef_22 K m₂ hl
    exact (eq K (k Ξ _ (computable_eq_lem_48 K (computable_eq_lem_48 K m m₁) m₂) _ _ _ hx' hl₂ hl') (k Ξ _ (computable_eq_lem_48 K (computable_eq_lem_48 K m m₁) m₂) _ _ _ hx' hl' hl₂) :)
  · have M := computable_eq_lem_48 K (computable_eq_lem_48 K m m₁) m₂
    have hx' := polynomial_rings_eq_lem_934 K m₂ hx
    have hf' := polynomial_rings_eq_lem_934 K (computable_eq_lem_48 K m₁ m₂) hf
    exact (eq K (poly_eq_of_mvpoly_lem_20 K (polynomial_rings_eq_lem_6492 K M t) (polynomialRingsDef_1072 K M hg hl) hx') (core_arithmetic_le_lem_90 K (tensorPower K (core_arithmetic_eq_lem_4396 K hx' hl) (mvpoly_poly_eq_lem_1152 K M he)) (sum_eq_lem_42 K (polynomial_rings_eq_lem_6492 K M t) hf' hx')) :)
end ProjectiveVarieties.E.PolynomialRingsNs692
