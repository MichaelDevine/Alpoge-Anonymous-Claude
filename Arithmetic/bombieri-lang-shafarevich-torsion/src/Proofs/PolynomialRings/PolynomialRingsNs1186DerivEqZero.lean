import Proofs.PolynomialRings.PolynomialRingsNs2192AbelianHeightsLe

set_option autoImplicit false
noncomputable section
namespace ProjectiveVarieties.E.PolynomialRingsNs1186
open MvPolynomial PolynomialRingsNs1080 PolynomialRingsNs1080.MatrixLinearNs1998 PolynomialRingsNs1080.PolynomialRingsNs918 SmoothHypersurfaces.EffectiveForm.PolynomialRingsNs2192

theorem deriv_eq_zero_of_mvpoly_poly_lem {V : Type} [Fintype V] (q : MvPolynomial V ℂ) (b : ℕ) : q.IsHomogeneous b ↔ ∀ x : V → ℂ, ∑ i, x i * eval x (pderiv i q) = b * eval x q := by
  classical
  have e : ∀ (q : MvPolynomial V ℂ) α, (∑ i, X i * pderiv i q).coeff α = (α.degree : ℕ) * q.coeff α := fun q α => by
    induction q using MvPolynomial.induction_on' with
    | monomial m r =>
      rw [Finset.sum_congr rfl fun i _ => X_mul_pderiv_monomial, ← Finset.sum_smul, ← Finsupp.degree_eq_sum, ← map_nsmul, coeff_monomial, coeff_monomial]
      split_ifs with h
      · rw [h, nsmul_eq_mul]
      · rw [mul_zero]
    | add p q a b =>
      have ad : ∀ u v : MvPolynomial V ℂ, (u + v).coeff α = u.coeff α + v.coeff α := fun u v => (lcoeff ℂ α).map_add u v
      simp only [map_add, mul_add, Finset.sum_add_distrib, ad, a, b]
  refine ⟨fun h x => by simpa using congrArg (eval x) h.sum_X_mul_pderiv, fun h => q.as_sum ▸ IsHomogeneous.sum _ _ _ fun α m => isHomogeneous_monomial _ ?_⟩
  have := e q α
  rw [show ∑ i, X i * pderiv i q = C (b : ℂ) * q from MvPolynomial.funext fun x => by simpa using h x, coeff_C_mul] at this
  exact_mod_cast (mul_right_cancel₀ (mem_support_iff.1 m) this).symm

variable (K : ArtinGaloisNs206) {Γ Δ : CoreArithmeticNs2664} {σ : Δ.α → Γ.α} {V J : Γ.α → Type} [∀ a, InjTypeclass (V a)] [∀ a, InjTypeclass (J a)] {b : Γ.α → ℕ} {q f : ∀ a, MvPolynomial (V a) ℂ} {Z : Γ.α → Set ℂ}
include K
theorem IsPolynomialRingsExistsPred10 (m : ArtinGaloisNs82 Γ Δ σ) {G : ∀ a, J a → MvPolynomial (V a) ℂ} (h : CoreArithmeticNs1462 (Γ.primeDef_258 J) fun z => G z.1 z.2) {j : ∀ z, J (σ z)} (hj : PolynomialRingsNs280 Δ j) : CoreArithmeticNs1462 Δ fun z => G (σ z) (j z) :=
  (polynomial_rings_eq_lem_3520 K (((K.mor Γ J).2.2.2.2.2 Δ σ m).2.1 j hj) h :)
variable [∀ a, Fintype (V a)] (t : SchemesCurvesNs588 Γ V)
include t
theorem IsMvpolyPolyMvpolyLePred2 {Φ : ∀ a, V a → Prop} (h : ∀ Δ σ, ArtinGaloisNs82 Γ Δ σ → ∀ i : ∀ z, V (σ z), PolynomialRingsNs280 Δ i → PolynomialRingsNs1076 Δ fun z => Φ (σ z) (i z)) : PolynomialRingsNs1076 Γ fun a => ∃ i, Φ a i :=
  PolynomialRingsStruct354 K t (P := fun z => Φ z.1 z.2) (h _ _ (polynomial_rings_eq_lem_68 K Γ V) _ (polynomial_rings_eq_lem_96 K Γ V))
theorem sum_eq_lem_636 {F : ∀ a, V a → ℂ} (h : ∀ Δ σ, ArtinGaloisNs82 Γ Δ σ → ∀ i : ∀ z, V (σ z), PolynomialRingsNs280 Δ i → WittSubspaceNs282 Δ fun z => F (σ z) (i z)) : WittSubspaceNs282 Γ fun a => ∑ i, F a i :=
  matrix_linear_le_lem_2338 K t (F := fun z => F z.1 z.2) (h _ _ (polynomial_rings_eq_lem_68 K Γ V) _ (polynomial_rings_eq_lem_96 K Γ V))
theorem abs_mem_lem_336 {y : ∀ a, V a → ℂ} (h : IsPolynomialRingsEqPred490 Γ y) : AbelianHeightsNs16 Γ fun a => {u : Unit → ℂ | u () ∈ insert 0 (Set.range (y a))} :=
  polynomial_rings_iff_lem_110 K (eq K (submoduleDef_8 K Γ) (absDef_12 K _)) (IsMvpolyPolyMvpolyLePred2 K (polynomial_rings_eq_lem_6492 K (IsMvpolyPolyLtPred22 K Γ fun _ => Unit) t) (Φ := fun z i => y z.1 i = z.2 ()) fun _ _ m _ hi =>
    eq K (polynomial_rings_eq_lem_1446 K (computable_eq_lem_48 K (IsMvpolyPolyLtPred22 K Γ fun _ => Unit) m) h hi) (mvpolyPolyIdealDef_116 K m (submoduleDef_8 K Γ)))
theorem mvpoly_poly_exists_lem_2 (IsConvexMeasureExistsPred82 : AbelianHeightsNs16 Γ fun a => {u : Unit → ℂ | u () ∈ Z a}) (h : CoreArithmeticNs1462 Γ q) : PolynomialRingsNs1076 Γ fun a => ∀ α, (q a).coeff α ∈ Z a :=
  polynomial_rings_eq_lem_78 (polynomial_rings_exists_lem_538 K (polynomial_rings_eq_lem_2682 K Γ) (IsSubmoduleAbsExistsPred2 K ((K.matrix_linear_eq_of_mvpoly_poly_lem_274 Γ V t).2 q h).2.1 IsConvexMeasureExistsPred82)) fun a => ⟨fun p _ ⟨m, e⟩ => (e ▸ p m : _ ∈ Z a), fun p α => p (fun _ => (q a).coeff α) ⟨α, rfl⟩⟩
theorem computable_eq_lem_590 (h : CoreArithmeticNs1462 Γ q) (h' : CoreArithmeticNs1462 Γ f) : PolynomialRingsNs1076 Γ fun a => q a = f a := polynomial_rings_eq_lem_78 (polynomial_rings_exists_lem_538 K t (eq K h.2 h'.2)) fun _ => MvPolynomial.funext_iff
theorem polynomial_rings_eq_lem_776 (h : CoreArithmeticNs1462 Γ q) : PolynomialRingsNs1076 Γ fun a => q a = 0 := polynomial_rings_eq_lem_78 (polynomial_rings_exists_lem_538 K t (eq K h.2 (absDef_12 K _))) fun _ => by simp only [MvPolynomial.funext_iff, map_zero]
theorem tot_deg_le_lem_72 (h : CoreArithmeticNs1462 Γ q) (hb : PolynomialRingsNs1072 Γ b) : PolynomialRingsNs1076 Γ fun a => (q a).totalDegree ≤ b a :=
  polynomial_rings_eq_lem_78 (convexMeasureDef_152 K (polynomial_rings_eq_lem_2716 K (polynomial_rings_eq_lem_7340 K t) hb) (Φ := fun a c => q a = mvpolyPolySumDef_2 c) fun Δ _ m c hc => computable_eq_lem_590 K (polynomial_rings_eq_lem_6492 K m t) (polynomial_rings_eq_lem_3520 K m h) (((K.matrix_linear_eq_of_mvpoly_poly_lem_274 Δ _ (polynomial_rings_eq_lem_6492 K m t)).1 _ (mvpoly_poly_eq_lem_1152 K m hb)).2.1 c hc))
    fun a => ((K.matrix_linear_eq_of_mvpoly_poly_lem_274 Γ V t).1 b hb).1 a _
theorem hom (h : CoreArithmeticNs1462 Γ q) (hb : PolynomialRingsNs1072 Γ b) : PolynomialRingsNs1076 Γ fun a => (q a).IsHomogeneous (b a) :=
  polynomial_rings_eq_lem_78 (IsIntegralExistsPred K t (Φ := fun a x => ∑ i, x i * eval x (pderiv i (q a)) = b a * eval x (q a)) fun _ σ m x hx => eq K
    (sum_eq_lem_636 K (polynomial_rings_eq_lem_6492 K m t) (F := fun z i => x z i * eval (x z) (pderiv i (q (σ z)))) fun _ _ m' _ hi => core_arithmetic_le_lem_90 K (polynomial_rings_eq_lem_1446 K m' hx hi)
      (poly_eq_of_mvpoly_lem_20 K (polynomial_rings_eq_lem_6492 K (computable_eq_lem_48 K m m') t) (deriv_eq_lem_552 K (polynomial_rings_eq_lem_6492 K (computable_eq_lem_48 K m m') t) (polynomial_rings_eq_lem_3520 K (computable_eq_lem_48 K m m') h) hi) (polynomial_rings_eq_lem_934 K m' hx)))
    (core_arithmetic_le_lem_90 K (mkPlacedTensor K (mvpoly_poly_eq_lem_1152 K m hb)) (poly_eq_of_mvpoly_lem_20 K (polynomial_rings_eq_lem_6492 K m t) (polynomial_rings_eq_lem_3520 K m h) hx))) fun _ => deriv_eq_zero_of_mvpoly_poly_lem _ _
variable [∀ a, Fintype (J a)] (t' : SchemesCurvesNs588 Γ J) (hb : PolynomialRingsNs1072 Γ b)
include t' hb
theorem tot_deg_exists_of_mvpoly_poly_lem_8 {P : ∀ a, (J a → MvPolynomial (V a) ℂ) → Prop} (h : ∀ Δ σ (q : ∀ z, J (σ z) → MvPolynomial (V (σ z)) ℂ), ArtinGaloisNs82 Γ Δ σ →
    (CoreArithmeticNs1462 (Δ.primeDef_258 fun z => J (σ z)) fun z => q z.1 z.2) → PolynomialRingsNs1076 Δ fun z => P (σ z) (q z)) : PolynomialRingsNs1076 Γ fun a => ∃ q, (∀ j, (q j).totalDegree ≤ b a) ∧ P a q := by
  refine polynomial_rings_eq_lem_78 (convexMeasureDef_152 K (mvpolyPolyIdealDef_200 K t' (polynomial_rings_eq_lem_2716 K (polynomial_rings_eq_lem_7340 K t) hb)) (Φ := fun a c => P a fun j => mvpolyPolySumDef_2 fun w => c (j, w)) fun Δ σ m c hc => h Δ σ _ m ?_) fun a => ⟨fun ⟨q, d, p⟩ => ?_,
    fun ⟨c, p⟩ => ⟨_, fun j => (((K.matrix_linear_eq_of_mvpoly_poly_lem_274 Γ V t).1 b hb).1 a _).2 ⟨_, rfl⟩, p⟩⟩
  · have m' := polynomial_rings_eq_lem_68 K Δ fun z => J (σ z)
    exact ((K.matrix_linear_eq_of_mvpoly_poly_lem_274 _ _ (polynomial_rings_eq_lem_6492 K (computable_eq_lem_48 K m m') t)).1 _ (mvpoly_poly_eq_lem_1152 K (computable_eq_lem_48 K m m') hb)).2.1 (fun z w => c z.1 (z.2, w)) (polynomial_rings_ne_zero_lem_414 K (polynomial_rings_eq_lem_934 K m' hc) (polynomial_rings_eq_lem_96 K Δ fun z => J (σ z)))
  · choose c hc using fun j => (((K.matrix_linear_eq_of_mvpoly_poly_lem_274 Γ V t).1 b hb).1 a _).1 (d j)
    exact ⟨fun u => c u.1 u.2, (funext hc : q = _) ▸ p⟩
theorem mvpoly_poly_coeff_le_lem_62 {H : ∀ a, J a → MvPolynomial (V a) ℂ} (hH : CoreArithmeticNs1462 (Γ.primeDef_258 J) fun z => H z.1 z.2) (IsConvexMeasureExistsPred82 : AbelianHeightsNs16 Γ fun a => {u : Unit → ℂ | u () ∈ Z a}) (hf : CoreArithmeticNs1462 Γ f) :
    PolynomialRingsNs1076 Γ fun a => ∃ q : J a → MvPolynomial (V a) ℂ, (∀ j, (q j).totalDegree ≤ b a ∧ ∀ α, (q j).coeff α ∈ Z a) ∧ f a = ∑ j, q j * H a j :=
  polynomial_rings_eq_lem_78 (tot_deg_exists_of_mvpoly_poly_lem_8 K t t' hb (P := fun a q => (∀ j α, (q j).coeff α ∈ Z a) ∧ ∀ x, eval x (f a) = ∑ j, eval x (q j) * eval x (H a j)) fun _ σ q m hq => matrix_linear_eq_lem_6810 K
    (polynomial_rings_eq_lem_3548 K (polynomial_rings_eq_lem_6492 K m t') (Φ := fun z j => ∀ α, (q z j).coeff α ∈ Z (σ z)) fun _ _ m' _ hj => mvpoly_poly_exists_lem_2 K (polynomial_rings_eq_lem_6492 K (computable_eq_lem_48 K m m') t) (pS K (computable_eq_lem_48 K m m') IsConvexMeasureExistsPred82) (IsPolynomialRingsExistsPred10 K m' hq hj))
    (IsIntegralExistsPred K (polynomial_rings_eq_lem_6492 K m t) (Φ := fun z x => eval x (f (σ z)) = ∑ j, eval x (q z j) * eval x (H (σ z) j)) fun _ τ m' x hx => eq K (poly_eq_of_mvpoly_lem_20 K (polynomial_rings_eq_lem_6492 K (computable_eq_lem_48 K m m') t) (polynomial_rings_eq_lem_3520 K (computable_eq_lem_48 K m m') hf) hx)
      (sum_eq_lem_636 K (polynomial_rings_eq_lem_6492 K (computable_eq_lem_48 K m m') t') (F := fun z j => eval (x z) (q (τ z) j) * eval (x z) (H (σ (τ z)) j)) fun _ _ m'' _ hj =>
        core_arithmetic_le_lem_90 K (poly_eq_of_mvpoly_lem_20 K (polynomial_rings_eq_lem_6492 K (computable_eq_lem_48 K m (computable_eq_lem_48 K m' m'')) t) (IsPolynomialRingsExistsPred10 K (computable_eq_lem_48 K m' m'') hq hj) (polynomial_rings_eq_lem_934 K m'' hx)) (poly_eq_of_mvpoly_lem_20 K (polynomial_rings_eq_lem_6492 K (computable_eq_lem_48 K m (computable_eq_lem_48 K m' m'')) t) (IsPolynomialRingsExistsPred10 K (computable_eq_lem_48 K m (computable_eq_lem_48 K m' m'')) hH hj) (polynomial_rings_eq_lem_934 K m'' hx)))))
    fun _ => exists_congr fun _ => by simp only [forall_and, and_assoc, MvPolynomial.funext_iff, map_sum, map_mul]

end ProjectiveVarieties.E.PolynomialRingsNs1186
