import Proofs.PolynomialRings.PolynomialRingsNs692PolynomialRings1072
import Proofs.PolynomialRings.PolynomialRingsNs1754WittSubspaceEq

set_option autoImplicit false
noncomputable section
namespace ProjectiveVarieties.C.PolynomialRingsNs1186
open MvPolynomial PolynomialRingsNs1080 PolynomialRingsNs1080.MatrixLinearNs1998 PolynomialRingsNs1080.PolynomialRingsNs918 SmoothHypersurfaces.EffectiveForm.PolynomialRingsNs2192 ProjectiveVarieties.E
attribute [local irreducible] CoreArithmeticNs1462 WittSubspaceNs282 PolynomialRingsNs1076 PolynomialRingsNs280 SchemesCurvesNs588 ArtinGaloisNs82

variable (K : ArtinGaloisNs206) {Γ : CoreArithmeticNs2664} {V A B I : Γ.α → Type} [∀ a, InjTypeclass (V a)] [∀ a, InjTypeclass (A a)] [∀ a, InjTypeclass (B a)] [∀ a, InjTypeclass (I a)] [∀ a, Fintype (V a)]
  (t : SchemesCurvesNs588 Γ V) {x : ∀ a, V a → ℂ} {E m : Γ.α → ℕ} {S : ∀ a, Set (V a → ℂ)}
include K t

theorem val_iff_lem_160 {f : ∀ a, MvPolynomial (V a) ℂ} (hf : CoreArithmeticNs1462 Γ f) (hx : IsPolynomialRingsEqPred490 Γ x) {w : ∀ a, V a → ℂ} (hw : IsPolynomialRingsEqPred490 Γ w) :
    WittSubspaceNs282 Γ fun a => ∑ i, eval (x a) (pderiv i (f a)) * w a i :=
  PolynomialRingsNs1754.sum_eq_lem_62 K t (x := fun a i => eval (x a) (pderiv i (f a)) * w a i) fun _ σ m _ hi =>
    core_arithmetic_le_lem_90 K (poly_eq_of_mvpoly_lem_20 K (x := fun b => x (σ b)) (polynomial_rings_eq_lem_6492 K m t) (deriv_eq_lem_552 K (polynomial_rings_eq_lem_6492 K m t) (polynomial_rings_eq_lem_3520 K m hf) hi) (polynomial_rings_eq_lem_934 K m hx)) (polynomial_rings_eq_lem_1446 K m hw hi)

theorem polynomial_rings_eq_lem_48 {h : ∀ a, V a × A a → MvPolynomial (V a) ℂ} {M : ∀ a, A a × B a → MvPolynomial (V a) ℂ} (hh : CoreArithmeticNs1462 (Γ.primeDef_258 fun a => V a × A a) fun z => h z.1 z.2)
    (hM : CoreArithmeticNs1462 (Γ.primeDef_258 fun a => A a × B a) fun z => M z.1 z.2) (hE : PolynomialRingsNs1072 Γ E) (hm : PolynomialRingsNs1072 Γ m) (hx : IsPolynomialRingsEqPred490 Γ x) {u u' : ∀ a, V a × A a} {κ : ∀ a, B a} (hu : PolynomialRingsNs280 Γ u)
    (hu' : PolynomialRingsNs280 Γ u') (hκ : PolynomialRingsNs280 Γ κ) : WittSubspaceNs282 Γ fun a => x a (u' a).1 ^ E a * eval (x a) (h a (u a)) * eval (x a) (M a ((u' a).2, κ a)) ^ m a := by
  have a1 := tensorPower K (core_arithmetic_eq_lem_4396 K hx (polynomial_rings_eq_lem_5398 K hu').1) hE
  have a2 := poly_eq_of_mvpoly_lem_20 K (x := x) t (PolynomialRingsNs692.polynomial_rings_eq_lem_2434 K (G := h) hh hu) hx
  have a3 := poly_eq_of_mvpoly_lem_20 K (x := x) t (PolynomialRingsNs692.polynomial_rings_eq_lem_2434 K (G := M) hM (coeffDef_30 K (polynomial_rings_eq_lem_5398 K hu').2 hκ)) hx
  exact core_arithmetic_le_lem_90 K (core_arithmetic_le_lem_90 K a1 a2) (tensorPower K a3 hm)

variable [∀ a, Fintype (A a)] [∀ a, Fintype (B a)] [∀ a, Fintype (I a)] (artinGaloisDef_970 : SchemesCurvesNs588 Γ A) (matrix_linear_le_lem_412 : SchemesCurvesNs588 Γ B) (core_arithmetic_eq_lem_5630 : SchemesCurvesNs588 Γ I)

include artinGaloisDef_970 matrix_linear_le_lem_412 in
theorem convexMeasureDef_662 (s : AbelianHeightsNs16 Γ S) {h : ∀ a, V a × A a → MvPolynomial (V a) ℂ} {M : ∀ a, A a × B a → MvPolynomial (V a) ℂ}
    (hh : CoreArithmeticNs1462 (Γ.primeDef_258 fun a => V a × A a) fun z => h z.1 z.2) (hM : CoreArithmeticNs1462 (Γ.primeDef_258 fun a => A a × B a) fun z => M z.1 z.2) (hE : PolynomialRingsNs1072 Γ E) (hm : PolynomialRingsNs1072 Γ m) {u : ∀ a, V a × A a} (hu : PolynomialRingsNs280 Γ u) :
    PolynomialRingsNs1076 Γ fun a => ∀ v : (V a × A a) × B a, ∀ x ∈ S a, x v.1.1 ^ E a * eval x (h a (u a)) * eval x (M a (v.1.2, v.2)) ^ m a =
      x (u a).1 ^ E a * eval x (h a v.1) * eval x (M a ((u a).2, v.2)) ^ m a := by
  refine polynomial_rings_eq_lem_3548 K (mvpolyPolyIdealDef_200 K (mvpolyPolyIdealDef_200 K t artinGaloisDef_970) matrix_linear_le_lem_412) fun Δ σ n v core_arithmetic_eq_lem_15176 => ?_
  refine PolynomialRingsNs692.polynomial_rings_mem_lem_360 K (polynomial_rings_eq_lem_6492 K n t) (pS K n s) (Φ := fun b x => x (v b).1.1 ^ E (σ b) * eval x (h (σ b) (u (σ b))) * eval x (M (σ b) ((v b).1.2, (v b).2)) ^ m (σ b) =
    x (u (σ b)).1 ^ E (σ b) * eval x (h (σ b) (v b).1) * eval x (M (σ b) ((u (σ b)).2, (v b).2)) ^ m (σ b)) fun Θ τ n' x hx => ?_
  have c := computable_eq_lem_48 K n n'
  have k := fun u u' hu hu' => polynomial_rings_eq_lem_48 K (polynomial_rings_eq_lem_6492 K c t) (h := fun b => h (σ (τ b))) (M := fun b => M (σ (τ b))) (PolynomialRingsNs692.mvpoly_poly_eq_lem_222 K c (G := h) hh) (PolynomialRingsNs692.mvpoly_poly_eq_lem_222 K c (G := M) hM)
    (mvpoly_poly_eq_lem_1152 K c hE) (mvpoly_poly_eq_lem_1152 K c hm) hx (u := u) (u' := u') hu hu' (coeffDef_22 K n' (polynomial_rings_eq_lem_5398 K core_arithmetic_eq_lem_15176).2 :)
  exact eq K (k _ _ (coeffDef_22 K c hu :) (coeffDef_22 K n' (polynomial_rings_eq_lem_5398 K core_arithmetic_eq_lem_15176).1 :)) (k _ _ (coeffDef_22 K n' (polynomial_rings_eq_lem_5398 K core_arithmetic_eq_lem_15176).1 :) (coeffDef_22 K c hu :))

variable {g : ∀ a, I a → MvPolynomial (V a) ℂ} (hg : CoreArithmeticNs1462 (Γ.primeDef_258 I) fun z => g z.1 z.2) (hx : IsPolynomialRingsEqPred490 Γ x) {w : ∀ a, B a → V a → ℂ}
  (hw : IsPolynomialRingsEqPred490 Γ fun a (u : B a × V a) => w a u.1 u.2)
include matrix_linear_le_lem_412 core_arithmetic_eq_lem_5630 hg hx hw

theorem submoduleMvpolyPolyDef : PolynomialRingsNs1076 Γ fun a => ∀ b j, ∑ i, eval (x a) (pderiv i (g a j)) * w a b i = 0 := by
  refine polynomial_rings_eq_lem_3548 K matrix_linear_le_lem_412 fun Δ σ n b hb => ?_
  refine polynomial_rings_eq_lem_3548 K (polynomial_rings_eq_lem_6492 K n core_arithmetic_eq_lem_5630) (Φ := fun z j => ∑ i, eval (x (σ z)) (pderiv i (g (σ z) j)) * w (σ z) (b z) i = 0) fun Θ τ n' j hj => ?_
  have c := computable_eq_lem_48 K n n'
  exact eq K (val_iff_lem_160 K (polynomial_rings_eq_lem_6492 K c t) (x := fun z => x (σ (τ z))) (PolynomialRingsNs692.polynomialRingsDef_1072 K c (G := g) hg hj) (polynomial_rings_eq_lem_934 K c hx) (PolynomialRingsNs1754.row K c (g := w) hw (coeffDef_22 K n' hb :))) (absDef_12 K Θ)

theorem artinGaloisDef_56 : PolynomialRingsNs1076 Γ fun a => ∀ c : I a → ℂ, ∑ i, c i * eval (x a) (g a i) = 0 →
    (∀ b, ∑ i, c i * ∑ j, eval (x a) (pderiv j (g a i)) * w a b j = 0) → c = 0 := by
  refine IsIntegralExistsPred K core_arithmetic_eq_lem_5630 fun Δ σ n c hc => IsSubmoduleAbsExistsPred2 K (eq K ?_ (absDef_12 K Δ)) (IsSubmoduleAbsExistsPred2 K ?_ ?_)
  · refine PolynomialRingsNs1754.sum_eq_lem_62 K (polynomial_rings_eq_lem_6492 K n core_arithmetic_eq_lem_5630) (x := fun z i => c z i * eval (x (σ z)) (g (σ z) i)) fun Θ τ n' i hi => ?_
    have k := computable_eq_lem_48 K n n'
    exact core_arithmetic_le_lem_90 K (polynomial_rings_eq_lem_1446 K n' hc hi) (poly_eq_of_mvpoly_lem_20 K (x := fun z => x (σ (τ z))) (polynomial_rings_eq_lem_6492 K k t) (PolynomialRingsNs692.polynomialRingsDef_1072 K k (G := g) hg hi) (polynomial_rings_eq_lem_934 K k hx))
  · refine polynomial_rings_eq_lem_3548 K (polynomial_rings_eq_lem_6492 K n matrix_linear_le_lem_412) (Φ := fun z b => ∑ i, c z i * ∑ j, eval (x (σ z)) (pderiv j (g (σ z) i)) * w (σ z) b j = 0)
      fun Θ τ n' b hb => eq K ?_ (absDef_12 K Θ)
    have k := computable_eq_lem_48 K n n'
    refine PolynomialRingsNs1754.sum_eq_lem_62 K (polynomial_rings_eq_lem_6492 K k core_arithmetic_eq_lem_5630) (x := fun z i => c (τ z) i * ∑ j, eval (x (σ (τ z))) (pderiv j (g (σ (τ z)) i)) * w (σ (τ z)) (b z) j)
      fun Λ ρ n'' i hi => ?_
    have k' := computable_eq_lem_48 K k n''
    exact core_arithmetic_le_lem_90 K (polynomial_rings_eq_lem_1446 K (computable_eq_lem_48 K n' n'') hc hi) (val_iff_lem_160 K (polynomial_rings_eq_lem_6492 K k' t) (x := fun z => x (σ (τ (ρ z)))) (PolynomialRingsNs692.polynomialRingsDef_1072 K k' (G := g) hg hi) (polynomial_rings_eq_lem_934 K k' hx)
      (PolynomialRingsNs1754.row K k' (g := w) hw (coeffDef_22 K n'' hb :)))
  · exact polynomial_rings_eq_lem_78 (polynomial_rings_eq_lem_3548 K (polynomial_rings_eq_lem_6492 K n core_arithmetic_eq_lem_5630) (Φ := fun z i => c z i = 0) fun Θ τ n' i hi => eq K (polynomial_rings_eq_lem_1446 K n' hc hi) (absDef_12 K Θ)) fun _ => funext_iff

omit hx hw in
include artinGaloisDef_970 in
theorem ex (s : AbelianHeightsNs16 Γ S) {U : Γ.α → Type} [∀ a, InjTypeclass (U a)] [∀ a, Fintype (U a)] (h_mem_hyp_1832 : SchemesCurvesNs588 Γ U) {h : ∀ a, A a × U a → MvPolynomial (V a) ℂ}
    (hh : CoreArithmeticNs1462 (Γ.primeDef_258 fun a => A a × U a) fun z => h z.1 z.2) : PolynomialRingsNs1076 Γ fun a => ∃ (x : V a → ℂ) (u : U a) (w : B a → V a → ℂ), x ∈ S a ∧
      (∀ b j, ∑ i, eval x (pderiv i (g a j)) * w b i = 0) ∧ ∀ c : A a → ℂ, ∑ i, c i * eval x (h a (i, u)) = 0 →
        (∀ b, ∑ i, c i * ∑ j, eval x (pderiv j (h a (i, u))) * w b j = 0) → c = 0 := by
  refine convexMeasureDef_152 K t fun Δ σ n x hx => ?_
  refine PolynomialRingsNs692.IsMvpolyPolyMvpolyLePred2 K (polynomial_rings_eq_lem_6492 K n h_mem_hyp_1832) (Φ := fun z u => ∃ w : B (σ z) → V (σ z) → ℂ, x z ∈ S (σ z) ∧ (∀ b j, ∑ i, eval (x z) (pderiv i (g (σ z) j)) * w b i = 0) ∧
    ∀ c : A (σ z) → ℂ, ∑ i, c i * eval (x z) (h (σ z) (i, u)) = 0 → (∀ b, ∑ i, c i * ∑ j, eval (x z) (pderiv j (h (σ z) (i, u))) * w b j = 0) → c = 0)
    fun Θ τ n' u hu => ?_
  have k := computable_eq_lem_48 K n n'
  refine PolynomialRingsNs1754.wittSubspaceDef_836 K (polynomial_rings_eq_lem_6492 K k t) (polynomial_rings_eq_lem_6492 K k matrix_linear_le_lem_412) (Φ := fun z w => x (τ z) ∈ S (σ (τ z)) ∧ (∀ b j, ∑ i, eval (x (τ z)) (pderiv i (g (σ (τ z)) j)) * w b i = 0) ∧
    ∀ c : A (σ (τ z)) → ℂ, ∑ i, c i * eval (x (τ z)) (h (σ (τ z)) (i, u z)) = 0 →
      (∀ b, ∑ i, c i * ∑ j, eval (x (τ z)) (pderiv j (h (σ (τ z)) (i, u z))) * w b j = 0) → c = 0) fun Λ ρ n'' w hw => ?_
  have k' := computable_eq_lem_48 K k n''
  have valDef_38 : IsPolynomialRingsEqPred490 Λ fun z => x (τ (ρ z)) := (polynomial_rings_eq_lem_934 K (computable_eq_lem_48 K n' n'') hx :)
  have p := PolynomialRingsNs1754.core_arithmetic_ne_zero_lem_632 K (Γ := Λ) (G := fun z i => h (σ (τ (ρ z))) (i, u (ρ z))) fun _ _ o _ hi =>
    (PolynomialRingsNs692.polynomialRingsDef_1072 K (computable_eq_lem_48 K k' o) (G := h) hh (coeffDef_30 K hi (coeffDef_22 K (computable_eq_lem_48 K n'' o) hu :) :) :)
  exact matrix_linear_eq_lem_6810 K (convex_measure_mem_lem_12 K (polynomial_rings_eq_lem_6492 K k' t) (S := fun z => S (σ (τ (ρ z)))) (pS K k' s) valDef_38) (matrix_linear_eq_lem_6810 K
    (submoduleMvpolyPolyDef K (polynomial_rings_eq_lem_6492 K k' t) (polynomial_rings_eq_lem_6492 K k' matrix_linear_le_lem_412) (polynomial_rings_eq_lem_6492 K k' core_arithmetic_eq_lem_5630) (g := fun z => g (σ (τ (ρ z)))) (PolynomialRingsNs692.mvpoly_poly_eq_lem_222 K k' (G := g) hg) valDef_38 hw)
    (artinGaloisDef_56 K (polynomial_rings_eq_lem_6492 K k' t) (polynomial_rings_eq_lem_6492 K k' matrix_linear_le_lem_412) (polynomial_rings_eq_lem_6492 K k' artinGaloisDef_970) (g := fun z i => h (σ (τ (ρ z))) (i, u (ρ z))) p valDef_38 hw))
end ProjectiveVarieties.C.PolynomialRingsNs1186
