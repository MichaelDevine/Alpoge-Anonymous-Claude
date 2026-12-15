import Proofs.PolynomialRings.EffectiveFormFinrankLePred56
import Proofs.PolynomialRings.PolynomialRingsNs2192AbelianHeightsLe
import Proofs.MatrixLinear.ProjectiveVarietiesDefsConvexMeasure624

set_option autoImplicit false
noncomputable section
namespace ProjectiveVarieties.E.CoreArithmeticNs3812
open PolynomialRingsNs1080.MatrixLinearNs1998 PolynomialRingsNs1080.PolynomialRingsNs918 SmoothHypersurfaces SmoothHypersurfaces.EffectiveForm SmoothHypersurfaces.EffectiveForm.PolynomialRingsNs2192

variable (K : ArtinGaloisNs206) {Γ : CoreArithmeticNs2664} {ι : Γ.α → Type} [∀ a, InjTypeclass (ι a)] {m p k q c : Γ.α → ℕ} {F G : Γ.α → ℂ}
include K

theorem core_arithmetic_eq_lem_526 {P : Γ.α → Prop} (d : DecidablePred P) (h : PolynomialRingsNs1076 Γ P) (hF : WittSubspaceNs282 Γ F) (hG : WittSubspaceNs282 Γ G) :
    WittSubspaceNs282 Γ fun a => @ite _ (P a) (d a) (F a) (G a) := (K.core_arithmetic_eq_lem_20320.1 Γ F G hF hG).2.2.2.2.2 P h

section
variable [∀ a, Fintype (ι a)] (t : SchemesCurvesNs588 Γ ι)
include t
theorem IsMvpolyPolyMvpolyLePred2 {Φ : ∀ a, ι a → Prop} (h : ∀ Δ σ, ArtinGaloisNs82 Γ Δ σ → ∀ i : ∀ b, ι (σ b), PolynomialRingsNs280 Δ i → PolynomialRingsNs1076 Δ fun b => Φ (σ b) (i b)) :
    PolynomialRingsNs1076 Γ fun a => ∃ i, Φ a i :=
  PolynomialRingsStruct354 K t (P := fun z => Φ z.1 z.2) (h _ _ (polynomial_rings_eq_lem_68 K Γ ι) _ (polynomial_rings_eq_lem_96 K Γ ι))
theorem artin_galois_eq_lem_6502 {x : ∀ a, ι a → ℂ} (h : ∀ Δ σ, ArtinGaloisNs82 Γ Δ σ → ∀ i : ∀ b, ι (σ b), PolynomialRingsNs280 Δ i → WittSubspaceNs282 Δ fun b => x (σ b) (i b)) :
    WittSubspaceNs282 Γ fun a => ∑ i, x a i := (K.core_arithmetic_eq_lem_20320.2.2.2 Γ ι t x (polynomial_rings_eq_lem_6780 K h)).1
theorem IsMvpolyPolyIdealExistsPred70 {x : ∀ a, ι a → ℂ} (h : ∀ Δ σ, ArtinGaloisNs82 Γ Δ σ → ∀ i : ∀ b, ι (σ b), PolynomialRingsNs280 Δ i → WittSubspaceNs282 Δ fun b => x (σ b) (i b)) :
    WittSubspaceNs282 Γ fun a => ∏ i, x a i := (K.core_arithmetic_eq_lem_20320.2.2.2 Γ ι t x (polynomial_rings_eq_lem_6780 K h)).2.1
theorem coeffDef_70 {x : ∀ a, ι a → ℂ} (h : IsPolynomialRingsEqPred490 Γ x) : PolynomialRingsNs1076 Γ fun a => x a = 0 := val_iff_lem_150 K t (y := fun _ _ => 0) h (absDef_12 K _)
end

theorem core_arithmetic_eq_lem_15796 {π : ∀ a, (Fin (m a) → Fin (p a)) → ℂ} {w : ∀ a, Fin (m a) → Fin (p a) → ℂ} (hm : PolynomialRingsNs1072 Γ m) (hp : PolynomialRingsNs1072 Γ p) (hπ : IsPolynomialRingsEqPred490 Γ π)
    (hw : IsPolynomialRingsEqPred490 Γ fun a (r : Fin (m a) × Fin (p a)) => w a r.1 r.2) : WittSubspaceNs282 Γ fun a => convexMeasureDef_624 (π a) (w a) :=
  artin_galois_eq_lem_6502 K (polynomial_rings_eq_lem_2716 K (artinGaloisDef_1050 K hp) hm) (x := fun a I => π a I * ∏ i, w a i (I i)) fun _ σ s I hI =>
    core_arithmetic_le_lem_90 K (polynomial_rings_eq_lem_1446 K s hπ hI :) (IsMvpolyPolyIdealExistsPred70 K (artinGaloisDef_1050 K (mvpoly_poly_eq_lem_1152 K s hm)) (x := fun e i => w (σ e) i (I e i)) fun _ _ s' _ hi =>
      (polynomial_rings_eq_lem_1446 K (computable_eq_lem_48 K s s') hw (coeffDef_30 K hi (complexAnalyticDef_4 K (coeffDef_22 K s' hI :) hi)) :))

theorem inj {f : ∀ a, Fin (p a) → Fin (k a)} (hp : PolynomialRingsNs1072 Γ p) (hf : PolynomialRingsNs280 Γ f) : PolynomialRingsNs1076 Γ fun a => (f a).Injective :=
  polynomial_rings_eq_lem_3548 K (artinGaloisDef_1050 K hp) (Φ := fun a i => ∀ j, f a i = f a j → i = j) fun _ σ s i hi =>
    polynomial_rings_eq_lem_3548 K (artinGaloisDef_1050 K (mvpoly_poly_eq_lem_1152 K s hp)) (Φ := fun e j => f (σ e) (i e) = f (σ e) j → i e = j) fun _ _ s' _ hj =>
      IsSubmoduleAbsExistsPred2 K (IsConvexMeasureEqPred148 K (complexAnalyticDef_4 K (coeffDef_22 K (computable_eq_lem_48 K s s') hf :) (coeffDef_22 K s' hi :)) (complexAnalyticDef_4 K (coeffDef_22 K (computable_eq_lem_48 K s s') hf :) hj)) (IsConvexMeasureEqPred148 K (coeffDef_22 K s' hi :) hj)

theorem val_mem_lem {f : ∀ a, Fin (p a) → Fin (k a)} {ξ : ∀ a, Fin (k a) → ℂ} (hf : PolynomialRingsNs280 Γ f) (hξ : IsPolynomialRingsEqPred490 Γ ξ) : IsPolynomialRingsEqPred490 Γ fun a => ξ a ∘ f a :=
  polynomial_rings_eq_lem_6780 K fun _ _ s _ hi => (polynomial_rings_eq_lem_1446 K s hξ (complexAnalyticDef_4 K (coeffDef_22 K s hf :) hi) :)

theorem matrixLinearDef_1116 {τ : ∀ a, Fin (p a) → ℂ} {π : ∀ a, (Fin (m a) → Fin (p a)) → ℂ} {t : ∀ a, Fin (q a) → Fin (p a) → ℂ} (hm : PolynomialRingsNs1072 Γ m)
    (hp : PolynomialRingsNs1072 Γ p) (hτ : IsPolynomialRingsEqPred490 Γ τ) (hπ : IsPolynomialRingsEqPred490 Γ π) (ht : IsPolynomialRingsEqPred490 Γ fun a (r : Fin (q a) × Fin (p a)) => t a r.1 r.2) :
    IsPolynomialRingsEqPred490 Γ fun a (u : Option (Fin (p a)) × (Fin (m a) → Fin (q a))) => u.1.elim 1 (τ a) * convexMeasureDef_624 (π a) (t a ∘ u.2) :=
  polynomial_rings_eq_lem_6780 K fun _ σ s u hu => core_arithmetic_le_lem_90 K (polynomial_rings_eq_lem_1446 K s (polynomial_rings_eq_lem_1552 K (artinGaloisDef_1050 K hp) hτ) (polynomial_rings_eq_lem_5398 K hu).1 :)
    (core_arithmetic_eq_lem_15796 K (w := fun e => t (σ e) ∘ (u e).2) (mvpoly_poly_eq_lem_1152 K s hm) (mvpoly_poly_eq_lem_1152 K s hp) (polynomial_rings_eq_lem_934 K s hπ :) (polynomial_rings_eq_lem_6780 K fun _ _ s' _ hr =>
      (polynomial_rings_eq_lem_1446 K (computable_eq_lem_48 K s s') ht (coeffDef_30 K (complexAnalyticDef_4 K (coeffDef_22 K s' (polynomial_rings_eq_lem_5398 K hu).2 :) (polynomial_rings_eq_lem_5398 K hr).1) (polynomial_rings_eq_lem_5398 K hr).2) :)))

theorem sum_eq_lem_1156 (M : IsFinrankLePred56) {f : ∀ a, Fin (p a) → Fin (k a)} {z : ∀ a, Fin (q a) → ℂ} {v : ∀ a, Fin (q a) → Fin (k a) → ℂ}
    {t : ∀ a, Fin (q a) → Fin (p a) → ℂ} (hp : PolynomialRingsNs1072 Γ p) (hk : PolynomialRingsNs1072 Γ k) (hq : PolynomialRingsNs1072 Γ q) (hf : PolynomialRingsNs280 Γ f) (hz : IsPolynomialRingsEqPred490 Γ z)
    (core_arithmetic_eq_lem_15176 : IsPolynomialRingsEqPred490 Γ fun a (r : Fin (q a) × Fin (k a)) => v a r.1 r.2) (ht : IsPolynomialRingsEqPred490 Γ fun a (r : Fin (q a) × Fin (p a)) => t a r.1 r.2) :
    PolynomialRingsNs1076 Γ fun a => ∀ j i, ∑ l, t a l j * (v a l i / z a l) = if i = f a j then 1 else 0 :=
  polynomial_rings_eq_lem_3548 K (artinGaloisDef_1050 K hp) (Φ := fun a j => ∀ i, ∑ l, t a l j * (v a l i / z a l) = if i = f a j then 1 else 0) fun _ σ s j hj =>
    polynomial_rings_eq_lem_3548 K (artinGaloisDef_1050 K (mvpoly_poly_eq_lem_1152 K s hk)) (Φ := fun e i => ∑ l, t (σ e) l (j e) * (v (σ e) l i / z (σ e) l) = if i = f (σ e) (j e) then 1 else 0)
      fun _ ρ s' i hi => by
        have s₂ := computable_eq_lem_48 K s s'
        have a := artin_galois_eq_lem_6502 K (artinGaloisDef_1050 K (mvpoly_poly_eq_lem_1152 K s₂ hq)) (x := fun e l => t (σ (ρ e)) l (j (ρ e)) * (v (σ (ρ e)) l (i e) / z (σ (ρ e)) l))
          fun _ _ s₃ _ hl => core_arithmetic_le_lem_90 K (polynomial_rings_eq_lem_1446 K (computable_eq_lem_48 K s₂ s₃) ht (coeffDef_30 K hl (coeffDef_22 K (computable_eq_lem_48 K s' s₃) hj :)) :)
            (M.2.1 _ _ _ (polynomial_rings_eq_lem_1446 K (computable_eq_lem_48 K s₂ s₃) core_arithmetic_eq_lem_15176 (coeffDef_30 K hl (coeffDef_22 K s₃ hi :)) :) (polynomial_rings_eq_lem_1446 K (computable_eq_lem_48 K s₂ s₃) hz hl :)).2
        exact eq K a (core_arithmetic_eq_lem_526 K _ (IsConvexMeasureEqPred148 K hi (complexAnalyticDef_4 K (coeffDef_22 K s₂ hf :) (coeffDef_22 K s' hj :))) (lin_indep_iff_of_mvpoly_poly_lem K _) (absDef_12 K _))

end ProjectiveVarieties.E.CoreArithmeticNs3812
