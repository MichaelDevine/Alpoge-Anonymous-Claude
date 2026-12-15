import Proofs.PolynomialRings.CPolynomialRingsEq
import Proofs.CoreArithmetic.ECoreArithmeticPred2

set_option autoImplicit false
noncomputable section
namespace ProjectiveVarieties.C
open PolynomialRingsNs1080.MatrixLinearNs1998 PolynomialRingsNs1080.PolynomialRingsNs918 SmoothHypersurfaces SmoothHypersurfaces.EffectiveForm SmoothHypersurfaces.EffectiveForm.PolynomialRingsNs2192 ProjectiveVarieties.E ProjectiveVarieties.E.CoreArithmeticNs3812
namespace MatrixLinearNs1124

def AbelianHeightsNs314 {ι : Type} [Fintype ι] {p q c m : ℕ} (E k : ℕ) (y : ι → ℂ) (τ : Fin p → ℂ) (z : Fin q → ℂ) (v : Fin q → Fin p → ℂ) (Ξ : Fin c → Fin p × Fin q → ℂ)
    (t : Fin c → Fin p → Fin p → ℂ) (π : (Fin m → Fin p) → ℂ) : Prop :=
  EffectiveForm.WittSubspaceNs64 E τ ∧ π ≠ 0 ∧ (∀ I, IsArtinGaloisExistsPred460 k y (π I)) ∧ (∀ a, τ a ≠ 0 ∧ IsArtinGaloisExistsPred460 k y (τ a)) ∧
    (∀ l, z l ≠ 0 ∧ IsArtinGaloisExistsPred460 k y (z l) ∧ EffectiveForm.ComplexAnalyticNs2 k τ (z l) (v l)) ∧ (∀ h, (∀ u, IsArtinGaloisExistsPred460 k y (Ξ h u)) ∧ ∀ a b, IsArtinGaloisExistsPred460 k y (t h a b) ∧
      ∑ j, t h j a * ∑ l, Ξ h (j, l) * (v l b / z l) = if b = a then 1 else 0) ∧ CoreArithmeticNs150 k y τ π z Ξ t

variable (K : ArtinGaloisNs206) (M : IsFinrankLePred56) (V : IsPolynomialRingsEqPred574) (R : IsPolynomialRingsEqPred82) (C : IsPolynomialRingsEqPred924) {Γ : CoreArithmeticNs2664} {ι : Γ.α → Type}
  [∀ a, InjTypeclass (ι a)] {E b q c m p : Γ.α → ℕ} {y : ∀ a, ι a → ℂ} {τ : ∀ a, Fin (p a) → ℂ} {z : ∀ a, Fin (q a) → ℂ} {v : ∀ a, Fin (q a) → Fin (p a) → ℂ}

include K
theorem polynomial_rings_le_lem_1078 {f g : Γ.α → ℂ} (hf : WittSubspaceNs282 Γ f) (hg : WittSubspaceNs282 Γ g) : WittSubspaceNs282 Γ fun a => artinGaloisDef_702 ![f a] (g a) :=
  polynomial_rings_eq_lem_5966 (core_arithmetic_eq_lem_526 K (P := fun a => f a = 0) (fun _ => Classical.propDecidable _) (eq K hf (absDef_12 K Γ)) (lin_indep_iff_of_mvpoly_poly_lem K Γ) hg) fun a => by
    by_cases e : f a = 0 <;> simp [artinGaloisDef_702, e]

include M
theorem subsetEqualIndicator {Ξ : ∀ a, Fin (p a) × Fin (q a) → ℂ} (hp : PolynomialRingsNs1072 Γ p) (hq : PolynomialRingsNs1072 Γ q) (hz : IsPolynomialRingsEqPred490 Γ z) (h_step_hyp_60028 : IsPolynomialRingsEqPred490 Γ Ξ) :
    (IsPolynomialRingsEqPred490 Γ fun a (u : Fin (p a) × Fin (q a) ⊕ Fin (p a) × Fin (q a)) => artinGaloisDef_702 ![Ξ a (u.elim id id)] (u.elim (fun u => z a u.2) fun u => (z a u.2)⁻¹)) ∧
      IsPolynomialRingsEqPred490 Γ fun a (u : Fin (p a) × Fin (q a) ⊕ Fin (p a) × Fin (q a)) => (Ξ a (u.elim id id))⁻¹ := by
  have s : ∀ {x : ∀ a, Fin (q a) → ℂ}, IsPolynomialRingsEqPred490 Γ x → IsPolynomialRingsEqPred490 Γ fun a (u : Fin (p a) × Fin (q a)) => artinGaloisDef_702 ![Ξ a u] (x a u.2) := fun hx => polynomial_rings_eq_lem_6780 K fun _ _ w _ hu =>
    polynomial_rings_le_lem_1078 K (polynomial_rings_eq_lem_1446 K w h_step_hyp_60028 hu :) (polynomial_rings_eq_lem_1446 K w hx (polynomial_rings_eq_lem_5398 K hu).2 :)
  have s2 : IsPolynomialRingsEqPred490 Γ fun a l => (z a l)⁻¹ := (M.2.1 _ _ _ hz hz).1
  have witt_subspace_eq_lem_2272 : IsPolynomialRingsEqPred490 Γ fun a u => (Ξ a u)⁻¹ := (M.2.1 _ _ _ h_step_hyp_60028 h_step_hyp_60028).1
  exact ⟨polynomial_rings_eq_lem_5966 (PolynomialRingsNs2192.derivCoeffSumDef K (mvpolyPolyIdealDef_200 K (artinGaloisDef_1050 K hp) (artinGaloisDef_1050 K hq)) (s hz) (s s2)) (by rintro ⟨a, l | l⟩ <;> rfl),
    polynomial_rings_eq_lem_5966 (PolynomialRingsNs2192.derivCoeffSumDef K (mvpolyPolyIdealDef_200 K (artinGaloisDef_1050 K hp) (artinGaloisDef_1050 K hq)) witt_subspace_eq_lem_2272 witt_subspace_eq_lem_2272) (by rintro ⟨a, l | l⟩ <;> rfl)⟩

variable [∀ a, Fintype (ι a)]
include V
theorem row {Ξ : ∀ a, Fin (p a) × Fin (q a) → ℂ} {t : ∀ a, Fin (p a) → Fin (p a) → ℂ} (h : PolynomialRingsNs2228 Γ E b b q c m y τ) (hz : IsPolynomialRingsEqPred490 Γ z)
    (core_arithmetic_eq_lem_15176 : IsPolynomialRingsEqPred490 Γ fun a (r : Fin (q a) × Fin (p a)) => v a r.1 r.2) (h_step_hyp_60028 : IsPolynomialRingsEqPred490 Γ Ξ) (ht : IsPolynomialRingsEqPred490 Γ fun a (r : Fin (p a) × Fin (p a)) => t a r.1 r.2) :
    PolynomialRingsNs1076 Γ fun a => (∀ u, IsArtinGaloisExistsPred460 (b a) (y a) (Ξ a u)) ∧ ∀ i k, IsArtinGaloisExistsPred460 (b a) (y a) (t a i k) ∧ ∑ j, t a j i * ∑ l, Ξ a (j, l) * (v a l k / z a l) = if k = i then 1 else 0 :=
  matrix_linear_eq_lem_6810 K (polynomial_rings_eq_lem_3548 K (mvpolyPolyIdealDef_200 K (artinGaloisDef_1050 K h.p) (artinGaloisDef_1050 K h.q)) (Φ := fun a u => IsArtinGaloisExistsPred460 (b a) (y a) (Ξ a u)) fun _ _ w _ hi => (mvpoly_poly_ne_zero_lem_320 V (h.polynomialRingsDef_2 K w) (polynomial_rings_eq_lem_1446 K w h_step_hyp_60028 hi :) :))
    (polynomial_rings_eq_lem_3548 K (artinGaloisDef_1050 K h.p) (Φ := fun a i => ∀ k, IsArtinGaloisExistsPred460 (b a) (y a) (t a i k) ∧ ∑ j, t a j i * ∑ l, Ξ a (j, l) * (v a l k / z a l) = if k = i then 1 else 0) fun _ σ s i hi =>
      polynomial_rings_eq_lem_3548 K (artinGaloisDef_1050 K (mvpoly_poly_eq_lem_1152 K s h.p)) (Φ := fun e k => IsArtinGaloisExistsPred460 (b (σ e)) (y (σ e)) (t (σ e) (i e) k) ∧
          ∑ j, t (σ e) j (i e) * ∑ l, Ξ (σ e) (j, l) * (v (σ e) l k / z (σ e) l) = if k = i e then 1 else 0) fun _ ρ s' k hk => by
        have s₂ := computable_eq_lem_48 K s s'
        have a := artin_galois_eq_lem_6502 K (artinGaloisDef_1050 K (mvpoly_poly_eq_lem_1152 K s₂ h.p)) (x := fun e j => t (σ (ρ e)) j (i (ρ e)) * ∑ l, Ξ (σ (ρ e)) (j, l) * (v (σ (ρ e)) l (k e) / z (σ (ρ e)) l))
          fun _ θ s₃ j hj => core_arithmetic_le_lem_90 K (polynomial_rings_eq_lem_1446 K (computable_eq_lem_48 K s₂ s₃) ht (coeffDef_30 K hj (coeffDef_22 K (computable_eq_lem_48 K s' s₃) hi :)) :)
            (artin_galois_eq_lem_6502 K (artinGaloisDef_1050 K (mvpoly_poly_eq_lem_1152 K (computable_eq_lem_48 K s₂ s₃) h.q)) (x := fun e l => Ξ (σ (ρ (θ e))) (j e, l) * (v (σ (ρ (θ e))) l (k (θ e)) / z (σ (ρ (θ e))) l)) fun _ _ s₄ _ hl =>
              core_arithmetic_le_lem_90 K (polynomial_rings_eq_lem_1446 K (computable_eq_lem_48 K (computable_eq_lem_48 K s₂ s₃) s₄) h_step_hyp_60028 (coeffDef_30 K (coeffDef_22 K s₄ hj :) hl) :)
                (M.2.1 _ _ _ (polynomial_rings_eq_lem_1446 K (computable_eq_lem_48 K (computable_eq_lem_48 K s₂ s₃) s₄) core_arithmetic_eq_lem_15176 (coeffDef_30 K hl (coeffDef_22 K (computable_eq_lem_48 K s₃ s₄) hk :)) :) (polynomial_rings_eq_lem_1446 K (computable_eq_lem_48 K (computable_eq_lem_48 K s₂ s₃) s₄) hz hl :)).2)
        exact matrix_linear_eq_lem_6810 K (mvpoly_poly_ne_zero_lem_320 V (h.polynomialRingsDef_2 K s₂) (polynomial_rings_eq_lem_1446 K s₂ ht (coeffDef_30 K (coeffDef_22 K s' hi :) hk) :) :) (eq K a (core_arithmetic_eq_lem_526 K _ (IsConvexMeasureEqPred148 K hk (coeffDef_22 K s' hi :)) (lin_indep_iff_of_mvpoly_poly_lem K _) (absDef_12 K _))))

variable {Ξ : ∀ a, Fin (c a) → Fin (p a) × Fin (q a) → ℂ} {t : ∀ a, Fin (c a) → Fin (p a) → Fin (p a) → ℂ} {π : ∀ a, (Fin (m a) → Fin (p a)) → ℂ}
include R C
theorem IsMvpolyPolyCardExistsPred10 (h : PolynomialRingsNs2228 Γ E b b q c m y τ) (hz : IsPolynomialRingsEqPred490 Γ z) (core_arithmetic_eq_lem_15176 : IsPolynomialRingsEqPred490 Γ fun a (r : Fin (q a) × Fin (p a)) => v a r.1 r.2)
    (h_step_hyp_60028 : IsPolynomialRingsEqPred490 Γ fun a (r : Fin (c a) × Fin (p a) × Fin (q a)) => Ξ a r.1 r.2)
    (ht : IsPolynomialRingsEqPred490 Γ fun a (r : Fin (c a) × Fin (p a) × Fin (p a)) => t a r.1 r.2.1 r.2.2) (hπ : IsPolynomialRingsEqPred490 Γ π) :
    PolynomialRingsNs1076 Γ fun a => AbelianHeightsNs314 (E a) (b a) (y a) (τ a) (z a) (v a) (Ξ a) (t a) (π a) := by
  have yp := artinGaloisDef_1050 K h.p
  have h_eq_hyp_6448 := mvpolyPolyIdealDef_200 K yp (artinGaloisDef_1050 K h.q)
  have coreArithmeticDef_2608 := polynomial_rings_eq_lem_2716 K yp h.m
  have log_eventually_fld := mvpolyPolyIdealDef_200 K (polynomial_rings_eq_lem_7340 K yp) coreArithmeticDef_2608
  have absDef_186 := polynomial_rings_eq_lem_4506 K log_eventually_fld h_eq_hyp_6448
  have s1 := (R Γ (fun a => Fin (p a)) yp E τ h.E h.τ).1
  have witt_subspace_le_lem_560 := polynomial_rings_eq_lem_3548 K coreArithmeticDef_2608 (Φ := fun a I => IsArtinGaloisExistsPred460 (b a) (y a) (π a I)) fun _ _ w _ hi => (mvpoly_poly_ne_zero_lem_320 V (h.polynomialRingsDef_2 K w) (polynomial_rings_eq_lem_1446 K w hπ hi :) :)
  have core_arithmetic_eq_lem_5898 := polynomial_rings_eq_lem_3548 K yp (Φ := fun a i => τ a i ≠ 0 ∧ IsArtinGaloisExistsPred460 (b a) (y a) (τ a i)) fun _ _ w _ hi =>
    matrix_linear_eq_lem_6810 K (polynomial_rings_ne_zero_lem_12 K (polynomial_rings_eq_lem_1446 K w h.τ hi :) :) (mvpoly_poly_ne_zero_lem_320 V (h.polynomialRingsDef_2 K w) (polynomial_rings_eq_lem_1446 K w h.τ hi :) :)
  have val_mem_lem_44 := polynomial_rings_eq_lem_3548 K (artinGaloisDef_1050 K h.q) (Φ := fun a l => z a l ≠ 0 ∧ IsArtinGaloisExistsPred460 (b a) (y a) (z a l) ∧ EffectiveForm.ComplexAnalyticNs2 (b a) (τ a) (z a l) (v a l)) fun Δ σ w l hl => by
    have x := polynomial_rings_eq_lem_1446 K w hz hl
    have core_arithmetic_le_lem_5742 : IsPolynomialRingsEqPred490 Δ fun e => v (σ e) (l e) := (polynomial_rings_ne_zero_lem_414 K (polynomial_rings_eq_lem_934 K w core_arithmetic_eq_lem_15176 :) hl :)
    exact matrix_linear_eq_lem_6810 K (polynomial_rings_ne_zero_lem_12 K x) (matrix_linear_eq_lem_6810 K (mvpoly_poly_ne_zero_lem_320 V (h.polynomialRingsDef_2 K w) x) ((R Δ (fun e => Fin (p (σ e))) (artinGaloisDef_1050 K (mvpoly_poly_eq_lem_1152 K w h.p)) _ _ (mvpoly_poly_eq_lem_1152 K w h.b) (polynomial_rings_eq_lem_934 K w h.τ :)).2 _ _ x core_arithmetic_le_lem_5742))
  have r : ∀ (Δ : CoreArithmeticNs2664) (σ : Δ.α → Γ.α), ArtinGaloisNs82 Γ Δ σ → ∀ j : ∀ e, Fin (c (σ e)), PolynomialRingsNs280 Δ j → IsPolynomialRingsEqPred490 Δ fun e => Ξ (σ e) (j e) := fun _ _ w _ hj => (polynomial_rings_ne_zero_lem_414 K (polynomial_rings_eq_lem_934 K w h_step_hyp_60028 :) hj :)
  have h_eq_hyp_2210 := polynomial_rings_eq_lem_3548 K (artinGaloisDef_1050 K h.c) (Φ := fun a j => (∀ u, IsArtinGaloisExistsPred460 (b a) (y a) (Ξ a j u)) ∧ ∀ i k, IsArtinGaloisExistsPred460 (b a) (y a) (t a j i k) ∧
      ∑ r, t a j r i * ∑ l, Ξ a j (r, l) * (v a l k / z a l) = if k = i then 1 else 0) fun Δ σ w j hj =>
    row K M V (t := fun e => t (σ e) (j e)) (v := fun e => v (σ e)) (h.polynomialRingsDef_2 K w) (polynomial_rings_eq_lem_934 K w hz :) (polynomial_rings_eq_lem_934 K w core_arithmetic_eq_lem_15176 :) (r Δ σ w j hj) (polynomial_rings_ne_zero_lem_414 K (polynomial_rings_eq_lem_934 K w ht :) hj :)
  have a : ∀ (Δ : CoreArithmeticNs2664) (σ : Δ.α → Γ.α), ArtinGaloisNs82 Γ Δ σ → ∀ j : ∀ e, Fin (c (σ e)), PolynomialRingsNs280 Δ j →
      IsPolynomialRingsEqPred490 Δ fun e => abelianHeightsDef_4 (τ (σ e)) (π (σ e)) (Ξ (σ e) (j e)) (t (σ e) (j e)) := fun Δ σ w j hj => by
    have a1 : IsPolynomialRingsEqPred490 Δ fun e (u : Option (Fin (p (σ e))) × (Fin (m (σ e)) → Fin (p (σ e)))) => artinGaloisDef_752 (u.1.elim 1 (τ (σ e)) * convexMeasureDef_624 (π (σ e)) (t (σ e) (j e) ∘ u.2)) :=
      core_arithmetic_le_lem_4728 K M (matrixLinearDef_1116 K (t := fun e => t (σ e) (j e)) (mvpoly_poly_eq_lem_1152 K w h.m) (mvpoly_poly_eq_lem_1152 K w h.p) (polynomial_rings_eq_lem_934 K w h.τ :) (polynomial_rings_eq_lem_934 K w hπ :) (polynomial_rings_ne_zero_lem_414 K (polynomial_rings_eq_lem_934 K w ht :) hj :))
    have a2 : IsPolynomialRingsEqPred490 Δ fun e u => artinGaloisDef_752 (Ξ (σ e) (j e) u) := core_arithmetic_le_lem_4728 K M (r Δ σ w j hj)
    have s := PolynomialRingsNs2192.derivCoeffSumDef K (polynomial_rings_eq_lem_6492 K w log_eventually_fld :) a1 a2
    exact s
  have h_eq_hyp_860 := C Γ (fun _ => Unit) (polynomial_rings_eq_lem_2682 K Γ) (fun a => Option (Fin (p a)) × (Fin (m a) → Fin (p a)) ⊕ Fin (p a) × Fin (q a)) b c (fun _ _ => 0)
    (fun a j => abelianHeightsDef_4 (τ a) (π a) (Ξ a j) (t a j)) (fun _ _ _ => 0) absDef_186 h.b h.c (absDef_12 K _)
    (polynomial_rings_eq_lem_6780 K fun Δ σ w _ hr => (core_arithmetic_eq_lem_4396 K (a Δ σ w _ (polynomial_rings_eq_lem_5398 K hr).1) (polynomial_rings_eq_lem_5398 K hr).2 :)) (absDef_12 K _)
  have h_eq_hyp_3786 := C Γ ι h.t (fun a => (Option (Fin (p a)) × (Fin (m a) → Fin (p a)) ⊕ Fin (p a) × Fin (q a)) ⊕ (Fin (p a) × Fin (q a) ⊕ Fin (p a) × Fin (q a))) b c y
    (fun a j => Sum.elim (abelianHeightsDef_4 (τ a) (π a) (Ξ a j) (t a j)) fun u => artinGaloisDef_702 ![Ξ a j (u.elim id id)] (u.elim (fun u => z a u.2) fun u => (z a u.2)⁻¹))
    (fun a j => Sum.elim (fun _ => 0) fun u => (Ξ a j (u.elim id id))⁻¹) (polynomial_rings_eq_lem_4506 K absDef_186 (polynomial_rings_eq_lem_4506 K h_eq_hyp_6448 h_eq_hyp_6448)) h.b h.c h.y
    (polynomial_rings_eq_lem_6780 K fun Δ σ w _ hr => by
      have j := (polynomial_rings_eq_lem_5398 K hr).1
      have s := core_arithmetic_eq_lem_4396 K (PolynomialRingsNs2192.derivCoeffSumDef K (polynomial_rings_eq_lem_6492 K w absDef_186 :) (a Δ σ w _ j) (subsetEqualIndicator K M (mvpoly_poly_eq_lem_1152 K w h.p) (mvpoly_poly_eq_lem_1152 K w h.q) (polynomial_rings_eq_lem_934 K w hz :) (r Δ σ w _ j)).1) (polynomial_rings_eq_lem_5398 K hr).2
      exact s)
    (polynomial_rings_eq_lem_6780 K fun Δ σ w _ hr => by
      have z0 : IsPolynomialRingsEqPred490 Δ fun e (_ : Option (Fin (p (σ e))) × (Fin (m (σ e)) → Fin (p (σ e))) ⊕ Fin (p (σ e)) × Fin (q (σ e))) => (0 : ℂ) := absDef_12 K _
      have s := core_arithmetic_eq_lem_4396 K (PolynomialRingsNs2192.derivCoeffSumDef K (polynomial_rings_eq_lem_6492 K w absDef_186 :) z0 (subsetEqualIndicator K M (mvpoly_poly_eq_lem_1152 K w h.p) (mvpoly_poly_eq_lem_1152 K w h.q) (polynomial_rings_eq_lem_934 K w hz :) (r Δ σ w _ (polynomial_rings_eq_lem_5398 K hr).1)).2) (polynomial_rings_eq_lem_5398 K hr).2
      exact s)
  have s := matrix_linear_eq_lem_6810 K s1 (matrix_linear_eq_lem_6810 K (matrix_linear_not_lem K (coeffDef_70 K coreArithmeticDef_2608 hπ)) (matrix_linear_eq_lem_6810 K witt_subspace_le_lem_560 (matrix_linear_eq_lem_6810 K core_arithmetic_eq_lem_5898 (matrix_linear_eq_lem_6810 K val_mem_lem_44 (matrix_linear_eq_lem_6810 K h_eq_hyp_2210 (matrix_linear_eq_lem_6810 K h_eq_hyp_860 h_eq_hyp_3786))))))
  exact s

theorem core_arithmetic_exists_lem_182 (h : PolynomialRingsNs2228 Γ E b b q c m y τ) (hz : IsPolynomialRingsEqPred490 Γ z) (core_arithmetic_eq_lem_15176 : IsPolynomialRingsEqPred490 Γ fun a (r : Fin (q a) × Fin (p a)) => v a r.1 r.2)
    (h_step_hyp_60028 : IsPolynomialRingsEqPred490 Γ fun a (r : Fin (c a) × Fin (p a) × Fin (q a)) => Ξ a r.1 r.2) :
    PolynomialRingsNs1076 Γ fun a => ∃ (t : Fin (c a) → Fin (p a) → Fin (p a) → ℂ) (π : (Fin (m a) → Fin (p a)) → ℂ), AbelianHeightsNs314 (E a) (b a) (y a) (τ a) (z a) (v a) (Ξ a) t π := by
  have s := convexMeasureDef_152 K (mvpolyPolyIdealDef_200 K (artinGaloisDef_1050 K h.c) (mvpolyPolyIdealDef_200 K (artinGaloisDef_1050 K h.p) (artinGaloisDef_1050 K h.p))) (Φ := fun a T => ∃ π : (Fin (m a) → Fin (p a)) → ℂ,
      AbelianHeightsNs314 (E a) (b a) (y a) (τ a) (z a) (v a) (Ξ a) (fun j l i => T (j, l, i)) π) fun _ σ w T hT =>
    convexMeasureDef_152 K (polynomial_rings_eq_lem_6492 K w (polynomial_rings_eq_lem_2716 K (artinGaloisDef_1050 K h.p) h.m) :) (Φ := fun e π => AbelianHeightsNs314 (E (σ e)) (b (σ e)) (y (σ e)) (τ (σ e)) (z (σ e)) (v (σ e)) (Ξ (σ e))
      (fun j l i => T e (j, l, i)) π) fun _ ρ w' _ hπ =>
        IsMvpolyPolyCardExistsPred10 K M V R C (v := fun e => v (σ (ρ e))) (Ξ := fun e => Ξ (σ (ρ e))) (t := fun e j l i => T (ρ e) (j, l, i)) (h.polynomialRingsDef_2 K (computable_eq_lem_48 K w w'))
          (polynomial_rings_eq_lem_934 K (computable_eq_lem_48 K w w') hz :) (polynomial_rings_eq_lem_934 K (computable_eq_lem_48 K w w') core_arithmetic_eq_lem_15176 :) (polynomial_rings_eq_lem_934 K (computable_eq_lem_48 K w w') h_step_hyp_60028 :) (polynomial_rings_eq_lem_934 K w' hT :) hπ
  exact polynomial_rings_eq_lem_78 s fun a => ⟨fun ⟨t, r⟩ => ⟨fun u => t u.1 u.2.1 u.2.2, r⟩, fun ⟨_, r⟩ => ⟨_, r⟩⟩

theorem core_arithmetic_exists_lem_1208 (h : PolynomialRingsNs2228 Γ E b b q c m y τ) (hz : IsPolynomialRingsEqPred490 Γ z) :
    PolynomialRingsNs1076 Γ fun a => ∃ (v : Fin (q a) → Fin (p a) → ℂ) (Ξ : Fin (c a) → Fin (p a) × Fin (q a) → ℂ) (t : Fin (c a) → Fin (p a) → Fin (p a) → ℂ)
      (π : (Fin (m a) → Fin (p a)) → ℂ), AbelianHeightsNs314 (E a) (b a) (y a) (τ a) (z a) v Ξ t π := by
  have s := convexMeasureDef_152 K (mvpolyPolyIdealDef_200 K (artinGaloisDef_1050 K h.q) (artinGaloisDef_1050 K h.p)) (Φ := fun a U => ∃ (W : Fin (c a) × Fin (p a) × Fin (q a) → ℂ) (t : Fin (c a) → Fin (p a) → Fin (p a) → ℂ)
      (π : (Fin (m a) → Fin (p a)) → ℂ), AbelianHeightsNs314 (E a) (b a) (y a) (τ a) (z a) (fun l i => U (l, i)) (fun j u => W (j, u)) t π) fun _ σ w U hU =>
    convexMeasureDef_152 K (polynomial_rings_eq_lem_6492 K w (mvpolyPolyIdealDef_200 K (artinGaloisDef_1050 K h.c) (mvpolyPolyIdealDef_200 K (artinGaloisDef_1050 K h.p) (artinGaloisDef_1050 K h.q))) :) (Φ := fun e W => ∃ (t : Fin (c (σ e)) → Fin (p (σ e)) → Fin (p (σ e)) → ℂ)
      (π : (Fin (m (σ e)) → Fin (p (σ e))) → ℂ), AbelianHeightsNs314 (E (σ e)) (b (σ e)) (y (σ e)) (τ (σ e)) (z (σ e)) (fun l i => U e (l, i)) (fun j u => W (j, u)) t π)
      fun _ ρ w' W hW => core_arithmetic_exists_lem_182 K M V R C (v := fun e l i => U (ρ e) (l, i)) (Ξ := fun e j u => W e (j, u)) (h.polynomialRingsDef_2 K (computable_eq_lem_48 K w w')) (polynomial_rings_eq_lem_934 K (computable_eq_lem_48 K w w') hz :) (polynomial_rings_eq_lem_934 K w' hU :) hW
  exact polynomial_rings_eq_lem_78 s fun a => ⟨fun ⟨v, Ξ, r⟩ => ⟨fun u => v u.1 u.2, fun u => Ξ u.1 u.2, r⟩, fun ⟨_, _, r⟩ => ⟨_, _, r⟩⟩

omit K M V R C in
def IsCoreArithmeticExistsPred460 {ι : Type} [Fintype ι] {p : ℕ} (E e : ℕ) (y : ι → ℂ) (τ : Fin p → ℂ) (q c m : ℕ) : Prop := ∃ (z : Fin q → ℂ) (v : Fin q → Fin p → ℂ)
  (Ξ : Fin c → Fin p × Fin q → ℂ) (t : Fin c → Fin p → Fin p → ℂ) (π : (Fin m → Fin p) → ℂ), AbelianHeightsNs314 E e y τ z v Ξ t π

theorem core_arithmetic_exists_lem_160 (h : PolynomialRingsNs2228 Γ E b b q b b y τ) : PolynomialRingsNs1076 Γ fun a => ∃ c ≤ b a, ∃ m ≤ b a, IsCoreArithmeticExistsPred460 (E a) (b a) (y a) (τ a) (q a) c m :=
  polynomial_rings_exists_lem_116 K h.b (Φ := fun a c => ∃ m ≤ b a, IsCoreArithmeticExistsPred460 (E a) (b a) (y a) (τ a) (q a) c m) fun _ σ w c hc =>
    polynomial_rings_exists_lem_116 K (mvpoly_poly_eq_lem_1152 K w h.b) (Φ := fun e m => IsCoreArithmeticExistsPred460 (E (σ e)) (b (σ e)) (y (σ e)) (τ (σ e)) (q (σ e)) (c e) m) fun _ ρ w' m hm =>
      convexMeasureDef_152 K (artinGaloisDef_1050 K (mvpoly_poly_eq_lem_1152 K (computable_eq_lem_48 K w w') h.q)) (Φ := fun e z => ∃ (v : Fin (q (σ (ρ e))) → Fin (p (σ (ρ e))) → ℂ) (Ξ : Fin (c (ρ e)) → Fin (p (σ (ρ e))) × Fin (q (σ (ρ e))) → ℂ)
        (t : Fin (c (ρ e)) → Fin (p (σ (ρ e))) → Fin (p (σ (ρ e))) → ℂ) (π : (Fin (m e) → Fin (p (σ (ρ e)))) → ℂ),
          AbelianHeightsNs314 (E (σ (ρ e))) (b (σ (ρ e))) (y (σ (ρ e))) (τ (σ (ρ e))) z v Ξ t π) fun _ _ w₃ _ hz =>
        have h' := h.polynomialRingsDef_2 K (computable_eq_lem_48 K (computable_eq_lem_48 K w w') w₃)
        core_arithmetic_exists_lem_1208 K M V R C ⟨h'.t, h'.E, h'.b, h'.b, h'.q, mvpoly_poly_eq_lem_1152 K (computable_eq_lem_48 K w' w₃) hc, mvpoly_poly_eq_lem_1152 K w₃ hm, h'.p, h'.y, h'.τ⟩ hz
end MatrixLinearNs1124

theorem core_arithmetic_eq_lem_6722 : PolynomialRingsStruct114 → IsPolynomialRingsEqPred1462 := by
  intro o Γ ι _ _ t E b p y τ hE hb hp hy hτ
  have K := o.toArtinGaloisNs206
  have h : CoreArithmeticNs3812.PolynomialRingsNs2228 Γ E b b b b b y τ := ⟨t, hE, hb, hb, hb, hb, hb, hp, hy, hτ⟩
  have s := polynomial_rings_exists_lem_116 K hb (Φ := fun a q => ∃ c ≤ b a, ∃ m ≤ b a, MatrixLinearNs1124.IsCoreArithmeticExistsPred460 (E a) (b a) (y a) (τ a) q c m) fun _ _ w _ hq =>
    have h' := h.polynomialRingsDef_2 K w
    MatrixLinearNs1124.core_arithmetic_exists_lem_160 K o.more o.val_fld_2642 o.val_fld_3310 o.val_fld_1306 ⟨h'.t, h'.E, h'.b, h'.b, hq, h'.b, h'.b, h'.p, h'.y, h'.τ⟩
  exact s

end ProjectiveVarieties.C
