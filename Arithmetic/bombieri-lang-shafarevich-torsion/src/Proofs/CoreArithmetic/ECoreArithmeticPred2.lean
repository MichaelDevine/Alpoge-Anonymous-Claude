import Proofs.PolynomialRings.EMatrixLinearNs466
import Proofs.CoreArithmetic.CoreArithmeticNs3812CoreArithmeticEq

set_option autoImplicit false
noncomputable section
namespace ProjectiveVarieties.E
open PolynomialRingsNs1080.MatrixLinearNs1998 PolynomialRingsNs1080.PolynomialRingsNs918 SmoothHypersurfaces SmoothHypersurfaces.EffectiveForm SmoothHypersurfaces.EffectiveForm.PolynomialRingsNs2192
namespace CoreArithmeticNs3812

def IsCoreArithmeticPropPred2 {ι : Type} [Fintype ι] {p k q c m : ℕ} (E e : ℕ) (y : ι → ℂ) (τ : Fin p → ℂ) (f : Fin p → Fin k) (ξ : Fin k → ℂ)
    (z : Fin q → ℂ) (v : Fin q → Fin k → ℂ) (t : Fin c → Fin q → Fin p → ℂ) (π : (Fin m → Fin p) → ℂ) : Prop :=
  EffectiveForm.WittSubspaceNs64 E ξ ∧ f.Injective ∧ τ = ξ ∘ f ∧ π ≠ 0 ∧ (∀ I, IsArtinGaloisExistsPred460 e y (π I)) ∧ (∀ i, ξ i ≠ 0 ∧ IsArtinGaloisExistsPred460 e y (ξ i)) ∧
    (∀ l, z l ≠ 0 ∧ IsArtinGaloisExistsPred460 e y (z l) ∧ EffectiveForm.ComplexAnalyticNs2 e ξ (z l) (v l) ∧ ∀ h a, IsArtinGaloisExistsPred460 e y (t h l a)) ∧
    (∀ h a i, ∑ l, t h l a * (v l i / z l) = if i = f a then 1 else 0) ∧
    CoreArithmeticNs1474 e (fun _ : Unit => (0 : ℂ)) (fun h (u : Option (Fin p) × (Fin m → Fin q)) =>
      artinGaloisDef_752 (u.1.elim 1 τ * convexMeasureDef_624 π (t h ∘ u.2))) (fun _ _ => 0) ∧
    CoreArithmeticNs1474 e y (fun h => Sum.elim (fun u : Option (Fin p) × (Fin m → Fin q) => artinGaloisDef_752 (u.1.elim 1 τ * convexMeasureDef_624 π (t h ∘ u.2)))
      fun l : Fin q ⊕ Fin q => artinGaloisDef_702 (t h (l.elim id id)) (l.elim z fun l => (z l)⁻¹)) fun _ _ => 0

structure PolynomialRingsNs2228 (Γ : CoreArithmeticNs2664) {ι : Γ.α → Type} [∀ a, InjTypeclass (ι a)] (E b k q c m : Γ.α → ℕ) {p : Γ.α → ℕ} (y : ∀ a, ι a → ℂ)
    (τ : ∀ a, Fin (p a) → ℂ) : Prop where
  t : SchemesCurvesNs588 Γ ι
  E : PolynomialRingsNs1072 Γ E
  b : PolynomialRingsNs1072 Γ b
  k : PolynomialRingsNs1072 Γ k
  q : PolynomialRingsNs1072 Γ q
  c : PolynomialRingsNs1072 Γ c
  m : PolynomialRingsNs1072 Γ m
  p : PolynomialRingsNs1072 Γ p
  y : IsPolynomialRingsEqPred490 Γ y
  τ : IsPolynomialRingsEqPred490 Γ τ

variable (K : ArtinGaloisNs206) (M : IsFinrankLePred56) (V : IsPolynomialRingsEqPred574) (R : IsPolynomialRingsEqPred82) (C : IsPolynomialRingsEqPred924) {Γ Δ : CoreArithmeticNs2664} {σ : Δ.α → Γ.α} {ι : Γ.α → Type}
  [∀ a, InjTypeclass (ι a)] {E b k q c m p : Γ.α → ℕ} {y : ∀ a, ι a → ℂ} {τ : ∀ a, Fin (p a) → ℂ} {g : Γ.α → ℂ}

include K
theorem PolynomialRingsNs2228.polynomialRingsDef_2 (h : PolynomialRingsNs2228 Γ E b k q c m y τ) (w : ArtinGaloisNs82 Γ Δ σ) : PolynomialRingsNs2228 Δ (fun e => E (σ e)) (fun e => b (σ e)) (fun e => k (σ e))
    (fun e => q (σ e)) (fun e => c (σ e)) (fun e => m (σ e)) (fun e => y (σ e)) fun e => τ (σ e) :=
  ⟨polynomial_rings_eq_lem_6492 K w h.t, mvpoly_poly_eq_lem_1152 K w h.E, mvpoly_poly_eq_lem_1152 K w h.b, mvpoly_poly_eq_lem_1152 K w h.k, mvpoly_poly_eq_lem_1152 K w h.q, mvpoly_poly_eq_lem_1152 K w h.c, mvpoly_poly_eq_lem_1152 K w h.m, mvpoly_poly_eq_lem_1152 K w h.p, (polynomial_rings_eq_lem_934 K w h.y :), (polynomial_rings_eq_lem_934 K w h.τ :)⟩

theorem matrix_linear_le_lem_2040 (hp : PolynomialRingsNs1072 Γ p) (hτ : IsPolynomialRingsEqPred490 Γ τ) (hg : WittSubspaceNs282 Γ g) : WittSubspaceNs282 Γ fun a => artinGaloisDef_702 (τ a) (g a) :=
  polynomial_rings_eq_lem_5966 (core_arithmetic_eq_lem_526 K (P := fun a => τ a = 0) (fun _ => Classical.propDecidable _) (coeffDef_70 K (artinGaloisDef_1050 K hp) hτ) (lin_indep_iff_of_mvpoly_poly_lem K Γ) hg) fun a => by
    unfold artinGaloisDef_702
    split_ifs <;> rfl

include M
theorem core_arithmetic_le_lem_4728 (hg : WittSubspaceNs282 Γ g) : WittSubspaceNs282 Γ fun a => artinGaloisDef_752 (g a) :=
  core_arithmetic_eq_lem_526 K (P := fun a => g a = 0) (fun _ => Classical.propDecidable _) (eq K hg (absDef_12 K Γ)) (lin_indep_iff_of_mvpoly_poly_lem K Γ) (M.2.1 Γ g g hg hg).1

theorem threeSiteGhzOrWittVar {z : ∀ a, Fin (q a) → ℂ} {t : ∀ a, Fin (q a) → Fin (p a) → ℂ} (hp : PolynomialRingsNs1072 Γ p) (hq : PolynomialRingsNs1072 Γ q) (hz : IsPolynomialRingsEqPred490 Γ z)
    (ht : IsPolynomialRingsEqPred490 Γ fun a (r : Fin (q a) × Fin (p a)) => t a r.1 r.2) : IsPolynomialRingsEqPred490 Γ fun a (l : Fin (q a) ⊕ Fin (q a)) =>
      artinGaloisDef_702 (t a (l.elim id id)) (l.elim (z a) fun l => (z a l)⁻¹) := by
  have s : ∀ {x : ∀ a, Fin (q a) → ℂ}, IsPolynomialRingsEqPred490 Γ x → IsPolynomialRingsEqPred490 Γ fun a l => artinGaloisDef_702 (t a l) (x a l) := fun hx => polynomial_rings_eq_lem_6780 K fun _ σ w l hl =>
    matrix_linear_le_lem_2040 K (τ := fun e => t (σ e) (l e)) (mvpoly_poly_eq_lem_1152 K w hp) (polynomial_rings_ne_zero_lem_414 K (polynomial_rings_eq_lem_934 K w ht :) hl :) (polynomial_rings_eq_lem_1446 K w hx hl :)
  have s2 : IsPolynomialRingsEqPred490 Γ fun a l => (z a l)⁻¹ := (M.2.1 _ _ _ hz hz).1
  exact polynomial_rings_eq_lem_5966 (PolynomialRingsNs2192.derivCoeffSumDef K (artinGaloisDef_1050 K hq) (s hz) (s s2)) (by rintro ⟨a, l | l⟩ <;> rfl)

variable [∀ a, Fintype (ι a)]
omit K M in
include V in
theorem mvpoly_poly_ne_zero_lem_320 (h : PolynomialRingsNs2228 Γ E b k q c m y τ) (hg : WittSubspaceNs282 Γ g) : PolynomialRingsNs1076 Γ fun a => IsArtinGaloisExistsPred460 (b a) (y a) (g a) := (V Γ ι h.t b y g h.b h.y hg).2.1

variable {f : ∀ a, Fin (p a) → Fin (k a)} {ξ : ∀ a, Fin (k a) → ℂ} {z : ∀ a, Fin (q a) → ℂ} {v : ∀ a, Fin (q a) → Fin (k a) → ℂ}
  {t : ∀ a, Fin (c a) → Fin (q a) → Fin (p a) → ℂ} {π : ∀ a, (Fin (m a) → Fin (p a)) → ℂ}

omit M in
include V in
theorem core_arithmetic_eq_lem_856 {l : ∀ a, Fin (q a)} (h : PolynomialRingsNs2228 Γ E b k q c m y τ)
    (ht : IsPolynomialRingsEqPred490 Γ fun a (r : Fin (c a) × Fin (q a) × Fin (p a)) => t a r.1 r.2.1 r.2.2) (hl : PolynomialRingsNs280 Γ l) :
    PolynomialRingsNs1076 Γ fun a => ∀ j i, IsArtinGaloisExistsPred460 (b a) (y a) (t a j (l a) i) :=
  polynomial_rings_eq_lem_3548 K (artinGaloisDef_1050 K h.c) (Φ := fun a j => ∀ i, IsArtinGaloisExistsPred460 (b a) (y a) (t a j (l a) i)) fun _ σ w j hj =>
    polynomial_rings_eq_lem_3548 K (artinGaloisDef_1050 K (mvpoly_poly_eq_lem_1152 K w h.p)) (Φ := fun e i => IsArtinGaloisExistsPred460 (b (σ e)) (y (σ e)) (t (σ e) (j e) (l (σ e)) i)) fun _ _ w' _ hi =>
      (mvpoly_poly_ne_zero_lem_320 V (h.polynomialRingsDef_2 K (computable_eq_lem_48 K w w')) (polynomial_rings_eq_lem_1446 K (computable_eq_lem_48 K w w') ht (coeffDef_30 K (coeffDef_22 K w' hj :) (coeffDef_30 K (coeffDef_22 K (computable_eq_lem_48 K w w') hl :) hi)) :) :)

include V R C
theorem core_arithmetic_eq_lem_13698 (h : PolynomialRingsNs2228 Γ E b k q c m y τ) (hf : PolynomialRingsNs280 Γ f) (hξ : IsPolynomialRingsEqPred490 Γ ξ) (hz : IsPolynomialRingsEqPred490 Γ z)
    (core_arithmetic_eq_lem_15176 : IsPolynomialRingsEqPred490 Γ fun a (r : Fin (q a) × Fin (k a)) => v a r.1 r.2)
    (ht : IsPolynomialRingsEqPred490 Γ fun a (r : Fin (c a) × Fin (q a) × Fin (p a)) => t a r.1 r.2.1 r.2.2) (hπ : IsPolynomialRingsEqPred490 Γ π) :
    PolynomialRingsNs1076 Γ fun a => IsCoreArithmeticPropPred2 (E a) (b a) (y a) (τ a) (f a) (ξ a) (z a) (v a) (t a) (π a) := by
  have yp := artinGaloisDef_1050 K h.p
  have h_eq_hyp_6448 := artinGaloisDef_1050 K h.q
  have coreArithmeticDef_2608 := polynomial_rings_eq_lem_2716 K yp h.m
  have log_eventually_fld := mvpolyPolyIdealDef_200 K (polynomial_rings_eq_lem_7340 K yp) (polynomial_rings_eq_lem_2716 K h_eq_hyp_6448 h.m)
  have s1 := (R Γ (fun a => Fin (k a)) (artinGaloisDef_1050 K h.k) E ξ h.E hξ).1
  have witt_subspace_le_lem_560 := polynomial_rings_eq_lem_3548 K coreArithmeticDef_2608 (Φ := fun a I => IsArtinGaloisExistsPred460 (b a) (y a) (π a I)) fun _ _ w _ hi => (mvpoly_poly_ne_zero_lem_320 V (h.polynomialRingsDef_2 K w) (polynomial_rings_eq_lem_1446 K w hπ hi :) :)
  have core_arithmetic_eq_lem_5898 := polynomial_rings_eq_lem_3548 K (artinGaloisDef_1050 K h.k) (Φ := fun a i => ξ a i ≠ 0 ∧ IsArtinGaloisExistsPred460 (b a) (y a) (ξ a i)) fun _ _ w _ hi =>
    matrix_linear_eq_lem_6810 K (polynomial_rings_ne_zero_lem_12 K (polynomial_rings_eq_lem_1446 K w hξ hi :) :) (mvpoly_poly_ne_zero_lem_320 V (h.polynomialRingsDef_2 K w) (polynomial_rings_eq_lem_1446 K w hξ hi :) :)
  have val_mem_lem_44 := polynomial_rings_eq_lem_3548 K h_eq_hyp_6448 (Φ := fun a l => z a l ≠ 0 ∧ IsArtinGaloisExistsPred460 (b a) (y a) (z a l) ∧ EffectiveForm.ComplexAnalyticNs2 (b a) (ξ a) (z a l) (v a l) ∧
      ∀ j i, IsArtinGaloisExistsPred460 (b a) (y a) (t a j l i)) fun Δ σ w l hl => by
    have x := polynomial_rings_eq_lem_1446 K w hz hl
    have core_arithmetic_le_lem_5742 : IsPolynomialRingsEqPred490 Δ fun e => v (σ e) (l e) := (polynomial_rings_ne_zero_lem_414 K (polynomial_rings_eq_lem_934 K w core_arithmetic_eq_lem_15176 :) hl :)
    exact matrix_linear_eq_lem_6810 K (polynomial_rings_ne_zero_lem_12 K x) (matrix_linear_eq_lem_6810 K (mvpoly_poly_ne_zero_lem_320 V (h.polynomialRingsDef_2 K w) x) (matrix_linear_eq_lem_6810 K
      ((R Δ (fun e => Fin (k (σ e))) (artinGaloisDef_1050 K (mvpoly_poly_eq_lem_1152 K w h.k)) _ _ (mvpoly_poly_eq_lem_1152 K w h.b) (polynomial_rings_eq_lem_934 K w hξ :)).2 _ _ x core_arithmetic_le_lem_5742)
      (core_arithmetic_eq_lem_856 K V (t := fun e => t (σ e)) (h.polynomialRingsDef_2 K w) (polynomial_rings_eq_lem_934 K w ht :) hl)))
  have h_eq_hyp_2210 := polynomial_rings_eq_lem_3548 K (artinGaloisDef_1050 K h.c) (Φ := fun a j => ∀ i l, ∑ r, t a j r i * (v a r l / z a r) = if l = f a i then 1 else 0)
    fun _ σ w j hj => sum_eq_lem_1156 K M (t := fun e => t (σ e) (j e)) (v := fun e => v (σ e)) (mvpoly_poly_eq_lem_1152 K w h.p) (mvpoly_poly_eq_lem_1152 K w h.k) (mvpoly_poly_eq_lem_1152 K w h.q)
      (coeffDef_22 K w hf :) (polynomial_rings_eq_lem_934 K w hz :) (polynomial_rings_eq_lem_934 K w core_arithmetic_eq_lem_15176 :) (polynomial_rings_ne_zero_lem_414 K (polynomial_rings_eq_lem_934 K w ht :) hj :)
  have a : ∀ (Δ : CoreArithmeticNs2664) (σ : Δ.α → Γ.α), ArtinGaloisNs82 Γ Δ σ → ∀ j : ∀ e, Fin (c (σ e)), PolynomialRingsNs280 Δ j →
      IsPolynomialRingsEqPred490 Δ fun e (u : Option (Fin (p (σ e))) × (Fin (m (σ e)) → Fin (q (σ e)))) =>
        artinGaloisDef_752 (u.1.elim 1 (τ (σ e)) * convexMeasureDef_624 (π (σ e)) (t (σ e) (j e) ∘ u.2)) := fun _ σ w j hj =>
    core_arithmetic_le_lem_4728 K M (matrixLinearDef_1116 K (t := fun e => t (σ e) (j e)) (mvpoly_poly_eq_lem_1152 K w h.m) (mvpoly_poly_eq_lem_1152 K w h.p) (polynomial_rings_eq_lem_934 K w h.τ :) (polynomial_rings_eq_lem_934 K w hπ :) (polynomial_rings_ne_zero_lem_414 K (polynomial_rings_eq_lem_934 K w ht :) hj :))
  have h_eq_hyp_860 := C Γ (fun _ => Unit) (polynomial_rings_eq_lem_2682 K Γ) (fun a => Option (Fin (p a)) × (Fin (m a) → Fin (q a))) b c (fun _ _ => 0)
    (fun a j u => artinGaloisDef_752 (u.1.elim 1 (τ a) * convexMeasureDef_624 (π a) (t a j ∘ u.2))) (fun _ _ _ => 0) log_eventually_fld h.b h.c (absDef_12 K _)
    (polynomial_rings_eq_lem_6780 K fun Δ σ w _ hr => (core_arithmetic_eq_lem_4396 K (a Δ σ w _ (polynomial_rings_eq_lem_5398 K hr).1) (polynomial_rings_eq_lem_5398 K hr).2 :)) (absDef_12 K _)
  have h_eq_hyp_3786 := C Γ ι h.t (fun a => (Option (Fin (p a)) × (Fin (m a) → Fin (q a))) ⊕ (Fin (q a) ⊕ Fin (q a))) b c y
    (fun a j => Sum.elim (fun u => artinGaloisDef_752 (u.1.elim 1 (τ a) * convexMeasureDef_624 (π a) (t a j ∘ u.2)))
      fun l => artinGaloisDef_702 (t a j (l.elim id id)) (l.elim (z a) fun l => (z a l)⁻¹)) (fun _ _ _ => 0) (polynomial_rings_eq_lem_4506 K log_eventually_fld (polynomial_rings_eq_lem_4506 K h_eq_hyp_6448 h_eq_hyp_6448)) h.b h.c h.y
    (polynomial_rings_eq_lem_6780 K fun Δ σ w r hr => by
      have j := (polynomial_rings_eq_lem_5398 K hr).1
      have s := core_arithmetic_eq_lem_4396 K (PolynomialRingsNs2192.derivCoeffSumDef K (polynomial_rings_eq_lem_6492 K w log_eventually_fld :) (a Δ σ w _ j) (threeSiteGhzOrWittVar K M (t := fun e => t (σ e) (r e).1) (mvpoly_poly_eq_lem_1152 K w h.p) (mvpoly_poly_eq_lem_1152 K w h.q)
        (polynomial_rings_eq_lem_934 K w hz :) (polynomial_rings_ne_zero_lem_414 K (polynomial_rings_eq_lem_934 K w ht :) j :))) (polynomial_rings_eq_lem_5398 K hr).2
      exact s) (absDef_12 K _)
  have s := matrix_linear_eq_lem_6810 K s1 (matrix_linear_eq_lem_6810 K (inj K h.p hf) (matrix_linear_eq_lem_6810 K (val_iff_lem_150 K yp h.τ (val_mem_lem K hf hξ)) (matrix_linear_eq_lem_6810 K (matrix_linear_not_lem K (coeffDef_70 K coreArithmeticDef_2608 hπ))
    (matrix_linear_eq_lem_6810 K witt_subspace_le_lem_560 (matrix_linear_eq_lem_6810 K core_arithmetic_eq_lem_5898 (matrix_linear_eq_lem_6810 K val_mem_lem_44 (matrix_linear_eq_lem_6810 K h_eq_hyp_2210 (matrix_linear_eq_lem_6810 K h_eq_hyp_860 h_eq_hyp_3786))))))))
  exact s

theorem core_arithmetic_exists_lem_182 (h : PolynomialRingsNs2228 Γ E b k q c m y τ) (hf : PolynomialRingsNs280 Γ f) (hξ : IsPolynomialRingsEqPred490 Γ ξ) (hz : IsPolynomialRingsEqPred490 Γ z)
    (core_arithmetic_eq_lem_15176 : IsPolynomialRingsEqPred490 Γ fun a (r : Fin (q a) × Fin (k a)) => v a r.1 r.2) :
    PolynomialRingsNs1076 Γ fun a => ∃ (t : Fin (c a) → Fin (q a) → Fin (p a) → ℂ) (π : (Fin (m a) → Fin (p a)) → ℂ),
      IsCoreArithmeticPropPred2 (E a) (b a) (y a) (τ a) (f a) (ξ a) (z a) (v a) t π := by
  have s := convexMeasureDef_152 K (mvpolyPolyIdealDef_200 K (artinGaloisDef_1050 K h.c) (mvpolyPolyIdealDef_200 K (artinGaloisDef_1050 K h.q) (artinGaloisDef_1050 K h.p))) (Φ := fun a T => ∃ π : (Fin (m a) → Fin (p a)) → ℂ,
      IsCoreArithmeticPropPred2 (E a) (b a) (y a) (τ a) (f a) (ξ a) (z a) (v a) (fun j l i => T (j, l, i)) π) fun _ σ w T hT =>
    convexMeasureDef_152 K (polynomial_rings_eq_lem_6492 K w (polynomial_rings_eq_lem_2716 K (artinGaloisDef_1050 K h.p) h.m) :) (Φ := fun e π => IsCoreArithmeticPropPred2 (E (σ e)) (b (σ e)) (y (σ e)) (τ (σ e)) (f (σ e)) (ξ (σ e)) (z (σ e)) (v (σ e))
      (fun j l i => T e (j, l, i)) π) fun _ ρ w' _ hπ =>
        core_arithmetic_eq_lem_13698 K M V R C (v := fun e => v (σ (ρ e))) (t := fun e j l i => T (ρ e) (j, l, i)) (h.polynomialRingsDef_2 K (computable_eq_lem_48 K w w'))
          (coeffDef_22 K (computable_eq_lem_48 K w w') hf :) (polynomial_rings_eq_lem_934 K (computable_eq_lem_48 K w w') hξ :) (polynomial_rings_eq_lem_934 K (computable_eq_lem_48 K w w') hz :) (polynomial_rings_eq_lem_934 K (computable_eq_lem_48 K w w') core_arithmetic_eq_lem_15176 :) (polynomial_rings_eq_lem_934 K w' hT :) hπ
  exact polynomial_rings_eq_lem_78 s fun a => ⟨fun ⟨t, r⟩ => ⟨fun u => t u.1 u.2.1 u.2.2, r⟩, fun ⟨_, r⟩ => ⟨_, r⟩⟩

theorem core_arithmetic_exists_lem_1208 (h : PolynomialRingsNs2228 Γ E b k q c m y τ) (hf : PolynomialRingsNs280 Γ f) (hξ : IsPolynomialRingsEqPred490 Γ ξ) :
    PolynomialRingsNs1076 Γ fun a => ∃ (z : Fin (q a) → ℂ) (v : Fin (q a) → Fin (k a) → ℂ) (t : Fin (c a) → Fin (q a) → Fin (p a) → ℂ)
      (π : (Fin (m a) → Fin (p a)) → ℂ), IsCoreArithmeticPropPred2 (E a) (b a) (y a) (τ a) (f a) (ξ a) z v t π := by
  have s := convexMeasureDef_152 K (artinGaloisDef_1050 K h.q) (Φ := fun a z => ∃ (U : Fin (q a) × Fin (k a) → ℂ) (t : Fin (c a) → Fin (q a) → Fin (p a) → ℂ)
      (π : (Fin (m a) → Fin (p a)) → ℂ), IsCoreArithmeticPropPred2 (E a) (b a) (y a) (τ a) (f a) (ξ a) z (fun l i => U (l, i)) t π) fun _ σ w z hz =>
    convexMeasureDef_152 K (polynomial_rings_eq_lem_6492 K w (mvpolyPolyIdealDef_200 K (artinGaloisDef_1050 K h.q) (artinGaloisDef_1050 K h.k)) :) (Φ := fun e U => ∃ (t : Fin (c (σ e)) → Fin (q (σ e)) → Fin (p (σ e)) → ℂ)
      (π : (Fin (m (σ e)) → Fin (p (σ e))) → ℂ), IsCoreArithmeticPropPred2 (E (σ e)) (b (σ e)) (y (σ e)) (τ (σ e)) (f (σ e)) (ξ (σ e)) (z e) (fun l i => U (l, i)) t π)
      fun _ _ w' U hU => core_arithmetic_exists_lem_182 K M V R C (v := fun e l i => U e (l, i)) (h.polynomialRingsDef_2 K (computable_eq_lem_48 K w w')) (coeffDef_22 K (computable_eq_lem_48 K w w') hf :)
        (polynomial_rings_eq_lem_934 K (computable_eq_lem_48 K w w') hξ :) (polynomial_rings_eq_lem_934 K w' hz :) hU
  exact polynomial_rings_eq_lem_78 s fun a => ⟨fun ⟨z, v, r⟩ => ⟨z, fun u => v u.1 u.2, r⟩, fun ⟨z, _, r⟩ => ⟨z, _, r⟩⟩

omit K M V R C in
def WittSubspaceNs304 {ι : Type} [Fintype ι] {p : ℕ} (E e : ℕ) (y : ι → ℂ) (τ : Fin p → ℂ) (k q c m : ℕ) : Prop := ∃ (f : Fin p → Fin k)
  (ξ : Fin k → ℂ) (z : Fin q → ℂ) (v : Fin q → Fin k → ℂ) (t : Fin c → Fin q → Fin p → ℂ) (π : (Fin m → Fin p) → ℂ),
    IsCoreArithmeticPropPred2 E e y τ f ξ z v t π

theorem core_arithmetic_eq_lem_8902 (h : PolynomialRingsNs2228 Γ E b k q c m y τ) : PolynomialRingsNs1076 Γ fun a => WittSubspaceNs304 (E a) (b a) (y a) (τ a) (k a) (q a) (c a) (m a) :=
  IsMvpolyPolyMvpolyLePred2 K (polynomial_rings_eq_lem_2716 K (artinGaloisDef_1050 K h.k) h.p) (Φ := fun a f => ∃ (ξ : Fin (k a) → ℂ) (z : Fin (q a) → ℂ) (v : Fin (q a) → Fin (k a) → ℂ)
      (t : Fin (c a) → Fin (q a) → Fin (p a) → ℂ) (π : (Fin (m a) → Fin (p a)) → ℂ), IsCoreArithmeticPropPred2 (E a) (b a) (y a) (τ a) f ξ z v t π)
    fun _ σ w f hf => convexMeasureDef_152 K (artinGaloisDef_1050 K (mvpoly_poly_eq_lem_1152 K w h.k)) (Φ := fun e ξ => ∃ (z : Fin (q (σ e)) → ℂ) (v : Fin (q (σ e)) → Fin (k (σ e)) → ℂ)
      (t : Fin (c (σ e)) → Fin (q (σ e)) → Fin (p (σ e)) → ℂ) (π : (Fin (m (σ e)) → Fin (p (σ e))) → ℂ),
        IsCoreArithmeticPropPred2 (E (σ e)) (b (σ e)) (y (σ e)) (τ (σ e)) (f e) ξ z v t π) fun _ _ w' _ hξ => core_arithmetic_exists_lem_1208 K M V R C (h.polynomialRingsDef_2 K (computable_eq_lem_48 K w w')) (coeffDef_22 K w' hf :) hξ

theorem core_arithmetic_exists_lem_160 (h : PolynomialRingsNs2228 Γ E b k q b b y τ) : PolynomialRingsNs1076 Γ fun a => ∃ c ≤ b a, ∃ m ≤ b a, WittSubspaceNs304 (E a) (b a) (y a) (τ a) (k a) (q a) c m :=
  polynomial_rings_exists_lem_116 K h.b (Φ := fun a c => ∃ m ≤ b a, WittSubspaceNs304 (E a) (b a) (y a) (τ a) (k a) (q a) c m) fun _ σ w c hc =>
    polynomial_rings_exists_lem_116 K (mvpoly_poly_eq_lem_1152 K w h.b) (Φ := fun e m => WittSubspaceNs304 (E (σ e)) (b (σ e)) (y (σ e)) (τ (σ e)) (k (σ e)) (q (σ e)) (c e) m) fun _ _ w' _ hm =>
      have h' := h.polynomialRingsDef_2 K (computable_eq_lem_48 K w w')
      core_arithmetic_eq_lem_8902 K M V R C ⟨h'.t, h'.E, h'.b, h'.k, h'.q, mvpoly_poly_eq_lem_1152 K w' hc, hm, h'.p, h'.y, h'.τ⟩
end CoreArithmeticNs3812

theorem core_arithmetic_eq_lem_3554 : PolynomialRingsStruct382 → IsPolynomialRingsEqPred108 := by
  intro o Γ ι _ _ t E b p y τ hE hb hp hy hτ
  have K := o.toArtinGaloisNs206
  have h : CoreArithmeticNs3812.PolynomialRingsNs2228 Γ E b b b b b y τ := ⟨t, hE, hb, hb, hb, hb, hb, hp, hy, hτ⟩
  have s := polynomial_rings_exists_lem_116 K hb (Φ := fun a k => ∃ q ≤ b a, ∃ c ≤ b a, ∃ m ≤ b a, CoreArithmeticNs3812.WittSubspaceNs304 (E a) (b a) (y a) (τ a) k q c m) fun _ σ w k hk =>
    polynomial_rings_exists_lem_116 K (mvpoly_poly_eq_lem_1152 K w hb) (Φ := fun e q => ∃ c ≤ b (σ e), ∃ m ≤ b (σ e), CoreArithmeticNs3812.WittSubspaceNs304 (E (σ e)) (b (σ e)) (y (σ e)) (τ (σ e)) (k e) q c m) fun _ _ w' _ hq =>
      have h' := h.polynomialRingsDef_2 K (computable_eq_lem_48 K w w')
      CoreArithmeticNs3812.core_arithmetic_exists_lem_160 K o.more o.val_fld_2642 o.val_fld_3310 o.val_fld_1306 ⟨h'.t, h'.E, h'.b, mvpoly_poly_eq_lem_1152 K w' hk, hq, h'.b, h'.b, h'.p, h'.y, h'.τ⟩
  exact s

end ProjectiveVarieties.E
