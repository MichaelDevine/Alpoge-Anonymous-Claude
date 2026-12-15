import Proofs.PolynomialRings.EffectiveFormFinrankLePred56
import Proofs.PolynomialRings.PolynomialRingsNs2192AbelianHeightsLe

set_option autoImplicit false
noncomputable section
namespace SmoothHypersurfaces.EffectiveForm
open PolynomialRingsNs1080.MatrixLinearNs1998 PolynomialRingsNs1080.PolynomialRingsNs918 PolynomialRingsNs2192
namespace CoreArithmeticNs1234

def IsCoreArithmeticPropPred2 {ι : Type} [Fintype ι] {p c : ℕ} (E b m : ℕ) (y : ι → ℂ) (τ : Fin p → ℂ) (u : Fin c → Fin p → ℂ)
    (v : Fin c → Fin p → Fin p → ℂ) (ξ : Fin c → ℂ) (f : ℂ) : Prop :=
  WittSubspaceNs64 E τ ∧ f ≠ 0 ∧ IsArtinGaloisExistsPred460 b y f ∧ (∀ a, τ a ≠ 0 ∧ IsArtinGaloisExistsPred460 b y (τ a)) ∧
  (∀ j, ξ j ≠ 0 ∧ matrix_linear_eq_lem_128 (u j) (v j) ≠ 0 ∧ IsArtinGaloisExistsPred460 b y (ξ j) ∧ ∀ i, IsArtinGaloisExistsPred460 b y (u j i) ∧ ComplexAnalyticNs2 b τ (u j i) fun a => v j a i) ∧
  CoreArithmeticNs1474 b (fun _ : Unit => (0 : ℂ)) (fun j (i : Option (Fin p)) => matrix_linear_eq_lem_128 (u j) (v j) ^ m / f / i.elim 1 τ) (fun _ _ => 0) ∧
  CoreArithmeticNs1474 b y (fun j => matrix_linear_mem_of_mvpoly_poly_lem_134 ((matrix_linear_eq_lem_128 (u j) (v j) * ξ j) ^ m / f) τ (u j) (ξ j)) fun j => Sum.elim (fun _ => 0) fun _ => (ξ j)⁻¹

structure PolynomialRingsNs2228 (Γ : CoreArithmeticNs2664) {ι : Γ.α → Type} [∀ a, InjTypeclass (ι a)] (E b m c : Γ.α → ℕ) {p : Γ.α → ℕ} (y : ∀ a, ι a → ℂ)
    (τ : ∀ a, Fin (p a) → ℂ) : Prop where
  t : SchemesCurvesNs588 Γ ι
  E : PolynomialRingsNs1072 Γ E
  b : PolynomialRingsNs1072 Γ b
  m : PolynomialRingsNs1072 Γ m
  c : PolynomialRingsNs1072 Γ c
  p : PolynomialRingsNs1072 Γ p
  y : IsPolynomialRingsEqPred490 Γ y
  τ : IsPolynomialRingsEqPred490 Γ τ

variable (K : ArtinGaloisNs206) (M : IsFinrankLePred56) (V : IsPolynomialRingsEqPred574) (R : IsPolynomialRingsEqPred82) (C : IsPolynomialRingsEqPred924) {Γ Δ : CoreArithmeticNs2664} {σ : Δ.α → Γ.α} {ι : Γ.α → Type}
  [∀ a, InjTypeclass (ι a)] {E b m c p : Γ.α → ℕ} {y : ∀ a, ι a → ℂ} {τ : ∀ a, Fin (p a) → ℂ} {f g : Γ.α → ℂ}

include M in
theorem val_iff_lem_160 (hf : WittSubspaceNs282 Γ f) (hg : WittSubspaceNs282 Γ g) : WittSubspaceNs282 Γ fun a => f a / g a := (M.2.1 Γ f g hf hg).2
include M in
theorem core_arithmetic_iff_lem_206 (hf : WittSubspaceNs282 Γ f) : WittSubspaceNs282 Γ fun a => (f a)⁻¹ := (M.2.1 Γ f f hf hf).1

include K
theorem PolynomialRingsNs2228.polynomialRingsDef_2 (h : PolynomialRingsNs2228 Γ E b m c y τ) (w : ArtinGaloisNs82 Γ Δ σ) : PolynomialRingsNs2228 Δ (fun e => E (σ e)) (fun e => b (σ e)) (fun e => m (σ e))
    (fun e => c (σ e)) (fun e => y (σ e)) fun e => τ (σ e) :=
  ⟨polynomial_rings_eq_lem_6492 K w h.t, mvpoly_poly_eq_lem_1152 K w h.E, mvpoly_poly_eq_lem_1152 K w h.b, mvpoly_poly_eq_lem_1152 K w h.m, mvpoly_poly_eq_lem_1152 K w h.c, mvpoly_poly_eq_lem_1152 K w h.p, (polynomial_rings_eq_lem_934 K w h.y :), (polynomial_rings_eq_lem_934 K w h.τ :)⟩

include M
theorem matrix_det_eq_lem_54 {u : ∀ a, Fin (p a) → ℂ} {v : ∀ a, Fin (p a) → Fin (p a) → ℂ} (hp : PolynomialRingsNs1072 Γ p) (hu : IsPolynomialRingsEqPred490 Γ u)
    (core_arithmetic_eq_lem_15176 : IsPolynomialRingsEqPred490 Γ fun a (q : Fin (p a) × Fin (p a)) => v a q.1 q.2) : WittSubspaceNs282 Γ fun a => matrix_linear_eq_lem_128 (u a) (v a) :=
  M.2.2.2 Γ p (fun a q => v a q.1 q.2 / u a q.2) hp
    (polynomial_rings_eq_lem_6780 K fun _ _ w _ hq => (val_iff_lem_160 M (polynomial_rings_eq_lem_1446 K w core_arithmetic_eq_lem_15176 hq :) (polynomial_rings_eq_lem_1446 K w hu (polynomial_rings_eq_lem_5398 K hq).2 :) :))

theorem abs_lt_lem_418 {u : ∀ a, Fin (p a) → ℂ} (hp : PolynomialRingsNs1072 Γ p) (hf : WittSubspaceNs282 Γ f) (hτ : IsPolynomialRingsEqPred490 Γ τ) (hu : IsPolynomialRingsEqPred490 Γ u) (hg : WittSubspaceNs282 Γ g) :
    IsPolynomialRingsEqPred490 Γ fun a => matrix_linear_mem_of_mvpoly_poly_lem_134 (f a) (τ a) (u a) (g a) := by
  have y := artinGaloisDef_1050 K hp
  have s1 : IsPolynomialRingsEqPred490 Γ fun a (i : Option (Fin (p a))) => f a / i.elim 1 (τ a) :=
    val_iff_lem_160 M (mvpolyPolyIdealDef_116 K (polynomial_rings_eq_lem_68 K Γ fun a => Option (Fin (p a))) hf) (polynomial_rings_eq_lem_1552 K y hτ)
  have s2 : IsPolynomialRingsEqPred490 Γ fun a i => (u a i)⁻¹ := core_arithmetic_iff_lem_206 M hu
  have s := derivCoeffSumDef K (polynomial_rings_eq_lem_7340 K y) s1 (polynomial_rings_eq_lem_5970 K (polynomial_rings_eq_lem_4506 K y y) (derivCoeffSumDef K y hu s2) (core_arithmetic_iff_lem_206 M hg))
  exact s

theorem combinatoricsGraphDef_40 (hp : PolynomialRingsNs1072 Γ p) (hg : WittSubspaceNs282 Γ g) : IsPolynomialRingsEqPred490 Γ fun a =>
    (Sum.elim (fun _ => 0) fun _ => (g a)⁻¹ : Option (Fin (p a)) ⊕ Option (Fin (p a) ⊕ Fin (p a)) → ℂ) :=
  derivCoeffSumDef K (polynomial_rings_eq_lem_7340 K (artinGaloisDef_1050 K hp)) (x := fun _ _ => 0) (z := fun a (_ : Option (Fin (p a) ⊕ Fin (p a))) => (g a)⁻¹) (absDef_12 K _)
    (mvpolyPolyIdealDef_116 K (polynomial_rings_eq_lem_68 K Γ fun a => Option (Fin (p a) ⊕ Fin (p a))) (core_arithmetic_iff_lem_206 M hg))

variable [∀ a, Fintype (ι a)]
omit K M in
include V in
theorem mvpoly_poly_ne_zero_lem_320 (h : PolynomialRingsNs2228 Γ E b m c y τ) (hf : WittSubspaceNs282 Γ f) : PolynomialRingsNs1076 Γ fun a => IsArtinGaloisExistsPred460 (b a) (y a) (f a) := (V Γ ι h.t b y f h.b h.y hf).2.1

omit M in
include V R in
theorem IsMvpolyPolyCoeffNeZeroPred {u : ∀ a, Fin (p a) → ℂ} {v : ∀ a, Fin (p a) → Fin (p a) → ℂ} (h : PolynomialRingsNs2228 Γ E b m c y τ) (hu : IsPolynomialRingsEqPred490 Γ u)
    (core_arithmetic_eq_lem_15176 : IsPolynomialRingsEqPred490 Γ fun a (q : Fin (p a) × Fin (p a)) => v a q.1 q.2) :
    PolynomialRingsNs1076 Γ fun a => ∀ i, IsArtinGaloisExistsPred460 (b a) (y a) (u a i) ∧ ComplexAnalyticNs2 (b a) (τ a) (u a i) fun l => v a l i :=
  polynomial_rings_eq_lem_3548 K (artinGaloisDef_1050 K h.p) (Φ := fun a i => IsArtinGaloisExistsPred460 (b a) (y a) (u a i) ∧ ComplexAnalyticNs2 (b a) (τ a) (u a i) fun l => v a l i) fun Δ σ w i hi => by
    have h' := h.polynomialRingsDef_2 K w
    have x := polynomial_rings_eq_lem_1446 K w hu hi
    have z : IsPolynomialRingsEqPred490 Δ fun e l => v (σ e) l (i e) := polynomial_rings_eq_lem_6780 K fun _ _ w' _ hl => (polynomial_rings_eq_lem_1446 K (computable_eq_lem_48 K w w') core_arithmetic_eq_lem_15176 (coeffDef_30 K hl (coeffDef_22 K w' hi :) :) :)
    exact matrix_linear_eq_lem_6810 K (mvpoly_poly_ne_zero_lem_320 V h' x) ((R Δ (fun e => Fin (p (σ e))) (artinGaloisDef_1050 K h'.p) _ _ h'.b h'.τ).2 _ _ x z)

variable {u : ∀ a, Fin (c a) → Fin (p a) → ℂ} {v : ∀ a, Fin (c a) → Fin (p a) → Fin (p a) → ℂ} {ξ : ∀ a, Fin (c a) → ℂ}
include V R C

theorem core_arithmetic_eq_lem_13698 (h : PolynomialRingsNs2228 Γ E b m c y τ) (hu : IsPolynomialRingsEqPred490 Γ fun a (q : Fin (c a) × Fin (p a)) => u a q.1 q.2)
    (core_arithmetic_eq_lem_15176 : IsPolynomialRingsEqPred490 Γ fun a (q : Fin (c a) × Fin (p a) × Fin (p a)) => v a q.1 q.2.1 q.2.2) (hξ : IsPolynomialRingsEqPred490 Γ ξ) (hf : WittSubspaceNs282 Γ f) :
    PolynomialRingsNs1076 Γ fun a => IsCoreArithmeticPropPred2 (E a) (b a) (m a) (y a) (τ a) (u a) (v a) (ξ a) (f a) := by
  have yp := artinGaloisDef_1050 K h.p
  have matrix_eq_zero_lem_168 : IsPolynomialRingsEqPred490 Γ fun a j => matrix_linear_eq_lem_128 (u a j) (v a j) := polynomial_rings_eq_lem_6780 K fun _ σ w j hj =>
    matrix_det_eq_lem_54 K M (u := fun e => u (σ e) (j e)) (v := fun e => v (σ e) (j e)) (mvpoly_poly_eq_lem_1152 K w h.p) (polynomial_rings_ne_zero_lem_414 K (polynomial_rings_eq_lem_934 K w hu :) hj :)
      (polynomial_rings_ne_zero_lem_414 K (polynomial_rings_eq_lem_934 K w core_arithmetic_eq_lem_15176 :) hj :)
  have s1 := (R Γ (fun a => Fin (p a)) yp E τ h.E h.τ).1
  have s2 := polynomial_rings_eq_lem_3548 K yp (Φ := fun a i => τ a i ≠ 0 ∧ IsArtinGaloisExistsPred460 (b a) (y a) (τ a i)) fun _ _ w _ hi =>
    matrix_linear_eq_lem_6810 K (polynomial_rings_ne_zero_lem_12 K (polynomial_rings_eq_lem_1446 K w h.τ hi :) :) (mvpoly_poly_ne_zero_lem_320 V (h.polynomialRingsDef_2 K w) (polynomial_rings_eq_lem_1446 K w h.τ hi :) :)
  have witt_subspace_eq_lem_2272 := polynomial_rings_eq_lem_3548 K (artinGaloisDef_1050 K h.c) (Φ := fun a j => ξ a j ≠ 0 ∧ matrix_linear_eq_lem_128 (u a j) (v a j) ≠ 0 ∧ IsArtinGaloisExistsPred460 (b a) (y a) (ξ a j) ∧
      ∀ i, IsArtinGaloisExistsPred460 (b a) (y a) (u a j i) ∧ ComplexAnalyticNs2 (b a) (τ a) (u a j i) fun l => v a j l i) fun _ σ w j hj =>
    matrix_linear_eq_lem_6810 K (polynomial_rings_ne_zero_lem_12 K (polynomial_rings_eq_lem_1446 K w hξ hj :) :) (matrix_linear_eq_lem_6810 K (polynomial_rings_ne_zero_lem_12 K (polynomial_rings_eq_lem_1446 K w matrix_eq_zero_lem_168 hj :) :) (matrix_linear_eq_lem_6810 K (mvpoly_poly_ne_zero_lem_320 V (h.polynomialRingsDef_2 K w) (polynomial_rings_eq_lem_1446 K w hξ hj :) :)
      (IsMvpolyPolyCoeffNeZeroPred K V R (u := fun e => u (σ e) (j e)) (v := fun e => v (σ e) (j e)) (h.polynomialRingsDef_2 K w) (polynomial_rings_ne_zero_lem_414 K (polynomial_rings_eq_lem_934 K w hu :) hj :)
        (polynomial_rings_ne_zero_lem_414 K (polynomial_rings_eq_lem_934 K w core_arithmetic_eq_lem_15176 :) hj :))))
  have witt_subspace_eq_lem_3180 := C Γ (fun _ => Unit) (polynomial_rings_eq_lem_2682 K Γ) (fun a => Option (Fin (p a))) b c (fun _ _ => 0)
    (fun a j i => matrix_linear_eq_lem_128 (u a j) (v a j) ^ m a / f a / i.elim 1 (τ a)) (fun _ _ _ => 0) (polynomial_rings_eq_lem_7340 K yp) h.b h.c (absDef_12 K _)
    (polynomial_rings_eq_lem_6780 K fun _ _ w _ hq => (val_iff_lem_160 M (val_iff_lem_160 M (tensorPower K (polynomial_rings_eq_lem_1446 K w matrix_eq_zero_lem_168 (polynomial_rings_eq_lem_5398 K hq).1 :) (mvpoly_poly_eq_lem_1152 K w h.m)) (mvpolyPolyIdealDef_116 K w hf))
      (polynomial_rings_eq_lem_1446 K w (polynomial_rings_eq_lem_1552 K yp h.τ) (polynomial_rings_eq_lem_5398 K hq).2 :) :)) (absDef_12 K _)
  have witt_subspace_le_lem_560 := C Γ ι h.t (fun a => Option (Fin (p a)) ⊕ Option (Fin (p a) ⊕ Fin (p a))) b c y
    (fun a j => matrix_linear_mem_of_mvpoly_poly_lem_134 ((matrix_linear_eq_lem_128 (u a j) (v a j) * ξ a j) ^ m a / f a) (τ a) (u a j) (ξ a j))
    (fun a j => Sum.elim (fun _ => 0) fun _ => (ξ a j)⁻¹) (polynomial_rings_eq_lem_4506 K (polynomial_rings_eq_lem_7340 K yp) (polynomial_rings_eq_lem_7340 K (polynomial_rings_eq_lem_4506 K yp yp))) h.b h.c h.y
    (polynomial_rings_eq_lem_6780 K fun _ _ w _ hq => by
      have j := (polynomial_rings_eq_lem_5398 K hq).1
      have x := polynomial_rings_eq_lem_1446 K w hξ j
      have s := core_arithmetic_eq_lem_4396 K (abs_lt_lem_418 K M (mvpoly_poly_eq_lem_1152 K w h.p) (val_iff_lem_160 M (tensorPower K (core_arithmetic_le_lem_90 K (polynomial_rings_eq_lem_1446 K w matrix_eq_zero_lem_168 j :) x) (mvpoly_poly_eq_lem_1152 K w h.m)) (mvpolyPolyIdealDef_116 K w hf)) (polynomial_rings_eq_lem_934 K w h.τ :)
        (polynomial_rings_ne_zero_lem_414 K (polynomial_rings_eq_lem_934 K w hu :) j :) x) (polynomial_rings_eq_lem_5398 K hq).2
      exact s)
    (polynomial_rings_eq_lem_6780 K fun _ _ w _ hq => (core_arithmetic_eq_lem_4396 K (combinatoricsGraphDef_40 K M (mvpoly_poly_eq_lem_1152 K w h.p) (polynomial_rings_eq_lem_1446 K w hξ (polynomial_rings_eq_lem_5398 K hq).1 :)) (polynomial_rings_eq_lem_5398 K hq).2 :))
  have s := matrix_linear_eq_lem_6810 K s1 (matrix_linear_eq_lem_6810 K (polynomial_rings_ne_zero_lem_12 K hf) (matrix_linear_eq_lem_6810 K (mvpoly_poly_ne_zero_lem_320 V h hf) (matrix_linear_eq_lem_6810 K s2 (matrix_linear_eq_lem_6810 K witt_subspace_eq_lem_2272 (matrix_linear_eq_lem_6810 K witt_subspace_eq_lem_3180 witt_subspace_le_lem_560)))))
  exact s

theorem core_arithmetic_exists_lem_182 (h : PolynomialRingsNs2228 Γ E b m c y τ) (hu : IsPolynomialRingsEqPred490 Γ fun a (q : Fin (c a) × Fin (p a)) => u a q.1 q.2)
    (core_arithmetic_eq_lem_15176 : IsPolynomialRingsEqPred490 Γ fun a (q : Fin (c a) × Fin (p a) × Fin (p a)) => v a q.1 q.2.1 q.2.2) :
    PolynomialRingsNs1076 Γ fun a => ∃ ξ f, IsCoreArithmeticPropPred2 (E a) (b a) (m a) (y a) (τ a) (u a) (v a) ξ f :=
  convexMeasureDef_152 K (artinGaloisDef_1050 K h.c) (Φ := fun a ξ => ∃ f, IsCoreArithmeticPropPred2 (E a) (b a) (m a) (y a) (τ a) (u a) (v a) ξ f) fun _ σ w ξ hξ =>
    wittSubspaceDef_1026 K (Φ := fun e f => IsCoreArithmeticPropPred2 (E (σ e)) (b (σ e)) (m (σ e)) (y (σ e)) (τ (σ e)) (u (σ e)) (v (σ e)) (ξ e) f)
      fun _ ρ w' _ hf => core_arithmetic_eq_lem_13698 K M V R C (u := fun e => u (σ (ρ e))) (v := fun e => v (σ (ρ e))) (ξ := fun e => ξ (ρ e))
        (h.polynomialRingsDef_2 K (computable_eq_lem_48 K w w')) (polynomial_rings_eq_lem_934 K (computable_eq_lem_48 K w w') hu :) (polynomial_rings_eq_lem_934 K (computable_eq_lem_48 K w w') core_arithmetic_eq_lem_15176 :) (polynomial_rings_eq_lem_934 K w' hξ :) hf

theorem core_arithmetic_exists_lem_1208 (h : PolynomialRingsNs2228 Γ E b m c y τ) : PolynomialRingsNs1076 Γ fun a => ∃ (u : Fin (c a) → Fin (p a) → ℂ) (v : _) (ξ : _) (f : ℂ),
    IsCoreArithmeticPropPred2 (E a) (b a) (m a) (y a) (τ a) u v ξ f := by
  have yp := artinGaloisDef_1050 K h.p
  have absDef_186 := artinGaloisDef_1050 K h.c
  have s := convexMeasureDef_152 K (mvpolyPolyIdealDef_200 K absDef_186 yp) (Φ := fun a U => ∃ W : Fin (c a) × Fin (p a) × Fin (p a) → ℂ, ∃ ξ f,
      IsCoreArithmeticPropPred2 (E a) (b a) (m a) (y a) (τ a) (fun j i => U (j, i)) (fun j l i => W (j, l, i)) ξ f) fun _ σ w U hU =>
    convexMeasureDef_152 K (polynomial_rings_eq_lem_6492 K w (mvpolyPolyIdealDef_200 K absDef_186 (mvpolyPolyIdealDef_200 K yp yp)) :) (Φ := fun e W => ∃ ξ f, IsCoreArithmeticPropPred2 (E (σ e)) (b (σ e)) (m (σ e)) (y (σ e)) (τ (σ e))
      (fun j i => U e (j, i)) (fun j l i => W (j, l, i)) ξ f) fun _ ρ w' W hW =>
        core_arithmetic_exists_lem_182 K M V R C (u := fun e j i => U (ρ e) (j, i)) (v := fun e j l i => W e (j, l, i)) (h.polynomialRingsDef_2 K (computable_eq_lem_48 K w w'))
          (polynomial_rings_eq_lem_934 K w' hU :) hW
  exact polynomial_rings_eq_lem_78 s fun a => ⟨fun ⟨u, v, r⟩ => ⟨fun q => u q.1 q.2, fun q => v q.1 q.2.1 q.2.2, r⟩, fun ⟨_, _, r⟩ => ⟨_, _, r⟩⟩
end CoreArithmeticNs1234

theorem cont_eq_lem_254 : ArtinGaloisNs206 → IsFinrankLePred56 → IsPolynomialRingsEqPred574 → IsPolynomialRingsEqPred82 → IsPolynomialRingsEqPred924 → IsPolynomialRingsEqPred1236 := by
  intro K M V R C Γ ι _ _ t E b p y τ hE hb hp hy hτ
  have s := polynomial_rings_exists_lem_116 K hb (Φ := fun a c => ∃ m ≤ b a, ∃ (u : Fin c → Fin (p a) → ℂ) (v : _) (ξ : _) (f : ℂ),
      CoreArithmeticNs1234.IsCoreArithmeticPropPred2 (E a) (b a) m (y a) (τ a) u v ξ f) fun _ σ w c hc =>
    polynomial_rings_exists_lem_116 K (mvpoly_poly_eq_lem_1152 K w hb) (Φ := fun e m => ∃ (u : Fin (c e) → Fin (p (σ e)) → ℂ) (v : _) (ξ : _) (f : ℂ),
      CoreArithmeticNs1234.IsCoreArithmeticPropPred2 (E (σ e)) (b (σ e)) m (y (σ e)) (τ (σ e)) u v ξ f) fun _ ρ w' _ hm =>
        CoreArithmeticNs1234.core_arithmetic_exists_lem_1208 K M V R C (y := fun e => y (σ (ρ e))) (τ := fun e => τ (σ (ρ e)))
          ⟨polynomial_rings_eq_lem_6492 K (computable_eq_lem_48 K w w') t, mvpoly_poly_eq_lem_1152 K (computable_eq_lem_48 K w w') hE, mvpoly_poly_eq_lem_1152 K (computable_eq_lem_48 K w w') hb, hm, mvpoly_poly_eq_lem_1152 K w' hc, mvpoly_poly_eq_lem_1152 K (computable_eq_lem_48 K w w') hp,
            (polynomial_rings_eq_lem_934 K (computable_eq_lem_48 K w w') hy :), (polynomial_rings_eq_lem_934 K (computable_eq_lem_48 K w w') hτ :)⟩
  exact s

end SmoothHypersurfaces.EffectiveForm
