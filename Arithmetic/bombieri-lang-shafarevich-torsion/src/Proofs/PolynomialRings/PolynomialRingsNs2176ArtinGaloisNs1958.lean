import Proofs.CoreArithmetic.ECoreArithmeticPred2
import Proofs.PolynomialRings.PolynomialRingsNs692PolynomialRings1072
import Proofs.PolynomialRings.PolynomialRingsNs1754WittSubspaceEq

set_option autoImplicit false
noncomputable section
namespace ProjectiveVarieties.C.PolynomialRingsNs2176
open MvPolynomial PolynomialRingsNs1080.MatrixLinearNs1998 PolynomialRingsNs1080.PolynomialRingsNs918 SmoothHypersurfaces SmoothHypersurfaces.EffectiveForm SmoothHypersurfaces.EffectiveForm.PolynomialRingsNs2192 ProjectiveVarieties.E

section
variable {N r : ℕ} {J : Type} (Z Z' : Set ℂ) (e k : ℕ) (G : J → CombinatoricsGraphNs8 N ℂ) (χ : CombinatoricsGraphNs8 r ℂ) (a₀ : CombinatoricsGraphNs8 N ℂ) (a : Fin r → CombinatoricsGraphNs8 N ℂ) (f : Fin N → CombinatoricsGraphNs8 r ℂ) (x : Fin N → ℂ) (t : Fin r → ℂ)
def ArtinGaloisNs1958 : Prop := ArtinGaloisNs1088 G x ∧ eval x a₀ ≠ 0 ∧ ∀ o, eval x (a o) = eval x a₀ * t o
def IsArtinGaloisEqPred476 : Prop := eval t χ = 0 ∧ ∀ u : Fin N × Fin N, x u.1 * eval t (f u.2) = x u.2 * eval t (f u.1)
def AbelianHeightsNs314 : Prop := χ ≠ 0 ∧ ArtinGaloisNs846 Z k χ ∧ (a₀.IsHomogeneous e ∧ ArtinGaloisNs846 Z' k a₀) ∧ (∀ o, (a o).IsHomogeneous e ∧ ArtinGaloisNs846 Z' k (a o)) ∧ (∀ i, ArtinGaloisNs846 Z' k (f i)) ∧
  (∀ x t, ArtinGaloisNs1958 G a₀ a x t → IsArtinGaloisEqPred476 χ f x t) ∧ ∃ x t, ArtinGaloisNs1958 G a₀ a x t ∧ ∃ i, eval t (f i) ≠ 0
def SchemesCurvesNs650 : Prop := ∃ (a : Fin r → CombinatoricsGraphNs8 N ℂ) (f : Fin N → CombinatoricsGraphNs8 r ℂ), AbelianHeightsNs314 Z Z' e k G χ a₀ a f
end

structure PolynomialRingsNs2228 (Γ : CoreArithmeticNs2664) {J : Γ.α → Type} [∀ z, InjTypeclass (J z)] {N : Γ.α → ℕ} (r e k : Γ.α → ℕ) (Z Z' : Γ.α → Set ℂ) (G : ∀ z, J z → CombinatoricsGraphNs8 (N z) ℂ) : Prop where
  t : SchemesCurvesNs588 Γ J
  N : PolynomialRingsNs1072 Γ N
  r : PolynomialRingsNs1072 Γ r
  e : PolynomialRingsNs1072 Γ e
  k : PolynomialRingsNs1072 Γ k
  Z : MatrixLinearNs466 Γ Z
  Z' : MatrixLinearNs466 Γ Z'
  G : CombinatoricsGraphNs812 Γ G

variable (K : ArtinGaloisNs206) (supp_coeff_eq_lem_2 : IsMvpolyPolyCoeffEqZeroPred) (pf : IsMvpolyPolyEqPred120) {Γ Δ : CoreArithmeticNs2664} {σ : Δ.α → Γ.α} {J : Γ.α → Type} [∀ z, InjTypeclass (J z)] {N r e k : Γ.α → ℕ} {Z Z' : Γ.α → Set ℂ} {G : ∀ z, J z → CombinatoricsGraphNs8 (N z) ℂ}
  {χ : ∀ z, CombinatoricsGraphNs8 (r z) ℂ} {a₀ : ∀ z, CombinatoricsGraphNs8 (N z) ℂ} {a : ∀ z, Fin (r z) → CombinatoricsGraphNs8 (N z) ℂ} {f : ∀ z, Fin (N z) → CombinatoricsGraphNs8 (r z) ℂ} {x : ∀ z, Fin (N z) → ℂ} {t : ∀ z, Fin (r z) → ℂ}
include K
theorem PolynomialRingsNs2228.polynomialRingsDef_2 (h : PolynomialRingsNs2228 Γ r e k Z Z' G) (w : ArtinGaloisNs82 Γ Δ σ) : PolynomialRingsNs2228 Δ (fun b => r (σ b)) (fun b => e (σ b)) (fun b => k (σ b)) (fun b => Z (σ b)) (fun b => Z' (σ b)) fun b => G (σ b) :=
  ⟨polynomial_rings_eq_lem_6492 K w h.t, mvpoly_poly_eq_lem_1152 K w h.N, mvpoly_poly_eq_lem_1152 K w h.r, mvpoly_poly_eq_lem_1152 K w h.e, mvpoly_poly_eq_lem_1152 K w h.k, (pS K w h.Z :), (pS K w h.Z' :), (PolynomialRingsNs692.mvpoly_poly_eq_lem_222 K w h.G :)⟩
include supp_coeff_eq_lem_2 in
theorem sum_eq_lem_2258 (hN : PolynomialRingsNs1072 Γ N) (IsConvexMeasureExistsPred82 : MatrixLinearNs466 Γ Z) (h : CoreArithmeticNs1462 Γ a₀) (hk : PolynomialRingsNs1072 Γ k) : (PolynomialRingsNs1076 Γ fun z => ArtinGaloisNs846 (Z z) (k z) (a₀ z)) ∧ (PolynomialRingsNs1076 Γ fun z => (a₀ z).IsHomogeneous (k z)) ∧ PolynomialRingsNs1076 Γ fun z => a₀ z = 0 :=
  ((supp_coeff_eq_lem_2.1 Γ _ (artinGaloisDef_1050 K hN)).2 Z a₀ k IsConvexMeasureExistsPred82 h hk).2
include pf
theorem ev (hN : PolynomialRingsNs1072 Γ N) (h : CoreArithmeticNs1462 Γ a₀) (hx : IsPolynomialRingsEqPred490 Γ x) : WittSubspaceNs282 Γ fun z => eval (x z) (a₀ z) := ((pf.1 Γ _ (artinGaloisDef_1050 K hN)).2.2.1 a₀ a₀ h h).2.2.2.2 x hx
theorem polynomial_rings_exists_lem_48 (h : PolynomialRingsNs2228 Γ r e k Z Z' G) (hχ : CoreArithmeticNs1462 Γ χ) (hf : CombinatoricsGraphNs812 Γ f) (hx : IsPolynomialRingsEqPred490 Γ x) (ht : IsPolynomialRingsEqPred490 Γ t) : (PolynomialRingsNs1076 Γ fun z => IsArtinGaloisEqPred476 (χ z) (f z) (x z) (t z)) ∧ PolynomialRingsNs1076 Γ fun z => ∃ i, eval (t z) (f z i) ≠ 0 := by
  have v : IsPolynomialRingsEqPred490 Γ fun z i => eval (t z) (f z i) := polynomial_rings_eq_lem_6780 K fun _ _ w _ hi => ev K pf (mvpoly_poly_eq_lem_1152 K w h.r) (PolynomialRingsNs692.polynomialRingsDef_1072 K w hf hi) (polynomial_rings_eq_lem_934 K w ht :)
  exact ⟨matrix_linear_eq_lem_6810 K (eq K (ev K pf h.r hχ ht) (absDef_12 K Γ)) (polynomial_rings_eq_lem_3548 K (mvpolyPolyIdealDef_200 K (artinGaloisDef_1050 K h.N) (artinGaloisDef_1050 K h.N)) (Φ := fun z u => x z u.1 * eval (t z) (f z u.2) = x z u.2 * eval (t z) (f z u.1))
    fun _ _ w _ hu => eq K (core_arithmetic_le_lem_90 K (polynomial_rings_eq_lem_1446 K w hx (polynomial_rings_eq_lem_5398 K hu).1 :) (polynomial_rings_eq_lem_1446 K w v (polynomial_rings_eq_lem_5398 K hu).2 :)) (core_arithmetic_le_lem_90 K (polynomial_rings_eq_lem_1446 K w hx (polynomial_rings_eq_lem_5398 K hu).2 :) (polynomial_rings_eq_lem_1446 K w v (polynomial_rings_eq_lem_5398 K hu).1 :))),
    CoreArithmeticNs3812.IsMvpolyPolyMvpolyLePred2 K (artinGaloisDef_1050 K h.N) (Φ := fun z i => eval (t z) (f z i) ≠ 0) fun _ _ w _ hi => polynomial_rings_ne_zero_lem_12 K (polynomial_rings_eq_lem_1446 K w v hi :)⟩
variable [∀ z, Fintype (J z)]
theorem polynomial_rings_eq_lem_6110 (h : PolynomialRingsNs2228 Γ r e k Z Z' G) (h0 : CoreArithmeticNs1462 Γ a₀) (ha : CombinatoricsGraphNs812 Γ a) (hx : IsPolynomialRingsEqPred490 Γ x) (ht : IsPolynomialRingsEqPred490 Γ t) : PolynomialRingsNs1076 Γ fun z => ArtinGaloisNs1958 (G z) (a₀ z) (a z) (x z) (t z) :=
  matrix_linear_eq_lem_6810 K (matrix_linear_eq_lem_6810 K (matrix_linear_not_lem K (CoreArithmeticNs3812.coeffDef_70 K (artinGaloisDef_1050 K h.N) hx)) (polynomial_rings_eq_lem_3548 K h.t (Φ := fun z j => eval (x z) (G z j) = 0) fun _ _ w _ hj =>
    eq K (ev K pf (mvpoly_poly_eq_lem_1152 K w h.N) (PolynomialRingsNs692.polynomialRingsDef_1072 K w h.G hj) (polynomial_rings_eq_lem_934 K w hx :)) (absDef_12 K _))) (matrix_linear_eq_lem_6810 K (polynomial_rings_ne_zero_lem_12 K (ev K pf h.N h0 hx))
      (polynomial_rings_eq_lem_3548 K (artinGaloisDef_1050 K h.r) (Φ := fun z o => eval (x z) (a z o) = eval (x z) (a₀ z) * t z o) fun _ _ w _ ho =>
        eq K (ev K pf (mvpoly_poly_eq_lem_1152 K w h.N) (PolynomialRingsNs692.polynomialRingsDef_1072 K w ha ho) (polynomial_rings_eq_lem_934 K w hx :)) (core_arithmetic_le_lem_90 K (mvpolyPolyIdealDef_116 K w (ev K pf h.N h0 hx) :) (polynomial_rings_eq_lem_1446 K w ht ho :))))
include supp_coeff_eq_lem_2
theorem IsMvpolyPolyCardExistsPred10 (h : PolynomialRingsNs2228 Γ r e k Z Z' G) (hχ : CoreArithmeticNs1462 Γ χ) (h0 : CoreArithmeticNs1462 Γ a₀) (ha : CombinatoricsGraphNs812 Γ a) (hf : CombinatoricsGraphNs812 Γ f) : PolynomialRingsNs1076 Γ fun z => AbelianHeightsNs314 (Z z) (Z' z) (e z) (k z) (G z) (χ z) (a₀ z) (a z) (f z) := by
  have witt_subspace_eq_lem_3180 := polynomial_rings_eq_lem_3548 K (artinGaloisDef_1050 K h.r) (Φ := fun z o => (a z o).IsHomogeneous (e z) ∧ ArtinGaloisNs846 (Z' z) (k z) (a z o)) fun _ _ w _ ho =>
    matrix_linear_eq_lem_6810 K (sum_eq_lem_2258 K supp_coeff_eq_lem_2 (mvpoly_poly_eq_lem_1152 K w h.N) (h.polynomialRingsDef_2 K w).Z' (PolynomialRingsNs692.polynomialRingsDef_1072 K w ha ho) (mvpoly_poly_eq_lem_1152 K w h.e)).2.1 (sum_eq_lem_2258 K supp_coeff_eq_lem_2 (mvpoly_poly_eq_lem_1152 K w h.N) (h.polynomialRingsDef_2 K w).Z' (PolynomialRingsNs692.polynomialRingsDef_1072 K w ha ho) (mvpoly_poly_eq_lem_1152 K w h.k)).1
  have witt_subspace_le_lem_560 := polynomial_rings_eq_lem_3548 K (artinGaloisDef_1050 K h.N) (Φ := fun z i => ArtinGaloisNs846 (Z' z) (k z) (f z i)) fun _ _ w _ hi => (sum_eq_lem_2258 K supp_coeff_eq_lem_2 (mvpoly_poly_eq_lem_1152 K w h.r) (h.polynomialRingsDef_2 K w).Z' (PolynomialRingsNs692.polynomialRingsDef_1072 K w hf hi) (mvpoly_poly_eq_lem_1152 K w h.k)).1
  have core_arithmetic_eq_lem_5898 := IsIntegralExistsPred K (artinGaloisDef_1050 K h.N) (Φ := fun z x => ∀ t, ArtinGaloisNs1958 (G z) (a₀ z) (a z) x t → IsArtinGaloisEqPred476 (χ z) (f z) x t) fun _ σ w x hx =>
    IsIntegralExistsPred K (artinGaloisDef_1050 K (mvpoly_poly_eq_lem_1152 K w h.r)) (Φ := fun b t => ArtinGaloisNs1958 (G (σ b)) (a₀ (σ b)) (a (σ b)) (x b) t → IsArtinGaloisEqPred476 (χ (σ b)) (f (σ b)) (x b) t) fun _ _ w' _ ht =>
      have m := computable_eq_lem_48 K w w'
      IsSubmoduleAbsExistsPred2 K (polynomial_rings_eq_lem_6110 K pf (h.polynomialRingsDef_2 K m) (polynomial_rings_eq_lem_3520 K m h0 :) (PolynomialRingsNs692.mvpoly_poly_eq_lem_222 K m ha :) (polynomial_rings_eq_lem_934 K w' hx :) ht) (polynomial_rings_exists_lem_48 K pf (h.polynomialRingsDef_2 K m) (polynomial_rings_eq_lem_3520 K m hχ :) (PolynomialRingsNs692.mvpoly_poly_eq_lem_222 K m hf :) (polynomial_rings_eq_lem_934 K w' hx :) ht).1
  have val_mem_lem_44 := convexMeasureDef_152 K (artinGaloisDef_1050 K h.N) (Φ := fun z x => ∃ t, ArtinGaloisNs1958 (G z) (a₀ z) (a z) x t ∧ ∃ i, eval t (f z i) ≠ 0) fun _ σ w x hx =>
    convexMeasureDef_152 K (artinGaloisDef_1050 K (mvpoly_poly_eq_lem_1152 K w h.r)) (Φ := fun b t => ArtinGaloisNs1958 (G (σ b)) (a₀ (σ b)) (a (σ b)) (x b) t ∧ ∃ i, eval t (f (σ b) i) ≠ 0) fun _ _ w' _ ht =>
      have m := computable_eq_lem_48 K w w'
      matrix_linear_eq_lem_6810 K (polynomial_rings_eq_lem_6110 K pf (h.polynomialRingsDef_2 K m) (polynomial_rings_eq_lem_3520 K m h0 :) (PolynomialRingsNs692.mvpoly_poly_eq_lem_222 K m ha :) (polynomial_rings_eq_lem_934 K w' hx :) ht) (polynomial_rings_exists_lem_48 K pf (h.polynomialRingsDef_2 K m) (polynomial_rings_eq_lem_3520 K m hχ :) (PolynomialRingsNs692.mvpoly_poly_eq_lem_222 K m hf :) (polynomial_rings_eq_lem_934 K w' hx :) ht).2
  have c := sum_eq_lem_2258 K supp_coeff_eq_lem_2 h.r h.Z hχ h.k
  have s := matrix_linear_eq_lem_6810 K (matrix_linear_not_lem K c.2.2) (matrix_linear_eq_lem_6810 K c.1 (matrix_linear_eq_lem_6810 K (matrix_linear_eq_lem_6810 K (sum_eq_lem_2258 K supp_coeff_eq_lem_2 h.N h.Z' h0 h.e).2.1 (sum_eq_lem_2258 K supp_coeff_eq_lem_2 h.N h.Z' h0 h.k).1) (matrix_linear_eq_lem_6810 K witt_subspace_eq_lem_3180 (matrix_linear_eq_lem_6810 K witt_subspace_le_lem_560 (matrix_linear_eq_lem_6810 K core_arithmetic_eq_lem_5898 val_mem_lem_44)))))
  exact s
theorem polynomial_rings_eq_lem_4406 (h : PolynomialRingsNs2228 Γ r e k Z Z' G) (hχ : CoreArithmeticNs1462 Γ χ) (h0 : CoreArithmeticNs1462 Γ a₀) : PolynomialRingsNs1076 Γ fun z => SchemesCurvesNs650 (Z z) (Z' z) (e z) (k z) (G z) (χ z) (a₀ z) := by
  have s := supp_coeff_eq_lem_2.2.2 Γ (fun z => Fin (r z)) (artinGaloisDef_1050 K h.r) N k (fun z a => ∃ f : Fin (N z) → CombinatoricsGraphNs8 (r z) ℂ, (∀ i, (f i).totalDegree ≤ k z) ∧
      AbelianHeightsNs314 (Z z) (Z' z) (e z) (k z) (G z) (χ z) (a₀ z) a f) h.N h.k fun Δ σ a w ha =>
    supp_coeff_eq_lem_2.2.2 Δ (fun b => Fin (N (σ b))) (artinGaloisDef_1050 K (mvpoly_poly_eq_lem_1152 K w h.N)) (fun b => r (σ b)) (fun b => k (σ b))
      (fun b f => AbelianHeightsNs314 (Z (σ b)) (Z' (σ b)) (e (σ b)) (k (σ b)) (G (σ b)) (χ (σ b)) (a₀ (σ b)) (a b) f) (mvpoly_poly_eq_lem_1152 K w h.r) (mvpoly_poly_eq_lem_1152 K w h.k) fun _ _ _ w' hf =>
        IsMvpolyPolyCardExistsPred10 K supp_coeff_eq_lem_2 pf (h.polynomialRingsDef_2 K (computable_eq_lem_48 K w w')) (polynomial_rings_eq_lem_3520 K (computable_eq_lem_48 K w w') hχ :) (polynomial_rings_eq_lem_3520 K (computable_eq_lem_48 K w w') h0 :) (PolynomialRingsNs692.mvpoly_poly_eq_lem_222 K w' ha :) hf
  exact polynomial_rings_eq_lem_78 s fun z => ⟨fun ⟨a, f, u⟩ => ⟨a, fun o => (u.2.2.2.1 o).2.1, f, fun i => (u.2.2.2.2.1 i).1, u⟩, fun ⟨a, _, f, _, u⟩ => ⟨a, f, u⟩⟩
theorem polynomial_rings_exists_lem_690 (h : PolynomialRingsNs2228 Γ r e k Z Z' G) : PolynomialRingsNs1076 Γ fun z => ∃ (χ : CombinatoricsGraphNs8 (r z) ℂ) (a₀ : CombinatoricsGraphNs8 (N z) ℂ), SchemesCurvesNs650 (Z z) (Z' z) (e z) (k z) (G z) χ a₀ := by
  have s := supp_coeff_eq_lem_2.2.2 Γ (fun _ => Unit) (polynomial_rings_eq_lem_2682 K Γ) r k (fun z χ => ∃ a₀ : Unit → CombinatoricsGraphNs8 (N z) ℂ, (∀ i, (a₀ i).totalDegree ≤ k z) ∧
      SchemesCurvesNs650 (Z z) (Z' z) (e z) (k z) (G z) (χ ()) (a₀ ())) h.r h.k fun Δ σ χ w hχ =>
    supp_coeff_eq_lem_2.2.2 Δ (fun _ => Unit) (polynomial_rings_eq_lem_2682 K Δ) (fun b => N (σ b)) (fun b => k (σ b))
      (fun b a₀ => SchemesCurvesNs650 (Z (σ b)) (Z' (σ b)) (e (σ b)) (k (σ b)) (G (σ b)) (χ b ()) (a₀ ())) (mvpoly_poly_eq_lem_1152 K w h.N) (mvpoly_poly_eq_lem_1152 K w h.k) fun Θ _ _ w' h0 =>
        polynomial_rings_eq_lem_4406 K supp_coeff_eq_lem_2 pf (h.polynomialRingsDef_2 K (computable_eq_lem_48 K w w')) (PolynomialRingsNs692.polynomialRingsDef_1072 K w' hχ (supp_coeff_eq_lem_16 Θ ()) :) (PolynomialRingsNs692.polynomial_rings_eq_lem_2434 K h0 (supp_coeff_eq_lem_16 Θ ()) :)
  exact polynomial_rings_eq_lem_78 s fun z => ⟨fun ⟨χ, a₀, a, f, u⟩ => ⟨fun _ => χ, fun _ => u.2.1.1, fun _ => a₀, fun _ => u.2.2.1.2.1, a, f, u⟩, fun ⟨_, _, _, _, u⟩ => ⟨_, _, u⟩⟩
theorem ideal_exists_of_prime_lem (val_le_lem_110 : IsPolynomialRingsEqPred574) {T p : Γ.α → ℕ} {y : ∀ z, Fin (T z) → ℂ} {τ : ∀ z, Fin (p z) → ℂ} (matrix_linear_eq_of_matrix_lem_1076 : SchemesCurvesNs588 Γ J) (hN : PolynomialRingsNs1072 Γ N) (hr : PolynomialRingsNs1072 Γ r) (hk : PolynomialRingsNs1072 Γ k) (hT : PolynomialRingsNs1072 Γ T) (hp : PolynomialRingsNs1072 Γ p)
    (hG : CombinatoricsGraphNs812 Γ G) (hy : IsPolynomialRingsEqPred490 Γ y) (hτ : IsPolynomialRingsEqPred490 Γ τ) : PolynomialRingsNs1076 Γ fun z => ∃ e ≤ k z, ∃ (χ : CombinatoricsGraphNs8 (r z) ℂ) (a₀ : CombinatoricsGraphNs8 (N z) ℂ),
      SchemesCurvesNs650 {s | EffectiveForm.Val (k z) (τ z) s} {s | WittSubspaceNs1056 (k z) (y z) s} e (k z) (G z) χ a₀ := by
  have h : PolynomialRingsNs2228 Γ r k k (fun z => {s | EffectiveForm.Val (k z) (τ z) s}) (fun z => {s | WittSubspaceNs1056 (k z) (y z) s}) G := ⟨matrix_linear_eq_of_matrix_lem_1076, hN, hr, hk, hk,
    PolynomialRingsNs1754.abs_mem_lem_412 K (Z := fun z => {s | EffectiveForm.Val (k z) (τ z) s}) fun Δ _ w c hc => ((val_le_lem_110 Δ _ (polynomial_rings_eq_lem_6492 K w (artinGaloisDef_1050 K hp) :) _ _ c (mvpoly_poly_eq_lem_1152 K w hk :) (polynomial_rings_eq_lem_934 K w hτ :) hc).1 :),
    PolynomialRingsNs1754.abs_mem_lem_412 K (Z := fun z => {s | WittSubspaceNs1056 (k z) (y z) s}) fun Δ _ w c hc => ((val_le_lem_110 Δ _ (polynomial_rings_eq_lem_6492 K w (artinGaloisDef_1050 K hT) :) _ _ c (mvpoly_poly_eq_lem_1152 K w hk :) (polynomial_rings_eq_lem_934 K w hy :) hc).2.2 :), hG⟩
  exact polynomial_rings_exists_lem_116 K hk (Φ := fun z e => ∃ (χ : CombinatoricsGraphNs8 (r z) ℂ) (a₀ : CombinatoricsGraphNs8 (N z) ℂ), SchemesCurvesNs650 {s | EffectiveForm.Val (k z) (τ z) s} {s | WittSubspaceNs1056 (k z) (y z) s} e (k z) (G z) χ a₀) fun _ _ w _ he =>
    have h' := h.polynomialRingsDef_2 K w
    polynomial_rings_exists_lem_690 K supp_coeff_eq_lem_2 pf ⟨h'.t, h'.N, h'.r, he, h'.k, h'.Z, h'.Z', h'.G⟩

end ProjectiveVarieties.C.PolynomialRingsNs2176
