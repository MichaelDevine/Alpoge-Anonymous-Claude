import Proofs.PolynomialRings.PolynomialRingsNs2192AbelianHeightsLe

set_option autoImplicit false
noncomputable section
namespace ProjectiveVarieties.E.PolynomialRingsNs1754
open MvPolynomial PolynomialRingsNs1080.MatrixLinearNs1998 PolynomialRingsNs1080.PolynomialRingsNs918 SmoothHypersurfaces.EffectiveForm.PolynomialRingsNs2192

variable (K : ArtinGaloisNs206) {Γ Δ : CoreArithmeticNs2664} {σ : Δ.α → Γ.α} {ι κ : Γ.α → Type} [∀ a, InjTypeclass (ι a)] [∀ a, InjTypeclass (κ a)] {Z : Γ.α → Set ℂ}
include K

theorem witt_subspace_eq_lem_2366 (m : ArtinGaloisNs82 Γ Δ σ) (IsConvexMeasureExistsPred82 : AbelianHeightsNs16 Γ fun a => {u : Unit → ℂ | u () ∈ Z a}) {F : Δ.α → ℂ} (h : WittSubspaceNs282 Δ F) :
    PolynomialRingsNs1076 Δ fun b => F b ∈ Z (σ b) :=
  ((K.core_arithmetic_eq_lem_18562.2.2 Δ (fun _ => Unit) (polynomial_rings_eq_lem_2682 K Δ)).2 (fun b x => x () ∈ Z (σ b)) (pS K m IsConvexMeasureExistsPred82 :)).2 (fun b _ => F b)
    (mvpolyPolyIdealDef_116 K (polynomial_rings_eq_lem_68 K Δ fun _ => Unit) h :)

theorem abs_mem_lem_412 (h : ∀ (Δ : CoreArithmeticNs2664) (σ : Δ.α → Γ.α), ArtinGaloisNs82 Γ Δ σ → ∀ c : Δ.α → ℂ, WittSubspaceNs282 Δ c → PolynomialRingsNs1076 Δ fun b => c b ∈ Z (σ b)) :
    AbelianHeightsNs16 Γ fun a => {u : Unit → ℂ | u () ∈ Z a} :=
  h (Γ.polynomialRingsDef_562 fun _ => Unit) Sigma.fst (IsMvpolyPolyLtPred22 K Γ fun _ => Unit) (fun z => z.2 ()) (submoduleDef_8 K Γ)

theorem core_arithmetic_ne_zero_lem_632 {G : ∀ a, κ a → MvPolynomial (ι a) ℂ}
    (h : ∀ (Δ : CoreArithmeticNs2664) (σ : Δ.α → Γ.α), ArtinGaloisNs82 Γ Δ σ → ∀ j : ∀ b, κ (σ b), PolynomialRingsNs280 Δ j → CoreArithmeticNs1462 Δ fun b => G (σ b) (j b)) :
    CoreArithmeticNs1462 (Γ.primeDef_258 κ) fun z => G z.1 z.2 := h _ _ (polynomial_rings_eq_lem_68 K Γ κ) _ (polynomial_rings_eq_lem_96 K Γ κ)

theorem e2 (m : ArtinGaloisNs82 Γ Δ σ) {g : ∀ a, κ a → ι a → ℂ} (hg : IsPolynomialRingsEqPred490 Γ fun a (u : κ a × ι a) => g a u.1 u.2) {i : ∀ b, κ (σ b)}
    {j : ∀ b, ι (σ b)} (hi : PolynomialRingsNs280 Δ i) (hj : PolynomialRingsNs280 Δ j) : WittSubspaceNs282 Δ fun b => g (σ b) (i b) (j b) := (polynomial_rings_eq_lem_1446 K m hg (coeffDef_30 K hi hj :) :)

theorem row (m : ArtinGaloisNs82 Γ Δ σ) {g : ∀ a, κ a → ι a → ℂ} (hg : IsPolynomialRingsEqPred490 Γ fun a (u : κ a × ι a) => g a u.1 u.2) {i : ∀ b, κ (σ b)}
    (hi : PolynomialRingsNs280 Δ i) : IsPolynomialRingsEqPred490 Δ fun b => g (σ b) (i b) := (polynomial_rings_ne_zero_lem_414 K (polynomial_rings_eq_lem_934 K m hg :) hi :)

variable [∀ a, Fintype (ι a)] (t : SchemesCurvesNs588 Γ ι)
include t

theorem sum_eq_lem_62 {x : ∀ a, ι a → ℂ} (h : ∀ (Δ : CoreArithmeticNs2664) (σ : Δ.α → Γ.α), ArtinGaloisNs82 Γ Δ σ → ∀ i : ∀ b, ι (σ b), PolynomialRingsNs280 Δ i → WittSubspaceNs282 Δ fun b => x (σ b) (i b)) :
    WittSubspaceNs282 Γ fun a => ∑ i, x a i := (K.core_arithmetic_eq_lem_20320.2.2.2 Γ ι t x (polynomial_rings_eq_lem_6780 K h)).1

theorem polynomial_rings_eq_of_matrix_lem_20 [∀ a, DecidableEq (ι a)] {g g' : ∀ a, Matrix (ι a) (ι a) ℂ} (hg : IsPolynomialRingsEqPred490 Γ fun a (u : ι a × ι a) => g a u.1 u.2)
    (hg' : IsPolynomialRingsEqPred490 Γ fun a (u : ι a × ι a) => g' a u.1 u.2) : PolynomialRingsNs1076 Γ fun a => g a * g' a = 1 := by
  refine polynomial_rings_eq_lem_78 (P := fun a => ∀ i j, (i = j → ∑ k, g a i k * g' a k j = 1) ∧ (¬ i = j → ∑ k, g a i k * g' a k j = 0))
    (polynomial_rings_eq_lem_3548 K t fun Δ σ m i hi => polynomial_rings_eq_lem_3548 K (polynomial_rings_eq_lem_6492 K m t :) fun Θ τ m' j hj => ?_) fun a => Matrix.ext_iff.symm.trans
      (forall₂_congr fun i j => by rw [Matrix.mul_apply, Matrix.one_apply]; by_cases e : i = j <;> simp [e])
  have M := computable_eq_lem_48 K m m'
  have s : WittSubspaceNs282 Θ fun c => ∑ k, g (σ (τ c)) (i (τ c)) k * g' (σ (τ c)) k (j c) := sum_eq_lem_62 K (polynomial_rings_eq_lem_6492 K M t :) fun Ξ ρ m'' k hk =>
    (core_arithmetic_le_lem_90 K (e2 K (computable_eq_lem_48 K M m'' :) hg (coeffDef_22 K (computable_eq_lem_48 K m' m'' :) hi :) hk :) (e2 K (computable_eq_lem_48 K M m'' :) hg' hk (coeffDef_22 K m'' hj :) :) :)
  have d := IsConvexMeasureEqPred148 K (coeffDef_22 K m' hi :) hj
  exact (matrix_linear_eq_lem_6810 K (IsSubmoduleAbsExistsPred2 K d (eq K s (lin_indep_iff_of_mvpoly_poly_lem K Θ))) (IsSubmoduleAbsExistsPred2 K (matrix_linear_not_lem K d) (eq K s (absDef_12 K Θ))) :)

variable [∀ a, Fintype (κ a)] (t' : SchemesCurvesNs588 Γ κ) {Φ : ∀ a, (κ a → ι a → ℂ) → Prop}
  (h : ∀ (Δ : CoreArithmeticNs2664) (σ : Δ.α → Γ.α), ArtinGaloisNs82 Γ Δ σ → ∀ x : ∀ b, κ (σ b) → ι (σ b) → ℂ,
    (IsPolynomialRingsEqPred490 Δ fun b (u : κ (σ b) × ι (σ b)) => x b u.1 u.2) → PolynomialRingsNs1076 Δ fun b => Φ (σ b) (x b))
include t' h

theorem wittSubspaceDef_836 : PolynomialRingsNs1076 Γ fun a => ∃ x, Φ a x :=
  polynomial_rings_eq_lem_78 (convexMeasureDef_152 K (mvpolyPolyIdealDef_200 K t' t) (Φ := fun a x => Φ a fun i j => x (i, j)) fun Δ σ m x hx => h Δ σ m (fun b i j => x b (i, j)) hx)
    fun _ => ⟨fun ⟨x, e⟩ => ⟨fun u => x u.1 u.2, e⟩, fun ⟨_, e⟩ => ⟨_, e⟩⟩

theorem polynomial_rings_eq_lem_24 : PolynomialRingsNs1076 Γ fun a => ∀ x, Φ a x :=
  polynomial_rings_eq_lem_78 (IsIntegralExistsPred K (mvpolyPolyIdealDef_200 K t' t) (Φ := fun a x => Φ a fun i j => x (i, j)) fun Δ σ m x hx => h Δ σ m (fun b i j => x b (i, j)) hx)
    fun _ => ⟨fun e _ => e _, fun e x => e fun u => x u.1 u.2⟩

end ProjectiveVarieties.E.PolynomialRingsNs1754
